module

public import MinorDecomp.Society.LiftAlgoCycle
public import MinorDecomp.Society.LiftAlgoPhase1
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.7 — Phases 2 & 3 Word-RAM procedures (`M_comp`, `ReachIn`, BFS 3, and `C_D`)

This file implements and verifies the linear-time Word-RAM procedures for **Phases 2 and 3** of
**Lemma 8.7 (Lifting through terminal partitions)** (Section 8) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. `lift_bfsMap3`: generic `O(F + 1)` 3-involution flag BFS on `0 .. F - 1` (reused for BFS 1
   `CompΩ`, BFS 2 `ReachIn`, and BFS 4 `SideOut` in Phase 4).
2. `lift_markRemPriv`, `lift_markRemPorts`, `lift_markOneCellRem`, `lift_markCellsRem`,
   `lift_markOuterAndSurv`, `lift_markCompEdges`: Phase 2 marking and surviving/component edges,
   matching `isRemVAlgo`, `isMarkAlgo`, `isSurvFlag`, and `isCompEdge`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Section 1: Generic 3-involution flag BFS (`lift_bfsMap3`) -/

/-- One directed step of `lift_bfsMap3`: move from `u` to `A[u]`, `B[u]`, or (when `blockC[u] = 0`)
`C[u]`. -/
def bfs3Step (A B C blockC : List ℕ) (u v : ℕ) : Prop :=
  v = A.getD u 0 ∨ v = B.getD u 0 ∨ (blockC.getD u 0 = 0 ∧ v = C.getD u 0)

/-- Bridge from `ReflTransGen (bfs3Step ...)` on `ℕ` to `EqvGen` of any symmetric 3-involution
step relation `R` on `Fin F` (used for `CompStep`, `faceStepOff isCompEdge`, and
`faceStepOff (OnCycle C_D)`). -/
theorem bfs3Step_reflTransGen_iff_eqvGen_fin {F : ℕ} {A B C blockC : List ℕ}
    {R : Fin F → Fin F → Prop}
    (hA : ∀ u : Fin F, A.getD u.1 0 < F)
    (hB : ∀ u : Fin F, B.getD u.1 0 < F)
    (hC : ∀ u : Fin F, C.getD u.1 0 < F)
    (hR_iff : ∀ u v : Fin F, R u v ↔ bfs3Step A B C blockC u.1 v.1)
    (hR_sym : ∀ u v : Fin F, R u v → R v u)
    (start z : Fin F) :
    Relation.ReflTransGen (bfs3Step A B C blockC) start.1 z.1 ↔ Relation.EqvGen R start z := by
  have hstep_lt : ∀ {x y : ℕ}, x < F → bfs3Step A B C blockC x y → y < F := by
    intro x y hx h
    rcases h with rfl | rfl | ⟨_, rfl⟩
    · exact hA ⟨x, hx⟩
    · exact hB ⟨x, hx⟩
    · exact hC ⟨x, hx⟩
  constructor
  · intro h
    have haux : ∀ y, Relation.ReflTransGen (bfs3Step A B C blockC) start.1 y →
        ∀ hy : y < F, Relation.EqvGen R start ⟨y, hy⟩ := by
      intro y hy_reach
      induction hy_reach with
      | refl => intro _; exact .refl _
      | @tail b c hsb hbc ih =>
        intro hc
        have hb : b < F := by
          clear ih hbc hc c
          induction hsb with
          | refl => exact start.2
          | tail _ hstep ihb => exact hstep_lt ihb hstep
        exact Relation.EqvGen.trans _ ⟨b, hb⟩ _ (ih hb) (.rel _ _ ((hR_iff ⟨b, hb⟩ ⟨c, hc⟩).mpr hbc))
    exact haux z.1 h z.2
  · intro h
    have hrt_sym : ∀ {x y : Fin F}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hr ih2 => exact Relation.ReflTransGen.trans (.single (hR_sym _ _ hr)) ih2
    have hrt : Relation.ReflTransGen R start z := by
      induction h with
      | refl _ => exact .refl
      | rel _ _ hr => exact .single hr
      | symm _ _ _ ih => exact hrt_sym ih
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    clear h
    induction hrt with
    | refl => exact .refl
    | tail _ hr ih => exact ih.tail ((hR_iff _ _).mp hr)

/-- Pure relaxation of one target `v` in `lift_bfsMap3`. -/
def bfs3Relax (vis Q : List ℕ) (v : ℕ) : List ℕ × List ℕ :=
  if vis.getD v 0 = 0 then (vis.set v 1, Q ++ [v]) else (vis, Q)

/-- Invariant of `lift_bfsMap3` on `0 .. F - 1`. -/
structure Bfs3Inv (F : ℕ) (A B C blockC : List ℕ) (start hd : ℕ) (vis Q : List ℕ) : Prop where
  vis_len : vis.length = F
  q_nodup : Q.Nodup
  q_lt : ∀ x ∈ Q, x < F
  vis_01 : ∀ x < F, vis.getD x 0 = 0 ∨ vis.getD x 0 = 1
  mem_iff : ∀ x < F, x ∈ Q ↔ vis.getD x 0 = 1
  hd_le : hd ≤ Q.length
  start_mem : start ∈ Q
  reach : ∀ x ∈ Q, Relation.ReflTransGen (bfs3Step A B C blockC) start x
  done_closed : ∀ u ∈ Q.take hd, ∀ v, bfs3Step A B C blockC u v → v ∈ Q

theorem Bfs3Inv.q_len_le {F : ℕ} {A B C blockC : List ℕ} {start hd : ℕ} {vis Q : List ℕ}
    (hi : Bfs3Inv F A B C blockC start hd vis Q) : Q.length ≤ F := by
  have hsub : Q.toFinset ⊆ Finset.range F := fun x hx =>
    Finset.mem_range.mpr (hi.q_lt x (List.mem_toFinset.mp hx))
  calc Q.length = Q.toFinset.card := (List.toFinset_card_of_nodup hi.q_nodup).symm
    _ ≤ (Finset.range F).card := Finset.card_le_card hsub
    _ = F := Finset.card_range F

theorem Bfs3Inv.q_len_lt_of_unvis {F : ℕ} {A B C blockC : List ℕ} {start hd : ℕ} {vis Q : List ℕ}
    (hi : Bfs3Inv F A B C blockC start hd vis Q) {v : ℕ} (hv : v < F) (h0 : vis.getD v 0 = 0) :
    Q.length < F := by
  have hnot : v ∉ Q := fun hm => by have := (hi.mem_iff v hv).mp hm; wr_omega
  have hsub : insert v Q.toFinset ⊆ Finset.range F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr hv
    · exact Finset.mem_range.mpr (hi.q_lt x (List.mem_toFinset.mp hx))
  have hcard : (insert v Q.toFinset).card = Q.length + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hnot]), List.toFinset_card_of_nodup hi.q_nodup]
  have hle : (insert v Q.toFinset).card ≤ (Finset.range F).card := Finset.card_le_card hsub
  rw [Finset.card_range] at hle; wr_omega

theorem Bfs3Inv.relax_pres {F : ℕ} {A B C blockC : List ℕ} {start hd : ℕ} {vis Q : List ℕ}
    (hi : Bfs3Inv F A B C blockC start hd vis Q)
    {u v : ℕ} (hu : u ∈ Q) (hv : v < F) (hstep : bfs3Step A B C blockC u v) :
    let st' := bfs3Relax vis Q v
    Bfs3Inv F A B C blockC start hd st'.1 st'.2 ∧ v ∈ st'.2 ∧
    (∀ x ∈ Q, x ∈ st'.2) ∧ st'.2.take hd = Q.take hd := by
  dsimp only [bfs3Relax]
  split_ifs with h0
  · have hnot : v ∉ Q := fun hm => by have := (hi.mem_iff v hv).mp hm; wr_omega
    have hv_len : v < vis.length := hi.vis_len.symm ▸ hv
    refine ⟨⟨by rw [List.length_set]; exact hi.vis_len,
      List.nodup_append.mpr ⟨hi.q_nodup, List.nodup_singleton v, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact fun h => hnot (h ▸ ha)⟩,
      fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hi.q_lt x hx
        · rw [List.mem_singleton] at hx; subst hx; exact hv,
      fun x hx => by
        by_cases hxv : x = v
        · subst hxv; right; rw [List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hv_len), List.getElem_set_self]
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hi.vis_len]; exact hx),
            List.getElem_set_ne (Ne.symm hxv), ← List.getD_eq_getElem _ _ (by rw [hi.vis_len]; exact hx)]
          exact hi.vis_01 x hx,
      fun x hx => by
        by_cases hxv : x = v
        · subst hxv
          rw [List.getD_eq_getElem _ 0 (by rw [List.length_set]; exact hv_len), List.getElem_set_self]
          simp
        · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, hi.vis_len]; exact hx),
            List.getElem_set_ne (Ne.symm hxv), ← List.getD_eq_getElem _ 0 (by rw [hi.vis_len]; exact hx)]
          simp [hxv, hi.mem_iff x hx],
      by simp; have := hi.hd_le; wr_omega,
      List.mem_append_left _ hi.start_mem,
      fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hi.reach x hx
        · rw [List.mem_singleton] at hx; subst hx; exact (hi.reach u hu).tail hstep,
      fun x hx y hy => by
        rw [List.take_append_of_le_length hi.hd_le] at hx
        exact List.mem_append_left _ (hi.done_closed x hx y hy)⟩,
      by simp, fun x hx => List.mem_append_left _ hx, List.take_append_of_le_length hi.hd_le⟩
  · have hv1 : vis.getD v 0 = 1 := (hi.vis_01 v hv).resolve_left h0
    exact ⟨hi, (hi.mem_iff v hv).mpr hv1, fun _ h => h, rfl⟩

theorem bfs3Inv_init {F : ℕ} {A B C blockC : List ℕ} {start : ℕ} (hs : start < F) :
    Bfs3Inv F A B C blockC start 0 ((List.replicate F 0).set start 1) [start] := by
  refine ⟨by simp, List.nodup_singleton start, by simp [hs], ?_, ?_, by simp, by simp,
    by simp; exact .refl, by simp⟩
  · intro x hx
    by_cases hxs : x = start
    · subst hxs; right; rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_set_self]
    · left; rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_set_ne (Ne.symm hxs), List.getElem_replicate]
  · intro x hx
    by_cases hxs : x = start
    · subst hxs; rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_set_self]; simp
    · rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_set_ne (Ne.symm hxs), List.getElem_replicate]
      simp [hxs]

theorem Bfs3Inv.finish_iff {F : ℕ} {A B C blockC : List ℕ} {start : ℕ} {vis Q : List ℕ}
    (hi : Bfs3Inv F A B C blockC start Q.length vis Q) :
    ∀ z < F, vis.getD z 0 = 1 ↔ Relation.ReflTransGen (bfs3Step A B C blockC) start z := by
  intro z hz
  rw [← hi.mem_iff z hz]
  constructor
  · exact hi.reach z
  · intro hr
    suffices h : ∀ y, Relation.ReflTransGen (bfs3Step A B C blockC) start y → y ∈ Q from h z hr
    intro y hy
    induction hy with
    | refl => exact hi.start_mem
    | tail _ hstep ih =>
      exact hi.done_closed _ (by rw [List.take_length]; exact ih) _ hstep

/-- Helper: relax one vertex `v` in `lift_bfsMap3`, returning updated `tl`. -/
wram_def lift_bfsPush (vis, q, v, tl) {
  if mem[vis + v] == 0 {
    mem[vis + v] := 1
    mem[q + tl] := v
    tl := tl + 1
  }
  return tl
}

def lift_bfsPushSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (F, vis, Q, q0, v) args =>
    ⨆ (pVis : ℕ) (pQ : ℕ),
      ⌜args = [pVis, pQ, v, Q.length] ∧
        vis.length = F ∧ q0.length = F ∧ Q.length ≤ F ∧ v < F ∧
        (vis.getD v 0 = 0 → Q.length < F) ∧
        pVis + F < 2 ^ w ∧ pQ + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pVis vis * Assn.list pQ (Q ++ q0.drop Q.length)
  post := fun (_F, vis, Q, q0, v) args ret =>
    ⨆ (pVis : ℕ) (pQ : ℕ),
      let st' := bfs3Relax vis Q v
      ⌜args = [pVis, pQ, v, Q.length] ∧ ret = st'.2.length⌝ *
      Assn.list pVis st'.1 * Assn.list pQ (st'.2 ++ q0.drop st'.2.length)

theorem lift_bfsPush_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_bfsPush) :
    Meets w prog f ((lift_bfsPushSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨F, vis, Q, q0, v⟩ with hVlen hq0 hQle hv hlt hfitV hfitQ hw1
  have hQfull : (Q ++ q0.drop Q.length).length = F := by simp; wr_omega
  sep_step with h0
  · rw [← List.getD_eq_getElem vis 0 (by wr_omega)] at h0
    have hltF : Q.length < F := hlt h0
    have hrel : bfs3Relax vis Q v = (vis.set v 1, Q ++ [v]) := by unfold bfs3Relax; rw [ite_eq_left h0]
    sep_run
    rw [list_set_one_at (by wr_omega) rfl, hrel, List.length_append, List.length_singleton]
  · rw [← List.getD_eq_getElem vis 0 (by wr_omega)] at h0
    have hrel : bfs3Relax vis Q v = (vis, Q) := by unfold bfs3Relax; rw [ite_eq_right h0]
    sep_run

/-- Generic 3-involution flag BFS on `0 .. F - 1` starting at `start`.
Precondition: `vis = replicate F 0`, `q` has length `F`. Returns `tl` (number of visited flags). -/
wram_def lift_bfsMap3 (pushP : ℕ) (pA, pB, pC, pBlockC, start, F, vis, q) {
  mem[vis + start] := 1
  mem[q + 0] := start
  hd := 0
  tl := 1
  while hd < tl {
    u := mem[q + hd]
    hd := hd + 1
    v := mem[pA + u]
    tl := pushP(vis, q, v, tl)
    v := mem[pB + u]
    tl := pushP(vis, q, v, tl)
    if mem[pBlockC + u] == 0 {
      v := mem[pC + u]
      tl := pushP(vis, q, v, tl)
    }
    u := 0
    v := 0
  }
  return tl
}

def lift_bfsMap3Spec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (F, A, B, C, blockC, start, q0) args =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pBlockC : ℕ) (pVis : ℕ) (pQ : ℕ),
      ⌜args = [pA, pB, pC, pBlockC, start, F, pVis, pQ] ∧
        A.length = F ∧ B.length = F ∧ C.length = F ∧ blockC.length = F ∧ q0.length = F ∧
        start < F ∧
        (∀ u < F, A.getD u 0 < F ∧ B.getD u 0 < F ∧ C.getD u 0 < F) ∧
        pA + F < 2 ^ w ∧ pB + F < 2 ^ w ∧ pC + F < 2 ^ w ∧ pBlockC + F < 2 ^ w ∧
        pVis + F < 2 ^ w ∧ pQ + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pA A * Assn.list pB B * Assn.list pC C * Assn.list pBlockC blockC *
      Assn.list pVis (List.replicate F 0) * Assn.list pQ q0
  post := fun (F, A, B, C, blockC, start, _q0) args ret =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pBlockC : ℕ) (pVis : ℕ) (pQ : ℕ) (vis : List ℕ) (qOut : List ℕ),
      ⌜args = [pA, pB, pC, pBlockC, start, F, pVis, pQ] ∧
        vis.length = F ∧ qOut.length = F ∧ ret ≤ F ∧
        (∀ z < F, vis.getD z 0 = 0 ∨ vis.getD z 0 = 1) ∧
        (∀ z < F, vis.getD z 0 = 1 ↔ Relation.ReflTransGen (bfs3Step A B C blockC) start z)⌝ *
      Assn.list pA A * Assn.list pB B * Assn.list pC C * Assn.list pBlockC blockC *
      Assn.list pVis vis * Assn.list pQ qOut

set_option maxHeartbeats 800000 in
theorem lift_bfsMap3_meets {w : ℕ} {prog : Program} {f pushP : ℕ}
    (hp : prog.procs[f]? = some (lift_bfsMap3 pushP))
    (hPush : Meets w prog pushP ((lift_bfsPushSpec w).withCost fun _ _ => 30)) :
    Meets w prog f ((lift_bfsMap3Spec w).withCost fun x _ => 170 * x.1 + 50) := by
  sep_enter ⟨F, A, B, C, blockC, start, q0⟩
    with hAlen hBlen hClen hBlklen hq0 hs hABC hfitA hfitB hfitC hfitBlk hfitV hfitQ hw1
  sep_step -- mem[vis + start] := 1
  sep_step -- mem[q + 0] := start
  sep_step -- hd := 0
  sep_step -- tl := 1
  have hq0_set : q0.set 0 start = [start] ++ q0.drop 1 := by
    cases q0 with
    | nil => simp at hq0; wr_omega
    | cons a as => rfl
  sep_apply (congrArg (Assn.list pQ) hq0_set)
  have hinit := bfs3Inv_init (A := A) (B := B) (C := C) (blockC := blockC) hs
  sep_while (fun (st : ℕ × List ℕ × List ℕ) =>
      (⟨[pA, pB, pC, pBlockC, start, F, pVis, pQ, st.1, st.2.2.length, 0, 0],
        Bfs3Inv F A B C blockC start st.1 st.2.1 st.2.2,
        165 * (F - st.1) + 15,
        [Assn.list pA A, Assn.list pB B, Assn.list pC C, Assn.list pBlockC blockC,
         Assn.list pVis st.2.1, Assn.list pQ (st.2.2 ++ q0.drop st.2.2.length)]⟩ : SInv))
    (fun st => F - st.1)
    from (0, (List.replicate F 0).set start 1, [start]) with ⟨hd, vis, Q⟩
  · have hQle := hinv.q_len_le
    have hVlen := hinv.vis_len
    have hQfull : (Q ++ q0.drop Q.length).length = F := by simp; wr_omega
    have hu_eq : (Q ++ q0.drop Q.length)[hd]'(by wr_omega) = Q[hd]'hcond := List.getElem_append_left hcond
    have hu_mem : Q[hd]'hcond ∈ Q := List.getElem_mem hcond
    have hu_lt : Q[hd]'hcond < F := hinv.q_lt _ hu_mem
    have htake_u : Q.take (hd + 1) = Q.take hd ++ [Q[hd]'hcond] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond]; rfl
    sep_step -- u := mem[q + hd]
    rw [hu_eq] at hu; subst hu
    sep_step -- hd := hd + 1
    -- Step A:
    have hAu_get : A[Q[hd]'hcond]'(by wr_omega) = A.getD (Q[hd]'hcond) 0 := (List.getD_eq_getElem A 0 (by wr_omega)).symm
    have hAu_lt : A.getD (Q[hd]'hcond) 0 < F := (hABC _ hu_lt).1
    have hstA := hinv.relax_pres hu_mem hAu_lt (Or.inl rfl)
    wr_set st1 := bfs3Relax vis Q (A.getD (Q[hd]'hcond) 0)
    sep_step -- v := mem[pA + u]
    rw [hAu_get] at hv; subst hv
    sep_step from (F, vis, Q, q0, A.getD (Q[hd]'hcond) 0) -- tl := pushP(...)
    · -- Step B:
      have hQ1le := hstA.1.q_len_le
      have hV1len := hstA.1.vis_len
      have hu_mem1 : Q[hd]'hcond ∈ st1.2 := hstA.2.2.1 _ hu_mem
      have hBu_get : B[Q[hd]'hcond]'(by wr_omega) = B.getD (Q[hd]'hcond) 0 := (List.getD_eq_getElem B 0 (by wr_omega)).symm
      have hBu_lt : B.getD (Q[hd]'hcond) 0 < F := (hABC _ hu_lt).2.1
      have hstB := hstA.1.relax_pres hu_mem1 hBu_lt (Or.inr (Or.inl rfl))
      wr_set st2 := bfs3Relax st1.1 st1.2 (B.getD (Q[hd]'hcond) 0)
      sep_step -- v := mem[pB + u]
      rw [hBu_get] at hv; subst hv
      sep_step from (F, st1.1, st1.2, q0, B.getD (Q[hd]'hcond) 0) -- tl := pushP(...)
      · -- Step C:
        have hQ2le := hstB.1.q_len_le
        have hV2len := hstB.1.vis_len
        have hu_mem2 : Q[hd]'hcond ∈ st2.2 := hstB.2.2.1 _ hu_mem1
        sep_step with hblk0 -- if mem[pBlockC + u] == 0
        · -- `blockC[u] = 0`: push `C[u]`
          rw [← List.getD_eq_getElem blockC 0 (by wr_omega)] at hblk0
          have hCu_get : C[Q[hd]'hcond]'(by wr_omega) = C.getD (Q[hd]'hcond) 0 := (List.getD_eq_getElem C 0 (by wr_omega)).symm
          have hCu_lt : C.getD (Q[hd]'hcond) 0 < F := (hABC _ hu_lt).2.2
          have hstC := hstB.1.relax_pres hu_mem2 hCu_lt (Or.inr (Or.inr ⟨hblk0, rfl⟩))
          wr_set st3 := bfs3Relax st2.1 st2.2 (C.getD (Q[hd]'hcond) 0)
          sep_step -- seq_assoc
          sep_step -- v := mem[pC + u]
          rw [hCu_get] at hv; subst hv
          sep_step from (F, st2.1, st2.2, q0, C.getD (Q[hd]'hcond) 0) -- tl := pushP(...)
          · have hinv3 : Bfs3Inv F A B C blockC start (hd + 1) st3.1 st3.2 := by
              refine ⟨hstC.1.vis_len, hstC.1.q_nodup, hstC.1.q_lt, hstC.1.vis_01, hstC.1.mem_iff,
                ?_, hstC.1.start_mem, hstC.1.reach, ?_⟩
              · have := hstC.2.2.1; have : Q.length ≤ st3.2.length := by
                  have h1 : Q.length ≤ st1.2.length := by dsimp only [st1, bfs3Relax]; split_ifs <;> simp
                  have h2 : st1.2.length ≤ st2.2.length := by dsimp only [st2, bfs3Relax]; split_ifs <;> simp
                  have h3 : st2.2.length ≤ st3.2.length := by dsimp only [st3, bfs3Relax]; split_ifs <;> simp
                  wr_omega
                wr_omega
              · intro x hx y hy
                have htake3 : st3.2.take (hd + 1) = Q.take hd ++ [Q[hd]'hcond] := by
                  have h1 : st1.2.take (hd + 1) = Q.take (hd + 1) := by
                    dsimp only [st1, bfs3Relax]; split_ifs
                    · exact List.take_append_of_le_length (by wr_omega)
                    · rfl
                  have h2 : st2.2.take (hd + 1) = st1.2.take (hd + 1) := by
                    have hle1 : hd + 1 ≤ st1.2.length := by dsimp only [st1, bfs3Relax]; split_ifs <;> simp <;> wr_omega
                    dsimp only [st2, bfs3Relax]; split_ifs
                    · exact List.take_append_of_le_length hle1
                    · rfl
                  have h3 : st3.2.take (hd + 1) = st2.2.take (hd + 1) := by
                    have hle2 : hd + 1 ≤ st2.2.length := by
                      have h1' : Q.length ≤ st1.2.length := by dsimp only [st1, bfs3Relax]; split_ifs <;> simp
                      dsimp only [st2, bfs3Relax]; split_ifs <;> simp <;> wr_omega
                    dsimp only [st3, bfs3Relax]; split_ifs
                    · exact List.take_append_of_le_length hle2
                    · rfl
                  rw [h3, h2, h1, htake_u]
                rw [htake3] at hx
                rcases List.mem_append.mp hx with hx | hx
                · exact hstC.1.done_closed x (by rw [hstC.2.2.2, hstB.2.2.2, hstA.2.2.2]; exact hx) y hy
                · rw [List.mem_singleton] at hx; subst hx
                  rcases hy with rfl | rfl | ⟨_, rfl⟩
                  · exact hstC.2.2.1 _ (hstB.2.2.1 _ hstA.2.1)
                  · exact hstC.2.2.1 _ hstB.2.1
                  · exact hstC.2.1
            sep_run
          · exact fun h0 => hstB.1.q_len_lt_of_unvis hCu_lt h0
        · -- `blockC[u] ≠ 0`: no C step
          rw [← List.getD_eq_getElem blockC 0 (by wr_omega)] at hblk0
          have hinv2 : Bfs3Inv F A B C blockC start (hd + 1) st2.1 st2.2 := by
            refine ⟨hstB.1.vis_len, hstB.1.q_nodup, hstB.1.q_lt, hstB.1.vis_01, hstB.1.mem_iff,
              ?_, hstB.1.start_mem, hstB.1.reach, ?_⟩
            · have h1 : Q.length ≤ st1.2.length := by dsimp only [st1, bfs3Relax]; split_ifs <;> simp
              have h2 : st1.2.length ≤ st2.2.length := by dsimp only [st2, bfs3Relax]; split_ifs <;> simp
              wr_omega
            · intro x hx y hy
              have htake2 : st2.2.take (hd + 1) = Q.take hd ++ [Q[hd]'hcond] := by
                have h1 : st1.2.take (hd + 1) = Q.take (hd + 1) := by
                  dsimp only [st1, bfs3Relax]; split_ifs
                  · exact List.take_append_of_le_length (by wr_omega)
                  · rfl
                have h2 : st2.2.take (hd + 1) = st1.2.take (hd + 1) := by
                  have hle1 : hd + 1 ≤ st1.2.length := by dsimp only [st1, bfs3Relax]; split_ifs <;> simp <;> wr_omega
                  dsimp only [st2, bfs3Relax]; split_ifs
                  · exact List.take_append_of_le_length hle1
                  · rfl
                rw [h2, h1, htake_u]
              rw [htake2] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hstB.1.done_closed x (by rw [hstB.2.2.2, hstA.2.2.2]; exact hx) y hy
              · rw [List.mem_singleton] at hx; subst hx
                rcases hy with rfl | rfl | ⟨hb, rfl⟩
                · exact hstB.2.2.1 _ hstA.2.1
                · exact hstB.2.1
                · exact (hblk0 hb).elim
          sep_run
      · exact fun h0 => hstA.1.q_len_lt_of_unvis hBu_lt h0
    · exact fun h0 => hinv.q_len_lt_of_unvis hAu_lt h0
  · have hhd_eq : hd = Q.length := by have := hinv.hd_le; wr_omega
    subst hhd_eq
    have hQle := hinv.q_len_le
    have hVlen := hinv.vis_len
    have hQfull : (Q ++ q0.drop Q.length).length = F := by simp; wr_omega
    sep_run
    · exact hinv.vis_01
    · exact hinv.finish_iff

/-! ## Section 2: Phase 2 marking, surviving edges, and `isCompEdge` -/

/-- Pure prefix for `lift_markRemPriv`: marks `isRemV[v] := 1` for `v < r` if `ownerVJ[v] > 0`
and `extArr[ownerVJ[v] - 1] = 0`. -/
def markRemPrivPrefix (ownerVJ extArr isRemV : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun acc v =>
    let ow := ownerVJ.getD v 0
    if 0 < ow ∧ extArr.getD (ow - 1) 0 = 0 then acc.set v 1 else acc) isRemV

theorem markRemPrivPrefix_succ (ownerVJ extArr isRemV : List ℕ) (r : ℕ) :
    markRemPrivPrefix ownerVJ extArr isRemV (r + 1) =
      let acc := markRemPrivPrefix ownerVJ extArr isRemV r
      let ow := ownerVJ.getD r 0
      if 0 < ow ∧ extArr.getD (ow - 1) 0 = 0 then acc.set r 1 else acc := by
  unfold markRemPrivPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem markRemPrivPrefix_length (ownerVJ extArr isRemV : List ℕ) (r : ℕ) :
    (markRemPrivPrefix ownerVJ extArr isRemV r).length = isRemV.length := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [markRemPrivPrefix_succ]
    dsimp only
    split_ifs
    · rw [List.length_set, ih]
    · exact ih

theorem markRemPrivPrefix_getD (ownerVJ extArr isRemV : List ℕ) (r v : ℕ) (hv : v < isRemV.length) :
    (markRemPrivPrefix ownerVJ extArr isRemV r).getD v 0 =
      if v < r ∧ 0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0 then 1
      else isRemV.getD v 0 := by
  induction r with
  | zero => simp [markRemPrivPrefix]
  | succ r ih =>
    rw [markRemPrivPrefix_succ]
    dsimp only
    have hlen := markRemPrivPrefix_length ownerVJ extArr isRemV r
    by_cases hvr : v = r
    · subst hvr
      split_ifs with h1 h2 h2
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv), List.getElem_set_self]
      · exact (h2 ⟨Nat.lt_succ_self v, h1⟩).elim
      · exact (h1 h2.2).elim
      · rw [ih, ite_eq_right (by wr_omega)]
    · have hiff : (v < r + 1 ∧ 0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0) ↔
          (v < r ∧ 0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0) := by wr_omega
      by_cases h1 : 0 < ownerVJ.getD r 0 ∧ extArr.getD (ownerVJ.getD r 0 - 1) 0 = 0
      · rw [ite_eq_left h1, List.getD_eq_getElem _ 0 (by rw [List.length_set, hlen]; exact hv),
          List.getElem_set_ne (Ne.symm hvr), ← List.getD_eq_getElem _ 0 (by rw [hlen]; exact hv), ih]
        by_cases hc : v < r ∧ 0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0
        · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc)]
      · rw [ite_eq_right h1, ih]
        by_cases hc : v < r ∧ 0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0
        · rw [ite_eq_left hc, ite_eq_left (hiff.mpr hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hiff.mp hc)]

/-- Pass 1 of `isRemV`: mark private vertices of remaining pieces (`ownerVJ[v] > 0 ∧ extArr[ow - 1] = 0`). -/
wram_def lift_markRemPriv (pOVJ, pExt, isRemV, nJ) {
  for v in 0 .. nJ {
    ow := mem[pOVJ + v]
    if ow {
      ef := mem[pExt + ow - 1]
      if ef == 0 {
        mem[isRemV + v] := 1
      }
    }
    ow := 0
    ef := 0
  }
  return 0
}

def lift_markRemPrivSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (ownerVJ, extArr, isRemV) args =>
    ⨆ (pOVJ : ℕ) (pExt : ℕ) (pRem : ℕ),
      ⌜args = [pOVJ, pExt, pRem, ownerVJ.length] ∧
        isRemV.length = ownerVJ.length ∧
        (∀ v < ownerVJ.length, ownerVJ.getD v 0 ≤ extArr.length) ∧
        pOVJ + ownerVJ.length < 2 ^ w ∧ pExt + extArr.length < 2 ^ w ∧
        pRem + ownerVJ.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pOVJ ownerVJ * Assn.list pExt extArr * Assn.list pRem isRemV
  post := fun (ownerVJ, extArr, isRemV) args _ =>
    ⨆ (pOVJ : ℕ) (pExt : ℕ) (pRem : ℕ),
      ⌜args = [pOVJ, pExt, pRem, ownerVJ.length]⌝ *
      Assn.list pOVJ ownerVJ * Assn.list pExt extArr *
      Assn.list pRem (markRemPrivPrefix ownerVJ extArr isRemV ownerVJ.length)

theorem lift_markRemPriv_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markRemPriv) :
    Meets w prog f ((lift_markRemPrivSpec w).withCost fun x _ => 55 * x.1.length + 25) := by
  sep_enter ⟨ownerVJ, extArr, isRemV⟩ with hRlen howB hfitOV hfitExt hfitR hw1
  sep_for fun v => ⟨[pOVJ, pExt, pRem, ownerVJ.length, v, 0, 0], v ≤ ownerVJ.length,
      45 * (ownerVJ.length - v) + 10,
      [Assn.list pOVJ ownerVJ, Assn.list pExt extArr,
       Assn.list pRem (markRemPrivPrefix ownerVJ extArr isRemV v)]⟩
  · have hacc_len := markRemPrivPrefix_length ownerVJ extArr isRemV v
    have how_le : ownerVJ[v]'(by wr_omega) ≤ extArr.length := by
      rw [← List.getD_eq_getElem ownerVJ 0 (by wr_omega)]; exact howB v hhi
    sep_step -- ow := mem[pOVJ + v]
    rw [markRemPrivPrefix_succ]
    dsimp only
    sep_step with how0 -- if ow
    · have how_d : ownerVJ.getD v 0 ≠ 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact how0
      sep_step -- seq_assoc
      sep_step -- ef := mem[pExt + ow - 1]
      sep_step with hef0 -- if ef == 0
      · rw [hef, ← List.getD_eq_getElem extArr 0 (by wr_omega), ← List.getD_eq_getElem ownerVJ 0 (by wr_omega)] at hef0
        have hc : 0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0 := ⟨by wr_omega, hef0⟩
        rw [ite_eq_left hc]
        sep_run
      · rw [hef, ← List.getD_eq_getElem extArr 0 (by wr_omega), ← List.getD_eq_getElem ownerVJ 0 (by wr_omega)] at hef0
        have hc : ¬ (0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0) := fun h => hef0 h.2
        rw [ite_eq_right hc]
        sep_run
    · have how_d : ownerVJ.getD v 0 = 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact how0
      have hc : ¬ (0 < ownerVJ.getD v 0 ∧ extArr.getD (ownerVJ.getD v 0 - 1) 0 = 0) := fun h => by wr_omega
      rw [ite_eq_right hc]
      sep_run
  · sep_run

/-- Pure prefix for `lift_markRemPorts`: for each `i < r`, if `extArr[i] = 0`, marks all terminals
of `portsList[i]` in `isRemV` with `1`. -/
def markRemPortsPrefix (portsList : List (List ℕ)) (extArr isRemV : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun acc i =>
    if extArr.getD i 0 = 0 then markListFun (portsList.getD i []) 1 acc else acc) isRemV

theorem markRemPortsPrefix_succ (portsList : List (List ℕ)) (extArr isRemV : List ℕ) (r : ℕ) :
    markRemPortsPrefix portsList extArr isRemV (r + 1) =
      let acc := markRemPortsPrefix portsList extArr isRemV r
      if extArr.getD r 0 = 0 then markListFun (portsList.getD r []) 1 acc else acc := by
  unfold markRemPortsPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem markRemPortsPrefix_length (portsList : List (List ℕ)) (extArr isRemV : List ℕ) (r : ℕ) :
    (markRemPortsPrefix portsList extArr isRemV r).length = isRemV.length := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [markRemPortsPrefix_succ]; dsimp only
    split_ifs
    · rw [markListFun_length, ih]
    · exact ih

theorem markRemPortsPrefix_getD (portsList : List (List ℕ)) (extArr isRemV : List ℕ) (r v : ℕ)
    (hv : v < isRemV.length) :
    (markRemPortsPrefix portsList extArr isRemV r).getD v 0 =
      if ∃ i < r, extArr.getD i 0 = 0 ∧ v ∈ portsList.getD i [] then 1 else isRemV.getD v 0 := by
  induction r with
  | zero => simp [markRemPortsPrefix]
  | succ r ih =>
    rw [markRemPortsPrefix_succ]
    dsimp only
    have hlen := markRemPortsPrefix_length portsList extArr isRemV r
    split_ifs with h0 h1 h1
    · rw [markListFun_getD _ _ _ v (by wr_omega)]
      by_cases hmem : v ∈ portsList.getD r []
      · rw [ite_eq_left hmem]
      · rw [ite_eq_right hmem, ih]
        obtain ⟨i, hi, he, hv'⟩ := h1
        have hir : i < r := by
          by_cases hir' : i = r
          · subst hir'; exact (hmem hv').elim
          · wr_omega
        rw [ite_eq_left ⟨i, hir, he, hv'⟩]
    · rw [markListFun_getD _ _ _ v (by wr_omega)]
      have hnot : v ∉ portsList.getD r [] := fun hm => h1 ⟨r, Nat.lt_succ_self r, h0, hm⟩
      rw [ite_eq_right hnot, ih, ite_eq_right (fun ⟨i, hi, he, hv'⟩ => h1 ⟨i, by wr_omega, he, hv'⟩)]
    · rw [ih]
      obtain ⟨i, hi, he, hv'⟩ := h1
      have hir : i < r := by
        by_cases hir' : i = r
        · subst hir'; exact (h0 he).elim
        · wr_omega
      rw [ite_eq_left ⟨i, hir, he, hv'⟩]
    · rw [ih, ite_eq_right (fun ⟨i, hi, he, hv'⟩ => h1 ⟨i, by wr_omega, he, hv'⟩)]

/-- Pass 2 of `isRemV`: for each `i < k`, if `extArr[i] = 0`, call `markListP` on `portsList[i]`. -/
wram_def lift_markRemPorts (markListP : ℕ) (pPorts, pExt, isRemV) {
  k := mem[pPorts]
  cur := pPorts + 1
  for i in 0 .. k {
    len := mem[cur]
    if mem[pExt + i] == 0 {
      tmp := markListP(cur, isRemV, 1)
      tmp := 0
    }
    cur := cur + 1 + len
    len := 0
  }
  return 0
}

def lift_markRemPortsSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ × List ℕ) where
  pre := fun (portsList, extArr, isRemV) args =>
    ⨆ (pPorts : ℕ) (pExt : ℕ) (pRem : ℕ),
      ⌜args = [pPorts, pExt, pRem] ∧
        portsList.length = extArr.length ∧
        (∀ ps ∈ portsList, ∀ u ∈ ps, u < isRemV.length) ∧
        pPorts + (encLists portsList).length < 2 ^ w ∧
        pExt + extArr.length < 2 ^ w ∧ pRem + isRemV.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pPorts (encLists portsList) * Assn.list pExt extArr * Assn.list pRem isRemV
  post := fun (portsList, extArr, isRemV) args _ =>
    ⨆ (pPorts : ℕ) (pExt : ℕ) (pRem : ℕ),
      ⌜args = [pPorts, pExt, pRem]⌝ *
      Assn.list pPorts (encLists portsList) * Assn.list pExt extArr *
      Assn.list pRem (markRemPortsPrefix portsList extArr isRemV portsList.length)

theorem lift_markRemPorts_meets {w : ℕ} {prog : Program} {f markListP : ℕ}
    (hp : prog.procs[f]? = some (lift_markRemPorts markListP))
    (hMark : Meets w prog markListP ((lift_markListSpec w).withCost fun x _ => 30 * x.1.length + 25)) :
    Meets w prog f ((lift_markRemPortsSpec w).withCost fun x _ => 75 * (encLists x.1).length + 35) := by
  sep_enter ⟨portsList, extArr, isRemV⟩ with hkLen hbound hfitP hfitE hfitR hw1
  have hlen_pl : (encLists portsList).length = 1 + (portsList.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hle_pl : portsList.length ≤ (portsList.flatMap encList).length := by
    have hgo : ∀ L : List (List ℕ), L.length ≤ (L.flatMap encList).length := fun L => by
      induction L with
      | nil => simp
      | cons ps rest ih =>
        rw [List.length_cons, List.flatMap_cons, List.length_append, encList, List.length_cons]; wr_omega
    exact hgo portsList
  have hremLen : ∀ i ≤ portsList.length,
      (encLists portsList).length =
        1 + ((portsList.take i).flatMap encList).length + ((portsList.drop i).flatMap encList).length := by
    intro i _
    have h1 : portsList = portsList.take i ++ portsList.drop i := (List.take_append_drop i portsList).symm
    conv_lhs => rw [encLists, List.length_cons, h1, List.flatMap_append, List.length_append]
    wr_omega
  have htake0 : ((portsList.take 0).flatMap encList).length = 0 := rfl
  sep_step -- k := mem[pPorts]
  change k = portsList.length at hk; subst hk
  sep_step -- cur := pPorts + 1
  sep_for fun i => ⟨[pPorts, pExt, pRem, portsList.length,
      pPorts + 1 + ((portsList.take i).flatMap encList).length, i, 0, 0],
      i ≤ portsList.length,
      65 * ((portsList.flatMap encList).length - ((portsList.take i).flatMap encList).length) + 10,
      [Assn.list pPorts (encLists portsList), Assn.list pExt extArr,
       Assn.list pRem (markRemPortsPrefix portsList extArr isRemV i)]⟩
  · have hsplit : encLists portsList =
        (portsList.length :: (portsList.take i).flatMap encList) ++
        (encList (portsList[i]'hhi) ++ (portsList.drop (i + 1)).flatMap encList) := by
      have hpl : portsList = portsList.take i ++ portsList[i]'hhi :: portsList.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hhi, List.take_append_drop]
      rw [encLists, List.cons_append]
      congr 1; conv_lhs => rw [hpl]; rw [List.flatMap_append, List.flatMap_cons]
    have hdrop_eq : ((portsList.drop i).flatMap encList).length =
        (encList (portsList[i]'hhi)).length + ((portsList.drop (i + 1)).flatMap encList).length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
    have htake_succ : ((portsList.take (i + 1)).flatMap encList).length =
        ((portsList.take i).flatMap encList).length + (encList (portsList[i]'hhi)).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append]
    have htake_le : ((portsList.take (i + 1)).flatMap encList).length ≤ (portsList.flatMap encList).length := by
      have := hremLen (i + 1) (by wr_omega); wr_omega
    have hfit_i : pPorts + 1 + ((portsList.take i).flatMap encList).length +
        (encList (portsList[i]'hhi)).length < 2 ^ w := by
      have := hremLen i (by wr_omega); wr_omega
    have hacc_len := markRemPortsPrefix_length portsList extArr isRemV i
    have hgetD_i : portsList.getD i [] = portsList[i]'hhi := List.getD_eq_getElem _ _ hhi
    have hcost_enc : (encList (portsList[i]'hhi)).length = (portsList[i]'hhi).length + 1 := by
      simp [encList]
    have haddr : pPorts + (((portsList.take i).flatMap encList).length + 1) =
        pPorts + 1 + ((portsList.take i).flatMap encList).length := by wr_omega
    sep_apply (congrArg (Assn.list pPorts) hsplit)
    sep_apply Assn.list_append pPorts (portsList.length :: (portsList.take i).flatMap encList)
      (encList (portsList[i]'hhi) ++ (portsList.drop (i + 1)).flatMap encList)
    rw [haddr]
    sep_apply Assn.list_append (pPorts + 1 + ((portsList.take i).flatMap encList).length)
      (encList (portsList[i]'hhi)) ((portsList.drop (i + 1)).flatMap encList)
    sep_step -- len := mem[cur]
    change len = (portsList[i]'hhi).length at hlen; subst hlen
    rw [markRemPortsPrefix_succ, hgetD_i]
    dsimp only
    sep_step with he0 -- if mem[pExt + i] == 0
    · rw [← List.getD_eq_getElem extArr 0 (by wr_omega)] at he0
      rw [ite_eq_left he0]
      sep_step -- seq_assoc
      sep_step from (portsList[i]'hhi, markRemPortsPrefix portsList extArr isRemV i, 1)
      · sep_apply (Assn.list_append (pPorts + 1 + ((portsList.take i).flatMap encList).length)
          (encList (portsList[i]'hhi)) ((portsList.drop (i + 1)).flatMap encList)).symm
        rw [← haddr]
        sep_apply (Assn.list_append pPorts (portsList.length :: (portsList.take i).flatMap encList)
          (encList (portsList[i]'hhi) ++ (portsList.drop (i + 1)).flatMap encList)).symm
        sep_apply (congrArg (Assn.list pPorts) hsplit.symm)
        sep_run
      · rw [hacc_len]; exact hbound _ (List.getElem_mem hhi)
    · rw [← List.getD_eq_getElem extArr 0 (by wr_omega)] at he0
      rw [ite_eq_right he0]
      sep_apply (Assn.list_append (pPorts + 1 + ((portsList.take i).flatMap encList).length)
        (encList (portsList[i]'hhi)) ((portsList.drop (i + 1)).flatMap encList)).symm
      rw [← haddr]
      sep_apply (Assn.list_append pPorts (portsList.length :: (portsList.take i).flatMap encList)
        (encList (portsList[i]'hhi) ++ (portsList.drop (i + 1)).flatMap encList)).symm
      sep_apply (congrArg (Assn.list pPorts) hsplit.symm)
      sep_run
  · rw [List.take_length]
    sep_run

/-! ### Phase 2 cell marking (`lift_markOneCellRem`, `lift_markCellsRem`) -/

/-- Pure helper: scan `verts` of a cell to check if any `v < nJ` has `isRemV[v] ≠ 0` and
`seenPort[v] ≠ stamp`. -/
def scanCellVertsRem (verts isRemV seenPort : List ℕ) (nJ stamp : ℕ) : Bool :=
  verts.any fun v => decide (v < nJ ∧ isRemV.getD v 0 ≠ 0 ∧ seenPort.getD v 0 ≠ stamp)

/-- Pure helper: scan `edges` of a cell to check if any `e` has `capKind[e] = 1`. -/
def scanCellEdgesRem (edges capKind : List ℕ) : Bool :=
  edges.any fun e => decide (capKind.getD e 0 = 1)

/-- Pure cell-mark classifier matching `lift_markOneCellRem`. -/
def cellMeetsRemList (c : Cell) (capKind isRemV : List ℕ) (nJ : ℕ) : Bool :=
  decide ((∃ v ∈ c.verts, v < nJ ∧ isRemV.getD v 0 ≠ 0 ∧ v ∉ c.ports) ∨
    (∃ e ∈ c.edges, capKind.getD e 0 = 1))

theorem scanCellVertsRem_take_succ {verts isRemV seenPort : List ℕ} {nJ stamp i : ℕ}
    (hi : i < verts.length) :
    scanCellVertsRem (verts.take (i + 1)) isRemV seenPort nJ stamp =
      (scanCellVertsRem (verts.take i) isRemV seenPort nJ stamp ||
       decide (verts[i]'hi < nJ ∧ isRemV.getD (verts[i]'hi) 0 ≠ 0 ∧
         seenPort.getD (verts[i]'hi) 0 ≠ stamp)) := by
  unfold scanCellVertsRem
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.any_append]
  simp

theorem scanCellEdgesRem_take_succ {edges capKind : List ℕ} {i : ℕ} (hi : i < edges.length) :
    scanCellEdgesRem (edges.take (i + 1)) capKind =
      (scanCellEdgesRem (edges.take i) capKind || decide (capKind.getD (edges[i]'hi) 0 = 1)) := by
  unfold scanCellEdgesRem
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.any_append]
  simp

/-- Scan one encoded `Cell` at `pCell`: stamp its terminals with `stamp` in `seenPort`, check
whether it contains a non-terminal `isRemV` vertex `< nJ` or a `capKind = 1` edge, and if so mark
all its terminals in `isMark`. Returns `pCell + c.encode.length`. -/
wram_def lift_markOneCellRem (markListP : ℕ) (pCell, pCapKind, isRemV, isMark, seenPort, stamp, nJ) {
  lp := mem[pCell]
  tmp := markListP(pCell, seenPort, stamp)
  tmp := 0
  pV := pCell + 1 + lp
  lv := mem[pV]
  hit := 0
  for i in 0 .. lv {
    v := mem[pV + 1 + i]
    if v < nJ {
      if mem[isRemV + v] {
        if mem[seenPort + v] == stamp {
          hit := hit
        } else {
          hit := 1
        }
      }
    }
    v := 0
  }
  pE := pV + 1 + lv
  le := mem[pE]
  for j in 0 .. le {
    e := mem[pE + 1 + j]
    if mem[pCapKind + e] == 1 {
      hit := 1
    }
    e := 0
  }
  if hit {
    tmp := markListP(pCell, isMark, 1)
    tmp := 0
  }
  return pE + 1 + le + 1
}

def lift_markOneCellRemSpec (w : ℕ) :
    Spec (Cell × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (c, rest, capKind, isRemV, isMark, seenPort, stamp, nJ) args =>
    ⨆ (pCell : ℕ) (pCK : ℕ) (pRem : ℕ) (pMark : ℕ) (pSeen : ℕ),
      ⌜args = [pCell, pCK, pRem, pMark, pSeen, stamp, nJ] ∧
        isRemV.length = nJ ∧
        (∀ p ∈ c.ports, p < isMark.length ∧ p < seenPort.length) ∧
        (∀ v ∈ c.verts, v < seenPort.length) ∧
        (∀ e ∈ c.edges, e < capKind.length) ∧
        (∀ v < seenPort.length, seenPort.getD v 0 < stamp) ∧
        stamp < 2 ^ w ∧
        pCell + c.encode.length < 2 ^ w ∧
        pCK + capKind.length < 2 ^ w ∧ pRem + nJ < 2 ^ w ∧
        pMark + isMark.length < 2 ^ w ∧ pSeen + seenPort.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCell (c.encode ++ rest) * Assn.list pCK capKind * Assn.list pRem isRemV *
      Assn.list pMark isMark * Assn.list pSeen seenPort
  post := fun (c, rest, capKind, isRemV, isMark, seenPort, stamp, nJ) args ret =>
    ⨆ (pCell : ℕ) (pCK : ℕ) (pRem : ℕ) (pMark : ℕ) (pSeen : ℕ),
      let seen' := markListFun c.ports stamp seenPort
      let isMark' := if cellMeetsRemList c capKind isRemV nJ then markListFun c.ports 1 isMark else isMark
      ⌜args = [pCell, pCK, pRem, pMark, pSeen, stamp, nJ] ∧ ret = pCell + c.encode.length⌝ *
      Assn.list pCell (c.encode ++ rest) * Assn.list pCK capKind * Assn.list pRem isRemV *
      Assn.list pMark isMark' * Assn.list pSeen seen'

set_option maxHeartbeats 400000 in
theorem lift_markOneCellRem_meets {w : ℕ} {prog : Program} {f markListP : ℕ}
    (hp : prog.procs[f]? = some (lift_markOneCellRem markListP))
    (hMark : Meets w prog markListP ((lift_markListSpec w).withCost fun x _ => 30 * x.1.length + 25)) :
    Meets w prog f ((lift_markOneCellRemSpec w).withCost fun x _ =>
      120 * x.1.encode.length + 100) := by
  sep_enter ⟨c, rest, capKind, isRemV, isMark, seenPort, stamp, nJ⟩
    with hRlen hpB hvB heB hseenLt hstFit hfitC hfitCK hfitR hfitM hfitS hw1
  have hc_eq : c.encode ++ rest =
      encList c.ports ++ (encList c.verts ++ (encList c.edges ++ (c.face :: rest))) := by
    simp [Cell.encode, List.append_assoc]
  have hc_len : c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
    simp [Cell.encode, encList]; wr_omega
  have hlp_enc : (encList c.ports).length = c.ports.length + 1 := by simp [encList]
  have hlv_enc : (encList c.verts).length = c.verts.length + 1 := by simp [encList]
  have hle_enc : (encList c.edges).length = c.edges.length + 1 := by simp [encList]
  sep_apply (congrArg (Assn.list pCell) hc_eq)
  sep_apply Assn.list_append pCell (encList c.ports) (encList c.verts ++ (encList c.edges ++ (c.face :: rest)))
  sep_apply Assn.list_append (pCell + (encList c.ports).length) (encList c.verts) (encList c.edges ++ (c.face :: rest))
  sep_apply Assn.list_append (pCell + (encList c.ports).length + (encList c.verts).length) (encList c.edges) (c.face :: rest)
  have hgetP0 : (encList c.ports)[0]'(by simp [encList]) = c.ports.length := rfl
  have hgetV0 : (encList c.verts)[0]'(by simp [encList]) = c.verts.length := rfl
  have hgetE0 : (encList c.edges)[0]'(by simp [encList]) = c.edges.length := rfl
  sep_step -- lp := mem[pCell]
  change lp = c.ports.length at hlp; subst hlp
  wr_set seen' := markListFun c.ports stamp seenPort
  have hseen'_len : seen'.length = seenPort.length := markListFun_length _ _ _
  sep_step from (c.ports, seenPort, stamp) -- tmp := markListP(pCell, seenPort, stamp)
  · sep_step -- tmp := 0
    sep_step -- pV := pCell + 1 + lp
    have hpV_eq : pV = pCell + (encList c.ports).length := by wr_omega
    subst hpV_eq
    sep_step -- lv := mem[pV]
    change lv = c.verts.length at hlv; subst hlv
    sep_step -- hit := 0
    -- Loop 1: scan `c.verts`
    sep_for fun i =>
        let hv := scanCellVertsRem (c.verts.take i) isRemV seen' nJ stamp
        ⟨[pCell, pCK, pRem, pMark, pSeen, stamp, nJ, c.ports.length, 0,
          pCell + (encList c.ports).length, c.verts.length, hv.toNat, i, 0, 0, 0, 0, 0],
        i ≤ c.verts.length,
        55 * (c.verts.length - i) + 65 * c.edges.length + 35 * c.ports.length + 75,
        [Assn.list pCell (encList c.ports),
         Assn.list (pCell + (encList c.ports).length) (encList c.verts),
         Assn.list (pCell + (encList c.ports).length + (encList c.verts).length) (encList c.edges),
         Assn.list (pCell + (encList c.ports).length + (encList c.verts).length + (encList c.edges).length) (c.face :: rest),
         Assn.list pCK capKind, Assn.list pRem isRemV, Assn.list pMark isMark, Assn.list pSeen seen']⟩
    · have hv_seen : c.verts[i]'hhi < seen'.length := by rw [hseen'_len]; exact hvB _ (List.getElem_mem hhi)
      sep_step -- v := mem[pV + 1 + i]
      change v = c.verts[i]'hhi at hv; subst hv
      rw [scanCellVertsRem_take_succ hhi]
      sep_step with hvlt -- if v < nJ
      · sep_step with hremv -- if mem[isRemV + v]
        · rw [← List.getD_eq_getElem isRemV 0 (by wr_omega)] at hremv
          sep_step with hst -- if mem[seenPort + v] == stamp
          · rw [← List.getD_eq_getElem seen' 0 (by wr_omega)] at hst
            have hdec : decide (c.verts[i]'hhi < nJ ∧ isRemV.getD (c.verts[i]'hhi) 0 ≠ 0 ∧
                seen'.getD (c.verts[i]'hhi) 0 ≠ stamp) = false :=
              decide_eq_false fun h => h.2.2 hst
            rw [hdec, Bool.or_false]
            sep_run
          · rw [← List.getD_eq_getElem seen' 0 (by wr_omega)] at hst
            have hdec : decide (c.verts[i]'hhi < nJ ∧ isRemV.getD (c.verts[i]'hhi) 0 ≠ 0 ∧
                seen'.getD (c.verts[i]'hhi) 0 ≠ stamp) = true :=
              decide_eq_true ⟨hvlt, hremv, hst⟩
            rw [hdec, Bool.or_true]
            sep_run
        · rw [← List.getD_eq_getElem isRemV 0 (by wr_omega)] at hremv
          have hdec : decide (c.verts[i]'hhi < nJ ∧ isRemV.getD (c.verts[i]'hhi) 0 ≠ 0 ∧
              seen'.getD (c.verts[i]'hhi) 0 ≠ stamp) = false :=
            decide_eq_false fun h => h.2.1 hremv
          rw [hdec, Bool.or_false]
          sep_run
      · have hdec : decide (c.verts[i]'hhi < nJ ∧ isRemV.getD (c.verts[i]'hhi) 0 ≠ 0 ∧
            seen'.getD (c.verts[i]'hhi) 0 ≠ stamp) = false :=
          decide_eq_false fun h => by wr_omega
        rw [hdec, Bool.or_false]
        sep_run
    · rw [List.take_length]
      wr_set hitV := scanCellVertsRem c.verts isRemV seen' nJ stamp
      sep_step -- pE := pV + 1 + lv
      have hpE_eq : pE = pCell + (encList c.ports).length + (encList c.verts).length := by wr_omega
      subst hpE_eq
      sep_step -- le := mem[pE]
      change le = c.edges.length at hle; subst hle
      -- Loop 2: scan `c.edges`
      sep_for fun j =>
          let htot := hitV || scanCellEdgesRem (c.edges.take j) capKind
          ⟨[pCell, pCK, pRem, pMark, pSeen, stamp, nJ, c.ports.length, 0,
            pCell + (encList c.ports).length, c.verts.length, htot.toNat, c.verts.length, 0,
            pCell + (encList c.ports).length + (encList c.verts).length, c.edges.length, j, 0],
          j ≤ c.edges.length,
          45 * (c.edges.length - j) + 35 * c.ports.length + 45,
          [Assn.list pCell (encList c.ports),
           Assn.list (pCell + (encList c.ports).length) (encList c.verts),
           Assn.list (pCell + (encList c.ports).length + (encList c.verts).length) (encList c.edges),
           Assn.list (pCell + (encList c.ports).length + (encList c.verts).length + (encList c.edges).length) (c.face :: rest),
           Assn.list pCK capKind, Assn.list pRem isRemV, Assn.list pMark isMark, Assn.list pSeen seen']⟩
      · have he_lt : c.edges[j]'hhi < capKind.length := heB _ (List.getElem_mem hhi)
        sep_step -- e := mem[pE + 1 + j]
        change e = c.edges[j]'hhi at he; subst he
        rw [scanCellEdgesRem_take_succ hhi]
        sep_step with hck1 -- if mem[pCapKind + e] == 1
        · rw [← List.getD_eq_getElem capKind 0 (by wr_omega)] at hck1
          have hdec : decide (capKind.getD (c.edges[j]'hhi) 0 = 1) = true := decide_eq_true hck1
          rw [hdec, Bool.or_true, Bool.or_true]
          sep_run
        · rw [← List.getD_eq_getElem capKind 0 (by wr_omega)] at hck1
          have hdec : decide (capKind.getD (c.edges[j]'hhi) 0 = 1) = false := decide_eq_false hck1
          rw [hdec, Bool.or_false]
          sep_run
      · rw [List.take_length]
        have hhit_eq : (hitV || scanCellEdgesRem c.edges capKind) = cellMeetsRemList c capKind isRemV nJ := by
          apply Bool.eq_iff_iff.mpr
          simp only [hitV, scanCellVertsRem, scanCellEdgesRem, cellMeetsRemList,
            Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
          refine or_congr ⟨?_, ?_⟩ Iff.rfl
          · rintro ⟨v, hv, hlt, hrv, hns⟩
            refine ⟨v, hv, hlt, hrv, fun hvp => hns ?_⟩
            have hvs := hvB v hv
            rw [markListFun_getD _ _ _ v hvs, ite_eq_left hvp]
          · rintro ⟨v, hv, hlt, hrv, hnvp⟩
            refine ⟨v, hv, hlt, hrv, ?_⟩
            have hvs := hvB v hv
            rw [markListFun_getD _ _ _ v hvs, ite_eq_right hnvp]
            have := hseenLt v hvs; wr_omega
        rw [hhit_eq]
        sep_step with hhit -- if hit
        · have htrue : cellMeetsRemList c capKind isRemV nJ = true := by
            cases hc : cellMeetsRemList c capKind isRemV nJ <;> simp [hc] at hhit ⊢
          sep_step -- seq_assoc
          sep_step from (c.ports, isMark, 1) -- tmp := markListP(pCell, isMark, 1)
          sep_apply (Assn.list_append (pCell + (encList c.ports).length + (encList c.verts).length)
            (encList c.edges) (c.face :: rest)).symm
          sep_apply (Assn.list_append (pCell + (encList c.ports).length)
            (encList c.verts) (encList c.edges ++ (c.face :: rest))).symm
          sep_apply (Assn.list_append pCell (encList c.ports)
            (encList c.verts ++ (encList c.edges ++ (c.face :: rest)))).symm
          sep_apply (congrArg (Assn.list pCell) hc_eq.symm)
          sep_run
        · have hfalse : cellMeetsRemList c capKind isRemV nJ = false := by
            cases hc : cellMeetsRemList c capKind isRemV nJ <;> simp [hc] at hhit ⊢
          sep_apply (Assn.list_append (pCell + (encList c.ports).length + (encList c.verts).length)
            (encList c.edges) (c.face :: rest)).symm
          sep_apply (Assn.list_append (pCell + (encList c.ports).length)
            (encList c.verts) (encList c.edges ++ (c.face :: rest))).symm
          sep_apply (Assn.list_append pCell (encList c.ports)
            (encList c.verts ++ (encList c.edges ++ (c.face :: rest)))).symm
          sep_apply (congrArg (Assn.list pCell) hc_eq.symm)
          sep_run
      · simp [scanCellEdgesRem]

/-- Pure fold for `lift_markCellsRem` across the first `r` cells of `cells`. -/
def markCellsRemPrefix (cells : List Cell) (capKind isRemV isMark seenPort : List ℕ)
    (nJ r : ℕ) : List ℕ × List ℕ :=
  (List.range r).foldl (fun (acc : List ℕ × List ℕ) i =>
    let c := cells.getD i ⟨[], [], [], 0⟩
    let seen' := markListFun c.ports (i + 1) acc.2
    let isMark' := if cellMeetsRemList c capKind isRemV nJ then markListFun c.ports 1 acc.1 else acc.1
    (isMark', seen')) (isMark, seenPort)

theorem markCellsRemPrefix_succ (cells : List Cell) (capKind isRemV isMark seenPort : List ℕ)
    (nJ r : ℕ) :
    markCellsRemPrefix cells capKind isRemV isMark seenPort nJ (r + 1) =
      let prev := markCellsRemPrefix cells capKind isRemV isMark seenPort nJ r
      let c := cells.getD r ⟨[], [], [], 0⟩
      (if cellMeetsRemList c capKind isRemV nJ then markListFun c.ports 1 prev.1 else prev.1,
       markListFun c.ports (r + 1) prev.2) := by
  unfold markCellsRemPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem markCellsRemPrefix_props (cells : List Cell) (capKind isRemV isMark seenPort : List ℕ)
    (nJ : ℕ) (hseen0 : ∀ v < seenPort.length, seenPort.getD v 0 = 0) :
    ∀ r,
      let res := markCellsRemPrefix cells capKind isRemV isMark seenPort nJ r
      res.1.length = isMark.length ∧ res.2.length = seenPort.length ∧
      (∀ v < seenPort.length, res.2.getD v 0 ≤ r) ∧
      (∀ v < isMark.length, res.1.getD v 0 =
        if ∃ i < r, cellMeetsRemList (cells.getD i ⟨[], [], [], 0⟩) capKind isRemV nJ = true ∧
            v ∈ (cells.getD i ⟨[], [], [], 0⟩).ports
        then 1 else isMark.getD v 0) := by
  intro r
  induction r with
  | zero =>
    refine ⟨rfl, rfl, fun v hv => by unfold markCellsRemPrefix; rw [List.range_zero, List.foldl_nil, hseen0 v hv],
      fun v _ => by simp [markCellsRemPrefix]⟩
  | succ r ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [markCellsRemPrefix_succ]
    dsimp only
    wr_set prev := markCellsRemPrefix cells capKind isRemV isMark seenPort nJ r
    wr_set c := cells.getD r ⟨[], [], [], 0⟩
    refine ⟨by split_ifs <;> simp [markListFun_length, h1],
      by rw [markListFun_length]; exact h2,
      fun v hv => by
        rw [markListFun_getD _ _ _ v (by wr_omega)]
        split_ifs
        · exact le_rfl
        · exact Nat.le_succ_of_le (h3 v hv),
      fun v hv => ?_⟩
    by_cases hcr : cellMeetsRemList c capKind isRemV nJ = true
    · rw [ite_eq_left hcr, markListFun_getD _ _ _ v (by wr_omega)]
      by_cases hvp : v ∈ c.ports
      · rw [ite_eq_left hvp, ite_eq_left ⟨r, Nat.lt_succ_self r, hcr, hvp⟩]
      · rw [ite_eq_right hvp, h4 v hv]
        by_cases hex : ∃ i < r, cellMeetsRemList (cells.getD i ⟨[], [], [], 0⟩) capKind isRemV nJ = true ∧
            v ∈ (cells.getD i ⟨[], [], [], 0⟩).ports
        · obtain ⟨i, hi, hci, hvpi⟩ := hex
          rw [ite_eq_left ⟨i, hi, hci, hvpi⟩, ite_eq_left ⟨i, by wr_omega, hci, hvpi⟩]
        · rw [ite_eq_right hex, ite_eq_right]
          rintro ⟨i, hi, hci, hvpi⟩
          by_cases hir : i = r
          · subst hir; exact hvp hvpi
          · exact hex ⟨i, by wr_omega, hci, hvpi⟩
    · rw [ite_eq_right hcr, h4 v hv]
      by_cases hex : ∃ i < r, cellMeetsRemList (cells.getD i ⟨[], [], [], 0⟩) capKind isRemV nJ = true ∧
          v ∈ (cells.getD i ⟨[], [], [], 0⟩).ports
      · obtain ⟨i, hi, hci, hvpi⟩ := hex
        rw [ite_eq_left ⟨i, hi, hci, hvpi⟩, ite_eq_left ⟨i, by wr_omega, hci, hvpi⟩]
      · rw [ite_eq_right hex, ite_eq_right]
        rintro ⟨i, hi, hci, hvpi⟩
        by_cases hir : i = r
        · subst hir; exact hcr hci
        · exact hex ⟨i, by wr_omega, hci, hvpi⟩

/-- Scan all `numCells` encoded cells starting at `pCells`, marking terminals of every cell meeting
a remaining piece in `isMark`. -/
wram_def lift_markCellsRem (markOneP : ℕ) (pCells, numCells, pCapKind, isRemV, isMark, seenPort, nJ) {
  cur := pCells
  for i in 0 .. numCells {
    cur := markOneP(cur, pCapKind, isRemV, isMark, seenPort, i + 1, nJ)
    cur := cur
  }
  return cur
}

def lift_markCellsRemSpec (w : ℕ) :
    Spec (List Cell × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cells, rest, capKind, isRemV, isMark, seenPort, nJ) args =>
    ⨆ (pCells : ℕ) (pCK : ℕ) (pRem : ℕ) (pMark : ℕ) (pSeen : ℕ),
      ⌜args = [pCells, cells.length, pCK, pRem, pMark, pSeen, nJ] ∧
        isRemV.length = nJ ∧
        (∀ c ∈ cells, (∀ p ∈ c.ports, p < isMark.length ∧ p < seenPort.length) ∧
          (∀ v ∈ c.verts, v < seenPort.length) ∧ (∀ e ∈ c.edges, e < capKind.length)) ∧
        (∀ v < seenPort.length, seenPort.getD v 0 = 0) ∧
        cells.length + 1 < 2 ^ w ∧
        pCells + (cells.flatMap Cell.encode).length < 2 ^ w ∧
        pCK + capKind.length < 2 ^ w ∧ pRem + nJ < 2 ^ w ∧
        pMark + isMark.length < 2 ^ w ∧ pSeen + seenPort.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pCells (cells.flatMap Cell.encode ++ rest) * Assn.list pCK capKind *
      Assn.list pRem isRemV * Assn.list pMark isMark * Assn.list pSeen seenPort
  post := fun (cells, rest, capKind, isRemV, isMark, seenPort, nJ) args ret =>
    ⨆ (pCells : ℕ) (pCK : ℕ) (pRem : ℕ) (pMark : ℕ) (pSeen : ℕ),
      let res := markCellsRemPrefix cells capKind isRemV isMark seenPort nJ cells.length
      ⌜args = [pCells, cells.length, pCK, pRem, pMark, pSeen, nJ] ∧
        ret = pCells + (cells.flatMap Cell.encode).length⌝ *
      Assn.list pCells (cells.flatMap Cell.encode ++ rest) * Assn.list pCK capKind *
      Assn.list pRem isRemV * Assn.list pMark res.1 * Assn.list pSeen res.2

theorem lift_markCellsRem_meets {w : ℕ} {prog : Program} {f markOneP : ℕ}
    (hp : prog.procs[f]? = some (lift_markCellsRem markOneP))
    (hOne : Meets w prog markOneP ((lift_markOneCellRemSpec w).withCost fun x _ =>
      120 * x.1.encode.length + 100)) :
    Meets w prog f ((lift_markCellsRemSpec w).withCost fun x _ =>
      150 * (x.1.flatMap Cell.encode).length + 140 * x.1.length + 40) := by
  sep_enter ⟨cells, rest, capKind, isRemV, isMark, seenPort, nJ⟩
    with hRlen hcellsB hseen0 hclFit hfitC hfitCK hfitR hfitM hfitS hw1
  have htake0 : ((cells.take 0).flatMap Cell.encode).length = 0 := rfl
  have hremLen : ∀ i ≤ cells.length,
      (cells.flatMap Cell.encode).length =
        ((cells.take i).flatMap Cell.encode).length + ((cells.drop i).flatMap Cell.encode).length := by
    intro i _
    have h1 : cells = cells.take i ++ cells.drop i := (List.take_append_drop i cells).symm
    conv_lhs => rw [h1, List.flatMap_append, List.length_append]
  sep_step -- cur := pCells
  sep_for fun i =>
      let res := markCellsRemPrefix cells capKind isRemV isMark seenPort nJ i
      ⟨[pCells, cells.length, pCK, pRem, pMark, pSeen, nJ,
        pCells + ((cells.take i).flatMap Cell.encode).length, i],
      i ≤ cells.length,
      140 * ((cells.flatMap Cell.encode).length - ((cells.take i).flatMap Cell.encode).length) +
        130 * (cells.length - i) + 15,
      [Assn.list pCells (cells.flatMap Cell.encode ++ rest), Assn.list pCK capKind,
       Assn.list pRem isRemV, Assn.list pMark res.1, Assn.list pSeen res.2]⟩
  · have hsplit : cells.flatMap Cell.encode ++ rest =
        (cells.take i).flatMap Cell.encode ++
        ((cells[i]'hhi).encode ++ ((cells.drop (i + 1)).flatMap Cell.encode ++ rest)) := by
      have hpl : cells = cells.take i ++ cells[i]'hhi :: cells.drop (i + 1) := by
        rw [← List.drop_eq_getElem_cons hhi, List.take_append_drop]
      conv_lhs => rw [hpl]
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc, List.append_assoc]
    have htake_succ : ((cells.take (i + 1)).flatMap Cell.encode).length =
        ((cells.take i).flatMap Cell.encode).length + (cells[i]'hhi).encode.length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_append]
    have htake_le : ((cells.take (i + 1)).flatMap Cell.encode).length ≤ (cells.flatMap Cell.encode).length := by
      have := hremLen (i + 1) (by wr_omega); wr_omega
    have hfit_i : pCells + ((cells.take i).flatMap Cell.encode).length + (cells[i]'hhi).encode.length < 2 ^ w := by
      wr_omega
    obtain ⟨hmLen, hsLen, hseenLe, _⟩ := markCellsRemPrefix_props cells capKind isRemV isMark seenPort nJ hseen0 i
    obtain ⟨hpBi, hvBi, heBi⟩ := hcellsB _ (List.getElem_mem hhi)
    have hgetD_i : cells.getD i ⟨[], [], [], 0⟩ = cells[i]'hhi := List.getD_eq_getElem _ _ hhi
    sep_apply (congrArg (Assn.list pCells) hsplit)
    sep_apply Assn.list_append pCells ((cells.take i).flatMap Cell.encode)
      ((cells[i]'hhi).encode ++ ((cells.drop (i + 1)).flatMap Cell.encode ++ rest))
    sep_step from (cells[i]'hhi, (cells.drop (i + 1)).flatMap Cell.encode ++ rest, capKind, isRemV,
      (markCellsRemPrefix cells capKind isRemV isMark seenPort nJ i).1,
      (markCellsRemPrefix cells capKind isRemV isMark seenPort nJ i).2, i + 1, nJ)
    · sep_apply (Assn.list_append pCells ((cells.take i).flatMap Cell.encode)
        ((cells[i]'hhi).encode ++ ((cells.drop (i + 1)).flatMap Cell.encode ++ rest))).symm
      sep_apply (congrArg (Assn.list pCells) hsplit.symm)
      rw [markCellsRemPrefix_succ, hgetD_i]
      rw [Nat.add_assoc, ← htake_succ] at hcur; subst hcur
      sep_run
    · exact fun v hv => by have := hseenLe v (by wr_omega); wr_omega
  · rw [List.take_length]
    sep_run

/-! ### Phase 2 outer-boundary cycle, surviving-edge, component-edge, and `t1Comp` procedures -/

/-- Pure `k`-step outer-boundary cycle marking function for `lift_markOuterRim`. -/
def markOuterRimSteps (t0 t1 t2 : List ℕ) (start : ℕ) (isOuter : List ℕ) : ℕ → ℕ × List ℕ
  | 0 => (start, isOuter)
  | n + 1 =>
    let (z, arr) := markOuterRimSteps t0 t1 t2 start isOuter n
    let t0z := t0.getD z 0
    let t2z := t2.getD z 0
    let t0t2z := t0.getD t2z 0
    let arr' := (((arr.set z 1).set t0z 1).set t2z 1).set t0t2z 1
    (t1.getD t0z 0, arr')

theorem markOuterRimSteps_length (t0 t1 t2 : List ℕ) (start : ℕ) (isOuter : List ℕ) (n : ℕ) :
    (markOuterRimSteps t0 t1 t2 start isOuter n).2.length = isOuter.length := by
  induction n with
  | zero => rfl
  | succ n ih => simp [markOuterRimSteps, ih]

theorem markOuterRimSteps_pos (M : Map) (start : Fin M.F) (isOuter : List ℕ) :
    ∀ n : ℕ,
      (markOuterRimSteps (List.ofFn fun x => (M.t0 x : ℕ))
        (List.ofFn fun x => (M.t1 x : ℕ)) (List.ofFn fun x => (M.t2 x : ℕ)) start.1 isOuter n).1 =
        (M.faceStep^[n] start).1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [markOuterRimSteps, ih, Function.iterate_succ_apply']
    have h0 : (List.ofFn fun x : Fin M.F => (M.t0 x : ℕ)).getD (M.faceStep^[n] start).1 0 =
        (M.t0 (M.faceStep^[n] start)).1 := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [h0, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl

open Classical in
theorem markOuterRimSteps_getD (M : Map) (hM : M.IsClosed) (start : Fin M.F) :
    ∀ n (x : Fin M.F),
      (markOuterRimSteps (List.ofFn fun z => (M.t0 z : ℕ))
        (List.ofFn fun z => (M.t1 z : ℕ)) (List.ofFn fun z => (M.t2 z : ℕ))
        start.1 (List.replicate M.F 0) n).2.getD x.1 0 =
        if ∃ k < n, M.SameEdge (M.faceStep^[k] start) x then 1 else 0 := by
  let t0L := List.ofFn fun z : Fin M.F => (M.t0 z : ℕ)
  let t1L := List.ofFn fun z : Fin M.F => (M.t1 z : ℕ)
  let t2L := List.ofFn fun z : Fin M.F => (M.t2 z : ℕ)
  have ht0 : ∀ z : Fin M.F, t0L.getD z.1 0 = (M.t0 z).1 := fun z => by
    rw [List.getD_eq_getElem _ _ (by simp [t0L]), List.getElem_ofFn]
  have ht2 : ∀ z : Fin M.F, t2L.getD z.1 0 = (M.t2 z).1 := fun z => by
    rw [List.getD_eq_getElem _ _ (by simp [t2L]), List.getElem_ofFn]
  intro n
  induction n with
  | zero =>
    intro x
    rw [markOuterRimSteps, List.getD_eq_getElem _ 0 (by simp [x.2]), List.getElem_replicate]
    simp
  | succ n ih =>
    intro x
    change (markOuterRimSteps t0L t1L t2L start.1 (List.replicate M.F 0) (n + 1)).2.getD x.1 0 = _
    simp only [markOuterRimSteps]
    have hpos := markOuterRimSteps_pos M start (List.replicate M.F 0) n
    change (markOuterRimSteps t0L t1L t2L start.1 (List.replicate M.F 0) n).1 = (M.faceStep^[n] start).1 at hpos
    rw [hpos, ht0, ht2, ht0]
    wr_set z := M.faceStep^[n] start
    wr_set arr := (markOuterRimSteps t0L t1L t2L start.1 (List.replicate M.F 0) n).2
    have hlen : arr.length = M.F := by rw [markOuterRimSteps_length]; simp
    have hset4 : ∀ (A : List ℕ) (a b c d : Fin M.F), A.length = M.F →
        ((((A.set a.1 1).set b.1 1).set c.1 1).set d.1 1).getD x.1 0 =
          if x = a ∨ x = b ∨ x = c ∨ x = d then 1 else A.getD x.1 0 := by
      intro A a b c d hAl
      have hset1 : ∀ (B : List ℕ) (y : Fin M.F), B.length = M.F →
          (B.set y.1 1).getD x.1 0 = if x = y then 1 else B.getD x.1 0 := by
        intro B y hBl
        by_cases hxy : x = y
        · subst hxy; rw [ite_eq_left rfl, List.getD_eq_getElem _ _ (by simp [hBl, x.2]), List.getElem_set_self]
        · have hne : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
          rw [ite_eq_right hxy, List.getD_eq_getElem _ _ (by simp [hBl, x.2]),
            List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hBl]; exact x.2)]
      rw [hset1 _ d (by simp [hAl]), hset1 _ c (by simp [hAl]), hset1 _ b (by simp [hAl]), hset1 _ a hAl]
      by_cases hx : x = a ∨ x = b ∨ x = c ∨ x = d
      · rw [ite_eq_left hx]; rcases hx with rfl | rfl | rfl | rfl <;> simp
      · rw [ite_eq_right hx]
        push Not at hx; obtain ⟨h1, h2, h3, h4⟩ := hx
        simp [h1, h2, h3, h4]
    rw [hset4 arr z (M.t0 z) (M.t2 z) (M.t0 (M.t2 z)) hlen]
    have hse_iff : (x = z ∨ x = M.t0 z ∨ x = M.t2 z ∨ x = M.t0 (M.t2 z)) ↔ M.SameEdge z x :=
      (M.sameEdge_iff hM).symm
    by_cases hse : M.SameEdge z x
    · rw [ite_eq_left (hse_iff.mpr hse), ite_eq_left ⟨n, Nat.lt_succ_self n, hse⟩]
    · rw [ite_eq_right (mt hse_iff.mp hse), ih x]
      by_cases hex : ∃ k < n, M.SameEdge (M.faceStep^[k] start) x
      · obtain ⟨k, hk, hsk⟩ := hex
        rw [ite_eq_left ⟨k, hk, hsk⟩, ite_eq_left ⟨k, by wr_omega, hsk⟩]
      · rw [ite_eq_right hex, ite_eq_right]
        rintro ⟨k, hk, hsk⟩
        by_cases hkn : k = n
        · subst hkn; exact hse hsk
        · exact hex ⟨k, by wr_omega, hsk⟩

/-- Mark every outer-boundary cycle flag of `R_cap.map` in `isOuter` by walking `F` steps of
`faceStep` from `outer`. -/
wram_def lift_markOuterRim (pT0, pT1, pT2, outer, F, isOuter) {
  z := outer
  for step in 0 .. F {
    t0z := mem[pT0 + z]
    t2z := mem[pT2 + z]
    t0t2z := mem[pT0 + t2z]
    mem[isOuter + z] := 1
    mem[isOuter + t0z] := 1
    mem[isOuter + t2z] := 1
    mem[isOuter + t0t2z] := 1
    z := mem[pT1 + t0z]
    t0z := 0
    t2z := 0
    t0t2z := 0
  }
  return 0
}

def lift_markOuterRimSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (F, t0, t1, t2, outer, isOuter) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, outer, F, pOut] ∧
        t0.length = F ∧ t1.length = F ∧ t2.length = F ∧ isOuter.length = F ∧
        outer < F ∧
        (∀ x < F, t0.getD x 0 < F ∧ t1.getD x 0 < F ∧ t2.getD x 0 < F) ∧
        pT0 + F < 2 ^ w ∧ pT1 + F < 2 ^ w ∧ pT2 + F < 2 ^ w ∧ pOut + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pT1 t1 * Assn.list pT2 t2 * Assn.list pOut isOuter
  post := fun (F, t0, t1, t2, outer, isOuter) args _ =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pOut : ℕ),
      ⌜args = [pT0, pT1, pT2, outer, F, pOut]⌝ *
      Assn.list pT0 t0 * Assn.list pT1 t1 * Assn.list pT2 t2 *
      Assn.list pOut (markOuterRimSteps t0 t1 t2 outer isOuter F).2

theorem lift_markOuterRim_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markOuterRim) :
    Meets w prog f ((lift_markOuterRimSpec w).withCost fun x _ => 80 * x.1 + 30) := by
  sep_enter ⟨F, t0, t1, t2, outer, isOuter⟩
    with ht0l ht1l ht2l hOl hout hlt hfit0 hfit1 hfit2 hfitO hw1
  have hz_lt : ∀ n, (markOuterRimSteps t0 t1 t2 outer isOuter n).1 < F := by
    intro n; induction n with
    | zero => exact hout
    | succ n ih => exact (hlt _ (hlt _ ih).1).2.1
  sep_step -- z := outer
  sep_for fun step =>
      let st := markOuterRimSteps t0 t1 t2 outer isOuter step
      ⟨[pT0, pT1, pT2, outer, F, pOut, st.1, step, 0, 0, 0],
      step ≤ F, 70 * (F - step) + 10,
      [Assn.list pT0 t0, Assn.list pT1 t1, Assn.list pT2 t2, Assn.list pOut st.2]⟩
  · wr_set st := markOuterRimSteps t0 t1 t2 outer isOuter step
    have hzF : st.1 < F := hz_lt step
    have hst_len : st.2.length = F := by rw [markOuterRimSteps_length]; exact hOl
    have ht0z_lt : t0[st.1]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hlt _ hzF).1
    have ht2z_lt : t2[st.1]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t2 0 (by wr_omega)]; exact (hlt _ hzF).2.2
    have ht0t2z_lt : t0[t2[st.1]'(by wr_omega)]'(by wr_omega) < F := by
      rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hlt _ ht2z_lt).1
    have hgt0 : t0.getD st.1 0 = t0[st.1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgt2 : t2.getD st.1 0 = t2[st.1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgt0t2 : t0.getD (t2[st.1]'(by wr_omega)) 0 = t0[t2[st.1]'(by wr_omega)]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    have hgt1 : t1.getD (t0[st.1]'(by wr_omega)) 0 = t1[t0[st.1]'(by wr_omega)]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    unfold markOuterRimSteps; dsimp only; rw [hgt0, hgt2, hgt0t2, hgt1]
    sep_step; subst ht0z
    sep_step; subst ht2z
    sep_step; subst ht0t2z
    sep_run
  · sep_run

/-- Pure flag-level `notSurv` entry for `lift_markNotSurv`. -/
def notSurvEntry (t0 lab isOuter isMark : List ℕ) (nJ baseG z : ℕ) : ℕ :=
  if isOuter.getD z 0 ≠ 0 then 0
  else
    let u := lab.getD z 0 - 1
    let v := lab.getD (t0.getD z 0) 0 - 1
    if u ≠ v ∧ isMark.getD u 0 = 0 ∧ isMark.getD v 0 = 0 ∧
        ¬ (nJ ≤ u ∧ u < baseG) ∧ ¬ (nJ ≤ v ∧ v < baseG)
    then 0 else 1

/-- Compute `notSurv[0..F-1]` matching `notSurvEntry`. -/
wram_def lift_markNotSurv (pT0, pLab, F, isOuter, isMark, nJ, baseG, notSurv) {
  for z in 0 .. F {
    if mem[isOuter + z] {
      mem[notSurv + z] := 0
    } else {
      u := mem[pLab + z] - 1
      v := mem[pLab + mem[pT0 + z]] - 1
      ok := 1
      if u == v { ok := 0 }
      if mem[isMark + u] { ok := 0 }
      if mem[isMark + v] { ok := 0 }
      if u < nJ {
        ok := ok
      } else {
        if u < baseG { ok := 0 }
      }
      if v < nJ {
        ok := ok
      } else {
        if v < baseG { ok := 0 }
      }
      if ok {
        mem[notSurv + z] := 0
      } else {
        mem[notSurv + z] := 1
      }
    }
    u := 0
    v := 0
    ok := 0
  }
  return 0
}

def lift_markNotSurvSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (F, t0, lab, isOuter, isMark, nJ, baseG, ns0) args =>
    ⨆ (pT0 : ℕ) (pLab : ℕ) (pOut : ℕ) (pMark : ℕ) (pNS : ℕ),
      ⌜args = [pT0, pLab, F, pOut, pMark, nJ, baseG, pNS] ∧
        t0.length = F ∧ lab.length = F ∧ isOuter.length = F ∧ ns0.length = F ∧
        (∀ z < F, t0.getD z 0 < F ∧ 0 < lab.getD z 0 ∧ lab.getD z 0 - 1 < isMark.length) ∧
        nJ < 2 ^ w ∧ baseG < 2 ^ w ∧
        pT0 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧ pOut + F < 2 ^ w ∧
        pMark + isMark.length < 2 ^ w ∧ pNS + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pLab lab * Assn.list pOut isOuter *
      Assn.list pMark isMark * Assn.list pNS ns0
  post := fun (F, t0, lab, isOuter, isMark, nJ, baseG, _ns0) args _ =>
    ⨆ (pT0 : ℕ) (pLab : ℕ) (pOut : ℕ) (pMark : ℕ) (pNS : ℕ),
      ⌜args = [pT0, pLab, F, pOut, pMark, nJ, baseG, pNS]⌝ *
      Assn.list pT0 t0 * Assn.list pLab lab * Assn.list pOut isOuter *
      Assn.list pMark isMark *
      Assn.list pNS ((List.range F).map (notSurvEntry t0 lab isOuter isMark nJ baseG))

set_option maxHeartbeats 400000 in
theorem lift_markNotSurv_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markNotSurv) :
    Meets w prog f ((lift_markNotSurvSpec w).withCost fun x _ => 130 * x.1 + 40) := by
  sep_enter ⟨F, t0, lab, isOuter, isMark, nJ, baseG, ns0⟩
    with ht0l hlabl hOl hnsl hB hnJFit hbgFit hfit0 hfitL hfitO hfitM hfitNS hw1
  sep_for fun z =>
      ⟨[pT0, pLab, F, pOut, pMark, nJ, baseG, pNS, z, 0, 0, 0],
      z ≤ F, 120 * (F - z) + 10,
      [Assn.list pT0 t0, Assn.list pLab lab, Assn.list pOut isOuter, Assn.list pMark isMark,
       Assn.list pNS ((List.range z).map (notSurvEntry t0 lab isOuter isMark nJ baseG) ++ ns0.drop z)]⟩
  · have hpref_len : ((List.range z).map (notSurvEntry t0 lab isOuter isMark nJ baseG)).length = z := by simp
    have ht0z : t0[z]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hB z hhi).1
    have hlabz : 0 < lab[z]'(by wr_omega) ∧ lab[z]'(by wr_omega) - 1 < isMark.length := by
      rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact (hB z hhi).2
    have hlabt0 : 0 < lab[t0[z]'(by wr_omega)]'(by wr_omega) ∧ lab[t0[z]'(by wr_omega)]'(by wr_omega) - 1 < isMark.length := by
      rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact (hB _ ht0z).2
    have hsucc : (List.range (z + 1)).map (notSurvEntry t0 lab isOuter isMark nJ baseG) ++ ns0.drop (z + 1) =
        (((List.range z).map (notSurvEntry t0 lab isOuter isMark nJ baseG) ++ ns0.drop z).set z
          (notSurvEntry t0 lab isOuter isMark nJ baseG z)) := by
      rw [list_set_one_at (by wr_omega) hpref_len, List.range_succ, List.map_append, List.map_singleton]
    rw [hsucc]
    sep_step with hout -- if mem[isOuter + z]
    · rw [← List.getD_eq_getElem isOuter 0 (by wr_omega)] at hout
      have hval : notSurvEntry t0 lab isOuter isMark nJ baseG z = 0 := by
        unfold notSurvEntry; rw [ite_eq_left hout]
      rw [hval]; sep_run
    · rw [← List.getD_eq_getElem isOuter 0 (by wr_omega)] at hout
      have hgt0 : t0.getD z 0 = t0[z]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hglab1 : lab.getD z 0 = lab[z]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hglab2 : lab.getD (t0[z]'(by wr_omega)) 0 = lab[t0[z]'(by wr_omega)]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      wr_set u0 := lab[z]'(by wr_omega) - 1
      wr_set v0 := lab[t0[z]'(by wr_omega)]'(by wr_omega) - 1
      have hgm1 : isMark.getD u0 0 = isMark[u0]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hgm2 : isMark.getD v0 0 = isMark[v0]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hval_eq : notSurvEntry t0 lab isOuter isMark nJ baseG z =
          if u0 ≠ v0 ∧ isMark[u0]'(by wr_omega) = 0 ∧ isMark[v0]'(by wr_omega) = 0 ∧
              ¬ (nJ ≤ u0 ∧ u0 < baseG) ∧ ¬ (nJ ≤ v0 ∧ v0 < baseG)
          then 0 else 1 := by
        unfold notSurvEntry
        rw [ite_eq_right (by wr_omega)]
        dsimp only
        rw [hgt0, hglab1, hglab2]
        change (if u0 ≠ v0 ∧ isMark.getD u0 0 = 0 ∧ isMark.getD v0 0 = 0 ∧
            ¬ (nJ ≤ u0 ∧ u0 < baseG) ∧ ¬ (nJ ≤ v0 ∧ v0 < baseG) then 0 else 1) = _
        rw [hgm1, hgm2]
      rw [hval_eq]
      -- Step through the 5 checks cleanly!
      sep_step -- seq_assoc
      sep_step -- u := mem[pLab + z] - 1
      subst hu
      sep_step -- seq_assoc
      sep_step -- v := mem[pLab + mem[pT0 + z]] - 1
      subst hv
      sep_step -- seq_assoc
      sep_step -- ok := 1
      sep_step -- seq_assoc
      sep_step with huv -- if u == v
      · rw [ite_eq_right (fun h => h.1 huv)]
        sep_run
      · sep_step -- nop
        sep_step -- seq_assoc
        sep_step with hmu -- if mem[isMark + u]
        · rw [ite_eq_right (fun h => hmu h.2.1)]
          sep_run
        · sep_step -- nop
          sep_step -- seq_assoc
          sep_step with hmv -- if mem[isMark + v]
          · rw [ite_eq_right (fun h => hmv h.2.2.1)]
            sep_run
          · sep_step -- nop
            sep_step -- seq_assoc
            sep_step with hu_nj -- if u < nJ
            · sep_step -- ok := ok
              sep_step -- seq_assoc
              sep_step with hv_nj -- if v < nJ
              · rw [ite_eq_left ⟨huv, hmu, hmv, by wr_omega, by wr_omega⟩]
                sep_run
              · sep_step with hv_bg -- if v < baseG
                · rw [ite_eq_right (fun h => h.2.2.2.2 ⟨by wr_omega, hv_bg⟩)]
                  sep_run
                · rw [ite_eq_left ⟨huv, hmu, hmv, by wr_omega, by wr_omega⟩]
                  sep_run
            · sep_step with hu_bg -- if u < baseG
              · rw [ite_eq_right (fun h => h.2.2.2.1 ⟨by wr_omega, hu_bg⟩)]
                sep_run
              · sep_step -- nop
                sep_step -- seq_assoc
                sep_step with hv_nj -- if v < nJ
                · rw [ite_eq_left ⟨huv, hmu, hmv, by wr_omega, by wr_omega⟩]
                  sep_run
                · sep_step with hv_bg -- if v < baseG
                  · rw [ite_eq_right (fun h => h.2.2.2.2 ⟨by wr_omega, hv_bg⟩)]
                    sep_run
                  · rw [ite_eq_left ⟨huv, hmu, hmv, by wr_omega, by wr_omega⟩]
                    sep_run
  · sep_run

/-- Pure fold for `lift_markFlagVerts`: sets `outV[lab[z] - 1] := 1` for every `z < r` with
`flagMask[z] ≠ 0`. -/
def markFlagVertsPrefix (lab flagMask outV : List ℕ) (r : ℕ) : List ℕ :=
  (List.range r).foldl (fun acc z =>
    if flagMask.getD z 0 ≠ 0 then acc.set (lab.getD z 0 - 1) 1 else acc) outV

theorem markFlagVertsPrefix_succ (lab flagMask outV : List ℕ) (r : ℕ) :
    markFlagVertsPrefix lab flagMask outV (r + 1) =
      let acc := markFlagVertsPrefix lab flagMask outV r
      if flagMask.getD r 0 ≠ 0 then acc.set (lab.getD r 0 - 1) 1 else acc := by
  unfold markFlagVertsPrefix
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem markFlagVertsPrefix_length (lab flagMask outV : List ℕ) (r : ℕ) :
    (markFlagVertsPrefix lab flagMask outV r).length = outV.length := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [markFlagVertsPrefix_succ]; dsimp only
    split_ifs
    · rw [List.length_set, ih]
    · exact ih

theorem markFlagVertsPrefix_getD (lab flagMask outV : List ℕ) (r v : ℕ) (hv : v < outV.length) :
    (markFlagVertsPrefix lab flagMask outV r).getD v 0 =
      if ∃ z < r, flagMask.getD z 0 ≠ 0 ∧ lab.getD z 0 - 1 = v then 1 else outV.getD v 0 := by
  induction r with
  | zero => simp [markFlagVertsPrefix]
  | succ r ih =>
    rw [markFlagVertsPrefix_succ]
    dsimp only
    have hlen := markFlagVertsPrefix_length lab flagMask outV r
    split_ifs with h1 h2 h2
    · by_cases hvz : v = lab.getD r 0 - 1
      · subst hvz; rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv), List.getElem_set_self]
      · rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv),
          List.getElem_set_ne (Ne.symm hvz), ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hv), ih]
        obtain ⟨z, hz, hfz, hlz⟩ := h2
        have hzr : z < r := by
          by_cases heq : z = r; subst heq; exact (hvz hlz.symm).elim; wr_omega
        rw [ite_eq_left ⟨z, hzr, hfz, hlz⟩]
    · have hvz : v ≠ lab.getD r 0 - 1 := fun h => h2 ⟨r, Nat.lt_succ_self r, h1, h.symm⟩
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hv),
        List.getElem_set_ne (Ne.symm hvz), ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hv), ih,
        ite_eq_right (fun ⟨z, hz, hfz, hlz⟩ => h2 ⟨z, by wr_omega, hfz, hlz⟩)]
    · rw [ih]
      obtain ⟨z, hz, hfz, hlz⟩ := h2
      have hzr : z < r := by
        by_cases heq : z = r; subst heq; exact (h1 hfz).elim; wr_omega
      rw [ite_eq_left ⟨z, hzr, hfz, hlz⟩]
    · rw [ih, ite_eq_right (fun ⟨z, hz, hfz, hlz⟩ => h2 ⟨z, by wr_omega, hfz, hlz⟩)]

/-- Mark `outV[lab[z] - 1] := 1` for every `z < F` with `flagMask[z] ≠ 0`. -/
wram_def lift_markFlagVerts (pLab, F, flagMask, outV) {
  for z in 0 .. F {
    if mem[flagMask + z] {
      u := mem[pLab + z] - 1
      mem[outV + u] := 1
    }
    u := 0
  }
  return 0
}

def lift_markFlagVertsSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, lab, flagMask, outV) args =>
    ⨆ (pLab : ℕ) (pMask : ℕ) (pOut : ℕ),
      ⌜args = [pLab, F, pMask, pOut] ∧
        lab.length = F ∧ flagMask.length = F ∧
        (∀ z < F, 0 < lab.getD z 0 ∧ lab.getD z 0 - 1 < outV.length) ∧
        pLab + F < 2 ^ w ∧ pMask + F < 2 ^ w ∧ pOut + outV.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pLab lab * Assn.list pMask flagMask * Assn.list pOut outV
  post := fun (F, lab, flagMask, outV) args _ =>
    ⨆ (pLab : ℕ) (pMask : ℕ) (pOut : ℕ),
      ⌜args = [pLab, F, pMask, pOut]⌝ *
      Assn.list pLab lab * Assn.list pMask flagMask *
      Assn.list pOut (markFlagVertsPrefix lab flagMask outV F)

theorem lift_markFlagVerts_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_markFlagVerts) :
    Meets w prog f ((lift_markFlagVertsSpec w).withCost fun x _ => 50 * x.1 + 25) := by
  sep_enter ⟨F, lab, flagMask, outV⟩ with hLlen hMlen hB hfitL hfitM hfitO hw1
  sep_for fun z => ⟨[pLab, F, pMask, pOut, z, 0], z ≤ F, 40 * (F - z) + 10,
      [Assn.list pLab lab, Assn.list pMask flagMask, Assn.list pOut (markFlagVertsPrefix lab flagMask outV z)]⟩
  · have hacc_len := markFlagVertsPrefix_length lab flagMask outV z
    have hlabz : 0 < lab[z]'(by wr_omega) ∧ lab[z]'(by wr_omega) - 1 < outV.length := by
      rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact hB z hhi
    rw [markFlagVertsPrefix_succ]
    dsimp only
    sep_step with hmz
    · rw [← List.getD_eq_getElem flagMask 0 (by wr_omega)] at hmz
      rw [ite_eq_left hmz, List.getD_eq_getElem lab 0 (by wr_omega)]
      sep_run
    · rw [← List.getD_eq_getElem flagMask 0 (by wr_omega)] at hmz
      rw [ite_eq_right (by wr_omega)]
      sep_run
  · sep_run

/-- Pure entry for `lift_buildCompE`: `1` iff `notSurv[z] = 0 ∧ inCompV[lab[z] - 1] ≠ 0 ∧
inCompV[lab[t0[z]] - 1] ≠ 0`. -/
def compEEntry (t0 lab notSurv inCompV : List ℕ) (z : ℕ) : ℕ :=
  if notSurv.getD z 0 = 0 ∧
      inCompV.getD (lab.getD z 0 - 1) 0 ≠ 0 ∧
      inCompV.getD (lab.getD (t0.getD z 0) 0 - 1) 0 ≠ 0
  then 1 else 0

/-- Build `isCompE[0..F-1]` matching `compEEntry`. -/
wram_def lift_buildCompE (pT0, pLab, F, notSurv, inCompV, isCompE) {
  for z in 0 .. F {
    res := 0
    if mem[notSurv + z] == 0 {
      u := mem[pLab + z] - 1
      v := mem[pLab + mem[pT0 + z]] - 1
      if mem[inCompV + u] {
        if mem[inCompV + v] {
          res := 1
        }
      }
    }
    mem[isCompE + z] := res
    res := 0
    u := 0
    v := 0
  }
  return 0
}

def lift_buildCompESpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (F, t0, lab, notSurv, inCompV, ce0) args =>
    ⨆ (pT0 : ℕ) (pLab : ℕ) (pNS : ℕ) (pCV : ℕ) (pCE : ℕ),
      ⌜args = [pT0, pLab, F, pNS, pCV, pCE] ∧
        t0.length = F ∧ lab.length = F ∧ notSurv.length = F ∧ ce0.length = F ∧
        (∀ z < F, t0.getD z 0 < F ∧ 0 < lab.getD z 0 ∧ lab.getD z 0 - 1 < inCompV.length) ∧
        pT0 + F < 2 ^ w ∧ pLab + F < 2 ^ w ∧ pNS + F < 2 ^ w ∧
        pCV + inCompV.length < 2 ^ w ∧ pCE + F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 t0 * Assn.list pLab lab * Assn.list pNS notSurv *
      Assn.list pCV inCompV * Assn.list pCE ce0
  post := fun (F, t0, lab, notSurv, inCompV, _ce0) args _ =>
    ⨆ (pT0 : ℕ) (pLab : ℕ) (pNS : ℕ) (pCV : ℕ) (pCE : ℕ),
      ⌜args = [pT0, pLab, F, pNS, pCV, pCE]⌝ *
      Assn.list pT0 t0 * Assn.list pLab lab * Assn.list pNS notSurv *
      Assn.list pCV inCompV *
      Assn.list pCE ((List.range F).map (compEEntry t0 lab notSurv inCompV))

theorem lift_buildCompE_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some lift_buildCompE) :
    Meets w prog f ((lift_buildCompESpec w).withCost fun x _ => 95 * x.1 + 35) := by
  sep_enter ⟨F, t0, lab, notSurv, inCompV, ce0⟩
    with ht0l hlabl hNSl hcel hB hfit0 hfitL hfitNS hfitCV hfitCE hw1
  sep_for fun z => ⟨[pT0, pLab, F, pNS, pCV, pCE, z, 0, 0, 0], z ≤ F, 85 * (F - z) + 10,
      [Assn.list pT0 t0, Assn.list pLab lab, Assn.list pNS notSurv, Assn.list pCV inCompV,
       Assn.list pCE ((List.range z).map (compEEntry t0 lab notSurv inCompV) ++ ce0.drop z)]⟩
  · have hpref_len : ((List.range z).map (compEEntry t0 lab notSurv inCompV)).length = z := by simp
    have ht0z : t0[z]'(by wr_omega) < F := by rw [← List.getD_eq_getElem t0 0 (by wr_omega)]; exact (hB z hhi).1
    have hlabz : 0 < lab[z]'(by wr_omega) ∧ lab[z]'(by wr_omega) - 1 < inCompV.length := by
      rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact (hB z hhi).2
    have hlabt0 : 0 < lab[t0[z]'(by wr_omega)]'(by wr_omega) ∧ lab[t0[z]'(by wr_omega)]'(by wr_omega) - 1 < inCompV.length := by
      rw [← List.getD_eq_getElem lab 0 (by wr_omega)]; exact (hB _ ht0z).2
    have hsucc : (List.range (z + 1)).map (compEEntry t0 lab notSurv inCompV) ++ ce0.drop (z + 1) =
        (((List.range z).map (compEEntry t0 lab notSurv inCompV) ++ ce0.drop z).set z
          (compEEntry t0 lab notSurv inCompV z)) := by
      rw [list_set_one_at (by wr_omega) hpref_len, List.range_succ, List.map_append, List.map_singleton]
    rw [hsucc]
    sep_step -- res := 0
    sep_step with hns0 -- if mem[notSurv + z] == 0
    · rw [← List.getD_eq_getElem notSurv 0 (by wr_omega)] at hns0
      have hgt0 : t0.getD z 0 = t0[z]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hglab1 : lab.getD z 0 = lab[z]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      have hglab2 : lab.getD (t0[z]'(by wr_omega)) 0 = lab[t0[z]'(by wr_omega)]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      sep_step -- seq_assoc
      sep_step -- u := mem[pLab + z] - 1
      subst hu
      sep_step -- seq_assoc
      sep_step -- v := mem[pLab + mem[pT0 + z]] - 1
      subst hv
      sep_step with hcu -- if mem[inCompV + u]
      · sep_step with hcv -- if mem[inCompV + v]
        · have hval : compEEntry t0 lab notSurv inCompV z = 1 := by
            unfold compEEntry
            rw [hgt0, hglab1, hglab2, List.getD_eq_getElem inCompV 0 (by wr_omega),
              List.getD_eq_getElem inCompV 0 (by wr_omega), ite_eq_left ⟨hns0, hcu, hcv⟩]
          rw [hval]; sep_run
        · have hval : compEEntry t0 lab notSurv inCompV z = 0 := by
            unfold compEEntry
            rw [hgt0, hglab1, hglab2, List.getD_eq_getElem inCompV 0 (by wr_omega),
              List.getD_eq_getElem inCompV 0 (by wr_omega), ite_eq_right (fun h => h.2.2 hcv)]
          rw [hval]; sep_run
      · have hval : compEEntry t0 lab notSurv inCompV z = 0 := by
          unfold compEEntry
          rw [hgt0, hglab1, hglab2, List.getD_eq_getElem inCompV 0 (by wr_omega),
            ite_eq_right (fun h => h.2.1 hcu)]
        rw [hval]; sep_run
    · rw [← List.getD_eq_getElem notSurv 0 (by wr_omega)] at hns0
      have hval : compEEntry t0 lab notSurv inCompV z = 0 := by
        unfold compEEntry; rw [ite_eq_right (fun h => hns0 h.1)]
      rw [hval]; sep_run
  · sep_run

end MinorDecomp
