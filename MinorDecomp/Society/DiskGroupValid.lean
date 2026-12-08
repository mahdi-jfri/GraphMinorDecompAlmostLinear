module

public import MinorDecomp.Society.DiskGroupMath
import MinorDecomp.Wram.FastArithHook

/-!
# Validity theorem for `diskGroupPlan` (Lemma 8.3, `Disk`)

This file proves `diskGroupPlan_valid` from `mkDiskGroupSetup` (`MinorDecomp/Society/DiskGroupMath.lean`)
and `diskOutputRendition_valid` (`MinorDecomp/Society/DiskBuildMath.lean`), factored into five
focused lemmas (`dgs_hc_match`, `dgs_hcell3_cg`, `dgs_hcell2_cls`, `dgs_hcell10_cls`,
`dgs_raw_cells_ok`) so every proof compiles quickly with a small local context.
-/

@[expose] public section

namespace MinorDecomp

open MinorDecomp.Planarity

section

private lemma ite_pos' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private lemma ite_neg' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

set_option maxHeartbeats 400000 in
private theorem dgs_hc_match {S : Society} {B : Finset ℕ} {numC : ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {origV origE embR : List ℕ} {C_B : Graph} {P_0 : PosRot}
    {isEven : Bool} {d_0 : ℕ} {triRecs : List (List ℕ)} {plan : DiskExpansionPlan}
    {r3S r2S r10S : List (List ℕ)} {k3S k2S : List (ℕ × ℕ × ℕ)} {k10S : List (ℕ × ℕ)}
    {vNew : ℕ → ℕ}
    (ctx : DiskGroupSetup S B numC L N origV origE embR C_B P_0 isEven d_0 triRecs plan
      r3S r2S r10S k3S k2S k10S vNew) :
    let nB := origV.length
    let vOld : ℕ → ℕ := fun i => origV.getD i 0
    (∀ p ∈ plan.cells3,
      p.1.ports.length = 3 ∧ p.1.ports.Nodup ∧
      ∃ hz : p.2 < 2 * P_0.m,
        let f_T : Fin P_0.toMap.F := ⟨2 * p.2, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_out0 : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by have := ctx.hd_0; dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by have := ctx.hd_0; dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_T = 3 ∧ ¬ P_0.toMap.SameFace f_out0 f_T ∧
        ∀ k : Fin 3, vOld (P_0.origin ((P_0.toMap.faceStep^[k.1] f_T).1 / 2)) = p.1.ports.getD k.1 0) ∧
    (∀ i j : Fin plan.cells3.length, i ≠ j →
      ∀ (hi : plan.cells3[i.1].2 < 2 * P_0.m) (hj : plan.cells3[j.1].2 < 2 * P_0.m),
        ¬ P_0.toMap.SameFace ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩
                              ⟨2 * plan.cells3[j.1].2, by dsimp [PosRot.toMap]; wr_omega⟩) ∧
    (∀ p ∈ plan.cells2,
      p.1.ports.length = 2 ∧ p.1.ports.Nodup ∧ p.2 < 2 * P_0.m ∧
      vOld (P_0.origin p.2) = p.1.ports.getD 0 0 ∧ vOld (P_0.target p.2) = p.1.ports.getD 1 0) ∧
    (∀ p ∈ plan.cells10,
      p.1.ports.length ≤ 1 ∧ p.1.ports.Nodup ∧ p.2 < nB ∧ ∀ x ∈ p.1.ports, vOld p.2 = x) := by
  intro nB vOld
  have hP0 := ctx.hP0; have hCl0 := ctx.hCl0; have hP0_n := ctx.hP0_n; have hd_0 := ctx.hd_0
  have hvNew_vOld : ∀ i < nB, vNew (vOld i) = i := ctx.hvNew_vOld; have htri_corners_nd := ctx.htri_corners_nd
  have hc3_len := ctx.hc3_len; have hk3_nd := ctx.hk3_nd; have hc3_get := ctx.hc3_get
  have hc2_len := ctx.hc2_len; have hc2_get := ctx.hc2_get
  have hc10_len := ctx.hc10_len; have hk10_mem := ctx.hk10_mem; have hc10_get := ctx.hc10_get
  have hrecs10_keys := ctx.hrecs10_keys; have hrecs10_perm := ctx.hrecs10_perm
  have hdec3_ev := ctx.hdec3_ev; have hdec2_0 := ctx.hdec2_0
  -- (1) `hc3_match`
  have hc3_match : ∀ p ∈ plan.cells3,
      p.1.ports.length = 3 ∧ p.1.ports.Nodup ∧
      ∃ hz : p.2 < 2 * P_0.m,
        let f_T : Fin P_0.toMap.F := ⟨2 * p.2, by dsimp [PosRot.toMap]; wr_omega⟩
        let f_out0 : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_T = 3 ∧ ¬ P_0.toMap.SameFace f_out0 f_T ∧
        ∀ k : Fin 3, vOld (P_0.origin ((P_0.toMap.faceStep^[k.1] f_T).1 / 2)) = p.1.ports.getD k.1 0 := by
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨⟨rf, hrf_m, _, _, _, hrf_t⟩, hps, _, _⟩ := hc3_get idx hidx (by wr_omega)
    obtain ⟨hz, hfl3, hno, _⟩ := hdec3_ev rf hrf_m _ hrf_t
    obtain ⟨hne01, hne12, hne20⟩ := htri_corners_nd _ hz hfl3
    have ho0 : P_0.origin plan.cells3[idx].2 < nB := by dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 hz
    have ho1 : P_0.origin (evenFaceNext P_0 plan.cells3[idx].2) < nB := by
      dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 (evenFaceNext_lt hP0 hz)
    have ho2 : P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[idx].2)) < nB := by
      dsimp only [nB]; rw [← hP0_n]; exact P_0.origin_lt hP0 (evenFaceNext_lt hP0 (evenFaceNext_lt hP0 hz))
    have hv01 : vOld (P_0.origin plan.cells3[idx].2) ≠ vOld (P_0.origin (evenFaceNext P_0 plan.cells3[idx].2)) :=
      fun h => hne01 (by rw [← hvNew_vOld _ ho0, ← hvNew_vOld _ ho1, h])
    have hv12 : vOld (P_0.origin (evenFaceNext P_0 plan.cells3[idx].2)) ≠
        vOld (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[idx].2))) :=
      fun h => hne12 (by rw [← hvNew_vOld _ ho1, ← hvNew_vOld _ ho2, h])
    have hv20 : vOld (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[idx].2))) ≠
        vOld (P_0.origin plan.cells3[idx].2) :=
      fun h => hne20 (by rw [← hvNew_vOld _ ho2, ← hvNew_vOld _ ho0, h])
    refine ⟨by rw [hps]; rfl, ?_, hz, hfl3, hno, fun k => ?_⟩
    · rw [hps]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      dsimp only [vOld] at hv01 hv12 hv20
      exact ⟨⟨hv01, hv20.symm⟩, hv12⟩
    · rw [toMap_faceStep_iterate_even hP0 hz k.1]; dsimp only
      rw [show 2 * (evenFaceNext P_0)^[k.1] plan.cells3[idx].2 / 2 = (evenFaceNext P_0)^[k.1] plan.cells3[idx].2 by wr_omega, hps]
      fin_cases k <;> rfl
  -- (2) `hc3_disj`
  have hc3_disj : ∀ i j : Fin plan.cells3.length, i ≠ j →
      ¬ P_0.toMap.SameFace
        ⟨2 * plan.cells3[i].2, by dsimp [PosRot.toMap]; have := (hc3_match _ (List.getElem_mem i.2)).2.2.choose; wr_omega⟩
        ⟨2 * plan.cells3[j].2, by dsimp [PosRot.toMap]; have := (hc3_match _ (List.getElem_mem j.2)).2.2.choose; wr_omega⟩ := by
    intro i j hij hsf
    simp only [Fin.getElem_fin] at hsf ⊢
    obtain ⟨⟨rfi, hrfi_m, hrfi0, hrfi1, hrfi2, hrfi_t⟩, _⟩ := hc3_get i.1 i.2 (by wr_omega)
    obtain ⟨⟨rfj, hrfj_m, hrfj0, hrfj1, hrfj2, hrfj_t⟩, _⟩ := hc3_get j.1 j.2 (by wr_omega)
    obtain ⟨hzi, hfli, _, hsi⟩ := hdec3_ev rfi hrfi_m _ hrfi_t
    obtain ⟨hzj, hflj, _, hsj⟩ := hdec3_ev rfj hrfj_m _ hrfj_t
    -- Same face in `P_0.toMap` -> same set of 3 corner origins -> same `sort3` -> same key in `scanKeys3`, contradicting `hk3_nd`!
    have hex_k : ∃ k, P_0.toMap.faceStep^[k] ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩ =
        ⟨2 * plan.cells3[j.1].2, by dsimp [PosRot.toMap]; wr_omega⟩ := by
      rcases (hCl0.sameFace_iff_orbits (x := ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩)
        (y := ⟨2 * plan.cells3[j.1].2, by dsimp [PosRot.toMap]; wr_omega⟩)).mp hsf with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k, hk⟩
      · exfalso
        have ht0 := P_0.toMap_t0_even plan.cells3[i.1].2 hzi
        have hodd : ∀ m, (P_0.toMap.faceStep^[m] (P_0.toMap.t0 ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩)).1 % 2 = 1 := by
          intro m; induction m with
          | zero => rw [Function.iterate_zero_apply, ht0]; dsimp; wr_omega
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            wr_set w := P_0.toMap.faceStep^[m] (P_0.toMap.t0 ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩)
            have hw_lt : w.1 / 2 < 2 * P_0.m := by have := w.2; dsimp [PosRot.toMap] at this; wr_omega
            have hw_eq : w = ⟨2 * (w.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
            rw [hw_eq, P_0.toMap_faceStep_odd hP0 _ hw_lt]; dsimp; wr_omega
        have := hodd k; rw [hk] at this; dsimp at this; wr_omega
    obtain ⟨k, hk_eq⟩ := hex_k
    have hk_mod : P_0.toMap.faceStep^[k % 3] ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩ =
        ⟨2 * plan.cells3[j.1].2, by dsimp [PosRot.toMap]; wr_omega⟩ := by
      rw [← hfli, P_0.toMap.faceStep_iterate_mod_faceLength]; exact hk_eq
    have hrot_eq : (evenFaceNext P_0)^[k % 3] plan.cells3[i.1].2 = plan.cells3[j.1].2 := by
      rw [toMap_faceStep_iterate_even hP0 hzi (k % 3)] at hk_mod
      have := congrArg Fin.val hk_mod; dsimp at this; wr_omega
    have h3i : (evenFaceNext P_0)^[3] plan.cells3[i.1].2 = plan.cells3[i.1].2 := by
      have hfix : P_0.toMap.faceStep^[3] ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩ =
          ⟨2 * plan.cells3[i.1].2, by dsimp [PosRot.toMap]; wr_omega⟩ := by rw [← hfli]; exact Function.iterate_minimalPeriod
      rw [toMap_faceStep_iterate_even hP0 hzi 3] at hfix
      have hval := congrArg Fin.val hfix
      change 2 * (evenFaceNext P_0)^[3] plan.cells3[i.1].2 = 2 * plan.cells3[i.1].2 at hval; wr_omega
    have hset_eq : ({P_0.origin plan.cells3[i.1].2, P_0.origin (evenFaceNext P_0 plan.cells3[i.1].2),
        P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[i.1].2))} : Finset ℕ) =
        {P_0.origin plan.cells3[j.1].2, P_0.origin (evenFaceNext P_0 plan.cells3[j.1].2),
        P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[j.1].2))} := by
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by wr_omega
      rcases hm with h0 | h1 | h2
      · rw [h0, Function.iterate_zero_apply] at hrot_eq; rw [hrot_eq]
      · rw [h1, Function.iterate_one] at hrot_eq; rw [← hrot_eq]
        change ({P_0.origin plan.cells3[i.1].2, P_0.origin (evenFaceNext P_0 plan.cells3[i.1].2),
          P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[i.1].2))} : Finset ℕ) =
          {P_0.origin (evenFaceNext P_0 plan.cells3[i.1].2), P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[i.1].2)),
          P_0.origin ((evenFaceNext P_0)^[3] plan.cells3[i.1].2)}
        rw [h3i]; exact finset_triple_cyc _ _ _
      · rw [h2] at hrot_eq
        change evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[i.1].2) = plan.cells3[j.1].2 at hrot_eq
        have hstep1 : evenFaceNext P_0 plan.cells3[j.1].2 = plan.cells3[i.1].2 := by
          rw [← hrot_eq]; exact h3i
        rw [hstep1, ← hrot_eq]
        exact (finset_triple_cyc _ _ _).symm
    obtain ⟨a1, a2, a3⟩ := htri_corners_nd _ hzi hfli
    obtain ⟨b1, b2, b3⟩ := htri_corners_nd _ hzj hflj
    have hsort_ij := (sort3_eq_iff_toFinset a1 a2 a3 b1 b2 b3).mpr hset_eq
    rw [hsi, hsj] at hsort_ij
    injection hsort_ij with h0 htl; injection htl with h1 htl; injection htl with h2 _
    have hkeq : k3S[i.1]'(by wr_omega) =
        k3S[j.1]'(by wr_omega) :=
      Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hk3_nd).mp hkeq))
  -- (3) `hc2_match`
  have hc2_match : ∀ p ∈ plan.cells2,
      p.1.ports.length = 2 ∧ p.1.ports.Nodup ∧ p.2 < 2 * P_0.m ∧
      vOld (P_0.origin p.2) = p.1.ports.getD 0 0 ∧ vOld (P_0.target p.2) = p.1.ports.getD 1 0 := by
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨_, ⟨rd, hrd_m, hrd0, hrd1, hrd_t⟩, hps, _, _⟩ := hc2_get idx hidx (by wr_omega)
    obtain ⟨hd, hdo, hdt, hlt⟩ := hdec2_0 rd hrd_m _ hrd_t
    have ha_lt : rd.getD 0 0 < nB := by dsimp only [nB]; rw [← hP0_n, ← hdo]; exact P_0.origin_lt hP0 hd
    have hb_lt : rd.getD 1 0 < nB := by dsimp only [nB]; rw [← hP0_n, ← hdt]; exact P_0.origin_lt hP0 (twin_lt hd)
    have hne : vOld (rd.getD 0 0) ≠ vOld (rd.getD 1 0) := fun h => by
      have := congrArg vNew h; rw [hvNew_vOld _ ha_lt, hvNew_vOld _ hb_lt] at this; wr_omega
    refine ⟨by rw [hps]; rfl, ?_, hd,
      by rw [hps, hdo, hrd0]; rfl, by rw [hps, hdt, hrd1]; rfl⟩
    rw [hps, ← hrd0, ← hrd1]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    dsimp only [vOld] at hne
    exact ⟨hne, fun h => h⟩
  -- (4) `hc10_match`
  have hc10_match : ∀ p ∈ plan.cells10,
      p.1.ports.length ≤ 1 ∧ p.1.ports.Nodup ∧ p.2 < nB ∧ ∀ x ∈ p.1.ports, vOld p.2 = x := by
    intro p hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨hp2, h0, h1, h2⟩ := hc10_get idx hidx (by wr_omega)
    wr_set k := k10S[idx]'(by wr_omega)
    have hk_in : k ∈ k10S := List.getElem_mem _
    obtain ⟨t, _, ht, ht0, ht1⟩ := (hk10_mem k).mp hk_in
    have hr_m : r10S.getD t [] ∈ r10S := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hu_lt : k.1 < nB := ht0 ▸ hrecs10_keys _ (hrecs10_perm.mem_iff.mp hr_m)
    have hkd : k.2 = 0 ∨ k.2 = 1 ∨ k.2 = 2 := by wr_omega
    rcases hkd with hkd0 | hkd1 | hkd2
    · obtain ⟨hp0, _, _⟩ := h0 hkd0
      exact ⟨by rw [hp0]; simp, by rw [hp0]; simp, hp2 ▸ hu_lt, by simp [hp0]⟩
    · obtain ⟨hp1, _, _⟩ := h1 hkd1
      exact ⟨by rw [hp1]; simp, by rw [hp1]; simp, hp2 ▸ hu_lt, by simp [hp1, hp2, vOld]⟩
    · obtain ⟨hp1, _, _⟩ := h2 hkd2
      exact ⟨by rw [hp1]; simp, by rw [hp1]; simp, hp2 ▸ hu_lt, by simp [hp1, hp2, vOld]⟩
  exact ⟨hc3_match, fun i j hij _ _ => hc3_disj i j hij, hc2_match, hc10_match⟩

private theorem dgs_hcell3_cg {S : Society} {B : Finset ℕ} {numC : ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {origV origE embR : List ℕ} {C_B : Graph} {P_0 : PosRot}
    {isEven : Bool} {d_0 : ℕ} {triRecs : List (List ℕ)} {plan : DiskExpansionPlan}
    {r3S r2S r10S : List (List ℕ)} {k3S k2S : List (ℕ × ℕ × ℕ)} {k10S : List (ℕ × ℕ)}
    {vNew : ℕ → ℕ}
    (ctx : DiskGroupSetup S B numC L N origV origE embR C_B P_0 isEven d_0 triRecs plan
      r3S r2S r10S k3S k2S k10S vNew)
    (hc3_match : ∀ p ∈ plan.cells3, p.1.ports.length = 3 ∧ p.1.ports.Nodup) :
    let vOld : ℕ → ℕ := fun i => origV.getD i 0
    ∀ idx : Fin plan.cells3.length,
      let k := k3S[idx.1]'(ctx.hc3_len ▸ idx.2)
      let N_k : Finset ℕ := {vOld k.1, vOld k.2.1, vOld k.2.2}
      (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_k) ∧
      IsCompGroupCell S B N_k plan.cells3[idx].1 := by
  intro vOld
  let nB := origV.length
  have hS := ctx.hS; have hComp := ctx.hComp
  have hvNew_vOld : ∀ i < nB, vNew (vOld i) = i := ctx.hvNew_vOld
  have hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v := ctx.hvOld_vNew
  have hembR_eq := ctx.hembR_eq; have hNc_sub_B := ctx.hNc_sub_B
  have hrecs3_keys := ctx.hrecs3_keys; have hrecs3_perm := ctx.hrecs3_perm
  have htri_corners_nd := ctx.htri_corners_nd
  have hc3_len := ctx.hc3_len; have hk3_mem := ctx.hk3_mem; have hc3_get := ctx.hc3_get
  have hdec3_odd := ctx.hdec3_odd; have hdec3_ev := ctx.hdec3_ev
  have hnotB : ∀ v < S.graph.n, ∀ c < numC, L.getD v 0 = c → v ∉ B :=
    fun v hv c hc hLv hB' => by have := hComp.2.1; have := hComp.2.2.1 v hv hB'; wr_omega
  have hown1 : ∀ j (hj : j < S.graph.m), (S.graph.edge ⟨j, hj⟩).1 ∉ B →
      edgeOwner S.graph L numC j = L.getD (S.graph.edge ⟨j, hj⟩).1 0 := fun j hj h1B => by
    have he_lt := hS.1 _ (List.getElem_mem hj)
    have hc : L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC := hComp.2.2.2.1 _ he_lt.1 h1B
    unfold edgeOwner; simp only [List.getD_eq_getElem _ _ hj]
    change (if L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).1 0 else _) = _
    exact ite_pos' hc
  have hown2 : ∀ j (hj : j < S.graph.m), (S.graph.edge ⟨j, hj⟩).2 ∉ B →
      edgeOwner S.graph L numC j = L.getD (S.graph.edge ⟨j, hj⟩).2 0 := fun j hj h2B => by
    have he_lt := hS.1 _ (List.getElem_mem hj)
    have hc : L.getD (S.graph.edge ⟨j, hj⟩).2 0 < numC := hComp.2.2.2.1 _ he_lt.2 h2B
    unfold edgeOwner; simp only [List.getD_eq_getElem _ _ hj]
    change (if L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).1 0
            else if L.getD (S.graph.edge ⟨j, hj⟩).2 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).2 0 else numC) = _
    by_cases h1lt : L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC
    · rw [ite_pos' h1lt]
      have h1B : (S.graph.edge ⟨j, hj⟩).1 ∉ B := hnotB _ he_lt.1 _ h1lt rfl
      by_cases heq : (S.graph.edge ⟨j, hj⟩).1 = (S.graph.edge ⟨j, hj⟩).2
      · rw [heq]
      · exact (hComp.2.2.2.2.1 _ he_lt.1 h1B _ he_lt.2 h2B).mpr
          (SimpleGraph.Adj.reachable ⟨heq, S.graph.edge ⟨j, hj⟩, List.getElem_mem hj, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [ite_neg' h1lt, ite_pos' hc]
  have hcell3_cg : ∀ idx : Fin plan.cells3.length,
      let k := k3S[idx.1]'(by wr_omega)
      let N_k : Finset ℕ := {vOld k.1, vOld k.2.1, vOld k.2.2}
      (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_k) ∧
      IsCompGroupCell S B N_k plan.cells3[idx].1 := by
    intro idx k N_k
    simp only [Fin.getElem_fin]
    obtain ⟨⟨rf, hrf_m, hrf0, hrf1, hrf2, hrf_t⟩, hps, hverts, hedges⟩ := hc3_get idx.1 idx.2 (by wr_omega)
    obtain ⟨hz, hfl3, _, hsort_rf⟩ := hdec3_ev rf hrf_m _ hrf_t
    have hk_in : k ∈ k3S := List.getElem_mem _
    obtain ⟨t, _, ht, ht0, ht1, ht2, ht3⟩ := (hk3_mem k).mp hk_in
    have hrt_m : r3S.getD t [] ∈ r3S := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    obtain ⟨hc_t, h3_t, hsort_t⟩ := hdec3_odd _ hrt_m ht3
    obtain ⟨wt, hwt, hwtB, hLwt⟩ := hComp.2.2.2.2.2.1 _ hc_t
    have hNc_eq_Nk : ∀ c < numC, (N c).length = 3 →
        (sort3 (vNew ((N c).getD 0 0)) (vNew ((N c).getD 1 0)) (vNew ((N c).getD 2 0)) = [k.1, k.2.1, k.2.2] ↔
          (N c).toFinset = N_k) := by
      intro c hc h3c
      have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      have hm2 : (N c).getD 2 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
      have h0B := hNc_sub_B c hc _ hm0; have h1B := hNc_sub_B c hc _ hm1; have h2B := hNc_sub_B c hc _ hm2
      have hnd := (hComp.2.2.2.2.2.2.2 c hc).1
      have h01 : (N c).getD 0 0 ≠ (N c).getD 1 0 := fun h => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
        have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
      have h12 : (N c).getD 1 0 ≠ (N c).getD 2 0 := fun h => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
        have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
      have h20 : (N c).getD 2 0 ≠ (N c).getD 0 0 := fun h => by
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
        have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
      have hNc_fin : (N c).toFinset = {(N c).getD 0 0, (N c).getD 1 0, (N c).getD 2 0} := by
        cases hNc : N c with
        | nil => simp [hNc] at h3c
        | cons a0 l1 => cases l1 with | nil => simp [hNc] at h3c | cons a1 l2 =>
          cases l2 with | nil => simp [hNc] at h3c | cons a2 l3 =>
          cases l3 with | nil => ext x; simp | cons _ _ => simp [hNc] at h3c
      obtain ⟨hne01, hne12, hne20⟩ := htri_corners_nd _ hz hfl3
      have hrf_lt : k.1 < nB ∧ k.2.1 < nB ∧ k.2.2 < nB := by
        have := hrecs3_keys _ (hrecs3_perm.mem_iff.mp hrt_m); exact ⟨by wr_omega, by wr_omega, by wr_omega⟩
      have hsort_k : sort3 k.1 k.2.1 k.2.2 = [k.1, k.2.1, k.2.2] := by
        obtain ⟨s0, s1, s2, hs3, hle01, hle12, _⟩ := sort3_spec (P_0.origin plan.cells3[idx.1].2)
          (P_0.origin (evenFaceNext P_0 plan.cells3[idx.1].2))
          (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[idx.1].2)))
        rw [hsort_rf, hrf0, hrf1, hrf2] at hs3
        injection hs3 with e0 htl; injection htl with e1 htl; injection htl with e2 _
        rw [e0, e1, e2]; exact sort3_self hle01 hle12
      have hk_nd3 : k.1 ≠ k.2.1 ∧ k.2.1 ≠ k.2.2 ∧ k.2.2 ≠ k.1 := by
        obtain ⟨s0, s1, s2, hs3, _, _, hset_s⟩ := sort3_spec (P_0.origin plan.cells3[idx.1].2)
          (P_0.origin (evenFaceNext P_0 plan.cells3[idx.1].2))
          (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[idx.1].2)))
        rw [hsort_rf, hrf0, hrf1, hrf2] at hs3
        injection hs3 with e0 htl; injection htl with e1 htl; injection htl with e2 _
        rw [← e0, ← e1, ← e2] at hset_s
        have hcard3 : ({k.1, k.2.1, k.2.2} : Finset ℕ).card = 3 := by
          rw [hset_s, Finset.card_insert_of_notMem (by simp [hne01, hne20.symm]),
            Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · have : ({k.1, k.2.1, k.2.2} : Finset ℕ).card ≤ 2 := by
            rw [h, Finset.insert_idem]; exact (Finset.card_insert_le ..).trans (by simp)
          wr_omega
        · have : ({k.1, k.2.1, k.2.2} : Finset ℕ).card ≤ 2 := by
            rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
          wr_omega
        · have : ({k.1, k.2.1, k.2.2} : Finset ℕ).card ≤ 2 := by
            rw [h, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
          wr_omega
      have hvn01 : vNew ((N c).getD 0 0) ≠ vNew ((N c).getD 1 0) := fun h => h01 (by rw [← (hvOld_vNew _ h0B).2, ← (hvOld_vNew _ h1B).2, h])
      have hvn12 : vNew ((N c).getD 1 0) ≠ vNew ((N c).getD 2 0) := fun h => h12 (by rw [← (hvOld_vNew _ h1B).2, ← (hvOld_vNew _ h2B).2, h])
      have hvn20 : vNew ((N c).getD 2 0) ≠ vNew ((N c).getD 0 0) := fun h => h20 (by rw [← (hvOld_vNew _ h2B).2, ← (hvOld_vNew _ h0B).2, h])
      rw [← hsort_k, sort3_eq_iff_toFinset hvn01 hvn12 hvn20 hk_nd3.1 hk_nd3.2.1 hk_nd3.2.2, hNc_fin]
      constructor
      · intro hset
        have himg := congrArg (Finset.image vOld) hset
        simp only [Finset.image_insert, Finset.image_singleton,
          (hvOld_vNew _ h0B).2, (hvOld_vNew _ h1B).2, (hvOld_vNew _ h2B).2] at himg
        exact himg
      · intro hset
        have himg := congrArg (Finset.image vNew) hset
        simp only [N_k, Finset.image_insert, Finset.image_singleton,
          hvNew_vOld _ hrf_lt.1, hvNew_vOld _ hrf_lt.2.1, hvNew_vOld _ hrf_lt.2.2] at himg
        exact himg
    have hports_fin : plan.cells3[idx.1].1.ports.toFinset = N_k := by
      rw [hps]
      obtain ⟨s0, s1, s2, hs3, _, _, hset_s⟩ := sort3_spec (P_0.origin plan.cells3[idx.1].2)
        (P_0.origin (evenFaceNext P_0 plan.cells3[idx.1].2))
        (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[idx.1].2)))
      rw [hsort_rf, hrf0, hrf1, hrf2] at hs3
      injection hs3 with e0 htl; injection htl with e1 htl; injection htl with e2 _
      rw [← e0, ← e1, ← e2] at hset_s
      have himg := congrArg (Finset.image vOld) hset_s.symm
      simp only [Finset.image_insert, Finset.image_singleton] at himg
      simpa [N_k, vOld] using himg
    have hcard_Nk : N_k.card = 3 := by
      rw [← hports_fin, List.toFinset_card_of_nodup (hc3_match _ (List.getElem_mem idx.2)).2]
      exact (hc3_match _ (List.getElem_mem idx.2)).1
    have hex_w : ∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_k := by
      refine ⟨wt, hwt, hwtB, ?_⟩
      rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hwt hwtB, hLwt]
      exact (hNc_eq_Nk _ hc_t h3_t).mp (by rw [hsort_t, ht0, ht1, ht2])
    refine ⟨hex_w, hports_fin, ?_, ?_⟩
    · intro v
      have hps_iff : v ∈ [origV.getD (P_0.origin plan.cells3[idx.1].2) 0,
          origV.getD (P_0.origin (evenFaceNext P_0 plan.cells3[idx.1].2)) 0,
          origV.getD (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[idx.1].2))) 0] ↔ v ∈ N_k := by
        rw [← hports_fin, hps, List.mem_toFinset]
      rw [hverts, hps_iff]
      constructor
      · rintro (h | ⟨r, hr, h0, h1, h2, h3, hv⟩)
        · exact Or.inl h
        · obtain ⟨hc, h3c, hsc⟩ := hdec3_odd r hr h3
          obtain ⟨hv_lt, hLv⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv
          have hvB : v ∉ B := hnotB v hv_lt _ hc hLv
          refine Or.inr ⟨hv_lt, hvB, ?_⟩
          rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB, hLv]
          exact (hNc_eq_Nk _ hc h3c).mp (by rw [hsc, h0, h1, h2])
      · rintro (h | ⟨hv_lt, hvB, hN_eq⟩)
        · exact Or.inl h
        · right
          wr_set c := L.getD v 0
          have hc : c < numC := hComp.2.2.2.1 v hv_lt hvB
          have hN_fin : (N c).toFinset = N_k := (omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB).symm.trans hN_eq
          have h3c : (N c).length = 3 := by
            rw [← List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1, hN_fin, hcard_Nk]
          have hsc := (hNc_eq_Nk c hc h3c).mpr hN_fin
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm2 : (N c).getD 2 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          refine ⟨[k.1, k.2.1, k.2.2, 2 * c + 1], hrecs3_perm.mem_iff.mpr (List.mem_append_right _ ?_), rfl, rfl, rfl,
            by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
          · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range]
            refine ⟨c, hc, ?_⟩
            rw [ite_pos' h3c, hembR_eq _ (hNc_sub_B c hc _ hm0), hembR_eq _ (hNc_sub_B c hc _ hm1),
              hembR_eq _ (hNc_sub_B c hc _ hm2), hsc]; simp
          · rw [show ([k.1, k.2.1, k.2.2, 2 * c + 1]).getD 3 0 / 2 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceVerts_iff L S.graph.n numC hc).mpr ⟨hv_lt, rfl⟩
    · intro j; rw [hedges]
      constructor
      · rintro ⟨r, hr, h0, h1, h2, h3, hjE⟩
        obtain ⟨hc, h3c, hsc⟩ := hdec3_odd r hr h3
        obtain ⟨hj_lt, hown⟩ := (mem_pieceEdgeIds_iff S.graph L numC hc).mp hjE
        have hN_fin : (N (r.getD 3 0 / 2)).toFinset = N_k := (hNc_eq_Nk _ hc h3c).mp (by rw [hsc, h0, h1, h2])
        have hchar := (edgeOwner_eq_iff hS.1 hComp hc hj_lt).mp hown
        refine ⟨hj_lt, ?_⟩
        rcases hchar with ⟨hv1, _⟩ | ⟨hv2, _⟩
        · left
          obtain ⟨h1_lt, hL1⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv1
          have heq1 : (S.graph.edges.getD j (0, 0)).1 = (S.graph.edge ⟨j, hj_lt⟩).1 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
          rw [heq1] at h1_lt hL1
          have h1B : (S.graph.edge ⟨j, hj_lt⟩).1 ∉ B := hnotB _ h1_lt _ hc hL1
          exact ⟨h1B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h1_lt h1B, hL1, hN_fin]⟩
        · right
          obtain ⟨h2_lt, hL2⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv2
          have heq2 : (S.graph.edges.getD j (0, 0)).2 = (S.graph.edge ⟨j, hj_lt⟩).2 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
          rw [heq2] at h2_lt hL2
          have h2B : (S.graph.edge ⟨j, hj_lt⟩).2 ∉ B := hnotB _ h2_lt _ hc hL2
          exact ⟨h2B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h2_lt h2B, hL2, hN_fin]⟩
      · rintro ⟨hj_lt, ⟨h1B, hN1⟩ | ⟨h2B, hN2⟩⟩
        · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
          wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).1 0
          have hc : c < numC := hComp.2.2.2.1 _ he_lt.1 h1B
          have hN_fin : (N c).toFinset = N_k := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.1 h1B).symm.trans hN1
          have h3c : (N c).length = 3 := by rw [← List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1, hN_fin, hcard_Nk]
          have hsc := (hNc_eq_Nk c hc h3c).mpr hN_fin
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm2 : (N c).getD 2 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          refine ⟨[k.1, k.2.1, k.2.2, 2 * c + 1], hrecs3_perm.mem_iff.mpr (List.mem_append_right _ ?_), rfl, rfl, rfl,
            by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
          · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨c, hc, ?_⟩
            rw [ite_pos' h3c, hembR_eq _ (hNc_sub_B c hc _ hm0), hembR_eq _ (hNc_sub_B c hc _ hm1),
              hembR_eq _ (hNc_sub_B c hc _ hm2), hsc]; simp
          · rw [show ([k.1, k.2.1, k.2.2, 2 * c + 1]).getD 3 0 / 2 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown1 j hj_lt h1B⟩
        · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
          wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).2 0
          have hc : c < numC := hComp.2.2.2.1 _ he_lt.2 h2B
          have hN_fin : (N c).toFinset = N_k := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.2 h2B).symm.trans hN2
          have h3c : (N c).length = 3 := by rw [← List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1, hN_fin, hcard_Nk]
          have hsc := (hNc_eq_Nk c hc h3c).mpr hN_fin
          have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          have hm2 : (N c).getD 2 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
          refine ⟨[k.1, k.2.1, k.2.2, 2 * c + 1], hrecs3_perm.mem_iff.mpr (List.mem_append_right _ ?_), rfl, rfl, rfl,
            by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
          · simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨c, hc, ?_⟩
            rw [ite_pos' h3c, hembR_eq _ (hNc_sub_B c hc _ hm0), hembR_eq _ (hNc_sub_B c hc _ hm1),
              hembR_eq _ (hNc_sub_B c hc _ hm2), hsc]; simp
          · rw [show ([k.1, k.2.1, k.2.2, 2 * c + 1]).getD 3 0 / 2 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown2 j hj_lt h2B⟩
  exact hcell3_cg

private theorem dgs_hcell2_cls {S : Society} {B : Finset ℕ} {numC : ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {origV origE embR : List ℕ} {C_B : Graph} {P_0 : PosRot}
    {isEven : Bool} {d_0 : ℕ} {triRecs : List (List ℕ)} {plan : DiskExpansionPlan}
    {r3S r2S r10S : List (List ℕ)} {k3S k2S : List (ℕ × ℕ × ℕ)} {k10S : List (ℕ × ℕ)}
    {vNew : ℕ → ℕ}
    (ctx : DiskGroupSetup S B numC L N origV origE embR C_B P_0 isEven d_0 triRecs plan
      r3S r2S r10S k3S k2S k10S vNew) :
    let vOld : ℕ → ℕ := fun i => origV.getD i 0
    ∀ idx : Fin plan.cells2.length,
      let k := k2S[idx.1]'(ctx.hc2_len ▸ idx.2)
      (k.2.2 = 1 →
        (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = {vOld k.1, vOld k.2.1}) ∧
        IsCompGroupCell S B {vOld k.1, vOld k.2.1} plan.cells2[idx].1) ∧
      (k.2.2 = 2 →
        (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
          s((S.graph.edge j).1, (S.graph.edge j).2) = s(vOld k.1, vOld k.2.1)) ∧
        IsTrueAdjCell S s(vOld k.1, vOld k.2.1) plan.cells2[idx].1) := by
  intro vOld
  let nB := origV.length
  have hS := ctx.hS; have hComp := ctx.hComp; have hP0 := ctx.hP0; have hP0_n := ctx.hP0_n
  have hvOld_mem : ∀ i < nB, vOld i ∈ B := ctx.hvOld_mem
  have hvNew_vOld : ∀ i < nB, vNew (vOld i) = i := ctx.hvNew_vOld
  have hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v := ctx.hvOld_vNew
  have hembR_eq := ctx.hembR_eq; have hNc_sub_B := ctx.hNc_sub_B
  have hCB_m := ctx.hCB_m; have hCB_edge_spec := ctx.hCB_edge_spec; have hmem_origE := ctx.hmem_origE
  have hrecs2_perm := ctx.hrecs2_perm
  have hc2_len := ctx.hc2_len; have hk2_mem := ctx.hk2_mem; have hc2_get := ctx.hc2_get
  have hdec2_0 := ctx.hdec2_0
  have hdec2_1 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 1 → let c := r.getD 2 0 / 3; c < numC ∧ (N c).length = 2 ∧ (N c).toFinset = {vOld (r.getD 0 0), vOld (r.getD 1 0)} := ctx.hdec2_1
  have hdec2_2 : ∀ r ∈ r2S, r.getD 2 0 % 3 = 2 → let j := r.getD 2 0 / 3; j < C_B.m ∧ ∃ hjOrig : origE.getD j 0 < S.graph.m, s((S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1, (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2) = s(vOld (r.getD 0 0), vOld (r.getD 1 0)) := ctx.hdec2_2
  have hnotB : ∀ v < S.graph.n, ∀ c < numC, L.getD v 0 = c → v ∉ B :=
    fun v hv c hc hLv hB' => by have := hComp.2.1; have := hComp.2.2.1 v hv hB'; wr_omega
  have hown1 : ∀ j (hj : j < S.graph.m), (S.graph.edge ⟨j, hj⟩).1 ∉ B →
      edgeOwner S.graph L numC j = L.getD (S.graph.edge ⟨j, hj⟩).1 0 := fun j hj h1B => by
    have he_lt := hS.1 _ (List.getElem_mem hj)
    have hc : L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC := hComp.2.2.2.1 _ he_lt.1 h1B
    unfold edgeOwner; simp only [List.getD_eq_getElem _ _ hj]
    change (if L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).1 0 else _) = _
    exact ite_pos' hc
  have hown2 : ∀ j (hj : j < S.graph.m), (S.graph.edge ⟨j, hj⟩).2 ∉ B →
      edgeOwner S.graph L numC j = L.getD (S.graph.edge ⟨j, hj⟩).2 0 := fun j hj h2B => by
    have he_lt := hS.1 _ (List.getElem_mem hj)
    have hc : L.getD (S.graph.edge ⟨j, hj⟩).2 0 < numC := hComp.2.2.2.1 _ he_lt.2 h2B
    unfold edgeOwner; simp only [List.getD_eq_getElem _ _ hj]
    change (if L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).1 0
            else if L.getD (S.graph.edge ⟨j, hj⟩).2 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).2 0 else numC) = _
    by_cases h1lt : L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC
    · rw [ite_pos' h1lt]
      have h1B : (S.graph.edge ⟨j, hj⟩).1 ∉ B := hnotB _ he_lt.1 _ h1lt rfl
      by_cases heq : (S.graph.edge ⟨j, hj⟩).1 = (S.graph.edge ⟨j, hj⟩).2
      · rw [heq]
      · exact (hComp.2.2.2.2.1 _ he_lt.1 h1B _ he_lt.2 h2B).mpr
          (SimpleGraph.Adj.reachable ⟨heq, S.graph.edge ⟨j, hj⟩, List.getElem_mem hj, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [ite_neg' h1lt, ite_pos' hc]
  have hcell2_cls : ∀ idx : Fin plan.cells2.length,
      let k := k2S[idx.1]'(by wr_omega)
      (k.2.2 = 1 →
        (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = {vOld k.1, vOld k.2.1}) ∧
        IsCompGroupCell S B {vOld k.1, vOld k.2.1} plan.cells2[idx].1) ∧
      (k.2.2 = 2 →
        (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
          s((S.graph.edge j).1, (S.graph.edge j).2) = s(vOld k.1, vOld k.2.1)) ∧
        IsTrueAdjCell S s(vOld k.1, vOld k.2.1) plan.cells2[idx].1) := by
    intro idx k
    simp only [Fin.getElem_fin]
    obtain ⟨hkd12, ⟨rd, hrd_m, hrd0, hrd1, hrd_t⟩, hps, hcase1, hcase2⟩ := hc2_get idx.1 idx.2 (by wr_omega)
    obtain ⟨hd, hdo, hdt, hlt_ab⟩ := hdec2_0 rd hrd_m _ hrd_t
    have hk_in : k ∈ k2S := List.getElem_mem _
    obtain ⟨_, t, _, ht, ht0, ht1, ht2⟩ := (hk2_mem k).mp hk_in
    have hrt_m : r2S.getD t [] ∈ r2S := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hka : k.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrd0, ← hdo]; exact P_0.origin_lt hP0 hd
    have hkb : k.2.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrd1, ← hdt]; exact P_0.origin_lt hP0 (twin_lt hd)
    have hkab : k.1 < k.2.1 := by rw [← hrd0, ← hrd1]; exact hlt_ab
    have hvne : vOld k.1 ≠ vOld k.2.1 := fun h => by
      have := congrArg vNew h; rw [hvNew_vOld _ hka, hvNew_vOld _ hkb] at this; wr_omega
    constructor
    · intro hkd1
      obtain ⟨hverts, hedges⟩ := hcase1 hkd1
      obtain ⟨hc_t, h2_t, hNt_fin⟩ := hdec2_1 _ hrt_m (by wr_omega)
      rw [ht0, ht1] at hNt_fin
      obtain ⟨wt, hwt, hwtB, hLwt⟩ := hComp.2.2.2.2.2.1 _ hc_t
      have hex_w : ∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = {vOld k.1, vOld k.2.1} :=
        ⟨wt, hwt, hwtB, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hwt hwtB, hLwt, hNt_fin]⟩
      have hcard2 : ({vOld k.1, vOld k.2.1} : Finset ℕ).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hvne]), Finset.card_singleton]
      have hports_fin : plan.cells2[idx.1].1.ports.toFinset = {vOld k.1, vOld k.2.1} := by
        rw [hps]; dsimp only [k, vOld]; simp
      have hmk_c2 : ∀ c < numC, (N c).toFinset = {vOld k.1, vOld k.2.1} →
          [k.1, k.2.1, 3 * c + 1] ∈ r2S := by
        intro c hc hN_fin
        have h2c : (N c).length = 2 := by rw [← List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1, hN_fin, hcard2]
        have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm1 : (N c).getD 1 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have h0B := hNc_sub_B c hc _ hm0; have h1B := hNc_sub_B c hc _ hm1
        have hnd := (hComp.2.2.2.2.2.2.2 c hc).1
        have hne01 : (N c).getD 0 0 ≠ (N c).getD 1 0 := fun h => by
          rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
          have := (List.Nodup.getElem_inj_iff hnd).mp h; wr_omega
        have hmem0 : (N c).getD 0 0 ∈ ({vOld k.1, vOld k.2.1} : Finset ℕ) := hN_fin ▸ List.mem_toFinset.mpr hm0
        have hmem1 : (N c).getD 1 0 ∈ ({vOld k.1, vOld k.2.1} : Finset ℕ) := hN_fin ▸ List.mem_toFinset.mpr hm1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1
        rw [hrecs2_perm.mem_iff]; apply List.mem_append_left; apply List.mem_append_right
        simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨c, hc, ?_⟩
        rw [ite_pos' h2c, hembR_eq _ h0B, hembR_eq _ h1B]
        rcases hmem0 with h0a | h0b <;> rcases hmem1 with h1a | h1b
        · exact absurd (h0a.trans h1a.symm) hne01
        · rw [h0a, h1b, hvNew_vOld _ hka, hvNew_vOld _ hkb, ite_neg' (by wr_omega)]; simp
        · rw [h0b, h1a, hvNew_vOld _ hka, hvNew_vOld _ hkb, ite_pos' hkab]; simp
        · exact absurd (h0b.trans h1b.symm) hne01
      refine ⟨hex_w, hports_fin, ?_, ?_⟩
      · intro v
        have hps2_iff : v ∈ [origV.getD k.1 0, origV.getD k.2.1 0] ↔ v ∈ ({vOld k.1, vOld k.2.1} : Finset ℕ) := by
          simp [vOld]
        rw [hverts, hps2_iff]
        constructor
        · rintro (h | ⟨r, hr, h0, h1, h2, hv⟩)
          · exact Or.inl h
          · obtain ⟨hc, _, hNc_f⟩ := hdec2_1 r hr h2
            obtain ⟨hv_lt, hLv⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv
            have hvB : v ∉ B := hnotB v hv_lt _ hc hLv
            exact Or.inr ⟨hv_lt, hvB, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB, hLv, hNc_f, h0, h1]⟩
        · rintro (h | ⟨hv_lt, hvB, hN_eq⟩)
          · exact Or.inl h
          · right
            wr_set c := L.getD v 0; have hc : c < numC := hComp.2.2.2.1 v hv_lt hvB
            have hN_fin : (N c).toFinset = {vOld k.1, vOld k.2.1} := (omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB).symm.trans hN_eq
            refine ⟨[k.1, k.2.1, 3 * c + 1], hmk_c2 c hc hN_fin, rfl, rfl,
              by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, k.2.1, 3 * c + 1]).getD 2 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceVerts_iff L S.graph.n numC hc).mpr ⟨hv_lt, rfl⟩
      · intro j; rw [hedges]
        constructor
        · rintro ⟨r, hr, h0, h1, h2, hjE⟩
          obtain ⟨hc, _, hNc_f⟩ := hdec2_1 r hr h2
          obtain ⟨hj_lt, hown⟩ := (mem_pieceEdgeIds_iff S.graph L numC hc).mp hjE
          have hchar := (edgeOwner_eq_iff hS.1 hComp hc hj_lt).mp hown
          refine ⟨hj_lt, ?_⟩
          rcases hchar with ⟨hv1, _⟩ | ⟨hv2, _⟩
          · left; obtain ⟨h1_lt, hL1⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv1
            have heq1 : (S.graph.edges.getD j (0, 0)).1 = (S.graph.edge ⟨j, hj_lt⟩).1 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
            rw [heq1] at h1_lt hL1
            have h1B : (S.graph.edge ⟨j, hj_lt⟩).1 ∉ B := hnotB _ h1_lt _ hc hL1
            exact ⟨h1B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h1_lt h1B, hL1, hNc_f, h0, h1]⟩
          · right; obtain ⟨h2_lt, hL2⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv2
            have heq2 : (S.graph.edges.getD j (0, 0)).2 = (S.graph.edge ⟨j, hj_lt⟩).2 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
            rw [heq2] at h2_lt hL2
            have h2B : (S.graph.edge ⟨j, hj_lt⟩).2 ∉ B := hnotB _ h2_lt _ hc hL2
            exact ⟨h2B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h2_lt h2B, hL2, hNc_f, h0, h1]⟩
        · rintro ⟨hj_lt, ⟨h1B, hN1⟩ | ⟨h2B, hN2⟩⟩
          · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
            wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).1 0; have hc : c < numC := hComp.2.2.2.1 _ he_lt.1 h1B
            have hN_fin : (N c).toFinset = {vOld k.1, vOld k.2.1} := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.1 h1B).symm.trans hN1
            refine ⟨[k.1, k.2.1, 3 * c + 1], hmk_c2 c hc hN_fin, rfl, rfl,
              by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, k.2.1, 3 * c + 1]).getD 2 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown1 j hj_lt h1B⟩
          · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
            wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).2 0; have hc : c < numC := hComp.2.2.2.1 _ he_lt.2 h2B
            have hN_fin : (N c).toFinset = {vOld k.1, vOld k.2.1} := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.2 h2B).symm.trans hN2
            refine ⟨[k.1, k.2.1, 3 * c + 1], hmk_c2 c hc hN_fin, rfl, rfl,
              by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, k.2.1, 3 * c + 1]).getD 2 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown2 j hj_lt h2B⟩
    · intro hkd2
      obtain ⟨hverts, hedges⟩ := hcase2 hkd2
      obtain ⟨hj_t, hjOrig_t, hsym_t⟩ := hdec2_2 _ hrt_m (by wr_omega)
      rw [ht0, ht1] at hsym_t
      obtain ⟨_, h1B_t, h2B_t, _, _⟩ := hCB_edge_spec _ hj_t
      refine ⟨⟨⟨origE.getD ((r2S.getD t []).getD 2 0 / 3) 0, hjOrig_t⟩, h1B_t, h2B_t, hsym_t⟩,
        fun x => by rw [hps]; dsimp only [k, vOld]; simp [Sym2.mem_iff],
        fun x => by rw [hverts]; dsimp only [k, vOld]; simp [Sym2.mem_iff], fun j => ?_⟩
      rw [hedges]
      constructor
      · rintro ⟨r, hr, h0, h1, h2, rfl⟩
        obtain ⟨hj_r, hjOrig_r, hsym_r⟩ := hdec2_2 r hr h2
        exact ⟨hjOrig_r, by rw [hsym_r, h0, h1]⟩
      · rintro ⟨hj_lt, hsym⟩
        have h12 : ((S.graph.edge ⟨j, hj_lt⟩).1 = vOld k.1 ∧ (S.graph.edge ⟨j, hj_lt⟩).2 = vOld k.2.1) ∨
                   ((S.graph.edge ⟨j, hj_lt⟩).1 = vOld k.2.1 ∧ (S.graph.edge ⟨j, hj_lt⟩).2 = vOld k.1) :=
          Sym2.eq_iff.mp hsym
        have h1B : (S.graph.edge ⟨j, hj_lt⟩).1 ∈ B := by rcases h12 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact hvOld_mem _ (by wr_omega)
        have h2B : (S.graph.edge ⟨j, hj_lt⟩).2 ∈ B := by rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact hvOld_mem _ (by wr_omega)
        have hj_mem : j ∈ origE := hmem_origE j hj_lt h1B h2B
        obtain ⟨ji, hji, hji_eq⟩ := List.mem_iff_getElem.mp hj_mem
        have hji_CB : ji < C_B.m := hCB_m ▸ hji
        obtain ⟨hjOrig_i, _, _, hei1, hei2⟩ := hCB_edge_spec ji hji_CB
        have hjOrig_eq : origE.getD ji 0 = j := by rw [List.getD_eq_getElem _ _ hji, hji_eq]
        refine ⟨[k.1, k.2.1, 3 * ji + 2], hrecs2_perm.mem_iff.mpr (List.mem_append_right _ ?_), rfl, rfl,
          by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
        · simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨ji, hji_CB, ?_⟩
          have hfe : (⟨origE.getD ji 0, hjOrig_i⟩ : Fin S.graph.m) = ⟨j, hj_lt⟩ := Fin.ext hjOrig_eq
          have h1' : (C_B.edges.getD ji (0, 0)).1 = vNew (S.graph.edge ⟨j, hj_lt⟩).1 := by rw [hei1, hfe]
          have h2' : (C_B.edges.getD ji (0, 0)).2 = vNew (S.graph.edge ⟨j, hj_lt⟩).2 := by rw [hei2, hfe]
          rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha] at h1'; rw [hb] at h2'; rw [hvNew_vOld _ hka] at h1'; rw [hvNew_vOld _ hkb] at h2'
            rw [h1', h2', ite_neg' (by wr_omega), ite_neg' (by wr_omega)]; simp
          · rw [ha] at h1'; rw [hb] at h2'; rw [hvNew_vOld _ hkb] at h1'; rw [hvNew_vOld _ hka] at h2'
            rw [h1', h2', ite_neg' (by wr_omega), ite_pos' hkab]; simp
        · rw [show ([k.1, k.2.1, 3 * ji + 2]).getD 2 0 / 3 = ji by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, hjOrig_eq]
  exact hcell2_cls

private theorem dgs_hcell10_cls {S : Society} {B : Finset ℕ} {numC : ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {origV origE embR : List ℕ} {C_B : Graph} {P_0 : PosRot}
    {isEven : Bool} {d_0 : ℕ} {triRecs : List (List ℕ)} {plan : DiskExpansionPlan}
    {r3S r2S r10S : List (List ℕ)} {k3S k2S : List (ℕ × ℕ × ℕ)} {k10S : List (ℕ × ℕ)}
    {vNew : ℕ → ℕ}
    (ctx : DiskGroupSetup S B numC L N origV origE embR C_B P_0 isEven d_0 triRecs plan
      r3S r2S r10S k3S k2S k10S vNew) :
    let vOld : ℕ → ℕ := fun i => origV.getD i 0
    ∀ idx : Fin plan.cells10.length,
      let k := k10S[idx.1]'(ctx.hc10_len ▸ idx.2)
      (k.2 = 0 →
        (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = ∅) ∧
        IsCompGroupCell S B ∅ plan.cells10[idx].1) ∧
      (k.2 = 1 →
        (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = {vOld k.1}) ∧
        IsCompGroupCell S B {vOld k.1} plan.cells10[idx].1) ∧
      (k.2 = 2 →
        (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
          s((S.graph.edge j).1, (S.graph.edge j).2) = s(vOld k.1, vOld k.1)) ∧
        IsTrueAdjCell S s(vOld k.1, vOld k.1) plan.cells10[idx].1) := by
  intro vOld
  let nB := origV.length
  have hS := ctx.hS; have hComp := ctx.hComp
  have hvOld_mem : ∀ i < nB, vOld i ∈ B := ctx.hvOld_mem
  have hvNew_vOld : ∀ i < nB, vNew (vOld i) = i := ctx.hvNew_vOld
  have hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v := ctx.hvOld_vNew
  have hembR_eq := ctx.hembR_eq; have hNc_sub_B := ctx.hNc_sub_B
  have hCB_m := ctx.hCB_m; have hCB_edge_spec := ctx.hCB_edge_spec; have hmem_origE := ctx.hmem_origE
  have hrecs10_keys := ctx.hrecs10_keys; have hrecs10_perm := ctx.hrecs10_perm
  have hc10_len := ctx.hc10_len; have hk10_mem := ctx.hk10_mem; have hc10_get := ctx.hc10_get
  have hdec10_0 := ctx.hdec10_0
  have hdec10_1 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 1 → let c := r.getD 1 0 / 3; c < numC ∧ (N c).length = 1 ∧ (N c).toFinset = {vOld (r.getD 0 0)} := ctx.hdec10_1
  have hdec10_2 : ∀ r ∈ r10S, r.getD 1 0 % 3 = 2 → let j := r.getD 1 0 / 3; j < C_B.m ∧ ∃ hjOrig : origE.getD j 0 < S.graph.m, s((S.graph.edge ⟨origE.getD j 0, hjOrig⟩).1, (S.graph.edge ⟨origE.getD j 0, hjOrig⟩).2) = s(vOld (r.getD 0 0), vOld (r.getD 0 0)) := ctx.hdec10_2
  have hnotB : ∀ v < S.graph.n, ∀ c < numC, L.getD v 0 = c → v ∉ B :=
    fun v hv c hc hLv hB' => by have := hComp.2.1; have := hComp.2.2.1 v hv hB'; wr_omega
  have hown1 : ∀ j (hj : j < S.graph.m), (S.graph.edge ⟨j, hj⟩).1 ∉ B →
      edgeOwner S.graph L numC j = L.getD (S.graph.edge ⟨j, hj⟩).1 0 := fun j hj h1B => by
    have he_lt := hS.1 _ (List.getElem_mem hj)
    have hc : L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC := hComp.2.2.2.1 _ he_lt.1 h1B
    unfold edgeOwner; simp only [List.getD_eq_getElem _ _ hj]
    change (if L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).1 0 else _) = _
    exact ite_pos' hc
  have hown2 : ∀ j (hj : j < S.graph.m), (S.graph.edge ⟨j, hj⟩).2 ∉ B →
      edgeOwner S.graph L numC j = L.getD (S.graph.edge ⟨j, hj⟩).2 0 := fun j hj h2B => by
    have he_lt := hS.1 _ (List.getElem_mem hj)
    have hc : L.getD (S.graph.edge ⟨j, hj⟩).2 0 < numC := hComp.2.2.2.1 _ he_lt.2 h2B
    unfold edgeOwner; simp only [List.getD_eq_getElem _ _ hj]
    change (if L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).1 0
            else if L.getD (S.graph.edge ⟨j, hj⟩).2 0 < numC then L.getD (S.graph.edge ⟨j, hj⟩).2 0 else numC) = _
    by_cases h1lt : L.getD (S.graph.edge ⟨j, hj⟩).1 0 < numC
    · rw [ite_pos' h1lt]
      have h1B : (S.graph.edge ⟨j, hj⟩).1 ∉ B := hnotB _ he_lt.1 _ h1lt rfl
      by_cases heq : (S.graph.edge ⟨j, hj⟩).1 = (S.graph.edge ⟨j, hj⟩).2
      · rw [heq]
      · exact (hComp.2.2.2.2.1 _ he_lt.1 h1B _ he_lt.2 h2B).mpr
          (SimpleGraph.Adj.reachable ⟨heq, S.graph.edge ⟨j, hj⟩, List.getElem_mem hj, Or.inl ⟨rfl, rfl⟩⟩)
    · rw [ite_neg' h1lt, ite_pos' hc]
  have hcell10_cls : ∀ idx : Fin plan.cells10.length,
      let k := k10S[idx.1]'(by wr_omega)
      (k.2 = 0 →
        (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = ∅) ∧
        IsCompGroupCell S B ∅ plan.cells10[idx].1) ∧
      (k.2 = 1 →
        (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = {vOld k.1}) ∧
        IsCompGroupCell S B {vOld k.1} plan.cells10[idx].1) ∧
      (k.2 = 2 →
        (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
          s((S.graph.edge j).1, (S.graph.edge j).2) = s(vOld k.1, vOld k.1)) ∧
        IsTrueAdjCell S s(vOld k.1, vOld k.1) plan.cells10[idx].1) := by
    intro idx k
    simp only [Fin.getElem_fin]
    obtain ⟨hp2, h0, h1, h2⟩ := hc10_get idx.1 idx.2 (by wr_omega)
    have hk_in : k ∈ k10S := List.getElem_mem _
    obtain ⟨t, _, ht, ht0, ht1⟩ := (hk10_mem k).mp hk_in
    have hrt_m : r10S.getD t [] ∈ r10S := by
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
    have hku : k.1 < nB := ht0 ▸ hrecs10_keys _ (hrecs10_perm.mem_iff.mp hrt_m)
    refine ⟨?_, ?_, ?_⟩
    · intro hkd0
      obtain ⟨hp0, hverts, hedges⟩ := h0 hkd0
      obtain ⟨hc_t, h0_t, hk1_0⟩ := hdec10_0 _ hrt_m (by wr_omega)
      rw [ht0] at hk1_0
      obtain ⟨wt, hwt, hwtB, hLwt⟩ := hComp.2.2.2.2.2.1 _ hc_t
      have hNt_e : (N ((r10S.getD t []).getD 1 0 / 3)).toFinset = ∅ := by
        rw [List.length_eq_zero_iff.mp h0_t]; rfl
      have hmk_c0 : ∀ c < numC, (N c).toFinset = ∅ →
          [k.1, 3 * c] ∈ r10S := fun c hc hNe => by
        rw [hk1_0, hrecs10_perm.mem_iff]; apply List.mem_append_left; apply List.mem_append_left
        simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range]
        exact ⟨c, hc, by
          have hl0 : (N c).length = 0 := List.length_eq_zero_iff.mpr (by
            cases h : N c with | nil => rfl | cons a tl =>
            have : a ∈ (N c).toFinset := by rw [h]; simp
            rw [hNe] at this; simp at this)
          rw [ite_pos' hl0]; simp⟩
      refine ⟨⟨wt, hwt, hwtB, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hwt hwtB, hLwt, hNt_e]⟩,
        by rw [hp0]; rfl, ?_, ?_⟩
      · intro v; rw [hverts]; simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨r, hr, _, h0r, hv⟩
          obtain ⟨hc, hl0, _⟩ := hdec10_0 r hr h0r
          obtain ⟨hv_lt, hLv⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv
          have hvB : v ∉ B := hnotB v hv_lt _ hc hLv
          exact ⟨hv_lt, hvB, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB, hLv, List.length_eq_zero_iff.mp hl0]; rfl⟩
        · rintro ⟨hv_lt, hvB, hNe⟩
          wr_set c := L.getD v 0; have hc : c < numC := hComp.2.2.2.1 v hv_lt hvB
          have hN_fin : (N c).toFinset = ∅ := (omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB).symm.trans hNe
          refine ⟨[k.1, 3 * c], hmk_c0 c hc hN_fin, rfl, by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
          rw [show ([k.1, 3 * c]).getD 1 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
          exact (mem_pieceVerts_iff L S.graph.n numC hc).mpr ⟨hv_lt, rfl⟩
      · intro j; rw [hedges]
        constructor
        · rintro ⟨r, hr, _, h0r, hjE⟩
          obtain ⟨hc, hl0, _⟩ := hdec10_0 r hr h0r
          obtain ⟨hj_lt, hown⟩ := (mem_pieceEdgeIds_iff S.graph L numC hc).mp hjE
          have hchar := (edgeOwner_eq_iff hS.1 hComp hc hj_lt).mp hown
          refine ⟨hj_lt, ?_⟩
          rcases hchar with ⟨hv1, _⟩ | ⟨hv2, _⟩
          · left; obtain ⟨h1_lt, hL1⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv1
            have heq1 : (S.graph.edges.getD j (0, 0)).1 = (S.graph.edge ⟨j, hj_lt⟩).1 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
            rw [heq1] at h1_lt hL1
            have h1B : (S.graph.edge ⟨j, hj_lt⟩).1 ∉ B := hnotB _ h1_lt _ hc hL1
            exact ⟨h1B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h1_lt h1B, hL1, List.length_eq_zero_iff.mp hl0]; rfl⟩
          · right; obtain ⟨h2_lt, hL2⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv2
            have heq2 : (S.graph.edges.getD j (0, 0)).2 = (S.graph.edge ⟨j, hj_lt⟩).2 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
            rw [heq2] at h2_lt hL2
            have h2B : (S.graph.edge ⟨j, hj_lt⟩).2 ∉ B := hnotB _ h2_lt _ hc hL2
            exact ⟨h2B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h2_lt h2B, hL2, List.length_eq_zero_iff.mp hl0]; rfl⟩
        · rintro ⟨hj_lt, ⟨h1B, hN1⟩ | ⟨h2B, hN2⟩⟩
          · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
            wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).1 0; have hc : c < numC := hComp.2.2.2.1 _ he_lt.1 h1B
            have hN_fin : (N c).toFinset = ∅ := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.1 h1B).symm.trans hN1
            refine ⟨[k.1, 3 * c], hmk_c0 c hc hN_fin, rfl, by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, 3 * c]).getD 1 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown1 j hj_lt h1B⟩
          · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
            wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).2 0; have hc : c < numC := hComp.2.2.2.1 _ he_lt.2 h2B
            have hN_fin : (N c).toFinset = ∅ := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.2 h2B).symm.trans hN2
            refine ⟨[k.1, 3 * c], hmk_c0 c hc hN_fin, rfl, by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, 3 * c]).getD 1 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown2 j hj_lt h2B⟩
    · intro hkd1
      obtain ⟨hp1, hverts, hedges⟩ := h1 hkd1
      obtain ⟨hc_t, _, hNt_fin⟩ := hdec10_1 _ hrt_m (by wr_omega)
      rw [ht0] at hNt_fin
      obtain ⟨wt, hwt, hwtB, hLwt⟩ := hComp.2.2.2.2.2.1 _ hc_t
      have hmk_c1 : ∀ c < numC, (N c).toFinset = {vOld k.1} →
          [k.1, 3 * c + 1] ∈ r10S := fun c hc hN1 => by
        have hl1 : (N c).length = 1 := by rw [← List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c hc).1, hN1]; simp
        have hm0 : (N c).getD 0 0 ∈ N c := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have heq0 : (N c).getD 0 0 = vOld k.1 := Finset.mem_singleton.mp (hN1 ▸ List.mem_toFinset.mpr hm0)
        rw [hrecs10_perm.mem_iff]; apply List.mem_append_left; apply List.mem_append_right
        simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨c, hc, ?_⟩
        rw [ite_pos' hl1, hembR_eq _ (hNc_sub_B c hc _ hm0), heq0, hvNew_vOld _ hku]; simp
      refine ⟨⟨wt, hwt, hwtB, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hwt hwtB, hLwt, hNt_fin]⟩,
        by rw [hp1]; dsimp only [k, vOld]; simp, ?_, ?_⟩
      · intro v; rw [hverts]; dsimp only [k, vOld]; simp only [Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨r, hr, h0r, h1r, hv⟩)
          · exact Or.inl rfl
          · obtain ⟨hc, _, hNc_f⟩ := hdec10_1 r hr h1r
            obtain ⟨hv_lt, hLv⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv
            have hvB : v ∉ B := hnotB v hv_lt _ hc hLv
            exact Or.inr ⟨hv_lt, hvB, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB, hLv, hNc_f, h0r]⟩
        · rintro (rfl | ⟨hv_lt, hvB, hN_eq⟩)
          · exact Or.inl rfl
          · right
            wr_set c := L.getD v 0; have hc : c < numC := hComp.2.2.2.1 v hv_lt hvB
            have hN_fin : (N c).toFinset = {vOld k.1} := (omittedCompNbrs_eq_N_toFinset hS.1 hComp hv_lt hvB).symm.trans hN_eq
            refine ⟨[k.1, 3 * c + 1], hmk_c1 c hc hN_fin, rfl, by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, 3 * c + 1]).getD 1 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceVerts_iff L S.graph.n numC hc).mpr ⟨hv_lt, rfl⟩
      · intro j; rw [hedges]
        constructor
        · rintro ⟨r, hr, h0r, h1r, hjE⟩
          obtain ⟨hc, _, hNc_f⟩ := hdec10_1 r hr h1r
          obtain ⟨hj_lt, hown⟩ := (mem_pieceEdgeIds_iff S.graph L numC hc).mp hjE
          have hchar := (edgeOwner_eq_iff hS.1 hComp hc hj_lt).mp hown
          refine ⟨hj_lt, ?_⟩
          rcases hchar with ⟨hv1, _⟩ | ⟨hv2, _⟩
          · left; obtain ⟨h1_lt, hL1⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv1
            have heq1 : (S.graph.edges.getD j (0, 0)).1 = (S.graph.edge ⟨j, hj_lt⟩).1 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
            rw [heq1] at h1_lt hL1
            have h1B : (S.graph.edge ⟨j, hj_lt⟩).1 ∉ B := hnotB _ h1_lt _ hc hL1
            exact ⟨h1B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h1_lt h1B, hL1, hNc_f, h0r]⟩
          · right; obtain ⟨h2_lt, hL2⟩ := (mem_pieceVerts_iff L S.graph.n numC hc).mp hv2
            have heq2 : (S.graph.edges.getD j (0, 0)).2 = (S.graph.edge ⟨j, hj_lt⟩).2 := by rw [List.getD_eq_getElem _ _ hj_lt]; rfl
            rw [heq2] at h2_lt hL2
            have h2B : (S.graph.edge ⟨j, hj_lt⟩).2 ∉ B := hnotB _ h2_lt _ hc hL2
            exact ⟨h2B, by rw [omittedCompNbrs_eq_N_toFinset hS.1 hComp h2_lt h2B, hL2, hNc_f, h0r]⟩
        · rintro ⟨hj_lt, ⟨h1B, hN1⟩ | ⟨h2B, hN2⟩⟩
          · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
            wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).1 0; have hc : c < numC := hComp.2.2.2.1 _ he_lt.1 h1B
            have hN_fin : (N c).toFinset = {vOld k.1} := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.1 h1B).symm.trans hN1
            refine ⟨[k.1, 3 * c + 1], hmk_c1 c hc hN_fin, rfl, by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, 3 * c + 1]).getD 1 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown1 j hj_lt h1B⟩
          · have he_lt := hS.1 _ (List.getElem_mem hj_lt)
            wr_set c := L.getD (S.graph.edge ⟨j, hj_lt⟩).2 0; have hc : c < numC := hComp.2.2.2.1 _ he_lt.2 h2B
            have hN_fin : (N c).toFinset = {vOld k.1} := (omittedCompNbrs_eq_N_toFinset hS.1 hComp he_lt.2 h2B).symm.trans hN2
            refine ⟨[k.1, 3 * c + 1], hmk_c1 c hc hN_fin, rfl, by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
            rw [show ([k.1, 3 * c + 1]).getD 1 0 / 3 = c by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega]
            exact (mem_pieceEdgeIds_iff S.graph L numC hc).mpr ⟨hj_lt, hown2 j hj_lt h2B⟩
    · intro hkd2
      obtain ⟨hp1, hverts, hedges⟩ := h2 hkd2
      obtain ⟨hj_t, hjOrig_t, hsym_t⟩ := hdec10_2 _ hrt_m (by wr_omega)
      rw [ht0] at hsym_t
      obtain ⟨_, h1B_t, h2B_t, _, _⟩ := hCB_edge_spec _ hj_t
      refine ⟨⟨⟨origE.getD ((r10S.getD t []).getD 1 0 / 3) 0, hjOrig_t⟩, h1B_t, h2B_t, hsym_t⟩,
        fun x => by rw [hp1]; dsimp only [k, vOld]; simp [Sym2.mem_iff],
        fun x => by rw [hverts]; dsimp only [k, vOld]; simp [Sym2.mem_iff], fun j => ?_⟩
      rw [hedges]
      constructor
      · rintro ⟨r, hr, h0r, h2r, rfl⟩
        obtain ⟨_, hjOrig_r, hsym_r⟩ := hdec10_2 r hr h2r
        exact ⟨hjOrig_r, by rw [hsym_r, h0r]⟩
      · rintro ⟨hj_lt, hsym⟩
        have h12 : (S.graph.edge ⟨j, hj_lt⟩).1 = vOld k.1 ∧ (S.graph.edge ⟨j, hj_lt⟩).2 = vOld k.1 := by
          have := Sym2.eq_iff.mp hsym; rcases this with h | h <;> exact ⟨h.1, h.2⟩
        have h1B : (S.graph.edge ⟨j, hj_lt⟩).1 ∈ B := h12.1 ▸ hvOld_mem _ hku
        have h2B : (S.graph.edge ⟨j, hj_lt⟩).2 ∈ B := h12.2 ▸ hvOld_mem _ hku
        have hj_mem : j ∈ origE := hmem_origE j hj_lt h1B h2B
        obtain ⟨ji, hji, hji_eq⟩ := List.mem_iff_getElem.mp hj_mem
        have hji_CB : ji < C_B.m := hCB_m ▸ hji
        obtain ⟨hjOrig_i, _, _, hei1, hei2⟩ := hCB_edge_spec ji hji_CB
        have hjOrig_eq : origE.getD ji 0 = j := by rw [List.getD_eq_getElem _ _ hji, hji_eq]
        refine ⟨[k.1, 3 * ji + 2], hrecs10_perm.mem_iff.mpr (List.mem_append_right _ ?_), rfl,
          by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, ?_⟩
        · simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨ji, hji_CB, ?_⟩
          have hfe : (⟨origE.getD ji 0, hjOrig_i⟩ : Fin S.graph.m) = ⟨j, hj_lt⟩ := Fin.ext hjOrig_eq
          have h1' : (C_B.edges.getD ji (0, 0)).1 = k.1 := by rw [hei1, hfe, h12.1, hvNew_vOld _ hku]
          have h2' : (C_B.edges.getD ji (0, 0)).2 = k.1 := by rw [hei2, hfe, h12.2, hvNew_vOld _ hku]
          rw [h1', h2', ite_pos' rfl]; simp
        · rw [show ([k.1, 3 * ji + 2]).getD 1 0 / 3 = ji by simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega, hjOrig_eq]
  exact hcell10_cls

set_option maxHeartbeats 600000 in
private theorem dgs_raw_cells_ok {S : Society} {B : Finset ℕ} {numC : ℕ} {L : List ℕ}
    {N : ℕ → List ℕ} {origV origE embR : List ℕ} {C_B : Graph} {P_0 : PosRot}
    {isEven : Bool} {d_0 : ℕ} {triRecs : List (List ℕ)} {plan : DiskExpansionPlan}
    {r3S r2S r10S : List (List ℕ)} {k3S k2S : List (ℕ × ℕ × ℕ)} {k10S : List (ℕ × ℕ)}
    {vNew : ℕ → ℕ}
    (ctx : DiskGroupSetup S B numC L N origV origE embR C_B P_0 isEven d_0 triRecs plan
      r3S r2S r10S k3S k2S k10S vNew)
    (hc3_match : ∀ p ∈ plan.cells3, p.1.ports.length = 3 ∧ p.1.ports.Nodup)
    (hc2_match : ∀ p ∈ plan.cells2, p.1.ports.length = 2 ∧ p.1.ports.Nodup)
    (hc10_match : ∀ p ∈ plan.cells10, p.1.ports.length ≤ 1 ∧ p.1.ports.Nodup) :
    let rawCells : List Cell := plan.cells3.map Prod.fst ++ plan.cells2.map Prod.fst ++ plan.cells10.map Prod.fst
    (∀ c ∈ rawCells,
      (∀ v ∈ c.ports, v ∈ c.verts) ∧ (∀ v ∈ c.verts, v < S.graph.n) ∧
      (∀ e ∈ c.edges, ∃ he : e < S.graph.m, (S.graph.edge ⟨e, he⟩).1 ∈ c.verts ∧ (S.graph.edge ⟨e, he⟩).2 ∈ c.verts) ∧
      (∀ v ∈ c.verts, v ∈ B → v ∈ c.ports)) ∧
    (∀ e < S.graph.m, ∃! i : Fin rawCells.length, e ∈ rawCells[i].edges) ∧
    (∀ v < S.graph.n, v ∈ B ∨ ∃ c ∈ rawCells, v ∈ c.verts) ∧
    (∀ i j : Fin rawCells.length, i ≠ j → ∀ v, v ∈ rawCells[i].verts → v ∈ rawCells[j].verts → v ∈ B) ∧
    (∀ c ∈ rawCells,
      (∃ N_s : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) ∧ IsCompGroupCell S B N_s c) ∨
      (∃ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e) ∧ IsTrueAdjCell S e c)) ∧
    (∀ N_s : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) →
      ∃! i : Fin rawCells.length, IsCompGroupCell S B N_s rawCells[i]) ∧
    (∀ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
      s((S.graph.edge j).1, (S.graph.edge j).2) = e) →
      ∃! i : Fin rawCells.length, IsTrueAdjCell S e rawCells[i]) := by
  let nB := origV.length
  let vOld : ℕ → ℕ := fun i => origV.getD i 0
  have hcell3_cg := dgs_hcell3_cg ctx hc3_match
  have hcell2_cls := dgs_hcell2_cls ctx
  have hcell10_cls := dgs_hcell10_cls ctx
  have hS := ctx.hS; have hComp := ctx.hComp; have hP0 := ctx.hP0; have hP0_n := ctx.hP0_n
  have hB_lt := ctx.hB_lt
  have hvOld_mem : ∀ i < nB, vOld i ∈ B := ctx.hvOld_mem
  have hvNew_vOld : ∀ i < nB, vNew (vOld i) = i := ctx.hvNew_vOld
  have hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v := ctx.hvOld_vNew
  have hembR_eq := ctx.hembR_eq; have hNc_le3 := ctx.hNc_le3; have hNc_sub_B := ctx.hNc_sub_B
  have hCB_m := ctx.hCB_m; have hCB_edge_spec := ctx.hCB_edge_spec; have hmem_origE := ctx.hmem_origE
  have hrecs3_keys := ctx.hrecs3_keys; have hrecs3_perm := ctx.hrecs3_perm
  have hrecs2_perm := ctx.hrecs2_perm; have hrecs10_keys := ctx.hrecs10_keys; have hrecs10_perm := ctx.hrecs10_perm
  have htri_corners_nd := ctx.htri_corners_nd
  have hc3_len := ctx.hc3_len; have hk3_nd := ctx.hk3_nd; have hk3_mem := ctx.hk3_mem; have hc3_get := ctx.hc3_get
  have hc2_len := ctx.hc2_len; have hk2_nd := ctx.hk2_nd; have hk2_mem := ctx.hk2_mem; have hc2_get := ctx.hc2_get
  have hc10_len := ctx.hc10_len; have hk10_nd := ctx.hk10_nd; have hk10_mem := ctx.hk10_mem
  have hdec3_ev := ctx.hdec3_ev; have hdec2_0 := ctx.hdec2_0; have hdec10_0 := ctx.hdec10_0
  intro rawCells
  have hraw_tag : ∀ i : Fin rawCells.length,
      (∃ i3 : Fin plan.cells3.length, i.1 = i3.1 ∧ rawCells[i] = plan.cells3[i3].1) ∨
      (∃ i2 : Fin plan.cells2.length, i.1 = plan.cells3.length + i2.1 ∧ rawCells[i] = plan.cells2[i2].1) ∨
      (∃ i10 : Fin plan.cells10.length, i.1 = plan.cells3.length + plan.cells2.length + i10.1 ∧
        rawCells[i] = plan.cells10[i10].1) := by
    intro i; simp only [Fin.getElem_fin]; dsimp only [rawCells]
    by_cases h1 : i.1 < (plan.cells3.map Prod.fst).length
    · left; have hi3 : i.1 < plan.cells3.length := by simpa using h1
      refine ⟨⟨i.1, hi3⟩, rfl, ?_⟩
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left h1, List.getElem_map]
    · by_cases h2 : i.1 < (plan.cells3.map Prod.fst ++ plan.cells2.map Prod.fst).length
      · right; left; have hi2 : i.1 - plan.cells3.length < plan.cells2.length := by simp at h1 h2; wr_omega
        refine ⟨⟨i.1 - plan.cells3.length, hi2⟩, by dsimp only; simp only [List.length_map] at h1; wr_omega, ?_⟩
        rw [List.getElem_append_left h2, List.getElem_append_right (by wr_omega), List.getElem_map]; simp
      · right; right
        have hi10 : i.1 - (plan.cells3.length + plan.cells2.length) < plan.cells10.length := by
          have := i.2; simp only [rawCells, List.length_append, List.length_map] at h1 h2 this; wr_omega
        refine ⟨⟨i.1 - (plan.cells3.length + plan.cells2.length), hi10⟩, by dsimp only; simp only [List.length_append, List.length_map] at h2; wr_omega, ?_⟩
        rw [List.getElem_append_right (by wr_omega), List.getElem_map]; simp [List.length_append]
  have hraw_cls : ∀ c ∈ rawCells,
      (∃ N_set : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_set) ∧
        IsCompGroupCell S B N_set c) ∨
      (∃ e : Sym2 ℕ, (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e) ∧ IsTrueAdjCell S e c) := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases hraw_tag ⟨i, hi⟩ with ⟨i3, _, hEq⟩ | ⟨i2, _, hEq⟩ | ⟨i10, _, hEq⟩
    · simp only [Fin.getElem_fin] at hEq; rw [hEq]; exact Or.inl ⟨_, hcell3_cg i3⟩
    · simp only [Fin.getElem_fin] at hEq; rw [hEq]
      rcases (hc2_get i2.1 i2.2 (by wr_omega)).1 with h1 | h2
      · exact Or.inl ⟨_, (hcell2_cls i2).1 h1⟩
      · exact Or.inr ⟨_, (hcell2_cls i2).2 h2⟩
    · simp only [Fin.getElem_fin] at hEq; rw [hEq]
      wr_set k := k10S[i10.1]'(by wr_omega)
      have hk_in : k ∈ k10S := List.getElem_mem _
      obtain ⟨_, _, _, _, ht1⟩ := (hk10_mem k).mp hk_in
      have hkd : k.2 = 0 ∨ k.2 = 1 ∨ k.2 = 2 := by wr_omega
      rcases hkd with h0 | h1 | h2
      · exact Or.inl ⟨_, (hcell10_cls i10).1 h0⟩
      · exact Or.inl ⟨_, (hcell10_cls i10).2.1 h1⟩
      · exact Or.inr ⟨_, (hcell10_cls i10).2.2 h2⟩
  -- Uniqueness helper: `IsCompGroupCell S B N c` and `IsTrueAdjCell S e c` are mutually exclusive and identify the cell's `(family, key)`!
  have hcg_ne_ta : ∀ N_s e c, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) →
      (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e) →
      IsCompGroupCell S B N_s c → IsTrueAdjCell S e c → False := by
    intro N_s e c ⟨w, hw, hwB, hNw⟩ ⟨j, h1B, h2B, he_eq⟩ hcg hta
    have hw_in : w ∈ c.verts := (hcg.2.1 w).mpr (Or.inr ⟨hw, hwB, hNw⟩)
    have hw_e : w ∈ e := (hta.2.1 w).mp hw_in
    rw [← he_eq, Sym2.mem_iff] at hw_e
    rcases hw_e with rfl | rfl <;> exact hwB (by assumption)
  -- `∃! i : Fin rawCells.length, IsCompGroupCell S B N_s rawCells[i]`
  have hraw_comp : ∀ N_s : Finset ℕ, (∃ w < S.graph.n, w ∉ B ∧ omittedCompNbrs S.graph B w = N_s) →
      ∃! i : Fin rawCells.length, IsCompGroupCell S B N_s rawCells[i] := by
    intro N_s ⟨w, hw, hwB, hNw⟩
    wr_set c0 := L.getD w 0
    have hc0 : c0 < numC := hComp.2.2.2.1 w hw hwB
    have hNc0 : (N c0).toFinset = N_s := (omittedCompNbrs_eq_N_toFinset hS.1 hComp hw hwB).symm.trans hNw
    have hcard : N_s.card = (N c0).length := by rw [← hNc0, List.toFinset_card_of_nodup (hComp.2.2.2.2.2.2.2 c0 hc0).1]
    have hle3 := hNc_le3 c0 hc0
    -- Uniqueness follows because any two cells with `IsCompGroupCell S B N_s` have the same `ports.toFinset = N_s` and same `card`, hence same family & key!
    have huniq : ∀ i j : Fin rawCells.length, IsCompGroupCell S B N_s rawCells[i] → IsCompGroupCell S B N_s rawCells[j] → i = j := by
      intro i j hi_cg hj_cg
      have hcard_p : ∀ c, IsCompGroupCell S B N_s c → c.ports.Nodup → c.ports.length = N_s.card := fun c hc hnd => by
        rw [← hc.1, List.toFinset_card_of_nodup hnd]
      have hnd_raw : ∀ a : Fin rawCells.length, rawCells[a].ports.Nodup := fun a => by
        rcases hraw_tag a with ⟨a3, _, hEq⟩ | ⟨a2, _, hEq⟩ | ⟨a10, _, hEq⟩
        · rw [hEq]; exact (hc3_match _ (List.getElem_mem a3.2)).2
        · rw [hEq]; exact (hc2_match _ (List.getElem_mem a2.2)).2
        · rw [hEq]; exact (hc10_match _ (List.getElem_mem a10.2)).2
      have hlen_i := hcard_p _ hi_cg (hnd_raw i)
      have hlen_j := hcard_p _ hj_cg (hnd_raw j)
      rcases hraw_tag i with ⟨i3, hi_eq, hci⟩ | ⟨i2, hi_eq, hci⟩ | ⟨i10, hi_eq, hci⟩ <;>
      rcases hraw_tag j with ⟨j3, hj_eq, hcj⟩ | ⟨j2, hj_eq, hcj⟩ | ⟨j10, hj_eq, hcj⟩
      · -- Both in `cells3`: same `N_s` -> same `sort3` key -> `i3 = j3` by `hk3_nd`!
        have hp_i := (hcell3_cg i3).2.1; have hp_j := (hcell3_cg j3).2.1
        rw [← hci, hi_cg.1] at hp_i; rw [← hcj, hj_cg.1] at hp_j
        wr_set ki := k3S[i3.1]'(by wr_omega)
        wr_set kj := k3S[j3.1]'(by wr_omega)
        -- Both `ki` and `kj` are sorted triples of `{vNew x | x ∈ N_s}`, hence `ki = kj`!
        obtain ⟨⟨rfi, hrfi_m, hrfi0, hrfi1, hrfi2, hrfi_t⟩, _⟩ := hc3_get i3.1 i3.2 (by wr_omega)
        obtain ⟨⟨rfj, hrfj_m, hrfj0, hrfj1, hrfj2, hrfj_t⟩, _⟩ := hc3_get j3.1 j3.2 (by wr_omega)
        obtain ⟨hzi, hfli, _, hsi⟩ := hdec3_ev rfi hrfi_m _ hrfi_t
        obtain ⟨hzj, hflj, _, hsj⟩ := hdec3_ev rfj hrfj_m _ hrfj_t
        obtain ⟨ai1, ai2, ai3⟩ := htri_corners_nd _ hzi hfli
        obtain ⟨aj1, aj2, aj3⟩ := htri_corners_nd _ hzj hflj
        have hlt_ki : ki.1 < nB ∧ ki.2.1 < nB ∧ ki.2.2 < nB := by
          have h := hrecs3_keys rfi (hrecs3_perm.mem_iff.mp hrfi_m); rw [hrfi0, hrfi1, hrfi2] at h; exact ⟨h.1, h.2.1, h.2.2⟩
        have hlt_kj : kj.1 < nB ∧ kj.2.1 < nB ∧ kj.2.2 < nB := by
          have h := hrecs3_keys rfj (hrecs3_perm.mem_iff.mp hrfj_m); rw [hrfj0, hrfj1, hrfj2] at h; exact ⟨h.1, h.2.1, h.2.2⟩
        obtain ⟨si0, si1, si2, hsi3, hsi01, hsi12, hsi_set⟩ := sort3_spec (P_0.origin plan.cells3[i3.1].2)
          (P_0.origin (evenFaceNext P_0 plan.cells3[i3.1].2))
          (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[i3.1].2)))
        rw [hsi, hrfi0, hrfi1, hrfi2] at hsi3
        injection hsi3 with ei0 htl; injection htl with ei1 htl; injection htl with ei2 _
        rw [← ei0, ← ei1, ← ei2] at hsi_set
        obtain ⟨sj0, sj1, sj2, hsj3, hsj01, hsj12, hsj_set⟩ := sort3_spec (P_0.origin plan.cells3[j3.1].2)
          (P_0.origin (evenFaceNext P_0 plan.cells3[j3.1].2))
          (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 plan.cells3[j3.1].2)))
        rw [hsj, hrfj0, hrfj1, hrfj2] at hsj3
        injection hsj3 with ej0 htl; injection htl with ej1 htl; injection htl with ej2 _
        rw [← ej0, ← ej1, ← ej2] at hsj_set
        have hki_nd : ki.1 ≠ ki.2.1 ∧ ki.2.1 ≠ ki.2.2 ∧ ki.2.2 ≠ ki.1 := by
          have hcard3 : ({ki.1, ki.2.1, ki.2.2} : Finset ℕ).card = 3 := by
            rw [hsi_set, Finset.card_insert_of_notMem (by simp [ai1, ai3.symm]),
              Finset.card_insert_of_notMem (by simp [ai2]), Finset.card_singleton]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have : ({ki.1, ki.2.1, ki.2.2} : Finset ℕ).card ≤ 2 := by rw [h, Finset.insert_idem]; exact (Finset.card_insert_le ..).trans (by simp)
            wr_omega
          · have : ({ki.1, ki.2.1, ki.2.2} : Finset ℕ).card ≤ 2 := by rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
            wr_omega
          · have : ({ki.1, ki.2.1, ki.2.2} : Finset ℕ).card ≤ 2 := by rw [h, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
            wr_omega
        have hkj_nd : kj.1 ≠ kj.2.1 ∧ kj.2.1 ≠ kj.2.2 ∧ kj.2.2 ≠ kj.1 := by
          have hcard3 : ({kj.1, kj.2.1, kj.2.2} : Finset ℕ).card = 3 := by
            rw [hsj_set, Finset.card_insert_of_notMem (by simp [aj1, aj3.symm]),
              Finset.card_insert_of_notMem (by simp [aj2]), Finset.card_singleton]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have : ({kj.1, kj.2.1, kj.2.2} : Finset ℕ).card ≤ 2 := by rw [h, Finset.insert_idem]; exact (Finset.card_insert_le ..).trans (by simp)
            wr_omega
          · have : ({kj.1, kj.2.1, kj.2.2} : Finset ℕ).card ≤ 2 := by rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
            wr_omega
          · have : ({kj.1, kj.2.1, kj.2.2} : Finset ℕ).card ≤ 2 := by rw [h, Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]; exact (Finset.card_insert_le ..).trans (by simp)
            wr_omega
        have hset_ij : ({ki.1, ki.2.1, ki.2.2} : Finset ℕ) = {kj.1, kj.2.1, kj.2.2} := by
          have hEqN : ({vOld ki.1, vOld ki.2.1, vOld ki.2.2} : Finset ℕ) = {vOld kj.1, vOld kj.2.1, vOld kj.2.2} :=
            hp_i.symm.trans hp_j
          have himg := congrArg (Finset.image vNew) hEqN
          simp only [Finset.image_insert, Finset.image_singleton,
            hvNew_vOld _ hlt_ki.1, hvNew_vOld _ hlt_ki.2.1, hvNew_vOld _ hlt_ki.2.2,
            hvNew_vOld _ hlt_kj.1, hvNew_vOld _ hlt_kj.2.1, hvNew_vOld _ hlt_kj.2.2] at himg
          exact himg
        have hski : sort3 ki.1 ki.2.1 ki.2.2 = [ki.1, ki.2.1, ki.2.2] := by rw [ei0, ei1, ei2]; exact sort3_self hsi01 hsi12
        have hskj : sort3 kj.1 kj.2.1 kj.2.2 = [kj.1, kj.2.1, kj.2.2] := by rw [ej0, ej1, ej2]; exact sort3_self hsj01 hsj12
        have heq_l : [ki.1, ki.2.1, ki.2.2] = [kj.1, kj.2.1, kj.2.2] := by
          rw [← hski, ← hskj]; exact (sort3_eq_iff_toFinset hki_nd.1 hki_nd.2.1 hki_nd.2.2 hkj_nd.1 hkj_nd.2.1 hkj_nd.2.2).mpr hset_ij
        injection heq_l with h0 htl; injection htl with h1 htl; injection htl with h2 _
        have hkeq : ki = kj := Prod.ext h0 (Prod.ext h1 h2)
        have := (List.Nodup.getElem_inj_iff hk3_nd).mp hkeq
        exact Fin.ext (by wr_omega)
      · exfalso; have := (hc3_match _ (List.getElem_mem i3.2)).1; have := (hc2_match _ (List.getElem_mem j2.2)).1
        simp only [Fin.getElem_fin] at hci hcj hlen_i hlen_j; rw [hci] at hlen_i; rw [hcj] at hlen_j; wr_omega
      · exfalso; have := (hc3_match _ (List.getElem_mem i3.2)).1; have := (hc10_match _ (List.getElem_mem j10.2)).1
        simp only [Fin.getElem_fin] at hci hcj hlen_i hlen_j; rw [hci] at hlen_i; rw [hcj] at hlen_j; wr_omega
      · exfalso; have := (hc2_match _ (List.getElem_mem i2.2)).1; have := (hc3_match _ (List.getElem_mem j3.2)).1
        simp only [Fin.getElem_fin] at hci hcj hlen_i hlen_j; rw [hci] at hlen_i; rw [hcj] at hlen_j; wr_omega
      · -- Both in `cells2`: must both have `kd = 1`, same `{vOld a, vOld b}` with `a < b`, so same key -> `i2 = j2`!
        wr_set ki := k2S[i2.1]'(by wr_omega)
        wr_set kj := k2S[j2.1]'(by wr_omega)
        have hki1 : ki.2.2 = 1 := by
          rcases (hc2_get i2.1 i2.2 (by wr_omega)).1 with h1 | h2
          · exact h1
          · exact (hcg_ne_ta _ _ _ ⟨w, hw, hwB, hNw⟩ ((hcell2_cls i2).2 h2).1 (hci ▸ hi_cg) ((hcell2_cls i2).2 h2).2).elim
        have hkj1 : kj.2.2 = 1 := by
          rcases (hc2_get j2.1 j2.2 (by wr_omega)).1 with h1 | h2
          · exact h1
          · exact (hcg_ne_ta _ _ _ ⟨w, hw, hwB, hNw⟩ ((hcell2_cls j2).2 h2).1 (hcj ▸ hj_cg) ((hcell2_cls j2).2 h2).2).elim
        obtain ⟨_, ⟨rdi, hrdi_m, hrdi0, hrdi1, hrdi_t⟩, _⟩ := hc2_get i2.1 i2.2 (by wr_omega)
        obtain ⟨_, ⟨rdj, hrdj_m, hrdj0, hrdj1, hrdj_t⟩, _⟩ := hc2_get j2.1 j2.2 (by wr_omega)
        obtain ⟨hdi, hdoi, hdti, hlti⟩ := hdec2_0 rdi hrdi_m _ hrdi_t
        obtain ⟨hdj, hdoj, hdtj, hltj⟩ := hdec2_0 rdj hrdj_m _ hrdj_t
        rw [hrdi0, hrdi1] at hlti; rw [hrdj0, hrdj1] at hltj; change ki.1 < ki.2.1 at hlti; change kj.1 < kj.2.1 at hltj
        have hia : ki.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdi0, ← hdoi]; exact P_0.origin_lt hP0 hdi
        have hib : ki.2.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdi1, ← hdti]; exact P_0.origin_lt hP0 (twin_lt hdi)
        have hja : kj.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdj0, ← hdoj]; exact P_0.origin_lt hP0 hdj
        have hjb : kj.2.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdj1, ← hdtj]; exact P_0.origin_lt hP0 (twin_lt hdj)
        have hEqN : ({vOld ki.1, vOld ki.2.1} : Finset ℕ) = {vOld kj.1, vOld kj.2.1} := by
          have h1 := ((hcell2_cls i2).1 hki1).2.1; have h2 := ((hcell2_cls j2).1 hkj1).2.1
          rw [← hci, hi_cg.1] at h1; rw [← hcj, hj_cg.1] at h2; exact h1.symm.trans h2
        have hm1 : vOld ki.1 = vOld kj.1 ∨ vOld ki.1 = vOld kj.2.1 := by
          have : vOld ki.1 ∈ ({vOld kj.1, vOld kj.2.1} : Finset ℕ) := hEqN ▸ by simp
          simpa using this
        have hm2 : vOld ki.2.1 = vOld kj.1 ∨ vOld ki.2.1 = vOld kj.2.1 := by
          have : vOld ki.2.1 ∈ ({vOld kj.1, vOld kj.2.1} : Finset ℕ) := hEqN ▸ by simp
          simpa using this
        have hkeq : ki = kj := by
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hja] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hja] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hja] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hjb] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hjb] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hja] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hjb] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hjb] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
        have := (List.Nodup.getElem_inj_iff hk2_nd).mp hkeq
        exact Fin.ext (by wr_omega)
      · exfalso; have := (hc2_match _ (List.getElem_mem i2.2)).1; have := (hc10_match _ (List.getElem_mem j10.2)).1
        simp only [Fin.getElem_fin] at hci hcj hlen_i hlen_j; rw [hci] at hlen_i; rw [hcj] at hlen_j; wr_omega
      · exfalso; have := (hc10_match _ (List.getElem_mem i10.2)).1; have := (hc3_match _ (List.getElem_mem j3.2)).1
        simp only [Fin.getElem_fin] at hci hcj hlen_i hlen_j; rw [hci] at hlen_i; rw [hcj] at hlen_j; wr_omega
      · exfalso; have := (hc10_match _ (List.getElem_mem i10.2)).1; have := (hc2_match _ (List.getElem_mem j2.2)).1
        simp only [Fin.getElem_fin] at hci hcj hlen_i hlen_j; rw [hci] at hlen_i; rw [hcj] at hlen_j; wr_omega
      · -- Both in `cells10`: same `N_s` -> same `(u, kd)` -> `i10 = j10`!
        wr_set ki := k10S[i10.1]'(by wr_omega)
        wr_set kj := k10S[j10.1]'(by wr_omega)
        have hki_in : ki ∈ k10S := List.getElem_mem _
        have hkj_in : kj ∈ k10S := List.getElem_mem _
        obtain ⟨ti, _, hti, hti0, hti1⟩ := (hk10_mem ki).mp hki_in
        obtain ⟨tj, _, htj, htj0, htj1⟩ := (hk10_mem kj).mp hkj_in
        have hrti : r10S.getD ti [] ∈ r10S := by
          rw [List.getD_eq_getElem _ _ hti]; exact List.getElem_mem hti
        have hrtj : r10S.getD tj [] ∈ r10S := by
          rw [List.getD_eq_getElem _ _ htj]; exact List.getElem_mem htj
        have hki_lt : ki.1 < nB := hti0 ▸ hrecs10_keys _ (hrecs10_perm.mem_iff.mp hrti)
        have hkj_lt : kj.1 < nB := htj0 ▸ hrecs10_keys _ (hrecs10_perm.mem_iff.mp hrtj)
        have hki_ne2 : ki.2 ≠ 2 := fun h2 =>
          hcg_ne_ta _ _ _ ⟨w, hw, hwB, hNw⟩ ((hcell10_cls i10).2.2 h2).1 (hci ▸ hi_cg) ((hcell10_cls i10).2.2 h2).2
        have hkj_ne2 : kj.2 ≠ 2 := fun h2 =>
          hcg_ne_ta _ _ _ ⟨w, hw, hwB, hNw⟩ ((hcell10_cls j10).2.2 h2).1 (hcj ▸ hj_cg) ((hcell10_cls j10).2.2 h2).2
        have hkeq : ki = kj := by
          rcases (show ki.2 = 0 ∨ ki.2 = 1 by wr_omega) with hi0 | hi1 <;>
          rcases (show kj.2 = 0 ∨ kj.2 = 1 by wr_omega) with hj0 | hj1
          · have h1 := (hdec10_0 _ hrti (by wr_omega)).2.2; have h2 := (hdec10_0 _ hrtj (by wr_omega)).2.2
            exact Prod.ext (by wr_omega) (by wr_omega)
          · exfalso; have h1 := ((hcell10_cls i10).1 hi0).2.1; have h2 := ((hcell10_cls j10).2.1 hj1).2.1
            rw [← hci, hi_cg.1] at h1; rw [← hcj, hj_cg.1] at h2
            have := h1.symm.trans h2; simp at this
          · exfalso; have h1 := ((hcell10_cls i10).2.1 hi1).2.1; have h2 := ((hcell10_cls j10).1 hj0).2.1
            rw [← hci, hi_cg.1] at h1; rw [← hcj, hj_cg.1] at h2
            have := h1.symm.trans h2; simp at this
          · have h1 := ((hcell10_cls i10).2.1 hi1).2.1; have h2 := ((hcell10_cls j10).2.1 hj1).2.1
            rw [← hci, hi_cg.1] at h1; rw [← hcj, hj_cg.1] at h2
            have heq_v : vOld ki.1 = vOld kj.1 := Finset.singleton_injective (h1.symm.trans h2)
            have := congrArg vNew heq_v; rw [hvNew_vOld _ hki_lt, hvNew_vOld _ hkj_lt] at this
            exact Prod.ext this (by wr_omega)
        have := (List.Nodup.getElem_inj_iff hk10_nd).mp hkeq
        exact Fin.ext (by wr_omega)
    -- Existence by case split on `(N c0).length ∈ {0, 1, 2, 3}`!
    have hex : ∃ i : Fin rawCells.length, IsCompGroupCell S B N_s rawCells[i] := by
      interval_cases hlen : (N c0).length
      · have hr_m : [0, 3 * c0] ∈ r10S := by
          rw [hrecs10_perm.mem_iff]; apply List.mem_append_left; apply List.mem_append_left
          simp only [comp0RecsPrefix, List.mem_flatMap, List.mem_range]; exact ⟨c0, hc0, by rw [ite_pos' hlen]; simp⟩
        obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hr_m
        have hk_m : (0, 0) ∈ k10S :=
          (hk10_mem (0, 0)).mpr ⟨t, Nat.zero_le _, ht, by rw [List.getD_eq_getElem _ _ ht, hrt]; rfl,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; simp⟩
        obtain ⟨i10, hi10, hki10⟩ := List.mem_iff_getElem.mp hk_m
        have hi10' : i10 < plan.cells10.length := by wr_omega
        have hcg := ((hcell10_cls ⟨i10, hi10'⟩).1 (by dsimp only; rw [hki10])).2
        have hNe : N_s = ∅ := by rw [← hNc0, List.length_eq_zero_iff.mp hlen]; rfl
        refine ⟨⟨plan.cells3.length + plan.cells2.length + i10, by simp [rawCells]; wr_omega⟩, ?_⟩
        simp only [Fin.getElem_fin]; rw [hNe]
        have hget : rawCells[plan.cells3.length + plan.cells2.length + i10]'(by simp [rawCells]; wr_omega) =
            plan.cells10[i10].1 := by
          simp only [rawCells]; rw [List.getElem_append_right (by simp), List.getElem_map]
          simp [List.length_append]
        rw [hget]; exact hcg
      · have hm0 : (N c0).getD 0 0 ∈ N c0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have h0B := hNc_sub_B c0 hc0 _ hm0
        wr_set u := vNew ((N c0).getD 0 0)
        have hr_m : [u, 3 * c0 + 1] ∈ r10S := by
          rw [hrecs10_perm.mem_iff]; apply List.mem_append_left; apply List.mem_append_right
          simp only [comp1RecsPrefix, List.mem_flatMap, List.mem_range]
          exact ⟨c0, hc0, by rw [ite_pos' hlen, hembR_eq _ h0B]; simp [u]⟩
        obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hr_m
        have hk_m : (u, 1) ∈ k10S :=
          (hk10_mem (u, 1)).mpr ⟨t, Nat.zero_le _, ht, by rw [List.getD_eq_getElem _ _ ht, hrt]; rfl,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega⟩
        obtain ⟨i10, hi10, hki10⟩ := List.mem_iff_getElem.mp hk_m
        have hi10' : i10 < plan.cells10.length := by wr_omega
        have hcg := ((hcell10_cls ⟨i10, hi10'⟩).2.1 (by dsimp only; rw [hki10])).2
        have hNe : N_s = {vOld u} := by
          rw [← hNc0, (hvOld_vNew _ h0B).2]
          cases hN : N c0 with
          | nil => simp [hN] at hlen
          | cons a tl => cases tl with | nil => simp | cons _ _ => simp [hN] at hlen
        refine ⟨⟨plan.cells3.length + plan.cells2.length + i10, by simp [rawCells]; wr_omega⟩, ?_⟩
        simp only [Fin.getElem_fin]
        have hget : rawCells[plan.cells3.length + plan.cells2.length + i10]'(by simp [rawCells]; wr_omega) =
            plan.cells10[i10].1 := by
          simp only [rawCells]; rw [List.getElem_append_right (by simp), List.getElem_map]
          simp [List.length_append]
        rw [hget, hNe]; dsimp only at hcg; rw [hki10] at hcg; exact hcg
      · have hm0 : (N c0).getD 0 0 ∈ N c0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm1 : (N c0).getD 1 0 ∈ N c0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have h0B := hNc_sub_B c0 hc0 _ hm0; have h1B := hNc_sub_B c0 hc0 _ hm1
        wr_set u0 := vNew ((N c0).getD 0 0); wr_set u1 := vNew ((N c0).getD 1 0)
        wr_set lo := if u1 < u0 then u1 else u0; wr_set hi := if u1 < u0 then u0 else u1
        have hr_m : [lo, hi, 3 * c0 + 1] ∈ r2S := by
          rw [hrecs2_perm.mem_iff]; apply List.mem_append_left; apply List.mem_append_right
          simp only [comp2RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨c0, hc0, ?_⟩
          rw [ite_pos' hlen, hembR_eq _ h0B, hembR_eq _ h1B]
          dsimp only [lo, hi, u0, u1]; split_ifs <;> simp
        obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hr_m
        have hk_m : (lo, hi, 1) ∈ k2S :=
          (hk2_mem (lo, hi, 1)).mpr ⟨Nat.one_ne_zero, t, Nat.zero_le _, ht,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; rfl,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; rfl,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega⟩
        obtain ⟨i2, hi2, hki2⟩ := List.mem_iff_getElem.mp hk_m
        have hi2' : i2 < plan.cells2.length := by wr_omega
        have hcg := ((hcell2_cls ⟨i2, hi2'⟩).1 (by dsimp only; rw [hki2])).2
        have hNe : N_s = {vOld lo, vOld hi} := by
          rw [← hNc0]
          have hpair : ({vOld lo, vOld hi} : Finset ℕ) = {(N c0).getD 0 0, (N c0).getD 1 0} := by
            dsimp only [lo, hi, u0, u1]; split_ifs
            · rw [(hvOld_vNew _ h1B).2, (hvOld_vNew _ h0B).2]; ext x; simp [or_comm]
            · rw [(hvOld_vNew _ h0B).2, (hvOld_vNew _ h1B).2]
          rw [hpair]
          cases hN : N c0 with
          | nil => simp [hN] at hlen
          | cons a l1 => cases l1 with | nil => simp [hN] at hlen | cons b l2 =>
            cases l2 with | nil => ext x; simp | cons _ _ => simp [hN] at hlen
        refine ⟨⟨plan.cells3.length + i2, by simp [rawCells]; wr_omega⟩, ?_⟩
        simp only [Fin.getElem_fin]
        have hget : rawCells[plan.cells3.length + i2]'(by simp [rawCells]; wr_omega) = plan.cells2[i2].1 := by
          simp only [rawCells]
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp), List.getElem_map]; simp
        rw [hget, hNe]; dsimp only at hcg; rw [hki2] at hcg; exact hcg
      · have hm0 : (N c0).getD 0 0 ∈ N c0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm1 : (N c0).getD 1 0 ∈ N c0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have hm2 : (N c0).getD 2 0 ∈ N c0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _
        have h0B := hNc_sub_B c0 hc0 _ hm0; have h1B := hNc_sub_B c0 hc0 _ hm1; have h2B := hNc_sub_B c0 hc0 _ hm2
        wr_set s := sort3 (vNew ((N c0).getD 0 0)) (vNew ((N c0).getD 1 0)) (vNew ((N c0).getD 2 0))
        have hsl : s.length = 3 := length_sort3 ..
        have hr_m : s ++ [2 * c0 + 1] ∈ r3S := by
          rw [hrecs3_perm.mem_iff]; apply List.mem_append_right
          simp only [comp3RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨c0, hc0, ?_⟩
          rw [ite_pos' hlen, hembR_eq _ h0B, hembR_eq _ h1B, hembR_eq _ h2B]; simp [s]
        obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hr_m
        have hk_m : (s.getD 0 0, s.getD 1 0, s.getD 2 0) ∈ k3S := by
          refine (hk3_mem _).mpr ⟨t, Nat.zero_le _, ht, ?_, ?_, ?_, ?_⟩
          · rw [List.getD_eq_getElem _ _ ht, hrt, List.getD_append _ _ _ _ (by wr_omega)]
          · rw [List.getD_eq_getElem _ _ ht, hrt, List.getD_append _ _ _ _ (by wr_omega)]
          · rw [List.getD_eq_getElem _ _ ht, hrt, List.getD_append _ _ _ _ (by wr_omega)]
          · rw [List.getD_eq_getElem _ _ ht, hrt, List.getD_append_right _ _ _ _ (by wr_omega), hsl, Nat.sub_self, List.getD_cons_zero]; wr_omega
        obtain ⟨i3, hi3, hki3⟩ := List.mem_iff_getElem.mp hk_m
        have hi3' : i3 < plan.cells3.length := by wr_omega
        have hcg := (hcell3_cg ⟨i3, hi3'⟩).2
        have hNe : N_s = {vOld (s.getD 0 0), vOld (s.getD 1 0), vOld (s.getD 2 0)} := by
          rw [← hNc0]
          obtain ⟨s0, s1, s2, hs3, _, _, hset_s⟩ := sort3_spec (vNew ((N c0).getD 0 0)) (vNew ((N c0).getD 1 0)) (vNew ((N c0).getD 2 0))
          have hs0 : s.getD 0 0 = s0 := by dsimp only [s]; rw [hs3]; rfl
          have hs1 : s.getD 1 0 = s1 := by dsimp only [s]; rw [hs3]; rfl
          have hs2 : s.getD 2 0 = s2 := by dsimp only [s]; rw [hs3]; rfl
          rw [hs0, hs1, hs2]
          have hNc_eq : (N c0).toFinset = {(N c0).getD 0 0, (N c0).getD 1 0, (N c0).getD 2 0} := by
            cases hN : N c0 with
            | nil => simp [hN] at hlen
            | cons a l1 => cases l1 with | nil => simp [hN] at hlen | cons b l2 =>
              cases l2 with | nil => simp [hN] at hlen | cons c l3 =>
              cases l3 with | nil => ext x; simp | cons _ _ => simp [hN] at hlen
          rw [hNc_eq]
          have himg := congrArg (Finset.image vOld) hset_s.symm
          simp only [Finset.image_insert, Finset.image_singleton,
            (hvOld_vNew _ h0B).2, (hvOld_vNew _ h1B).2, (hvOld_vNew _ h2B).2] at himg
          exact himg
        refine ⟨⟨i3, by simp [rawCells]; wr_omega⟩, ?_⟩
        simp only [Fin.getElem_fin]
        have hget : rawCells[i3]'(by simp [rawCells]; wr_omega) = plan.cells3[i3].1 := by
          simp only [rawCells]
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega), List.getElem_map]
        rw [hget, hNe]; dsimp only at hcg; rw [hki3] at hcg; exact hcg
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, fun j hj => huniq j i hj hi⟩
  -- `∃! i : Fin rawCells.length, IsTrueAdjCell S e rawCells[i]`
  have hraw_true : ∀ e : Sym2 ℕ,
      (∃ j : Fin S.graph.m, (S.graph.edge j).1 ∈ B ∧ (S.graph.edge j).2 ∈ B ∧
        s((S.graph.edge j).1, (S.graph.edge j).2) = e) →
      ∃! i : Fin rawCells.length, IsTrueAdjCell S e rawCells[i] := by
    intro e ⟨j0, h1B, h2B, he_eq⟩
    have huniq : ∀ i j : Fin rawCells.length, IsTrueAdjCell S e rawCells[i] → IsTrueAdjCell S e rawCells[j] → i = j := by
      intro i j hi_ta hj_ta
      rcases hraw_tag i with ⟨i3, hi_eq, hci⟩ | ⟨i2, hi_eq, hci⟩ | ⟨i10, hi_eq, hci⟩ <;>
      rcases hraw_tag j with ⟨j3, hj_eq, hcj⟩ | ⟨j2, hj_eq, hcj⟩ | ⟨j10, hj_eq, hcj⟩
      · exact (hcg_ne_ta _ _ _ (hcell3_cg i3).1 ⟨j0, h1B, h2B, he_eq⟩ (hcell3_cg i3).2 (hci ▸ hi_ta)).elim
      · exact (hcg_ne_ta _ _ _ (hcell3_cg i3).1 ⟨j0, h1B, h2B, he_eq⟩ (hcell3_cg i3).2 (hci ▸ hi_ta)).elim
      · exact (hcg_ne_ta _ _ _ (hcell3_cg i3).1 ⟨j0, h1B, h2B, he_eq⟩ (hcell3_cg i3).2 (hci ▸ hi_ta)).elim
      · exact (hcg_ne_ta _ _ _ (hcell3_cg j3).1 ⟨j0, h1B, h2B, he_eq⟩ (hcell3_cg j3).2 (hcj ▸ hj_ta)).elim
      · -- Both in `cells2` with `kd = 2`: same `e` -> same sorted pair `(a, b)` -> `i2 = j2`!
        wr_set ki := k2S[i2.1]'(by wr_omega)
        wr_set kj := k2S[j2.1]'(by wr_omega)
        have hki2 : ki.2.2 = 2 := by
          rcases (hc2_get i2.1 i2.2 (by wr_omega)).1 with h1 | h2
          · exact (hcg_ne_ta _ _ _ ((hcell2_cls i2).1 h1).1 ⟨j0, h1B, h2B, he_eq⟩ ((hcell2_cls i2).1 h1).2 (hci ▸ hi_ta)).elim
          · exact h2
        have hkj2 : kj.2.2 = 2 := by
          rcases (hc2_get j2.1 j2.2 (by wr_omega)).1 with h1 | h2
          · exact (hcg_ne_ta _ _ _ ((hcell2_cls j2).1 h1).1 ⟨j0, h1B, h2B, he_eq⟩ ((hcell2_cls j2).1 h1).2 (hcj ▸ hj_ta)).elim
          · exact h2
        obtain ⟨_, ⟨rdi, hrdi_m, hrdi0, hrdi1, hrdi_t⟩, _⟩ := hc2_get i2.1 i2.2 (by wr_omega)
        obtain ⟨_, ⟨rdj, hrdj_m, hrdj0, hrdj1, hrdj_t⟩, _⟩ := hc2_get j2.1 j2.2 (by wr_omega)
        obtain ⟨hdi, hdoi, hdti, hlti⟩ := hdec2_0 rdi hrdi_m _ hrdi_t
        obtain ⟨hdj, hdoj, hdtj, hltj⟩ := hdec2_0 rdj hrdj_m _ hrdj_t
        rw [hrdi0, hrdi1] at hlti; rw [hrdj0, hrdj1] at hltj; change ki.1 < ki.2.1 at hlti; change kj.1 < kj.2.1 at hltj
        have hia : ki.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdi0, ← hdoi]; exact P_0.origin_lt hP0 hdi
        have hib : ki.2.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdi1, ← hdti]; exact P_0.origin_lt hP0 (twin_lt hdi)
        have hja : kj.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdj0, ← hdoj]; exact P_0.origin_lt hP0 hdj
        have hjb : kj.2.1 < nB := by dsimp only [nB]; rw [← hP0_n, ← hrdj1, ← hdtj]; exact P_0.origin_lt hP0 (twin_lt hdj)
        have hta_i := ((hcell2_cls i2).2 hki2).2; have hta_j := ((hcell2_cls j2).2 hkj2).2
        have hmem_ij : ∀ x, x ∈ s(vOld ki.1, vOld ki.2.1) ↔ x ∈ s(vOld kj.1, vOld kj.2.1) := fun x => by
          rw [← hta_i.1 x, ← hci, hi_ta.1 x, ← hj_ta.1 x, hcj, hta_j.1 x]
        have hm1 : vOld ki.1 = vOld kj.1 ∨ vOld ki.1 = vOld kj.2.1 := Sym2.mem_iff.mp ((hmem_ij _).mp (by simp))
        have hm2 : vOld ki.2.1 = vOld kj.1 ∨ vOld ki.2.1 = vOld kj.2.1 := Sym2.mem_iff.mp ((hmem_ij _).mp (by simp))
        have hkeq : ki = kj := by
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hja] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hja] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hja] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hjb] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hjb] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hja] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
          · have e1 := congrArg vNew h1; have e2 := congrArg vNew h2
            rw [hvNew_vOld _ hia, hvNew_vOld _ hjb] at e1; rw [hvNew_vOld _ hib, hvNew_vOld _ hjb] at e2
            exact Prod.ext (by wr_omega) (Prod.ext (by wr_omega) (by wr_omega))
        have := (List.Nodup.getElem_inj_iff hk2_nd).mp hkeq
        exact Fin.ext (by wr_omega)
      · exfalso
        simp only [Fin.getElem_fin] at hci hcj hi_ta hj_ta
        have h1 : ∀ x, x ∈ plan.cells2[i2.1].1.ports ↔ x ∈ plan.cells10[j10.1].1.ports := fun x => by
          rw [← hci, hi_ta.1 x, ← hj_ta.1 x, hcj]
        have hp2 := hc2_match _ (List.getElem_mem i2.2); have hp10 := hc10_match _ (List.getElem_mem j10.2)
        have hcard1 : plan.cells2[i2.1].1.ports.toFinset.card = 2 := by rw [List.toFinset_card_of_nodup hp2.2]; exact hp2.1
        have hcard2 : plan.cells10[j10.1].1.ports.toFinset.card ≤ 1 := by rw [List.toFinset_card_of_nodup hp10.2]; exact hp10.1
        have hfin : plan.cells2[i2.1].1.ports.toFinset = plan.cells10[j10.1].1.ports.toFinset := by
          ext x; simp only [List.mem_toFinset]; exact h1 x
        rw [hfin] at hcard1; wr_omega
      · exact (hcg_ne_ta _ _ _ (hcell3_cg j3).1 ⟨j0, h1B, h2B, he_eq⟩ (hcell3_cg j3).2 (hcj ▸ hj_ta)).elim
      · exfalso
        simp only [Fin.getElem_fin] at hci hcj hi_ta hj_ta
        have h1 : ∀ x, x ∈ plan.cells10[i10.1].1.ports ↔ x ∈ plan.cells2[j2.1].1.ports := fun x => by
          rw [← hci, hi_ta.1 x, ← hj_ta.1 x, hcj]
        have hp2 := hc2_match _ (List.getElem_mem j2.2); have hp10 := hc10_match _ (List.getElem_mem i10.2)
        have hcard1 : plan.cells2[j2.1].1.ports.toFinset.card = 2 := by rw [List.toFinset_card_of_nodup hp2.2]; exact hp2.1
        have hcard2 : plan.cells10[i10.1].1.ports.toFinset.card ≤ 1 := by rw [List.toFinset_card_of_nodup hp10.2]; exact hp10.1
        have hfin : plan.cells10[i10.1].1.ports.toFinset = plan.cells2[j2.1].1.ports.toFinset := by
          ext x; simp only [List.mem_toFinset]; exact h1 x
        rw [hfin] at hcard2; wr_omega
      · -- Both in `cells10` with `kd = 2` (loops): same `e` -> same vertex `u` -> `i10 = j10`!
        wr_set ki := k10S[i10.1]'(by wr_omega)
        wr_set kj := k10S[j10.1]'(by wr_omega)
        have hki_in : ki ∈ k10S := List.getElem_mem _
        have hkj_in : kj ∈ k10S := List.getElem_mem _
        obtain ⟨ti, _, hti, hti0, hti1⟩ := (hk10_mem ki).mp hki_in
        obtain ⟨tj, _, htj, htj0, htj1⟩ := (hk10_mem kj).mp hkj_in
        have hrti : r10S.getD ti [] ∈ r10S := by
          rw [List.getD_eq_getElem _ _ hti]; exact List.getElem_mem hti
        have hrtj : r10S.getD tj [] ∈ r10S := by
          rw [List.getD_eq_getElem _ _ htj]; exact List.getElem_mem htj
        have hki_lt : ki.1 < nB := hti0 ▸ hrecs10_keys _ (hrecs10_perm.mem_iff.mp hrti)
        have hkj_lt : kj.1 < nB := htj0 ▸ hrecs10_keys _ (hrecs10_perm.mem_iff.mp hrtj)
        have hki2 : ki.2 = 2 := by
          rcases (show ki.2 = 0 ∨ ki.2 = 1 ∨ ki.2 = 2 by wr_omega) with h0 | h1 | h2
          · exact (hcg_ne_ta _ _ _ ((hcell10_cls i10).1 h0).1 ⟨j0, h1B, h2B, he_eq⟩ ((hcell10_cls i10).1 h0).2 (hci ▸ hi_ta)).elim
          · exact (hcg_ne_ta _ _ _ ((hcell10_cls i10).2.1 h1).1 ⟨j0, h1B, h2B, he_eq⟩ ((hcell10_cls i10).2.1 h1).2 (hci ▸ hi_ta)).elim
          · exact h2
        have hkj2 : kj.2 = 2 := by
          rcases (show kj.2 = 0 ∨ kj.2 = 1 ∨ kj.2 = 2 by wr_omega) with h0 | h1 | h2
          · exact (hcg_ne_ta _ _ _ ((hcell10_cls j10).1 h0).1 ⟨j0, h1B, h2B, he_eq⟩ ((hcell10_cls j10).1 h0).2 (hcj ▸ hj_ta)).elim
          · exact (hcg_ne_ta _ _ _ ((hcell10_cls j10).2.1 h1).1 ⟨j0, h1B, h2B, he_eq⟩ ((hcell10_cls j10).2.1 h1).2 (hcj ▸ hj_ta)).elim
          · exact h2
        have hta_i := ((hcell10_cls i10).2.2 hki2).2; have hta_j := ((hcell10_cls j10).2.2 hkj2).2
        have hmem_ij : vOld ki.1 ∈ s(vOld kj.1, vOld kj.1) := by
          rw [← hta_j.1, ← hcj, hj_ta.1, ← hi_ta.1, hci, hta_i.1]; exact Sym2.mem_mk_left _ _
        have heq_v : vOld ki.1 = vOld kj.1 := by simpa [Sym2.mem_iff] using hmem_ij
        have := congrArg vNew heq_v; rw [hvNew_vOld _ hki_lt, hvNew_vOld _ hkj_lt] at this
        have hkeq : ki = kj := Prod.ext this (by wr_omega)
        have := (List.Nodup.getElem_inj_iff hk10_nd).mp hkeq
        exact Fin.ext (by wr_omega)
    -- Existence from `j0 ∈ origE`!
    have hj0_mem : j0.1 ∈ origE := hmem_origE j0.1 j0.2 h1B h2B
    obtain ⟨ji, hji, hji_eq⟩ := List.mem_iff_getElem.mp hj0_mem
    have hji_CB : ji < C_B.m := hCB_m ▸ hji
    obtain ⟨hjOrig_i, _, _, hei1, hei2⟩ := hCB_edge_spec ji hji_CB
    have hjOrig_eq : origE.getD ji 0 = j0.1 := by rw [List.getD_eq_getElem _ _ hji, hji_eq]
    have hfe0 : (⟨origE.getD ji 0, hjOrig_i⟩ : Fin S.graph.m) = j0 := Fin.ext hjOrig_eq
    have h1' : (C_B.edges.getD ji (0, 0)).1 = vNew (S.graph.edge j0).1 := by rw [hei1, hfe0]
    have h2' : (C_B.edges.getD ji (0, 0)).2 = vNew (S.graph.edge j0).2 := by rw [hei2, hfe0]
    have hex : ∃ i : Fin rawCells.length, IsTrueAdjCell S e rawCells[i] := by
      by_cases hloop : (C_B.edges.getD ji (0, 0)).1 = (C_B.edges.getD ji (0, 0)).2
      · wr_set u := (C_B.edges.getD ji (0, 0)).1
        have hr_m : [u, 3 * ji + 2] ∈ r10S := by
          rw [hrecs10_perm.mem_iff]; apply List.mem_append_right
          simp only [loop1RecsPrefix, List.mem_flatMap, List.mem_range]; exact ⟨ji, hji_CB, by rw [ite_pos' hloop]; simp [u]⟩
        obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hr_m
        have hk_m : (u, 2) ∈ k10S :=
          (hk10_mem (u, 2)).mpr ⟨t, Nat.zero_le _, ht, by rw [List.getD_eq_getElem _ _ ht, hrt]; rfl,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega⟩
        obtain ⟨i10, hi10, hki10⟩ := List.mem_iff_getElem.mp hk_m
        have hi10' : i10 < plan.cells10.length := by wr_omega
        have hta := ((hcell10_cls ⟨i10, hi10'⟩).2.2 (by dsimp only; rw [hki10])).2
        have he_eq' : e = s(vOld u, vOld u) := by
          rw [← he_eq, h1', (hvOld_vNew _ h1B).2]
          have h12 : (S.graph.edge j0).1 = (S.graph.edge j0).2 := by
            rw [← (hvOld_vNew _ h1B).2, ← (hvOld_vNew _ h2B).2, ← h1', ← h2', hloop]
          rw [h12]
        refine ⟨⟨plan.cells3.length + plan.cells2.length + i10, by simp [rawCells]; wr_omega⟩, ?_⟩
        simp only [Fin.getElem_fin]
        have hget : rawCells[plan.cells3.length + plan.cells2.length + i10]'(by simp [rawCells]; wr_omega) =
            plan.cells10[i10].1 := by
          simp only [rawCells]; rw [List.getElem_append_right (by simp), List.getElem_map]; simp [List.length_append]
        rw [hget, he_eq']; dsimp only at hta; rw [hki10] at hta; exact hta
      · wr_set u := (C_B.edges.getD ji (0, 0)).1; wr_set v := (C_B.edges.getD ji (0, 0)).2
        wr_set lo := if v < u then v else u; wr_set hi := if v < u then u else v
        have hr_m : [lo, hi, 3 * ji + 2] ∈ r2S := by
          rw [hrecs2_perm.mem_iff]; apply List.mem_append_right
          simp only [edge2RecsPrefix, List.mem_flatMap, List.mem_range]; refine ⟨ji, hji_CB, ?_⟩
          rw [ite_neg' hloop]; dsimp only [lo, hi, u, v]; split_ifs <;> simp
        obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.mp hr_m
        have hk_m : (lo, hi, 2) ∈ k2S :=
          (hk2_mem (lo, hi, 2)).mpr ⟨Nat.succ_ne_zero 1, t, Nat.zero_le _, ht,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; rfl,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; rfl,
            by rw [List.getD_eq_getElem _ _ ht, hrt]; simp only [List.getD_cons_zero, List.getD_cons_succ]; wr_omega⟩
        obtain ⟨i2, hi2, hki2⟩ := List.mem_iff_getElem.mp hk_m
        have hi2' : i2 < plan.cells2.length := by wr_omega
        have hta := ((hcell2_cls ⟨i2, hi2'⟩).2 (by dsimp only; rw [hki2])).2
        have he_eq' : e = s(vOld lo, vOld hi) := by
          rw [← he_eq]; dsimp only [lo, hi]; split_ifs
          · rw [h1', h2', (hvOld_vNew _ h1B).2, (hvOld_vNew _ h2B).2, Sym2.eq_swap]
          · rw [h1', h2', (hvOld_vNew _ h1B).2, (hvOld_vNew _ h2B).2]
        refine ⟨⟨plan.cells3.length + i2, by simp [rawCells]; wr_omega⟩, ?_⟩
        simp only [Fin.getElem_fin]
        have hget : rawCells[plan.cells3.length + i2]'(by simp [rawCells]; wr_omega) = plan.cells2[i2].1 := by
          simp only [rawCells]
          rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp), List.getElem_map]; simp
        rw [hget, he_eq']; dsimp only at hta; rw [hki2] at hta; exact hta
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, fun j hj => huniq j i hj hi⟩
  exact cells_ok_of_classification hS hB_lt hraw_cls hraw_comp hraw_true

/-- **Main validity theorem for `diskGroupPlan`**: under the exact postconditions of
`inducedSubgraph`, `buildEmbR`, `compOff`, `adjBuild` (for `V` and `E`), `planarityAndFilter`,
`findOuterRim`, and `collectTriFaces`, `diskOutputRendition` on `diskGroupPlan` satisfies
`R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R ∧ IsDiskMap S B R`. -/
theorem diskGroupPlan_valid {S : Society} (hS : S.IsValid) (hΩ4 : 4 ≤ S.sites.length)
    {B : Finset ℕ} (hB : IsLinkedBag S.graph S.sites.toFinset B 4)
    {M_B : List ℕ} (hMB_len : M_B.length = S.graph.n) (hMB_set : Wram.markSet M_B = (B : Set ℕ))
    {numC : ℕ} {L : List ℕ} {N : ℕ → List ℕ}
    (hComp : Wram.IsCompOff S.graph (B : Set ℕ) numC L N)
    {origV origE embR : List ℕ} {C_B : Graph}
    (horigV : origV = Wram.subOrigV S.graph.n (fun v => decide (M_B.getD v 0 ≠ 0)))
    (horigE : origE = Wram.subOrigE S.graph (fun e => decide (M_B.getD e.1 0 ≠ 0 ∧ M_B.getD e.2 0 ≠ 0)))
    (hCB : C_B = Wram.inducedGraph S.graph M_B)
    (hembR : embR = embRListStep origV S.graph.n origV.length)
    {P_0 : PosRot} (hP0 : P_0.IsValid) (hCl0 : P_0.toMap.IsClosed) (hχ0 : P_0.toMap.eulerChar = 2)
    (hP0_n : P_0.n = origV.length)
    (hP0_edge : ∀ e < P_0.m,
      (P_0.ends.getD e (0, 0)).1 ≠ (P_0.ends.getD e (0, 0)).2 ∧
      ((S.graph.torso B).Adj (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                             (origV.getD (P_0.ends.getD e (0, 0)).2 0) ∨
        ConsecutiveOnSites S.sites (origV.getD (P_0.ends.getD e (0, 0)).1 0)
                                   (origV.getD (P_0.ends.getD e (0, 0)).2 0)))
    (hP0_simple : ∀ e₁ < P_0.m, ∀ e₂ < P_0.m,
      s((P_0.ends.getD e₁ (0, 0)).1, (P_0.ends.getD e₁ (0, 0)).2) =
      s((P_0.ends.getD e₂ (0, 0)).1, (P_0.ends.getD e₂ (0, 0)).2) → e₁ = e₂)
    (hP0_complete : ∀ u < origV.length, ∀ v < origV.length,
      ((S.graph.torso B).Adj (origV.getD u 0) (origV.getD v 0) ∨
        ConsecutiveOnSites S.sites (origV.getD u 0) (origV.getD v 0)) →
      ∃ d < 2 * P_0.m, P_0.origin d = u ∧ P_0.target d = v)
    {isEven : Bool} {d_0 : ℕ} (hd_0 : d_0 < 2 * P_0.m)
    (hf_out0 :
      let f_out0 : Fin P_0.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P_0.toMap.faceLength f_out0 = S.sites.length ∧
      ∀ i : Fin S.sites.length,
        origV.getD (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out0).1 / 2)) 0 = S.sites[i]) :
    let nB := origV.length
    let V := pieceVerts L S.graph.n numC
    let E := pieceEdgeIds S.graph L numC
    let isOutArr := outerMarkPrefix P_0 d_0 isEven S.sites.length
    let triRecs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
    let plan := diskGroupPlan nB P_0 origV origE embR numC N V E C_B triRecs
    let R := diskOutputRendition nB (fun i => origV.getD i 0) P_0 plan isEven d_0
    R.IsRendition S ∧ R.IsOrdinary ∧ DiskCellStructure S B R ∧ IsDiskMap S B R := by
  have ctx := mkDiskGroupSetup hS hΩ4 hB hMB_len hMB_set hComp horigV horigE hCB hembR
    hP0 hCl0 hχ0 hP0_n hP0_edge hP0_simple hP0_complete hd_0 hf_out0
  obtain ⟨hc3_match, hc3_disj, hc2_match, hc10_match⟩ := dgs_hc_match ctx
  have hcells_ok := dgs_raw_cells_ok ctx
    (fun p hp => ⟨(hc3_match p hp).1, (hc3_match p hp).2.1⟩)
    (fun p hp => ⟨(hc2_match p hp).1, (hc2_match p hp).2.1⟩)
    (fun p hp => ⟨(hc10_match p hp).1, (hc10_match p hp).2.1⟩)
  exact diskOutputRendition_valid hS hΩ4 hB ctx.hvOld_mem ctx.hvNew_vOld ctx.hvOld_vNew
    hP0 hCl0 hχ0 hP0_n hP0_edge hd_0 hf_out0 hc3_match
    (fun i j hij => hc3_disj i j hij (hc3_match _ (List.getElem_mem i.2)).2.2.choose
      (hc3_match _ (List.getElem_mem j.2)).2.2.choose)
    hc2_match hc10_match hcells_ok

end

end MinorDecomp
