module

public import MinorDecomp.Wall.CrosscapFlipMap
public import MinorDecomp.Wall.CrosscapFlipExit
public import MinorDecomp.Nest.BandSurface
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Rotate

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: assembling the flip-cylinder map `M_flip`

Given `ctx : FlipRectsCtx` from `CrosscapFlipRectBase.lean` (with `18 ≤ s`), this file:
1. Splits `ctx.rim.M_rim` along `ctx.Γ_RecX` and `ctx.Γ_RecY` into the two sphere disk maps
   `ccMRecX ctx` and `ccMRecY ctx` with simple boundary faces `ccBX ctx` and `ccBY ctx`.
2. Traces the 16 retained cycle arcs `ArcX m`, `ArcY m` (`m : Fin 16`) inside `ccMRecX ctx` and
   `ccMRecY ctx`, constructs their dividing cycles `ΔX m`, `ΔY m`, and proves boundary classification,
   nesting (`m₁ < m₂`), and outer-`Γ15` exit (`¬ InDisk 14` for `onOuterSide Γ15` cells via
   `cc_outerΓ15_exit_X` / `cc_outerΓ15_exit_Y`).
3. Pastes `ccMRecX ctx` and `ccMRecY ctx` into the subdivided cube skeleton (`cubeSkeleton_exists`)
   via `NodeMap.pasteSimpleFace_by_faceLabs`, adds the 16+16 ladder rungs (`addLadderRungs_full`)
   in `f_GapL` and `f_GapR` to form `M_flip`, and proves the unified `InDisk m` invariant
   characterizing `M_flip.SameFaceSide (Γ_base m) z f_center` for all `m : Fin 16`.
-/

namespace MinorDecomp

namespace Wall

/-! ## 1. Simple-face edge labels and dividing cycles in a split rectangle -/

section SimpleFaceAndDivCycle

/-- Around a simple face `f` with `M.faceLabs f = L.map some`, corner `j` carries `L[j]` and
`M.t0` of corner `j` carries `L[(j + 1) % L.length]`. -/
public lemma cc_simpleFace_step_labs {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    {L : List ℕ} (hlabs : M.faceLabs f = L.map some) :
    M.faceLength f = L.length ∧
    ∀ (j : ℕ) (hj : j < L.length),
      M.lab (M.faceStep^[j] f) = some (L[j]'hj) ∧
      M.lab (M.t0 (M.faceStep^[j] f)) = some (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  have hlen : M.faceLength f = L.length := by
    have := congrArg List.length hlabs
    simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hget : ∀ (k : ℕ) (hk : k < L.length), M.lab (M.faceStep^[k] f) = some (L[k]'hk) := by
    intro k hk
    have h1 := congrArg (fun l => l[k]?) hlabs
    have hk' : k < M.faceLength f := hlen.symm ▸ hk
    simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem?_map, List.getElem?_ofFn,
      List.getElem?_eq_getElem hk, hk', ↓reduceDIte, Option.map_some] at h1
    exact Option.some.inj h1
  refine ⟨hlen, fun j hj => ⟨hget j hj, ?_⟩⟩
  have hnext : M.lab (M.t0 (M.faceStep^[j] f)) = M.lab (M.faceStep^[j + 1] f) := by
    rw [Function.iterate_succ_apply']
    exact (hM.2.1 (M.t0 (M.faceStep^[j] f))).1.symm
  rw [hnext, ← M.toMap.faceStep_iterate_mod_faceLength f (j + 1), hlen]
  exact hget ((j + 1) % L.length) (Nat.mod_lt _ (by omega))

/-- Every flag `z` on a simple face `f` with `M.faceLabs f = L.map some` equals either
`M.faceStep^[j] f` or `M.t0 (M.faceStep^[j] f)` for some `j < L.length`. -/
public lemma cc_simpleFace_flag_cases {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    {L : List ℕ} (hlabs : M.faceLabs f = L.map some) {z : Fin M.F} (hsf : M.SameFace f z) :
    ∃ (j : ℕ) (hj : j < L.length),
      (z = M.faceStep^[j] f ∧ M.lab z = some (L[j]'hj) ∧
        M.lab (M.t0 z) = some (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega)))) ∨
      (z = M.t0 (M.faceStep^[j] f) ∧ M.lab z = some (L[(j + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∧
        M.lab (M.t0 z) = some (L[j]'hj)) := by
  obtain ⟨hlen, hstep⟩ := cc_simpleFace_step_labs hM hlabs
  rcases hM.1.sameFace_iff_orbits.mp hsf with ho1 | ho2
  · obtain ⟨j, hj, rfl⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho1
    have hjL : j < L.length := hlen ▸ hj
    exact ⟨j, hjL, Or.inl ⟨rfl, (hstep j hjL).1, (hstep j hjL).2⟩⟩
  · have ho1 : M.SameFaceOrbit f (M.t0 z) := hM.1.sameFaceOrbit_t0_iff.mp ho2
    obtain ⟨j, hj, hjeq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit ho1
    have hjL : j < L.length := hlen ▸ hj
    have hz : z = M.t0 (M.faceStep^[j] f) := by
      have := congrArg M.t0 hjeq; rw [hM.1.t0_t0] at this; exact this.symm
    exact ⟨j, hjL, Or.inr ⟨hz, hz ▸ (hstep j hjL).2, by rw [hz, hM.1.t0_t0]; exact (hstep j hjL).1⟩⟩

/-- In a simple face `f` with `Nodup` labels `L`, an edge `{u, v}` (`M.lab z = some u`,
`M.lab (M.t0 z) = some v`) determines the unique edge index `j < L.length` with
`{L[j], L[(j + 1) % L.length]} = {u, v}`. -/
public lemma cc_simpleFace_sameEdge_of_step {M : NodeMap} (hM : M.IsValid) {f : Fin M.F}
    (hSf : M.IsSimpleFace f) {L : List ℕ} (hlabs : M.faceLabs f = L.map some) (hnd : L.Nodup)
    (hL3 : 3 ≤ L.length) {j₁ j₂ : ℕ} (hj1 : j₁ < L.length) (hj2 : j₂ < L.length)
    (hse : M.SameEdge (M.faceStep^[j₁] f) (M.faceStep^[j₂] f)) : j₁ = j₂ := by
  obtain ⟨hlen, hstep⟩ := cc_simpleFace_step_labs hM hlabs
  have hneq : ∀ a b : ℕ, (ha : a < L.length) → (hb : b < L.length) →
      L[a]'ha = L[b]'hb → a = b := fun a b ha hb h => (hnd.getElem_inj_iff).mp h
  rcases (M.toMap.sameEdge_iff hM.1).mp hse.symm with h | h | h | h
  · have := (hstep j₁ hj1).1.symm.trans ((congrArg M.lab h).trans (hstep j₂ hj2).1)
    exact hneq j₁ j₂ hj1 hj2 (Option.some.inj this)
  · have h1 := (hstep j₁ hj1).1.symm.trans ((congrArg M.lab h).trans (hstep j₂ hj2).2)
    have h2 : some (L[(j₁ + 1) % L.length]'(Nat.mod_lt _ (by omega))) = some (L[j₂]'hj2) :=
      (hstep j₁ hj1).2.symm.trans ((congrArg (fun x => M.lab (M.t0 x)) h).trans
        (by rw [hM.1.t0_t0]; exact (hstep j₂ hj2).1))
    have e1 := hneq j₁ ((j₂ + 1) % L.length) hj1 (Nat.mod_lt _ (by omega)) (Option.some.inj h1)
    have e2 := hneq ((j₁ + 1) % L.length) j₂ (Nat.mod_lt _ (by omega)) hj2 (Option.some.inj h2)
    by_cases c1 : j₁ + 1 < L.length <;> by_cases c2 : j₂ + 1 < L.length
    · rw [Nat.mod_eq_of_lt c1] at e2; rw [Nat.mod_eq_of_lt c2] at e1; omega
    · rw [Nat.mod_eq_of_lt c1] at e2; rw [show j₂ + 1 = L.length by omega, Nat.mod_self] at e1; omega
    · rw [show j₁ + 1 = L.length by omega, Nat.mod_self] at e2; rw [Nat.mod_eq_of_lt c2] at e1; omega
    · omega
  · exact (hSf.1 _ (M.toMap.sameFace_faceStep_iterate f j₂)
      (h ▸ M.toMap.sameFace_faceStep_iterate f j₁)).elim
  · exact (hSf.1 _ ((M.toMap.sameFace_faceStep_iterate f j₂).trans (M.toMap.sameFace_t0 _))
      (by rw [← hM.1.t0_t2]; exact h ▸ M.toMap.sameFace_faceStep_iterate f j₁)).elim

/-- Generic dividing-cycle construction inside a sphere disk map `M` with simple boundary face `b`:
given a simple arc `Φ_arc` inside `M` (avoiding `b`) connecting `bdry[pos1]` to `bdry[pos2]`
(`pos1 < pos2 < bdry.length`) whose interior vertices lie off `bdry`, builds the dividing cycle `Δ`
and proves all properties of `InDisk z := ¬ M.SameFaceSide Δ z b`:
* boundary edge classification (`InDisk (M.t2 (M.faceStep^[j] b)) ↔ pos1 ≤ j ∧ j < pos2`),
* interior `fStep`- and `t2`-invariance off `Φ_arc`,
* strict interior containment of any strictly nested disjoint arc `Φ_inner`,
* `¬ InDisk z_start` for any interior walk avoiding `Φ_arc` reaching the top boundary of `b`. -/
public theorem cc_splitRect_divCycle {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {b : Fin M.F} (hSb : M.IsSimpleFace b) {bdry : List ℕ}
    (hlabs : M.faceLabs b = bdry.map some) (hnd_b : bdry.Nodup) (hL3 : 3 ≤ bdry.length)
    {pos1 pos2 : ℕ} (h12 : pos1 < pos2) (h2lt : pos2 < bdry.length)
    {Φ_arc : List (Fin M.F)} {nds : List ℕ}
    (hΦ_pos : 0 < Φ_arc.length) (hnds_len : nds.length = Φ_arc.length + 1) (hnd_nds : nds.Nodup)
    (hnds_0 : nds[0]'(by omega) = bdry[pos1]'(by omega))
    (hnds_last : nds[Φ_arc.length]'(by omega) = bdry[pos2]'h2lt)
    (hnds_off : ∀ v ∈ nds, v ∈ bdry → v = bdry[pos1]'(by omega) ∨ v = bdry[pos2]'h2lt)
    (hΦ_st : ∀ k (hk : k < Φ_arc.length),
      M.lab (Φ_arc[k]'hk) = some (nds[k]'(by omega)) ∧
      M.lab (M.t0 (Φ_arc[k]'hk)) = some (nds[k + 1]'(by omega)))
    (hΦ_off_b : ∀ c ∈ Φ_arc, ¬ M.SameFace b c ∧ ¬ M.SameFace b (M.t2 c)) :
    let Δ : List (Fin M.F) :=
      List.ofFn (fun j : Fin (pos2 - pos1) => M.faceStep^[pos1 + j.1] b) ++
        Φ_arc.reverse.map M.t0
    let InDisk : Fin M.F → Prop := fun z => ¬ M.SameFaceSide Δ z b
    M.IsCycle Δ ∧
    ¬ InDisk b ∧
    (∀ z w, M.fStep z w → (InDisk z ↔ InDisk w)) ∧
    (∀ (j : ℕ) (hj : j < bdry.length), InDisk (M.t2 (M.faceStep^[j] b)) ↔ pos1 ≤ j ∧ j < pos2) ∧
    (∀ z, ¬ M.SameFace b z → ¬ M.SameFace b (M.t2 z) → ¬ M.OnCycle Φ_arc z →
      (InDisk (M.t2 z) ↔ InDisk z)) ∧
    (∀ {pos1' pos2' : ℕ} (_ : pos1 < pos1') (_ : pos1' < pos2') (_ : pos2' < pos2)
      {Φ_in : List (Fin M.F)} {nds_in : List ℕ}
      (_ : 0 < Φ_in.length) (_ : nds_in.length = Φ_in.length + 1) (_ : nds_in.Nodup)
      (_ : nds_in[0]'(by omega) = bdry[pos1']'(by omega))
      (_ : nds_in[Φ_in.length]'(by omega) = bdry[pos2']'(by omega))
      (_ : ∀ v ∈ nds_in, v ∈ bdry → v = bdry[pos1']'(by omega) ∨ v = bdry[pos2']'(by omega))
      (_ : ∀ v ∈ nds_in, v ∉ nds)
      (_ : ∀ k (hk : k < Φ_in.length),
        M.lab (Φ_in[k]'hk) = some (nds_in[k]'(by omega)) ∧
        M.lab (M.t0 (Φ_in[k]'hk)) = some (nds_in[k + 1]'(by omega)))
      (_ : ∀ c ∈ Φ_in, ¬ M.SameFace b c ∧ ¬ M.SameFace b (M.t2 c)),
      ∀ c ∈ Φ_in, InDisk c ∧ InDisk (M.t2 c)) ∧
    (∀ {z_start z_exit : Fin M.F},
      Relation.ReflTransGen
        (fun x y => M.fStep x y ∨
          (y = M.t2 x ∧ ¬ M.SameFace b x ∧ ¬ M.SameFace b (M.t2 x) ∧ ¬ M.OnCycle Φ_arc x))
        z_start z_exit →
      (∃ (j : ℕ) (hj : j < bdry.length), ¬ (pos1 ≤ j ∧ j < pos2) ∧ M.SameEdge z_exit (M.faceStep^[j] b)) →
      ¬ InDisk z_start) := by
  intro Δ InDisk
  obtain ⟨hfl_b, hb_step⟩ := cc_simpleFace_step_labs hM hlabs
  let segB : List (Fin M.F) := List.ofFn (fun j : Fin (pos2 - pos1) => M.faceStep^[pos1 + j.1] b)
  let segA : List (Fin M.F) := Φ_arc.reverse.map M.t0
  have hΔ_eq : Δ = segB ++ segA := rfl
  have hlenB : segB.length = pos2 - pos1 := List.length_ofFn
  have hlenA : segA.length = Φ_arc.length := by simp [segA]
  have hlenΔ : Δ.length = (pos2 - pos1) + Φ_arc.length := by simp [Δ, segB, segA]
  -- Vertex list of `Δ`: `bdry[pos1..pos2-1] ++ nds.reverse[0..Φ_arc.length-1]`!
  let vΔ : List ℕ :=
    List.ofFn (fun j : Fin (pos2 - pos1) => bdry[pos1 + j.1]'(by omega)) ++
    List.ofFn (fun k : Fin Φ_arc.length => nds[Φ_arc.length - k.1]'(by omega))
  have hvΔ_len : vΔ.length = Δ.length := by simp [vΔ, hlenΔ]
  have hvΔ_nd : vΔ.Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn] at heq
      have h1 : pos1 + i = pos1 + j := (hnd_b.getElem_inj_iff).mp heq
      exact Fin.ext (by dsimp only; omega)
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn] at heq
      have h1 : Φ_arc.length - i = Φ_arc.length - j := (hnd_nds.getElem_inj_iff).mp heq
      exact Fin.ext (by dsimp only; omega)
    · intro u hu1 v hv2 huv
      subst huv
      simp only [List.mem_ofFn] at hu1 hv2
      obtain ⟨j, rfl⟩ := hu1
      obtain ⟨k, hk⟩ := hv2
      have hmem_b : nds[Φ_arc.length - k.1]'(by omega) ∈ bdry := hk ▸ List.getElem_mem _
      have hmem_n : nds[Φ_arc.length - k.1]'(by omega) ∈ nds := List.getElem_mem _
      rcases hnds_off _ hmem_n hmem_b with h1 | h2
      · rw [← hnds_0] at h1
        have := (hnd_nds.getElem_inj_iff).mp h1; have := k.2; omega
      · rw [hk] at h2
        have := (hnd_b.getElem_inj_iff).mp h2; have := j.2; omega
  have hΔ_labs : ∀ (q : ℕ) (hq : q < Δ.length),
      M.lab (Δ[q]'hq) = some (vΔ[q]'(by omega)) ∧
      M.lab (M.t0 (Δ[q]'hq)) = some (vΔ[(q + 1) % Δ.length]'(by rw [hvΔ_len]; exact Nat.mod_lt _ (by omega))) := by
    intro q hq
    by_cases hqB : q < pos2 - pos1
    · have hge : Δ[q]'hq = M.faceStep^[pos1 + q] b := by
        dsimp only [Δ]; rw [List.getElem_append_left (by simp; omega)]; simp
      have hv1 : vΔ[q]'(by omega) = bdry[pos1 + q]'(by omega) := by
        dsimp only [vΔ]; rw [List.getElem_append_left (by simp; omega)]; simp
      have hst := hb_step (pos1 + q) (by omega)
      rw [hge, hv1]
      refine ⟨hst.1, ?_⟩
      rw [hst.2]; congr 1
      have hmb : bdry[(pos1 + q + 1) % bdry.length]'(Nat.mod_lt _ (by omega)) = bdry[pos1 + q + 1]'(by omega) := by
        congr 1; exact Nat.mod_eq_of_lt (by omega)
      have hmv : vΔ[(q + 1) % Δ.length]'(by rw [hvΔ_len]; exact Nat.mod_lt _ (by omega)) = vΔ[q + 1]'(by omega) := by
        congr 1; exact Nat.mod_eq_of_lt (by omega)
      rw [hmb, hmv]
      by_cases hq1 : q + 1 < pos2 - pos1
      · dsimp only [vΔ]; rw [List.getElem_append_left (by simp; omega)]; simp [Nat.add_assoc]
      · have hqe : q + 1 = pos2 - pos1 := by omega
        dsimp only [vΔ]; rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn, hqe, Nat.sub_self, Nat.sub_zero, hnds_last]
        congr 1; omega
    · have hge : Δ[q]'hq = M.t0 (Φ_arc[Φ_arc.length - 1 - (q - (pos2 - pos1))]'(by omega)) := by
        dsimp only [Δ]; rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_map, List.getElem_reverse]
      have hv1 : vΔ[q]'(by omega) = nds[Φ_arc.length - (q - (pos2 - pos1))]'(by omega) := by
        dsimp only [vΔ]; rw [List.getElem_append_right (by simp; omega)]; simp
      have hst := hΦ_st (Φ_arc.length - 1 - (q - (pos2 - pos1))) (by omega)
      rw [hge, hv1, hM.1.t0_t0]
      refine ⟨?_, ?_⟩
      · rw [hst.2]; congr 1; congr 1; omega
      · rw [hst.1]; congr 1
        by_cases hq1 : q + 1 < Δ.length
        · have hmv : vΔ[(q + 1) % Δ.length]'(by rw [hvΔ_len]; exact Nat.mod_lt _ (by omega)) = vΔ[q + 1]'(by omega) := by
            congr 1; exact Nat.mod_eq_of_lt hq1
          rw [hmv]; dsimp only [vΔ]; rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_ofFn, List.getElem_ofFn]; congr 1; omega
        · have hmv : vΔ[(q + 1) % Δ.length]'(by rw [hvΔ_len]; exact Nat.mod_lt _ (by omega)) = vΔ[0]'(by omega) := by
            congr 1; rw [show q + 1 = Δ.length by omega, Nat.mod_self]
          rw [hmv]; dsimp only [vΔ]; rw [List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn, Nat.add_zero, ← hnds_0]; congr 1; omega
  have hΔ_cyc : M.IsCycle Δ := by
    by_cases hlen3 : 3 ≤ Δ.length
    · refine cc_isCycle_of_distinct_verts hM.1 hlen3 ?_ ?_
      · intro i j hij hsv
        have hli := (hΔ_labs i.1 i.2).1
        have hlj := (hΔ_labs j.1 j.2).1
        have heq := Option.some.inj (hli.symm.trans ((hM.lab_eq_of_sameVertex hsv).trans hlj))
        exact hij (Fin.ext ((hvΔ_nd.getElem_inj_iff).mp heq))
      · intro i
        exact hM.2.2 _ _ _ (hΔ_labs i.1 i.2).2 (hΔ_labs ((i.1 + 1) % Δ.length) (Nat.mod_lt _ (by omega))).1
    · -- `Δ.length = 2` (`pos2 - pos1 = 1` and `Φ_arc.length = 1`):
      have hlen2 : Δ.length = 2 := by omega
      have hp21 : pos2 - pos1 = 1 := by omega
      have hΦ1 : Φ_arc.length = 1 := by omega
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i j hij hsv
        have hli := (hΔ_labs i.1 i.2).1
        have hlj := (hΔ_labs j.1 j.2).1
        have heq := Option.some.inj (hli.symm.trans ((hM.lab_eq_of_sameVertex hsv).trans hlj))
        exact hij (Fin.ext ((hvΔ_nd.getElem_inj_iff).mp heq))
      · intro i j hij hse
        have h0_in : M.SameFace b (Δ[0]'(by omega)) := by
          dsimp only [Δ]; rw [List.getElem_append_left (by simp; omega)]; simp [M.toMap.sameFace_faceStep_iterate]
        have h1_out : ¬ M.SameFace b (Δ[1]'(by omega)) ∧ ¬ M.SameFace b (M.t2 (Δ[1]'(by omega))) := by
          have hge1 : Δ[1]'(by omega) = M.t0 (Φ_arc[0]'(by omega)) := by
            dsimp only [Δ]; rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_map, List.getElem_reverse, hp21, Nat.sub_self, hΦ1]
          have hoff := hΦ_off_b (Φ_arc[0]'(by omega)) (List.getElem_mem _)
          rw [hge1]
          exact ⟨fun h => hoff.1 (h.trans (M.toMap.sameFace_t0 _).symm),
            fun h => hoff.2 (by rw [← hM.1.t0_t2] at h; exact h.trans (M.toMap.sameFace_t0 _).symm)⟩
        have hcases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by
          have := i.2; have := j.2; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
        have hse01 : M.SameEdge (Δ[0]'(by omega)) (Δ[1]'(by omega)) := by
          rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
            have hj' : j = ⟨1, by omega⟩ := Fin.ext hj
            rwa [hi', hj'] at hse
          · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi
            have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
            exact (hi' ▸ hj' ▸ hse).symm
        rcases (M.toMap.sameEdge_iff hM.1).mp hse01 with h | h | h | h
        · exact h1_out.1 (h ▸ h0_in)
        · exact h1_out.1 ((h ▸ h0_in.trans (M.toMap.sameFace_t0 _)))
        · exact h1_out.2 (by have := congrArg M.t2 h; rw [hM.1.t2_t2] at this; exact this ▸ h0_in)
        · exact h1_out.2 (by
            have := congrArg M.t2 h; rw [← hM.1.t0_t2, hM.1.t2_t2] at this
            exact this ▸ h0_in.trans (M.toMap.sameFace_t0 _))
      · intro i
        exact hM.2.2 _ _ _ (hΔ_labs i.1 i.2).2 (hΔ_labs ((i.1 + 1) % Δ.length) (Nat.mod_lt _ (by omega))).1
  have htwo := M.toMap.cycle_two_sides hM.1 hχ hΔ_cyc
  -- Helper: `M.OnCycle segA z ↔ M.OnCycle Φ_arc z`:
  have hon_segA : ∀ z, M.OnCycle segA z ↔ M.OnCycle Φ_arc z := fun z => by
    constructor
    · rintro ⟨c, hc, hse⟩
      simp only [segA, List.mem_map, List.mem_reverse] at hc
      obtain ⟨f, hf, rfl⟩ := hc
      exact ⟨f, hf, (M.toMap.sameEdge_t0 f).trans hse⟩
    · rintro ⟨f, hf, hse⟩
      exact ⟨M.t0 f, List.mem_map.mpr ⟨f, List.mem_reverse.mpr hf, rfl⟩,
        (M.toMap.sameEdge_t0 f).symm.trans hse⟩
  -- Helper: `M.OnCycle Δ z ↔ M.OnCycle segB z ∨ M.OnCycle Φ_arc z`:
  have hon_Δ : ∀ z, M.OnCycle Δ z ↔ M.OnCycle segB z ∨ M.OnCycle Φ_arc z := fun z => by
    constructor
    · rintro ⟨c, hc, hse⟩
      rw [hΔ_eq, List.mem_append] at hc
      rcases hc with hB | hA
      · exact Or.inl ⟨c, hB, hse⟩
      · exact Or.inr ((hon_segA z).mp ⟨c, hA, hse⟩)
    · rintro (⟨c, hc, hse⟩ | hA)
      · exact ⟨c, by rw [hΔ_eq]; exact List.mem_append_left _ hc, hse⟩
      · obtain ⟨c, hc, hse⟩ := (hon_segA z).mpr hA
        exact ⟨c, by rw [hΔ_eq]; exact List.mem_append_right _ hc, hse⟩
  -- Helper: no edge of `segB` is `SameEdge` with a flag whose both sides avoid `b`:
  have hnot_segB_of_off : ∀ z, ¬ M.SameFace b z → ¬ M.SameFace b (M.t2 z) → ¬ M.OnCycle segB z := by
    intro z h1 h2 ⟨c, hc, hse⟩
    simp only [segB, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    have hsf_c : M.SameFace b (M.faceStep^[pos1 + j.1] b) := M.toMap.sameFace_faceStep_iterate b _
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact h1 hsf_c
    · exact h1 (hsf_c.trans (M.toMap.sameFace_t0 _))
    · exact h2 (by rw [hM.1.t2_t2]; exact hsf_c)
    · exact h2 (by rw [← hM.1.t0_t2, hM.1.t2_t2]; exact hsf_c.trans (M.toMap.sameFace_t0 _))
  -- Helper: `M.OnCycle Φ_arc` is false on every flag of `b`:
  have hnot_Φ_on_b : ∀ z, M.SameFace b z → ¬ M.OnCycle Φ_arc z := by
    intro z hsf ⟨c, hc, hse⟩
    obtain ⟨h1, h2⟩ := hΦ_off_b c hc
    rcases (M.toMap.sameEdge_iff hM.1).mp hse with rfl | rfl | rfl | rfl
    · exact h1 hsf
    · exact h1 (hsf.trans (M.toMap.sameFace_t0 _).symm)
    · exact h2 hsf
    · exact h2 (hsf.trans (M.toMap.sameFace_t0 _).symm)
  -- Property 1: `¬ InDisk b`
  have hnot_b : ¬ InDisk b := fun h => h (Relation.EqvGen.refl b)
  -- Property 2: `fStep` invariance
  have hfStep : ∀ z w, M.fStep z w → (InDisk z ↔ InDisk w) := fun z w hfw => by
    have hs : M.SameFaceSide Δ z w := Relation.EqvGen.rel _ _ (Or.inl hfw)
    exact ⟨fun hz hw => hz (Relation.EqvGen.trans _ _ _ hs hw),
           fun hw hz => hw (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hs) hz)⟩
  -- Property 3: Boundary edge classification
  have hbdry_cls : ∀ (j : ℕ) (hj : j < bdry.length), InDisk (M.t2 (M.faceStep^[j] b)) ↔ pos1 ≤ j ∧ j < pos2 := by
    intro j hj
    have hsf_j : M.SameFaceSide Δ (M.faceStep^[j] b) b :=
      (Map.sameFace_iff_eqvGen.mp (M.toMap.sameFace_faceStep_iterate b j).symm).mono fun _ _ f => Or.inl f
    constructor
    · intro hind
      by_contra hnot
      have hnot_on : ¬ M.OnCycle Δ (M.faceStep^[j] b) := by
        rw [hon_Δ]; rintro (⟨c, hc, hse⟩ | hΦ)
        · simp only [segB, List.mem_ofFn] at hc
          obtain ⟨k, rfl⟩ := hc
          have hk2 := k.2
          have heq := cc_simpleFace_sameEdge_of_step hM hSb hlabs hnd_b hL3 (by omega) hj hse
          omega
        · exact hnot_Φ_on_b _ (M.toMap.sameFace_faceStep_iterate b j) hΦ
      have ht2_s : M.SameFaceSide Δ (M.t2 (M.faceStep^[j] b)) (M.faceStep^[j] b) :=
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
      exact hind (Relation.EqvGen.trans _ _ _ ht2_s hsf_j)
    · rintro ⟨h1, h2⟩
      have hmem : M.faceStep^[j] b ∈ Δ := by
        rw [hΔ_eq]; apply List.mem_append_left
        simp only [segB, List.mem_ofFn]
        exact ⟨⟨j - pos1, by omega⟩, by dsimp only; rw [show pos1 + (j - pos1) = j by omega]⟩
      intro hs
      exact htwo.2.1 _ hmem (Relation.EqvGen.trans _ _ _ hsf_j (Relation.EqvGen.symm _ _ hs))
  -- Property 4: Interior `t2`-invariance off `Φ_arc`
  have ht2_int : ∀ z, ¬ M.SameFace b z → ¬ M.SameFace b (M.t2 z) → ¬ M.OnCycle Φ_arc z →
      (InDisk (M.t2 z) ↔ InDisk z) := by
    intro z h1 h2 hnoΦ
    have hnot_Δ : ¬ M.OnCycle Δ z := by
      rw [hon_Δ]; rintro (hB | hA)
      · exact hnot_segB_of_off z h1 h2 hB
      · exact hnoΦ hA
    have hs : M.SameFaceSide Δ z (M.t2 z) := Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_Δ⟩)
    exact ⟨fun ht2 hz => ht2 (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hs) hz),
           fun hz ht2 => hz (Relation.EqvGen.trans _ _ _ hs ht2)⟩
  -- Property 5: Nested inner arc lies completely in `InDisk`
  have hnested : ∀ {pos1' pos2' : ℕ} (_ : pos1 < pos1') (_ : pos1' < pos2') (_ : pos2' < pos2)
      {Φ_in : List (Fin M.F)} {nds_in : List ℕ}
      (_ : 0 < Φ_in.length) (_ : nds_in.length = Φ_in.length + 1) (_ : nds_in.Nodup)
      (_ : nds_in[0]'(by omega) = bdry[pos1']'(by omega))
      (_ : nds_in[Φ_in.length]'(by omega) = bdry[pos2']'(by omega))
      (_ : ∀ v ∈ nds_in, v ∈ bdry → v = bdry[pos1']'(by omega) ∨ v = bdry[pos2']'(by omega))
      (_ : ∀ v ∈ nds_in, v ∉ nds)
      (_ : ∀ k (hk : k < Φ_in.length),
        M.lab (Φ_in[k]'hk) = some (nds_in[k]'(by omega)) ∧
        M.lab (M.t0 (Φ_in[k]'hk)) = some (nds_in[k + 1]'(by omega)))
      (_ : ∀ c ∈ Φ_in, ¬ M.SameFace b c ∧ ¬ M.SameFace b (M.t2 c)),
      ∀ c ∈ Φ_in, InDisk c ∧ InDisk (M.t2 c) := by
    intro pos1' pos2' hp1 hp12 hp2 Φ_in nds_in hΦin_pos hndsin_len hndsin_nd h0' hlast' hoff' hdisj_nds hΦin_st hΦin_off
    have hnot_on_Δ_in : ∀ c ∈ Φ_in, ¬ M.OnCycle Δ c := by
      intro c hc hon
      rw [hon_Δ] at hon
      rcases hon with hB | hA
      · exact hnot_segB_of_off c (hΦin_off c hc).1 (hΦin_off c hc).2 hB
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨a, ha, hse⟩ := hA
        obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp ha
        have hlc := (hΦin_st k hk).1
        have hlq1 := (hΦ_st q hq).1
        have hlq2 := (hΦ_st q hq).2
        have hmem_n : nds_in[k]'(by omega) ∈ nds := by
          rcases (M.toMap.sameEdge_iff hM.1).mp hse with h | h | h | h
          · exact Option.some.inj (hlc.symm.trans ((congrArg M.lab h).trans hlq1)) ▸ List.getElem_mem _
          · exact Option.some.inj (hlc.symm.trans ((congrArg M.lab h).trans hlq2)) ▸ List.getElem_mem _
          · exact Option.some.inj (hlc.symm.trans ((congrArg M.lab h).trans ((hM.2.1 _).2.trans hlq1))) ▸ List.getElem_mem _
          · rw [hM.1.t0_t2] at h
            exact Option.some.inj (hlc.symm.trans ((congrArg M.lab h).trans ((hM.2.1 _).2.trans hlq2))) ▸ List.getElem_mem _
        exact hdisj_nds _ (List.getElem_mem _) hmem_n
    -- First edge `Φ_in[0]` sits at vertex `bdry[pos1']`, where `e_{pos1' - 1}` and `e_{pos1'}` are `t1`-adjacent on `Δ`:
    have h0_in : InDisk (Φ_in[0]'hΦin_pos) := by
      let r_prev := M.faceStep^[pos1' - 1] b
      let r_next := M.faceStep^[pos1'] b
      have hp_mem : r_prev ∈ Δ := by
        rw [hΔ_eq]; apply List.mem_append_left; simp only [segB, List.mem_ofFn]
        exact ⟨⟨pos1' - 1 - pos1, by omega⟩, by dsimp only [r_prev]; congr 1; omega⟩
      have hn_mem : r_next ∈ Δ := by
        rw [hΔ_eq]; apply List.mem_append_left; simp only [segB, List.mem_ofFn]
        exact ⟨⟨pos1' - pos1, by omega⟩, by dsimp only [r_next]; congr 1; omega⟩
      have ht1 : M.t1 r_next = M.t0 r_prev := by
        have hstep : M.faceStep r_prev = r_next := by
          dsimp only [r_prev, r_next]
          rw [← Function.iterate_succ_apply' M.faceStep (pos1' - 1) b, show (pos1' - 1).succ = pos1' by omega]
        rw [← hstep]; unfold Map.faceStep; rw [hM.1.t1_t1]
      have hsv : M.SameVertex (Φ_in[0]'hΦin_pos) r_next :=
        hM.2.2 _ _ (bdry[pos1']'(by omega))
          ((hΦin_st 0 hΦin_pos).1.trans (congrArg some h0'))
          (hb_step pos1' (by omega)).1
      have hss := cc_sameFaceSide_off_two_t1_adj_cycle_edges hM.1 hχ hΔ_cyc hp_mem hn_mem ht1 hsv
        (hnot_on_Δ_in _ (List.getElem_mem hΦin_pos))
      have ht2_in : InDisk (M.t2 r_next) := (hbdry_cls pos1' (by omega)).mpr ⟨by omega, by omega⟩
      exact fun h => ht2_in (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hss) h)
    -- Step along `Φ_in[k]` by induction on `k` (all interior vertices `nds_in[k+1]` are off `vΔ`!):
    have hall_k : ∀ k (hk : k < Φ_in.length), InDisk (Φ_in[k]'hk) := by
      intro k
      induction k with
      | zero => intro _; exact h0_in
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.lt_of_succ_lt hk)
        have hv_off : nds_in[k + 1]'(by omega) ∉ vΔ := by
          intro hmem
          dsimp only [vΔ] at hmem
          rw [List.mem_append] at hmem
          rcases hmem with h1 | h2
          · simp only [List.mem_ofFn] at h1
            obtain ⟨j, hj⟩ := h1
            rcases hoff' _ (List.getElem_mem _) (hj ▸ List.getElem_mem _) with he | he
            · rw [← h0'] at he
              have := (hndsin_nd.getElem_inj_iff).mp he; omega
            · rw [← hlast'] at he
              have := (hndsin_nd.getElem_inj_iff).mp he; omega
          · simp only [List.mem_ofFn] at h2
            obtain ⟨j, hj⟩ := h2
            exact hdisj_nds _ (List.getElem_mem _) (hj ▸ List.getElem_mem _)
        have hconn : M.SameFaceSide Δ (Φ_in[k + 1]'hk) (M.t0 (Φ_in[k]'(Nat.lt_of_succ_lt hk))) := by
          refine cc_node_sameSide_off_bdry hM (fun q => ⟨⟨by omega, (hΔ_labs q.1 q.2).1⟩,
            ⟨by rw [hvΔ_len]; exact Nat.mod_lt _ (by omega), (hΔ_labs q.1 q.2).2⟩⟩) _ _ _
            (hΦin_st (k + 1) hk).1 (hΦin_st k (Nat.lt_of_succ_lt hk)).2 hv_off
        have ht0_s : M.SameFaceSide Δ (M.t0 (Φ_in[k]'(Nat.lt_of_succ_lt hk))) (Φ_in[k]'(Nat.lt_of_succ_lt hk)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.1.t0_t0 _).symm))
        exact fun h => hprev (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ht0_s)
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hconn) h))
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hc_in := hall_k k hk
    have hc_not := hnot_on_Δ_in _ hc
    have ht2_s : M.SameFaceSide Δ (Φ_in[k]'hk) (M.t2 (Φ_in[k]'hk)) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hc_not⟩)
    exact ⟨hc_in, fun h => hc_in (Relation.EqvGen.trans _ _ _ ht2_s h)⟩
  -- Property 6: Exit walk to top boundary gives `¬ InDisk z_start`
  have hexit_outer : ∀ {z_start z_exit : Fin M.F},
      Relation.ReflTransGen
        (fun x y => M.fStep x y ∨
          (y = M.t2 x ∧ ¬ M.SameFace b x ∧ ¬ M.SameFace b (M.t2 x) ∧ ¬ M.OnCycle Φ_arc x))
        z_start z_exit →
      (∃ (j : ℕ) (hj : j < bdry.length), ¬ (pos1 ≤ j ∧ j < pos2) ∧ M.SameEdge z_exit (M.faceStep^[j] b)) →
      ¬ InDisk z_start := by
    intro z_start z_exit hwalk ⟨j, hj, hnot_mid, hse⟩
    have hss_gen : ∀ {a b' : Fin M.F},
        Relation.ReflTransGen
          (fun x y => M.fStep x y ∨
            (y = M.t2 x ∧ ¬ M.SameFace b x ∧ ¬ M.SameFace b (M.t2 x) ∧ ¬ M.OnCycle Φ_arc x))
          a b' → M.SameFaceSide Δ a b' := by
      intro a b' hw
      induction hw with
      | refl => exact Relation.EqvGen.refl _
      | tail _ hstep ih =>
        refine Relation.EqvGen.trans _ _ _ ih ?_
        rcases hstep with hfs | ⟨rfl, hnb1, hnb2, hnoΦ⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hfs)
        · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => by
            rw [hon_Δ] at hon
            rcases hon with hB | hA
            · exact hnot_segB_of_off _ hnb1 hnb2 hB
            · exact hnoΦ hA⟩)
    have hss_walk : M.SameFaceSide Δ z_start z_exit := hss_gen hwalk
    have hz_out : M.SameFaceSide Δ z_exit b := by
      have he_out : M.SameFaceSide Δ (M.faceStep^[j] b) b :=
        (Map.sameFace_iff_eqvGen.mp (M.toMap.sameFace_faceStep_iterate b j).symm).mono fun _ _ f => Or.inl f
      have ht2_out : M.SameFaceSide Δ (M.t2 (M.faceStep^[j] b)) b := by
        have h := (hbdry_cls j hj).not.mpr hnot_mid
        exact not_not.mp h
      rcases (M.toMap.sameEdge_iff hM.1).mp hse.symm with rfl | rfl | rfl | rfl
      · exact he_out
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.1.t0_t0 _).symm))) he_out
      · exact ht2_out
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl (hM.1.t0_t0 (M.t2 (M.faceStep^[j] b))).symm))) ht2_out
    exact fun h => h (Relation.EqvGen.trans _ _ _ hss_walk hz_out)
  exact ⟨hΔ_cyc, hnot_b, hfStep, hbdry_cls, ht2_int, hnested, hexit_outer⟩

end SimpleFaceAndDivCycle

/-! ## 2. Split rectangles `ccMRecX`, `ccMRecY` and cycle-arc dividing cycles -/

section SplitRects

/-- The X-side split rectangle `NodeMap` cut from `ctx.rim.M_rim` along `ctx.Γ_RecX`. -/
@[expose] public noncomputable def ccMRecX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) : NodeMap :=
  ctx.rim.M_rim.splitSide ctx.rim.hMr_val ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X

/-- The simple boundary face flag of `ccMRecX ctx`. -/
@[expose] public noncomputable def ccBX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) : Fin (ccMRecX ctx).F :=
  ctx.rim.M_rim.toMap.splitBdryFlag ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X

/-- The Y-side split rectangle `NodeMap` cut from `ctx.rim.M_rim` along `ctx.Γ_RecY`. -/
@[expose] public noncomputable def ccMRecY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) : NodeMap :=
  ctx.rim.M_rim.splitSide ctx.rim.hMr_val ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y

/-- The simple boundary face flag of `ccMRecY ctx`. -/
@[expose] public noncomputable def ccBY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) : Fin (ccMRecY ctx).F :=
  ctx.rim.M_rim.toMap.splitBdryFlag ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y

/-- `faceLabs` of the boundary face of `M.splitSide` matches `C.map M.lab`. -/
private lemma cc_splitSide_bdry_faceLabs {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (side : Fin M.F) :
    (M.splitSide hM hχ C hC side).faceLabs (M.toMap.splitBdryFlag hM.1 hχ C hC side) =
      C.map M.lab := by
  have hfl : (M.toMap.splitSide hM.1 hχ C hC side).faceLength (M.toMap.splitBdryFlag hM.1 hχ C hC side) = C.length :=
    Map.splitSide_bdryFace_length hM.1 hχ hC
  apply List.ext_getElem (by
    simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn]
    exact hfl)
  intro k hk1 _
  have hk : k < C.length := by
    simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at hk1
    exact hfl ▸ hk1
  simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
  change M.lab (M.toMap.splitOut hM.1 hχ C hC side
    ((M.toMap.splitSide hM.1 hχ C hC side).faceStep^[k] (M.toMap.splitBdryFlag hM.1 hχ C hC side))) = M.lab (C[k]'hk)
  rw [Map.splitSide_bdryFace_iterate]
  have hmod : (⟨k % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨k, hk⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hk)
  rw [hmod]
  have hsv : M.toMap.SameVertex (C[k]'hk) (M.toMap.t2 (normCycleFlag M.toMap C side ⟨k, hk⟩)) := by
    have h1 : M.toMap.SameVertex (C[k]'hk) (normCycleFlag M.toMap C side ⟨k, hk⟩) := by
      unfold normCycleFlag; split_ifs
      · exact M.toMap.sameVertex_refl _
      · exact M.toMap.sameVertex_t2 _
    exact h1.trans (M.toMap.sameVertex_t2 _)
  exact (hM.lab_eq_of_sameVertex hsv).symm

/-- In a split rectangle `M.splitSide ...`, an `ExitReach` walk in `M` starting at `x` (in
`onChosenSide`) and ending at `z_exit` (in `onChosenSide`) lifts to a `ReflTransGen` walk in
`M.splitSide` avoiding `b` and `Φ_arc`. -/
private lemma cc_exitReach_lift_splitSide {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {side : Fin M.F}
    {Γ15 : List (Fin M.F)} {Φ_arc : List (Fin (M.splitSide hM hχ C hC side).F)}
    (hΦ_sub : ∀ c ∈ Φ_arc, M.OnCycle Γ15 (M.toMap.splitOut hM.1 hχ C hC side c))
    {x z_exit : Fin M.F}
    (hx_in : onChosenSide M.toMap C side x)
    (hER : ExitReach M.toMap C side Γ15 x z_exit) :
    let S := M.splitSide hM hχ C hC side
    let b := M.toMap.splitBdryFlag hM.1 hχ C hC side
    ∃ hz_mem : onChosenSide M.toMap C side z_exit ∨ M.OnCycle C z_exit,
      Relation.ReflTransGen
        (fun u v => S.fStep u v ∨
          (v = S.t2 u ∧ ¬ S.SameFace b u ∧ ¬ S.SameFace b (S.t2 u) ∧ ¬ S.OnCycle Φ_arc u))
        (M.toMap.splitIn hM.1 hχ C hC side x (Or.inl hx_in))
        (M.toMap.splitIn hM.1 hχ C hC side z_exit hz_mem) := by
  intro S b
  have hS_cl : S.IsClosed := Map.splitSide_isClosed hM.1 hχ hC
  let Rstep : Fin S.F → Fin S.F → Prop := fun u v => S.fStep u v ∨
    (v = S.t2 u ∧ ¬ S.SameFace b u ∧ ¬ S.SameFace b (S.t2 u) ∧ ¬ S.OnCycle Φ_arc u)
  have hsf_lift : ∀ {u v : Fin M.F} (hu : onChosenSide M.toMap C side u)
      (hv : onChosenSide M.toMap C side v), M.SameFace u v →
      Relation.ReflTransGen Rstep
        (M.toMap.splitIn hM.1 hχ C hC side u (Or.inl hu))
        (M.toMap.splitIn hM.1 hχ C hC side v (Or.inl hv)) := by
    intro u v hu hv huv
    have hsfS : S.SameFace
        (M.toMap.splitIn hM.1 hχ C hC side u (Or.inl hu))
        (M.toMap.splitIn hM.1 hχ C hC side v (Or.inl hv)) :=
      (Map.splitSide_sameFace_inSide hM.1 hχ hC (by rw [Map.splitOut_splitIn]; exact hu)).mpr
        (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact huv)
    have hsym : ∀ {p q : Fin S.F}, Relation.ReflTransGen Rstep p q → Relation.ReflTransGen Rstep q p := by
      intro p q hwalk
      induction hwalk with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hr ih2 =>
        refine Relation.ReflTransGen.head ?_ ih2
        rcases hr with (rfl | rfl) | ⟨rfl, h1, h2, h3⟩
        · exact Or.inl (Or.inl (hS_cl.t0_t0 _).symm)
        · exact Or.inl (Or.inr (hS_cl.t1_t1 _).symm)
        · exact Or.inr ⟨(hS_cl.t2_t2 _).symm, h2,
            by rw [hS_cl.t2_t2]; exact h1,
            fun ⟨c, hc, hse⟩ => h3 ⟨c, hc, hse.trans (S.toMap.sameEdge_t2 _).symm⟩⟩
    have hgo : ∀ {p q : Fin S.F}, Relation.EqvGen S.fStep p q → Relation.ReflTransGen Rstep p q := by
      intro p q he
      induction he with
      | refl _ => exact Relation.ReflTransGen.refl
      | rel _ _ h => exact Relation.ReflTransGen.single (Or.inl h)
      | symm _ _ _ ih => exact hsym ih
      | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
    exact hgo (Map.sameFace_iff_eqvGen.mp hsfS)
  have hgo : ∀ {a c : Fin M.F}, ExitReach M.toMap C side Γ15 a c →
      ∃ (ha : onChosenSide M.toMap C side a) (hc : onChosenSide M.toMap C side c),
        Relation.ReflTransGen Rstep
          (M.toMap.splitIn hM.1 hχ C hC side a (Or.inl ha))
          (M.toMap.splitIn hM.1 hχ C hC side c (Or.inl hc)) := by
    intro a c h
    induction h with
    | refl a ha _ => exact ⟨ha, ha, Relation.ReflTransGen.refl⟩
    | face a b' c ha _ hab _ _ ih =>
      obtain ⟨hb', hc, hwalk⟩ := ih
      exact ⟨ha, hc, (hsf_lift ha hb' hab).trans hwalk⟩
    | cross a c ha hnot15 hnotC _ ih =>
      obtain ⟨ht2, hc, hwalk⟩ := ih
      refine ⟨ha, hc, Relation.ReflTransGen.head ?_ hwalk⟩
      right
      let a' := M.toMap.splitIn hM.1 hχ C hC side a (Or.inl ha)
      let b' := M.toMap.splitIn hM.1 hχ C hC side (M.t2 a) (Or.inl ht2)
      have hb'_eq : b' = S.t2 a' := by
        apply Map.splitOut_injective hM.1 hχ hC
        change M.toMap.splitOut hM.1 hχ C hC side b' =
          M.toMap.splitOut hM.1 hχ C hC side ((M.toMap.splitSide hM.1 hχ C hC side).t2 a')
        rw [Map.splitSide_t2_out, Map.splitOut_splitIn, Map.splitOut_splitIn]
      refine ⟨hb'_eq, ?_, ?_, ?_⟩
      · intro hsf; have := (Map.splitSide_bdryFace_iff hM.1 hχ hC a').mp hsf
        rw [Map.splitOut_splitIn] at this; exact this ha
      · intro hsf; rw [← hb'_eq] at hsf; have := (Map.splitSide_bdryFace_iff hM.1 hχ hC b').mp hsf
        rw [Map.splitOut_splitIn] at this; exact this ht2
      · rintro ⟨f, hf, hse⟩
        have hse_M : M.SameEdge (M.toMap.splitOut hM.1 hχ C hC side f) a := by
          have h1 : M.SameEdge (M.toMap.splitOut hM.1 hχ C hC side f) (M.toMap.splitOut hM.1 hχ C hC side a') := by
            rcases (S.toMap.sameEdge_iff hS_cl).mp hse with h | h | h | h
            · exact h ▸ M.toMap.sameEdge_refl _
            · dsimp only [a']; rw [h]
              rw [show M.toMap.splitOut hM.1 hχ C hC side (S.t0 f) = M.t0 (M.toMap.splitOut hM.1 hχ C hC side f)
                from Map.splitSide_t0_out hM.1 hχ hC f]
              exact M.toMap.sameEdge_t0 _
            · dsimp only [a']; rw [h]
              rw [show M.toMap.splitOut hM.1 hχ C hC side (S.t2 f) = M.t2 (M.toMap.splitOut hM.1 hχ C hC side f)
                from Map.splitSide_t2_out hM.1 hχ hC f]
              exact M.toMap.sameEdge_t2 _
            · dsimp only [a']; rw [h]
              rw [show M.toMap.splitOut hM.1 hχ C hC side (S.t0 (S.t2 f)) = M.t0 (M.toMap.splitOut hM.1 hχ C hC side (S.t2 f))
                from Map.splitSide_t0_out hM.1 hχ hC (S.t2 f),
                show M.toMap.splitOut hM.1 hχ C hC side (S.t2 f) = M.t2 (M.toMap.splitOut hM.1 hχ C hC side f)
                from Map.splitSide_t2_out hM.1 hχ hC f]
              exact (M.toMap.sameEdge_t2 _).trans (M.toMap.sameEdge_t0 _)
          rwa [Map.splitOut_splitIn] at h1
        obtain ⟨g, hg, hseg⟩ := hΦ_sub f hf
        exact hnot15 ⟨g, hg, hseg.trans hse_M⟩
  obtain ⟨_, hc, hwalk⟩ := hgo hER
  exact ⟨Or.inl hc, hwalk⟩

end SplitRects

/-! ## 3. Cycle-arc dividing data `RecDivDataX` and `RecDivDataY` -/

section RecDivDataSection

/-- Bundled dividing-cycle data for all 16 cycles inside `ccMRecX ctx`. -/
public structure RecDivDataX {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) where
  uL : Fin 16 → ℕ
  uR : Fin 16 → ℕ
  tLX : Fin 16 → ℕ
  tRX : Fin 16 → ℕ
  htLX_spec : ∀ m : Fin 16,
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    D.cLo r ⟨colCutL.1, by omega⟩ ≤ tLX m ∧ tLX m ≤ D.cHi r ⟨colCutL.1, by omega⟩ ∧
    (∃ ht : tLX m < ov.length, ov[tLX m]'ht = uL m ∧ R.map.IsNode (uL m)) ∧
    ∀ t (ht : t < ov.length),
      D.cLo r ⟨colCutL.1, by omega⟩ ≤ t → t ≤ D.cHi r ⟨colCutL.1, by omega⟩ →
      R.map.IsNode (ov[t]'ht) → t ≤ tLX m
  htRX_spec : ∀ m : Fin 16,
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    D.cLo r ⟨colCutR.1, by omega⟩ ≤ tRX m ∧ tRX m ≤ D.cHi r ⟨colCutR.1, by omega⟩ ∧
    (∃ ht : tRX m < ov.length, ov[tRX m]'ht = uR m ∧ R.map.IsNode (uR m)) ∧
    ∀ t (ht : t < ov.length),
      D.cLo r ⟨colCutR.1, by omega⟩ ≤ t → t ≤ D.cHi r ⟨colCutR.1, by omega⟩ →
      R.map.IsNode (ov[t]'ht) → tRX m ≤ t
  huL_mem : ∀ m : Fin 16, uL m ∈ ctx.inXL
  huR_mem : ∀ m : Fin 16, uR m ∈ ctx.inXR
  huL_ord : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ctx.inXL.idxOf (uL m₂) < ctx.inXL.idxOf (uL m₁)
  huR_ord : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ctx.inXR.idxOf (uR m₂) < ctx.inXR.idxOf (uR m₁)
  AX : Fin 16 → Path
  hAX_path : ∀ m : Fin 16, (AX m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hAX_ends : ∀ m : Fin 16, (AX m).first = uL m ∧ (AX m).last = uR m
  hAX_verts_eq : ∀ m : Fin 16,
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    ∃ (htLR : tLX m < tRX m) (htR_lt : tRX m < ov.length),
      (AX m).verts = List.ofFn (fun d : Fin (tRX m - tLX m + 1) => ov[tLX m + d.1]'(by omega))
  hAX_verts_C : ∀ m : Fin 16, ∀ v ∈ (AX m).verts, v ∈ (C ⟨m.1 + 1, by omega⟩).verts
  hAX_edges_C : ∀ m : Fin 16, ∀ e ∈ (AX m).edges, e ∈ (C ⟨m.1 + 1, by omega⟩).edges
  hAX_edges_inRec : ∀ m : Fin 16, ∀ e (he : e < S.graph.m), e ∈ (AX m).edges →
    inRecX ctx (Rendition.cellOfEdge hR he)
  Φ_AX_T : Fin 16 → List (Fin T.map.F)
  nds_AX : Fin 16 → List ℕ
  Φ_AX : Fin 16 → List (Fin (ccMRecX ctx).F)
  hΦ_pos : ∀ m : Fin 16, 0 < (Φ_AX m).length
  hΦ_len_eq : ∀ m : Fin 16, (Φ_AX m).length = (Φ_AX_T m).length
  hnds_len : ∀ m : Fin 16, (nds_AX m).length = (Φ_AX m).length + 1
  hnds_nd : ∀ m : Fin 16, (nds_AX m).Nodup
  hnds_sub : ∀ m : Fin 16, (nds_AX m).Sublist (AX m).verts
  hnds_ends : ∀ m : Fin 16, (nds_AX m).head? = some (uL m) ∧ (nds_AX m).getLast? = some (uR m)
  hnds_iff : ∀ m : Fin 16, ∀ v, v ∈ nds_AX m ↔ v ∈ (AX m).verts ∧ R.map.IsNode v
  hΦ_out : ∀ m : Fin 16, ∀ (k : ℕ) (hk : k < (Φ_AX m).length) (hkT : k < (Φ_AX_T m).length),
    ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
      ((Φ_AX m)[k]'hk) = ctx.rim.embR ((Φ_AX_T m)[k]'hkT)
  hΦ_st : ∀ m : Fin 16, ∀ (k : ℕ) (hk : k < (Φ_AX m).length) (hk1 : k < (nds_AX m).length)
      (hk2 : k + 1 < (nds_AX m).length),
    (ccMRecX ctx).lab ((Φ_AX m)[k]'hk) = some ((nds_AX m)[k]'hk1) ∧
    (ccMRecX ctx).lab ((ccMRecX ctx).t0 ((Φ_AX m)[k]'hk)) = some ((nds_AX m)[k + 1]'hk2)
  hΦ_cell : ∀ m : Fin 16, ∀ (k : ℕ) (hk : k < (Φ_AX_T m).length) (hk1 : k < (nds_AX m).length)
      (hk2 : k + 1 < (nds_AX m).length),
    ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
      inRecX ctx i ∧
      (∃ (ka : ℕ) (hka_e : ka < (AX m).edges.length) (hka_v : ka < (AX m).verts.length),
        (AX m).verts[ka]'hka_v = (nds_AX m)[k]'hk1 ∧ (AX m).edges[ka]'hka_e ∈ R.cells[i].edges) ∧
      (nds_AX m)[k]'hk1 ∈ R.cells[i].ports ∧
      (nds_AX m)[k + 1]'hk2 ∈ R.cells[i].ports ∧
      (Φ_AX_T m)[k]'hk = (T.cellData i hi).chord ((nds_AX m)[k]'hk1) ((nds_AX m)[k + 1]'hk2)
  hΦ_off_b : ∀ m : Fin 16, ∀ c ∈ Φ_AX m,
    ¬ (ccMRecX ctx).SameFace (ccBX ctx) c ∧ ¬ (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 c)
  InDiskX : Fin 16 → Fin (ccMRecX ctx).F → Prop
  hInDisk_not_b : ∀ m : Fin 16, ¬ InDiskX m (ccBX ctx)
  hInDisk_fStep : ∀ m : Fin 16, ∀ z w, (ccMRecX ctx).fStep z w → (InDiskX m z ↔ InDiskX m w)
  hInDisk_bdry : ∀ m : Fin 16, ∀ (j : ℕ)
    (hj : j < ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse).length),
    InDiskX m ((ccMRecX ctx).t2 ((ccMRecX ctx).faceStep^[j] (ccBX ctx))) ↔
      1 + ctx.inXL.idxOf (uL m) ≤ j ∧
      j < 3 + ctx.inXL.length + ctx.inG0X.length + (ctx.inXR.length - 1 - ctx.inXR.idxOf (uR m))
  hInDisk_t2_int : ∀ m : Fin 16, ∀ z,
    ¬ (ccMRecX ctx).SameFace (ccBX ctx) z →
    ¬ (ccMRecX ctx).SameFace (ccBX ctx) ((ccMRecX ctx).t2 z) →
    ¬ (ccMRecX ctx).OnCycle (Φ_AX m) z →
    (InDiskX m ((ccMRecX ctx).t2 z) ↔ InDiskX m z)
  hInDisk_nested : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ∀ c ∈ Φ_AX m₁,
    InDiskX m₂ c ∧ InDiskX m₂ ((ccMRecX ctx).t2 c)
  hInDisk_exit14 : ∀ (i : Fin R.cells.length) (hi : inRecX ctx i),
    T.onOuterSide (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩))
      (T.shrunkFace arcChoice i) →
    ¬ InDiskX ⟨14, by decide⟩
      (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
        (ctx.rim.embR (T.shrunkFace arcChoice i)) (Or.inl hi.2))

/-- Bundled dividing-cycle data for all 16 cycles inside `ccMRecY ctx` (oriented `vR m → vL m` to
match both `ccBY ctx` and `Γ_base m`). -/
public structure RecDivDataY {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) where
  vL : Fin 16 → ℕ
  vR : Fin 16 → ℕ
  tLY : Fin 16 → ℕ
  tRY : Fin 16 → ℕ
  htLY_spec : ∀ m : Fin 16,
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    D.cLo r ⟨w + colCutL.1, by omega⟩ ≤ tLY m ∧ tLY m ≤ D.cHi r ⟨w + colCutL.1, by omega⟩ ∧
    (∃ ht : tLY m < ov.length, ov[tLY m]'ht = vL m ∧ R.map.IsNode (vL m)) ∧
    ∀ t (ht : t < ov.length),
      D.cLo r ⟨w + colCutL.1, by omega⟩ ≤ t → t ≤ D.cHi r ⟨w + colCutL.1, by omega⟩ →
      R.map.IsNode (ov[t]'ht) → t ≤ tLY m
  htRY_spec : ∀ m : Fin 16,
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    D.cLo r ⟨w + colCutR.1, by omega⟩ ≤ tRY m ∧ tRY m ≤ D.cHi r ⟨w + colCutR.1, by omega⟩ ∧
    (∃ ht : tRY m < ov.length, ov[tRY m]'ht = vR m ∧ R.map.IsNode (vR m)) ∧
    ∀ t (ht : t < ov.length),
      D.cLo r ⟨w + colCutR.1, by omega⟩ ≤ t → t ≤ D.cHi r ⟨w + colCutR.1, by omega⟩ →
      R.map.IsNode (ov[t]'ht) → tRY m ≤ t
  hvL_mem : ∀ m : Fin 16, vL m ∈ ctx.inYL
  hvR_mem : ∀ m : Fin 16, vR m ∈ ctx.inYR
  hvL_ord : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ctx.inYL.idxOf (vL m₂) < ctx.inYL.idxOf (vL m₁)
  hvR_ord : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ctx.inYR.idxOf (vR m₂) < ctx.inYR.idxOf (vR m₁)
  /-- `AY_rev m` is `(AY m).reverse`, running from `vR m` to `vL m`. -/
  AY_rev : Fin 16 → Path
  hAY_path : ∀ m : Fin 16, (AY_rev m).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hAY_ends : ∀ m : Fin 16, (AY_rev m).first = vR m ∧ (AY_rev m).last = vL m
  hAY_verts_eq : ∀ m : Fin 16,
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    ∃ (htLR : tLY m < tRY m) (htR_lt : tRY m < ov.length),
      (AY_rev m).verts = (List.ofFn (fun d : Fin (tRY m - tLY m + 1) => ov[tLY m + d.1]'(by omega))).reverse
  hAY_verts_C : ∀ m : Fin 16, ∀ v ∈ (AY_rev m).verts, v ∈ (C ⟨m.1 + 1, by omega⟩).verts
  hAY_edges_C : ∀ m : Fin 16, ∀ e ∈ (AY_rev m).edges, e ∈ (C ⟨m.1 + 1, by omega⟩).edges
  hAY_edges_inRec : ∀ m : Fin 16, ∀ e (he : e < S.graph.m), e ∈ (AY_rev m).edges →
    inRecY ctx (Rendition.cellOfEdge hR he)
  Φ_AY_T : Fin 16 → List (Fin T.map.F)
  nds_AY : Fin 16 → List ℕ
  Φ_AY : Fin 16 → List (Fin (ccMRecY ctx).F)
  hΦ_pos : ∀ m : Fin 16, 0 < (Φ_AY m).length
  hΦ_len_eq : ∀ m : Fin 16, (Φ_AY m).length = (Φ_AY_T m).length
  hnds_len : ∀ m : Fin 16, (nds_AY m).length = (Φ_AY m).length + 1
  hnds_nd : ∀ m : Fin 16, (nds_AY m).Nodup
  hnds_sub : ∀ m : Fin 16, (nds_AY m).Sublist (AY_rev m).verts
  hnds_ends : ∀ m : Fin 16, (nds_AY m).head? = some (vR m) ∧ (nds_AY m).getLast? = some (vL m)
  hnds_iff : ∀ m : Fin 16, ∀ v, v ∈ nds_AY m ↔ v ∈ (AY_rev m).verts ∧ R.map.IsNode v
  hΦ_out : ∀ m : Fin 16, ∀ (k : ℕ) (hk : k < (Φ_AY m).length) (hkT : k < (Φ_AY_T m).length),
    ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
      ((Φ_AY m)[k]'hk) = ctx.rim.embR ((Φ_AY_T m)[k]'hkT)
  hΦ_st : ∀ m : Fin 16, ∀ (k : ℕ) (hk : k < (Φ_AY m).length) (hk1 : k < (nds_AY m).length)
      (hk2 : k + 1 < (nds_AY m).length),
    (ccMRecY ctx).lab ((Φ_AY m)[k]'hk) = some ((nds_AY m)[k]'hk1) ∧
    (ccMRecY ctx).lab ((ccMRecY ctx).t0 ((Φ_AY m)[k]'hk)) = some ((nds_AY m)[k + 1]'hk2)
  hΦ_cell : ∀ m : Fin 16, ∀ (k : ℕ) (hk : k < (Φ_AY_T m).length) (hk1 : k < (nds_AY m).length)
      (hk2 : k + 1 < (nds_AY m).length),
    ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
      inRecY ctx i ∧
      (∃ (ka : ℕ) (hka_e : ka < (AY_rev m).edges.length) (hka_v : ka < (AY_rev m).verts.length),
        (AY_rev m).verts[ka]'hka_v = (nds_AY m)[k]'hk1 ∧ (AY_rev m).edges[ka]'hka_e ∈ R.cells[i].edges) ∧
      (nds_AY m)[k]'hk1 ∈ R.cells[i].ports ∧
      (nds_AY m)[k + 1]'hk2 ∈ R.cells[i].ports ∧
      (Φ_AY_T m)[k]'hk = (T.cellData i hi).chord ((nds_AY m)[k]'hk1) ((nds_AY m)[k + 1]'hk2)
  hΦ_off_b : ∀ m : Fin 16, ∀ c ∈ Φ_AY m,
    ¬ (ccMRecY ctx).SameFace (ccBY ctx) c ∧ ¬ (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 c)
  InDiskY : Fin 16 → Fin (ccMRecY ctx).F → Prop
  hInDisk_not_b : ∀ m : Fin 16, ¬ InDiskY m (ccBY ctx)
  hInDisk_fStep : ∀ m : Fin 16, ∀ z w, (ccMRecY ctx).fStep z w → (InDiskY m z ↔ InDiskY m w)
  hInDisk_bdry : ∀ m : Fin 16, ∀ (j : ℕ)
    (hj : j < ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse).length),
    InDiskY m ((ccMRecY ctx).t2 ((ccMRecY ctx).faceStep^[j] (ccBY ctx))) ↔
      1 + ctx.inYR.idxOf (vR m) ≤ j ∧
      j < 3 + ctx.inYR.length + ctx.inG0Y.length + (ctx.inYL.length - 1 - ctx.inYL.idxOf (vL m))
  hInDisk_t2_int : ∀ m : Fin 16, ∀ z,
    ¬ (ccMRecY ctx).SameFace (ccBY ctx) z →
    ¬ (ccMRecY ctx).SameFace (ccBY ctx) ((ccMRecY ctx).t2 z) →
    ¬ (ccMRecY ctx).OnCycle (Φ_AY m) z →
    (InDiskY m ((ccMRecY ctx).t2 z) ↔ InDiskY m z)
  hInDisk_nested : ∀ m₁ m₂ : Fin 16, m₁ < m₂ → ∀ c ∈ Φ_AY m₁,
    InDiskY m₂ c ∧ InDiskY m₂ ((ccMRecY ctx).t2 c)
  hInDisk_exit14 : ∀ (i : Fin R.cells.length) (hi : inRecY ctx i),
    T.onOuterSide (T.fullTrace hR (hN.grounded ⟨15, by omega⟩) (hN.avoids_center ⟨15, by omega⟩))
      (T.shrunkFace arcChoice i) →
    ¬ InDiskY ⟨14, by decide⟩
      (ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
        (ctx.rim.embR (T.shrunkFace arcChoice i)) (Or.inl hi.2))

/-- Internal per-cycle trace bundle avoiding deeply nested existential projections. -/
private structure RingArcPkg {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR)
    (M_R : NodeMap) (b : Fin M_R.F) (bdry : List ℕ)
    (splitOutFn : Fin M_R.F → Fin ctx.rim.M_rim.F)
    (inRec : Fin R.cells.length → Prop) (r : Fin s) (uStart uEnd : ℕ) (vertsList : List ℕ) where
  A : Path
  Φ_T : List (Fin T.map.F)
  nds : List ℕ
  Φ : List (Fin M_R.F)
  hΦ_pos : 0 < Φ.length
  hΦ_len : Φ.length = Φ_T.length
  hnds_len : nds.length = Φ.length + 1
  hA_path : A.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m}
  hA_ends : A.first = uStart ∧ A.last = uEnd
  hA_verts_eq : A.verts = vertsList
  hA_verts_C : ∀ v ∈ A.verts, v ∈ (C r).verts
  hA_edges_C : ∀ e ∈ A.edges, e ∈ (C r).edges
  hA_edges_inRec : ∀ e (he : e < S.graph.m), e ∈ A.edges → inRec (Rendition.cellOfEdge hR he)
  hnds_nd : nds.Nodup
  hnds_sub : nds.Sublist A.verts
  hnds_ends : nds.head? = some uStart ∧ nds.getLast? = some uEnd
  hnds_iff : ∀ v, v ∈ nds ↔ v ∈ A.verts ∧ R.map.IsNode v
  hnds_off : ∀ v ∈ nds, v ∈ bdry → v = uStart ∨ v = uEnd
  hΦ_out : ∀ k (hk : k < Φ.length) (hkT : k < Φ_T.length), splitOutFn (Φ[k]'hk) = ctx.rim.embR (Φ_T[k]'hkT)
  hΦ_st : ∀ k (hk : k < Φ.length) (hk1 : k < nds.length) (hk2 : k + 1 < nds.length),
    M_R.lab (Φ[k]'hk) = some (nds[k]'hk1) ∧ M_R.lab (M_R.t0 (Φ[k]'hk)) = some (nds[k + 1]'hk2)
  hΦ_cell : ∀ k (hk : k < Φ_T.length) (hk1 : k < nds.length) (hk2 : k + 1 < nds.length),
    ∃ (i : Fin R.cells.length) (hi : i.1 ≠ R.center),
      inRec i ∧
      (∃ (ka : ℕ) (hka_e : ka < A.edges.length) (hka_v : ka < A.verts.length),
        A.verts[ka]'hka_v = nds[k]'hk1 ∧ A.edges[ka]'hka_e ∈ R.cells[i].edges) ∧
      nds[k]'hk1 ∈ R.cells[i].ports ∧ nds[k + 1]'hk2 ∈ R.cells[i].ports ∧
      Φ_T[k]'hk = (T.cellData i hi).chord (nds[k]'hk1) (nds[k + 1]'hk2)
  hΦ_off_b : ∀ c ∈ Φ, ¬ M_R.SameFace b c ∧ ¬ M_R.SameFace b (M_R.t2 c)
  hΦ_on_Γ : ∀ c ∈ Φ, ctx.rim.M_rim.OnCycle
    ((T.fullTrace hR (hN.grounded r) (hN.avoids_center r)).map ctx.rim.embR) (splitOutFn c)

/-- Extract `bdryX.Nodup` and `bdryY.Nodup` directly from `ctx.hΓX_cycle` / `ctx.hΓY_cycle`. -/
public lemma cc_bdryXY_nodup {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w}
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) :
    ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse).Nodup ∧
    ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse).Nodup := by
  have hfrom : ∀ {Γ : List (Fin ctx.rim.M_rim.F)} {bdry : List ℕ},
      ctx.rim.M_rim.IsCycle Γ → Γ.map ctx.rim.M_rim.lab = bdry.map some → bdry.Nodup := by
    intro Γ bdry hcyc hmap
    have hlen : Γ.length = bdry.length := by
      have := congrArg List.length hmap; simpa using this
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hli : ctx.rim.M_rim.lab (Γ[i]'(hlen.symm ▸ hi)) = some (bdry[i]'hi) := by
      have := congrArg (fun l => l[i]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem (hlen.symm ▸ hi),
        List.getElem?_eq_getElem hi, Option.map_some] at this
      exact Option.some.inj this
    have hlj : ctx.rim.M_rim.lab (Γ[j]'(hlen.symm ▸ hj)) = some (bdry[j]'hj) := by
      have := congrArg (fun l => l[j]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem (hlen.symm ▸ hj),
        List.getElem?_eq_getElem hj, Option.map_some] at this
      exact Option.some.inj this
    have hsv := ctx.rim.hMr_val.2.2 _ _ _ hli (hlj.trans (congrArg some heq.symm))
    exact hcyc.2.1 ⟨i, hlen.symm ▸ hi⟩ ⟨j, hlen.symm ▸ hj⟩
      (fun e => hne (Fin.ext (by have := congrArg Fin.val e; dsimp only at this; exact this))) hsv
  exact ⟨hfrom ctx.hΓX_cycle ctx.hΓX_labs, hfrom ctx.hΓY_cycle ctx.hΓY_labs⟩

/-- Build `RecDivDataX` for all 16 cycles in `ccMRecX ctx`. -/
public theorem cc_build_recDivData_X {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w} (hCL_gap : colCutL.1 + 1 < colCutR.1)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) :
    Nonempty (RecDivDataX hs18 ctx) := by
  classical
  let M_R := ccMRecX ctx
  let bX := ccBX ctx
  let bdryX : List ℕ :=
    [ctx.xXL] ++ ctx.inXL ++ [ctx.vXL] ++ ctx.inG0X ++ [ctx.vXR] ++ ctx.inXR.reverse ++ [ctx.xXR] ++ ctx.inX.reverse
  have hMR_val : M_R.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
  have hMR_chi : M_R.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
  have hSbX : M_R.IsSimpleFace bX := Map.splitSide_bdryFace_isSimple ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
  have hlabs_bX : M_R.faceLabs bX = bdryX.map some :=
    (cc_splitSide_bdry_faceLabs ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle ctx.side_X).trans ctx.hΓX_labs
  have hnd_bX : bdryX.Nodup := (cc_bdryXY_nodup ctx).1
  have hL3_bX : 3 ≤ bdryX.length := by simp [bdryX]; omega
  obtain ⟨hrung_mem, hrung_ord⟩ := cc_rung_nodes_ordered hS hCyl hs18 hw2 hP ctx
  let tLX (m : Fin 16) : ℕ := cc_maxNodeIdx_X hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutL
  let tRX (m : Fin 16) : ℕ := cc_minNodeIdx_X hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutR
  let uL (m : Fin 16) : ℕ :=
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    ((D.ringCyc r).verts.rotate (D.rot r))[tLX m]'(
      (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
  let uR (m : Fin 16) : ℕ :=
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    ((D.ringCyc r).verts.rotate (D.rot r))[tRX m]'(
      (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
  let posL (m : Fin 16) : ℕ := 1 + ctx.inXL.idxOf (uL m)
  let posR (m : Fin 16) : ℕ := 3 + ctx.inXL.length + ctx.inG0X.length + (ctx.inXR.length - 1 - ctx.inXR.idxOf (uR m))
  have hpos_bounds : ∀ m : Fin 16,
      posL m < posR m ∧ posR m < bdryX.length ∧
      bdryX[posL m]'(by dsimp only [posL, bdryX]; have : ctx.inXL.idxOf (uL m) < ctx.inXL.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).1; simp only [List.length_append, List.length_singleton, List.length_reverse]; omega) = uL m ∧
      bdryX[posR m]'(by dsimp only [posR, bdryX]; have : ctx.inXR.idxOf (uR m) < ctx.inXR.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.1; simp only [List.length_append, List.length_singleton, List.length_reverse]; omega) = uR m := by
    intro m
    have hL_lt : ctx.inXL.idxOf (uL m) < ctx.inXL.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).1
    have hR_lt : ctx.inXR.idxOf (uR m) < ctx.inXR.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.1
    refine ⟨by dsimp only [posL, posR]; omega, by dsimp only [posR, bdryX]; simp; omega, ?_, ?_⟩
    · dsimp only [posL, bdryX]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp)]
      simp [List.getElem_idxOf hL_lt]
    · dsimp only [posR, bdryX]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_reverse]
      simp only [List.length_append, List.length_singleton]
      have hidx : ctx.inXR.length - 1 - (3 + ctx.inXL.length + ctx.inG0X.length +
          (ctx.inXR.length - 1 - ctx.inXR.idxOf (uR m)) - (1 + ctx.inXL.length + 1 + ctx.inG0X.length + 1)) =
          ctx.inXR.idxOf (uR m) := by omega
      simp only [hidx, List.getElem_idxOf hR_lt]
  -- Per-cycle trace + dividing-cycle package:
  have htLR_X : ∀ m : Fin 16,
      tLX m < tRX m ∧ tRX m < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length := fun m => by
    obtain ⟨h1, h2, _⟩ := cc_ringArcX_inRecX hS hCyl hs18 hw2 hP hCL_gap ctx m
    exact ⟨h1, by rw [List.length_rotate]; exact h2⟩
  let vertsX (m : Fin 16) : List ℕ :=
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    List.ofFn (fun d : Fin (tRX m - tLX m + 1) => ov[tLX m + d.1]'(by
      have h1 := (htLR_X m).1; have h2 : tRX m < ov.length := (htLR_X m).2; have := d.2; omega))
  have hper_m : ∀ m : Fin 16,
      Nonempty (RingArcPkg ctx M_R bX bdryX
        (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X)
        (inRecX ctx) ⟨m.1 + 1, by omega⟩ (uL m) (uR m) (vertsX m)) := by
    intro m
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    obtain ⟨htLR, htR_lt, A, hAp, hAv, hAf, hAl, hAeC, hAeIn⟩ :=
      cc_ringArcX_inRecX hS hCyl hs18 hw2 hP hCL_gap ctx m
    have hA_len2 : 2 ≤ A.verts.length := by rw [hAv]; simp; omega
    have hfirst_nd : R.map.IsNode A.first := by
      rw [hAf]; exact (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose_spec
    have hlast_nd : R.map.IsNode A.last := by
      rw [hAl]; exact (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose_spec
    have hno_ctr : ∀ e ∈ A.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he =>
      hN.avoids_center r hCyl.1 e (hAeC e he)
    obtain ⟨Φ_T, nds, hΦT_pos, hnds_len_T, hnds_nd, hnds_sub, hnds_head, hnds_last, hnds_iff, hΦT_st⟩ :=
      cc_tracePathInTracedMap T hR hCyl hAp hA_len2 hfirst_nd hlast_nd hno_ctr
    have hnds0 : nds[0]'(by omega) = uL m := by
      have := hnds_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).trans hAf
    have hndslast : nds[Φ_T.length]'(by omega) = uR m := by
      have := hnds_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      have h1 : nds[nds.length - 1]'(by omega) = nds[Φ_T.length]'(by omega) := by congr 1; omega
      exact h1.symm.trans ((Option.some.inj this).trans hAl)
    have hAv_C : ∀ v ∈ A.verts, v ∈ (C r).verts := fun v hv => by
      rw [hAv] at hv; simp only [List.mem_ofFn] at hv
      obtain ⟨d, rfl⟩ := hv
      exact (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))
    have hnds_off : ∀ v ∈ nds, v ∈ bdryX → v = uL m ∨ v = uR m := by
      intro v hv hvb
      obtain ⟨hvA, hvnd⟩ := (hnds_iff v).mp hv
      have hvC : v ∈ (C r).verts := hAv_C v hvA
      have hnot_site : v ∉ S.sites := cc_ring_avoids_sites hCyl arcChoice hN r (by dsimp only [r]; have := m.2; omega) v hvC
      have hnot_C0 : v ∉ (C ⟨0, hs⟩).verts := fun h0 =>
        Set.disjoint_left.mp (hN.disjoint r ⟨0, hs⟩ (fun h => by have := congrArg Fin.val h; dsimp only [r] at this; omega)) hvC h0
      rw [hAv] at hvA; simp only [List.mem_ofFn] at hvA
      obtain ⟨d, hgd⟩ := hvA
      have hnd_ov : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
      have hordXY1 := D.hc_strict r (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := colCutL.2; omega))
      have hordXY2 := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := colCutR.2; omega))
      have hordXY3 := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := colCutR.2; omega))
      obtain ⟨htL1, htL2, ⟨htL_lt, _⟩, htL_max⟩ := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL
      obtain ⟨htR1, htR2, ⟨htR_lt0, _⟩, htR_min⟩ := cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR
      simp only [bdryX, List.mem_append, List.mem_reverse, List.mem_singleton] at hvb
      rcases hvb with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact (hnot_site (h ▸ ctx.hxXL ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X colCutL))).elim
      · obtain ⟨hPXL, _⟩ := (ctx.hnds_XL_iff v).mp (by simp [h])
        rw [ctx.hPXL_eq] at hPXL
        obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXL
        rcases (D.hxy_mem_C colCutL r j hj).mp (hgj ▸ hvC) with hX | hY
        · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutL v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          have hle := htL_max t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd)
          left; rw [← hgd]; congr 1; dsimp only [tLX]; omega
        · obtain ⟨t', ht'1, _, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutL v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          have hd_lt : d.1 < cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR - cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + 1 := d.2
          have htLR' : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL < cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR := htLR
          have h1 : cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR ≤ D.cHi r ⟨colCutR.1, by omega⟩ := htR2
          have h2 : D.cHi r ⟨colCutR.1, by omega⟩ < D.cLo r ⟨w + colCutL.1, by omega⟩ := hordXY2
          omega
      · exact (hnot_C0 (h ▸ ctx.hvXL_eq ▸ (D.hxy_mem_C colCutL ⟨0, hs⟩ ctx.kXL ctx.hkXL_lt).mpr (Or.inl ⟨ctx.hkXL_lo, ctx.hkXL_hi⟩))).elim
      · obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0X_iff v).mp (by simp [h])
        exact (hnot_C0 ((D.hringCyc_verts ⟨0, hs⟩ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))).elim
      · exact (hnot_C0 (h ▸ ctx.hvXR_eq ▸ (D.hxy_mem_C colCutR ⟨0, hs⟩ ctx.kXR ctx.hkXR_lt).mpr (Or.inl ⟨ctx.hkXR_lo, ctx.hkXR_hi⟩))).elim
      · obtain ⟨hPXR, _⟩ := (ctx.hnds_XR_iff v).mp (by simp [h])
        rw [ctx.hPXR_eq] at hPXR
        obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hPXR
        rcases (D.hxy_mem_C colCutR r j hj).mp (hgj ▸ hvC) with hX | hY
        · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutR v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          have hle := htR_min t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd)
          have hd_lt : d.1 < cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR - cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + 1 := d.2
          have htLR' : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL < cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR := htLR
          have hdeq : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + d.1 = cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR := by omega
          right; dsimp only [uR]; rw [← hgd]; congr 1
        · obtain ⟨t', ht'1, _, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutR v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          have hd_lt : d.1 < cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR - cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL + 1 := d.2
          have htLR' : cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL < cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR := htLR
          have h1 : cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR ≤ D.cHi r ⟨colCutR.1, by omega⟩ := htR2
          have h2 : D.cHi r ⟨colCutR.1, by omega⟩ < D.cLo r ⟨w + colCutR.1, by omega⟩ := hordXY3
          omega
      · exact (hnot_site (h ▸ ctx.hxXR ▸ isSegmentList_subset hP.2.2.1 _ (D.xs_mem_X colCutR))).elim
      · have hXcut : v ∈ D.subBankX colCutL colCutR := by rw [← ctx.hX_cut]; simp [h]
        exact (hnot_site (isSegmentList_subset hP.2.2.1 _ ((subSlice_sublist X _ _).subset hXcut))).elim
    -- Every chord `Φ_T[k]` is strictly off `ctx.Γ_RecX` and has BOTH sides on `onChosenSide Γ_RecX side_X`!
    have hΦT_not_on : ∀ k (hk : k < Φ_T.length), ¬ ctx.rim.M_rim.OnCycle ctx.Γ_RecX (ctx.rim.embR (Φ_T[k]'hk)) := by
      intro k hk ⟨c, hc, hse⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓX_step_labs ⟨q, hq⟩
      obtain ⟨hsk1, hsk2, _⟩ := hΦT_st ⟨k, hk⟩
      have hlb1 : ctx.rim.M_rim.lab (ctx.rim.embR (Φ_T[k]'hk)) = some (nds[k]'(by omega)) :=
        (ctx.rim.hMr_lab _).trans hsk1
      have hlb2 : ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 (ctx.rim.embR (Φ_T[k]'hk))) = some (nds[k + 1]'(by omega)) := by
        rw [ctx.rim.hMr_t0, ctx.rim.hMr_lab]; exact hsk2
      have hlen_Γ : ctx.Γ_RecX.length = bdryX.length := by
        have := congrArg List.length ctx.hΓX_labs; simpa [bdryX] using this
      have hpair : (nds[k]'(by omega) = bdryX[q]'(hlen_Γ ▸ hq) ∧
          nds[k + 1]'(by omega) = bdryX[(q + 1) % bdryX.length]'(Nat.mod_lt _ (by omega))) ∨
          (nds[k]'(by omega) = bdryX[(q + 1) % bdryX.length]'(Nat.mod_lt _ (by omega)) ∧
          nds[k + 1]'(by omega) = bdryX[q]'(hlen_Γ ▸ hq)) := by
        have hmod_eq : (q + 1) % ctx.Γ_RecX.length = (q + 1) % bdryX.length := by rw [hlen_Γ]
        rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
        · left
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans hl1))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans hl2))
          exact ⟨e1, by simpa only [hmod_eq] using e2⟩
        · right
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans hl2))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t0]; exact hl1)))
          exact ⟨by simpa only [hmod_eq] using e1, e2⟩
        · left
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans ((ctx.rim.hMr_val.2.1 _).2.trans hl1)))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t2]; exact (ctx.rim.hMr_val.2.1 _).2.trans hl2)))
          exact ⟨e1, by simpa only [hmod_eq] using e2⟩
        · right
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t2]; exact (ctx.rim.hMr_val.2.1 _).2.trans hl2)))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t0]; exact (ctx.rim.hMr_val.2.1 _).2.trans hl1)))
          exact ⟨by simpa only [hmod_eq] using e1, e2⟩
      have hne_kn : nds[k]'(by omega) ≠ nds[k + 1]'(by omega) := fun h => by
        have := (hnds_nd.getElem_inj_iff).mp h; omega
      have hmem1 : nds[k]'(by omega) ∈ bdryX := by
        rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact List.getElem_mem _
      have hmem2 : nds[k + 1]'(by omega) ∈ bdryX := by
        rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact List.getElem_mem _
      obtain ⟨hpb1, hpb2, hgbL, hgbR⟩ := hpos_bounds m
      have hL_lt : ctx.inXL.idxOf (uL m) < ctx.inXL.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).1
      have hR_lt : ctx.inXR.idxOf (uR m) < ctx.inXR.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.1
      have hgap_pos : posL m + 1 < posR m ∧ posR m + 1 < bdryX.length := by
        dsimp only [posL, posR, bdryX]; simp; omega
      have hq_adj : (q = posL m ∧ (q + 1) % bdryX.length = posR m) ∨
          (q = posR m ∧ (q + 1) % bdryX.length = posL m) := by
        rcases hnds_off _ (List.getElem_mem _) hmem1 with h1 | h1 <;>
        rcases hnds_off _ (List.getElem_mem _) hmem2 with h2 | h2
        · exact (hne_kn (h1.trans h2.symm)).elim
        · rcases hpair with ⟨pa, pb⟩ | ⟨pa, pb⟩
          · left; exact ⟨(hnd_bX.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbL.symm)),
              (hnd_bX.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbR.symm))⟩
          · right; exact ⟨(hnd_bX.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbR.symm)),
              (hnd_bX.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbL.symm))⟩
        · rcases hpair with ⟨pa, pb⟩ | ⟨pa, pb⟩
          · right; exact ⟨(hnd_bX.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbR.symm)),
              (hnd_bX.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbL.symm))⟩
          · left; exact ⟨(hnd_bX.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbL.symm)),
              (hnd_bX.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbR.symm))⟩
        · exact (hne_kn (h1.trans h2.symm)).elim
      rcases hq_adj with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hΦT_inSide : ∀ k (hk : k < Φ_T.length),
        onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (Φ_T[k]'hk)) ∧
        onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) := by
      intro k hk
      obtain ⟨_, _, i, hi, _, ⟨e, heA, he_i⟩, hp1, hp2, hch_eq⟩ := hΦT_st ⟨k, hk⟩
      have he_lt : e < S.graph.m := (hR.edge_ends_in_cell (List.getElem_mem i.2) he_i).1
      have hi_eq : i = Rendition.cellOfEdge hR he_lt := by
        obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 e he_lt
        exact (huniq i he_i).trans (huniq _ (Rendition.cellOfEdge_mem hR he_lt)).symm
      have hi_inX : inRecX ctx i := hi_eq ▸ hAeIn e he_lt heA
      have hne_kn : nds[k]'(by omega) ≠ nds[k + 1]'(by omega) := fun h => by
        have := (hnds_nd.getElem_inj_iff).mp h; omega
      have hnot_on := hΦT_not_on k hk
      have hnot_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) :=
        fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm
      have ht2_side : ctx.rim.M_rim.SameFaceSide ctx.Γ_RecX (ctx.rim.embR (Φ_T[k]'hk))
          (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩)
      have hone : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.embR (Φ_T[k]'hk)) ∨
          onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) := by
        by_cases harc : arcChoice i = false
        · left
          have hsf_T : T.map.SameFace (T.shrunkFace arcChoice i) (Φ_T[k]'hk) := by
            simp only [TracedMap.shrunkFace, dite_eq_right hi, harc, Bool.false_eq_true, ↓reduceIte]
            exact (hch_eq ▸ (T.cellData i hi).chord_sameFace_faceA _ hp1 _ hp2 hne_kn).symm
          have hsf_R : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.embR (Φ_T[k]'hk)) :=
            ((ctx.rim.hMr_unt _ hnot_out).2.2.1 _).mpr hsf_T
          exact Relation.EqvGen.trans _ _ _
            ((Map.sameFace_iff_eqvGen.mp hsf_R.symm).mono fun _ _ f => Or.inl f) hi_inX.2
        · have harcT : arcChoice i = true := Bool.eq_true_of_not_eq_false harc
          by_cases hlen2 : R.cells[i].ports.length = 2
          · right
            have hsf_T : T.map.SameFace (T.shrunkFace arcChoice i) (T.map.t2 (Φ_T[k]'hk)) := by
              simp only [TracedMap.shrunkFace, dite_eq_right hi, harcT, ↓reduceIte]
              exact (hch_eq ▸ (T.cellData i hi).chord_t2_faceB_of_two hlen2 _ hp1 _ hp2 hne_kn).symm
            have hsf_R : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) := by
              rw [ctx.rim.hMr_t2]; exact ((ctx.rim.hMr_unt _ hnot_out).2.2.1 _).mpr hsf_T
            exact Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp hsf_R.symm).mono fun _ _ f => Or.inl f) hi_inX.2
          · left
            have hsf_T : T.map.SameFace (T.shrunkFace arcChoice i) (Φ_T[k]'hk) := by
              simp only [TracedMap.shrunkFace, dite_eq_right hi, harcT, ↓reduceIte,
                (T.cellData i hi).faceB_eq_of_ne_two hlen2]
              exact (hch_eq ▸ (T.cellData i hi).chord_sameFace_faceA _ hp1 _ hp2 hne_kn).symm
            have hsf_R : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.embR (Φ_T[k]'hk)) :=
              ((ctx.rim.hMr_unt _ hnot_out).2.2.1 _).mpr hsf_T
            exact Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp hsf_R.symm).mono fun _ _ f => Or.inl f) hi_inX.2
      rcases hone with h | h
      · exact ⟨h, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ht2_side) h⟩
      · exact ⟨Relation.EqvGen.trans _ _ _ ht2_side h, h⟩
    let Φ : List (Fin M_R.F) := List.ofFn fun k : Fin Φ_T.length =>
      ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
        (ctx.rim.embR (Φ_T[k.1]'k.2)) (Or.inl (hΦT_inSide k.1 k.2).1)
    have hΦ_len : Φ.length = Φ_T.length := List.length_ofFn
    have hΦ_out : ∀ k (hk : k < Φ.length),
        ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (Φ[k]'hk) =
          ctx.rim.embR (Φ_T[k]'(hΦ_len ▸ hk)) := fun k hk => by
      have hge : Φ[k]'hk = ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
          (ctx.rim.embR (Φ_T[k]'(hΦ_len ▸ hk))) (Or.inl (hΦT_inSide k (hΦ_len ▸ hk)).1) := List.getElem_ofFn hk
      rw [hge]; exact Map.splitOut_splitIn _ _ _ _ _
    -- Every chord `Φ_T[k]` lies on `T.fullTrace hR (hN.grounded r) (hN.avoids_center r)`:
    have hΦT_on_Γ : ∀ k (hk : k < Φ_T.length),
        T.map.OnCycle (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (Φ_T[k]'hk) := by
      intro k hk
      obtain ⟨_, _, i, hi, ⟨ka, hka_e, hka_v, hka_eq, he_i⟩, _, hp1, hp2, hch_eq⟩ := hΦT_st ⟨k, hk⟩
      obtain ⟨kb, hkb_v, hkb_eq⟩ := List.mem_iff_getElem.mp (hnds_sub.subset (List.getElem_mem (by omega : k + 1 < nds.length)))
      have hkab : ka < kb := by
        by_contra hge
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hba | rfl
        · have h1 := sublist_idxOf_lt hnds_sub hAp.2.1 (by omega : k < nds.length) (by omega : k + 1 < nds.length) (Nat.lt_succ_self k)
          rw [← hka_eq, ← hkb_eq, List.Nodup.idxOf_getElem hAp.2.1 ka hka_v, List.Nodup.idxOf_getElem hAp.2.1 kb hkb_v] at h1
          omega
        · have hkeq : k = k + 1 := (hnds_nd.getElem_inj_iff).mp (hka_eq.symm.trans hkb_eq); omega
      have hno_mid : ∀ t (ht : t < A.verts.length), ka < t → t < kb → ¬ R.map.IsNode (A.verts[t]'ht) := by
        intro t ht h1 h2 hnd_t
        have ht_mem : A.verts[t]'ht ∈ nds := (hnds_iff _).mpr ⟨List.getElem_mem ht, hnd_t⟩
        obtain ⟨q, hq, hgq⟩ := List.mem_iff_getElem.mp ht_mem
        by_cases hqk : q ≤ k
        · rcases lt_or_eq_of_le hqk with hlt | rfl
          · have hord := sublist_idxOf_lt hnds_sub hAp.2.1 hq (by omega : k < nds.length) hlt
            rw [hgq, ← hka_eq, List.Nodup.idxOf_getElem hAp.2.1 t ht, List.Nodup.idxOf_getElem hAp.2.1 ka hka_v] at hord; omega
          · have := (hAp.2.1.getElem_inj_iff).mp (hgq.symm.trans hka_eq.symm); omega
        · have hkq : k + 1 ≤ q := by omega
          rcases lt_or_eq_of_le hkq with hlt | rfl
          · have hord := sublist_idxOf_lt hnds_sub hAp.2.1 (by omega : k + 1 < nds.length) hq hlt
            rw [hgq, ← hkb_eq, List.Nodup.idxOf_getElem hAp.2.1 t ht, List.Nodup.idxOf_getElem hAp.2.1 kb hkb_v] at hord; omega
          · have := (hAp.2.1.getElem_inj_iff).mp (hgq.symm.trans hkb_eq.symm); omega
      have hon := cc_chord_on_fullTrace_of_subpath T hR (hN.grounded r) (hN.avoids_center r) hAp
        hkab hkb_v ((hnds_iff _).mp (hka_eq ▸ List.getElem_mem (by omega))).2
        ((hnds_iff _).mp (hkb_eq ▸ List.getElem_mem (by omega))).2
        hno_mid (fun t ht _ _ => hAv_C _ (List.getElem_mem ht))
        (fun t ht _ _ => hAeC _ (List.getElem_mem ht)) hi he_i (hka_eq ▸ hp1) (hkb_eq ▸ hp2)
      rwa [hka_eq, hkb_eq, ← hch_eq] at hon
    refine ⟨⟨A, Φ_T, nds, Φ, by omega, hΦ_len, by omega, hAp, ⟨hAf, hAl⟩, hAv, hAv_C, hAeC, hAeIn,
      hnds_nd, hnds_sub, ⟨hnds_head.trans (congrArg some hAf), hnds_last.trans (congrArg some hAl)⟩,
      hnds_iff, hnds_off,
      fun k hk hkT => hΦ_out k hk, ?_, ?_, ?_, ?_⟩⟩
    · intro k hk hk1 hk2
      have hst := hΦT_st ⟨k, hΦ_len ▸ hk⟩
      have hout := hΦ_out k hk
      refine ⟨?_, ?_⟩
      · change ctx.rim.M_rim.lab _ = _
        rw [hout, ctx.rim.hMr_lab]; exact hst.1
      · change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (M_R.t0 (Φ[k]'hk))) = _
        rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (M_R.t0 (Φ[k]'hk)) =
          ctx.rim.M_rim.t0 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (Φ[k]'hk))
          from Map.splitSide_t0_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle (Φ[k]'hk),
          hout, ctx.rim.hMr_t0, ctx.rim.hMr_lab]; exact hst.2.1
    · intro k hk hk1 hk2
      obtain ⟨_, _, i, hi, ⟨ka, hka_e, hka_v, hka_eq, he_i_ka⟩, ⟨e, heA, he_i⟩, hp1, hp2, hch_eq⟩ := hΦT_st ⟨k, hk⟩
      have he_lt : e < S.graph.m := (hR.edge_ends_in_cell (List.getElem_mem i.2) he_i).1
      have hi_eq : i = Rendition.cellOfEdge hR he_lt := by
        obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 e he_lt
        exact (huniq i he_i).trans (huniq _ (Rendition.cellOfEdge_mem hR he_lt)).symm
      exact ⟨i, hi, hi_eq ▸ hAeIn e he_lt heA, ⟨ka, hka_e, hka_v, hka_eq, he_i_ka⟩, hp1, hp2, hch_eq⟩
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hin := hΦT_inSide k (hΦ_len ▸ hk)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hnot := (Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _).mp h
        rw [hΦ_out k hk] at hnot; exact hnot hin.1
      · have hnot := (Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle _).mp h
        rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (M_R.t2 (Φ[k]'hk)) =
          ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (Φ[k]'hk))
          from Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle (Φ[k]'hk),
          hΦ_out k hk] at hnot; exact hnot hin.2
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      rw [hΦ_out k hk]
      obtain ⟨g, hg, hse⟩ := hΦT_on_Γ k (hΦ_len ▸ hk)
      exact ⟨ctx.rim.embR g, List.mem_map_of_mem hg, (ctx.rim.hMr_se _ _).mpr hse⟩
  let pkg := fun m : Fin 16 => Classical.choice (hper_m m)
  have hnds0_pkg : ∀ m : Fin 16, (pkg m).nds[0]'(by have := (pkg m).hnds_len; omega) = uL m := fun m => by
    have h := (pkg m).hnds_ends.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by have := (pkg m).hnds_len; omega)] at h
    exact Option.some.inj h
  have hndslast_pkg : ∀ m : Fin 16, (pkg m).nds[(pkg m).Φ.length]'(by have := (pkg m).hnds_len; omega) = uR m := fun m => by
    have h := (pkg m).hnds_ends.2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by have := (pkg m).hnds_len; omega)] at h
    have h1 : (pkg m).nds[(pkg m).nds.length - 1]'(by have := (pkg m).hnds_len; omega) =
        (pkg m).nds[(pkg m).Φ.length]'(by have := (pkg m).hnds_len; omega) := by congr 1; have := (pkg m).hnds_len; omega
    exact h1.symm.trans (Option.some.inj h)
  have hdiv := fun m : Fin 16 => cc_splitRect_divCycle hMR_val hMR_chi hSbX hlabs_bX hnd_bX hL3_bX
    (hpos_bounds m).1 (hpos_bounds m).2.1 (pkg m).hΦ_pos (pkg m).hnds_len (pkg m).hnds_nd
    ((hnds0_pkg m).trans (hpos_bounds m).2.2.1.symm)
    ((hndslast_pkg m).trans (hpos_bounds m).2.2.2.symm)
    (fun v hv hvb => by
      rcases (pkg m).hnds_off v hv hvb with h | h
      · exact Or.inl (h.trans (hpos_bounds m).2.2.1.symm)
      · exact Or.inr (h.trans (hpos_bounds m).2.2.2.symm))
    (fun k hk => (pkg m).hΦ_st k hk (by have := (pkg m).hnds_len; omega) (by have := (pkg m).hnds_len; omega))
    (pkg m).hΦ_off_b
  let Δ (m : Fin 16) : List (Fin M_R.F) :=
    List.ofFn (fun j : Fin (posR m - posL m) => M_R.faceStep^[posL m + j.1] bX) ++
      (pkg m).Φ.reverse.map M_R.t0
  let InDiskX (m : Fin 16) : Fin M_R.F → Prop := fun z => ¬ M_R.SameFaceSide (Δ m) z bX
  refine ⟨⟨uL, uR, tLX, tRX,
    fun m => by
      have hsp := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutL
      exact ⟨hsp.1, hsp.2.1, ⟨hsp.2.2.1.choose, rfl, hsp.2.2.1.choose_spec⟩, hsp.2.2.2⟩,
    fun m => by
      have hsp := cc_minNodeIdx_X_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutR
      exact ⟨hsp.1, hsp.2.1, ⟨hsp.2.2.1.choose, rfl, hsp.2.2.1.choose_spec⟩, hsp.2.2.2⟩,
    fun m => (hrung_mem m).1, fun m => (hrung_mem m).2.1,
    fun m₁ m₂ h => (hrung_ord m₁ m₂ h).1, fun m₁ m₂ h => (hrung_ord m₁ m₂ h).2.1,
    fun m => (pkg m).A, fun m => (pkg m).hA_path, fun m => (pkg m).hA_ends,
    fun m => ⟨(htLR_X m).1, (htLR_X m).2, (pkg m).hA_verts_eq⟩,
    fun m => (pkg m).hA_verts_C, fun m => (pkg m).hA_edges_C, fun m => (pkg m).hA_edges_inRec,
    fun m => (pkg m).Φ_T, fun m => (pkg m).nds, fun m => (pkg m).Φ,
    fun m => (pkg m).hΦ_pos, fun m => (pkg m).hΦ_len, fun m => (pkg m).hnds_len,
    fun m => (pkg m).hnds_nd, fun m => (pkg m).hnds_sub, fun m => (pkg m).hnds_ends,
    fun m => (pkg m).hnds_iff, fun m => (pkg m).hΦ_out, fun m => (pkg m).hΦ_st,
    fun m => (pkg m).hΦ_cell, fun m => (pkg m).hΦ_off_b,
    InDiskX, fun m => (hdiv m).2.1, fun m => (hdiv m).2.2.1, fun m => (hdiv m).2.2.2.1,
    fun m => (hdiv m).2.2.2.2.1, ?_, ?_⟩⟩
  · -- `hInDisk_nested`: `m₁ < m₂`
    intro m₁ m₂ h12
    have hp1 : posL m₂ < posL m₁ := by
      dsimp only [posL]
      have h1 : ctx.inXL.idxOf (uL m₂) < ctx.inXL.idxOf (uL m₁) := (hrung_ord m₁ m₂ h12).1
      omega
    have hp2 : posR m₁ < posR m₂ := by
      dsimp only [posR]
      have h1 : ctx.inXR.idxOf (uR m₂) < ctx.inXR.idxOf (uR m₁) := (hrung_ord m₁ m₂ h12).2.1
      have h2 : ctx.inXR.idxOf (uR m₁) < ctx.inXR.length := List.idxOf_lt_length_iff.mpr (hrung_mem m₁).2.1
      omega
    have hdisj : ∀ v ∈ (pkg m₁).nds, v ∉ (pkg m₂).nds := fun v hv1 hv2 =>
      Set.disjoint_left.mp (hN.disjoint ⟨m₁.1 + 1, by omega⟩ ⟨m₂.1 + 1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
        ((pkg m₁).hA_verts_C v ((pkg m₁).hnds_sub.subset hv1))
        ((pkg m₂).hA_verts_C v ((pkg m₂).hnds_sub.subset hv2))
    exact (hdiv m₂).2.2.2.2.2.1 hp1 (hpos_bounds m₁).1 hp2
      (pkg m₁).hΦ_pos (pkg m₁).hnds_len (pkg m₁).hnds_nd
      ((hnds0_pkg m₁).trans (hpos_bounds m₁).2.2.1.symm)
      ((hndslast_pkg m₁).trans (hpos_bounds m₁).2.2.2.symm)
      (fun v hv hvb => by
        rcases (pkg m₁).hnds_off v hv hvb with h | h
        · exact Or.inl (h.trans (hpos_bounds m₁).2.2.1.symm)
        · exact Or.inr (h.trans (hpos_bounds m₁).2.2.2.symm))
      hdisj
      (fun k hk => (pkg m₁).hΦ_st k hk (by have := (pkg m₁).hnds_len; omega) (by have := (pkg m₁).hnds_len; omega))
      (pkg m₁).hΦ_off_b
  · -- `hInDisk_exit14`: `cc_outerΓ15_exit_X` → `¬ InDiskX 14`
    intro i hi_X hi_out
    obtain ⟨x, z_exit, hsf_x, _, hER, _, _, hexit_cases⟩ :=
      cc_outerΓ15_exit_X hS hCyl hs18 hw2 hP ctx hi_X hi_out
    have hx_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X x :=
      Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_x.symm).mono fun _ _ f => Or.inl f) hi_X.2
    obtain ⟨hz_mem, hwalk⟩ := cc_exitReach_lift_splitSide ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓX_cycle
      (pkg ⟨14, by decide⟩).hΦ_on_Γ hx_in hER
    let x' : Fin M_R.F := ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X x (Or.inl hx_in)
    let f' : Fin M_R.F := ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
      (ctx.rim.embR (T.shrunkFace arcChoice i)) (Or.inl hi_X.2)
    let ze' : Fin M_R.F := ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X z_exit hz_mem
    have hsf_fx : M_R.SameFace f' x' :=
      (Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle
        (by rw [Map.splitOut_splitIn]; exact hi_X.2)).mpr (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hsf_x)
    have hnot_x' : ¬ InDiskX ⟨14, by decide⟩ x' := by
      refine (hdiv ⟨14, by decide⟩).2.2.2.2.2.2 hwalk ?_
      -- Helper: if `z_exit` is `SameEdge` with `ctx.Γ_RecX[pos]`, then `ze'` is `SameEdge` with `M_R.faceStep^[pos] bX`!
      have hse_pos : ∀ (pos : ℕ) (hpos : pos < ctx.Γ_RecX.length),
          ctx.rim.M_rim.SameEdge z_exit (ctx.Γ_RecX[pos]'hpos) →
          M_R.SameEdge ze' (M_R.faceStep^[pos] bX) := by
        intro pos hpos hse
        have hstep_out : ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X
            (M_R.faceStep^[pos] bX) = ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨pos, hpos⟩) := by
          change ctx.rim.M_rim.toMap.splitOut _ _ _ _ _ ((ctx.rim.M_rim.toMap.splitSide _ _ _ _ _).faceStep^[pos] (ctx.rim.M_rim.toMap.splitBdryFlag _ _ _ _ _)) = _
          rw [Map.splitSide_bdryFace_iterate]
          congr 2; exact Fin.ext (Nat.mod_eq_of_lt hpos)
        have hnorm_se : ctx.rim.M_rim.SameEdge (ctx.Γ_RecX[pos]'hpos)
            (ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨pos, hpos⟩)) := by
          have h1 : ctx.rim.M_rim.SameEdge (ctx.Γ_RecX[pos]'hpos)
              (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecX ctx.side_X ⟨pos, hpos⟩) := by
            unfold normCycleFlag; split_ifs
            · exact ctx.rim.M_rim.toMap.sameEdge_refl _
            · exact ctx.rim.M_rim.toMap.sameEdge_t2 _
          exact h1.trans (ctx.rim.M_rim.toMap.sameEdge_t2 _)
        have hse_out : ctx.rim.M_rim.SameEdge
            (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X ze')
            (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecX ctx.hΓX_cycle ctx.side_X (M_R.faceStep^[pos] bX)) := by
          rw [Map.splitOut_splitIn, hstep_out]; exact hse.trans hnorm_se
        rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse_out with h | h | h | h
        · exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle h) ▸ M_R.toMap.sameEdge_refl _
        · rw [← Map.splitSide_t0_out] at h
          exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle h) ▸ M_R.toMap.sameEdge_t0 _
        · rw [← Map.splitSide_t2_out] at h
          exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle h) ▸ M_R.toMap.sameEdge_t2 _
        · rw [← Map.splitSide_t2_out, ← Map.splitSide_t0_out] at h
          exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓX_cycle h) ▸
            (M_R.toMap.sameEdge_t2 _).trans (M_R.toMap.sameEdge_t0 _)
      have hlen_Γ : ctx.Γ_RecX.length = bdryX.length := by
        have := congrArg List.length ctx.hΓX_labs; simpa [bdryX] using this
      have hG0X_len : ctx.G0_X.length = ctx.inG0X.length + 1 := by
        have h1 := congrArg List.length ctx.hΓX_labs
        rw [ctx.hΓX_eq] at h1
        simp only [List.length_map, List.length_append, List.length_reverse, List.length_singleton,
          ctx.hΦXL_len, ctx.hΦXR_len, ctx.hrimX_len] at h1
        omega
      have hL14 : ctx.inXL.idxOf (uL ⟨14, by decide⟩) < ctx.inXL.length := List.idxOf_lt_length_iff.mpr (hrung_mem ⟨14, by decide⟩).1
      have hR14 : ctx.inXR.idxOf (uR ⟨14, by decide⟩) < ctx.inXR.length := List.idxOf_lt_length_iff.mpr (hrung_mem ⟨14, by decide⟩).2.1
      rcases hexit_cases with ⟨c, hc, hse⟩ | ⟨j, hj, hj_lt, hse⟩ | ⟨j, hj, hj_lt, hse⟩
      · -- `c ∈ ctx.rimX` → position in the `rimX.reverse.map t0` tail (`≥ posR 14`)!
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        let pos := ctx.Φ_XL.length + ctx.G0_X.length + ctx.Φ_XR.length + (ctx.rimX.length - 1 - k)
        have hpos_lt : pos < ctx.Γ_RecX.length := by
          rw [ctx.hΓX_eq]; simp only [List.length_append, List.length_map, List.length_reverse]; dsimp only [pos]; omega
        have hge : ctx.Γ_RecX[pos]'hpos_lt = ctx.rim.M_rim.t0 (ctx.rimX[k]'hk) := by
          simp only [ctx.hΓX_eq, pos]
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_map, List.length_reverse]; omega)]
          simp only [List.length_append, List.length_map, List.length_reverse, List.getElem_map,
            List.getElem_reverse, Nat.add_sub_cancel_left]
          congr 2; omega
        refine ⟨pos, hlen_Γ ▸ hpos_lt, ?_, hse_pos pos hpos_lt (hge ▸ hse.trans (ctx.rim.M_rim.toMap.sameEdge_t0 _))⟩
        dsimp only [pos, posL, posR]
        rw [ctx.hΦXL_len, hG0X_len, ctx.hΦXR_len]; omega
      · -- `Φ_XL[j]` with `j < ([xXL] ++ inXL ++ [vXL]).idxOf (uL 14) = 1 + inXL.idxOf (uL 14) = posL 14`!
        have hpos_lt : j < ctx.Γ_RecX.length := by
          rw [ctx.hΓX_eq]; simp only [List.length_append, List.length_map]; omega
        have hge : ctx.Γ_RecX[j]'hpos_lt = ctx.rim.embR (ctx.Φ_XL[j]'hj) := by
          simp only [ctx.hΓX_eq]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_map]
        have hidx_eq : ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL]).idxOf (uL ⟨14, by decide⟩) = posL ⟨14, by decide⟩ := by
          have hne_x : ctx.xXL ≠ uL ⟨14, by decide⟩ := fun h => by
            have h1 : ctx.xXL ∈ ctx.inXL := h ▸ (hrung_mem ⟨14, by decide⟩).1
            have hnd1 : ([ctx.xXL] ++ ctx.inXL).Nodup :=
              hnd_bX.sublist (by simp only [bdryX, List.append_assoc]; exact List.sublist_append_left _ _)
            exact (List.nodup_cons.mp (by simpa using hnd1)).1 h1
          dsimp only [posL]; simp only [List.cons_append, List.nil_append, List.idxOf_cons_ne _ hne_x]
          have hmem : uL ⟨14, by decide⟩ ∈ ctx.inXL := (hrung_mem ⟨14, by decide⟩).1
          rw [List.idxOf_append_of_mem hmem]; omega
        change j < ([ctx.xXL] ++ ctx.inXL ++ [ctx.vXL]).idxOf (uL ⟨14, by decide⟩) at hj_lt
        refine ⟨j, hlen_Γ ▸ hpos_lt, ?_, hse_pos j hpos_lt (hge ▸ hse)⟩
        rw [hidx_eq] at hj_lt; omega
      · -- `Φ_XR[j]` with `j < ([xXR] ++ inXR ++ [vXR]).idxOf (uR 14) = 1 + inXR.idxOf (uR 14)`!
        let pos := ctx.Φ_XL.length + ctx.G0_X.length + (ctx.Φ_XR.length - 1 - j)
        have hpos_lt : pos < ctx.Γ_RecX.length := by
          rw [ctx.hΓX_eq]; simp only [List.length_append, List.length_map, List.length_reverse]; dsimp only [pos]; omega
        have hge : ctx.Γ_RecX[pos]'hpos_lt = ctx.rim.M_rim.t0 (ctx.rim.embR (ctx.Φ_XR[j]'hj)) := by
          simp only [ctx.hΓX_eq, pos]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, List.length_reverse]; omega),
              List.getElem_append_right (by simp only [List.length_append, List.length_map, List.length_reverse]; omega)]
          simp only [List.length_append, List.length_map, List.length_reverse, List.getElem_map,
            List.getElem_reverse, Nat.add_sub_cancel_left]
          congr 3; omega
        have hidx_eq : ([ctx.xXR] ++ ctx.inXR ++ [ctx.vXR]).idxOf (uR ⟨14, by decide⟩) = 1 + ctx.inXR.idxOf (uR ⟨14, by decide⟩) := by
          have hne_x : ctx.xXR ≠ uR ⟨14, by decide⟩ := fun h => by
            have hx_pos : bdryX[3 + ctx.inXL.length + ctx.inG0X.length + ctx.inXR.length]'(by dsimp only [bdryX]; simp; omega) = ctx.xXR := by
              dsimp only [bdryX]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_singleton, List.length_reverse]
              have : 3 + ctx.inXL.length + ctx.inG0X.length + ctx.inXR.length -
                  (1 + ctx.inXL.length + 1 + ctx.inG0X.length + 1 + ctx.inXR.length) = 0 := by omega
              simp [this]
            have heq_idx := (hnd_bX.getElem_inj_iff).mp (hx_pos.trans (h.trans (hpos_bounds ⟨14, by decide⟩).2.2.2.symm))
            dsimp only [posR] at heq_idx
            omega
          simp only [List.cons_append, List.nil_append, List.idxOf_cons_ne _ hne_x]
          have hmem : uR ⟨14, by decide⟩ ∈ ctx.inXR := (hrung_mem ⟨14, by decide⟩).2.1
          rw [List.idxOf_append_of_mem hmem]; omega
        change j < ([ctx.xXR] ++ ctx.inXR ++ [ctx.vXR]).idxOf (uR ⟨14, by decide⟩) at hj_lt
        refine ⟨pos, hlen_Γ ▸ hpos_lt, ?_, hse_pos pos hpos_lt (hge ▸ hse.trans (ctx.rim.M_rim.toMap.sameEdge_t0 _))⟩
        rw [hidx_eq] at hj_lt
        dsimp only [pos, posR]
        rw [ctx.hΦXL_len, hG0X_len, ctx.hΦXR_len]; omega
    intro hf_in
    exact hnot_x' (fun h => hf_in (Relation.EqvGen.trans _ _ _
      ((Map.sameFace_iff_eqvGen.mp hsf_fx).mono fun _ _ f => Or.inl f) h))

/-- Build `RecDivDataY` for all 16 cycles in `ccMRecY ctx` (oriented `vR m → vL m`). -/
public theorem cc_build_recDivData_Y {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ} (hw2 : 2 ≤ w)
    (hP : IsCrosscapWithSegments S P X Y)
    {D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w}
    {colCutL colCutR : Fin w} (hCL_gap : colCutL.1 + 1 < colCutR.1)
    (ctx : FlipRectsCtx T hR arcChoice hs hN D colCutL colCutR) :
    Nonempty (RecDivDataY hs18 ctx) := by
  classical
  let M_R := ccMRecY ctx
  let bY := ccBY ctx
  let bdryY : List ℕ :=
    [ctx.yYR] ++ ctx.inYR ++ [ctx.vYR] ++ ctx.inG0Y ++ [ctx.vYL] ++ ctx.inYL.reverse ++ [ctx.yYL] ++ ctx.inY.reverse
  have hMR_val : M_R.IsValid := NodeMap.splitSide_isValid ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
  have hMR_chi : M_R.eulerChar = 2 := NodeMap.splitSide_eulerChar_eq_two ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
  have hSbY : M_R.IsSimpleFace bY := Map.splitSide_bdryFace_isSimple ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
  have hlabs_bY : M_R.faceLabs bY = bdryY.map some :=
    (cc_splitSide_bdry_faceLabs ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle ctx.side_Y).trans ctx.hΓY_labs
  have hnd_bY : bdryY.Nodup := (cc_bdryXY_nodup ctx).2
  have hL3_bY : 3 ≤ bdryY.length := by simp [bdryY]; omega
  obtain ⟨hrung_mem, hrung_ord⟩ := cc_rung_nodes_ordered hS hCyl hs18 hw2 hP ctx
  let tLY (m : Fin 16) : ℕ := cc_maxNodeIdx_Y hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutL
  let tRY (m : Fin 16) : ℕ := cc_minNodeIdx_Y hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutR
  let vL (m : Fin 16) : ℕ :=
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    ((D.ringCyc r).verts.rotate (D.rot r))[tLY m]'(
      (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
  let vR (m : Fin 16) : ℕ :=
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    ((D.ringCyc r).verts.rotate (D.rot r))[tRY m]'(
      (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
  let posR (m : Fin 16) : ℕ := 1 + ctx.inYR.idxOf (vR m)
  let posL (m : Fin 16) : ℕ := 3 + ctx.inYR.length + ctx.inG0Y.length + (ctx.inYL.length - 1 - ctx.inYL.idxOf (vL m))
  have hpos_bounds : ∀ m : Fin 16,
      posR m < posL m ∧ posL m < bdryY.length ∧
      bdryY[posR m]'(by dsimp only [posR, bdryY]; have : ctx.inYR.idxOf (vR m) < ctx.inYR.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.2.2; simp only [List.length_append, List.length_singleton, List.length_reverse]; omega) = vR m ∧
      bdryY[posL m]'(by dsimp only [posL, bdryY]; have : ctx.inYL.idxOf (vL m) < ctx.inYL.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.2.1; simp only [List.length_append, List.length_singleton, List.length_reverse]; omega) = vL m := by
    intro m
    have hR_lt : ctx.inYR.idxOf (vR m) < ctx.inYR.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.2.2
    have hL_lt : ctx.inYL.idxOf (vL m) < ctx.inYL.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.2.1
    refine ⟨by dsimp only [posR, posL]; omega, by dsimp only [posL, bdryY]; simp; omega, ?_, ?_⟩
    · dsimp only [posR, bdryY]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp)]
      simp [List.getElem_idxOf hR_lt]
    · dsimp only [posL, bdryY]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by simp; omega), List.getElem_reverse]
      simp only [List.length_append, List.length_singleton]
      have hidx : ctx.inYL.length - 1 - (3 + ctx.inYR.length + ctx.inG0Y.length +
          (ctx.inYL.length - 1 - ctx.inYL.idxOf (vL m)) - (1 + ctx.inYR.length + 1 + ctx.inG0Y.length + 1)) =
          ctx.inYL.idxOf (vL m) := by omega
      simp only [hidx, List.getElem_idxOf hL_lt]
  have htLR_Y : ∀ m : Fin 16,
      tLY m < tRY m ∧ tRY m < ((D.ringCyc ⟨m.1 + 1, by omega⟩).verts.rotate (D.rot ⟨m.1 + 1, by omega⟩)).length := fun m => by
    obtain ⟨h1, h2, _⟩ := cc_ringArcY_inRecY hS hCyl hs18 hw2 hP hCL_gap ctx m
    exact ⟨h1, by rw [List.length_rotate]; exact h2⟩
  let vertsY (m : Fin 16) : List ℕ :=
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    (List.ofFn (fun d : Fin (tRY m - tLY m + 1) => ov[tLY m + d.1]'(by
      have h1 := (htLR_Y m).1; have h2 : tRY m < ov.length := (htLR_Y m).2; have := d.2; omega))).reverse
  have hper_m : ∀ m : Fin 16,
      Nonempty (RingArcPkg ctx M_R bY bdryY
        (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y)
        (inRecY ctx) ⟨m.1 + 1, by omega⟩ (vR m) (vL m) (vertsY m)) := by
    intro m
    let r : Fin s := ⟨m.1 + 1, by omega⟩
    obtain ⟨htLR, htR_lt, A0, hA0p, hA0v, hA0f, hA0l, hA0eC, hA0eIn⟩ :=
      cc_ringArcY_inRecY hS hCyl hs18 hw2 hP hCL_gap ctx m
    let A := A0.reverse
    have hAp : A.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} := Path.reverse_isPathIn hA0p
    have hAf : A.first = vR m := (Path.reverse_first hA0p.1).trans hA0l
    have hAl : A.last = vL m := (Path.reverse_last hA0p.1).trans hA0f
    have hA_len2 : 2 ≤ A.verts.length := by simp only [A, Path.reverse, List.length_reverse, hA0v]; simp; omega
    have hfirst_nd : R.map.IsNode A.first := by
      rw [hAf]; exact (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose_spec
    have hlast_nd : R.map.IsNode A.last := by
      rw [hAl]; exact (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose_spec
    have hAeC : ∀ e ∈ A.edges, e ∈ (C r).edges := fun e he => hA0eC e (by simpa [A, Path.reverse] using he)
    have hAeIn : ∀ e (he : e < S.graph.m), e ∈ A.edges → inRecY ctx (Rendition.cellOfEdge hR he) :=
      fun e he h => hA0eIn e he (by simpa [A, Path.reverse] using h)
    have hno_ctr : ∀ e ∈ A.edges, e ∉ (R.cells[R.center]'hCyl.1).edges := fun e he =>
      hN.avoids_center r hCyl.1 e (hAeC e he)
    obtain ⟨Φ_T, nds, hΦT_pos, hnds_len_T, hnds_nd, hnds_sub, hnds_head, hnds_last, hnds_iff, hΦT_st⟩ :=
      cc_tracePathInTracedMap T hR hCyl hAp hA_len2 hfirst_nd hlast_nd hno_ctr
    have hnds0 : nds[0]'(by omega) = vR m := by
      have := hnds_head; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      exact (Option.some.inj this).trans hAf
    have hndslast : nds[Φ_T.length]'(by omega) = vL m := by
      have := hnds_last; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
      have h1 : nds[nds.length - 1]'(by omega) = nds[Φ_T.length]'(by omega) := by congr 1; omega
      exact h1.symm.trans ((Option.some.inj this).trans hAl)
    have hAv_C : ∀ v ∈ A.verts, v ∈ (C r).verts := fun v hv => by
      have hv0 : v ∈ A0.verts := by simpa [A, Path.reverse] using hv
      rw [hA0v] at hv0; simp only [List.mem_ofFn] at hv0
      obtain ⟨d, rfl⟩ := hv0
      exact (D.hringCyc_verts r _).mp (List.mem_rotate.mp (List.getElem_mem _))
    have hnds_off : ∀ v ∈ nds, v ∈ bdryY → v = vR m ∨ v = vL m := by
      intro v hv hvb
      obtain ⟨hvA, hvnd⟩ := (hnds_iff v).mp hv
      have hvC : v ∈ (C r).verts := hAv_C v hvA
      have hnot_site : v ∉ S.sites := cc_ring_avoids_sites hCyl arcChoice hN r (by dsimp only [r]; have := m.2; omega) v hvC
      have hnot_C0 : v ∉ (C ⟨0, hs⟩).verts := fun h0 =>
        Set.disjoint_left.mp (hN.disjoint r ⟨0, hs⟩ (fun h => by have := congrArg Fin.val h; dsimp only [r] at this; omega)) hvC h0
      have hv0 : v ∈ A0.verts := by simpa [A, Path.reverse] using hvA
      rw [hA0v] at hv0; simp only [List.mem_ofFn] at hv0
      obtain ⟨d, hgd⟩ := hv0
      have hnd_ov : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
      have hordXY1 := D.hc_strict r (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := colCutL.2; omega))
      have hordXY2 := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := colCutR.2; omega))
      obtain ⟨htL1, htL2, ⟨htL_lt, _⟩, htL_max⟩ := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL
      obtain ⟨htR1, htR2, ⟨htR_lt0, _⟩, htR_min⟩ := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR
      simp only [bdryY, List.mem_append, List.mem_reverse, List.mem_singleton] at hvb
      rcases hvb with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact (hnot_site (h ▸ ctx.hyYR ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y colCutR))).elim
      · obtain ⟨hPYR, _⟩ := (ctx.hnds_YR_iff v).mp (by simp [h])
        rw [ctx.hPYR_eq] at hPYR
        have hraw : v ∈ (pathSlice (D.pO colCutR) ctx.kYR ((D.pO colCutR).verts.length - 1)
            (Nat.le_sub_one_of_lt ctx.hkYR_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYR_lt) Nat.zero_lt_one)).verts := by
          simpa [Path.reverse] using hPYR
        obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
        rcases (D.hxy_mem_C colCutR r j hj).mp (hgj ▸ hvC) with hX | hY
        · obtain ⟨t', _, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutR v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          omega
        · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutR v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          have hle := htR_min t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd)
          have hd_lt : d.1 < cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR - cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + 1 := d.2
          have htLR' : cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL < cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR := htLR
          have hdeq : cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + d.1 = cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR := by omega
          left; rw [← hgd]; congr 1
      · exact (hnot_C0 (h ▸ ctx.hvYR_eq ▸ (D.hxy_mem_C colCutR ⟨0, hs⟩ ctx.kYR ctx.hkYR_lt).mpr (Or.inr ⟨ctx.hkYR_lo, ctx.hkYR_hi⟩))).elim
      · obtain ⟨t, ht, _, _, rfl, _⟩ := (ctx.hG0Y_iff v).mp (by simp [h])
        exact (hnot_C0 ((D.hringCyc_verts ⟨0, hs⟩ _).mp (List.mem_rotate.mp (List.getElem_mem ht)))).elim
      · exact (hnot_C0 (h ▸ ctx.hvYL_eq ▸ (D.hxy_mem_C colCutL ⟨0, hs⟩ ctx.kYL ctx.hkYL_lt).mpr (Or.inr ⟨ctx.hkYL_lo, ctx.hkYL_hi⟩))).elim
      · obtain ⟨hPYL, _⟩ := (ctx.hnds_YL_iff v).mp (by simp [h])
        rw [ctx.hPYL_eq] at hPYL
        have hraw : v ∈ (pathSlice (D.pO colCutL) ctx.kYL ((D.pO colCutL).verts.length - 1)
            (Nat.le_sub_one_of_lt ctx.hkYL_lt) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) ctx.hkYL_lt) Nat.zero_lt_one)).verts := by
          simpa [Path.reverse] using hPYL
        obtain ⟨j, _, _, hj, hgj⟩ := (pathSlice_verts_mem _ _ v).mp hraw
        rcases (D.hxy_mem_C colCutL r j hj).mp (hgj ▸ hvC) with hX | hY
        · obtain ⟨t', _, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_X r colCutL v).mp ⟨j, hX.1, hX.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          omega
        · obtain ⟨t', ht'1, ht'2, ht'_lt, hgt'⟩ := (D.hc_mem_Y r colCutL v).mp ⟨j, hY.1, hY.2, hj, hgj⟩
          have heq : cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL + d.1 = t' :=
            (hnd_ov.getElem_inj_iff).mp (hgd.trans hgt'.symm)
          have hle := htL_max t' ht'_lt ht'1 ht'2 (hgt'.symm ▸ hvnd)
          have hd0 : d.1 = 0 := by omega
          right; rw [← hgd]; congr 1; dsimp only [tLY]; omega
      · exact (hnot_site (h ▸ ctx.hyYL ▸ isSegmentList_subset hP.2.2.2.1 _ (D.ys_mem_Y colCutL))).elim
      · have hYcut : v ∈ D.subBankY colCutL colCutR := by
          have : v ∈ (D.subBankY colCutL colCutR).reverse := by rw [← ctx.hY_cut]; simp [h]
          exact List.mem_reverse.mp this
        exact (hnot_site (isSegmentList_subset hP.2.2.2.1 _ ((subSlice_sublist Y _ _).subset hYcut))).elim
    have hΦT_not_on : ∀ k (hk : k < Φ_T.length), ¬ ctx.rim.M_rim.OnCycle ctx.Γ_RecY (ctx.rim.embR (Φ_T[k]'hk)) := by
      intro k hk ⟨c, hc, hse⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨⟨h1, hl1⟩, ⟨h2, hl2⟩⟩ := ctx.hΓY_step_labs ⟨q, hq⟩
      obtain ⟨hsk1, hsk2, _⟩ := hΦT_st ⟨k, hk⟩
      have hlb1 : ctx.rim.M_rim.lab (ctx.rim.embR (Φ_T[k]'hk)) = some (nds[k]'(by omega)) :=
        (ctx.rim.hMr_lab _).trans hsk1
      have hlb2 : ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 (ctx.rim.embR (Φ_T[k]'hk))) = some (nds[k + 1]'(by omega)) := by
        rw [ctx.rim.hMr_t0, ctx.rim.hMr_lab]; exact hsk2
      have hlen_Γ : ctx.Γ_RecY.length = bdryY.length := by
        have := congrArg List.length ctx.hΓY_labs; simpa [bdryY] using this
      have hpair : (nds[k]'(by omega) = bdryY[q]'(hlen_Γ ▸ hq) ∧
          nds[k + 1]'(by omega) = bdryY[(q + 1) % bdryY.length]'(Nat.mod_lt _ (by omega))) ∨
          (nds[k]'(by omega) = bdryY[(q + 1) % bdryY.length]'(Nat.mod_lt _ (by omega)) ∧
          nds[k + 1]'(by omega) = bdryY[q]'(hlen_Γ ▸ hq)) := by
        have hmod_eq : (q + 1) % ctx.Γ_RecY.length = (q + 1) % bdryY.length := by rw [hlen_Γ]
        rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse with h | h | h | h
        · left
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans hl1))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans hl2))
          exact ⟨e1, by simpa only [hmod_eq] using e2⟩
        · right
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans hl2))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t0]; exact hl1)))
          exact ⟨by simpa only [hmod_eq] using e1, e2⟩
        · left
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans ((ctx.rim.hMr_val.2.1 _).2.trans hl1)))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t2]; exact (ctx.rim.hMr_val.2.1 _).2.trans hl2)))
          exact ⟨e1, by simpa only [hmod_eq] using e2⟩
        · right
          have e1 := Option.some.inj (hlb1.symm.trans ((congrArg ctx.rim.M_rim.lab h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t2]; exact (ctx.rim.hMr_val.2.1 _).2.trans hl2)))
          have e2 := Option.some.inj (hlb2.symm.trans ((congrArg (fun x => ctx.rim.M_rim.lab (ctx.rim.M_rim.t0 x)) h).trans
            (by rw [ctx.rim.hMr_val.1.t0_t0]; exact (ctx.rim.hMr_val.2.1 _).2.trans hl1)))
          exact ⟨by simpa only [hmod_eq] using e1, e2⟩
      have hne_kn : nds[k]'(by omega) ≠ nds[k + 1]'(by omega) := fun h => by
        have := (hnds_nd.getElem_inj_iff).mp h; omega
      have hmem1 : nds[k]'(by omega) ∈ bdryY := by
        rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact List.getElem_mem _
      have hmem2 : nds[k + 1]'(by omega) ∈ bdryY := by
        rcases hpair with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact List.getElem_mem _
      obtain ⟨hpb1, hpb2, hgbR, hgbL⟩ := hpos_bounds m
      have hR_lt : ctx.inYR.idxOf (vR m) < ctx.inYR.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.2.2
      have hL_lt : ctx.inYL.idxOf (vL m) < ctx.inYL.length := List.idxOf_lt_length_iff.mpr (hrung_mem m).2.2.1
      have hgap_pos : posR m + 1 < posL m ∧ posL m + 1 < bdryY.length := by
        dsimp only [posR, posL, bdryY]; simp; omega
      have hq_adj : (q = posR m ∧ (q + 1) % bdryY.length = posL m) ∨
          (q = posL m ∧ (q + 1) % bdryY.length = posR m) := by
        rcases hnds_off _ (List.getElem_mem _) hmem1 with h1 | h1 <;>
        rcases hnds_off _ (List.getElem_mem _) hmem2 with h2 | h2
        · exact (hne_kn (h1.trans h2.symm)).elim
        · rcases hpair with ⟨pa, pb⟩ | ⟨pa, pb⟩
          · left; exact ⟨(hnd_bY.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbR.symm)),
              (hnd_bY.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbL.symm))⟩
          · right; exact ⟨(hnd_bY.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbL.symm)),
              (hnd_bY.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbR.symm))⟩
        · rcases hpair with ⟨pa, pb⟩ | ⟨pa, pb⟩
          · right; exact ⟨(hnd_bY.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbL.symm)),
              (hnd_bY.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbR.symm))⟩
          · left; exact ⟨(hnd_bY.getElem_inj_iff).mp (pb.symm.trans (h2.trans hgbR.symm)),
              (hnd_bY.getElem_inj_iff).mp (pa.symm.trans (h1.trans hgbL.symm))⟩
        · exact (hne_kn (h1.trans h2.symm)).elim
      rcases hq_adj with ⟨rfl, hmod⟩ | ⟨rfl, hmod⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hΦT_inSide : ∀ k (hk : k < Φ_T.length),
        onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (Φ_T[k]'hk)) ∧
        onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) := by
      intro k hk
      obtain ⟨_, _, i, hi, _, ⟨e, heA, he_i⟩, hp1, hp2, hch_eq⟩ := hΦT_st ⟨k, hk⟩
      have he_lt : e < S.graph.m := (hR.edge_ends_in_cell (List.getElem_mem i.2) he_i).1
      have hi_eq : i = Rendition.cellOfEdge hR he_lt := by
        obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 e he_lt
        exact (huniq i he_i).trans (huniq _ (Rendition.cellOfEdge_mem hR he_lt)).symm
      have hi_inY : inRecY ctx i := hi_eq ▸ hAeIn e he_lt heA
      have hne_kn : nds[k]'(by omega) ≠ nds[k + 1]'(by omega) := fun h => by
        have := (hnds_nd.getElem_inj_iff).mp h; omega
      have hnot_on := hΦT_not_on k hk
      have hnot_out : ¬ T.map.SameFace T.outerFlag (T.shrunkFace arcChoice i) :=
        fun h => cc_shrunkFace_ne_outer T arcChoice i h.symm
      have ht2_side : ctx.rim.M_rim.SameFaceSide ctx.Γ_RecY (ctx.rim.embR (Φ_T[k]'hk))
          (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) :=
        Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩)
      have hone : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.embR (Φ_T[k]'hk)) ∨
          onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) := by
        by_cases harc : arcChoice i = false
        · left
          have hsf_T : T.map.SameFace (T.shrunkFace arcChoice i) (Φ_T[k]'hk) := by
            simp only [TracedMap.shrunkFace, dite_eq_right hi, harc, Bool.false_eq_true, ↓reduceIte]
            exact (hch_eq ▸ (T.cellData i hi).chord_sameFace_faceA _ hp1 _ hp2 hne_kn).symm
          have hsf_R : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.embR (Φ_T[k]'hk)) :=
            ((ctx.rim.hMr_unt _ hnot_out).2.2.1 _).mpr hsf_T
          exact Relation.EqvGen.trans _ _ _
            ((Map.sameFace_iff_eqvGen.mp hsf_R.symm).mono fun _ _ f => Or.inl f) hi_inY.2
        · have harcT : arcChoice i = true := Bool.eq_true_of_not_eq_false harc
          by_cases hlen2 : R.cells[i].ports.length = 2
          · right
            have hsf_T : T.map.SameFace (T.shrunkFace arcChoice i) (T.map.t2 (Φ_T[k]'hk)) := by
              simp only [TracedMap.shrunkFace, dite_eq_right hi, harcT, ↓reduceIte]
              exact (hch_eq ▸ (T.cellData i hi).chord_t2_faceB_of_two hlen2 _ hp1 _ hp2 hne_kn).symm
            have hsf_R : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.M_rim.t2 (ctx.rim.embR (Φ_T[k]'hk))) := by
              rw [ctx.rim.hMr_t2]; exact ((ctx.rim.hMr_unt _ hnot_out).2.2.1 _).mpr hsf_T
            exact Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp hsf_R.symm).mono fun _ _ f => Or.inl f) hi_inY.2
          · left
            have hsf_T : T.map.SameFace (T.shrunkFace arcChoice i) (Φ_T[k]'hk) := by
              simp only [TracedMap.shrunkFace, dite_eq_right hi, harcT, ↓reduceIte,
                (T.cellData i hi).faceB_eq_of_ne_two hlen2]
              exact (hch_eq ▸ (T.cellData i hi).chord_sameFace_faceA _ hp1 _ hp2 hne_kn).symm
            have hsf_R : ctx.rim.M_rim.SameFace (ctx.rim.embR (T.shrunkFace arcChoice i)) (ctx.rim.embR (Φ_T[k]'hk)) :=
              ((ctx.rim.hMr_unt _ hnot_out).2.2.1 _).mpr hsf_T
            exact Relation.EqvGen.trans _ _ _
              ((Map.sameFace_iff_eqvGen.mp hsf_R.symm).mono fun _ _ f => Or.inl f) hi_inY.2
      rcases hone with h | h
      · exact ⟨h, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ht2_side) h⟩
      · exact ⟨Relation.EqvGen.trans _ _ _ ht2_side h, h⟩
    let Φ : List (Fin M_R.F) := List.ofFn fun k : Fin Φ_T.length =>
      ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
        (ctx.rim.embR (Φ_T[k.1]'k.2)) (Or.inl (hΦT_inSide k.1 k.2).1)
    have hΦ_len : Φ.length = Φ_T.length := List.length_ofFn
    have hΦ_out : ∀ k (hk : k < Φ.length),
        ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (Φ[k]'hk) =
          ctx.rim.embR (Φ_T[k]'(hΦ_len ▸ hk)) := fun k hk => by
      have hge : Φ[k]'hk = ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
          (ctx.rim.embR (Φ_T[k]'(hΦ_len ▸ hk))) (Or.inl (hΦT_inSide k (hΦ_len ▸ hk)).1) := List.getElem_ofFn hk
      rw [hge]; exact Map.splitOut_splitIn _ _ _ _ _
    have hΦT_on_Γ : ∀ k (hk : k < Φ_T.length),
        T.map.OnCycle (T.fullTrace hR (hN.grounded r) (hN.avoids_center r)) (Φ_T[k]'hk) := by
      intro k hk
      obtain ⟨_, _, i, hi, ⟨ka, hka_e, hka_v, hka_eq, he_i⟩, _, hp1, hp2, hch_eq⟩ := hΦT_st ⟨k, hk⟩
      obtain ⟨kb, hkb_v, hkb_eq⟩ := List.mem_iff_getElem.mp (hnds_sub.subset (List.getElem_mem (by omega : k + 1 < nds.length)))
      have hkab : ka < kb := by
        by_contra hge
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hba | rfl
        · have h1 := sublist_idxOf_lt hnds_sub hAp.2.1 (by omega : k < nds.length) (by omega : k + 1 < nds.length) (Nat.lt_succ_self k)
          rw [← hka_eq, ← hkb_eq, List.Nodup.idxOf_getElem hAp.2.1 ka hka_v, List.Nodup.idxOf_getElem hAp.2.1 kb hkb_v] at h1
          omega
        · have hkeq : k = k + 1 := (hnds_nd.getElem_inj_iff).mp (hka_eq.symm.trans hkb_eq); omega
      have hno_mid : ∀ t (ht : t < A.verts.length), ka < t → t < kb → ¬ R.map.IsNode (A.verts[t]'ht) := by
        intro t ht h1 h2 hnd_t
        have ht_mem : A.verts[t]'ht ∈ nds := (hnds_iff _).mpr ⟨List.getElem_mem ht, hnd_t⟩
        obtain ⟨q, hq, hgq⟩ := List.mem_iff_getElem.mp ht_mem
        by_cases hqk : q ≤ k
        · rcases lt_or_eq_of_le hqk with hlt | rfl
          · have hord := sublist_idxOf_lt hnds_sub hAp.2.1 hq (by omega : k < nds.length) hlt
            rw [hgq, ← hka_eq, List.Nodup.idxOf_getElem hAp.2.1 t ht, List.Nodup.idxOf_getElem hAp.2.1 ka hka_v] at hord; omega
          · have := (hAp.2.1.getElem_inj_iff).mp (hgq.symm.trans hka_eq.symm); omega
        · have hkq : k + 1 ≤ q := by omega
          rcases lt_or_eq_of_le hkq with hlt | rfl
          · have hord := sublist_idxOf_lt hnds_sub hAp.2.1 (by omega : k + 1 < nds.length) hq hlt
            rw [hgq, ← hkb_eq, List.Nodup.idxOf_getElem hAp.2.1 t ht, List.Nodup.idxOf_getElem hAp.2.1 kb hkb_v] at hord; omega
          · have := (hAp.2.1.getElem_inj_iff).mp (hgq.symm.trans hkb_eq.symm); omega
      have hon := cc_chord_on_fullTrace_of_subpath T hR (hN.grounded r) (hN.avoids_center r) hAp
        hkab hkb_v ((hnds_iff _).mp (hka_eq ▸ List.getElem_mem (by omega))).2
        ((hnds_iff _).mp (hkb_eq ▸ List.getElem_mem (by omega))).2
        hno_mid (fun t ht _ _ => hAv_C _ (List.getElem_mem ht))
        (fun t ht _ _ => hAeC _ (List.getElem_mem ht)) hi he_i (hka_eq ▸ hp1) (hkb_eq ▸ hp2)
      rwa [hka_eq, hkb_eq, ← hch_eq] at hon
    refine ⟨⟨A, Φ_T, nds, Φ, by omega, hΦ_len, by omega, hAp, ⟨hAf, hAl⟩,
      by simp only [A, Path.reverse, hA0v]; rfl, hAv_C, hAeC, hAeIn,
      hnds_nd, hnds_sub, ⟨hnds_head.trans (congrArg some hAf), hnds_last.trans (congrArg some hAl)⟩,
      hnds_iff, hnds_off,
      fun k hk hkT => hΦ_out k hk, ?_, ?_, ?_, ?_⟩⟩
    · intro k hk hk1 hk2
      have hst := hΦT_st ⟨k, hΦ_len ▸ hk⟩
      have hout := hΦ_out k hk
      refine ⟨?_, ?_⟩
      · change ctx.rim.M_rim.lab _ = _
        rw [hout, ctx.rim.hMr_lab]; exact hst.1
      · change ctx.rim.M_rim.lab (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (M_R.t0 (Φ[k]'hk))) = _
        rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (M_R.t0 (Φ[k]'hk)) =
          ctx.rim.M_rim.t0 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (Φ[k]'hk))
          from Map.splitSide_t0_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle (Φ[k]'hk),
          hout, ctx.rim.hMr_t0, ctx.rim.hMr_lab]; exact hst.2.1
    · intro k hk hk1 hk2
      obtain ⟨_, _, i, hi, ⟨ka, hka_e, hka_v, hka_eq, he_i_ka⟩, ⟨e, heA, he_i⟩, hp1, hp2, hch_eq⟩ := hΦT_st ⟨k, hk⟩
      have he_lt : e < S.graph.m := (hR.edge_ends_in_cell (List.getElem_mem i.2) he_i).1
      have hi_eq : i = Rendition.cellOfEdge hR he_lt := by
        obtain ⟨_, _, huniq⟩ := hR.2.2.2.2.2.2.2.2.1 e he_lt
        exact (huniq i he_i).trans (huniq _ (Rendition.cellOfEdge_mem hR he_lt)).symm
      exact ⟨i, hi, hi_eq ▸ hAeIn e he_lt heA, ⟨ka, hka_e, hka_v, hka_eq, he_i_ka⟩, hp1, hp2, hch_eq⟩
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      have hin := hΦT_inSide k (hΦ_len ▸ hk)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hnot := (Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _).mp h
        rw [hΦ_out k hk] at hnot; exact hnot hin.1
      · have hnot := (Map.splitSide_bdryFace_iff ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle _).mp h
        rw [show ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (M_R.t2 (Φ[k]'hk)) =
          ctx.rim.M_rim.t2 (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (Φ[k]'hk))
          from Map.splitSide_t2_out ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle (Φ[k]'hk),
          hΦ_out k hk] at hnot; exact hnot hin.2
    · intro c hc
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      rw [hΦ_out k hk]
      obtain ⟨g, hg, hse⟩ := hΦT_on_Γ k (hΦ_len ▸ hk)
      exact ⟨ctx.rim.embR g, List.mem_map_of_mem hg, (ctx.rim.hMr_se _ _).mpr hse⟩
  let pkg := fun m : Fin 16 => Classical.choice (hper_m m)
  have hnds0_pkg : ∀ m : Fin 16, (pkg m).nds[0]'(by have := (pkg m).hnds_len; omega) = vR m := fun m => by
    have h := (pkg m).hnds_ends.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by have := (pkg m).hnds_len; omega)] at h
    exact Option.some.inj h
  have hndslast_pkg : ∀ m : Fin 16, (pkg m).nds[(pkg m).Φ.length]'(by have := (pkg m).hnds_len; omega) = vL m := fun m => by
    have h := (pkg m).hnds_ends.2
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by have := (pkg m).hnds_len; omega)] at h
    have h1 : (pkg m).nds[(pkg m).nds.length - 1]'(by have := (pkg m).hnds_len; omega) =
        (pkg m).nds[(pkg m).Φ.length]'(by have := (pkg m).hnds_len; omega) := by congr 1; have := (pkg m).hnds_len; omega
    exact h1.symm.trans (Option.some.inj h)
  have hdiv := fun m : Fin 16 => cc_splitRect_divCycle hMR_val hMR_chi hSbY hlabs_bY hnd_bY hL3_bY
    (hpos_bounds m).1 (hpos_bounds m).2.1 (pkg m).hΦ_pos (pkg m).hnds_len (pkg m).hnds_nd
    ((hnds0_pkg m).trans (hpos_bounds m).2.2.1.symm)
    ((hndslast_pkg m).trans (hpos_bounds m).2.2.2.symm)
    (fun v hv hvb => by
      rcases (pkg m).hnds_off v hv hvb with h | h
      · exact Or.inl (h.trans (hpos_bounds m).2.2.1.symm)
      · exact Or.inr (h.trans (hpos_bounds m).2.2.2.symm))
    (fun k hk => (pkg m).hΦ_st k hk (by have := (pkg m).hnds_len; omega) (by have := (pkg m).hnds_len; omega))
    (pkg m).hΦ_off_b
  let Δ (m : Fin 16) : List (Fin M_R.F) :=
    List.ofFn (fun j : Fin (posL m - posR m) => M_R.faceStep^[posR m + j.1] bY) ++
      (pkg m).Φ.reverse.map M_R.t0
  let InDiskY (m : Fin 16) : Fin M_R.F → Prop := fun z => ¬ M_R.SameFaceSide (Δ m) z bY
  refine ⟨⟨vL, vR, tLY, tRY,
    fun m => by
      have hsp := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutL
      exact ⟨hsp.1, hsp.2.1, ⟨hsp.2.2.1.choose, rfl, hsp.2.2.1.choose_spec⟩, hsp.2.2.2⟩,
    fun m => by
      have hsp := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ colCutR
      exact ⟨hsp.1, hsp.2.1, ⟨hsp.2.2.1.choose, rfl, hsp.2.2.1.choose_spec⟩, hsp.2.2.2⟩,
    fun m => (hrung_mem m).2.2.1, fun m => (hrung_mem m).2.2.2,
    fun m₁ m₂ h => (hrung_ord m₁ m₂ h).2.2.1, fun m₁ m₂ h => (hrung_ord m₁ m₂ h).2.2.2,
    fun m => (pkg m).A, fun m => (pkg m).hA_path, fun m => (pkg m).hA_ends,
    fun m => ⟨(htLR_Y m).1, (htLR_Y m).2, (pkg m).hA_verts_eq⟩,
    fun m => (pkg m).hA_verts_C, fun m => (pkg m).hA_edges_C, fun m => (pkg m).hA_edges_inRec,
    fun m => (pkg m).Φ_T, fun m => (pkg m).nds, fun m => (pkg m).Φ,
    fun m => (pkg m).hΦ_pos, fun m => (pkg m).hΦ_len, fun m => (pkg m).hnds_len,
    fun m => (pkg m).hnds_nd, fun m => (pkg m).hnds_sub, fun m => (pkg m).hnds_ends,
    fun m => (pkg m).hnds_iff, fun m => (pkg m).hΦ_out, fun m => (pkg m).hΦ_st,
    fun m => (pkg m).hΦ_cell, fun m => (pkg m).hΦ_off_b,
    InDiskY, fun m => (hdiv m).2.1, fun m => (hdiv m).2.2.1, fun m => (hdiv m).2.2.2.1,
    fun m => (hdiv m).2.2.2.2.1, ?_, ?_⟩⟩
  · intro m₁ m₂ h12
    have hp1 : posR m₂ < posR m₁ := by
      dsimp only [posR]
      have h1 : ctx.inYR.idxOf (vR m₂) < ctx.inYR.idxOf (vR m₁) := (hrung_ord m₁ m₂ h12).2.2.2
      omega
    have hp2 : posL m₁ < posL m₂ := by
      dsimp only [posL]
      have h1 : ctx.inYL.idxOf (vL m₂) < ctx.inYL.idxOf (vL m₁) := (hrung_ord m₁ m₂ h12).2.2.1
      have h2 : ctx.inYL.idxOf (vL m₁) < ctx.inYL.length := List.idxOf_lt_length_iff.mpr (hrung_mem m₁).2.2.1
      omega
    have hdisj : ∀ v ∈ (pkg m₁).nds, v ∉ (pkg m₂).nds := fun v hv1 hv2 =>
      Set.disjoint_left.mp (hN.disjoint ⟨m₁.1 + 1, by omega⟩ ⟨m₂.1 + 1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega))
        ((pkg m₁).hA_verts_C v ((pkg m₁).hnds_sub.subset hv1))
        ((pkg m₂).hA_verts_C v ((pkg m₂).hnds_sub.subset hv2))
    exact (hdiv m₂).2.2.2.2.2.1 hp1 (hpos_bounds m₁).1 hp2
      (pkg m₁).hΦ_pos (pkg m₁).hnds_len (pkg m₁).hnds_nd
      ((hnds0_pkg m₁).trans (hpos_bounds m₁).2.2.1.symm)
      ((hndslast_pkg m₁).trans (hpos_bounds m₁).2.2.2.symm)
      (fun v hv hvb => by
        rcases (pkg m₁).hnds_off v hv hvb with h | h
        · exact Or.inl (h.trans (hpos_bounds m₁).2.2.1.symm)
        · exact Or.inr (h.trans (hpos_bounds m₁).2.2.2.symm))
      hdisj
      (fun k hk => (pkg m₁).hΦ_st k hk (by have := (pkg m₁).hnds_len; omega) (by have := (pkg m₁).hnds_len; omega))
      (pkg m₁).hΦ_off_b
  · intro i hi_Y hi_out
    obtain ⟨x, z_exit, hsf_x, _, hER, _, _, hexit_cases⟩ :=
      cc_outerΓ15_exit_Y hS hCyl hs18 hw2 hP ctx hi_Y hi_out
    have hx_in : onChosenSide ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y x :=
      Relation.EqvGen.trans _ _ _ ((Map.sameFace_iff_eqvGen.mp hsf_x.symm).mono fun _ _ f => Or.inl f) hi_Y.2
    obtain ⟨hz_mem, hwalk⟩ := cc_exitReach_lift_splitSide ctx.rim.hMr_val ctx.rim.hMr_chi ctx.hΓY_cycle
      (pkg ⟨14, by decide⟩).hΦ_on_Γ hx_in hER
    let x' : Fin M_R.F := ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y x (Or.inl hx_in)
    let f' : Fin M_R.F := ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
      (ctx.rim.embR (T.shrunkFace arcChoice i)) (Or.inl hi_Y.2)
    let ze' : Fin M_R.F := ctx.rim.M_rim.toMap.splitIn ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y z_exit hz_mem
    have hsf_fx : M_R.SameFace f' x' :=
      (Map.splitSide_sameFace_inSide ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle
        (by rw [Map.splitOut_splitIn]; exact hi_Y.2)).mpr (by rw [Map.splitOut_splitIn, Map.splitOut_splitIn]; exact hsf_x)
    have hnot_x' : ¬ InDiskY ⟨14, by decide⟩ x' := by
      refine (hdiv ⟨14, by decide⟩).2.2.2.2.2.2 hwalk ?_
      have hse_pos : ∀ (pos : ℕ) (hpos : pos < ctx.Γ_RecY.length),
          ctx.rim.M_rim.SameEdge z_exit (ctx.Γ_RecY[pos]'hpos) →
          M_R.SameEdge ze' (M_R.faceStep^[pos] bY) := by
        intro pos hpos hse
        have hstep_out : ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y
            (M_R.faceStep^[pos] bY) = ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨pos, hpos⟩) := by
          change ctx.rim.M_rim.toMap.splitOut _ _ _ _ _ ((ctx.rim.M_rim.toMap.splitSide _ _ _ _ _).faceStep^[pos] (ctx.rim.M_rim.toMap.splitBdryFlag _ _ _ _ _)) = _
          rw [Map.splitSide_bdryFace_iterate]
          congr 2; exact Fin.ext (Nat.mod_eq_of_lt hpos)
        have hnorm_se : ctx.rim.M_rim.SameEdge (ctx.Γ_RecY[pos]'hpos)
            (ctx.rim.M_rim.t2 (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨pos, hpos⟩)) := by
          have h1 : ctx.rim.M_rim.SameEdge (ctx.Γ_RecY[pos]'hpos)
              (normCycleFlag ctx.rim.M_rim.toMap ctx.Γ_RecY ctx.side_Y ⟨pos, hpos⟩) := by
            unfold normCycleFlag; split_ifs
            · exact ctx.rim.M_rim.toMap.sameEdge_refl _
            · exact ctx.rim.M_rim.toMap.sameEdge_t2 _
          exact h1.trans (ctx.rim.M_rim.toMap.sameEdge_t2 _)
        have hse_out : ctx.rim.M_rim.SameEdge
            (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y ze')
            (ctx.rim.M_rim.toMap.splitOut ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.Γ_RecY ctx.hΓY_cycle ctx.side_Y (M_R.faceStep^[pos] bY)) := by
          rw [Map.splitOut_splitIn, hstep_out]; exact hse.trans hnorm_se
        rcases (ctx.rim.M_rim.toMap.sameEdge_iff ctx.rim.hMr_val.1).mp hse_out with h | h | h | h
        · exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle h) ▸ M_R.toMap.sameEdge_refl _
        · rw [← Map.splitSide_t0_out] at h
          exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle h) ▸ M_R.toMap.sameEdge_t0 _
        · rw [← Map.splitSide_t2_out] at h
          exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle h) ▸ M_R.toMap.sameEdge_t2 _
        · rw [← Map.splitSide_t2_out, ← Map.splitSide_t0_out] at h
          exact (Map.splitOut_injective ctx.rim.hMr_val.1 ctx.rim.hMr_chi ctx.hΓY_cycle h) ▸
            (M_R.toMap.sameEdge_t2 _).trans (M_R.toMap.sameEdge_t0 _)
      have hlen_Γ : ctx.Γ_RecY.length = bdryY.length := by
        have := congrArg List.length ctx.hΓY_labs; simpa [bdryY] using this
      have hG0Y_len : ctx.G0_Y.length = ctx.inG0Y.length + 1 := by
        have h1 := congrArg List.length ctx.hΓY_labs
        rw [ctx.hΓY_eq] at h1
        simp only [List.length_map, List.length_append, List.length_reverse, List.length_singleton,
          ctx.hΦYR_len, ctx.hΦYL_len, ctx.hrimY_len] at h1
        omega
      have hR14 : ctx.inYR.idxOf (vR ⟨14, by decide⟩) < ctx.inYR.length := List.idxOf_lt_length_iff.mpr (hrung_mem ⟨14, by decide⟩).2.2.2
      have hL14 : ctx.inYL.idxOf (vL ⟨14, by decide⟩) < ctx.inYL.length := List.idxOf_lt_length_iff.mpr (hrung_mem ⟨14, by decide⟩).2.2.1
      rcases hexit_cases with ⟨c, hc, hse⟩ | ⟨j, hj, hj_lt, hse⟩ | ⟨j, hj, hj_lt, hse⟩
      · -- `c ∈ ctx.rimY_fwd` → tail (`≥ posL 14`)!
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        let pos := ctx.Φ_YR.length + ctx.G0_Y.length + ctx.Φ_YL.length + k
        have hpos_lt : pos < ctx.Γ_RecY.length := by
          rw [ctx.hΓY_eq]; simp only [List.length_append, List.length_map, List.length_reverse]; dsimp only [pos]; omega
        have hge : ctx.Γ_RecY[pos]'hpos_lt = ctx.rimY_fwd[k]'hk := by
          simp only [ctx.hΓY_eq, pos]
          rw [List.getElem_append_right (by simp only [List.length_append, List.length_map, List.length_reverse]; omega)]
          simp only [List.length_append, List.length_map, List.length_reverse, Nat.add_sub_cancel_left]
        refine ⟨pos, hlen_Γ ▸ hpos_lt, ?_, hse_pos pos hpos_lt (hge ▸ hse)⟩
        dsimp only [pos, posL]
        rw [ctx.hΦYR_len, hG0Y_len, ctx.hΦYL_len]; omega
      · -- `Φ_YL[j]` with `j < ([yYL] ++ inYL ++ [vYL]).idxOf (vL 14)`!
        let pos := ctx.Φ_YR.length + ctx.G0_Y.length + (ctx.Φ_YL.length - 1 - j)
        have hpos_lt : pos < ctx.Γ_RecY.length := by
          rw [ctx.hΓY_eq]; simp only [List.length_append, List.length_map, List.length_reverse]; dsimp only [pos]; omega
        have hge : ctx.Γ_RecY[pos]'hpos_lt = ctx.rim.M_rim.t0 (ctx.rim.embR (ctx.Φ_YL[j]'hj)) := by
          simp only [ctx.hΓY_eq, pos]
          rw [List.getElem_append_left (by simp only [List.length_append, List.length_map, List.length_reverse]; omega),
              List.getElem_append_right (by simp only [List.length_append, List.length_map, List.length_reverse]; omega)]
          simp only [List.length_append, List.length_map, List.length_reverse, List.getElem_map,
            List.getElem_reverse, Nat.add_sub_cancel_left]
          congr 3; omega
        have hidx_eq : ([ctx.yYL] ++ ctx.inYL ++ [ctx.vYL]).idxOf (vL ⟨14, by decide⟩) = 1 + ctx.inYL.idxOf (vL ⟨14, by decide⟩) := by
          have hne_y : ctx.yYL ≠ vL ⟨14, by decide⟩ := fun h => by
            have hy_pos : bdryY[3 + ctx.inYR.length + ctx.inG0Y.length + ctx.inYL.length]'(by dsimp only [bdryY]; simp; omega) = ctx.yYL := by
              dsimp only [bdryY]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_singleton, List.length_reverse]
              have : 3 + ctx.inYR.length + ctx.inG0Y.length + ctx.inYL.length -
                  (1 + ctx.inYR.length + 1 + ctx.inG0Y.length + 1 + ctx.inYL.length) = 0 := by omega
              simp [this]
            have heq_idx := (hnd_bY.getElem_inj_iff).mp (hy_pos.trans (h.trans (hpos_bounds ⟨14, by decide⟩).2.2.2.symm))
            dsimp only [posL] at heq_idx
            omega
          simp only [List.cons_append, List.nil_append, List.idxOf_cons_ne _ hne_y]
          have hmem : vL ⟨14, by decide⟩ ∈ ctx.inYL := (hrung_mem ⟨14, by decide⟩).2.2.1
          rw [List.idxOf_append_of_mem hmem]; omega
        change j < ([ctx.yYL] ++ ctx.inYL ++ [ctx.vYL]).idxOf (vL ⟨14, by decide⟩) at hj_lt
        refine ⟨pos, hlen_Γ ▸ hpos_lt, ?_, hse_pos pos hpos_lt (hge ▸ hse.trans (ctx.rim.M_rim.toMap.sameEdge_t0 _))⟩
        rw [hidx_eq] at hj_lt
        dsimp only [pos, posL]
        rw [ctx.hΦYR_len, hG0Y_len, ctx.hΦYL_len]; omega
      · -- `Φ_YR[j]` with `j < ([yYR] ++ inYR ++ [vYR]).idxOf (vR 14) = posR 14`!
        have hpos_lt : j < ctx.Γ_RecY.length := by
          rw [ctx.hΓY_eq]; simp only [List.length_append, List.length_map]; omega
        have hge : ctx.Γ_RecY[j]'hpos_lt = ctx.rim.embR (ctx.Φ_YR[j]'hj) := by
          simp only [ctx.hΓY_eq]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_map]
        have hidx_eq : ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR]).idxOf (vR ⟨14, by decide⟩) = posR ⟨14, by decide⟩ := by
          have hne_y : ctx.yYR ≠ vR ⟨14, by decide⟩ := fun h => by
            have h1 : ctx.yYR ∈ ctx.inYR := h ▸ (hrung_mem ⟨14, by decide⟩).2.2.2
            have hnd1 : ([ctx.yYR] ++ ctx.inYR).Nodup :=
              hnd_bY.sublist (by simp only [bdryY, List.append_assoc]; exact List.sublist_append_left _ _)
            exact (List.nodup_cons.mp (by simpa using hnd1)).1 h1
          dsimp only [posR]; simp only [List.cons_append, List.nil_append, List.idxOf_cons_ne _ hne_y]
          have hmem : vR ⟨14, by decide⟩ ∈ ctx.inYR := (hrung_mem ⟨14, by decide⟩).2.2.2
          rw [List.idxOf_append_of_mem hmem]; omega
        change j < ([ctx.yYR] ++ ctx.inYR ++ [ctx.vYR]).idxOf (vR ⟨14, by decide⟩) at hj_lt
        refine ⟨j, hlen_Γ ▸ hpos_lt, ?_, hse_pos j hpos_lt (hge ▸ hse)⟩
        rw [hidx_eq] at hj_lt; omega
    intro hf_in
    exact hnot_x' (fun h => hf_in (Relation.EqvGen.trans _ _ _
      ((Map.sameFace_iff_eqvGen.mp hsf_fx).mono fun _ _ f => Or.inl f) h))

end RecDivDataSection

end Wall

end MinorDecomp
