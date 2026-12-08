module

public import MinorDecomp.Society.DiskBuildMath
public import MinorDecomp.Society.DiskAlgoParts2
public import WordRAM.Std.SortRec
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.3 (A vortex-free disk test) — Word-RAM subroutines, part 3

This file implements and verifies the outer-face detection, triangular-face collection,
single-pass batch `PosRot` expansion, and `NodeMap` encoding subroutines for Lemma 8.3
(`lem:r5s-rural`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time*:

1. `evenStep` and `emitSortedTri`: constant-time primitives for `d ↦ P.nextDart (twin d)` and
   emitting a sorted triple record `sort3 a b c ++ [tag]`.
2. `findOuterRim`: finds the boundary cycle dart `d_0` (`vNew Ω[0] → vNew Ω[1]`) in `P_0` and
   determines `isEven ∈ {false, true}` so that `f_out` has length `|Ω|` and carries `Ω` in cyclic
   order.
3. `markOuterEven` and `collectTriFaces`: marks the `|Ω|` even-orbit darts of `f_out` and emits
   width-4 records `[s0, s1, s2, 2 * z]` (`s0 ≤ s1 ≤ s2`) for every non-outer triangular face.
4. `computeParEnter`, `emitParBeforePairs`, `emitParAfterPairs`, `emitLoopAfterPairs`,
   `emitDartExpansion`, `buildExpandedRot`: implement the single-pass batch expansion matching
   `diskFinalRot_basic` (`DiskBuildMath.lean`) in linear time.
5. `emitPosRotNodeMap`: emits `(P.toNodeMap (fun u => if u < nB then some (vOld u) else none)).encode`
   (`1 + 16 * P.m` words) in linear time (reused for both `Disk` and `Cylinder`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Planarity

namespace MinorDecomp

private lemma free_split_add2 (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  unfold Assn.free
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

/-! ## Section 1: Constant-time primitives `evenStep` and `emitSortedTri` -/

/-- One step of the even-flag face walk on darts of `P`: `d ↦ P.nextDart (twin d)`. -/
def evenFaceNext (P : PosRot) (d : ℕ) : ℕ :=
  P.nextDart (twin d)

theorem evenFaceNext_lt {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) :
    evenFaceNext P d < 2 * P.m :=
  P.nextDart_lt hP (twin_lt hd)

theorem evenFaceNext_iterate_lt {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) (k : ℕ) :
    (evenFaceNext P)^[k] d < 2 * P.m := by
  induction k with
  | zero => exact hd
  | succ k ih => rw [Function.iterate_succ_apply']; exact evenFaceNext_lt hP ih

theorem toMap_faceStep_iterate_even {P : PosRot} (hP : P.IsValid) {d : ℕ} (hd : d < 2 * P.m) (k : ℕ) :
    P.toMap.faceStep^[k] ⟨2 * d, by dsimp [PosRot.toMap]; wr_omega⟩ =
      ⟨2 * (evenFaceNext P)^[k] d, by
        have := evenFaceNext_iterate_lt hP hd k; dsimp [PosRot.toMap]; wr_omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hdk := evenFaceNext_iterate_lt hP hd k
    rw [Function.iterate_succ_apply', ih, P.toMap_faceStep_even hP _ hdk]
    exact Fin.ext (by simp only [evenFaceNext, Function.iterate_succ_apply'])

private lemma posRotOrigList_getElem {P : PosRot} {d : ℕ} (hd : d < 2 * P.m) :
    (posRotOrigList P)[d]'(by simp [posRotOrigList]; exact hd) = P.origin d := by
  simp [posRotOrigList]

private lemma posRotNextList_getElem {P : PosRot} {d : ℕ} (hd : d < 2 * P.m) :
    (posRotNextList P)[d]'(by simp [posRotNextList]; exact hd) = P.nextDart d := by
  simp [posRotNextList]

private lemma posRotPrevList_getElem {P : PosRot} {d : ℕ} (hd : d < 2 * P.m) :
    (posRotPrevList P)[d]'(by simp [posRotPrevList]; exact hd) = P.prevDart d := by
  simp [posRotPrevList]

/-- Return `P.nextDart (twin d)` from `pNext = posRotNextList P`. -/
wram_def evenStep (pNext, d) {
  if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
  r := mem[pNext + tw]
  return r
}

def evenStepSpec (w : ℕ) : Spec (PosRot × ℕ) where
  pre := fun (P, d) args => ⨆ pNext : ℕ,
    ⌜args = [pNext, d] ∧ P.IsValid ∧ d < 2 * P.m ∧
      pNext + 2 * P.m < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list pNext (posRotNextList P)
  post := fun (P, d) args v => ⨆ pNext : ℕ,
    ⌜args = [pNext, d] ∧ v = evenFaceNext P d⌝ *
    Assn.list pNext (posRotNextList P)

theorem evenStep_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some evenStep) :
    Meets w p f ((evenStepSpec w).withCost fun _ _ => 30) := by
  sep_enter ⟨P, d⟩ with hP hd hpN hw2
  have hln : (posRotNextList P).length = 2 * P.m := by simp [posRotNextList]
  have htw_lt : twin d < 2 * P.m := twin_lt hd
  sep_step -- if d % 2 == 0
  · have htw_eq : d + 1 = twin d := by unfold twin; rw [ite_pos' hcond]
    sep_step
    sep_step with hr_v
    have hr_val : (posRotNextList P)[d + 1]'(by wr_omega) = evenFaceNext P d := by
      simp only [posRotNextList, List.getElem_map, List.getElem_range, htw_eq, evenFaceNext]
    rw [hr_val] at hr_v; subst hr_v
    sep_run
  · have htw_eq : d - 1 = twin d := by unfold twin; rw [ite_neg' hcond]
    sep_step
    sep_step with hr_v
    have hr_val : (posRotNextList P)[d - 1]'(by wr_omega) = evenFaceNext P d := by
      simp only [posRotNextList, List.getElem_map, List.getElem_range, htw_eq, evenFaceNext]
    rw [hr_val] at hr_v; subst hr_v
    sep_run

/-- Pure 3-element sort returning `[s0, s1, s2]` with `s0 ≤ s1 ≤ s2`. -/
def sort3 (a b c : ℕ) : List ℕ :=
  let (x, y) := if b < a then (b, a) else (a, b)
  let (y', z) := if c < y then (c, y) else (y, c)
  let (x', y'') := if y' < x then (y', x) else (x, y')
  [x', y'', z]

theorem sort3_spec (a b c : ℕ) :
    ∃ s0 s1 s2, sort3 a b c = [s0, s1, s2] ∧ s0 ≤ s1 ∧ s1 ≤ s2 ∧
      ({s0, s1, s2} : Finset ℕ) = {a, b, c} := by
  unfold sort3; dsimp only
  split_ifs <;> refine ⟨_, _, _, rfl, by wr_omega, by wr_omega, ?_⟩ <;> ext x <;> simp <;> tauto

/-- Sort `(a, b, c)` into non-decreasing order and write `[s0, s1, s2, tag]` at `dst .. dst + 3`. -/
wram_def emitSortedTri (a, b, c, tag, dst) {
  if b < a { x := b; y := a } else { x := a; y := b }
  if c < y { y1 := c; z := y } else { y1 := y; z := c }
  if y1 < x { x1 := y1; y2 := x } else { x1 := x; y2 := y1 }
  mem[dst] := x1
  mem[dst + 1] := y2
  mem[dst + 2] := z
  mem[dst + 3] := tag
  return 0
}

def emitSortedTriSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (a, b, c, tag) args => ⨆ dst : ℕ,
    ⌜args = [a, b, c, tag, dst] ∧ dst + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.free dst 4
  post := fun (a, b, c, tag) args v => ⨆ dst : ℕ,
    ⌜args = [a, b, c, tag, dst] ∧ v = 0⌝ *
    Assn.list dst (sort3 a b c ++ [tag])

theorem emitSortedTri_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitSortedTri) :
    Meets w p f ((emitSortedTriSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨a, b, c, tag⟩ with hdst hw3
  have h4 : Assn.free dst 4 = (dst ↦ 0) * (dst + 1 ↦ 0) * (dst + 2 ↦ 0) * (dst + 3 ↦ 0) := by
    change Assn.list dst [0, 0, 0, 0] = _
    simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl
  sep_apply h4
  have hmerge : ∀ s0 s1 s2,
      (dst ↦ s0) * (dst + 1 ↦ s1) * (dst + 2 ↦ s2) * (dst + 3 ↦ tag) =
      Assn.list dst ([s0, s1, s2] ++ [tag]) := fun s0 s1 s2 => by
    simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]; ac_rfl
  sep_run
  all_goals (
    unfold sort3; dsimp only
    split_ifs <;> try wr_omega
    rw [← hmerge]
    exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl)
      (le_of_eq (by ac_rfl)))

/-! ## Section 2: `findOuterRim` -/

/-- Scan the darts leaving `u0 = embR[Ω[0]]` in `P_0` to find `d_0` with target `u1 = embR[Ω[1]]`,
then walk `omLen` steps along `evenStep` to decide `isEven ∈ {0, 1}`. Returns `2 * d_0 + isEven`. -/
wram_def findOuterRim (stepP : ℕ) (p0Off, p0Rot, p0Next, p0Orig, embR, omPtr, omLen) {
  v0 := mem[omPtr]
  v1 := mem[omPtr + 1]
  u0 := mem[embR + v0]
  u1 := mem[embR + v1]
  s0 := mem[p0Off + u0]
  s1 := mem[p0Off + u0 + 1]
  d0 := 0
  for k in s0 .. s1 {
    d := mem[p0Rot + k]
    if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
    tgt := mem[p0Orig + tw]
    if tgt == u1 { d0 := d } else { skip }
    d := 0; tw := 0; tgt := 0
  }
  cur := d0
  ok := 1
  for i in 0 .. omLen {
    vi := mem[omPtr + i]
    ui := mem[embR + vi]
    org := mem[p0Orig + cur]
    if org == ui { skip } else { ok := 0 }
    cur := stepP(p0Next, cur)
    vi := 0; ui := 0; org := 0
  }
  if cur == d0 { skip } else { ok := 0 }
  return d0 + d0 + ok
}

def findOuterRimSpec (w : ℕ) :
    Spec (Society × Finset ℕ × ℕ × (ℕ → ℕ) × (ℕ → ℕ) × List ℕ × PosRot) where
  pre := fun (S, B, nB, vOld, vNew, embR, P_0) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (er : ℕ) (omPtr : ℕ),
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, er, omPtr, S.sites.length] ∧
      S.IsValid ∧ 4 ≤ S.sites.length ∧ IsLinkedBag S.graph S.sites.toFinset B 4 ∧
      P_0.IsValid ∧ P_0.toMap.IsClosed ∧ P_0.n = nB ∧
      (∀ i < nB, vOld i ∈ B) ∧ (∀ i < nB, vNew (vOld i) = i) ∧
      (∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v) ∧
      (∀ v ∈ S.sites, v < embR.length ∧ embR.getD v 0 = vNew v) ∧
      (∃ d_0, d_0 < 2 * P_0.m ∧ P_0.origin d_0 = vNew (S.sites.getD 0 0) ∧
        P_0.target d_0 = vNew (S.sites.getD 1 0)) ∧
      (∀ d_0 (hd_0 : d_0 < 2 * P_0.m),
        P_0.origin d_0 = vNew (S.sites.getD 0 0) →
        P_0.target d_0 = vNew (S.sites.getD 1 0) →
        ∃ isEven : Bool,
          let f_out : Fin P_0.toMap.F :=
            if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
            else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
          P_0.toMap.faceLength f_out = S.sites.length ∧
          ∀ i : Fin S.sites.length,
            vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = S.sites[i]) ∧
      p0Off + nB + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      er + embR.length < 2 ^ w ∧ omPtr + S.sites.length < 2 ^ w ∧
      4 * P_0.m + 4 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list er embR * Assn.list omPtr S.sites
  post := fun (S, _B, _nB, vOld, vNew, embR, P_0) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (p0Next : ℕ) (p0Orig : ℕ) (er : ℕ) (omPtr : ℕ)
      (d_0 : ℕ) (isEven : Bool),
    ⌜args = [p0Off, p0Rot, p0Next, p0Orig, er, omPtr, S.sites.length] ∧
      v = 2 * d_0 + isEven.toNat ∧
      ∃ hd_0 : d_0 < 2 * P_0.m,
        P_0.origin d_0 = vNew (S.sites.getD 0 0) ∧
        P_0.target d_0 = vNew (S.sites.getD 1 0) ∧
        let f_out : Fin P_0.toMap.F :=
          if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
          else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
        P_0.toMap.faceLength f_out = S.sites.length ∧
        ∀ i : Fin S.sites.length,
          vOld (P_0.origin ((P_0.toMap.faceStep^[i.1] f_out).1 / 2)) = S.sites[i]⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list er embR * Assn.list omPtr S.sites

private theorem faceLength_eq_of_sites_loop {P : PosRot} (hP : P.IsValid)
    {B : Finset ℕ} {nB : ℕ} {vOld vNew : ℕ → ℕ}
    (hvOld_vNew : ∀ v ∈ B, vNew v < nB ∧ vOld (vNew v) = v)
    {S : Society} (hS : S.IsValid) (hΩ4 : 4 ≤ S.sites.length) (hΩB : S.sites.toFinset ⊆ B)
    {d_0 : ℕ} (hd_0 : d_0 < 2 * P.m)
    (hstep : ∀ i : Fin S.sites.length, P.origin ((evenFaceNext P)^[i.1] d_0) = vNew S.sites[i])
    (hret : (evenFaceNext P)^[S.sites.length] d_0 = d_0) :
    let f_out : Fin P.toMap.F := ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
    P.toMap.faceLength f_out = S.sites.length ∧
    ∀ i : Fin S.sites.length, vOld (P.origin ((P.toMap.faceStep^[i.1] f_out).1 / 2)) = S.sites[i] := by
  intro f_out
  have hlab : ∀ i : Fin S.sites.length,
      vOld (P.origin ((P.toMap.faceStep^[i.1] f_out).1 / 2)) = S.sites[i] := by
    intro i
    rw [toMap_faceStep_iterate_even hP hd_0 i.1]
    have hdiv : (2 * (evenFaceNext P)^[i.1] d_0) / 2 = (evenFaceNext P)^[i.1] d_0 := by wr_omega
    dsimp only; rw [hdiv, hstep i]
    exact (hvOld_vNew S.sites[i] (hΩB (List.mem_toFinset.mpr (List.getElem_mem i.2)))).2
  refine ⟨?_, hlab⟩
  have hper : Function.IsPeriodicPt P.toMap.faceStep S.sites.length f_out := by
    show P.toMap.faceStep^[S.sites.length] f_out = f_out
    rw [toMap_faceStep_iterate_even hP hd_0 S.sites.length]
    exact Fin.ext (by dsimp only [f_out]; rw [hret])
  have hfl_pos : 0 < P.toMap.faceLength f_out :=
    Function.minimalPeriod_pos_of_mem_periodicPts ⟨S.sites.length, by wr_omega, hper⟩
  have hfl_le : P.toMap.faceLength f_out ≤ S.sites.length :=
    Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper
  by_contra hne
  have hlt : P.toMap.faceLength f_out < S.sites.length := by wr_omega
  have hfix : P.toMap.faceStep^[P.toMap.faceLength f_out] f_out = f_out :=
    Function.iterate_minimalPeriod
  have hsite_eq : S.sites[P.toMap.faceLength f_out]'hlt = S.sites[0]'(by wr_omega) := by
    have h1 := hlab ⟨P.toMap.faceLength f_out, hlt⟩
    have h2 := hlab ⟨0, by wr_omega⟩
    dsimp only at h1 h2
    rw [hfix] at h1
    exact h1.symm.trans h2
  have hnd : S.sites.Nodup := hS.2.1
  have hidx := (List.Nodup.getElem_inj_iff hnd).mp hsite_eq
  wr_omega

theorem findOuterRim_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hproc : p.procs[f]? = some (findOuterRim stepP))
    (hstep : Meets w p stepP ((evenStepSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((findOuterRimSpec w).withCost fun x _ =>
      120 * x.2.2.2.2.2.2.m + 95 * x.1.sites.length + 120) := by
  sep_enter ⟨S, B, nB, vOld, vNew, embR, P_0⟩ with
    hS hΩ4 hB hP0 hCl0 hPn hvOld_mem hvNew_vOld hvOld_vNew hembR hex_d0 houter_ex
    hp0Off hp0Rot hp0Next hp0Orig her homP h4m hw2
  have hΩB : S.sites.toFinset ⊆ B := hB.1
  have hflat := posRot_flatten_eq_targets hP0
  have hstart_tot := posRot_start_eq_two_m hP0
  have hlo : (posRotOffsets P_0).length = nB + 1 := by rw [posRotOffsets, length_offsets, hPn]
  have hlt : P_0.rot.flatten.length = 2 * P_0.m := by rw [hP0.rot_perm.length_eq, List.length_range]
  have hln : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hlog : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  have hv0_mem : S.sites[0]'(by wr_omega) ∈ B := hΩB (List.mem_toFinset.mpr (List.getElem_mem (by wr_omega)))
  have hv1_mem : S.sites[1]'(by wr_omega) ∈ B := hΩB (List.mem_toFinset.mpr (List.getElem_mem (by wr_omega)))
  have hu0_lt : vNew (S.sites[0]'(by wr_omega)) < nB := (hvOld_vNew _ hv0_mem).1
  have hu1_lt : vNew (S.sites[1]'(by wr_omega)) < nB := (hvOld_vNew _ hv1_mem).1
  have hv0_er := hembR _ (List.getElem_mem (by wr_omega : 0 < S.sites.length))
  have hv1_er := hembR _ (List.getElem_mem (by wr_omega : 1 < S.sites.length))
  have hu0_get : embR[S.sites[0]'(by wr_omega)]'hv0_er.1 = vNew (S.sites[0]'(by wr_omega)) := by
    rw [← List.getD_eq_getElem _ 0]; exact hv0_er.2
  have hu1_get : embR[S.sites[1]'(by wr_omega)]'hv1_er.1 = vNew (S.sites[1]'(by wr_omega)) := by
    rw [← List.getD_eq_getElem _ 0]; exact hv1_er.2
  have hgd0 : S.sites.getD 0 0 = S.sites[0]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  have hgd1 : S.sites.getD 1 0 = S.sites[1]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
  rw [hgd0, hgd1] at hex_d0
  wr_set u0 := vNew (S.sites[0]'(by wr_omega))
  wr_set u1 := vNew (S.sites[1]'(by wr_omega))
  have hO0 : (posRotOffsets P_0)[u0]'(by wr_omega) = start (fun v => P_0.rot.getD v []) u0 := by
    rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
  have hO1 : (posRotOffsets P_0)[u0 + 1]'(by wr_omega) =
      start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length := by
    rw [← List.getD_eq_getElem _ 0, show (posRotOffsets P_0).getD (u0 + 1) 0 =
      start (fun v => P_0.rot.getD v []) (u0 + 1) from offsets_getD _ (by wr_omega), start_succ]
  have hmono : start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length ≤ 2 * P_0.m := by
    rw [← start_succ, ← hstart_tot]; exact start_mono _ (by wr_omega)
  sep_step; subst hv0 -- v0
  sep_step; subst hv1 -- v1
  sep_step; rw [hu0_get] at hu0_1; subst hu0_1 -- u0
  sep_step; rw [hu1_get] at hu1_1; subst hu1_1 -- u1
  sep_step; rw [hO0] at hs0; subst hs0 -- s0
  sep_step; rw [hO1] at hs1; subst hs1 -- s1
  sep_step -- d0 := 0
  sep_for (fun k (d0v : ℕ) =>
    ⟨[p0Off, p0Rot, p0Next, p0Orig, er, omPtr, S.sites.length,
      S.sites[0]'(by wr_omega), S.sites[1]'(by wr_omega), u0, u1,
      start (fun v => P_0.rot.getD v []) u0,
      start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length,
      d0v, k, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      (∃ t < k - start (fun v => P_0.rot.getD v []) u0,
        ∃ ht : t < (P_0.rot.getD u0 []).length,
        P_0.target ((P_0.rot.getD u0 [])[t]'ht) = u1) →
      (d0v < 2 * P_0.m ∧ P_0.origin d0v = u0 ∧ P_0.target d0v = u1),
      45 * (start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length - k) +
        95 * S.sites.length + 55,
      [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
       Assn.list p0Next (posRotNextList P_0), Assn.list p0Orig (posRotOrigList P_0),
       Assn.list er embR, Assn.list omPtr S.sites]⟩)
    with d0v
  · wr_set j := k - start (fun v => P_0.rot.getD v []) u0
    have hj_lt : j < (P_0.rot.getD u0 []).length := by wr_omega
    have hd_get : P_0.rot.flatten[k]'(by wr_omega) = (P_0.rot.getD u0 [])[j]'hj_lt := by
      have h1 : P_0.rot.flatten.getD k 0 = (P_0.rot.getD u0 []).getD j 0 := by
        rw [hflat, show k = start (fun v => P_0.rot.getD v []) u0 + j by wr_omega]
        exact targets_getD (hPn ▸ hu0_lt) hj_lt
      rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ hj_lt]
    wr_set dv := (P_0.rot.getD u0 [])[j]'hj_lt
    have hd_spec := hP0.rot_mem u0 (hPn ▸ hu0_lt) dv (List.getElem_mem hj_lt)
    have htw_lt : twin dv < 2 * P_0.m := twin_lt hd_spec.1
    sep_step -- d
    rw [hd_get] at hd; subst hd
    sep_step -- if d % 2 == 0
    · have htw_eq : dv + 1 = twin dv := by unfold twin; rw [ite_pos' hcond]
      sep_step -- tw := d + 1
      sep_step -- tgt := mem[p0Orig + tw]
      have htgt_val : (posRotOrigList P_0)[dv + 1]'(by wr_omega) = P_0.target dv := by
        simp only [posRotOrigList, List.getElem_map, List.getElem_range, htw_eq, PosRot.target]
      rw [htgt_val] at htgt; subst htgt
      sep_step -- if tgt == u1
      · sep_run
      · sep_run
        rintro ⟨t, ht_lt, htl, ht_tgt⟩
        by_cases htj : t = j
        · subst htj; exact absurd ht_tgt hcond_1
        · exact hinv ⟨t, by wr_omega, htl, ht_tgt⟩
    · have htw_eq : dv - 1 = twin dv := by unfold twin; rw [ite_neg' hcond]
      sep_step -- tw := d - 1
      sep_step -- tgt := mem[p0Orig + tw]
      have htgt_val : (posRotOrigList P_0)[dv - 1]'(by wr_omega) = P_0.target dv := by
        simp only [posRotOrigList, List.getElem_map, List.getElem_range, htw_eq, PosRot.target]
      rw [htgt_val] at htgt; subst htgt
      sep_step -- if tgt == u1
      · sep_run
      · sep_run
        rintro ⟨t, ht_lt, htl, ht_tgt⟩
        by_cases htj : t = j
        · subst htj; exact absurd ht_tgt hcond_1
        · exact hinv ⟨t, by wr_omega, htl, ht_tgt⟩
  · have hex_in : ∃ t < (P_0.rot.getD u0 []).length,
        ∃ ht : t < (P_0.rot.getD u0 []).length, P_0.target ((P_0.rot.getD u0 [])[t]'ht) = u1 := by
      obtain ⟨dw, hdw_lt, hdw_o, hdw_t⟩ := hex_d0
      have hdw_mem : dw ∈ P_0.rot.getD u0 [] := by
        have hmem_f : dw ∈ P_0.rot.flatten := hP0.rot_perm.mem_iff.mpr (List.mem_range.mpr hdw_lt)
        obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hmem_f
        obtain ⟨v, hv, rfl⟩ := List.mem_iff_getElem.mp hl
        have hvn : v < P_0.n := hP0.rot_len ▸ hv
        have hd_g : dw ∈ P_0.rot.getD v [] := by rw [List.getD_eq_getElem _ _ hv]; exact hdl
        have hvo := (hP0.rot_mem v hvn dw hd_g).2
        rw [← hdw_o, hvo]; exact hd_g
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hdw_mem
      exact ⟨t, ht, ht, hdw_t⟩
    have hd0_ok : d0v < 2 * P_0.m ∧ P_0.origin d0v = u0 ∧ P_0.target d0v = u1 := by
      apply hinv; simpa [Nat.add_sub_cancel_left] using hex_in
    obtain ⟨hd0_lt, hd0_orig, hd0_tgt⟩ := hd0_ok
    sep_step -- cur := d0
    sep_step -- ok := 1
    sep_for (fun i (okv : ℕ) =>
      ⟨[p0Off, p0Rot, p0Next, p0Orig, er, omPtr, S.sites.length,
        S.sites[0]'(by wr_omega), S.sites[1]'(by wr_omega), u0, u1,
        start (fun v => P_0.rot.getD v []) u0,
        start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length,
        d0v, start (fun v => P_0.rot.getD v []) u0 + (P_0.rot.getD u0 []).length,
        0, 0, 0, (evenFaceNext P_0)^[i] d0v, okv, i, 0, 0, 0],
        (¬ 2 ≤ okv) ∧
          (okv = 1 ↔ ∀ t < i, ∀ ht : t < S.sites.length,
            P_0.origin ((evenFaceNext P_0)^[t] d0v) = vNew (S.sites[t]'ht)),
        80 * (S.sites.length - i) + 30,
        [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
         Assn.list p0Next (posRotNextList P_0), Assn.list p0Orig (posRotOrigList P_0),
         Assn.list er embR, Assn.list omPtr S.sites]⟩)
      with okv
    · wr_set curv := (evenFaceNext P_0)^[i] d0v
      have hcur_lt : curv < 2 * P_0.m := evenFaceNext_iterate_lt hP0 hd0_lt i
      have hi_lt : i < S.sites.length := by wr_omega
      have hvi_er := hembR _ (List.getElem_mem hi_lt)
      have hui_get : embR[S.sites[i]'hi_lt]'hvi_er.1 = vNew (S.sites[i]'hi_lt) := by
        rw [← List.getD_eq_getElem _ 0]; exact hvi_er.2
      have hcur_next : evenFaceNext P_0 curv = (evenFaceNext P_0)^[i + 1] d0v := by
        rw [Function.iterate_succ_apply']
      sep_step; subst hvi -- vi
      sep_step; rw [hui_get] at hui; subst hui -- ui
      sep_step; rw [posRotOrigList_getElem hcur_lt] at horg; subst horg -- org
      sep_step -- if org == ui
      · sep_step -- skip
        sep_step from (P_0, curv) -- cur := stepP(p0Next, cur)
        sep_run
        rw [hinv_1_1]
        refine ⟨fun h t ht htl => ?_, fun h t ht htl => h t (by wr_omega) htl⟩
        by_cases hti : t = i
        · subst hti; exact hcond
        · exact h t (by wr_omega) htl
      · sep_step -- ok := 0
        sep_step from (P_0, curv) -- cur := stepP(p0Next, cur)
        sep_run
        exact ⟨fun h => by wr_omega, fun h => absurd (h i (by wr_omega) hi_lt) hcond⟩
    · obtain ⟨isEven_ex, hfl_ex, hlab_ex⟩ := houter_ex d0v hd0_lt
        (by rw [hgd0]; exact hd0_orig) (by rw [hgd1]; exact hd0_tgt)
      sep_step -- if cur == d0
      · sep_step; sep_step -- skip; return
        by_cases hok0 : okv = 0
        · subst hok0
          have hfalse_ex : isEven_ex = false := by
            by_contra hne
            have htr : isEven_ex = true := by cases isEven_ex; exact absurd rfl hne; rfl
            subst htr
            have hall : ∀ t < S.sites.length, ∀ ht : t < S.sites.length,
                P_0.origin ((evenFaceNext P_0)^[t] d0v) = vNew (S.sites[t]'ht) := by
              intro t _ ht
              have h1 := hlab_ex ⟨t, ht⟩
              simp only [↓reduceIte] at h1
              rw [toMap_faceStep_iterate_even hP0 hd0_lt t] at h1
              have hdiv : (2 * (evenFaceNext P_0)^[t] d0v) / 2 = (evenFaceNext P_0)^[t] d0v := by wr_omega
              dsimp only at h1; rw [hdiv] at h1
              have ho_lt : P_0.origin ((evenFaceNext P_0)^[t] d0v) < nB :=
                hPn ▸ P_0.origin_lt hP0 (evenFaceNext_iterate_lt hP0 hd0_lt t)
              rw [← hvNew_vOld _ ho_lt, h1]; rfl
            have h1 := hinv_1_1.mpr hall; wr_omega
          subst hfalse_ex
          sep_exists p0Off, p0Rot, p0Next, p0Orig, er, omPtr, d0v, false
          · simp; wr_omega
          · exact ⟨hd0_lt, by rw [hgd0]; exact hd0_orig, by rw [hgd1]; exact hd0_tgt, hfl_ex, hlab_ex⟩
        · have hok1 : okv = 1 := by wr_omega
          subst hok1
          have hstep_all : ∀ i : Fin S.sites.length,
              P_0.origin ((evenFaceNext P_0)^[i.1] d0v) = vNew S.sites[i] :=
            fun i => hinv_1_1.mp rfl i.1 i.2 i.2
          have ⟨hfl_t, hlab_t⟩ := faceLength_eq_of_sites_loop hP0 hvOld_vNew hS hΩ4 hΩB hd0_lt hstep_all hcond
          sep_exists p0Off, p0Rot, p0Next, p0Orig, er, omPtr, d0v, true
          · simp; wr_omega
          · exact ⟨hd0_lt, by rw [hgd0]; exact hd0_orig, by rw [hgd1]; exact hd0_tgt, hfl_t, hlab_t⟩
      · sep_step; sep_step -- ok := 0; return
        have hfalse_ex : isEven_ex = false := by
          by_contra hne
          have htr : isEven_ex = true := by cases isEven_ex; exact absurd rfl hne; rfl
          subst htr
          have hfix : P_0.toMap.faceStep^[S.sites.length]
              ⟨2 * d0v, by dsimp [PosRot.toMap]; wr_omega⟩ =
              ⟨2 * d0v, by dsimp [PosRot.toMap]; wr_omega⟩ := by
            rw [← hfl_ex]; exact Function.iterate_minimalPeriod
          rw [toMap_faceStep_iterate_even hP0 hd0_lt S.sites.length] at hfix
          have := congrArg Fin.val hfix; dsimp at this
          exact hcond (by wr_omega)
        subst hfalse_ex
        sep_exists p0Off, p0Rot, p0Next, p0Orig, er, omPtr, d0v, false
        · simp; wr_omega
        · exact ⟨hd0_lt, by rw [hgd0]; exact hd0_orig, by rw [hgd1]; exact hd0_tgt, hfl_ex, hlab_ex⟩

/-! ## Section 3: `markOuterEven` and `collectTriFaces` -/

/-- Even-orbit starting dart of the outer face `f_out`. -/
def outerEvenStart (d_0 : ℕ) (isEven : Bool) : ℕ :=
  if isEven then d_0 else twin d_0

/-- Mark array (length `2 * P.m`) with `1` at every dart `(evenFaceNext P)^[i] (outerEvenStart d_0 isEven)`
for `i < k`. -/
def outerMarkPrefix (P : PosRot) (d_0 : ℕ) (isEven : Bool) : ℕ → List ℕ
  | 0 => List.replicate (2 * P.m) 0
  | k + 1 => (outerMarkPrefix P d_0 isEven k).set ((evenFaceNext P)^[k] (outerEvenStart d_0 isEven)) 1

theorem length_outerMarkPrefix (P : PosRot) (d_0 : ℕ) (isEven : Bool) (k : ℕ) :
    (outerMarkPrefix P d_0 isEven k).length = 2 * P.m := by
  induction k with
  | zero => simp [outerMarkPrefix]
  | succ k ih => simp [outerMarkPrefix, ih]

theorem outerMarkPrefix_getD_eq_one_iff {P : PosRot} (hP : P.IsValid) {d_0 : ℕ} (hd_0 : d_0 < 2 * P.m)
    (isEven : Bool) (k z : ℕ) :
    (outerMarkPrefix P d_0 isEven k).getD z 0 = 1 ↔
      ∃ i < k, (evenFaceNext P)^[i] (outerEvenStart d_0 isEven) = z := by
  have hs_lt : outerEvenStart d_0 isEven < 2 * P.m := by
    unfold outerEvenStart; split_ifs; exact hd_0; exact twin_lt hd_0
  induction k with
  | zero =>
    simp only [outerMarkPrefix, Nat.not_lt_zero, false_and, exists_false, iff_false]
    by_cases hz : z < 2 * P.m
    · rw [List.getD_eq_getElem _ _ (by simp; exact hz)]; simp
    · rw [List.getD_eq_default _ _ (by simp; wr_omega)]; wr_omega
  | succ k ih =>
    unfold outerMarkPrefix
    wr_set d := (evenFaceNext P)^[k] (outerEvenStart d_0 isEven)
    have hd_lt : d < 2 * P.m := evenFaceNext_iterate_lt hP hs_lt k
    have hlen : (outerMarkPrefix P d_0 isEven k).length = 2 * P.m := length_outerMarkPrefix ..
    by_cases hzd : z = d
    · subst hzd
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hd_lt), List.getElem_set_self]
      exact ⟨fun _ => ⟨k, by wr_omega, rfl⟩, fun _ => rfl⟩
    · by_cases hz : z < 2 * P.m
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hz), List.getElem_set_ne (Ne.symm hzd),
          ← List.getD_eq_getElem _ 0 (by rw [hlen]; exact hz)]
        refine ih.trans ?_
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨i, by wr_omega, rfl⟩
        · rintro ⟨i, hi, heq⟩
          by_cases hik : i = k
          · subst hik; exact absurd heq.symm hzd
          · exact ⟨i, by wr_omega, heq⟩
      · rw [List.getD_eq_default _ _ (by simp [hlen]; wr_omega)]
        constructor
        · intro h; wr_omega
        · rintro ⟨i, _, rfl⟩
          exact absurd (evenFaceNext_iterate_lt hP hs_lt i) hz

theorem outerMark_eq_zero_iff_not_sameFace {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    {d_0 : ℕ} (hd_0 : d_0 < 2 * P.m) {isEven : Bool} {omLen : ℕ}
    (hf_len :
      let f_out : Fin P.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P.toMap.faceLength f_out = omLen)
    {z : ℕ} (hz : z < 2 * P.m) :
    (outerMarkPrefix P d_0 isEven omLen).getD z 0 = 0 ↔
      ¬ P.toMap.SameFace
        (if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
         else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩)
        ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := by
  let f_out : Fin P.toMap.F :=
    if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
    else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
  have hs_lt : outerEvenStart d_0 isEven < 2 * P.m := by
    unfold outerEvenStart; split_ifs; exact hd_0; exact twin_lt hd_0
  let e_out : Fin P.toMap.F := ⟨2 * outerEvenStart d_0 isEven, by dsimp [PosRot.toMap]; wr_omega⟩
  have hsf_eo : P.toMap.SameFace f_out e_out := by
    cases isEven with
    | true => exact P.toMap.sameFace_refl _
    | false =>
      have ht0 := P.toMap_t0_odd d_0 hd_0
      change P.toMap.SameFace ⟨2 * d_0 + 1, _⟩ ⟨2 * twin d_0, _⟩
      rw [← ht0]; exact P.toMap.sameFace_t0 _
  have he_len : P.toMap.faceLength e_out = omLen :=
    (hCl.faceLength_eq_of_sameFace hsf_eo).trans hf_len
  have h01 : (outerMarkPrefix P d_0 isEven omLen).getD z 0 = 0 ∨
      (outerMarkPrefix P d_0 isEven omLen).getD z 0 = 1 := by
    clear hsf_eo he_len hf_len
    induction omLen with
    | zero =>
      left; rw [outerMarkPrefix, List.getD_eq_getElem _ _ (by simp; exact hz)]; simp
    | succ k ih =>
      unfold outerMarkPrefix
      have hlen := length_outerMarkPrefix P d_0 isEven k
      by_cases heq : z = (evenFaceNext P)^[k] (outerEvenStart d_0 isEven)
      · right; subst heq
        rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hz), List.getElem_set_self]
      · rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hz), List.getElem_set_ne (Ne.symm heq),
          ← List.getD_eq_getElem _ 0 (by rw [hlen]; exact hz)]
        exact ih
  have hnot1 : (outerMarkPrefix P d_0 isEven omLen).getD z 0 = 0 ↔
      (outerMarkPrefix P d_0 isEven omLen).getD z 0 ≠ 1 := by
    rcases h01 with h | h <;> rw [h] <;> decide
  rw [hnot1, ne_eq, outerMarkPrefix_getD_eq_one_iff hP hd_0 isEven omLen z]
  constructor
  · intro hno hsf
    have hsf' : P.toMap.SameFace e_out ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ :=
      hsf_eo.symm.trans hsf
    have hfz := (hCl.sameFace_iff_orbits (x := e_out)
      (y := ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩)).mp hsf'
    rcases hfz with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hfl_pos : 0 < omLen := by rw [← he_len]; exact hCl.faceLength_pos e_out
      have hper_om : Function.IsPeriodicPt P.toMap.faceStep omLen e_out := by
        rw [← he_len]; exact Function.isPeriodicPt_minimalPeriod ..
      have hiter : P.toMap.faceStep^[k % omLen] e_out = ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := by
        have hmul : P.toMap.faceStep^[omLen * (k / omLen)] e_out = e_out :=
          (hper_om.mul_const (k / omLen)).eq
        have hdiv : P.toMap.faceStep^[k] e_out = P.toMap.faceStep^[k % omLen] e_out := by
          conv_lhs => rw [← Nat.div_add_mod k omLen]
          rw [Nat.add_comm, Function.iterate_add_apply, hmul]
        exact hdiv.symm.trans hk
      rw [toMap_faceStep_iterate_even hP hs_lt (k % omLen)] at hiter
      have hval := congrArg Fin.val hiter; dsimp at hval
      exact hno ⟨k % omLen, Nat.mod_lt _ hfl_pos, by wr_omega⟩
    · have ht0e := P.toMap_t0_even (outerEvenStart d_0 isEven) hs_lt
      have hpar : (P.toMap.faceStep^[k] (P.toMap.t0 e_out)).1 % 2 = 1 := by
        rw [ht0e]; clear * - hP hs_lt
        induction k with
        | zero => dsimp; wr_omega
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          wr_set w := P.toMap.faceStep^[k] ⟨2 * twin (outerEvenStart d_0 isEven) + 1, _⟩
          have hwd : w.1 / 2 < 2 * P.m := by have := w.2; dsimp [PosRot.toMap] at *; wr_omega
          have hw_eq : w = ⟨2 * (w.1 / 2) + 1, by dsimp [PosRot.toMap]; wr_omega⟩ := Fin.ext (by dsimp; wr_omega)
          rw [hw_eq, P.toMap_faceStep_odd hP _ hwd]; dsimp; wr_omega
      rw [hk] at hpar; dsimp at hpar; wr_omega
  · rintro hno ⟨i, _, hi⟩
    apply hno
    refine hsf_eo.trans ?_
    have hiter : P.toMap.faceStep^[i] e_out = ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := by
      rw [toMap_faceStep_iterate_even hP hs_lt i]
      exact Fin.ext (by dsimp; wr_omega)
    rw [← hiter]
    exact P.toMap.sameFace_faceStep_iterate e_out i

/-- Mark the `omLen` even-orbit darts starting at `cur = outerEvenStart d_0 isEven` in `isOut`. -/
wram_def markOuterEven (stepP : ℕ) (p0Next, cur, omLen, isOut) {
  for i in 0 .. omLen {
    mem[isOut + cur] := 1
    cur := stepP(p0Next, cur)
  }
  return 0
}

def markOuterEvenSpec (w : ℕ) : Spec (PosRot × ℕ × Bool × ℕ) where
  pre := fun (P_0, d_0, isEven, omLen) args => ⨆ (p0Next : ℕ) (isOut : ℕ),
    ⌜args = [p0Next, outerEvenStart d_0 isEven, omLen, isOut] ∧
      P_0.IsValid ∧ d_0 < 2 * P_0.m ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ isOut + 2 * P_0.m < 2 ^ w ∧
      omLen < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.free isOut (2 * P_0.m)
  post := fun (P_0, d_0, isEven, omLen) args v => ⨆ (p0Next : ℕ) (isOut : ℕ),
    ⌜args = [p0Next, outerEvenStart d_0 isEven, omLen, isOut] ∧ v = 0⌝ *
    Assn.list p0Next (posRotNextList P_0) *
    Assn.list isOut (outerMarkPrefix P_0 d_0 isEven omLen)

theorem markOuterEven_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hproc : p.procs[f]? = some (markOuterEven stepP))
    (hstep : Meets w p stepP ((evenStepSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((markOuterEvenSpec w).withCost fun x _ => 60 * x.2.2.2 + 30) := by
  sep_enter ⟨P_0, d_0, isEven, omLen⟩ with hP0 hd_0 hpN hisO homL hw2
  have hs_lt : outerEvenStart d_0 isEven < 2 * P_0.m := by
    unfold outerEvenStart; split_ifs; exact hd_0; exact twin_lt hd_0
  sep_apply (show Assn.free isOut (2 * P_0.m) = Assn.list isOut (outerMarkPrefix P_0 d_0 isEven 0) from rfl)
  sep_for fun i =>
    ⟨[p0Next, (evenFaceNext P_0)^[i] (outerEvenStart d_0 isEven), omLen, isOut, i],
      i ≤ omLen, 50 * (omLen - i) + 15,
      [Assn.list p0Next (posRotNextList P_0),
       Assn.list isOut (outerMarkPrefix P_0 d_0 isEven i)]⟩
  · wr_set c0 := (evenFaceNext P_0)^[i] (outerEvenStart d_0 isEven)
    have hc0_lt : c0 < 2 * P_0.m := evenFaceNext_iterate_lt hP0 hs_lt i
    have hlen_om := length_outerMarkPrefix P_0 d_0 isEven i
    have hnext_eq : evenFaceNext P_0 c0 = (evenFaceNext P_0)^[i + 1] (outerEvenStart d_0 isEven) := by
      rw [Function.iterate_succ_apply']
    sep_step -- mem[isOut + cur] := 1
    sep_step from (P_0, c0) -- cur := stepP(p0Next, cur)
  · sep_step -- return 0

/-- Width-4 canonical triangular face records `[s0, s1, s2, 2 * z]` collected over `0 .. lim - 1`. -/
def triFaceRecsPrefix (P : PosRot) (isOut : List ℕ) (lim : ℕ) : List (List ℕ) :=
  (List.range lim).filterMap fun z =>
    if isOut.getD z 0 = 0 then
      let z1 := evenFaceNext P z
      let z2 := evenFaceNext P z1
      let z3 := evenFaceNext P z2
      if z3 = z ∧ z < z1 ∧ z < z2 then
        some (sort3 (P.origin z) (P.origin z1) (P.origin z2) ++ [2 * z])
      else none
    else none

theorem triFaceRecsPrefix_succ (P : PosRot) (isOut : List ℕ) (z : ℕ) :
    triFaceRecsPrefix P isOut (z + 1) =
      triFaceRecsPrefix P isOut z ++
        if isOut.getD z 0 = 0 ∧
            evenFaceNext P (evenFaceNext P (evenFaceNext P z)) = z ∧
            z < evenFaceNext P z ∧ z < evenFaceNext P (evenFaceNext P z) then
          [sort3 (P.origin z) (P.origin (evenFaceNext P z))
            (P.origin (evenFaceNext P (evenFaceNext P z))) ++ [2 * z]]
        else [] := by
  unfold triFaceRecsPrefix
  rw [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  by_cases h1 : isOut.getD z 0 = 0
  · by_cases h2 : evenFaceNext P (evenFaceNext P (evenFaceNext P z)) = z ∧
        z < evenFaceNext P z ∧ z < evenFaceNext P (evenFaceNext P z)
    · rw [ite_pos' h1, ite_pos' h2, ite_pos' ⟨h1, h2⟩]
    · rw [ite_pos' h1, ite_neg' h2, ite_neg' (by tauto)]
  · rw [ite_neg' h1, ite_neg' (by tauto)]

theorem triFaceRecsPrefix_length_le (P : PosRot) (isOut : List ℕ) (lim : ℕ) :
    (triFaceRecsPrefix P isOut lim).length ≤ lim := by
  unfold triFaceRecsPrefix
  calc ((List.range lim).filterMap _).length ≤ (List.range lim).length := List.length_filterMap_le ..
    _ = lim := List.length_range

theorem triFaceRecsPrefix_uniform (P : PosRot) (isOut : List ℕ) (lim : ℕ) :
    Uniform 4 (triFaceRecsPrefix P isOut lim) := by
  intro r hr
  simp only [triFaceRecsPrefix, List.mem_filterMap, List.mem_range] at hr
  obtain ⟨z, _, hsome⟩ := hr
  split_ifs at hsome
  injection hsome with hr_eq
  rw [← hr_eq]
  obtain ⟨s0, s1, s2, hs, _, _, _⟩ := sort3_spec (P.origin z)
    (P.origin (evenFaceNext P z)) (P.origin (evenFaceNext P (evenFaceNext P z)))
  rw [hs]; rfl

/-- Completeness and validity of `triFaceRecsPrefix P isOut (2 * P.m)` when `isOut` marks `f_out`. -/
theorem triFaceRecs_props {P : PosRot} (hP : P.IsValid) (hCl : P.toMap.IsClosed)
    {d_0 : ℕ} (hd_0 : d_0 < 2 * P.m) {isEven : Bool} {omLen : ℕ}
    (hf_len :
      let f_out : Fin P.toMap.F :=
        if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
        else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
      P.toMap.faceLength f_out = omLen) :
    let isOut := outerMarkPrefix P d_0 isEven omLen
    let recs := triFaceRecsPrefix P isOut (2 * P.m)
    let f_out : Fin P.toMap.F :=
      if isEven then ⟨2 * d_0, by dsimp [PosRot.toMap]; wr_omega⟩
      else ⟨2 * d_0 + 1, by dsimp [PosRot.toMap]; wr_omega⟩
    (∀ r ∈ recs, ∃ s0 s1 s2 z, ∃ hz : z < 2 * P.m,
      r = [s0, s1, s2, 2 * z] ∧ s0 ≤ s1 ∧ s1 ≤ s2 ∧
      let f_T : Fin P.toMap.F := ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩
      P.toMap.faceLength f_T = 3 ∧ ¬ P.toMap.SameFace f_out f_T ∧
      ({P.origin z, P.origin ((P.toMap.faceStep f_T).1 / 2),
        P.origin ((P.toMap.faceStep^[2] f_T).1 / 2)} : Finset ℕ) = {s0, s1, s2}) ∧
    (∀ z_T (hz_T : z_T < 2 * P.m),
      let f_T : Fin P.toMap.F := ⟨2 * z_T, by dsimp [PosRot.toMap]; wr_omega⟩
      P.toMap.faceLength f_T = 3 → ¬ P.toMap.SameFace f_out f_T →
      ∃ s0 s1 s2 z_min, ∃ hz_min : z_min < 2 * P.m,
        [s0, s1, s2, 2 * z_min] ∈ recs ∧
        P.toMap.SameFace f_T ⟨2 * z_min, by dsimp [PosRot.toMap]; wr_omega⟩ ∧
        ({P.origin z_T, P.origin ((P.toMap.faceStep f_T).1 / 2),
          P.origin ((P.toMap.faceStep^[2] f_T).1 / 2)} : Finset ℕ) = {s0, s1, s2}) := by
  intro isOut recs f_out
  constructor
  · intro r hr
    simp only [recs, triFaceRecsPrefix, List.mem_filterMap, List.mem_range] at hr
    obtain ⟨z, hz, hsome⟩ := hr
    split_ifs at hsome with h0 h3
    obtain ⟨hz3, hz1, hz2⟩ := h3
    injection hsome with hr_eq
    obtain ⟨s0, s1, s2, hs3, h01, h12, hset⟩ := sort3_spec (P.origin z)
      (P.origin (evenFaceNext P z)) (P.origin (evenFaceNext P (evenFaceNext P z)))
    refine ⟨s0, s1, s2, z, hz, by rw [← hr_eq, hs3]; rfl, h01, h12, ?_, ?_, ?_⟩
    · -- `faceLength = 3`
      wr_set f_T : Fin P.toMap.F := ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩
      have hper : Function.IsPeriodicPt P.toMap.faceStep 3 f_T := by
        show P.toMap.faceStep^[3] f_T = f_T
        rw [toMap_faceStep_iterate_even hP hz 3]
        exact Fin.ext (by dsimp only [f_T]; change 2 * evenFaceNext P (evenFaceNext P (evenFaceNext P z)) = 2 * z; rw [hz3])
      have hfl_pos : 0 < P.toMap.faceLength f_T :=
        Function.minimalPeriod_pos_of_mem_periodicPts ⟨3, by wr_omega, hper⟩
      have hfl_le : P.toMap.faceLength f_T ≤ 3 :=
        Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper
      have hne1 : P.toMap.faceLength f_T ≠ 1 := by
        intro h1
        have hfx : P.toMap.faceStep^[1] f_T = f_T := by rw [← h1]; exact Function.iterate_minimalPeriod
        rw [toMap_faceStep_iterate_even hP hz 1] at hfx
        have := congrArg Fin.val hfx; dsimp [f_T] at this; wr_omega
      have hne2 : P.toMap.faceLength f_T ≠ 2 := by
        intro h2
        have hfx : P.toMap.faceStep^[2] f_T = f_T := by rw [← h2]; exact Function.iterate_minimalPeriod
        rw [toMap_faceStep_iterate_even hP hz 2] at hfx
        have := congrArg Fin.val hfx; dsimp [f_T] at this; wr_omega
      wr_omega
    · exact (outerMark_eq_zero_iff_not_sameFace hP hCl hd_0 hf_len hz).mp h0
    · have h1 := toMap_faceStep_iterate_even hP hz 1
      have h2 := toMap_faceStep_iterate_even hP hz 2
      have hf1 : (P.toMap.faceStep ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 = evenFaceNext P z := by
        have : P.toMap.faceStep ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ =
            P.toMap.faceStep^[1] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩ := rfl
        rw [this, h1]; dsimp; wr_omega
      have hf2 : (P.toMap.faceStep^[2] ⟨2 * z, by dsimp [PosRot.toMap]; wr_omega⟩).1 / 2 =
          evenFaceNext P (evenFaceNext P z) := by
        rw [h2]; dsimp; wr_omega
      rw [hf1, hf2, hset]
  · intro z_T hz_T f_T hfl3 hnot_out
    wr_set d0 := z_T
    wr_set d1 := evenFaceNext P d0
    wr_set d2 := evenFaceNext P d1
    have hd1_lt : d1 < 2 * P.m := evenFaceNext_lt hP hz_T
    have hd2_lt : d2 < 2 * P.m := evenFaceNext_lt hP hd1_lt
    have hd3_eq : evenFaceNext P d2 = d0 := by
      have hfx : P.toMap.faceStep^[3] f_T = f_T := by rw [← hfl3]; exact Function.iterate_minimalPeriod
      rw [toMap_faceStep_iterate_even hP hz_T 3] at hfx
      have hval := congrArg Fin.val hfx
      change 2 * evenFaceNext P d2 = 2 * d0 at hval; wr_omega
    have hne01 : d0 ≠ d1 := by
      intro heq
      have hper : Function.IsPeriodicPt P.toMap.faceStep 1 f_T := by
        show P.toMap.faceStep^[1] f_T = f_T
        rw [toMap_faceStep_iterate_even hP hz_T 1]
        exact Fin.ext (by change 2 * d1 = 2 * d0; wr_omega)
      have hle : P.toMap.faceLength f_T ≤ 1 := Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper
      wr_omega
    have hne02 : d0 ≠ d2 := by
      intro heq
      have hper : Function.IsPeriodicPt P.toMap.faceStep 2 f_T := by
        show P.toMap.faceStep^[2] f_T = f_T
        rw [toMap_faceStep_iterate_even hP hz_T 2]
        exact Fin.ext (by change 2 * d2 = 2 * d0; wr_omega)
      have hle : P.toMap.faceLength f_T ≤ 2 := Function.IsPeriodicPt.minimalPeriod_le (by wr_omega) hper
      wr_omega
    have hne12 : d1 ≠ d2 := by
      intro heq
      have : evenFaceNext P d1 = evenFaceNext P d2 := congrArg (evenFaceNext P) heq
      exact hne02 (hd3_eq.symm.trans this.symm)
    -- Pick `z_min = min(d0, min(d1, d2))`: one of `{d0, d1, d2}`!
    have hex_min : ∃ z_min, ∃ hz_min : z_min < 2 * P.m,
        P.toMap.SameFace f_T ⟨2 * z_min, by dsimp [PosRot.toMap]; wr_omega⟩ ∧
        evenFaceNext P (evenFaceNext P (evenFaceNext P z_min)) = z_min ∧
        z_min < evenFaceNext P z_min ∧ z_min < evenFaceNext P (evenFaceNext P z_min) ∧
        ({P.origin z_min, P.origin (evenFaceNext P z_min),
          P.origin (evenFaceNext P (evenFaceNext P z_min))} : Finset ℕ) =
          {P.origin d0, P.origin d1, P.origin d2} := by
      by_cases h0_min : d0 < d1 ∧ d0 < d2
      · exact ⟨d0, hz_T, P.toMap.sameFace_refl _, hd3_eq, h0_min.1, h0_min.2, rfl⟩
      · by_cases h1_min : d1 < d2
        · refine ⟨d1, hd1_lt, ?_, ?_, h1_min, by rw [hd3_eq]; wr_omega, ?_⟩
          · have h1 := toMap_faceStep_iterate_even hP hz_T 1
            have h1' : P.toMap.faceStep^[1] f_T = ⟨2 * d1, by dsimp [PosRot.toMap]; wr_omega⟩ := h1
            rw [← h1']; exact P.toMap.sameFace_faceStep_iterate f_T 1
          · change evenFaceNext P (evenFaceNext P d2) = d1; rw [hd3_eq]
          · change ({P.origin d1, P.origin d2, P.origin (evenFaceNext P d2)} : Finset ℕ) = _
            rw [hd3_eq]; ext x; simp; tauto
        · refine ⟨d2, hd2_lt, ?_, ?_, by rw [hd3_eq]; wr_omega, by rw [hd3_eq]; wr_omega, ?_⟩
          · have h2 := toMap_faceStep_iterate_even hP hz_T 2
            have h2' : P.toMap.faceStep^[2] f_T = ⟨2 * d2, by dsimp [PosRot.toMap]; wr_omega⟩ := h2
            rw [← h2']; exact P.toMap.sameFace_faceStep_iterate f_T 2
          · rw [hd3_eq]
          · rw [hd3_eq]; ext x; simp; tauto
    obtain ⟨z_min, hz_min, hsf_min, hz3_m, hlt1, hlt2, hset_m⟩ := hex_min
    have hnot_out_m : ¬ P.toMap.SameFace f_out ⟨2 * z_min, by dsimp [PosRot.toMap]; wr_omega⟩ :=
      fun h => hnot_out (h.trans hsf_min.symm)
    have hisO0 : isOut.getD z_min 0 = 0 :=
      (outerMark_eq_zero_iff_not_sameFace hP hCl hd_0 hf_len hz_min).mpr hnot_out_m
    obtain ⟨s0, s1, s2, hs3, _, _, hset_s⟩ := sort3_spec (P.origin z_min)
      (P.origin (evenFaceNext P z_min)) (P.origin (evenFaceNext P (evenFaceNext P z_min)))
    refine ⟨s0, s1, s2, z_min, hz_min, ?_, hsf_min, ?_⟩
    · simp only [recs, triFaceRecsPrefix, List.mem_filterMap, List.mem_range]
      refine ⟨z_min, hz_min, ?_⟩
      rw [ite_pos' hisO0, ite_pos' ⟨hz3_m, hlt1, hlt2⟩, hs3]; rfl
    · have hf1 : (P.toMap.faceStep f_T).1 / 2 = d1 := by
        have h1 := toMap_faceStep_iterate_even hP hz_T 1
        have : P.toMap.faceStep f_T = P.toMap.faceStep^[1] f_T := rfl
        rw [this, h1]; change (2 * d1) / 2 = d1; wr_omega
      have hf2 : (P.toMap.faceStep^[2] f_T).1 / 2 = d2 := by
        rw [toMap_faceStep_iterate_even hP hz_T 2]; change (2 * d2) / 2 = d2; wr_omega
      rw [hf1, hf2, ← hset_m, ← hset_s]

/-- Core loop of `collectTriFaces` given `cur = outerEvenStart d_0 isEven`. -/
wram_def collectTriFacesCore (markP stepP sortP : ℕ) (p0Next, p0Orig, m0, cur, omLen, isOut, dst) {
  x := markP(p0Next, cur, omLen, isOut)
  cnt := 0
  m2 := m0 + m0
  for z in 0 .. m2 {
    mk := mem[isOut + z]
    if mk == 0 {
      mk := 0
      z1 := stepP(p0Next, z)
      z2 := stepP(p0Next, z1)
      z3 := stepP(p0Next, z2)
      if z3 == z {
        if z < z1 {
          if z < z2 {
            a := mem[p0Orig + z]
            b := mem[p0Orig + z1]
            c := mem[p0Orig + z2]
            off := cnt + cnt + cnt + cnt
            u := sortP(a, b, c, z + z, dst + off)
            cnt := cnt + 1
            a := 0; b := 0; c := 0; off := 0; u := 0
          } else { skip }
        } else { skip }
      } else { skip }
      z1 := 0; z2 := 0; z3 := 0
    } else { mk := 0 }
  }
  return cnt
}

def collectTriFacesCoreSpec (w : ℕ) : Spec (PosRot × ℕ × Bool × ℕ) where
  pre := fun (P_0, d_0, isEven, omLen) args =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (isOut : ℕ) (dst : ℕ),
    ⌜args = [p0Next, p0Orig, P_0.m, outerEvenStart d_0 isEven, omLen, isOut, dst] ∧
      P_0.IsValid ∧ d_0 < 2 * P_0.m ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      isOut + 2 * P_0.m < 2 ^ w ∧ dst + 8 * P_0.m < 2 ^ w ∧
      omLen < 2 ^ w ∧ 8 * P_0.m + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.free isOut (2 * P_0.m) * Assn.free dst (8 * P_0.m)
  post := fun (P_0, d_0, isEven, omLen) args v =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (isOut : ℕ) (dst : ℕ),
    let isOutArr := outerMarkPrefix P_0 d_0 isEven omLen
    let recs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
    ⌜args = [p0Next, p0Orig, P_0.m, outerEvenStart d_0 isEven, omLen, isOut, dst] ∧
      v = recs.length⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list isOut isOutArr *
    Assn.list dst (Wram.padList (8 * P_0.m) recs.flatten)

theorem collectTriFacesCore_meets {w : ℕ} {p : Program} {f markP stepP sortP : ℕ}
    (hproc : p.procs[f]? = some (collectTriFacesCore markP stepP sortP))
    (hmark : Meets w p markP ((markOuterEvenSpec w).withCost fun x _ => 60 * x.2.2.2 + 30))
    (hstep : Meets w p stepP ((evenStepSpec w).withCost fun _ _ => 30))
    (hsort : Meets w p sortP ((emitSortedTriSpec w).withCost fun _ _ => 60)) :
    Meets w p f ((collectTriFacesCoreSpec w).withCost fun x _ =>
      620 * x.1.m + 60 * x.2.2.2 + 90) := by
  sep_enter ⟨P_0, d_0, isEven, omLen⟩ with hP0 hd_0 hpN hpO hisO hdst homL h8m hw3
  have hln : (posRotNextList P_0).length = 2 * P_0.m := by simp [posRotNextList]
  have hlog : (posRotOrigList P_0).length = 2 * P_0.m := by simp [posRotOrigList]
  sep_step from (P_0, d_0, isEven, omLen) -- markP
  wr_set isOutArr := outerMarkPrefix P_0 d_0 isEven omLen
  have hisO_len : isOutArr.length = 2 * P_0.m := length_outerMarkPrefix ..
  sep_apply (show Assn.free dst (8 * P_0.m) =
      Assn.list dst (triFaceRecsPrefix P_0 isOutArr 0).flatten *
      Assn.free (dst + 4 * (triFaceRecsPrefix P_0 isOutArr 0).length)
        (8 * P_0.m - 4 * (triFaceRecsPrefix P_0 isOutArr 0).length) by
    simp [triFaceRecsPrefix])
  sep_step -- cnt := 0
  sep_step -- m2 := m0 + m0
  sep_for fun z =>
    ⟨[p0Next, p0Orig, P_0.m, outerEvenStart d_0 isEven, omLen, isOut, dst,
      0, (triFaceRecsPrefix P_0 isOutArr z).length,
      P_0.m + P_0.m, z, 0, 0, 0, 0, 0, 0, 0, 0, 0],
      z ≤ 2 * P_0.m,
      280 * (2 * P_0.m - z) + 25,
      [Assn.list p0Next (posRotNextList P_0), Assn.list p0Orig (posRotOrigList P_0),
       Assn.list isOut isOutArr,
       Assn.list dst (triFaceRecsPrefix P_0 isOutArr z).flatten,
       Assn.free (dst + 4 * (triFaceRecsPrefix P_0 isOutArr z).length)
         (8 * P_0.m - 4 * (triFaceRecsPrefix P_0 isOutArr z).length)]⟩
  · have hU := triFaceRecsPrefix_uniform P_0 isOutArr z
    have hlen_r := triFaceRecsPrefix_length_le P_0 isOutArr z
    have hlen_fl : (triFaceRecsPrefix P_0 isOutArr z).flatten.length =
        4 * (triFaceRecsPrefix P_0 isOutArr z).length := by
      have := hU.length_flatten; wr_omega
    have hmk_eq : isOutArr[z]'(by wr_omega) = isOutArr.getD z 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- mk
    simp only [hmk_eq] at *
    sep_step -- if mk == 0
    · have hz_lt : z < 2 * P_0.m := by wr_omega
      have hz1_lt : evenFaceNext P_0 z < 2 * P_0.m := evenFaceNext_lt hP0 hz_lt
      have hz2_lt : evenFaceNext P_0 (evenFaceNext P_0 z) < 2 * P_0.m := evenFaceNext_lt hP0 hz1_lt
      sep_step -- mk := 0
      sep_step from (P_0, z) -- z1
      sep_step from (P_0, evenFaceNext P_0 z) -- z2
      sep_step from (P_0, evenFaceNext P_0 (evenFaceNext P_0 z)) -- z3
      sep_step -- if z3 == z
      · sep_step -- if z < z1
        · sep_step -- if z < z2
          · sep_step; sep_step -- reassoc + a
            sep_step; sep_step -- reassoc + b
            sep_step -- c
            sep_step -- off := cnt + cnt + cnt + cnt
            subst hz2; subst hz3
            rw [posRotOrigList_getElem hz_lt] at ha; subst ha
            rw [posRotOrigList_getElem hz1_lt] at hb; subst hb
            rw [posRotOrigList_getElem hz2_lt] at hc; subst hc
            have hsplit4 :
                Assn.free (dst + 4 * (triFaceRecsPrefix P_0 isOutArr z).length)
                  (8 * P_0.m - 4 * (triFaceRecsPrefix P_0 isOutArr z).length) =
                Assn.free (dst + 4 * (triFaceRecsPrefix P_0 isOutArr z).length) 4 *
                Assn.free (dst + 4 * ((triFaceRecsPrefix P_0 isOutArr z).length + 1))
                  (8 * P_0.m - 4 * ((triFaceRecsPrefix P_0 isOutArr z).length + 1)) := by
              have h1 := free_split_add2 (dst + 4 * (triFaceRecsPrefix P_0 isOutArr z).length) 4
                (8 * P_0.m - 4 * ((triFaceRecsPrefix P_0 isOutArr z).length + 1))
              rw [show 8 * P_0.m - 4 * (triFaceRecsPrefix P_0 isOutArr z).length =
                4 + (8 * P_0.m - 4 * ((triFaceRecsPrefix P_0 isOutArr z).length + 1)) by wr_omega,
                h1, show dst + 4 * (triFaceRecsPrefix P_0 isOutArr z).length + 4 =
                  dst + 4 * ((triFaceRecsPrefix P_0 isOutArr z).length + 1) by wr_omega]
            sep_apply hsplit4
            sep_step; sep_step; sep_step -- reassoc + off + reassoc
            sep_step from (P_0.origin z, P_0.origin (evenFaceNext P_0 z),
              P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z)), z + z) -- sortP
            have hcat :
                Assn.list dst (triFaceRecsPrefix P_0 isOutArr z).flatten *
                Assn.list (dst + 4 * (triFaceRecsPrefix P_0 isOutArr z).length)
                  (sort3 (P_0.origin z) (P_0.origin (evenFaceNext P_0 z))
                    (P_0.origin (evenFaceNext P_0 (evenFaceNext P_0 z))) ++ [z + z]) =
                Assn.list dst (triFaceRecsPrefix P_0 isOutArr (z + 1)).flatten := by
              rw [← hlen_fl, ← Assn.list_append]
              congr 1
              rw [triFaceRecsPrefix_succ, ite_pos' ⟨hcond, hcond_1, hcond_2, hcond_3⟩,
                List.flatten_append, List.flatten_singleton, show z + z = 2 * z by wr_omega]
            have hlen_succ : (triFaceRecsPrefix P_0 isOutArr (z + 1)).length =
                (triFaceRecsPrefix P_0 isOutArr z).length + 1 := by
              rw [triFaceRecsPrefix_succ, ite_pos' ⟨hcond, hcond_1, hcond_2, hcond_3⟩,
                List.length_append, List.length_singleton]
            sep_apply hcat
            rw [hlen_succ]
            sep_run
          · have hno : ¬ (isOutArr.getD z 0 = 0 ∧
                evenFaceNext P_0 (evenFaceNext P_0 (evenFaceNext P_0 z)) = z ∧
                z < evenFaceNext P_0 z ∧ z < evenFaceNext P_0 (evenFaceNext P_0 z)) := by wr_omega
            rw [triFaceRecsPrefix_succ, ite_neg' hno, List.append_nil]
            sep_run
        · have hno : ¬ (isOutArr.getD z 0 = 0 ∧
              evenFaceNext P_0 (evenFaceNext P_0 (evenFaceNext P_0 z)) = z ∧
              z < evenFaceNext P_0 z ∧ z < evenFaceNext P_0 (evenFaceNext P_0 z)) := by wr_omega
          rw [triFaceRecsPrefix_succ, ite_neg' hno, List.append_nil]
          sep_run
      · have hno : ¬ (isOutArr.getD z 0 = 0 ∧
            evenFaceNext P_0 (evenFaceNext P_0 (evenFaceNext P_0 z)) = z ∧
            z < evenFaceNext P_0 z ∧ z < evenFaceNext P_0 (evenFaceNext P_0 z)) := by wr_omega
        rw [triFaceRecsPrefix_succ, ite_neg' hno, List.append_nil]
        sep_run
    · have hno : ¬ (isOutArr.getD z 0 = 0 ∧
          evenFaceNext P_0 (evenFaceNext P_0 (evenFaceNext P_0 z)) = z ∧
          z < evenFaceNext P_0 z ∧ z < evenFaceNext P_0 (evenFaceNext P_0 z)) := by wr_omega
      rw [triFaceRecsPrefix_succ, ite_neg' hno, List.append_nil]
      sep_run
  · subst hm2
    have hU_fin := triFaceRecsPrefix_uniform P_0 isOutArr (P_0.m + P_0.m)
    have hlen_fin : (triFaceRecsPrefix P_0 isOutArr (P_0.m + P_0.m)).flatten.length =
        4 * (triFaceRecsPrefix P_0 isOutArr (P_0.m + P_0.m)).length := by
      have := hU_fin.length_flatten; wr_omega
    have hpad_merge :
        Assn.list dst (triFaceRecsPrefix P_0 isOutArr (P_0.m + P_0.m)).flatten *
        Assn.free (dst + 4 * (triFaceRecsPrefix P_0 isOutArr (P_0.m + P_0.m)).length)
          (8 * P_0.m - 4 * (triFaceRecsPrefix P_0 isOutArr (P_0.m + P_0.m)).length) =
        Assn.list dst (Wram.padList (8 * P_0.m) (triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)).flatten) := by
      rw [show P_0.m + P_0.m = 2 * P_0.m by wr_omega] at hlen_fin ⊢
      rw [Wram.padList, Assn.list_append, hlen_fin]; rfl
    sep_apply hpad_merge
    rw [show P_0.m + P_0.m = 2 * P_0.m by wr_omega]
    sep_step -- return cnt

/-- Scan `z < 2 * m0` after marking `f_out`, emitting canonical width-4 triangle records
`[s0, s1, s2, 2 * z]` into `dst`. Returns the record count (`≤ 2 * m0`). -/
wram_def collectTriFaces (coreP : ℕ) (p0Next, p0Orig, m0, d0, isEven, omLen, isOut, dst) {
  if isEven == 1 { cur := d0 } else {
    if d0 % 2 == 0 { cur := d0 + 1 } else { cur := d0 - 1 }
  }
  r := coreP(p0Next, p0Orig, m0, cur, omLen, isOut, dst)
  return r
}

def collectTriFacesSpec (w : ℕ) : Spec (PosRot × ℕ × Bool × ℕ) where
  pre := fun (P_0, d_0, isEven, omLen) args =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (isOut : ℕ) (dst : ℕ),
    ⌜args = [p0Next, p0Orig, P_0.m, d_0, isEven.toNat, omLen, isOut, dst] ∧
      P_0.IsValid ∧ d_0 < 2 * P_0.m ∧
      p0Next + 2 * P_0.m < 2 ^ w ∧ p0Orig + 2 * P_0.m < 2 ^ w ∧
      isOut + 2 * P_0.m < 2 ^ w ∧ dst + 8 * P_0.m < 2 ^ w ∧
      omLen < 2 ^ w ∧ 8 * P_0.m + 4 < 2 ^ w ∧ 3 < 2 ^ w⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.free isOut (2 * P_0.m) * Assn.free dst (8 * P_0.m)
  post := fun (P_0, d_0, isEven, omLen) args v =>
    ⨆ (p0Next : ℕ) (p0Orig : ℕ) (isOut : ℕ) (dst : ℕ),
    let isOutArr := outerMarkPrefix P_0 d_0 isEven omLen
    let recs := triFaceRecsPrefix P_0 isOutArr (2 * P_0.m)
    ⌜args = [p0Next, p0Orig, P_0.m, d_0, isEven.toNat, omLen, isOut, dst] ∧
      v = recs.length⌝ *
    Assn.list p0Next (posRotNextList P_0) * Assn.list p0Orig (posRotOrigList P_0) *
    Assn.list isOut isOutArr *
    Assn.list dst (Wram.padList (8 * P_0.m) recs.flatten)

theorem collectTriFaces_meets {w : ℕ} {p : Program} {f coreP : ℕ}
    (hproc : p.procs[f]? = some (collectTriFaces coreP))
    (hcore : Meets w p coreP ((collectTriFacesCoreSpec w).withCost fun x _ =>
      620 * x.1.m + 60 * x.2.2.2 + 90)) :
    Meets w p f ((collectTriFacesSpec w).withCost fun x _ =>
      620 * x.1.m + 60 * x.2.2.2 + 120) := by
  sep_enter ⟨P_0, d_0, isEven, omLen⟩ with hP0 hd_0 hpN hpO hisO hdst homL h8m hw3
  cases isEven with
  | true =>
    sep_step -- if isEven == 1
    · sep_step -- cur := d0
      sep_step from (P_0, d_0, true, omLen)
      sep_run
    · simp at hcond
  | false =>
    sep_step -- if isEven == 1
    · simp at hcond
    · sep_step -- if d0 % 2 == 0
      · have hcur_eq : d_0 + 1 = outerEvenStart d_0 false := by unfold outerEvenStart twin; simp [hcond_1]
        sep_step
        rw [hcur_eq]
        sep_step from (P_0, d_0, false, omLen)
        sep_run
      · have hcur_eq : d_0 - 1 = outerEvenStart d_0 false := by unfold outerEvenStart twin; simp [hcond_1]
        sep_step
        rw [hcur_eq]
        sep_step from (P_0, d_0, false, omLen)
        sep_run

/-! ## Section 4: Batch `PosRot` expansion (`parEnter`, expansion buckets, `buildExpandedRot`) -/

/-- Partial `parEnter` array after scanning the last `t` entries of `ds` backwards. -/
def parEnterArrPrefix (m0 : ℕ) (ds : List ℕ) : ℕ → List ℕ
  | 0 => List.range (2 * m0)
  | t + 1 =>
    let idx := ds.length - 1 - t
    (parEnterArrPrefix m0 ds t).set (twin (ds.getD idx 0)) (2 * (m0 + idx) + 1)

theorem length_parEnterArrPrefix (m0 : ℕ) (ds : List ℕ) (t : ℕ) :
    (parEnterArrPrefix m0 ds t).length = 2 * m0 := by
  induction t with
  | zero => simp [parEnterArrPrefix]
  | succ t ih => simp [parEnterArrPrefix, ih]

theorem parEnter_eq_first_or_self (m0 : ℕ) (ds : List ℕ) (z : ℕ)
    (hds : ∀ d ∈ ds, d < 2 * m0) :
    (∀ i, (hi : i < ds.length) → twin (ds[i]'hi) = z →
      (∀ j (hj : j < i), twin (ds[j]'(by wr_omega)) ≠ z) →
      PosRot.parEnter m0 ds z = 2 * (m0 + i) + 1) ∧
    ((∀ d ∈ ds, twin d ≠ z) → PosRot.parEnter m0 ds z = z) := by
  have hge_fix : ∀ (lim k : ℕ) (xs : List ℕ) (x : ℕ),
      (∀ d ∈ xs, d < 2 * lim) → 2 * lim ≤ x → PosRot.parEnter k xs x = x := by
    intro lim k xs
    induction xs generalizing k with
    | nil => intro _ _ _; rfl
    | cons d tl ih =>
      intro x hxs hx
      unfold PosRot.parEnter
      have hd_lt : d < 2 * lim := hxs d (List.mem_cons_self ..)
      have htw_lt : twin d < 2 * lim := twin_lt hd_lt
      have hne : x ≠ twin d := by wr_omega
      rw [ite_neg' hne]
      exact ih (k + 1) x (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hx
  induction ds generalizing m0 with
  | nil =>
    exact ⟨fun _ hi => by simp at hi, fun _ => rfl⟩
  | cons d tl ih =>
    have hd_lt : d < 2 * m0 := hds d (List.mem_cons_self ..)
    have htl_lt : ∀ y ∈ tl, y < 2 * (m0 + 1) := fun y hy => by
      have := hds y (List.mem_cons_of_mem _ hy); wr_omega
    obtain ⟨ih1, ih2⟩ := ih (m0 + 1) htl_lt
    constructor
    · intro i hi htw hfirst
      unfold PosRot.parEnter
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at htw
        rw [ite_pos' htw.symm]
        exact hge_fix m0 (m0 + 1) tl (2 * m0 + 1)
          (fun y hy => hds y (List.mem_cons_of_mem _ hy)) (by wr_omega)
      | succ i' =>
        have hne0 : z ≠ twin d := Ne.symm (hfirst 0 (Nat.zero_lt_succ i'))
        rw [ite_neg' hne0]
        have h1 := ih1 i' (by simpa using hi) (by simpa using htw)
          (fun j hj => hfirst (j + 1) (by wr_omega))
        rw [h1]; wr_omega
    · intro hno
      unfold PosRot.parEnter
      have hne0 : z ≠ twin d := Ne.symm (hno d (List.mem_cons_self ..))
      rw [ite_neg' hne0]
      exact ih2 (fun y hy => hno y (List.mem_cons_of_mem _ hy))

theorem parEnterArrPrefix_full {m0 : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < 2 * m0) :
    parEnterArrPrefix m0 ds ds.length = (List.range (2 * m0)).map (PosRot.parEnter m0 ds) := by
  have hget : ∀ t ≤ ds.length, ∀ z (hz : z < 2 * m0),
      ((∀ i, ds.length - t ≤ i → (hi : i < ds.length) → twin (ds[i]'hi) ≠ z) →
        (parEnterArrPrefix m0 ds t)[z]'(by rw [length_parEnterArrPrefix]; exact hz) = z) ∧
      (∀ i, ds.length - t ≤ i → (hi : i < ds.length) → twin (ds[i]'hi) = z →
        (∀ j, ds.length - t ≤ j → (hj : j < i) → twin (ds[j]'(by wr_omega)) ≠ z) →
        (parEnterArrPrefix m0 ds t)[z]'(by rw [length_parEnterArrPrefix]; exact hz) = 2 * (m0 + i) + 1) := by
    intro t ht
    induction t with
    | zero =>
      intro z hz
      exact ⟨fun _ => by simp [parEnterArrPrefix], fun i hi1 hi2 => by wr_omega⟩
    | succ t ih =>
      intro z hz
      obtain ⟨ih_no, ih_yes⟩ := ih (by wr_omega) z hz
      wr_set idx := ds.length - 1 - t
      have hidx_lt : idx < ds.length := by wr_omega
      have hidx_eq : ds.length - (t + 1) = idx := by wr_omega
      have hds_idx : ds.getD idx 0 = ds[idx]'hidx_lt := List.getD_eq_getElem _ _ hidx_lt
      have htw_lt : twin (ds.getD idx 0) < 2 * m0 := by
        rw [hds_idx]; exact twin_lt (hds _ (List.getElem_mem hidx_lt))
      constructor
      · intro hno
        have hne : z ≠ twin (ds.getD idx 0) := by
          rw [hds_idx]; exact Ne.symm (hno idx (by wr_omega) hidx_lt)
        unfold parEnterArrPrefix; dsimp only
        rw [List.getElem_set_ne hne.symm]
        exact ih_no (fun i hi1 hi2 => hno i (by wr_omega) hi2)
      · intro i hi1 hi2 htw hfirst
        unfold parEnterArrPrefix; dsimp only
        by_cases hi_idx : i = idx
        · have hz_eq : twin (ds.getD idx 0) = z := by rw [hds_idx]; subst hi_idx; exact htw
          have hset : ((parEnterArrPrefix m0 ds t).set (twin (ds.getD idx 0))
              (2 * (m0 + idx) + 1))[z]'(by rw [List.length_set, length_parEnterArrPrefix]; exact hz) =
              2 * (m0 + idx) + 1 := by
            simp only [hz_eq, List.getElem_set_self]
          rw [hi_idx]; exact hset
        · have hne : z ≠ twin (ds.getD idx 0) := by
            rw [hds_idx]; exact Ne.symm (hfirst idx (by wr_omega) (by wr_omega))
          rw [List.getElem_set_ne hne.symm]
          exact ih_yes i (by wr_omega) hi2 htw (fun j hj1 hj2 => hfirst j (by wr_omega) hj2)
  apply List.ext_getElem (by simp [length_parEnterArrPrefix])
  intro z hz1 hz2
  rw [List.length_map, List.length_range] at hz2
  rw [List.getElem_map, List.getElem_range]
  obtain ⟨h1, h2⟩ := parEnter_eq_first_or_self m0 ds z hds
  obtain ⟨hg1, hg2⟩ := hget ds.length le_rfl z hz2
  by_cases hex : ∃ i, ∃ hi : i < ds.length, twin (ds[i]'hi) = z
  · classical
    let i_min := Nat.find hex
    have hspec : ∃ hi : i_min < ds.length, twin (ds[i_min]'hi) = z := Nat.find_spec hex
    obtain ⟨hi_min, htw_min⟩ := hspec
    have hfirst : ∀ j (hj : j < i_min), twin (ds[j]'(lt_trans hj hi_min)) ≠ z := fun j hj hEq =>
      Nat.find_min hex hj ⟨lt_trans hj hi_min, hEq⟩
    rw [h1 i_min hi_min htw_min hfirst]
    exact hg2 i_min (by wr_omega) hi_min htw_min (fun j _ hj => hfirst j hj)
  · push Not at hex
    have hno_mem : ∀ d ∈ ds, twin d ≠ z := fun d hd => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd; exact hex i hi
    rw [h2 hno_mem]
    exact hg1 (fun i _ hi => hex i hi)

/-- Build the `2 * m0`-word array `parEnt[z] = PosRot.parEnter m0 ds z` in linear time. -/
wram_def computeParEnter (dsPtr, dsLen, m0, parEnt) {
  m2 := m0 + m0
  for d in 0 .. m2 {
    mem[parEnt + d] := d
  }
  d := 0
  for t in 0 .. dsLen {
    i := dsLen - 1 - t
    d := mem[dsPtr + i]
    if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
    v := m0 + i
    mem[parEnt + tw] := v + v + 1
    i := 0; d := 0; tw := 0; v := 0
  }
  return 0
}

def computeParEnterSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (m0, ds) args => ⨆ (dsPtr : ℕ) (parEnt : ℕ),
    ⌜args = [dsPtr, ds.length, m0, parEnt] ∧
      (∀ d ∈ ds, d < 2 * m0) ∧
      dsPtr + ds.length < 2 ^ w ∧ parEnt + 2 * m0 < 2 ^ w ∧
      2 * (m0 + ds.length) + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list dsPtr ds * Assn.free parEnt (2 * m0)
  post := fun (m0, ds) args v => ⨆ (dsPtr : ℕ) (parEnt : ℕ),
    ⌜args = [dsPtr, ds.length, m0, parEnt] ∧ v = 0⌝ *
    Assn.list dsPtr ds * Assn.list parEnt ((List.range (2 * m0)).map (PosRot.parEnter m0 ds))

theorem computeParEnter_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some computeParEnter) :
    Meets w p f ((computeParEnterSpec w).withCost fun x _ =>
      60 * x.1 + 70 * x.2.length + 50) := by
  sep_enter ⟨m0, ds⟩ with hds hdsP hparE h2m hw2
  sep_apply (show Assn.free parEnt (2 * m0) =
      Assn.list parEnt (List.range 0 ++ List.replicate (2 * m0 - 0) 0) by simp [Assn.free])
  sep_step -- m2 := m0 + m0
  sep_for fun d =>
    ⟨[dsPtr, ds.length, m0, parEnt, m0 + m0, d, 0, 0, 0, 0],
      d ≤ 2 * m0, 20 * (2 * m0 - d) + 70 * ds.length + 30,
      [Assn.list dsPtr ds, Assn.list parEnt (List.range d ++ List.replicate (2 * m0 - d) 0)]⟩
  · have hlen_p : (List.range d ++ List.replicate (2 * m0 - d) 0).length = 2 * m0 := by simp; wr_omega
    have hstep_r : (List.range d ++ List.replicate (2 * m0 - d) 0).set d d =
        List.range (d + 1) ++ List.replicate (2 * m0 - (d + 1)) 0 := by
      apply List.ext_getElem (by simp; wr_omega)
      intro j hj1 hj2
      by_cases hjd : j = d
      · subst hjd; rw [List.getElem_set_self, List.getElem_append_left (by simp)]; simp
      · rw [List.getElem_set_ne (Ne.symm hjd)]
        by_cases hlt : j < d
        · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
          simp
        · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
          simp
    sep_run
  · have hfull : List.range (m0 + m0) ++ List.replicate (2 * m0 - (m0 + m0)) 0 =
        parEnterArrPrefix m0 ds 0 := by
      rw [show 2 * m0 - (m0 + m0) = 0 by wr_omega, show m0 + m0 = 2 * m0 by wr_omega]
      simp [parEnterArrPrefix]
    sep_apply (congrArg (Assn.list parEnt) hfull)
    sep_step -- d := 0
    sep_for fun t =>
      ⟨[dsPtr, ds.length, m0, parEnt, m0 + m0, 0, t, 0, 0, 0],
        t ≤ ds.length, 60 * (ds.length - t) + 15,
        [Assn.list dsPtr ds, Assn.list parEnt (parEnterArrPrefix m0 ds t)]⟩
    · have hlen_a := length_parEnterArrPrefix m0 ds t
      have hidx_lt : ds.length - 1 - t < ds.length := by wr_omega
      have hd_get : ds[ds.length - 1 - t]'hidx_lt = ds.getD (ds.length - 1 - t) 0 :=
        (List.getD_eq_getElem _ _ hidx_lt).symm
      have hd_lt : ds.getD (ds.length - 1 - t) 0 < 2 * m0 := by
        rw [← hd_get]; exact hds _ (List.getElem_mem hidx_lt)
      have htw_lt : twin (ds.getD (ds.length - 1 - t) 0) < 2 * m0 := twin_lt hd_lt
      sep_step; subst hi -- i
      sep_step; rw [hd_get] at hd; subst hd -- d
      sep_step -- if d % 2 == 0
      · have htw_eq : ds.getD (ds.length - 1 - t) 0 + 1 = twin (ds.getD (ds.length - 1 - t) 0) := by
          unfold twin; rw [ite_pos' hcond]
        sep_step; rw [htw_eq] at htw; subst htw
        sep_step; subst hv -- v
        sep_run
        show (parEnterArrPrefix m0 ds t).set _ _ = (parEnterArrPrefix m0 ds t).set _ _
        congr 1; wr_omega
      · have htw_eq : ds.getD (ds.length - 1 - t) 0 - 1 = twin (ds.getD (ds.length - 1 - t) 0) := by
          unfold twin; rw [ite_neg' hcond]
        sep_step; rw [htw_eq] at htw; subst htw
        sep_step; subst hv -- v
        sep_run
        show (parEnterArrPrefix m0 ds t).set _ _ = (parEnterArrPrefix m0 ds t).set _ _
        congr 1; wr_omega
    · sep_apply (congrArg (Assn.list parEnt) (parEnterArrPrefix_full hds))
      sep_step -- return 0

/-- Flat `(key, val)` pair list for `parBeforeDarts`: `(twin ds[i], 2 * (m0 + i) + 1)` for `i < k`. -/
def parBeforePairs (m0 : ℕ) (ds : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (ds.take k).zipIdx.map fun p => (twin p.1, 2 * (m0 + p.2) + 1)

theorem adjOf_parBeforePairs (m0 : ℕ) (ds : List ℕ) (d : ℕ) :
    adjOf (parBeforePairs m0 ds ds.length) d = PosRot.parBeforeDarts m0 ds d := by
  simp only [adjOf, parBeforePairs, PosRot.parBeforeDarts, List.take_length]
  induction ds.zipIdx with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : twin p.1 = d
    · simp [h, ih]
    · simp [h, ih]

/-- Flat `(key, val)` pair list for `parAfterDarts`: `(ds[i], 2 * (m0 + i))` in reverse order. -/
def parAfterPairs (m0 : ℕ) (ds : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun t =>
    let i := ds.length - 1 - t
    (ds.getD i 0, 2 * (m0 + i))

theorem adjOf_parAfterPairs (m0 : ℕ) (ds : List ℕ) (d : ℕ) :
    adjOf (parAfterPairs m0 ds ds.length) d = PosRot.parAfterDarts m0 ds d := by
  have hrev : parAfterPairs m0 ds ds.length =
      (ds.zipIdx.map fun p => (p.1, 2 * (m0 + p.2))).reverse := by
    apply List.ext_getElem (by simp [parAfterPairs])
    intro t ht1 ht2
    simp only [parAfterPairs, List.length_map, List.length_range] at ht1
    simp only [parAfterPairs, List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_zipIdx, List.getElem_zipIdx]
    have hidx : ds.length - 1 - t < ds.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp
  rw [hrev]
  unfold adjOf PosRot.parAfterDarts
  rw [List.filter_reverse, List.map_reverse]
  congr 1
  induction ds.zipIdx with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : p.1 = d
    · simp [h, ih]
    · simp [h, ih]

/-- Flat `(key, val)` pair list for `loopAfterDarts`: `(ls[j], j)` in reverse order. -/
def loopAfterPairs (ls : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun t =>
    let j := ls.length - 1 - t
    (ls.getD j 0, j)

theorem adjOf_loopAfterPairs (mPar : ℕ) (ls : List ℕ) (d : ℕ) :
    (adjOf (loopAfterPairs ls ls.length) d).flatMap (fun j => [2 * (mPar + j), 2 * (mPar + j) + 1]) =
      PosRot.loopAfterDarts mPar ls d := by
  have hrev : loopAfterPairs ls ls.length = (ls.zipIdx.map fun p => (p.1, p.2)).reverse := by
    apply List.ext_getElem (by simp [loopAfterPairs])
    intro t ht1 ht2
    simp only [loopAfterPairs, List.length_map, List.length_range] at ht1
    simp only [loopAfterPairs, List.getElem_map, List.getElem_range, List.getElem_reverse,
      List.length_map, List.length_zipIdx, List.getElem_zipIdx]
    have hidx : ls.length - 1 - t < ls.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hidx]
    simp
  rw [hrev]
  unfold adjOf PosRot.loopAfterDarts
  rw [List.filter_reverse, List.map_reverse]
  have heq : ((ls.zipIdx.map fun p => (p.1, p.2)).filter fun e => decide (e.1 = d)).map Prod.snd =
      (ls.zipIdx.filter fun p => decide (p.1 = d)).map Prod.snd := by
    induction ls.zipIdx with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases h : p.1 = d
      · simp only [h, decide_true, ↓reduceIte, List.map_cons, ih]
      · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ih]
  have hfm : ∀ xs : List (ℕ × ℕ),
      (xs.map Prod.snd).flatMap (fun j => [2 * (mPar + j), 2 * (mPar + j) + 1]) =
      xs.flatMap (fun p => [2 * (mPar + p.2), 2 * (mPar + p.2) + 1]) := fun xs => by
    rw [List.flatMap_map]
  rw [heq, ← List.map_reverse, hfm]

/-- Emit the three `(key, val)` pair arrays `(pBef, pAft, pLp)` for `adjBuild` in one pass. -/
wram_def emitExpansionPairs (dsPtr, dsLen, lsPtr, lsLen, m0, pBef, pAft, pLp) {
  for i in 0 .. dsLen {
    d := mem[dsPtr + i]
    if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
    v := m0 + i
    mem[pBef + i + i] := tw
    mem[pBef + i + i + 1] := v + v + 1
    d := 0; tw := 0; v := 0
  }
  i := 0
  for t in 0 .. dsLen {
    i := dsLen - 1 - t
    d := mem[dsPtr + i]
    v := m0 + i
    mem[pAft + t + t] := d
    mem[pAft + t + t + 1] := v + v
    i := 0; d := 0; v := 0
  }
  for t in 0 .. lsLen {
    j := lsLen - 1 - t
    d := mem[lsPtr + j]
    mem[pLp + t + t] := d
    mem[pLp + t + t + 1] := j
    j := 0; d := 0
  }
  return 0
}

def emitExpansionPairsSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (m0, ds, ls) args => ⨆ (dsPtr : ℕ) (lsPtr : ℕ) (pBef : ℕ) (pAft : ℕ) (pLp : ℕ),
    ⌜args = [dsPtr, ds.length, lsPtr, ls.length, m0, pBef, pAft, pLp] ∧
      (∀ d ∈ ds, d < 2 * m0) ∧
      dsPtr + ds.length < 2 ^ w ∧ lsPtr + ls.length < 2 ^ w ∧
      pBef + 2 * ds.length < 2 ^ w ∧ pAft + 2 * ds.length < 2 ^ w ∧
      pLp + 2 * ls.length < 2 ^ w ∧
      2 * (m0 + ds.length) + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.free pBef (ds.length + ds.length) *
    Assn.free pAft (ds.length + ds.length) *
    Assn.free pLp (ls.length + ls.length)
  post := fun (m0, ds, ls) args v => ⨆ (dsPtr : ℕ) (lsPtr : ℕ) (pBef : ℕ) (pAft : ℕ) (pLp : ℕ),
    ⌜args = [dsPtr, ds.length, lsPtr, ls.length, m0, pBef, pAft, pLp] ∧ v = 0⌝ *
    Assn.list dsPtr ds * Assn.list lsPtr ls *
    Assn.list pBef (edgeCells (parBeforePairs m0 ds ds.length)) *
    Assn.list pAft (edgeCells (parAfterPairs m0 ds ds.length)) *
    Assn.list pLp (edgeCells (loopAfterPairs ls ls.length))

private lemma padList_set_pair {cap : ℕ} {es : List (ℕ × ℕ)} (h : es.length + 1 ≤ cap) (a b : ℕ) :
    ((Wram.padList (cap + cap) (edgeCells es)).set (es.length + es.length) a).set
      (es.length + es.length + 1) b =
    Wram.padList (cap + cap) (edgeCells (es ++ [(a, b)])) := by
  apply List.ext_getElem
  · rw [List.length_set, List.length_set, Wram.length_padList (by rw [length_edgeCells]; wr_omega),
      Wram.length_padList (by rw [length_edgeCells, List.length_append]; simp; wr_omega)]
  · intro i hi1 hi2
    have hlen_ec : (edgeCells es).length = es.length + es.length := length_edgeCells es
    have hlen_new : (edgeCells (es ++ [(a, b)])).length = es.length + es.length + 2 := by
      rw [length_edgeCells, List.length_append]; simp; wr_omega
    have hlen_p : (Wram.padList (cap + cap) (edgeCells es)).length = cap + cap :=
      Wram.length_padList (by wr_omega)
    have hcat : edgeCells (es ++ [(a, b)]) = edgeCells es ++ [a, b] := by
      simp [edgeCells, List.flatMap_append]
    by_cases h1 : i = es.length + es.length + 1
    · subst h1; rw [List.getElem_set_self]; simp only [Wram.padList]
      rw [List.getElem_append_left (by wr_omega)]; simp [hcat, hlen_ec]
    · rw [List.getElem_set_ne (Ne.symm h1)]
      by_cases h0 : i = es.length + es.length
      · subst h0; rw [List.getElem_set_self]; simp only [Wram.padList]
        rw [List.getElem_append_left (by wr_omega)]; simp [hcat, hlen_ec]
      · rw [List.getElem_set_ne (Ne.symm h0)]
        by_cases hlt : i < es.length + es.length
        · simp only [Wram.padList]
          rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega)]
          simp only [hcat]; rw [List.getElem_append_left (by wr_omega)]
        · simp only [Wram.padList]
          rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega)]; simp

theorem emitExpansionPairs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitExpansionPairs) :
    Meets w p f ((emitExpansionPairsSpec w).withCost fun x _ =>
      150 * x.2.1.length + 70 * x.2.2.length + 60) := by
  sep_enter ⟨m0, ds, ls⟩ with hds hdsP hlsP hpB hpA hpL h2m hw2
  sep_apply (show Assn.free pBef (ds.length + ds.length) =
      Assn.list pBef (Wram.padList (ds.length + ds.length) (edgeCells (parBeforePairs m0 ds 0))) by
    simp [Assn.free, Wram.padList, parBeforePairs, edgeCells])
  sep_apply (show Assn.free pAft (ds.length + ds.length) =
      Assn.list pAft (Wram.padList (ds.length + ds.length) (edgeCells (parAfterPairs m0 ds 0))) by
    simp [Assn.free, Wram.padList, parAfterPairs, edgeCells])
  sep_apply (show Assn.free pLp (ls.length + ls.length) =
      Assn.list pLp (Wram.padList (ls.length + ls.length) (edgeCells (loopAfterPairs ls 0))) by
    simp [Assn.free, Wram.padList, loopAfterPairs, edgeCells])
  sep_for fun i =>
    ⟨[dsPtr, ds.length, lsPtr, ls.length, m0, pBef, pAft, pLp, i, 0, 0, 0, 0, 0],
      i ≤ ds.length, 65 * (ds.length - i) + 75 * ds.length + 70 * ls.length + 45,
      [Assn.list dsPtr ds, Assn.list lsPtr ls,
       Assn.list pBef (Wram.padList (ds.length + ds.length) (edgeCells (parBeforePairs m0 ds i))),
       Assn.list pAft (Wram.padList (ds.length + ds.length) (edgeCells (parAfterPairs m0 ds 0))),
       Assn.list pLp (Wram.padList (ls.length + ls.length) (edgeCells (loopAfterPairs ls 0)))]⟩
  · have hlen_b : (parBeforePairs m0 ds i).length = i := by simp [parBeforePairs]; wr_omega
    have hpad_b : (Wram.padList (ds.length + ds.length) (edgeCells (parBeforePairs m0 ds i))).length =
        ds.length + ds.length := Wram.length_padList (by rw [length_edgeCells, hlen_b]; wr_omega)
    have hd_lt : ds[i]'hhi < 2 * m0 := hds _ (List.getElem_mem hhi)
    have hstep_b : parBeforePairs m0 ds (i + 1) =
        parBeforePairs m0 ds i ++ [(twin (ds[i]'hhi), 2 * (m0 + i) + 1)] := by
      unfold parBeforePairs
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.zipIdx_append, List.map_append]
      simp [show (ds.take i).length = i by simp; wr_omega]
    sep_step -- d
    sep_step -- if d % 2 == 0
    · have htw_eq : ds[i]'hhi + 1 = twin (ds[i]'hhi) := by unfold twin; rw [ite_pos' hcond]
      sep_step with htw_v; rw [htw_eq] at htw_v; subst htw_v
      sep_run
      have hs := padList_set_pair (cap := ds.length) (es := parBeforePairs m0 ds i) (by wr_omega)
        (twin (ds[i]'hhi)) (2 * (m0 + i) + 1)
      rw [hlen_b] at hs
      rw [show m0 + i + (m0 + i) + 1 = 2 * (m0 + i) + 1 by wr_omega, hs, ← hstep_b]
    · have htw_eq : ds[i]'hhi - 1 = twin (ds[i]'hhi) := by unfold twin; rw [ite_neg' hcond]
      sep_step with htw_v; rw [htw_eq] at htw_v; subst htw_v
      sep_run
      have hs := padList_set_pair (cap := ds.length) (es := parBeforePairs m0 ds i) (by wr_omega)
        (twin (ds[i]'hhi)) (2 * (m0 + i) + 1)
      rw [hlen_b] at hs
      rw [show m0 + i + (m0 + i) + 1 = 2 * (m0 + i) + 1 by wr_omega, hs, ← hstep_b]
  · sep_step -- i := 0
    sep_for fun t =>
      ⟨[dsPtr, ds.length, lsPtr, ls.length, m0, pBef, pAft, pLp, 0, 0, 0, 0, t, 0],
        t ≤ ds.length, 60 * (ds.length - t) + 70 * ls.length + 30,
        [Assn.list dsPtr ds, Assn.list lsPtr ls,
         Assn.list pBef (Wram.padList (ds.length + ds.length) (edgeCells (parBeforePairs m0 ds ds.length))),
         Assn.list pAft (Wram.padList (ds.length + ds.length) (edgeCells (parAfterPairs m0 ds t))),
         Assn.list pLp (Wram.padList (ls.length + ls.length) (edgeCells (loopAfterPairs ls 0)))]⟩
    · have hlen_a : (parAfterPairs m0 ds t).length = t := by simp [parAfterPairs]
      have hpad_a : (Wram.padList (ds.length + ds.length) (edgeCells (parAfterPairs m0 ds t))).length =
          ds.length + ds.length := Wram.length_padList (by rw [length_edgeCells, hlen_a]; wr_omega)
      have hidx_lt : ds.length - 1 - t < ds.length := by wr_omega
      have hd_get : ds[ds.length - 1 - t]'hidx_lt = ds.getD (ds.length - 1 - t) 0 :=
        (List.getD_eq_getElem _ _ hidx_lt).symm
      have hstep_a : parAfterPairs m0 ds (t + 1) =
          parAfterPairs m0 ds t ++ [(ds.getD (ds.length - 1 - t) 0, 2 * (m0 + (ds.length - 1 - t)))] := by
        unfold parAfterPairs; rw [List.range_succ, List.map_append, List.map_singleton]
      sep_step; subst hi -- i
      sep_step; rw [hd_get] at hd; subst hd -- d
      sep_step; subst hv -- v
      sep_run
      have hs := padList_set_pair (cap := ds.length) (es := parAfterPairs m0 ds t) (by wr_omega)
        (ds.getD (ds.length - 1 - t) 0) (2 * (m0 + (ds.length - 1 - t)))
      rw [hlen_a] at hs
      rw [show m0 + (ds.length - 1 - t) + (m0 + (ds.length - 1 - t)) =
        2 * (m0 + (ds.length - 1 - t)) by wr_omega, hs, ← hstep_a]
    · sep_for fun t =>
        ⟨[dsPtr, ds.length, lsPtr, ls.length, m0, pBef, pAft, pLp, 0, 0, 0, 0, t, 0],
          t ≤ ls.length, 55 * (ls.length - t) + 15,
          [Assn.list dsPtr ds, Assn.list lsPtr ls,
           Assn.list pBef (Wram.padList (ds.length + ds.length) (edgeCells (parBeforePairs m0 ds ds.length))),
           Assn.list pAft (Wram.padList (ds.length + ds.length) (edgeCells (parAfterPairs m0 ds ds.length))),
           Assn.list pLp (Wram.padList (ls.length + ls.length) (edgeCells (loopAfterPairs ls t)))]⟩
      · have hlen_l : (loopAfterPairs ls t).length = t := by simp [loopAfterPairs]
        have hpad_l : (Wram.padList (ls.length + ls.length) (edgeCells (loopAfterPairs ls t))).length =
            ls.length + ls.length := Wram.length_padList (by rw [length_edgeCells, hlen_l]; wr_omega)
        have hidx_lt : ls.length - 1 - t < ls.length := by wr_omega
        have hd_get : ls[ls.length - 1 - t]'hidx_lt = ls.getD (ls.length - 1 - t) 0 :=
          (List.getD_eq_getElem _ _ hidx_lt).symm
        have hstep_l : loopAfterPairs ls (t + 1) =
            loopAfterPairs ls t ++ [(ls.getD (ls.length - 1 - t) 0, ls.length - 1 - t)] := by
          unfold loopAfterPairs; rw [List.range_succ, List.map_append, List.map_singleton]
        sep_step; subst hj -- j
        sep_step; rw [hd_get] at hd; subst hd -- d
        sep_run
        have hs := padList_set_pair (cap := ls.length) (es := loopAfterPairs ls t) (by wr_omega)
          (ls.getD (ls.length - 1 - t) 0) (ls.length - 1 - t)
        rw [hlen_l] at hs; rw [hs, ← hstep_l]
      · have hb_eq : Wram.padList (ds.length + ds.length) (edgeCells (parBeforePairs m0 ds ds.length)) =
            edgeCells (parBeforePairs m0 ds ds.length) := by
          unfold Wram.padList; rw [length_edgeCells]; simp [parBeforePairs]
        have ha_eq : Wram.padList (ds.length + ds.length) (edgeCells (parAfterPairs m0 ds ds.length)) =
            edgeCells (parAfterPairs m0 ds ds.length) := by
          unfold Wram.padList; rw [length_edgeCells]; simp [parAfterPairs]
        have hl_eq : Wram.padList (ls.length + ls.length) (edgeCells (loopAfterPairs ls ls.length)) =
            edgeCells (loopAfterPairs ls ls.length) := by
          unfold Wram.padList; rw [length_edgeCells]; simp [loopAfterPairs]
        sep_apply (congrArg (Assn.list pBef) hb_eq)
        sep_apply (congrArg (Assn.list pAft) ha_eq)
        sep_apply (congrArg (Assn.list pLp) hl_eq)
        sep_step -- return 0

/-- Expansion of one old dart `d` matching `diskFinalRot_basic`. -/
def dartExpList (m0 : ℕ) (ds ls : List ℕ) (d : ℕ) : List ℕ :=
  PosRot.parBeforeDarts m0 ds d ++ [d] ++
    PosRot.loopAfterDarts (m0 + ds.length) ls d ++
    PosRot.parAfterDarts m0 ds d

private lemma padList_set_one' {cap : ℕ} {xs : List ℕ} (h : xs.length + 1 ≤ cap) (v : ℕ) :
    (Wram.padList cap xs).set xs.length v = Wram.padList cap (xs ++ [v]) := by
  apply List.ext_getElem
  · rw [List.length_set, Wram.length_padList (by wr_omega), Wram.length_padList (by simp; wr_omega)]
  · intro i hi1 hi2
    by_cases he : i = xs.length
    · subst he; rw [List.getElem_set_self]; simp only [Wram.padList]
      rw [List.getElem_append_left (by simp)]; simp
    · rw [List.getElem_set_ne (Ne.symm he)]
      by_cases hlt : i < xs.length
      · simp only [Wram.padList]
        rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; wr_omega),
          List.getElem_append_left hlt]
      · simp only [Wram.padList]
        rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by simp; wr_omega)]; simp

private lemma start_adjOf_le {ps : List (ℕ × ℕ)} {n : ℕ} :
    start (adjOf ps) n ≤ ps.length := by
  have h1 : (targets n (adjOf ps)).length = start (adjOf ps) n := length_targets n _
  rw [← h1]
  clear h1
  have hsum : ∀ m, ((List.range m).map fun u => (adjOf ps u).length).sum ≤ ps.length := by
    intro m
    induction ps with
    | nil => simp [adjOf]
    | cons p tl ih =>
      have hstep : ∀ u, (adjOf (p :: tl) u).length =
          (if p.1 = u then 1 else 0) + (adjOf tl u).length := fun u => by
        unfold adjOf; rw [List.filter_cons]
        by_cases h : p.1 = u <;> simp [h, Nat.add_comm]
      simp_rw [hstep]
      rw [List.sum_map_add]
      have h1_le : ((List.range m).map fun u => if p.1 = u then 1 else 0).sum ≤ 1 := by
        clear ih
        induction m with
        | zero => simp
        | succ k ihk =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          by_cases hk : p.1 = k
          · subst hk
            have hz : ((List.range p.1).map fun u => if p.1 = u then 1 else 0).sum = 0 := by
              apply List.sum_eq_zero; intro x hx
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨u, hu, rfl⟩ := hx; simp [show p.1 ≠ u by wr_omega]
            rw [hz]; simp
          · rw [ite_neg' hk]; wr_omega
      have hih : ((List.range m).map fun u => (adjOf tl u).length).sum ≤ tl.length := ih
      simp only [List.length_cons]; wr_omega
  simpa [length_targets, start] using hsum n

private def lpEmitPrefix (mPar : ℕ) (xs : List ℕ) (t : ℕ) : List ℕ :=
  (xs.take t).flatMap (fun j => [2 * (mPar + j), 2 * (mPar + j) + 1])

private lemma length_lpEmitPrefix (mPar : ℕ) (xs : List ℕ) {t : ℕ} (ht : t ≤ xs.length) :
    (lpEmitPrefix mPar xs t).length = 2 * t := by
  have htk : (xs.take t).length = t := by simp; wr_omega
  have hflat2 : ∀ ys : List ℕ,
      (ys.flatMap (fun j => [2 * (mPar + j), 2 * (mPar + j) + 1])).length = 2 * ys.length := by
    intro ys; induction ys with
    | nil => rfl
    | cons j tl ih => simp [ih]; wr_omega
  unfold lpEmitPrefix; rw [hflat2, htk]

/-- Emit the loop-dart pairs for `d` into `pFinRot + pos ..`, returning `pos + 2 * |fLp d|`. -/
wram_def emitLoopDarts (lO, lL, d, mPar, pFinRot, pos) {
  ls0 := mem[lO + d]
  ls1 := mem[lO + d + 1]
  for k in ls0 .. ls1 {
    j := mem[lL + k]
    v := mPar + j
    mem[pFinRot + pos] := v + v
    mem[pFinRot + pos + 1] := v + v + 1
    pos := pos + 2
    j := 0; v := 0
  }
  return pos
}

def emitLoopDartsSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (m0, ls, d, mPar, pos) args =>
    ⨆ (lO : ℕ) (lL : ℕ) (pFinRot : ℕ),
    let fLp := adjOf (loopAfterPairs ls ls.length)
    ⌜args = [lO, lL, d, mPar, pFinRot, pos] ∧
      d < 2 * m0 ∧ lO + 2 * m0 + 1 < 2 ^ w ∧ lL + ls.length < 2 ^ w ∧
      pFinRot + pos + 2 * (fLp d).length < 2 ^ w ∧
      2 * (mPar + ls.length) + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj lO lL (2 * m0) fLp *
    Assn.free (pFinRot + pos) (2 * (fLp d).length)
  post := fun (m0, ls, d, mPar, pos) args v =>
    ⨆ (lO : ℕ) (lL : ℕ) (pFinRot : ℕ),
    let fLp := adjOf (loopAfterPairs ls ls.length)
    ⌜args = [lO, lL, d, mPar, pFinRot, pos] ∧
      v = pos + 2 * (fLp d).length⌝ *
    Assn.adj lO lL (2 * m0) fLp *
    Assn.list (pFinRot + pos) (PosRot.loopAfterDarts mPar ls d)

theorem emitLoopDarts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitLoopDarts) :
    Meets w p f ((emitLoopDartsSpec w).withCost fun x _ =>
      90 * (adjOf (loopAfterPairs x.2.1 x.2.1.length) x.2.2.1).length + 45) := by
  sep_enter ⟨m0, ls, d, mPar, pos⟩ with hd hlO hlL hpFin h2m hw2
  wr_set fLp := adjOf (loopAfterPairs ls ls.length)
  have hLp_eq : (fLp d).flatMap (fun j => [2 * (mPar + j), 2 * (mPar + j) + 1]) =
      PosRot.loopAfterDarts mPar ls d := adjOf_loopAfterPairs mPar ls d
  have hLp_tot : start fLp (2 * m0) ≤ ls.length :=
    (start_adjOf_le (ps := loopAfterPairs ls ls.length) (n := 2 * m0)).trans_eq (by simp [loopAfterPairs])
  sep_apply (adj_eq lO lL (2 * m0) fLp).symm
  have hloL : (offsets (2 * m0) fLp).length = 2 * m0 + 1 := length_offsets ..
  have hltL : (targets (2 * m0) fLp).length = start fLp (2 * m0) := length_targets ..
  have hL0 : (offsets (2 * m0) fLp)[d]'(by wr_omega) = start fLp d := by
    rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
  have hL1 : (offsets (2 * m0) fLp)[d + 1]'(by wr_omega) = start fLp d + (fLp d).length := by
    rw [← List.getD_eq_getElem _ 0, show (offsets (2 * m0) fLp).getD (d + 1) 0 = start fLp (d + 1)
      from offsets_getD _ (by wr_omega), start_succ]
  have hLmono : start fLp d + (fLp d).length ≤ start fLp (2 * m0) := by
    rw [← start_succ]; exact start_mono _ (by wr_omega)
  sep_apply (show Assn.free (pFinRot + pos) (2 * (fLp d).length) =
      Assn.list (pFinRot + pos) (Wram.padList (2 * (fLp d).length) (lpEmitPrefix mPar (fLp d) 0)) by
    simp [Assn.free, Wram.padList, lpEmitPrefix])
  sep_step; rw [hL0] at hls0; subst hls0
  sep_step; rw [hL1] at hls1; subst hls1
  sep_for fun k =>
    ⟨[lO, lL, d, mPar, pFinRot, pos + 2 * (k - start fLp d),
      start fLp d, start fLp d + (fLp d).length, k, 0, 0],
      k ≤ start fLp d + (fLp d).length,
      75 * (start fLp d + (fLp d).length - k) + 15,
      [Assn.list lO (offsets (2 * m0) fLp), Assn.list lL (targets (2 * m0) fLp),
       Assn.list (pFinRot + pos) (Wram.padList (2 * (fLp d).length) (lpEmitPrefix mPar (fLp d) (k - start fLp d)))]⟩
  · wr_set t := k - start fLp d
    have ht_lt : t < (fLp d).length := by wr_omega
    have hlen_em : (lpEmitPrefix mPar (fLp d) t).length = 2 * t :=
      length_lpEmitPrefix mPar (fLp d) (by wr_omega)
    have hpad_l : (Wram.padList (2 * (fLp d).length) (lpEmitPrefix mPar (fLp d) t)).length =
        2 * (fLp d).length := Wram.length_padList (by wr_omega)
    have hj_get : (targets (2 * m0) fLp)[k]'(by wr_omega) = (fLp d)[t]'ht_lt := by
      have h1 : (targets (2 * m0) fLp).getD k 0 = (fLp d).getD t 0 := by
        rw [show k = start fLp d + t by wr_omega]; exact targets_getD hd ht_lt
      rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ ht_lt]
    have hj_lt_ls : (fLp d)[t]'ht_lt < ls.length := by
      have hmem : (fLp d)[t]'ht_lt ∈ fLp d := List.getElem_mem ht_lt
      have hmem' : (fLp d)[t]'ht_lt ∈ adjOf (loopAfterPairs ls ls.length) d := hmem
      simp only [adjOf, loopAfterPairs, List.mem_map, List.mem_filter, List.mem_range] at hmem'
      obtain ⟨_, ⟨⟨idx, hidx, rfl⟩, _⟩, heq⟩ := hmem'
      dsimp at heq; wr_omega
    sep_step; rw [hj_get] at hj; subst hj
    sep_step; subst hv
    sep_step; sep_step; sep_step; sep_step
    have hstep_em : lpEmitPrefix mPar (fLp d) (t + 1) =
        lpEmitPrefix mPar (fLp d) t ++ [2 * (mPar + (fLp d)[t]'ht_lt), 2 * (mPar + (fLp d)[t]'ht_lt) + 1] := by
      unfold lpEmitPrefix
      rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some, List.flatMap_append]
      simp
    have hset1 := padList_set_one' (cap := 2 * (fLp d).length) (xs := lpEmitPrefix mPar (fLp d) t)
      (by wr_omega) (2 * (mPar + (fLp d)[t]'ht_lt))
    have hset2 := padList_set_one' (cap := 2 * (fLp d).length)
      (xs := lpEmitPrefix mPar (fLp d) t ++ [2 * (mPar + (fLp d)[t]'ht_lt)])
      (by simp [hlen_em]; wr_omega) (2 * (mPar + (fLp d)[t]'ht_lt) + 1)
    rw [hlen_em] at hset1
    rw [List.length_append, List.length_singleton, hlen_em] at hset2
    sep_apply (show Assn.list (pFinRot + pos)
          (((Wram.padList (2 * (fLp d).length) (lpEmitPrefix mPar (fLp d) t)).set
              (2 * t)
              (mPar + (fLp d)[t]'ht_lt + (mPar + (fLp d)[t]'ht_lt))).set
            (2 * t + 1)
            (mPar + (fLp d)[t]'ht_lt + (mPar + (fLp d)[t]'ht_lt) + 1)) =
        Assn.list (pFinRot + pos)
          (Wram.padList (2 * (fLp d).length) (lpEmitPrefix mPar (fLp d) (k + 1 - start fLp d))) by
      rw [show mPar + (fLp d)[t]'ht_lt + (mPar + (fLp d)[t]'ht_lt) =
          2 * (mPar + (fLp d)[t]'ht_lt) by wr_omega,
        hset1, hset2, List.append_assoc, List.singleton_append,
        show k + 1 - start fLp d = t + 1 by wr_omega, ← hstep_em])
    sep_run
  · have hLp_len : (PosRot.loopAfterDarts mPar ls d).length = 2 * (fLp d).length := by
      rw [← hLp_eq]; induction fLp d with
      | nil => simp
      | cons j tl ih => simp [List.flatMap_cons, ih]; wr_omega
    have hLp_fin : Wram.padList (2 * (fLp d).length)
        (lpEmitPrefix mPar (fLp d) (start fLp d + (fLp d).length - start fLp d)) =
        PosRot.loopAfterDarts mPar ls d := by
      rw [show start fLp d + (fLp d).length - start fLp d = (fLp d).length by wr_omega]
      have h1 : lpEmitPrefix mPar (fLp d) (fLp d).length = PosRot.loopAfterDarts mPar ls d := by
        unfold lpEmitPrefix; rw [List.take_length]; exact hLp_eq
      rw [h1, Wram.padList, hLp_len, Nat.sub_self]; simp
    sep_apply (congrArg (Assn.list (pFinRot + pos)) hLp_fin)
    sep_apply (adj_eq lO lL (2 * m0) fLp)
    sep_step -- return pos
    dsimp only [fLp]; wr_omega

/-- Copy adjacency slice `f d` from `Assn.adj aO aL n f` into `pDst + pos ..`, returning `pos + |f d|`. -/
wram_def copyAdjSlice (aO, aL, d, pDst, pos) {
  s0 := mem[aO + d]
  s1 := mem[aO + d + 1]
  for k in s0 .. s1 {
    x := mem[aL + k]
    mem[pDst + pos] := x
    pos := pos + 1
    x := 0
  }
  return pos
}

def copyAdjSliceSpec (w : ℕ) : Spec (ℕ × (ℕ → List ℕ) × ℕ × ℕ) where
  pre := fun (n, f, d, pos) args => ⨆ (aO : ℕ) (aL : ℕ) (pDst : ℕ),
    ⌜args = [aO, aL, d, pDst, pos] ∧
      d < n ∧ aO + n + 1 < 2 ^ w ∧ aL + start f n < 2 ^ w ∧
      pDst + pos + (f d).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj aO aL n f * Assn.free (pDst + pos) (f d).length
  post := fun (n, f, d, pos) args v => ⨆ (aO : ℕ) (aL : ℕ) (pDst : ℕ),
    ⌜args = [aO, aL, d, pDst, pos] ∧ v = pos + (f d).length⌝ *
    Assn.adj aO aL n f * Assn.list (pDst + pos) (f d)

theorem copyAdjSlice_meets {w : ℕ} {p : Program} {fP : ℕ}
    (hproc : p.procs[fP]? = some copyAdjSlice) :
    Meets w p fP ((copyAdjSliceSpec w).withCost fun x _ => 50 * (x.2.1 x.2.2.1).length + 45) := by
  sep_enter ⟨n, f, d, pos⟩ with hd haO haL hpDst hw1
  sep_apply (adj_eq aO aL n f).symm
  have hlo : (offsets n f).length = n + 1 := length_offsets ..
  have hlt : (targets n f).length = start f n := length_targets ..
  have h0 : (offsets n f)[d]'(by wr_omega) = start f d := by
    rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
  have h1 : (offsets n f)[d + 1]'(by wr_omega) = start f d + (f d).length := by
    rw [← List.getD_eq_getElem _ 0, show (offsets n f).getD (d + 1) 0 = start f (d + 1)
      from offsets_getD _ (by wr_omega), start_succ]
  have hmono : start f d + (f d).length ≤ start f n := by
    rw [← start_succ]; exact start_mono _ (by wr_omega)
  sep_apply (show Assn.free (pDst + pos) (f d).length =
      Assn.list (pDst + pos) (Wram.padList (f d).length ((f d).take 0)) by
    simp [Assn.free, Wram.padList])
  sep_step; rw [h0] at hs0; subst hs0
  sep_step; rw [h1] at hs1; subst hs1
  sep_for fun k =>
    ⟨[aO, aL, d, pDst, pos + (k - start f d), start f d, start f d + (f d).length, k, 0],
      k ≤ start f d + (f d).length,
      40 * (start f d + (f d).length - k) + 15,
      [Assn.list aO (offsets n f), Assn.list aL (targets n f),
       Assn.list (pDst + pos) (Wram.padList (f d).length ((f d).take (k - start f d)))]⟩
  · wr_set j := k - start f d
    have hj_lt : j < (f d).length := by wr_omega
    have htake_len : ((f d).take j).length = j := by simp; wr_omega
    have hpad_len : (Wram.padList (f d).length ((f d).take j)).length = (f d).length :=
      Wram.length_padList (by wr_omega)
    have hx_get : (targets n f)[k]'(by wr_omega) = (f d)[j]'hj_lt := by
      have h1' : (targets n f).getD k 0 = (f d).getD j 0 := by
        rw [show k = start f d + j by wr_omega]; exact targets_getD hd hj_lt
      rw [← List.getD_eq_getElem _ 0, h1', List.getD_eq_getElem _ _ hj_lt]
    sep_step; rw [hx_get] at hx; subst hx
    sep_step; sep_step
    have hset := padList_set_one' (cap := (f d).length) (xs := (f d).take j)
      (by wr_omega) ((f d)[j]'hj_lt)
    rw [htake_len] at hset
    sep_apply (show Assn.list (pDst + pos) ((Wram.padList (f d).length ((f d).take j)).set
          (pDst + (pos + j) - (pDst + pos)) ((f d)[j]'hj_lt)) =
        Assn.list (pDst + pos) (Wram.padList (f d).length ((f d).take (k + 1 - start f d))) by
      rw [show pDst + (pos + j) - (pDst + pos) = j by wr_omega, hset,
        show k + 1 - start f d = j + 1 by wr_omega, List.take_add_one,
        List.getElem?_eq_getElem hj_lt, Option.toList_some])
    sep_run
  · have hfin : Wram.padList (f d).length
        ((f d).take (start f d + (f d).length - start f d)) = f d := by
      rw [show start f d + (f d).length - start f d = (f d).length by wr_omega,
        List.take_length, Wram.padList]; simp
    sep_apply (congrArg (Assn.list (pDst + pos)) hfin)
    sep_apply (adj_eq aO aL n f)
    sep_step -- return pos

/-- Emit `dartExpList m0 ds ls d` into `pFinRot + pos ..`, returning `pos + (dartExpList ...).length`. -/
wram_def emitDartExpansion (copyP loopP : ℕ) (bO, bL, lO, lL, aO, aL, d, mPar, pFinRot, pos) {
  pos := copyP(bO, bL, d, pFinRot, pos)
  mem[pFinRot + pos] := d
  pos := pos + 1
  pos := loopP(lO, lL, d, mPar, pFinRot, pos)
  pos := copyP(aO, aL, d, pFinRot, pos)
  return pos
}

def emitDartExpansionSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (m0, ds, ls, d, pos) args =>
    ⨆ (bO : ℕ) (bL : ℕ) (lO : ℕ) (lL : ℕ) (aO : ℕ) (aL : ℕ) (pFinRot : ℕ),
    let fBef := adjOf (parBeforePairs m0 ds ds.length)
    let fLp := adjOf (loopAfterPairs ls ls.length)
    let fAft := adjOf (parAfterPairs m0 ds ds.length)
    let mPar := m0 + ds.length
    ⌜args = [bO, bL, lO, lL, aO, aL, d, mPar, pFinRot, pos] ∧
      d < 2 * m0 ∧
      bO + 2 * m0 + 1 < 2 ^ w ∧ bL + ds.length < 2 ^ w ∧
      lO + 2 * m0 + 1 < 2 ^ w ∧ lL + ls.length < 2 ^ w ∧
      aO + 2 * m0 + 1 < 2 ^ w ∧ aL + ds.length < 2 ^ w ∧
      pFinRot + pos + (dartExpList m0 ds ls d).length < 2 ^ w ∧
      2 * (mPar + ls.length) + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.adj bO bL (2 * m0) fBef *
    Assn.adj lO lL (2 * m0) fLp *
    Assn.adj aO aL (2 * m0) fAft *
    Assn.free (pFinRot + pos) (dartExpList m0 ds ls d).length
  post := fun (m0, ds, ls, d, pos) args v =>
    ⨆ (bO : ℕ) (bL : ℕ) (lO : ℕ) (lL : ℕ) (aO : ℕ) (aL : ℕ) (pFinRot : ℕ),
    let fBef := adjOf (parBeforePairs m0 ds ds.length)
    let fLp := adjOf (loopAfterPairs ls ls.length)
    let fAft := adjOf (parAfterPairs m0 ds ds.length)
    let mPar := m0 + ds.length
    ⌜args = [bO, bL, lO, lL, aO, aL, d, mPar, pFinRot, pos] ∧
      v = pos + (dartExpList m0 ds ls d).length⌝ *
    Assn.adj bO bL (2 * m0) fBef *
    Assn.adj lO lL (2 * m0) fLp *
    Assn.adj aO aL (2 * m0) fAft *
    Assn.list (pFinRot + pos) (dartExpList m0 ds ls d)

theorem emitDartExpansion_meets {w : ℕ} {p : Program} {f copyP loopP : ℕ}
    (hproc : p.procs[f]? = some (emitDartExpansion copyP loopP))
    (hcopy : Meets w p copyP ((copyAdjSliceSpec w).withCost fun x _ => 50 * (x.2.1 x.2.2.1).length + 45))
    (hloop : Meets w p loopP ((emitLoopDartsSpec w).withCost fun x _ =>
      90 * (adjOf (loopAfterPairs x.2.1 x.2.1.length) x.2.2.1).length + 45)) :
    Meets w p f ((emitDartExpansionSpec w).withCost fun x _ =>
      55 * (dartExpList x.1 x.2.1 x.2.2.1 x.2.2.2.1).length + 180) := by
  sep_enter ⟨m0, ds, ls, d, pos⟩ with hd hbO hbL hlO hlL haO haL hpFin h2m hw2
  wr_set fBef := adjOf (parBeforePairs m0 ds ds.length)
  wr_set fLp := adjOf (loopAfterPairs ls ls.length)
  wr_set fAft := adjOf (parAfterPairs m0 ds ds.length)
  wr_set mPar := m0 + ds.length
  have hBef_eq : fBef d = PosRot.parBeforeDarts m0 ds d := adjOf_parBeforePairs m0 ds d
  have hAft_eq : fAft d = PosRot.parAfterDarts m0 ds d := adjOf_parAfterPairs m0 ds d
  have hLp_eq : (fLp d).flatMap (fun j => [2 * (mPar + j), 2 * (mPar + j) + 1]) =
      PosRot.loopAfterDarts mPar ls d := adjOf_loopAfterPairs mPar ls d
  have hLp_len : (PosRot.loopAfterDarts mPar ls d).length = 2 * (fLp d).length := by
    rw [← hLp_eq]
    induction fLp d with
    | nil => simp
    | cons j tl ih => simp [List.flatMap_cons, ih]; wr_omega
  have hexp_len : (dartExpList m0 ds ls d).length =
      (fBef d).length + 1 + 2 * (fLp d).length + (fAft d).length := by
    simp only [dartExpList, List.length_append, List.length_singleton, hBef_eq, hAft_eq, hLp_len, mPar]
  have hBef_tot : start fBef (2 * m0) ≤ ds.length :=
    (start_adjOf_le (ps := parBeforePairs m0 ds ds.length) (n := 2 * m0)).trans_eq (by simp [parBeforePairs])
  have hAft_tot : start fAft (2 * m0) ≤ ds.length :=
    (start_adjOf_le (ps := parAfterPairs m0 ds ds.length) (n := 2 * m0)).trans_eq (by simp [parAfterPairs])
  have hsplit_out :
      Assn.free (pFinRot + pos) (dartExpList m0 ds ls d).length =
      Assn.free (pFinRot + pos) (fBef d).length *
      (pFinRot + pos + (fBef d).length ↦ 0) *
      Assn.free (pFinRot + pos + (fBef d).length + 1) (2 * (fLp d).length) *
      Assn.free (pFinRot + pos + (fBef d).length + 1 + 2 * (fLp d).length) (fAft d).length := by
    rw [hexp_len]
    have h1 := free_split_add2 (pFinRot + pos) ((fBef d).length + 1 + 2 * (fLp d).length) (fAft d).length
    have h2 := free_split_add2 (pFinRot + pos) ((fBef d).length + 1) (2 * (fLp d).length)
    have h3 := free_split_add2 (pFinRot + pos) (fBef d).length 1
    rw [h1, h2, h3]
    have h1cell : Assn.free (pFinRot + pos + (fBef d).length) 1 =
        (pFinRot + pos + (fBef d).length ↦ 0) := by
      change Assn.list _ [0] = _; simp [Assn.list_cons, Assn.list_nil]
    rw [h1cell, show pFinRot + pos + ((fBef d).length + 1) = pFinRot + pos + (fBef d).length + 1 by wr_omega,
      show pFinRot + pos + ((fBef d).length + 1 + 2 * (fLp d).length) =
        pFinRot + pos + (fBef d).length + 1 + 2 * (fLp d).length by wr_omega]
  sep_apply hsplit_out
  sep_step from (2 * m0, fBef, d, pos) -- copyP bO bL
  sep_step -- mem[pFinRot + pos] := d
  sep_step -- pos := pos + 1
  sep_step from (m0, ls, d, mPar, pos + (fBef d).length + 1) -- loopP
  sep_step from (2 * m0, fAft, d, pos + (fBef d).length + 1 + 2 * (fLp d).length) -- copyP aO aL
  have hmerge :
      Assn.list (pFinRot + pos) (fBef d) *
      (pFinRot + pos + (fBef d).length ↦ d) *
      Assn.list (pFinRot + pos + (fBef d).length + 1) (PosRot.loopAfterDarts mPar ls d) *
      Assn.list (pFinRot + pos + (fBef d).length + 1 + 2 * (fLp d).length) (fAft d) =
      Assn.list (pFinRot + pos) (dartExpList m0 ds ls d) := by
    have hLp_len' : (PosRot.loopAfterDarts (m0 + ds.length) ls d).length = 2 * (fLp d).length := hLp_len
    simp only [dartExpList, ← hBef_eq, ← hAft_eq, mPar]
    rw [Assn.list_append, Assn.list_append, Assn.list_append]
    have h1c : Assn.list (pFinRot + pos + (fBef d).length) [d] =
        (pFinRot + pos + (fBef d).length ↦ d) := by simp [Assn.list_cons, Assn.list_nil]
    rw [h1c]
    simp only [List.length_append, List.length_singleton, hLp_len']
    rw [show pFinRot + pos + ((fBef d).length + 1) = pFinRot + pos + (fBef d).length + 1 by wr_omega,
      show pFinRot + pos + ((fBef d).length + 1 + 2 * (fLp d).length) =
        pFinRot + pos + (fBef d).length + 1 + 2 * (fLp d).length by wr_omega]
  sep_apply hmerge
  sep_step -- return pos
  dsimp only [fLp] at *; subst_vars; wr_omega

/-- Build the expanded rotation system `(pFinOff, pFinRot)` of `P_fin` from `P_0` and the three
expansion bucket structures `(bO, bL)`, `(lO, lL)`, `(aO, aL)`. Returns `2 * P_fin.m`. -/
wram_def buildExpandedRot (expDartP : ℕ)
    (p0Off, p0Rot, nB, bO, bL, lO, lL, aO, aL, mPar, pFinOff, pFinRot) {
  pos := 0
  for u in 0 .. nB {
    mem[pFinOff + u] := pos
    s0 := mem[p0Off + u]
    s1 := mem[p0Off + u + 1]
    for k in s0 .. s1 {
      d := mem[p0Rot + k]
      pos := expDartP(bO, bL, lO, lL, aO, aL, d, mPar, pFinRot, pos)
      d := 0
    }
    s0 := 0; s1 := 0; k := 0
  }
  mem[pFinOff + nB] := pos
  return pos
}

def buildExpandedRotSpec (w : ℕ) : Spec (PosRot × List ℕ × List ℕ × PosRot) where
  pre := fun (P_0, ds, ls, P_fin) args =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (bO : ℕ) (bL : ℕ) (lO : ℕ) (lL : ℕ)
      (aO : ℕ) (aL : ℕ) (pFinOff : ℕ) (pFinRot : ℕ),
    let fBef := adjOf (parBeforePairs P_0.m ds ds.length)
    let fLp := adjOf (loopAfterPairs ls ls.length)
    let fAft := adjOf (parAfterPairs P_0.m ds ds.length)
    let mPar := P_0.m + ds.length
    ⌜args = [p0Off, p0Rot, P_0.n, bO, bL, lO, lL, aO, aL, mPar, pFinOff, pFinRot] ∧
      P_0.IsValid ∧ P_fin.IsValid ∧ P_fin.n = P_0.n ∧ P_fin.m = mPar + ls.length ∧
      (∀ u < P_0.n, P_fin.rot.getD u [] = (P_0.rot.getD u []).flatMap (dartExpList P_0.m ds ls)) ∧
      p0Off + P_0.n + 1 < 2 ^ w ∧ p0Rot + 2 * P_0.m < 2 ^ w ∧
      bO + 2 * P_0.m + 1 < 2 ^ w ∧ bL + ds.length < 2 ^ w ∧
      lO + 2 * P_0.m + 1 < 2 ^ w ∧ lL + ls.length < 2 ^ w ∧
      aO + 2 * P_0.m + 1 < 2 ^ w ∧ aL + ds.length < 2 ^ w ∧
      pFinOff + P_0.n + 1 < 2 ^ w ∧ pFinRot + 2 * P_fin.m < 2 ^ w ∧
      2 * P_fin.m + 2 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.adj bO bL (2 * P_0.m) fBef *
    Assn.adj lO lL (2 * P_0.m) fLp *
    Assn.adj aO aL (2 * P_0.m) fAft *
    Assn.free pFinOff (P_0.n + 1) * Assn.free pFinRot (2 * P_fin.m)
  post := fun (P_0, ds, ls, P_fin) args v =>
    ⨆ (p0Off : ℕ) (p0Rot : ℕ) (bO : ℕ) (bL : ℕ) (lO : ℕ) (lL : ℕ)
      (aO : ℕ) (aL : ℕ) (pFinOff : ℕ) (pFinRot : ℕ),
    let fBef := adjOf (parBeforePairs P_0.m ds ds.length)
    let fLp := adjOf (loopAfterPairs ls ls.length)
    let fAft := adjOf (parAfterPairs P_0.m ds ds.length)
    let mPar := P_0.m + ds.length
    ⌜args = [p0Off, p0Rot, P_0.n, bO, bL, lO, lL, aO, aL, mPar, pFinOff, pFinRot] ∧
      v = 2 * P_fin.m⌝ *
    Assn.list p0Off (posRotOffsets P_0) * Assn.list p0Rot P_0.rot.flatten *
    Assn.adj bO bL (2 * P_0.m) fBef *
    Assn.adj lO lL (2 * P_0.m) fLp *
    Assn.adj aO aL (2 * P_0.m) fAft *
    Assn.list pFinOff (posRotOffsets P_fin) * Assn.list pFinRot P_fin.rot.flatten

/-- Partial offset array of `P_fin` after processing vertices `0 .. u - 1`. -/
private def expOffPrefix (P_fin : PosRot) (nB : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (nB + 1) 0
  | u + 1 => (expOffPrefix P_fin nB u).set u (start (fun v => P_fin.rot.getD v []) u)

private lemma length_expOffPrefix (P_fin : PosRot) (nB u : ℕ) :
    (expOffPrefix P_fin nB u).length = nB + 1 := by
  induction u with
  | zero => simp [expOffPrefix]
  | succ k ih => simp [expOffPrefix, ih]

private lemma expOffPrefix_full_set (P_fin : PosRot) {nB : ℕ} (hn : P_fin.n = nB) :
    (expOffPrefix P_fin nB nB).set nB (start (fun v => P_fin.rot.getD v []) nB) =
      posRotOffsets P_fin := by
  have hlen := length_expOffPrefix P_fin nB nB
  have hget : ∀ m u (hu : u < m) (hmn : m ≤ nB),
      (expOffPrefix P_fin nB m)[u]'(by rw [length_expOffPrefix]; wr_omega) =
        start (fun v => P_fin.rot.getD v []) u := by
    intro m; induction m with
    | zero => intro u hu; wr_omega
    | succ k ih =>
      intro u hu hkn; unfold expOffPrefix
      by_cases huk : u = k
      · subst huk; rw [List.getElem_set_self]
      · rw [List.getElem_set_ne (Ne.symm huk)]; exact ih u (by wr_omega) (by wr_omega)
  unfold posRotOffsets; rw [hn]
  apply List.ext_getElem (by simp [hlen, length_offsets])
  intro i hi1 hi2
  rw [length_offsets] at hi2
  by_cases hin : i = nB
  · subst hin; rw [List.getElem_set_self, ← List.getD_eq_getElem _ 0, offsets_getD _ le_rfl]
  · rw [List.getElem_set_ne (Ne.symm hin), hget nB i (by wr_omega) le_rfl,
      ← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]

theorem buildExpandedRot_meets {w : ℕ} {p : Program} {f expDartP : ℕ}
    (hproc : p.procs[f]? = some (buildExpandedRot expDartP))
    (hexp : Meets w p expDartP ((emitDartExpansionSpec w).withCost fun x _ =>
      55 * (dartExpList x.1 x.2.1 x.2.2.1 x.2.2.2.1).length + 180)) :
    Meets w p f ((buildExpandedRotSpec w).withCost fun x _ =>
      90 * x.1.n + 460 * x.1.m + 140 * x.2.2.2.m + 60) := by
  sep_enter ⟨P_0, ds, ls, P_fin⟩ with
    hP0 hPfin hPn_fin hPm_fin hrot_fin hp0Off hp0Rot hbO hbL hlO hlL haO haL hpFO hpFR h2mF hw2
  have hflat0 := posRot_flatten_eq_targets hP0
  have hstart0 := posRot_start_eq_two_m hP0
  have hflatF := posRot_flatten_eq_targets hPfin
  have hstartF := posRot_start_eq_two_m hPfin
  have hlo0 : (posRotOffsets P_0).length = P_0.n + 1 := length_offsets P_0.n _
  have hlt0 : P_0.rot.flatten.length = 2 * P_0.m := by rw [hflat0, length_targets, hstart0]
  sep_apply (show Assn.free pFinOff (P_0.n + 1) = Assn.list pFinOff (expOffPrefix P_fin P_0.n 0) from rfl)
  sep_apply (show Assn.free pFinRot (2 * P_fin.m) =
      Assn.list pFinRot (targets 0 (fun v => P_fin.rot.getD v [])) *
      Assn.free (pFinRot + start (fun v => P_fin.rot.getD v []) 0)
        (2 * P_fin.m - start (fun v => P_fin.rot.getD v []) 0) by
    simp [targets, start])
  sep_step -- pos := 0
  sep_for fun u =>
    ⟨[p0Off, p0Rot, P_0.n, bO, bL, lO, lL, aO, aL, P_0.m + ds.length, pFinOff, pFinRot,
      start (fun v => P_fin.rot.getD v []) u, u, 0, 0, 0, 0],
      u ≤ P_0.n,
      75 * (P_0.n - u) + 220 * (2 * P_0.m - start (fun v => P_0.rot.getD v []) u) +
        65 * (2 * P_fin.m - start (fun v => P_fin.rot.getD v []) u) + 30,
      [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
       Assn.adj bO bL (2 * P_0.m) (adjOf (parBeforePairs P_0.m ds ds.length)),
       Assn.adj lO lL (2 * P_0.m) (adjOf (loopAfterPairs ls ls.length)),
       Assn.adj aO aL (2 * P_0.m) (adjOf (parAfterPairs P_0.m ds ds.length)),
       Assn.list pFinOff (expOffPrefix P_fin P_0.n u),
       Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v [])),
       Assn.free (pFinRot + start (fun v => P_fin.rot.getD v []) u)
         (2 * P_fin.m - start (fun v => P_fin.rot.getD v []) u)]⟩
  · have hO0 : (posRotOffsets P_0)[u]'(by wr_omega) = start (fun v => P_0.rot.getD v []) u := by
      rw [← List.getD_eq_getElem _ 0]; exact offsets_getD _ (by wr_omega)
    have hO1 : (posRotOffsets P_0)[u + 1]'(by wr_omega) =
        start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length := by
      rw [← List.getD_eq_getElem _ 0, show (posRotOffsets P_0).getD (u + 1) 0 =
        start (fun v => P_0.rot.getD v []) (u + 1) from offsets_getD _ (by wr_omega), start_succ]
    have hmono0 : start (fun v => P_0.rot.getD v []) (u + 1) ≤ 2 * P_0.m := by
      rw [← hstart0]; exact start_mono _ (by wr_omega)
    have hsucc0 : start (fun v => P_0.rot.getD v []) (u + 1) =
        start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length := start_succ _ u
    have hmonoF : start (fun v => P_fin.rot.getD v []) (u + 1) ≤ 2 * P_fin.m := by
      rw [← hstartF, hPn_fin]; exact start_mono _ (by wr_omega)
    have hsuccF : start (fun v => P_fin.rot.getD v []) (u + 1) =
        start (fun v => P_fin.rot.getD v []) u + (P_fin.rot.getD u []).length := start_succ _ u
    have hoff_len := length_expOffPrefix P_fin P_0.n u
    let expTake : ℕ → List ℕ := fun t =>
      ((P_0.rot.getD u []).take t).flatMap (dartExpList P_0.m ds ls)
    have hexpTake_le : ∀ t ≤ (P_0.rot.getD u []).length,
        (expTake t).length ≤ (P_fin.rot.getD u []).length := fun t _ => by
      dsimp only [expTake]; rw [hrot_fin u hhi]
      exact ((List.take_sublist t _).flatMap _).length_le
    sep_step -- mem[pFinOff + u] := pos
    sep_step; rw [hO0] at hs0; subst hs0
    sep_step; rw [hO1] at hs1; subst hs1
    sep_apply (show Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v [])) =
        Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v []) ++
          expTake (start (fun v => P_0.rot.getD v []) u - start (fun v => P_0.rot.getD v []) u)) by
      simp [expTake])
    sep_apply (show Assn.free (pFinRot + start (fun v => P_fin.rot.getD v []) u)
          (2 * P_fin.m - start (fun v => P_fin.rot.getD v []) u) =
        Assn.free (pFinRot + (start (fun v => P_fin.rot.getD v []) u +
          (expTake (start (fun v => P_0.rot.getD v []) u - start (fun v => P_0.rot.getD v []) u)).length))
          (2 * P_fin.m - (start (fun v => P_fin.rot.getD v []) u +
            (expTake (start (fun v => P_0.rot.getD v []) u - start (fun v => P_0.rot.getD v []) u)).length)) by
      simp [expTake])
    sep_for fun k =>
      ⟨[p0Off, p0Rot, P_0.n, bO, bL, lO, lL, aO, aL, P_0.m + ds.length, pFinOff, pFinRot,
        start (fun v => P_fin.rot.getD v []) u +
          (expTake (k - start (fun v => P_0.rot.getD v []) u)).length,
        u, start (fun v => P_0.rot.getD v []) u,
        start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length, k, 0],
        start (fun v => P_0.rot.getD v []) u ≤ k ∧
          k ≤ start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length,
        75 * (P_0.n - (u + 1)) +
          220 * (2 * P_0.m - (start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length)) +
          210 * (start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length - k) +
          65 * (2 * P_fin.m - (start (fun v => P_fin.rot.getD v []) u +
            (expTake (k - start (fun v => P_0.rot.getD v []) u)).length)) + 45,
        [Assn.list p0Off (posRotOffsets P_0), Assn.list p0Rot P_0.rot.flatten,
         Assn.adj bO bL (2 * P_0.m) (adjOf (parBeforePairs P_0.m ds ds.length)),
         Assn.adj lO lL (2 * P_0.m) (adjOf (loopAfterPairs ls ls.length)),
         Assn.adj aO aL (2 * P_0.m) (adjOf (parAfterPairs P_0.m ds ds.length)),
         Assn.list pFinOff ((expOffPrefix P_fin P_0.n u).set u (start (fun v => P_fin.rot.getD v []) u)),
         Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v []) ++
           expTake (k - start (fun v => P_0.rot.getD v []) u)),
         Assn.free (pFinRot + (start (fun v => P_fin.rot.getD v []) u +
           (expTake (k - start (fun v => P_0.rot.getD v []) u)).length))
           (2 * P_fin.m - (start (fun v => P_fin.rot.getD v []) u +
             (expTake (k - start (fun v => P_0.rot.getD v []) u)).length))]⟩
    · wr_set j := k - start (fun v => P_0.rot.getD v []) u
      have hj_lt : j < (P_0.rot.getD u []).length := by wr_omega
      have hd_get : P_0.rot.flatten[k]'(by wr_omega) = (P_0.rot.getD u [])[j]'hj_lt := by
        have h1 : P_0.rot.flatten.getD k 0 = (P_0.rot.getD u []).getD j 0 := by
          rw [hflat0, show k = start (fun v => P_0.rot.getD v []) u + j by wr_omega]
          exact targets_getD hhi hj_lt
        rw [← List.getD_eq_getElem _ 0, h1, List.getD_eq_getElem _ _ hj_lt]
      wr_set d := (P_0.rot.getD u [])[j]'hj_lt
      have hd_lt : d < 2 * P_0.m := (hP0.rot_mem u hhi d (List.getElem_mem hj_lt)).1
      have hstep_exp : expTake (j + 1) = expTake j ++ dartExpList P_0.m ds ls d := by
        dsimp only [expTake]
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some,
          List.flatMap_append, List.flatMap_singleton]
      have hlen_next_le : (expTake j).length + (dartExpList P_0.m ds ls d).length ≤
          (P_fin.rot.getD u []).length := by
        have := hexpTake_le (j + 1) (by wr_omega)
        rwa [hstep_exp, List.length_append] at this
      have hpos_cur : (targets u (fun v => P_fin.rot.getD v []) ++ expTake j).length =
          start (fun v => P_fin.rot.getD v []) u + (expTake j).length := by
        rw [List.length_append, length_targets]
      sep_step -- d
      simp only [hd_get] at *
      wr_set posCur := start (fun v => P_fin.rot.getD v []) u + (expTake j).length
      have hsplit_free :
          Assn.free (pFinRot + posCur) (2 * P_fin.m - posCur) =
          Assn.free (pFinRot + posCur) (dartExpList P_0.m ds ls d).length *
          Assn.free (pFinRot + (posCur + (dartExpList P_0.m ds ls d).length))
            (2 * P_fin.m - (posCur + (dartExpList P_0.m ds ls d).length)) := by
        have h1 := free_split_add2 (pFinRot + posCur) (dartExpList P_0.m ds ls d).length
          (2 * P_fin.m - (posCur + (dartExpList P_0.m ds ls d).length))
        rw [show 2 * P_fin.m - posCur = (dartExpList P_0.m ds ls d).length +
          (2 * P_fin.m - (posCur + (dartExpList P_0.m ds ls d).length)) by wr_omega,
          h1, show pFinRot + posCur + (dartExpList P_0.m ds ls d).length =
            pFinRot + (posCur + (dartExpList P_0.m ds ls d).length) by wr_omega]
      sep_apply hsplit_free
      sep_step from (P_0.m, ds, ls, d, posCur) -- expDartP
      have hcat_rot :
          Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v []) ++ expTake j) *
          Assn.list (pFinRot + posCur) (dartExpList P_0.m ds ls d) =
          Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v []) ++ expTake (j + 1)) := by
        rw [show posCur = (targets u (fun v => P_fin.rot.getD v []) ++ expTake j).length from hpos_cur.symm,
          ← Assn.list_append, List.append_assoc, ← hstep_exp]
      sep_apply hcat_rot
      have hj1 : k + 1 - start (fun v => P_0.rot.getD v []) u = j + 1 := by wr_omega
      have hlen_j1 : (expTake (j + 1)).length = (expTake j).length + (dartExpList P_0.m ds ls d).length := by
        rw [hstep_exp, List.length_append]
      have hcat_rot' :
          Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v []) ++ expTake (j + 1)) =
          Assn.list pFinRot (targets u (fun v => P_fin.rot.getD v []) ++
            expTake (k + 1 - start (fun v => P_0.rot.getD v []) u)) := by rw [hj1]
      have hfree_next :
          Assn.free (pFinRot + (posCur + (dartExpList P_0.m ds ls d).length))
            (2 * P_fin.m - (posCur + (dartExpList P_0.m ds ls d).length)) =
          Assn.free (pFinRot + (start (fun v => P_fin.rot.getD v []) u +
            (expTake (k + 1 - start (fun v => P_0.rot.getD v []) u)).length))
            (2 * P_fin.m - (start (fun v => P_fin.rot.getD v []) u +
              (expTake (k + 1 - start (fun v => P_0.rot.getD v []) u)).length)) := by
        rw [hj1, hlen_j1]; dsimp only [posCur]; rw [Nat.add_assoc]
      sep_apply hcat_rot'
      sep_apply hfree_next
      subst hpos
      sep_step -- d := 0
      · rw [hj1, hlen_j1]; push_cast; wr_omega
      · rw [hj1, hlen_j1]; dsimp only [posCur]; wr_omega
    · have hsub : start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length -
          start (fun v => P_0.rot.getD v []) u = (P_0.rot.getD u []).length := by wr_omega
      have hfull_exp : expTake (P_0.rot.getD u []).length = P_fin.rot.getD u [] := by
        dsimp only [expTake]; rw [List.take_length]; exact (hrot_fin u hhi).symm
      have hpos_fin : start (fun v => P_fin.rot.getD v []) u +
          (expTake (start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length -
            start (fun v => P_0.rot.getD v []) u)).length =
          start (fun v => P_fin.rot.getD v []) (u + 1) := by
        rw [hsub, hfull_exp, hsuccF]
      have htarg_fin : targets u (fun v => P_fin.rot.getD v []) ++
          expTake (start (fun v => P_0.rot.getD v []) u + (P_0.rot.getD u []).length -
            start (fun v => P_0.rot.getD v []) u) =
          targets (u + 1) (fun v => P_fin.rot.getD v []) := by
        rw [hsub, hfull_exp, ← targets_succ]
      sep_run
    · simp [expTake]
  · have hoff_len := length_expOffPrefix P_fin P_0.n P_0.n
    have hstartF_eq : start (fun v => P_fin.rot.getD v []) P_0.n = 2 * P_fin.m := by
      rw [← hPn_fin]; exact hstartF
    have hflatF_eq : targets P_0.n (fun v => P_fin.rot.getD v []) = P_fin.rot.flatten := by
      rw [← hPn_fin]; exact hflatF.symm
    sep_step -- mem[pFinOff + nB] := pos
    sep_apply (congrArg (Assn.list pFinOff) (expOffPrefix_full_set P_fin hPn_fin))
    sep_apply (congrArg (Assn.list pFinRot) hflatF_eq)
    sep_apply (show Assn.free (pFinRot + start (fun v => P_fin.rot.getD v []) P_0.n)
        (2 * P_fin.m - start (fun v => P_fin.rot.getD v []) P_0.n) = 1 by
      rw [hstartF_eq, Nat.sub_self]; simp [Assn.free])
    sep_step -- return pos

/-! ## Section 5: `emitPosRotNodeMap` (reused for both `Disk` and `Cylinder`) -/

/-- Helper 1 for `emitPosRotNodeMap`: fill `t0` at `p0` and `t2` at `p2` for all `z < 4 * mFin`. -/
wram_def emitPosRotT0T2 (mFin, p0, p2) {
  fLen := mFin + mFin + mFin + mFin
  for z in 0 .. fLen {
    d := z / 2
    ns := 1 - z % 2
    if d % 2 == 0 { tw := d + 1 } else { tw := d - 1 }
    mem[p0 + z] := tw + tw + ns
    mem[p2 + z] := d + d + ns
    d := 0; ns := 0; tw := 0
  }
  return 0
}

def emitPosRotT0T2Spec (w : ℕ) : Spec PosRot where
  pre := fun P args => ⨆ (p0 : ℕ) (p2 : ℕ),
    ⌜args = [P.m, p0, p2] ∧ p0 + 4 * P.m < 2 ^ w ∧ p2 + 4 * P.m < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.free p0 (4 * P.m) * Assn.free p2 (4 * P.m)
  post := fun P args v => ⨆ (p0 : ℕ) (p2 : ℕ),
    let L0 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t0 x : ℕ)
    let L2 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t2 x : ℕ)
    ⌜args = [P.m, p0, p2] ∧ v = 0⌝ * Assn.list p0 L0 * Assn.list p2 L2

theorem emitPosRotT0T2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitPosRotT0T2) :
    Meets w p f ((emitPosRotT0T2Spec w).withCost fun P _ => 280 * P.m + 40) := by
  sep_enter P with hp0 hp2 hw4
  let L0 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t0 x : ℕ)
  let L2 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t2 x : ℕ)
  have hL0 : L0.length = 4 * P.m := by simp [L0, PosRot.toMap]
  have hL2 : L2.length = 4 * P.m := by simp [L2, PosRot.toMap]
  have hget0 : ∀ z (hz : z < 4 * P.m), L0[z]'(by rw [hL0]; exact hz) = 2 * twin (z / 2) + (1 - z % 2) := by
    intro z hz; dsimp only [L0]; rw [List.getElem_ofFn]; rfl
  have hget2 : ∀ z (hz : z < 4 * P.m), L2[z]'(by rw [hL2]; exact hz) = 2 * (z / 2) + (1 - z % 2) := by
    intro z hz; dsimp only [L2]; rw [List.getElem_ofFn]; rfl
  generalize hA0 : L0 = A0 at hL0 hget0
  generalize hA2 : L2 = A2 at hL2 hget2
  sep_apply (show Assn.free p0 (4 * P.m) = Assn.list p0 (Wram.padList (4 * P.m) (A0.take 0)) by
    simp [Assn.free, Wram.padList])
  sep_apply (show Assn.free p2 (4 * P.m) = Assn.list p2 (Wram.padList (4 * P.m) (A2.take 0)) by
    simp [Assn.free, Wram.padList])
  sep_step -- fLen
  sep_for fun z =>
    ⟨[P.m, p0, p2, 4 * P.m, z, 0, 0, 0], z ≤ 4 * P.m, 55 * (4 * P.m - z) + 15,
      [Assn.list p0 (Wram.padList (4 * P.m) (A0.take z)),
       Assn.list p2 (Wram.padList (4 * P.m) (A2.take z))]⟩
  · have hzF : z < 4 * P.m := by wr_omega
    have htw_lt : twin (z / 2) < 2 * P.m := twin_lt (by wr_omega)
    have hpad0 : (Wram.padList (4 * P.m) (A0.take z)).length = 4 * P.m := Wram.length_padList (by simp [hL0])
    have hpad2 : (Wram.padList (4 * P.m) (A2.take z)).length = 4 * P.m := Wram.length_padList (by simp [hL2])
    have hset_L : ∀ (Xs : List ℕ) (hX : Xs.length = 4 * P.m) (v : ℕ), v = Xs[z]'(by wr_omega) →
        (Wram.padList (4 * P.m) (Xs.take z)).set z v = Wram.padList (4 * P.m) (Xs.take (z + 1)) := by
      intro Xs hX v hv
      have hs := padList_set_one' (cap := 4 * P.m) (xs := Xs.take z) (by simp [hX]; wr_omega) v
      rw [show (Xs.take z).length = z by simp [hX]; wr_omega] at hs
      rw [hs, hv, List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
    sep_step; sep_step; subst hns
    sep_step -- if d % 2 == 0
    · have htw_eq : z / 2 + 1 = twin (z / 2) := by unfold twin; rw [ite_pos' hcond]
      sep_step; rw [htw_eq] at htw; subst htw
      sep_run
      · exact hset_L A0 hL0 _ (by rw [hget0 z hzF]; wr_omega)
      · exact hset_L A2 hL2 _ (by rw [hget2 z hzF]; wr_omega)
    · have htw_eq : z / 2 - 1 = twin (z / 2) := by unfold twin; rw [ite_neg' hcond]
      sep_step; rw [htw_eq] at htw; subst htw
      sep_run
      · exact hset_L A0 hL0 _ (by rw [hget0 z hzF]; wr_omega)
      · exact hset_L A2 hL2 _ (by rw [hget2 z hzF]; wr_omega)
  · have hfl : fLen = 4 * P.m := by wr_omega
    have hd0 : Wram.padList (4 * P.m) (A0.take fLen) = A0 := by
      rw [hfl, ← hL0, List.take_length, Wram.padList, Nat.sub_self]; simp
    have hd2 : Wram.padList (4 * P.m) (A2.take fLen) = A2 := by
      rw [hfl, ← hL2, List.take_length, Wram.padList, Nat.sub_self]; simp
    sep_apply (congrArg (Assn.list p0) (hd0.trans hA0.symm))
    sep_apply (congrArg (Assn.list p2) (hd2.trans hA2.symm))
    sep_step

/-- Helper 2 for `emitPosRotNodeMap`: fill `t1` at `p1` from `pNext` and `pPrev`. -/
wram_def emitPosRotT1 (pNext, pPrev, mFin, p1) {
  fLen := mFin + mFin + mFin + mFin
  for z in 0 .. fLen {
    d := z / 2
    s := z % 2
    if s == 0 {
      d1 := mem[pPrev + d]
      mem[p1 + z] := d1 + d1 + 1
      d := 0; s := 0; d1 := 0
    } else {
      d1 := mem[pNext + d]
      mem[p1 + z] := d1 + d1
      d := 0; s := 0; d1 := 0
    }
  }
  return 0
}

def emitPosRotT1Spec (w : ℕ) : Spec PosRot where
  pre := fun P args => ⨆ (pNext : ℕ) (pPrev : ℕ) (p1 : ℕ),
    ⌜args = [pNext, pPrev, P.m, p1] ∧ P.IsValid ∧
      pNext + 2 * P.m < 2 ^ w ∧ pPrev + 2 * P.m < 2 ^ w ∧ p1 + 4 * P.m < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pNext (posRotNextList P) * Assn.list pPrev (posRotPrevList P) * Assn.free p1 (4 * P.m)
  post := fun P args v => ⨆ (pNext : ℕ) (pPrev : ℕ) (p1 : ℕ),
    let L1 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t1 x : ℕ)
    ⌜args = [pNext, pPrev, P.m, p1] ∧ v = 0⌝ *
    Assn.list pNext (posRotNextList P) * Assn.list pPrev (posRotPrevList P) * Assn.list p1 L1

theorem emitPosRotT1_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitPosRotT1) :
    Meets w p f ((emitPosRotT1Spec w).withCost fun P _ => 280 * P.m + 40) := by
  sep_enter P with hP hpN hpP hp1 hw4
  let L1 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t1 x : ℕ)
  have hL1 : L1.length = 4 * P.m := by simp [L1, PosRot.toMap]
  have hln : (posRotNextList P).length = 2 * P.m := by simp [posRotNextList]
  have hlp : (posRotPrevList P).length = 2 * P.m := by simp [posRotPrevList]
  have hget1_e : ∀ z (hz : z < 4 * P.m), z % 2 = 0 →
      L1[z]'(by rw [hL1]; exact hz) = 2 * P.prevDart (z / 2) + 1 := by
    intro z hz hze
    have hpr := P.prevDart_lt hP (by wr_omega : z / 2 < 2 * P.m)
    dsimp only [L1]; rw [List.getElem_ofFn]; change (P.toMap.t1 ⟨z, hz⟩).1 = _
    simp only [PosRot.toMap, hze, ↓reduceIte, hpr, ↓reduceDIte]
  have hget1_o : ∀ z (hz : z < 4 * P.m), z % 2 ≠ 0 →
      L1[z]'(by rw [hL1]; exact hz) = 2 * P.nextDart (z / 2) := by
    intro z hz hzo
    have hnx := P.nextDart_lt hP (by wr_omega : z / 2 < 2 * P.m)
    dsimp only [L1]; rw [List.getElem_ofFn]; change (P.toMap.t1 ⟨z, hz⟩).1 = _
    simp only [PosRot.toMap, hzo, ↓reduceIte, hnx, ↓reduceDIte]; wr_omega
  generalize hA1 : L1 = A1 at hL1 hget1_e hget1_o
  sep_apply (show Assn.free p1 (4 * P.m) = Assn.list p1 (Wram.padList (4 * P.m) (A1.take 0)) by
    simp [Assn.free, Wram.padList])
  sep_step -- fLen
  sep_for fun z =>
    ⟨[pNext, pPrev, P.m, p1, 4 * P.m, z, 0, 0, 0], z ≤ 4 * P.m, 55 * (4 * P.m - z) + 15,
      [Assn.list pNext (posRotNextList P), Assn.list pPrev (posRotPrevList P),
       Assn.list p1 (Wram.padList (4 * P.m) (A1.take z))]⟩
  · have hzF : z < 4 * P.m := by wr_omega
    have hd_lt : z / 2 < 2 * P.m := by wr_omega
    have hpad1 : (Wram.padList (4 * P.m) (A1.take z)).length = 4 * P.m := Wram.length_padList (by simp [hL1])
    have hset_L : ∀ v : ℕ, v = A1[z]'(by wr_omega) →
        (Wram.padList (4 * P.m) (A1.take z)).set z v = Wram.padList (4 * P.m) (A1.take (z + 1)) := by
      intro v hv
      have hs := padList_set_one' (cap := 4 * P.m) (xs := A1.take z) (by simp [hL1]; wr_omega) v
      rw [show (A1.take z).length = z by simp [hL1]; wr_omega] at hs
      rw [hs, hv, List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
    sep_step; sep_step
    sep_step -- if s == 0
    · sep_step; rw [posRotPrevList_getElem hd_lt] at hd1; subst hd1
      have hpr := P.prevDart_lt hP hd_lt
      sep_run
      exact hset_L _ (by rw [hget1_e z hzF hcond]; wr_omega)
    · sep_step; rw [posRotNextList_getElem hd_lt] at hd1; subst hd1
      have hnx := P.nextDart_lt hP hd_lt
      sep_run
      exact hset_L _ (by rw [hget1_o z hzF hcond]; wr_omega)
  · have hfl : fLen = 4 * P.m := by wr_omega
    have hd1 : Wram.padList (4 * P.m) (A1.take fLen) = A1 := by
      rw [hfl, ← hL1, List.take_length, Wram.padList, Nat.sub_self]; simp
    sep_apply (congrArg (Assn.list p1) (hd1.trans hA1.symm))
    sep_step

/-- Helper 3 for `emitPosRotNodeMap`: fill the `4 * mFin` label words at `pL`. -/
wram_def emitPosRotLab (pOrig, origV, mFin, pL) {
  fLen := mFin + mFin + mFin + mFin
  for z in 0 .. fLen {
    u := mem[pOrig + z / 2]
    mem[pL + z] := mem[origV + u] + 1
    u := 0
  }
  return 0
}

def emitPosRotLabSpec (w : ℕ) : Spec (PosRot × List ℕ) where
  pre := fun (P, origV) args => ⨆ (pOrig : ℕ) (ovPtr : ℕ) (pL : ℕ),
    ⌜args = [pOrig, ovPtr, P.m, pL] ∧ P.IsValid ∧ P.n = origV.length ∧
      (∀ v ∈ origV, v + 1 < 2 ^ w) ∧
      pOrig + 2 * P.m < 2 ^ w ∧ ovPtr + origV.length < 2 ^ w ∧ pL + 4 * P.m < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pOrig (posRotOrigList P) * Assn.list ovPtr origV * Assn.free pL (4 * P.m)
  post := fun (P, origV) args v => ⨆ (pOrig : ℕ) (ovPtr : ℕ) (pL : ℕ),
    let nm := P.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)
    let LL := List.ofFn fun x : Fin nm.toMap.F => labCode (nm.lab x)
    ⌜args = [pOrig, ovPtr, P.m, pL] ∧ v = 0⌝ *
    Assn.list pOrig (posRotOrigList P) * Assn.list ovPtr origV * Assn.list pL LL

theorem emitPosRotLab_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some emitPosRotLab) :
    Meets w p f ((emitPosRotLabSpec w).withCost fun x _ => 220 * x.1.m + 40) := by
  sep_enter ⟨P, origV⟩ with hP hPn hovW hpO hovP hpL hw4
  let nm := P.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)
  let LL := List.ofFn fun x : Fin nm.toMap.F => labCode (nm.lab x)
  have hLL : LL.length = 4 * P.m := by simp [LL, nm, PosRot.toNodeMap, PosRot.toMap]
  have hlo : (posRotOrigList P).length = 2 * P.m := by simp [posRotOrigList]
  have hgetL : ∀ z (hz : z < 4 * P.m),
      let hu_lt : P.origin (z / 2) < origV.length := by rw [← hPn]; exact P.origin_lt hP (by wr_omega)
      LL[z]'(by rw [hLL]; exact hz) = origV[P.origin (z / 2)]'hu_lt + 1 := by
    intro z hz hu_lt
    dsimp only [LL]; rw [List.getElem_ofFn]
    change labCode (if P.origin (z / 2) < origV.length then some (origV.getD (P.origin (z / 2)) 0) else none) = _
    rw [ite_pos' hu_lt, labCode, List.getD_eq_getElem _ _ hu_lt]
  generalize hAL : LL = AL at hLL hgetL
  sep_apply (show Assn.free pL (4 * P.m) = Assn.list pL (Wram.padList (4 * P.m) (AL.take 0)) by
    simp [Assn.free, Wram.padList])
  sep_step -- fLen
  sep_for fun z =>
    ⟨[pOrig, ovPtr, P.m, pL, 4 * P.m, z, 0], z ≤ 4 * P.m, 40 * (4 * P.m - z) + 15,
      [Assn.list pOrig (posRotOrigList P), Assn.list ovPtr origV,
       Assn.list pL (Wram.padList (4 * P.m) (AL.take z))]⟩
  · have hzF : z < 4 * P.m := by wr_omega
    have hd_lt : z / 2 < 2 * P.m := by wr_omega
    have hu_lt : P.origin (z / 2) < origV.length := by rw [← hPn]; exact P.origin_lt hP hd_lt
    have hv_w : origV[P.origin (z / 2)]'hu_lt + 1 < 2 ^ w := hovW _ (List.getElem_mem hu_lt)
    have hpadL : (Wram.padList (4 * P.m) (AL.take z)).length = 4 * P.m := Wram.length_padList (by simp [hLL])
    sep_step; rw [posRotOrigList_getElem hd_lt] at hu; subst hu
    sep_run
    have hs := padList_set_one' (cap := 4 * P.m) (xs := AL.take z) (by simp [hLL]; wr_omega)
      (origV[P.origin (z / 2)]'hu_lt + 1)
    rw [show (AL.take z).length = z by simp [hLL]; wr_omega] at hs
    rw [hs, ← hgetL z hzF, List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some]
  · have hfl : fLen = 4 * P.m := by wr_omega
    have hdL : Wram.padList (4 * P.m) (AL.take fLen) = AL := by
      rw [hfl, ← hLL, List.take_length, Wram.padList, Nat.sub_self]; simp
    sep_apply (congrArg (Assn.list pL) (hdL.trans hAL.symm))
    sep_step

/-- Emit `(P.toNodeMap vlab).encode` (`1 + 16 * mFin` words) at `outPtr`, returning `outPtr + 1 + 16 * mFin`. -/
wram_def emitPosRotNodeMap (t02P t1P labP : ℕ) (pNext, pPrev, pOrig, origV, mFin, outPtr) {
  fLen := mFin + mFin + mFin + mFin
  mem[outPtr] := fLen
  p0 := outPtr + 1
  p1 := p0 + fLen
  p2 := p1 + fLen
  pL := p2 + fLen
  x := t02P(mFin, p0, p2)
  x := t1P(pNext, pPrev, mFin, p1)
  x := labP(pOrig, origV, mFin, pL)
  return pL + fLen
}

def emitPosRotNodeMapSpec (w : ℕ) : Spec (PosRot × List ℕ) where
  pre := fun (P, origV) args =>
    ⨆ (pNext : ℕ) (pPrev : ℕ) (pOrig : ℕ) (ovPtr : ℕ) (outPtr : ℕ),
    ⌜args = [pNext, pPrev, pOrig, ovPtr, P.m, outPtr] ∧
      P.IsValid ∧ P.n = origV.length ∧
      (∀ v ∈ origV, v + 1 < 2 ^ w) ∧
      pNext + 2 * P.m < 2 ^ w ∧ pPrev + 2 * P.m < 2 ^ w ∧ pOrig + 2 * P.m < 2 ^ w ∧
      ovPtr + origV.length < 2 ^ w ∧ outPtr + 1 + 16 * P.m < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list pNext (posRotNextList P) * Assn.list pPrev (posRotPrevList P) *
    Assn.list pOrig (posRotOrigList P) * Assn.list ovPtr origV *
    Assn.free outPtr (1 + 16 * P.m)
  post := fun (P, origV) args v =>
    ⨆ (pNext : ℕ) (pPrev : ℕ) (pOrig : ℕ) (ovPtr : ℕ) (outPtr : ℕ),
    let nm := P.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)
    ⌜args = [pNext, pPrev, pOrig, ovPtr, P.m, outPtr] ∧
      v = outPtr + nm.encode.length ∧ nm.encode.length = 1 + 16 * P.m⌝ *
    Assn.list pNext (posRotNextList P) * Assn.list pPrev (posRotPrevList P) *
    Assn.list pOrig (posRotOrigList P) * Assn.list ovPtr origV *
    Assn.list outPtr nm.encode

theorem posRot_toNodeMap_encode_length (P : PosRot) (vlab : ℕ → Option ℕ) :
    (P.toNodeMap vlab).encode.length = 1 + 16 * P.m := by
  simp [NodeMap.encode, Map.encode, PosRot.toNodeMap, PosRot.toMap]
  wr_omega

theorem emitPosRotNodeMap_meets {w : ℕ} {p : Program} {f t02P t1P labP : ℕ}
    (hproc : p.procs[f]? = some (emitPosRotNodeMap t02P t1P labP))
    (ht02 : Meets w p t02P ((emitPosRotT0T2Spec w).withCost fun P _ => 280 * P.m + 40))
    (ht1 : Meets w p t1P ((emitPosRotT1Spec w).withCost fun P _ => 280 * P.m + 40))
    (hlab : Meets w p labP ((emitPosRotLabSpec w).withCost fun x _ => 220 * x.1.m + 40)) :
    Meets w p f ((emitPosRotNodeMapSpec w).withCost fun x _ => 850 * x.1.m + 200) := by
  sep_enter ⟨P, origV⟩ with hP hPn hovW hpN hpP hpO hovP hout hw4
  have hsplit :
      Assn.free outPtr (1 + 16 * P.m) =
      (outPtr ↦ 0) *
      Assn.free (outPtr + 1) (4 * P.m) *
      Assn.free (outPtr + 1 + 4 * P.m) (4 * P.m) *
      Assn.free (outPtr + 1 + 8 * P.m) (4 * P.m) *
      Assn.free (outPtr + 1 + 12 * P.m) (4 * P.m) := by
    have h0 : Assn.free outPtr (1 + 16 * P.m) = (outPtr ↦ 0) * Assn.free (outPtr + 1) (16 * P.m) := by
      rw [free_split_add2]; change (Assn.list outPtr [0]) * _ = _
      simp [Assn.list_cons, Assn.list_nil]
    have h1 : Assn.free (outPtr + 1) (16 * P.m) =
        Assn.free (outPtr + 1) (4 * P.m) * Assn.free (outPtr + 1 + 4 * P.m) (12 * P.m) := by
      rw [show 16 * P.m = 4 * P.m + 12 * P.m by wr_omega, free_split_add2]
    have h2 : Assn.free (outPtr + 1 + 4 * P.m) (12 * P.m) =
        Assn.free (outPtr + 1 + 4 * P.m) (4 * P.m) * Assn.free (outPtr + 1 + 8 * P.m) (8 * P.m) := by
      rw [show 12 * P.m = 4 * P.m + 8 * P.m by wr_omega, free_split_add2,
        show outPtr + 1 + 4 * P.m + 4 * P.m = outPtr + 1 + 8 * P.m by wr_omega]
    have h3 : Assn.free (outPtr + 1 + 8 * P.m) (8 * P.m) =
        Assn.free (outPtr + 1 + 8 * P.m) (4 * P.m) * Assn.free (outPtr + 1 + 12 * P.m) (4 * P.m) := by
      have ha : Assn.free (outPtr + 1 + 8 * P.m) (8 * P.m) =
          Assn.free (outPtr + 1 + 8 * P.m) (4 * P.m + 4 * P.m) := by congr 1; wr_omega
      rw [ha, free_split_add2, show outPtr + 1 + 8 * P.m + 4 * P.m = outPtr + 1 + 12 * P.m by wr_omega]
    rw [h0, h1, h2, h3]; ac_rfl
  sep_apply hsplit
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step -- fLen..pL
  sep_step from P -- t02P
  sep_step from P -- t1P
  sep_step from (P, origV) -- labP
  wr_set nm := P.toNodeMap (fun u => if u < origV.length then some (origV.getD u 0) else none)
  let L0 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t0 x : ℕ)
  let L1 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t1 x : ℕ)
  let L2 := List.ofFn fun x : Fin P.toMap.F => (P.toMap.t2 x : ℕ)
  let LL := List.ofFn fun x : Fin nm.toMap.F => labCode (nm.lab x)
  have hL0 : L0.length = 4 * P.m := by simp [L0, PosRot.toMap]
  have hL1 : L1.length = 4 * P.m := by simp [L1, PosRot.toMap]
  have hL2 : L2.length = 4 * P.m := by simp [L2, PosRot.toMap]
  have hmerge_nm :
      (outPtr ↦ 4 * P.m) *
      Assn.list (outPtr + 1) L0 *
      Assn.list (outPtr + 1 + 4 * P.m) L1 *
      Assn.list (outPtr + 1 + 8 * P.m) L2 *
      Assn.list (outPtr + 1 + 12 * P.m) LL =
      Assn.list outPtr nm.encode := by
    have hnm_enc : nm.encode = (4 * P.m) :: (L0 ++ L1 ++ L2 ++ LL) := by
      simp [NodeMap.encode, Map.encode, L0, L1, L2, LL, nm, PosRot.toNodeMap, PosRot.toMap,
        List.append_assoc]
    rw [hnm_enc, Assn.list_cons, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, hL0, hL1, hL2]
    rw [show outPtr + 1 + (4 * P.m + 4 * P.m) = outPtr + 1 + 8 * P.m by wr_omega,
      show outPtr + 1 + (4 * P.m + 4 * P.m + 4 * P.m) = outPtr + 1 + 12 * P.m by wr_omega]
    ac_rfl
  have hlen_nm := posRot_toNodeMap_encode_length P
    (fun u => if u < origV.length then some (origV.getD u 0) else none)
  sep_apply hmerge_nm
  sep_step -- return pL + fLen

end MinorDecomp
