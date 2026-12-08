/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePiece
public import MinorDecomp.Nest.BandAlgoGlueStrip
public import MinorDecomp.Nest.BandAlgoCropMain
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Glue Procedures for Chord Pieces

Reusable Word-RAM building blocks for `lcBuildChordPieces`:

1. Pure path/slice helpers (`lcGlueFlagVal`, `lcChordPathDet`, `glue_list_patch_prefix`,
   `glue_list_patch_zero`, and subpath/arc length lemmas).
2. `lcWalkFace` / `lcWalkFace_meets`: walk `steps` iterations of `M.faceStep` (`t1 ∘ t0`) from `f`
   in `O(steps + 1)` (used for `fa = rf.M_A.faceStep^[Ω_g.idxOf x1] hole_out`).
3. `lcGlueFlag` / `lcGlueFlag_meets`: compute `lcFindFaceRot M f len target` and return the
   rotated flag (optionally followed by `M.t1` when `useT1 = 1`) in one `O(len + 1)` pass
   (computes `g0, g1, g2, g3` of `letterCrossSphereDet`).
-/

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std Nest

/-! ## 1. Pure Helpers -/

public section

/-- Target flag of `lcGlueFlag`: rotate `f` along `M.faceStep` by `lcFindFaceRot M f len target`,
and apply `M.t1` when `useT1 = 1`. -/
@[expose] def lcGlueFlagVal (M : NodeMap) (f : Fin M.F) (len target useT1 : ℕ) : ℕ :=
  let z := M.faceStep^[lcFindFaceRot M f len target] f
  if useT1 = 1 then (M.t1 z).1 else z.1

/-- Joined chord path `((r1.subpath a1 f1).reverse.append arc.reverse).append (r2.subpath a2 f2)`
matching `pathW1` and `pathW2` of `letterCrossSphereDet`. -/
@[expose] def lcChordPathDet (r1 : Path) (a1 f1 : ℕ) (arc : Path) (r2 : Path) (a2 f2 : ℕ) : Path :=
  ((r1.subpath a1 f1).reverse.append arc.reverse).append (r2.subpath a2 f2)

theorem lcSubpath_verts_eq_slice {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < P.verts.length) :
    (P.subpath lo hi).verts = (P.verts.drop lo).take (hi - lo + 1) := by
  apply List.ext_getElem
  · simp [Path.subpath]; wr_omega
  · intro i h1 h2
    simp only [Path.subpath, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    exact List.getD_eq_getElem _ _ (by simp [Path.subpath] at h1; wr_omega)

theorem lcSubpath_edges_eq_slice {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi ≤ P.edges.length) :
    (P.subpath lo hi).edges = (P.edges.drop lo).take (hi - lo) := by
  apply List.ext_getElem
  · simp [Path.subpath]; wr_omega
  · intro i h1 h2
    simp only [Path.subpath, List.getElem_map, List.getElem_range, List.getElem_take,
      List.getElem_drop]
    exact List.getD_eq_getElem _ _ (by simp [Path.subpath] at h1; wr_omega)

theorem lcSubpath_verts_tail_eq_slice {P : Path} {lo hi : ℕ} (hlo : lo ≤ hi)
    (hhi : hi < P.verts.length) :
    (P.subpath lo hi).verts.tail = (P.verts.drop (lo + 1)).take (hi - lo) := by
  rw [lcSubpath_verts_eq_slice hlo hhi]
  apply List.ext_getElem
  · simp; wr_omega
  · intro i h1 h2
    simp only [List.getElem_tail, List.getElem_take, List.getElem_drop]
    congr 1; wr_omega

theorem lcReverse_tail_eq_take_reverse {l : List ℕ} (hl : 0 < l.length) :
    l.reverse.tail = (l.take (l.length - 1)).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_tail, List.getElem_reverse, List.getElem_take, List.length_take]
    congr 1; wr_omega

theorem lcChordPathDet_verts_length {r1 arc r2 : Path} {a1 f1 a2 f2 : ℕ}
    (ha : arc.edges.length + 1 = arc.verts.length) :
    (lcChordPathDet r1 a1 f1 arc r2 a2 f2).verts.length =
      (f1 - a1) + arc.edges.length + (f2 - a2) + 1 := by
  simp only [lcChordPathDet, Path.append, Path.reverse, List.length_append, List.length_tail,
    List.length_reverse, Path.subpath_verts_length]
  wr_omega

theorem lcChordPathDet_edges_length (r1 arc r2 : Path) (a1 f1 a2 f2 : ℕ) :
    (lcChordPathDet r1 a1 f1 arc r2 a2 f2).edges.length =
      (f1 - a1) + arc.edges.length + (f2 - a2) := by
  simp only [lcChordPathDet, Path.append, Path.reverse, List.length_append, List.length_reverse,
    Path.subpath_edges_length]

theorem lcCycleArcAvoiding_edges_add_one {C : Cycle} {u v : ℕ} {av : List ℕ} :
    (lcCycleArcAvoiding C u v av).edges.length + 1 =
      (lcCycleArcAvoiding C u v av).verts.length := by
  unfold lcCycleArcAvoiding
  dsimp only
  split_ifs <;> simp

theorem lcCycleArcAvoiding_edges_le {C : Cycle} {u v : ℕ} {av : List ℕ}
    (hu : u ∈ C.verts) (hv : v ∈ C.verts) :
    (lcCycleArcAvoiding C u v av).edges.length ≤ C.verts.length := by
  have hiu : C.verts.idxOf u < C.verts.length := List.idxOf_lt_length_of_mem hu
  have hiv : C.verts.idxOf v < C.verts.length := List.idxOf_lt_length_of_mem hv
  unfold lcCycleArcAvoiding
  dsimp only
  split_ifs <;> simp <;> wr_omega

end

/-! ## 2. `lcWalkFace` -/

@[expose] public section

/-- Walk `steps` iterations of `M.faceStep` (`f := t1[t0[f]]`) starting from `f`. -/
wram_def lcWalkFace (pT0, pT1, f, steps) {
  cur := f
  for i in 0 .. steps {
    t0c := mem[pT0 + cur]
    cur := mem[pT1 + t0c]
  }
  return cur
}

/-- Specification of `lcWalkFace`: returns `(M.faceStep^[steps] f).1`. -/
def lcWalkFaceSpec (w : ℕ) : Spec (Σ M : Map, ℕ × Fin M.F × ℕ) where
  pre := fun ⟨M, cap, f, steps⟩ args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ),
      ⌜args = [pT0, pT1, f.1, steps] ∧ M.F ≤ cap ∧
        pT0 + cap < 2 ^ w ∧ pT1 + cap < 2 ^ w ∧ steps < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N)
  post := fun ⟨M, cap, f, steps⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ),
      ⌜args = [pT0, pT1, f.1, steps] ∧ ret = (M.faceStep^[steps] f).1⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N)

/-- Cost of `lcWalkFace`: `O(steps + 1)`. -/
def lcWalkFaceCost (steps : ℕ) : ℕ := 60 * steps + 40

end

public theorem lcWalkFace_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcWalkFace) :
    Meets w p fn ((lcWalkFaceSpec w).withCost fun x _ => lcWalkFaceCost x.2.2.2) := by
  sep_enter ⟨M, cap, f, steps⟩ with hcap hpT0 hpT1 hst hw
  dsimp only [lcWalkFaceCost] at *
  sep_step
  sep_for (fun i (t00 : ℕ) =>
    ⟨[pT0, pT1, f.1, steps, (M.faceStep^[i] f).1, i, t00],
     i ≤ steps, 40 * (steps - i) + 15,
     [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N)]⟩) with t00
  · wr_set c := M.faceStep^[i] f with hc
    have hcF : c.1 < M.F := c.2
    have ht0F : (M.t0 c).1 < M.F := (M.t0 c).2
    have ht0v : (tab cap M.t0N)[c.1]'(by simp; wr_omega) = (M.t0 c).1 := by
      simp [tab, Map.t0N, hcF]
    have ht1v : (tab cap M.t1N)[(M.t0 c).1]'(by simp; wr_omega) = (M.t1 (M.t0 c)).1 := by
      simp [tab, Map.t1N, ht0F]
    have hstep : (M.faceStep^[i + 1] f).1 = (M.t1 (M.t0 c)).1 := by
      rw [Function.iterate_succ_apply']; simp [Map.faceStep, c]
    sep_step
    rw [ht0v] at ht0c
    subst ht0c
    sep_step
  · sep_run

/-! ## 3. `lcGlueFlag` -/

@[expose] public section

/-- Walk `len` face steps from `f`, find the first flag whose label is `some target` (defaulting
to `f` if none matches, matching `lcFindFaceRot`), and apply `t1` when `useT1 = 1`. -/
wram_def lcGlueFlag (pT0, pT1, pLab, f, len, target, useT1) {
  cur := f
  res := f
  found := 0
  want := target + 1
  for r in 0 .. len {
    if found == 0 {
      lv := mem[pLab + cur]
      if lv == want {
        res := cur
        found := 1
      }
    }
    t0c := mem[pT0 + cur]
    cur := mem[pT1 + t0c]
  }
  if useT1 == 1 {
    res := mem[pT1 + res]
  }
  return res
}

/-- Specification of `lcGlueFlag`: computes `lcGlueFlagVal M f len target useT1`. -/
def lcGlueFlagSpec (w : ℕ) : Spec (Σ M : NodeMap, ℕ × Fin M.F × ℕ × ℕ × ℕ) where
  pre := fun ⟨M, cap, f, len, target, useT1⟩ args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLab : ℕ),
      ⌜args = [pT0, pT1, pLab, f.1, len, target, useT1] ∧ M.F ≤ cap ∧
        pT0 + cap < 2 ^ w ∧ pT1 + cap < 2 ^ w ∧ pLab + cap < 2 ^ w ∧
        len < 2 ^ w ∧ target + 1 < 2 ^ w ∧ useT1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N) *
      Assn.list pLab (tab cap M.labN)
  post := fun ⟨M, cap, f, len, target, useT1⟩ args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pLab : ℕ),
      ⌜args = [pT0, pT1, pLab, f.1, len, target, useT1] ∧
        ret = lcGlueFlagVal M f len target useT1⌝ *
      Assn.list pT0 (tab cap M.t0N) * Assn.list pT1 (tab cap M.t1N) *
      Assn.list pLab (tab cap M.labN)

/-- Cost of `lcGlueFlag`: `O(len + 1)`. -/
def lcGlueFlagCost (len : ℕ) : ℕ := 100 * len + 60

end

private lemma list_find_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).find? p =
      match (List.range k).find? p with
      | some r => some r
      | none => if p k then some k else none := by
  rw [List.range_succ, List.find?_append]
  cases h : (List.range k).find? p with
  | some r => simp
  | none => cases hp : p k <;> simp [List.find?, hp]

private lemma labN_eq_succ_iff (M : NodeMap) (z : Fin M.F) (target : ℕ) :
    M.labN z.1 = target + 1 ↔ (M.lab z == some target) = true := by
  unfold NodeMap.labN
  rw [dite_eq_left z.2]
  cases h : M.lab z with
  | none => simp [labCode]
  | some v => simp [labCode]

public theorem lcGlueFlag_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lcGlueFlag) :
    Meets w p fn ((lcGlueFlagSpec w).withCost fun x _ => lcGlueFlagCost x.2.2.2.1) := by
  sep_enter ⟨M, cap, f, len, target, useT1⟩ with hcap hpT0 hpT1 hpLab hlen htgt huse hw
  dsimp only [lcGlueFlagCost] at *
  let pred : ℕ → Bool := fun r => M.lab (M.faceStep^[r] f) == some target
  let pref (k : ℕ) : Option ℕ := (List.range k).find? pred
  sep_step; sep_step; sep_step; sep_step
  have hres0 : res = (M.faceStep^[(pref 0).getD 0] f).1 := hres
  sep_for (fun r (st : ℕ × ℕ) =>
    ⟨[pT0, pT1, pLab, f.1, len, target, useT1,
      (M.faceStep^[r] f).1, (M.faceStep^[(pref r).getD 0] f).1,
      if (pref r).isSome then 1 else 0, target + 1, r, st.1, st.2],
     r ≤ len, 80 * (len - r) + 30,
     [Assn.list pT0 (tab cap M.t0N), Assn.list pT1 (tab cap M.t1N),
      Assn.list pLab (tab cap M.labN)]⟩) with ⟨lv0, t00⟩
  · wr_set c := M.faceStep^[r] f with hc
    have hcF : c.1 < M.F := c.2
    have ht0F : (M.t0 c).1 < M.F := (M.t0 c).2
    have ht0v : (tab cap M.t0N)[c.1]'(by simp; wr_omega) = (M.t0 c).1 := by
      simp [tab, Map.t0N, hcF]
    have ht1v : (tab cap M.t1N)[(M.t0 c).1]'(by simp; wr_omega) = (M.t1 (M.t0 c)).1 := by
      simp [tab, Map.t1N, ht0F]
    have hlvEq : (tab cap M.labN)[c.1]'(by simp; wr_omega) = M.labN c.1 := by
      simp [tab]
    have hstep : (M.faceStep^[r + 1] f).1 = (M.t1 (M.t0 c)).1 := by
      rw [Function.iterate_succ_apply']; simp [Map.faceStep, c]
    sep_step
    · have hnone : pref r = none := by
        cases h : pref r with
        | none => rfl
        | some v => simp [h] at hcond
      sep_step
      by_cases hlab : M.labN c.1 = target + 1
      · have hpred : pred r = true := (labN_eq_succ_iff M c target).mp hlab
        have hps : pref (r + 1) = some r := by
          simp only [pref, list_find_range_succ]
          rw [show (List.range r).find? pred = none from hnone, hpred]; rfl
        have hlv_eq : (tab cap M.labN)[c.1]'(by simp; wr_omega) = target + 1 := by rw [hlvEq, hlab]
        rw [hps]; simp only [Option.getD_some, Option.isSome_some, ↓reduceIte]
        sep_run
        all_goals first | wr_omega | (have ht0' : t0c = (M.t0 c).1 := ht0c.trans ht0v; subst ht0'; rw [ht1v, ← hstep])
      · have hpred : pred r = false := by
          cases hp' : pred r with
          | false => rfl
          | true => exact absurd ((labN_eq_succ_iff M c target).mpr hp') hlab
        have hps : pref (r + 1) = none := by
          simp only [pref, list_find_range_succ]
          rw [show (List.range r).find? pred = none from hnone, hpred]; rfl
        have hlv_ne : (tab cap M.labN)[c.1]'(by simp; wr_omega) ≠ target + 1 := by rw [hlvEq]; exact hlab
        sep_step
        sep_step; sep_step; sep_step
        rw [ht0v] at ht0c; subst ht0c
        rw [hnone, hps]
        sep_step
    · have hsome : ∃ v, pref r = some v := by
        cases h : pref r with
        | none => simp [h] at hcond
        | some v => exact ⟨v, rfl⟩
      rcases hsome with ⟨v, hv⟩
      have hps : pref (r + 1) = some v := by
        simp only [pref, list_find_range_succ]
        rw [show (List.range r).find? pred = some v from hv]
      sep_step
      sep_step
      rw [ht0v] at ht0c; subst ht0c
      rw [hv, hps]
      sep_step
  · have hrot : (pref len).getD 0 = lcFindFaceRot M f len target := rfl
    wr_set z := M.faceStep^[lcFindFaceRot M f len target] f with hz
    have hzF : z.1 < M.F := z.2
    have ht1z : (tab cap M.t1N)[z.1]'(by simp; wr_omega) = (M.t1 z).1 := by
      simp [tab, Map.t1N, hzF]
    rw [hrot]
    sep_step
    · sep_step
      rw [ht1z] at hres_1
      subst hres_1
      sep_run
      unfold lcGlueFlagVal; rw [ite_eq_left hcond]
    · sep_step
      sep_run
      unfold lcGlueFlagVal; rw [ite_eq_right hcond]


public theorem glue_list_patch_prefix (A X : List ℕ) (a b rem : ℕ)
    (ha : A.length = a) (hb : X.length = b) :
    (A ++ List.replicate rem 0).take a ++ X ++
      (A ++ List.replicate rem 0).drop (a + b) =
    (A ++ X) ++ List.replicate (rem - b) 0 := by
  subst ha hb
  rw [List.take_left, List.drop_append]
  simp only [List.drop_eq_nil_of_le (Nat.le_add_right A.length X.length), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_replicate, List.append_assoc]

public theorem glue_list_patch_zero (X : List ℕ) (b cap : ℕ) (hb : X.length = b) :
    (List.replicate cap 0).take 0 ++ X ++ (List.replicate cap 0).drop (0 + b) =
    X ++ List.replicate (cap - b) 0 := by
  subst hb; simp [List.drop_replicate]


end MinorDecomp
