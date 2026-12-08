/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterCrossRunSphereHelpers
import MinorDecomp.Nest.BandAlgoLetterHandleRunSpherePrims
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (e) Handle Host Tracking Array Initializer (`BandAlgoLetterHandleRunHostPasteA`)

Four-call procedure `lhRunHostInitTrack` that initializes the tracking array for `lhRunPasteRing`
with `k = 4`: `[0, 2, 10, 32] ++ List.range fA ++ List.range fRA ++ List.range fRB ++ List.range fN`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep MinorDecomp.Nest MinorDecomp.Wram

@[expose] public section

/-- Input record for `lhRunHostInitTrack`. -/
structure LhRunHostInitTrackIn where
  pTrack : ℕ
  fA : ℕ
  fRA : ℕ
  fRB : ℕ
  fN : ℕ

/-- Write `[0, 2, 10, 32]` at `pTrack[0..3]` and the four `List.range` slices via `rangeP`
(4 calls). -/
wram_def lhRunHostInitTrack (rangeP : ℕ) (pTrack, fA, fRA, fRB, fN) {
  mem[pTrack + 0] := 0
  mem[pTrack + 1] := 2
  mem[pTrack + 2] := 10
  mem[pTrack + 3] := 32
  p1 := pTrack + 4
  d := rangeP(fA, p1)
  p2 := p1 + fA
  d := rangeP(fRA, p2)
  p3 := p2 + fRA
  d := rangeP(fRB, p3)
  p4 := p3 + fRB
  d := rangeP(fN, p4)
  return 0
}

/-- Linear cost of `lhRunHostInitTrack`. -/
def lhRunHostInitTrackCost (x : LhRunHostInitTrackIn) : ℕ :=
  35 * (x.fA + x.fRA + x.fRB + x.fN) + 250

/-- Specification of `lhRunHostInitTrack`. -/
def lhRunHostInitTrackSpec (w : ℕ) : Spec LhRunHostInitTrackIn where
  pre := fun x args =>
    ⌜args = [x.pTrack, x.fA, x.fRA, x.fRB, x.fN] ∧
      x.pTrack + (4 + x.fA + x.fRA + x.fRB + x.fN) < 2 ^ w ∧ 32 < 2 ^ w⌝ *
    Assn.free x.pTrack (4 + x.fA + x.fRA + x.fRB + x.fN)
  post := fun x args ret =>
    ⌜args = [x.pTrack, x.fA, x.fRA, x.fRB, x.fN] ∧ ret = 0⌝ *
    Assn.list x.pTrack
      ([0, 2, 10, 32] ++
        ([List.range x.fA, List.range x.fRA, List.range x.fRB, List.range x.fN]).flatten)

end

private lemma initTrack_free_split (p fA fRA fRB fN : ℕ) :
    Assn.free p (4 + fA + fRA + fRB + fN) =
    Assn.list p [0, 0, 0, 0] *
    Assn.free (p + 4) fA *
    Assn.free (p + 4 + fA) fRA *
    Assn.free (p + 4 + fA + fRA) fRB *
    Assn.free (p + 4 + fA + fRA + fRB) fN := by
  have h1 : 4 + fA + fRA + fRB + fN = 4 + (fA + (fRA + (fRB + fN))) := by wr_omega
  rw [h1, lhRunSph_free_peel p 4, lhRunSph_free_peel (p + 4) fA,
    lhRunSph_free_peel (p + 4 + fA) fRA, lhRunSph_free_peel (p + 4 + fA + fRA) fRB]
  change (Assn.list p [0, 0, 0, 0]) * _ = _
  ac_rfl

private lemma initTrack_list_join (p fA fRA fRB fN : ℕ) :
    Assn.list p [0, 2, 10, 32] *
    Assn.list (p + 4) (List.range fA) *
    Assn.list (p + 4 + fA) (List.range fRA) *
    Assn.list (p + 4 + fA + fRA) (List.range fRB) *
    Assn.list (p + 4 + fA + fRA + fRB) (List.range fN) =
    Assn.list p
      ([0, 2, 10, 32] ++
        ([List.range fA, List.range fRA, List.range fRB, List.range fN]).flatten) := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc]
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  have h4 : ([0, 2, 10, 32] : List ℕ).length = 4 := rfl
  simp only [List.length_append, h4, List.length_range, Nat.add_assoc]

private lemma initTrack_bounds {p fA fRA fRB fN w : ℕ}
    (h : p + (4 + fA + fRA + fRB + fN) < 2 ^ w) (hw32 : 32 < 2 ^ w) :
    1 < 2 ^ w ∧
    p + 4 < 2 ^ w ∧ p + 4 + fA < 2 ^ w ∧ p + 4 + fA + fRA < 2 ^ w ∧
    p + 4 + fA + fRA + fRB < 2 ^ w ∧ p + 4 + fA + fRA + fRB + fN < 2 ^ w := by
  wr_omega

public section

/-- Verification of `lhRunHostInitTrack`. -/
theorem lhRunHostInitTrack_meets {w : ℕ} {p : Program} {fn rangeP : ℕ}
    (hp : p.procs[fn]? = some (lhRunHostInitTrack rangeP))
    (hRange : Meets w p rangeP ((lcRunRangeSpec w).withCost fun k _ => lcRunRangeCost k)) :
    Meets w p fn ((lhRunHostInitTrackSpec w).withCost fun x _ => lhRunHostInitTrackCost x) := by
  sep_enter x with hFit hw32
  obtain ⟨hw1, hp1, hp2, hp3, hp4, hp5⟩ := initTrack_bounds hFit hw32
  dsimp only [lhRunHostInitTrackCost]
  sep_apply initTrack_free_split x.pTrack x.fA x.fRA x.fRB x.fN
  sep_step; sep_step; sep_step; sep_step
  sep_step; subst p1
  sep_step from x.fA
  sep_step; subst p2
  sep_step from x.fRA
  sep_step; subst p3
  sep_step from x.fRB
  sep_step; subst p4
  sep_step from x.fN
  dsimp only [List.set]
  sep_apply initTrack_list_join x.pTrack x.fA x.fRA x.fRB x.fN
  dsimp only [lcRunRangeCost, lhRunHostInitTrackSpec, Spec.withCost]
  sep_run

end

end MinorDecomp
