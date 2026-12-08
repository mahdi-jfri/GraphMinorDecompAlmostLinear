/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsArc
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f-0: Single Extra-Level Chord Path Joiner (`lhRunSphChordJoin1W`)

1-call helper calling `lcChordPathJoin` to materialize one joined extra-level chord path
`lcChordPathDet r1 a1 f1 arc r2 a2 f2` tightly into `pBuf`, writing `[pBuf, P.verts.length,
pBuf + P.verts.length]` into `pOut3[0..2]` and returning `pBuf + P.verts.length + P.edges.length`
with zero dropped cells.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordJoin1W`. -/
structure LhRunSphChordJoin1WInput where
  radVPtrs : List ℕ
  radEPtrs : List ℕ
  ax : List ℕ
  fs : List ℕ
  i1 : ℕ
  i2 : ℕ
  r1 : Path
  r2 : Path
  arc : Path
  cap : ℕ

/-- The joined chord path computed by `lhRunSphChordJoin1W`. -/
def lhRunSphChordJoin1WOut (x : LhRunSphChordJoin1WInput) : Path :=
  lcChordPathDet x.r1 (x.ax.getD x.i1 0) (x.fs.getD x.i1 0) x.arc
    x.r2 (x.ax.getD x.i2 0) (x.fs.getD x.i2 0)

/-- Linear cost bound for `lhRunSphChordJoin1W`. -/
def lhRunSphChordJoin1WCost (x : LhRunSphChordJoin1WInput) : ℕ :=
  140 * (lhRunSphChordJoin1WOut x).edges.length + 700

/-- Precondition bundle for `lhRunSphChordJoin1W`. -/
structure LhRunSphChordJoin1WValid (w : ℕ) (x : LhRunSphChordJoin1WInput)
    (pRadVP pRadEP pAx pF pArcV pArcE pOut3 pBuf : ℕ) : Prop where
  hi1 : x.i1 < x.radVPtrs.length ∧ x.i1 < x.radEPtrs.length ∧
    x.i1 < x.ax.length ∧ x.i1 < x.fs.length
  hi2 : x.i2 < x.radVPtrs.length ∧ x.i2 < x.radEPtrs.length ∧
    x.i2 < x.ax.length ∧ x.i2 < x.fs.length
  hLeg1 : x.ax.getD x.i1 0 ≤ x.fs.getD x.i1 0 ∧
    x.fs.getD x.i1 0 < x.r1.verts.length ∧ x.fs.getD x.i1 0 ≤ x.r1.edges.length
  hLeg2 : x.ax.getD x.i2 0 ≤ x.fs.getD x.i2 0 ∧
    x.fs.getD x.i2 0 < x.r2.verts.length ∧ x.fs.getD x.i2 0 ≤ x.r2.edges.length
  hArc : x.arc.edges.length + 1 = x.arc.verts.length
  hCap : (lhRunSphChordJoin1WOut x).verts.length + (lhRunSphChordJoin1WOut x).edges.length ≤ x.cap
  hpRadVP : pRadVP + x.radVPtrs.length < 2 ^ w
  hpRadEP : pRadEP + x.radEPtrs.length < 2 ^ w
  hpAx : pAx + x.ax.length < 2 ^ w
  hpF : pF + x.fs.length < 2 ^ w
  hr1V : x.radVPtrs.getD x.i1 0 + x.r1.verts.length < 2 ^ w
  hr1E : x.radEPtrs.getD x.i1 0 + x.r1.edges.length < 2 ^ w
  hr2V : x.radVPtrs.getD x.i2 0 + x.r2.verts.length < 2 ^ w
  hr2E : x.radEPtrs.getD x.i2 0 + x.r2.edges.length < 2 ^ w
  hpArcV : pArcV + x.arc.verts.length < 2 ^ w
  hpArcE : pArcE + x.arc.edges.length < 2 ^ w
  hpOut3 : pOut3 + 3 < 2 ^ w
  hpBuf : pBuf + x.cap < 2 ^ w
  hw2 : 2 < 2 ^ w

/-- Join one extra-level chord path tightly into `pBuf`, writing `[pBuf, lenV, pBuf + lenV]` to
`pOut3[0..2]` and returning `pBuf + lenV + lenE`. -/
wram_def lhRunSphChordJoin1W (joinP : ℕ)
    (pRadVP, pRadEP, pAx, pF, i1, i2, pArcV, pArcE, la, pOut3, pBuf) {
  r1v := mem[pRadVP + i1]; r1e := mem[pRadEP + i1]; a1 := mem[pAx + i1]; f1 := mem[pF + i1]
  r2v := mem[pRadVP + i2]; r2e := mem[pRadEP + i2]; a2 := mem[pAx + i2]; f2 := mem[pF + i2]
  le := (f1 - a1) + la + (f2 - a2)
  d0 := joinP(r1v, r1e, a1, f1, pArcV, pArcE, la, r2v, r2e, a2, f2, pBuf, pBuf + le + 1)
  mem[pOut3 + 0] := pBuf
  mem[pOut3 + 1] := le + 1
  mem[pOut3 + 2] := pBuf + le + 1
  ret := pBuf + le + 1 + le
  return ret
}

/-- Specification of `lhRunSphChordJoin1W`. -/
def lhRunSphChordJoin1WSpec (w : ℕ) : Spec LhRunSphChordJoin1WInput where
  pre := fun x args =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pAx : ℕ) (pF : ℕ) (pArcV : ℕ) (pArcE : ℕ)
      (pOut3 : ℕ) (pBuf : ℕ),
      ⌜args = [pRadVP, pRadEP, pAx, pF, x.i1, x.i2, pArcV, pArcE, x.arc.edges.length,
          pOut3, pBuf] ∧
        LhRunSphChordJoin1WValid w x pRadVP pRadEP pAx pF pArcV pArcE pOut3 pBuf⌝ *
      Assn.list pRadVP x.radVPtrs * Assn.list pRadEP x.radEPtrs *
      Assn.list pAx x.ax * Assn.list pF x.fs *
      Assn.list (x.radVPtrs.getD x.i1 0) x.r1.verts *
      Assn.list (x.radEPtrs.getD x.i1 0) x.r1.edges *
      Assn.list (x.radVPtrs.getD x.i2 0) x.r2.verts *
      Assn.list (x.radEPtrs.getD x.i2 0) x.r2.edges *
      Assn.list pArcV x.arc.verts * Assn.list pArcE x.arc.edges *
      Assn.free pOut3 3 * Assn.free pBuf x.cap
  post := fun x args ret =>
    ⨆ (pRadVP : ℕ) (pRadEP : ℕ) (pAx : ℕ) (pF : ℕ) (pArcV : ℕ) (pArcE : ℕ)
      (pOut3 : ℕ) (pBuf : ℕ),
      let P := lhRunSphChordJoin1WOut x
      let used := P.verts.length + P.edges.length
      ⌜args = [pRadVP, pRadEP, pAx, pF, x.i1, x.i2, pArcV, pArcE, x.arc.edges.length,
          pOut3, pBuf] ∧ ret = pBuf + used⌝ *
      Assn.list pRadVP x.radVPtrs * Assn.list pRadEP x.radEPtrs *
      Assn.list pAx x.ax * Assn.list pF x.fs *
      Assn.list (x.radVPtrs.getD x.i1 0) x.r1.verts *
      Assn.list (x.radEPtrs.getD x.i1 0) x.r1.edges *
      Assn.list (x.radVPtrs.getD x.i2 0) x.r2.verts *
      Assn.list (x.radEPtrs.getD x.i2 0) x.r2.edges *
      Assn.list pArcV x.arc.verts * Assn.list pArcE x.arc.edges *
      Assn.list pOut3 [pBuf, P.verts.length, pBuf + P.verts.length] *
      Assn.list pBuf P.verts * Assn.list (pBuf + P.verts.length) P.edges *
      Assn.free (pBuf + used) (x.cap - used)

end

private lemma free3_split_j1 (p : ℕ) :
    Assn.free p 3 = (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list, mul_one, mul_assoc,
    Nat.add_assoc]

private lemma list3_join_j1 (p a0 a1 a2 : ℕ) :
    (p ↦ a0) * ((p + 1) ↦ a1) * ((p + 2) ↦ a2) = Assn.list p [a0, a1, a2] := by
  simp only [Assn.list, mul_one, mul_assoc, Nat.add_assoc]

private lemma free_peel2_j1 (b lv le rem : ℕ) (hle : lv + le ≤ rem) :
    Assn.free b rem =
      Assn.free b lv * Assn.free (b + lv) le * Assn.free (b + (lv + le)) (rem - (lv + le)) := by
  conv_lhs => rw [show rem = lv + (le + (rem - (lv + le))) by wr_omega]
  rw [Assn.free_add' b lv (le + (rem - (lv + le))),
    Assn.free_add' (b + lv) le (rem - (lv + le)), ← mul_assoc, Nat.add_assoc]

public section

set_option maxHeartbeats 800000 in
/-- Correctness and linear cost of `lhRunSphChordJoin1W`. -/
theorem lhRunSphChordJoin1W_meets {w : ℕ} {p : Program} {fn joinP : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordJoin1W joinP))
    (hJoin : Meets w p joinP ((lcChordPathJoinSpec w).withCost fun x _ => lcChordPathJoinCost x)) :
    Meets w p fn ((lhRunSphChordJoin1WSpec w).withCost fun x _ => lhRunSphChordJoin1WCost x) := by
  sep_enter x with hV
  rcases x with ⟨radVP, radEP, ax, fs, i1, i2, r1, r2, arc, cap⟩
  rcases hV with ⟨hi1, hi2, hLeg1, hLeg2, hArc, hCap, hpRVP, hpREP, hpAx, hpF,
    hr1V, hr1E, hr2V, hr2E, hpArcV, hpArcE, hpO, hpB, hw2⟩
  dsimp only [lhRunSphChordJoin1WCost, lhRunSphChordJoin1WOut] at *
  wr_set P := lcChordPathDet r1 (ax.getD i1 0) (fs.getD i1 0) arc r2 (ax.getD i2 0) (fs.getD i2 0)
  have hPE : P.edges.length =
      (fs.getD i1 0 - ax.getD i1 0) + arc.edges.length + (fs.getD i2 0 - ax.getD i2 0) :=
    lcChordPathDet_edges_length _ _ _ _ _ _ _
  have hPV : P.verts.length = P.edges.length + 1 := by
    rw [hPE]; exact lcChordPathDet_verts_length hArc
  -- 8 loads
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  simp only [← List.getD_eq_getElem _ 0] at *
  sep_step -- le
  have hleEq : le = P.edges.length := by wr_omega
  rw [hleEq]
  sep_apply free_peel2_j1 pBuf P.verts.length P.edges.length cap (by wr_omega)
  sep_apply (show Assn.free (pBuf + P.verts.length) P.edges.length =
      Assn.free (pBuf + P.edges.length + 1) P.edges.length by congr 1; wr_omega)
  sep_step from (⟨r1, ax.getD i1 0, fs.getD i1 0, arc, r2, ax.getD i2 0, fs.getD i2 0,
    P.verts.length, P.edges.length⟩ : ChordPathJoinInput)
  sep_apply (show Assn.list (pBuf + P.edges.length + 1) P.edges =
      Assn.list (pBuf + P.verts.length) P.edges by congr 1; wr_omega)
  sep_apply free3_split_j1 pOut3
  sep_step; sep_step; sep_step; sep_step
  have hPV' : P.edges.length + 1 = P.verts.length := hPV.symm
  rw [hPV']
  sep_apply list3_join_j1 pOut3 pBuf P.verts.length (pBuf + P.verts.length)
  refine SE.ret (v := pBuf + (P.verts.length + P.edges.length)) (n := 2)
    ((EvalsTo.reg _).congr_val (by simp [argRegs]; wr_omega)) rfl rfl ?_
  sep_exists pRadVP, pRadEP, pAx, pF, pArcV, pArcE, pOut3, pBuf
  dsimp only [lhRunSphChordJoin1WOut, P]
  simp only [Nat.sub_self, Assn.free_zero, mul_one, one_mul]
  sep_entail
  dsimp only [lcChordPathJoinCost, P] at *; wr_omega

end

end MinorDecomp
