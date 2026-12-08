/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresSt
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Descriptor Slice of One Opening Sphere (`lpRunSpheresSphDesc`)

The descriptor of stage (e) holds, for each opening sphere, the 19 pointers of its tables and six
numbers (`lpRunSphDesc`). `lpRunSpheresSphDesc` writes these 25 words: the pointers follow from
the base `b` of the sphere, the numbers `F`, `fOpen`, `fOut` and the number of cells are in slot
`14`, and the number of terminals and the length of the traces are arguments.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write the 25 words of the descriptor of one opening sphere at `pd`. -/
wram_def lpRunSpheresSphDesc (b, S, nI, gn, gm, nP, gL, pd) {
  F := mem[b + 14 * S]
  fo := mem[b + 14 * S + 1]
  fu := mem[b + 14 * S + 2]
  kc := mem[b + 14 * S + 3]
  pInV := b + 31 * S
  pInE := pInV + (3 * nI + 2) * gn
  pCV := pInE + (3 * nI + 2) * gm
  pCE := pCV + (3 * nI + 2) * gn
  mem[pd + 0] := b + 28 * S
  mem[pd + 1] := b + 27 * S
  mem[pd + 2] := b + 29 * S
  mem[pd + 3] := b + 17 * S
  mem[pd + 4] := b + 18 * S
  mem[pd + 5] := b + 19 * S
  mem[pd + 6] := b + 20 * S
  mem[pd + 7] := b + 21 * S
  mem[pd + 8] := b + 22 * S
  mem[pd + 9] := b + 23 * S
  mem[pd + 10] := b + 15 * S
  mem[pd + 11] := b + 16 * S
  mem[pd + 12] := b + 24 * S
  mem[pd + 13] := b + 25 * S
  mem[pd + 14] := b + 30 * S
  mem[pd + 15] := pInV
  mem[pd + 16] := pInE
  mem[pd + 17] := pCV + (3 * nI + 1) * gn
  mem[pd + 18] := pCE + (3 * nI + 1) * gm
  mem[pd + 19] := 1 + 4 * F
  mem[pd + 20] := fo
  mem[pd + 21] := fu
  mem[pd + 22] := kc
  mem[pd + 23] := nP
  mem[pd + 24] := gL
  return 0
}

/-- The list `[F, fOpen, fOut, number of cells]` of a sphere, in slot `14`. -/
noncomputable abbrev lpRunSphNums (x : LpRunSphIn) : List ℕ :=
  [x.pl.sp.M.F, x.pl.sp.fOpen, x.pl.sp.fOut, x.pl.sp.cells.length]

/-- Spec of `lpRunSpheresSphDesc`: the input is the data of one opening sphere. -/
noncomputable def lpRunSpheresSphDescSpec (w : ℕ) : Spec LpRunSphIn where
  pre := fun x args =>
    ⨆ (b : ℕ) (S : ℕ) (nI : ℕ) (gn : ℕ) (gm : ℕ) (nP : ℕ) (gL : ℕ) (pd : ℕ),
      ⌜args = [b, S, nI, gn, gm, nP, gL, pd] ∧ x.pl.S = S ∧ x.pl.n = nI ∧ x.pl.G.n = gn ∧
        x.pl.G.m = gm ∧ x.pl.sp.ports.length = nP ∧ x.pl.sp.Γ.flatten.length = gL ∧
        b + lpRunSphSpace S nI gn gm < 2 ^ w ∧ 1 + 4 * x.pl.sp.M.F < 2 ^ w ∧
        3 * nI + 2 < 2 ^ w ∧ pd + 25 < 2 ^ w ∧ 40 < 2 ^ w⌝ *
      Assn.list (b + 14 * S) (lpRunSphNums x) * Assn.free pd 25
  post := fun x args ret =>
    ⨆ (b : ℕ) (S : ℕ) (nI : ℕ) (gn : ℕ) (gm : ℕ) (nP : ℕ) (gL : ℕ) (pd : ℕ),
      ⌜args = [b, S, nI, gn, gm, nP, gL, pd] ∧ ret = 0⌝ *
      Assn.list (b + 14 * S) (lpRunSphNums x) * Assn.list pd (lpRunSphDesc x.pl.sp (x.ptrsAt b))

/-- Time of `lpRunSpheresSphDesc`. -/
def lpRunSpheresSphDescCost : ℕ := 400

end

/-- Five lists of at most six words, one after the other. -/
private theorem lpRunSphDs_join (p : ℕ) (a b c d e : List ℕ) (ha : a.length = 6)
    (hb : b.length = 6) (hc : c.length = 6) (hd : d.length = 6) :
    Assn.list p a * Assn.list (p + 6) b * Assn.list (p + 12) c * Assn.list (p + 18) d *
      Assn.list (p + 24) e = Assn.list p (a ++ b ++ c ++ d ++ e) := by
  rw [show p + 6 = p + a.length by wr_omega, ← Assn.list_append,
    show p + 12 = p + (a ++ b).length by simp [ha, hb], ← Assn.list_append,
    show p + 18 = p + (a ++ b ++ c).length by simp [ha, hb, hc], ← Assn.list_append,
    show p + 24 = p + (a ++ b ++ c ++ d).length by simp [ha, hb, hc, hd], ← Assn.list_append]

private theorem lpRunSphDs_free25 (p : ℕ) :
    Assn.free p 25 = Assn.list p [0, 0, 0, 0, 0, 0] * Assn.list (p + 6) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 12) [0, 0, 0, 0, 0, 0] * Assn.list (p + 18) [0, 0, 0, 0, 0, 0] *
      Assn.list (p + 24) [0] := by
  rw [lpRunSphDs_join p _ _ _ _ _ rfl rfl rfl rfl]; rfl

set_option maxHeartbeats 2000000 in
public theorem lpRunSpheresSphDesc_meets {w : ℕ} {p : Program} {fn : ℕ}
    (hp : p.procs[fn]? = some lpRunSpheresSphDesc) :
    Meets w p fn ((lpRunSpheresSphDescSpec w).withCost fun _ _ => lpRunSpheresSphDescCost) := by
  sep_enter x with hS hn hgn hgm hnP hgL hb hF hnw hpd hw
  subst hS hn hgn hgm hnP hgL
  dsimp only [lpRunSpheresSphDescCost]
  unfold lpRunSphSpace at hb
  sep_apply (lpRunSphDs_free25 pd)
  have hE := glueNodeMap_encode_length x.pl.sp.M
  iterate 4 sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hF_1 hfo hfu hkc
  subst hF_1 hfo hfu hkc
  have hmn : (3 * x.pl.n + 1) * x.pl.G.n ≤ (3 * x.pl.n + 2) * x.pl.G.n :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hmm : (3 * x.pl.n + 1) * x.pl.G.m ≤ (3 * x.pl.n + 2) * x.pl.G.m :=
    Nat.mul_le_mul_right _ (by wr_omega)
  iterate 4 sep_step
  iterate 25 sep_step
  sep_apply (lpRunSphDs_join pd _ _ _ _ _ (by simp) (by simp) (by simp) (by simp))
  sep_run
  subst hpInV hpInE hpCV hpCE
  simp only [lpRunSphDesc, LpRunSphIn.ptrsAt, LpRunSphIn.ptrs, hE]
  rfl

end MinorDecomp
