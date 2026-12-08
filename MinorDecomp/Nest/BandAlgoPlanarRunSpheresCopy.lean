/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunSpheresEnc
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Copies of a Peeled Sphere (`lpRunSpheresCopy`)

The peel of an opening sphere (`lpRunSpheresPeel`) leaves its tables in slots of `S` words from
a base `b`. Three tables of the output of stage (e) are copies:

- the words `M.encode` of the sphere map (slot `28`), from the four tables in slots `9` to `12`
  (`lpRunSpheresEnc`);
- the faces of the cells (slot `29`), which are the faces `faceAs` in slot `15`;
- the CSR offsets of the traces of the sphere (slot `30`), which are those of the traces it was
  peeled with, at `pGO`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write the three copies of a peeled sphere. -/
wram_def lpRunSpheresCopy (encP copyP : ℕ) (b, S, F, kc, pGO, nO) {
  r := encP(b + 9 * S, b + 10 * S, b + 11 * S, b + 12 * S, F, b + 28 * S)
  r := copyP(b + 15 * S, 0, b + 29 * S, 0, kc)
  r := copyP(pGO, 0, b + 30 * S, 0, nO)
  return 0
}

/-- The data of the copies: the sphere map, the faces, the trace offsets and the slot size. -/
structure LpRunSphCopyIn where
  M : NodeMap
  faceAs : List ℕ
  offs : List ℕ
  S : ℕ

/-- Spec of `lpRunSpheresCopy`. -/
def lpRunSpheresCopySpec (w : ℕ) : Spec LpRunSphCopyIn where
  pre := fun x args =>
    ⨆ (b : ℕ) (pGO : ℕ),
      ⌜args = [b, x.S, x.M.F, x.faceAs.length, pGO, x.offs.length] ∧
        1 + 4 * x.M.F ≤ x.S ∧ x.faceAs.length ≤ x.S ∧ x.offs.length ≤ x.S ∧
        b + 31 * x.S < 2 ^ w ∧ pGO + x.offs.length < 2 ^ w⌝ *
      lpRunSphMapTabs x.M (b + 9 * x.S) (b + 10 * x.S) (b + 11 * x.S) (b + 12 * x.S) *
      Assn.list (b + 15 * x.S) x.faceAs * Assn.list pGO x.offs *
      Assn.free (b + 28 * x.S) (1 + 4 * x.M.F) * Assn.free (b + 29 * x.S) x.faceAs.length *
      Assn.free (b + 30 * x.S) x.offs.length
  post := fun x args ret =>
    ⨆ (b : ℕ) (pGO : ℕ),
      ⌜args = [b, x.S, x.M.F, x.faceAs.length, pGO, x.offs.length] ∧ ret = 0⌝ *
      lpRunSphMapTabs x.M (b + 9 * x.S) (b + 10 * x.S) (b + 11 * x.S) (b + 12 * x.S) *
      Assn.list (b + 15 * x.S) x.faceAs * Assn.list pGO x.offs *
      Assn.list (b + 28 * x.S) x.M.encode * Assn.list (b + 29 * x.S) x.faceAs *
      Assn.list (b + 30 * x.S) x.offs

/-- Time of `lpRunSpheresCopy`. -/
def lpRunSpheresCopyCost (S : ℕ) : ℕ := 300 * S + 300

end

/-- A copy of a whole table into free words gives the table. -/
private theorem lpRunSphCp_copy (S : List ℕ) :
    (List.replicate S.length 0).take 0 ++ (S.drop 0).take S.length ++
      (List.replicate S.length 0).drop (0 + S.length) = S := by
  simp

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresCopy_meets {w : ℕ} {p : Program} {fn encP copyP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresCopy encP copyP))
    (hen : Meets w p encP ((lpRunSpheresEncSpec w).withCost fun M _ => lpRunSpheresEncCost M.F))
    (hcp : Meets w p copyP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunSpheresCopySpec w).withCost fun x _ => lpRunSpheresCopyCost x.S) := by
  sep_enter x with hF hfa hof hb hpG
  dsimp only [lpRunSpheresCopyCost, lpRunSpheresEncCost] at *
  sep_step from x.M
  sep_apply (show Assn.free (b + 29 * x.S) x.faceAs.length =
    Assn.list (b + 29 * x.S) (List.replicate x.faceAs.length 0) from rfl)
  sep_step from (x.faceAs, 0, x.faceAs.length, List.replicate x.faceAs.length 0, 0)
  rw [lpRunSphCp_copy]
  sep_apply (show Assn.free (b + 30 * x.S) x.offs.length =
    Assn.list (b + 30 * x.S) (List.replicate x.offs.length 0) from rfl)
  sep_step from (x.offs, 0, x.offs.length, List.replicate x.offs.length 0, 0)
  rw [lpRunSphCp_copy]
  sep_run

end MinorDecomp
