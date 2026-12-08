/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoPlanarRunBase
public import MinorDecomp.Nest.L107ChildPeelLabN
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Words of a Sphere Map (`lpRunSpheresEnc`)

The peel of an opening sphere (`lpRunSpheresPeel`) leaves the four tables of the sphere map
`M` in four slots. The output of stage (e) holds the map as `M.encode`, which is the number of
flags followed by the four tables (`nodeMap_encode_eq_tables`). `lpRunSpheresEnc` writes the
number of flags and copies the four tables behind it.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Write `M.encode` at `dst` from the four tables of `M`. -/
wram_def lpRunSpheresEnc (copyP : ℕ) (pT0, pT1, pT2, pLab, F, dst) {
  mem[dst + 0] := F
  r := copyP(pT0, 0, dst + 1, 0, F)
  r := copyP(pT1, 0, dst + 1 + F, 0, F)
  r := copyP(pT2, 0, dst + 1 + 2 * F, 0, F)
  r := copyP(pLab, 0, dst + 1 + 3 * F, 0, F)
  return 0
}

/-- The four tables of a node map. -/
def lpRunSphMapTabs (M : NodeMap) (pT0 pT1 pT2 pLab : ℕ) : Assn :=
  Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
  Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLab (nodeMapLabEnc M)

/-- Spec of `lpRunSpheresEnc`. -/
def lpRunSpheresEncSpec (w : ℕ) : Spec NodeMap where
  pre := fun M args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (dst : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, dst] ∧ pT0 + M.F < 2 ^ w ∧ pT1 + M.F < 2 ^ w ∧
        pT2 + M.F < 2 ^ w ∧ pLab + M.F < 2 ^ w ∧ dst + 1 + 4 * M.F < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      lpRunSphMapTabs M pT0 pT1 pT2 pLab * Assn.free dst (1 + 4 * M.F)
  post := fun M args ret =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLab : ℕ) (dst : ℕ),
      ⌜args = [pT0, pT1, pT2, pLab, M.F, dst] ∧ ret = 0⌝ *
      lpRunSphMapTabs M pT0 pT1 pT2 pLab * Assn.list dst M.encode

/-- Time of `lpRunSpheresEnc`. -/
def lpRunSpheresEncCost (F : ℕ) : ℕ := 200 * F + 150

end

private theorem lpRunSphEnc_t0 (M : NodeMap) : (mapT0Table M.toMap).length = M.F := by
  simp [mapT0Table]

private theorem lpRunSphEnc_t1 (M : NodeMap) : (mapT1Table M.toMap).length = M.F := by
  simp [mapT1Table]

private theorem lpRunSphEnc_t2 (M : NodeMap) : (mapT2Table M.toMap).length = M.F := by
  simp [mapT2Table]

private theorem lpRunSphEnc_lab (M : NodeMap) : (nodeMapLabEnc M).length = M.F := by
  simp [nodeMapLabEnc, tab]

/-- A copy of a whole table into free words gives the table. -/
private theorem lpRunSphEnc_copy (S : List ℕ) (n : ℕ) (h : S.length = n) :
    (List.replicate n 0).take 0 ++ (S.drop 0).take n ++ (List.replicate n 0).drop (0 + n) = S := by
  subst h; simp

/-- The free words of `M.encode`: one word, then four tables. -/
private theorem lpRunSphEnc_free (d F : ℕ) :
    Assn.free d (1 + 4 * F) = Assn.free d 1 * Assn.free (d + 1) F * Assn.free (d + 1 + F) F *
      Assn.free (d + 1 + 2 * F) F * Assn.free (d + 1 + 3 * F) F := by
  rw [show 1 + 4 * F = 1 + F + F + F + F by ring, Assn.free_add', Assn.free_add',
    Assn.free_add', Assn.free_add', show d + (1 + F) = d + 1 + F by ring,
    show d + (1 + F + F) = d + 1 + 2 * F by ring, show d + (1 + F + F + F) = d + 1 + 3 * F by ring]

/-- `M.encode` from the number of flags and the four tables. -/
private theorem lpRunSphEnc_join (d : ℕ) (M : NodeMap) :
    Assn.list d [M.F] * Assn.list (d + 1) (mapT0Table M.toMap) *
      Assn.list (d + 1 + M.F) (mapT1Table M.toMap) *
      Assn.list (d + 1 + 2 * M.F) (mapT2Table M.toMap) *
      Assn.list (d + 1 + 3 * M.F) (nodeMapLabEnc M) = Assn.list d M.encode := by
  rw [nodeMap_encode_eq_tables, show M.F :: (mapT0Table M.toMap ++ mapT1Table M.toMap ++
      mapT2Table M.toMap ++ nodeMapLabEnc M) = [M.F] ++ mapT0Table M.toMap ++
      mapT1Table M.toMap ++ mapT2Table M.toMap ++ nodeMapLabEnc M from rfl]
  simp only [Assn.list_append, List.length_append, List.length_singleton, lpRunSphEnc_t0,
    lpRunSphEnc_t1, lpRunSphEnc_t2]
  rw [show d + (1 + M.F) = d + 1 + M.F by ring, show d + (1 + M.F + M.F) = d + 1 + 2 * M.F by ring,
    show d + (1 + M.F + M.F + M.F) = d + 1 + 3 * M.F by ring]

set_option maxHeartbeats 1000000 in
public theorem lpRunSpheresEnc_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresEnc copyP))
    (hcp : Meets w p copyP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunSpheresEncSpec w).withCost fun M _ => lpRunSpheresEncCost M.F) := by
  sep_enter M with h0 h1 h2 h3 hd hw
  dsimp only [lpRunSpheresEncCost]
  simp only [lpRunSphMapTabs]
  have e0 := lpRunSphEnc_t0 M
  have e1 := lpRunSphEnc_t1 M
  have e2 := lpRunSphEnc_t2 M
  have e3 := lpRunSphEnc_lab M
  sep_apply (lpRunSphEnc_free dst M.F)
  sep_apply (show Assn.free dst 1 = Assn.list dst [0] from rfl)
  sep_step
  sep_apply (show Assn.free (dst + 1) M.F = Assn.list (dst + 1) (List.replicate M.F 0) from rfl)
  sep_step from (mapT0Table M.toMap, 0, M.F, List.replicate M.F 0, 0)
  rw [lpRunSphEnc_copy _ _ e0]
  sep_apply (show Assn.free (dst + 1 + M.F) M.F =
    Assn.list (dst + 1 + M.F) (List.replicate M.F 0) from rfl)
  sep_step from (mapT1Table M.toMap, 0, M.F, List.replicate M.F 0, 0)
  rw [lpRunSphEnc_copy _ _ e1]
  sep_apply (show Assn.free (dst + 1 + 2 * M.F) M.F =
    Assn.list (dst + 1 + 2 * M.F) (List.replicate M.F 0) from rfl)
  sep_step from (mapT2Table M.toMap, 0, M.F, List.replicate M.F 0, 0)
  rw [lpRunSphEnc_copy _ _ e2]
  sep_apply (show Assn.free (dst + 1 + 3 * M.F) M.F =
    Assn.list (dst + 1 + 3 * M.F) (List.replicate M.F 0) from rfl)
  sep_step from (nodeMapLabEnc M, 0, M.F, List.replicate M.F 0, 0)
  rw [lpRunSphEnc_copy _ _ e3]
  sep_apply (lpRunSphEnc_join dst M)
  sep_run
  all_goals simp only [lpRunSphMapTabs]
  all_goals sep_entail

end MinorDecomp
