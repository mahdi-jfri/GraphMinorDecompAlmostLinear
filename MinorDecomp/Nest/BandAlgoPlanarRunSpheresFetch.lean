/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLayersCycleProcs
public import MinorDecomp.Nest.BandAlgoPlanarRunBase
import MinorDecomp.Nest.BandAlgoGlueCells
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Copying One List of a CSR Table (`lpRunSpheresFetch`)

Stage (e) of the planar picture program reads single levels of the CSR tables of stage (d): the
top trace of each opening, and the cycle and the trace of each level. The callees want each list
as a table of its own. `lpRunSpheresFetch` copies list `i` of the CSR table (flat list at `pF`,
offsets at `pO`) into a free buffer, in time linear in its length. It reads the two offsets and
calls `layerCopyOff`.

We also prove the facts on CSR offsets that this needs (`lpCsr_offs_getD`, `lpCsr_flat_slice`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

public section

/-- Entry `i` of the CSR offsets is the length of the first `i` lists flattened. -/
theorem lpCsr_offs_getD (Ls : List (List ℕ)) {i : ℕ} (hi : i ≤ Ls.length) :
    (csrListOffs Ls).getD i 0 = (Ls.take i).flatten.length := by
  unfold csrListOffs
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_ofFn]

/-- The first `i + 1` lists flattened: the first `i` lists, then list `i`. -/
theorem lpCsr_take_succ_length (Ls : List (List ℕ)) {i : ℕ} (hi : i < Ls.length) :
    (Ls.take (i + 1)).flatten.length = (Ls.take i).flatten.length + (Ls.getD i []).length := by
  rw [glueFlat_take_succ Ls hi, List.length_append, List.getD_eq_getElem _ _ hi]

/-- The flat list in three pieces around list `i`. -/
theorem lpCsr_flat_split (Ls : List (List ℕ)) {i : ℕ} (hi : i < Ls.length) :
    Ls.flatten = (Ls.take i).flatten ++ Ls.getD i [] ++ (Ls.drop (i + 1)).flatten := by
  have h1 : Ls = Ls.take i ++ [Ls[i]'hi] ++ Ls.drop (i + 1) := by
    rw [← List.take_succ_eq_append_getElem hi, List.take_append_drop]
  conv_lhs => rw [h1]
  rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.getD_eq_getElem _ _ hi]

/-- List `i` cut out of the flat list. -/
theorem lpCsr_flat_slice (Ls : List (List ℕ)) {i : ℕ} (hi : i < Ls.length) :
    (Ls.flatten.drop (Ls.take i).flatten.length).take (Ls.getD i []).length = Ls.getD i [] := by
  rw [lpCsr_flat_split Ls hi, List.append_assoc, List.drop_left, List.take_left]

/-- The flat list is at least as long as the first `i + 1` lists. -/
theorem lpCsr_take_succ_le (Ls : List (List ℕ)) {i : ℕ} (hi : i < Ls.length) :
    (Ls.take i).flatten.length + (Ls.getD i []).length ≤ Ls.flatten.length := by
  have h := congrArg List.length (lpCsr_flat_split Ls hi)
  simp only [List.length_append] at h
  wr_omega

end

@[expose] public section

/-- Copy list `i` of the CSR table `(pF, pO)` to `pDst`, and return its length. -/
wram_def lpRunSpheresFetch (copyP : ℕ) (pF, pO, i, pDst) {
  a := mem[pO + i]
  b := mem[pO + i + 1]
  len := b - a
  r := copyP(pF, a, pDst, 0, len)
  return len
}

/-- Spec of `lpRunSpheresFetch`: the input is the list of lists `Ls` and the index `i`. -/
def lpRunSpheresFetchSpec (w : ℕ) : Spec (List (List ℕ) × ℕ) where
  pre := fun (Ls, i) args =>
    ⨆ (pF : ℕ) (pO : ℕ) (pDst : ℕ),
      ⌜args = [pF, pO, i, pDst] ∧ i < Ls.length ∧
        pF + Ls.flatten.length < 2 ^ w ∧ pO + Ls.length + 1 < 2 ^ w ∧
        pDst + (Ls.getD i []).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pF Ls.flatten * Assn.list pO (csrListOffs Ls) *
      Assn.free pDst (Ls.getD i []).length
  post := fun (Ls, i) args ret =>
    ⨆ (pF : ℕ) (pO : ℕ) (pDst : ℕ),
      ⌜args = [pF, pO, i, pDst] ∧ ret = (Ls.getD i []).length⌝ *
      Assn.list pF Ls.flatten * Assn.list pO (csrListOffs Ls) *
      Assn.list pDst (Ls.getD i [])

/-- Time of `lpRunSpheresFetch`. -/
def lpRunSpheresFetchCost (len : ℕ) : ℕ := 45 * len + 60

end

public theorem lpRunSpheresFetch_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (lpRunSpheresFetch copyP))
    (hcp : Meets w p copyP ((layerCopyOffSpec w).withCost fun x _ => 45 * x.2.2.1 + 20)) :
    Meets w p fn ((lpRunSpheresFetchSpec w).withCost fun x _ =>
      lpRunSpheresFetchCost (x.1.getD x.2 []).length) := by
  sep_enter ⟨Ls, i⟩ with hi hpF hpO hpD hw1
  dsimp only [lpRunSpheresFetchCost]
  have hoL : (csrListOffs Ls).length = Ls.length + 1 := by simp [csrListOffs]
  have hlt1 : i < (csrListOffs Ls).length := by wr_omega
  have hlt2 : i + 1 < (csrListOffs Ls).length := by wr_omega
  have hs : (csrListOffs Ls)[i]'hlt1 = (Ls.take i).flatten.length := by
    rw [← List.getD_eq_getElem _ 0 hlt1]
    exact lpCsr_offs_getD Ls (Nat.le_of_lt hi)
  have he : (csrListOffs Ls)[i + 1]'hlt2 =
      (Ls.take i).flatten.length + (Ls.getD i []).length := by
    rw [← List.getD_eq_getElem _ 0 hlt2, lpCsr_offs_getD Ls (Nat.succ_le_of_lt hi)]
    exact lpCsr_take_succ_length Ls hi
  have hsub : (Ls.take i).flatten.length + (Ls.getD i []).length -
      (Ls.take i).flatten.length = (Ls.getD i []).length := by wr_omega
  have hle := lpCsr_take_succ_le Ls hi
  have hfree : Assn.free pDst (Ls.getD i []).length =
      Assn.list pDst (List.replicate (Ls.getD i []).length 0) := by simp [Assn.free]
  have hcopy : (List.replicate (Ls.getD i []).length 0).take 0 ++
      (Ls.flatten.drop (Ls.take i).flatten.length).take (Ls.getD i []).length ++
      (List.replicate (Ls.getD i []).length 0).drop (0 + (Ls.getD i []).length) =
      Ls.getD i [] := by
    rw [lpCsr_flat_slice Ls hi]; simp
  sep_apply hfree
  sep_step; (try subst a); rw [hs]
  sep_step; (try subst b); rw [he]
  sep_step; (try subst len); rw [hsub]
  sep_step from (Ls.flatten, (Ls.take i).flatten.length, (Ls.getD i []).length,
    List.replicate (Ls.getD i []).length 0, 0)
  rw [hcopy]
  sep_run

end MinorDecomp
