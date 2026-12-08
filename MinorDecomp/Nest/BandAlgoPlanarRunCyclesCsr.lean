/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesDefs
public import MinorDecomp.Nest.BandAlgoGlueOuter
import MinorDecomp.Wram.FastArithHook

/-!
# Filling a CSR Table One List at a Time (`BandAlgoPlanarRunCyclesCsr`)

Stage (d) writes the level cycles and their traces into CSR tables, one level at a time. A table
holds the lists `Ls` written so far: their concatenation, then zeros, and their offsets, then
zeros (`lpCsrTab`). This file gives the list facts that one step uses: the last offset is the
length of the concatenation (`lpCsr_offs_getElem`), writing the next offset gives the offsets of
`Ls ++ [X]` (`lpCsr_offs_set`), and writing `X` after the concatenation gives the concatenation of
`Ls ++ [X]` (`lpCsr_flat_snoc`). At the start the table is all zeros (`lpCsrTab_nil`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep

public section

theorem lpCsr_offs_snoc (Ls : List (List ℕ)) (X : List ℕ) :
    csrListOffs (Ls ++ [X]) = csrListOffs Ls ++ [Ls.flatten.length + X.length] := by
  rw [csrListOffs_eq_lcOffsPref, csrListOffs_eq_lcOffsPref, lcOffsPref_append]
  simp

theorem lpCsr_offs_length (Ls : List (List ℕ)) : (csrListOffs Ls).length = Ls.length + 1 := by
  simp [csrListOffs]

theorem lpCsr_offs_getElem (Ls : List (List ℕ)) (k : ℕ)
    (h : Ls.length < (csrListOffs Ls ++ List.replicate k 0).length) :
    (csrListOffs Ls ++ List.replicate k 0)[Ls.length]'h = Ls.flatten.length := by
  rw [List.getElem_append_left (by rw [lpCsr_offs_length]; wr_omega)]
  unfold csrListOffs
  rw [List.getElem_ofFn]
  simp

theorem lpCsr_offs_set (Ls : List (List ℕ)) (X : List ℕ) (k : ℕ) (hk : 0 < k) :
    (csrListOffs Ls ++ List.replicate k 0).set (Ls.length + 1)
        (Ls.flatten.length + X.length) =
      csrListOffs (Ls ++ [X]) ++ List.replicate (k - 1) 0 := by
  rw [lpCsr_offs_snoc]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by wr_omega⟩
  rw [List.replicate_succ, List.set_append_right _ _ (by simp [lpCsr_offs_length]),
    lpCsr_offs_length, Nat.sub_self, List.set_cons_zero]
  simp

theorem lpCsr_flat_snoc (Ls : List (List ℕ)) (X : List ℕ) (cap : ℕ) :
    Ls.flatten ++ X ++ List.replicate (cap - Ls.flatten.length - X.length) 0 =
      (Ls ++ [X]).flatten ++ List.replicate (cap - (Ls ++ [X]).flatten.length) 0 := by
  simp [Nat.sub_sub]

theorem lpCsrTab_nil (pF pO cap nLev : ℕ) :
    Assn.free pF cap * Assn.free pO (nLev + 1) = lpCsrTab pF pO cap nLev [] := by
  unfold lpCsrTab
  simp [Assn.free, csrListOffs, List.replicate_succ]

end

end MinorDecomp
