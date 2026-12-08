/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGluePlanarSphere
public import MinorDecomp.Nest.L107ChildPeelLabN
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The sphere words of the child cylinder entry

The child cylinder entry `letterChildCyl` of the letter programs hands the words of the sphere of
the opening to `l107ChildCylCore`. The letter programs keep this sphere as tables: the map as its
three flag tables and its label codes, the cells in CSR form, the chord table, and the level
cycles and traces in CSR form. The packing procedure `lpPackSphereWords` writes the words from
such tables, but it reads the map as its words `M.encode`, and it reads the pointers to the
tables from a table of `18` words and seven sizes from a table of `7` words.

This file gives two procedures.

1. `letterChildCylMapW` writes `M.encode` from the four tables of the map
   (`nodeMap_encode_eq_tables`): the number of flags, then the three flag tables and the label
   codes, by four calls to `copy`.
2. `letterChildCylSphW` calls it, writes the two tables that `lpPackSphereWords` reads, and calls
   `lpPackSphereWords`. The chord table of the program may be longer than ten words per cell, so
   only its first `10 * sp.cells.length` words are handed on.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall

/-! ## 1. `letterChildCylMapW`: the words of a map from its tables -/

@[expose] public section

/-- Write `M.encode` at `pM` from the tables of `M` at `pT0`, `pT1`, `pT2` and `pLb`
(`nF = M.F`). -/
wram_def letterChildCylMapW (copyP : ℕ) (pT0, pT1, pT2, pLb, nF, pM) {
  mem[pM + 0] := nF
  z := copyP(pT0, pM + 1, nF)
  z := copyP(pT1, pM + 1 + nF, nF)
  z := copyP(pT2, pM + 1 + 2 * nF, nF)
  z := copyP(pLb, pM + 1 + 3 * nF, nF)
  return 0
}

/-- Spec of `letterChildCylMapW`: the four tables of `M` stay, and the free cells at `pM` get
`M.encode`. -/
def letterChildCylMapWSpec (w : ℕ) : Spec NodeMap where
  pre := fun M args => ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pM : ℕ),
    ⌜args = [pT0, pT1, pT2, pLb, M.F, pM] ∧ pM + 1 + 4 * M.F < 2 ^ w ∧ 10 < 2 ^ w⌝ *
    Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
    Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLb (nodeMapLabEnc M) *
    Assn.free pM (1 + 4 * M.F)
  post := fun M args v => ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pM : ℕ),
    ⌜args = [pT0, pT1, pT2, pLb, M.F, pM] ∧ v = 0⌝ *
    Assn.list pT0 (mapT0Table M.toMap) * Assn.list pT1 (mapT1Table M.toMap) *
    Assn.list pT2 (mapT2Table M.toMap) * Assn.list pLb (nodeMapLabEnc M) *
    Assn.list pM M.encode

/-- The time of `letterChildCylMapW`. -/
def letterChildCylMapWCost (F : ℕ) : ℕ := 68 * F + 150

end

public section

/-- `letterChildCylMapW` meets its spec, when `copy` meets its spec. -/
theorem letterChildCylMapW_meets {w : ℕ} {p : Program} {fn copyP : ℕ}
    (hp : p.procs[fn]? = some (letterChildCylMapW copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p fn ((letterChildCylMapWSpec w).withCost fun M _ => letterChildCylMapWCost M.F) := by
  sep_enter M with hfit hw10
  have h0 := mapT0Table_length M.toMap
  have h1 := mapT1Table_length M.toMap
  have h2 := mapT2Table_length M.toMap
  have h3 : (nodeMapLabEnc M).length = M.F := by simp [nodeMapLabEnc]
  sep_apply (show Assn.free pM (1 + 4 * M.F) =
      (pM ↦ 0) * Assn.list (pM + 1) (List.replicate M.F 0) *
      Assn.list (pM + 1 + M.F) (List.replicate M.F 0) *
      Assn.list (pM + 1 + 2 * M.F) (List.replicate M.F 0) *
      Assn.list (pM + 1 + 3 * M.F) (List.replicate M.F 0) by
    rw [show 1 + 4 * M.F = (M.F + (M.F + (M.F + M.F))) + 1 by wr_omega, Assn.free_succ,
      Assn.free_add, Assn.free_add, Assn.free_add, Assn.free,
      show pM + 1 + M.F + M.F = pM + 1 + 2 * M.F by wr_omega,
      show pM + 1 + 2 * M.F + M.F = pM + 1 + 3 * M.F by wr_omega]
    simp only [mul_assoc])
  sep_step
  sep_step from (mapT0Table M.toMap, List.replicate M.F 0)
  sep_step from (mapT1Table M.toMap, List.replicate M.F 0)
  sep_step from (mapT2Table M.toMap, List.replicate M.F 0)
  sep_step from (nodeMapLabEnc M, List.replicate M.F 0)
  sep_apply (show (pM ↦ M.F) * Assn.list (pM + 1) (mapT0Table M.toMap) *
      Assn.list (pM + 1 + M.F) (mapT1Table M.toMap) *
      Assn.list (pM + 1 + 2 * M.F) (mapT2Table M.toMap) *
      Assn.list (pM + 1 + 3 * M.F) (nodeMapLabEnc M) = Assn.list pM M.encode by
    rw [nodeMap_encode_eq_tables, Assn.list_cons, Assn.list_append, Assn.list_append,
      Assn.list_append]
    simp only [List.length_append, h0, h1, h2]
    rw [show pM + 1 + (M.F + M.F) = pM + 1 + 2 * M.F by wr_omega,
      show pM + 1 + (M.F + M.F + M.F) = pM + 1 + 3 * M.F by wr_omega]
    simp only [mul_assoc])
  dsimp only [letterChildCylMapWCost]
  sep_run

end

/-! ## 2. `letterChildCylSphW`: the words of the sphere from its tables -/

@[expose] public section

/-- Write the words `lpSphereWords sp` of a sphere from its tables. The map words go at `pW`, the
pointer table of `lpPackSphereWords` at `pW + 1 + 4 * nF` and its size table just after, and the
words of the sphere after these. Returns the number of words of the sphere. -/
wram_def letterChildCylSphW (mapW packP : ℕ)
    (pT0, pT1, pT2, pLb, nF, pPorts, nPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB,
      pCh, nc, fOpen, fOut, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO, nD, nGam, pW) {
  z := mapW(pT0, pT1, pT2, pLb, nF, pW)
  pS := pW + 1 + 4 * nF
  mem[pS + 0] := pW
  mem[pS + 1] := pPorts
  mem[pS + 2] := pFace
  mem[pS + 3] := pPF
  mem[pS + 4] := pPO
  mem[pS + 5] := pVF
  mem[pS + 6] := pVO
  mem[pS + 7] := pEF
  mem[pS + 8] := pEO
  mem[pS + 9] := pFA
  mem[pS + 10] := pFB
  mem[pS + 11] := pCh
  mem[pS + 12] := pDvF
  mem[pS + 13] := pDvO
  mem[pS + 14] := pDeF
  mem[pS + 15] := pDeO
  mem[pS + 16] := pGfF
  mem[pS + 17] := pGfO
  mem[pS + 18] := 1 + 4 * nF
  mem[pS + 19] := fOpen
  mem[pS + 20] := fOut
  mem[pS + 21] := nPorts
  mem[pS + 22] := nc
  mem[pS + 23] := nD
  mem[pS + 24] := nGam
  r := packP(pS, pS + 18, pS + 25)
  return r
}

/-- What `letterChildCylSphW` needs of the sphere, of its chord table and of the pointers: the
face lists have one entry per cell, the chord table has ten words per cell and reads the chords
on all pairs of terminals of a cell, and every table fits in words of size `w`. -/
def LetterChildCylSphOk (w : ℕ) (sp : PlanarSphereDet) (chTab : List ℕ)
    (pPorts pFace pPF pPO pVF pVO pEF pEO pFA pFB pCh pDvF pDvO pDeF pDeO pGfF pGfO : ℕ) :
    Prop :=
  let pL := sp.cells.map Cell.ports
  let vL := sp.cells.map Cell.verts
  let eL := sp.cells.map Cell.edges
  let dvL := sp.D.map Cycle.verts
  let deL := sp.D.map Cycle.edges
  sp.faceAs.length = sp.cells.length ∧ sp.faceBs.length = sp.cells.length ∧
    10 * sp.cells.length ≤ chTab.length ∧
    (∀ k < sp.cells.length, ∀ a ∈ (sp.cells.getD k emptyCell).ports,
      ∀ b ∈ (sp.cells.getD k emptyCell).ports, lpChordLookup10 chTab k a b = sp.chord k a b) ∧
    pPorts + sp.ports.length < 2 ^ w ∧ pFace + sp.cells.length < 2 ^ w ∧
    pPF + pL.flatten.length < 2 ^ w ∧ pPO + sp.cells.length + 1 < 2 ^ w ∧
    pVF + vL.flatten.length < 2 ^ w ∧ pVO + sp.cells.length + 1 < 2 ^ w ∧
    pEF + eL.flatten.length < 2 ^ w ∧ pEO + sp.cells.length + 1 < 2 ^ w ∧
    pFA + sp.faceAs.length < 2 ^ w ∧ pFB + sp.faceBs.length < 2 ^ w ∧
    pCh + 10 * sp.cells.length < 2 ^ w ∧
    pDvF + dvL.flatten.length < 2 ^ w ∧ pDvO + sp.D.length + 1 < 2 ^ w ∧
    pDeF + deL.flatten.length < 2 ^ w ∧ pDeO + sp.D.length + 1 < 2 ^ w ∧
    pGfF + sp.Γ.flatten.length < 2 ^ w ∧ pGfO + sp.Γ.length + 1 < 2 ^ w

/-- The cells that `letterChildCylSphW` writes, from `pW`: the map words, the two tables of
`lpPackSphereWords`, and the words of the sphere. -/
def letterChildCylSphSpace (sp : PlanarSphereDet) : ℕ :=
  1 + 4 * sp.M.F + 25 + (lpSphereWords sp).length

/-- Spec of `letterChildCylSphW`: the tables stay, the free cells at `pW` get the words of the
sphere after `1 + 4 * sp.M.F + 25` cells of scratch, and the result is the number of words. -/
noncomputable def letterChildCylSphWSpec (w : ℕ) : Spec (PlanarSphereDet × List ℕ) where
  pre := fun (sp, chTab) args =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pPorts : ℕ) (pFace : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ) (pDvF : ℕ)
      (pDvO : ℕ) (pDeF : ℕ) (pDeO : ℕ) (pGfF : ℕ) (pGfO : ℕ) (pW : ℕ),
      ⌜args = [pT0, pT1, pT2, pLb, sp.M.F, pPorts, sp.ports.length, pFace, pPF, pPO, pVF, pVO,
          pEF, pEO, pFA, pFB, pCh, sp.cells.length, sp.fOpen, sp.fOut, pDvF, pDvO, pDeF, pDeO,
          pGfF, pGfO, sp.D.length, sp.Γ.length, pW] ∧
        LetterChildCylSphOk w sp chTab pPorts pFace pPF pPO pVF pVO pEF pEO pFA pFB pCh pDvF
          pDvO pDeF pDeO pGfF pGfO ∧
        pW + letterChildCylSphSpace sp < 2 ^ w ∧ 10 < 2 ^ w⌝ *
      Assn.list pT0 (mapT0Table sp.M.toMap) * Assn.list pT1 (mapT1Table sp.M.toMap) *
      Assn.list pT2 (mapT2Table sp.M.toMap) * Assn.list pLb (nodeMapLabEnc sp.M) *
      Assn.list pPorts sp.ports * Assn.list pFace (sp.cells.map Cell.face) *
      Assn.list pPF (sp.cells.map Cell.ports).flatten *
      Assn.list pPO (csrListOffs (sp.cells.map Cell.ports)) *
      Assn.list pVF (sp.cells.map Cell.verts).flatten *
      Assn.list pVO (csrListOffs (sp.cells.map Cell.verts)) *
      Assn.list pEF (sp.cells.map Cell.edges).flatten *
      Assn.list pEO (csrListOffs (sp.cells.map Cell.edges)) *
      Assn.list pFA sp.faceAs * Assn.list pFB sp.faceBs * Assn.list pCh chTab *
      Assn.list pDvF (sp.D.map Cycle.verts).flatten *
      Assn.list pDvO (csrListOffs (sp.D.map Cycle.verts)) *
      Assn.list pDeF (sp.D.map Cycle.edges).flatten *
      Assn.list pDeO (csrListOffs (sp.D.map Cycle.edges)) *
      Assn.list pGfF sp.Γ.flatten * Assn.list pGfO (csrListOffs sp.Γ) *
      Assn.free pW (letterChildCylSphSpace sp)
  post := fun (sp, chTab) args v =>
    ⨆ (pT0 : ℕ) (pT1 : ℕ) (pT2 : ℕ) (pLb : ℕ) (pPorts : ℕ) (pFace : ℕ) (pPF : ℕ) (pPO : ℕ)
      (pVF : ℕ) (pVO : ℕ) (pEF : ℕ) (pEO : ℕ) (pFA : ℕ) (pFB : ℕ) (pCh : ℕ) (pDvF : ℕ)
      (pDvO : ℕ) (pDeF : ℕ) (pDeO : ℕ) (pGfF : ℕ) (pGfO : ℕ) (pW : ℕ),
      ⌜args = [pT0, pT1, pT2, pLb, sp.M.F, pPorts, sp.ports.length, pFace, pPF, pPO, pVF, pVO,
          pEF, pEO, pFA, pFB, pCh, sp.cells.length, sp.fOpen, sp.fOut, pDvF, pDvO, pDeF, pDeO,
          pGfF, pGfO, sp.D.length, sp.Γ.length, pW] ∧ v = (lpSphereWords sp).length⌝ *
      Assn.list pT0 (mapT0Table sp.M.toMap) * Assn.list pT1 (mapT1Table sp.M.toMap) *
      Assn.list pT2 (mapT2Table sp.M.toMap) * Assn.list pLb (nodeMapLabEnc sp.M) *
      Assn.list pPorts sp.ports * Assn.list pFace (sp.cells.map Cell.face) *
      Assn.list pPF (sp.cells.map Cell.ports).flatten *
      Assn.list pPO (csrListOffs (sp.cells.map Cell.ports)) *
      Assn.list pVF (sp.cells.map Cell.verts).flatten *
      Assn.list pVO (csrListOffs (sp.cells.map Cell.verts)) *
      Assn.list pEF (sp.cells.map Cell.edges).flatten *
      Assn.list pEO (csrListOffs (sp.cells.map Cell.edges)) *
      Assn.list pFA sp.faceAs * Assn.list pFB sp.faceBs * Assn.list pCh chTab *
      Assn.list pDvF (sp.D.map Cycle.verts).flatten *
      Assn.list pDvO (csrListOffs (sp.D.map Cycle.verts)) *
      Assn.list pDeF (sp.D.map Cycle.edges).flatten *
      Assn.list pDeO (csrListOffs (sp.D.map Cycle.edges)) *
      Assn.list pGfF sp.Γ.flatten * Assn.list pGfO (csrListOffs sp.Γ) *
      Assn.block pW (1 + 4 * sp.M.F + 25) *
      Assn.list (pW + 1 + 4 * sp.M.F + 25) (lpSphereWords sp)

/-- The time of `letterChildCylSphW`. -/
def letterChildCylSphWCost (sp : PlanarSphereDet) : ℕ :=
  500 * (lpSphereWords sp).length + 1500

end

public section

/-- The lookups of `lpChordLookup10` on the cells below `N` read only the first `10 * N` words of
the table. -/
theorem letterChildCyl_lookup10_take (tbl : List ℕ) {N k : ℕ} (hk : k < N) (a b : ℕ) :
    lpChordLookup10 (tbl.take (10 * N)) k a b = lpChordLookup10 tbl k a b := by
  have key : ∀ j < 10, (tbl.take (10 * N)).getD (10 * k + j) 0 = tbl.getD (10 * k + j) 0 := by
    intro j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left (by wr_omega)]
  have k0 := key 0 (by wr_omega)
  simp only [Nat.add_zero] at k0
  unfold lpChordLookup10
  simp only [k0, key 1 (by wr_omega), key 2 (by wr_omega), key 3 (by wr_omega), key 4 (by wr_omega),
    key 5 (by wr_omega), key 6 (by wr_omega), key 7 (by wr_omega), key 8 (by wr_omega), key 9 (by wr_omega)]

/-- Two lists side by side are a block of their total length. -/
theorem letterChildCyl_list_list_le_block {a b n : ℕ} {l₁ l₂ : List ℕ} (hb : b = a + l₁.length)
    (hn : n = l₁.length + l₂.length) :
    Assn.list a l₁ * Assn.list b l₂ ≤ Assn.block a n := by
  rw [hb, ← Assn.list_append]
  exact Assn.list_le_block (by simp [hn])

/-- A list and a block just after it are a block of their total length. -/
theorem letterChildCyl_list_block_le_block {a b n m : ℕ} {l : List ℕ} (hb : b = a + l.length)
    (hm : m = l.length + n) :
    Assn.list a l * Assn.block b n ≤ Assn.block a m := by
  rw [hb, hm, Assn.block_add]
  exact mul_le_mul' (Assn.list_le_block rfl) le_rfl

/-- Twenty-five cells in a row are a list of `18` words and a list of `7` words. -/
theorem letterChildCyl_cells25 (a x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
    x18 x19 x20 x21 x22 x23 x24 : ℕ) :
    (a ↦ x0) * (a + 1 ↦ x1) * (a + 2 ↦ x2) * (a + 3 ↦ x3) * (a + 4 ↦ x4) * (a + 5 ↦ x5) *
    (a + 6 ↦ x6) * (a + 7 ↦ x7) * (a + 8 ↦ x8) * (a + 9 ↦ x9) * (a + 10 ↦ x10) * (a + 11 ↦ x11) *
    (a + 12 ↦ x12) * (a + 13 ↦ x13) * (a + 14 ↦ x14) * (a + 15 ↦ x15) * (a + 16 ↦ x16) *
    (a + 17 ↦ x17) * (a + 18 ↦ x18) * (a + 19 ↦ x19) * (a + 20 ↦ x20) * (a + 21 ↦ x21) *
    (a + 22 ↦ x22) * (a + 23 ↦ x23) * (a + 24 ↦ x24) =
    Assn.list a [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17] *
    Assn.list (a + 18) [x18, x19, x20, x21, x22, x23, x24] := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc, mul_assoc]

/-- Twenty-five free cells, one by one. -/
theorem letterChildCyl_free25 (a : ℕ) :
    Assn.free a 25 =
    (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) *
      (a + 5 ↦ 0) * (a + 6 ↦ 0) * (a + 7 ↦ 0) * (a + 8 ↦ 0) * (a + 9 ↦ 0) *
      (a + 10 ↦ 0) * (a + 11 ↦ 0) * (a + 12 ↦ 0) * (a + 13 ↦ 0) *
      (a + 14 ↦ 0) * (a + 15 ↦ 0) * (a + 16 ↦ 0) * (a + 17 ↦ 0) *
      (a + 18 ↦ 0) * (a + 19 ↦ 0) * (a + 20 ↦ 0) * (a + 21 ↦ 0) *
      (a + 22 ↦ 0) * (a + 23 ↦ 0) * (a + 24 ↦ 0) := by
  simp only [Assn.free, List.replicate, Assn.list_cons, Assn.list_nil, mul_one, Nat.add_assoc,
    mul_assoc]

set_option maxHeartbeats 2000000 in
/-- `letterChildCylSphW` meets its spec, when `letterChildCylMapW` and `lpPackSphereWords` meet
theirs. The map words take `1 + 4 * sp.M.F` cells and the two tables `25` cells, and all of them
end as one block. -/
theorem letterChildCylSphW_meets {w : ℕ} {p : Program} {fn mapW packP : ℕ}
    (hp : p.procs[fn]? = some (letterChildCylSphW mapW packP))
    (hmapW : Meets w p mapW
      ((letterChildCylMapWSpec w).withCost fun M _ => letterChildCylMapWCost M.F))
    (hpack : Meets w p packP
      ((lpPackSphereWordsSpec w).withCost fun x _ => lpPackSphereWordsCost x.sp)) :
    Meets w p fn ((letterChildCylSphWSpec w).withCost fun x _ => letterChildCylSphWCost x.1) := by
  sep_enter ⟨sp, chTab⟩ with hok hfit hw10
  obtain ⟨hFA, hFB, hch10, hagree, hfPo, hfFc, hfPF, hfPO, hfVF, hfVO, hfEF, hfEO, hfFA, hfFB,
    hfCh, hfDvF, hfDvO, hfDeF, hfDeO, hfGfF, hfGfO⟩ := hok
  have hW := lpSphereWords_length_decomp sp
  have hME := glueNodeMap_encode_length sp.M
  dsimp only [letterChildCylSphSpace, letterChildCylSphWCost,
    lpPackSphereWordsCost, letterChildCylMapWCost] at *
  sep_apply (show Assn.free pW (1 + 4 * sp.M.F + 25 + (lpSphereWords sp).length) =
      Assn.free pW (1 + 4 * sp.M.F) * Assn.free (pW + 1 + 4 * sp.M.F) 25 *
      Assn.free (pW + 1 + 4 * sp.M.F + 25) (lpSphereWords sp).length by
    rw [Assn.free_add', Assn.free_add', show pW + (1 + 4 * sp.M.F) = pW + 1 + 4 * sp.M.F by wr_omega,
      show pW + (1 + 4 * sp.M.F + 25) = pW + 1 + 4 * sp.M.F + 25 by wr_omega])
  sep_step from sp.M
  sep_apply (letterChildCyl_free25 (pW + 1 + 4 * sp.M.F))
  iterate 26 sep_step
  sep_apply (letterChildCyl_cells25 (pW + 1 + 4 * sp.M.F) pW pPorts pFace pPF pPO pVF pVO pEF pEO
    pFA pFB pCh pDvF pDvO pDeF pDeO pGfF pGfO (1 + 4 * sp.M.F) sp.fOpen sp.fOut sp.ports.length
    sp.cells.length sp.D.length sp.Γ.length)
  have htl : (chTab.take (10 * sp.cells.length)).length = 10 * sp.cells.length := by
    simp only [List.length_take]; wr_omega
  have hsplit : Assn.list pCh chTab = Assn.list pCh (chTab.take (10 * sp.cells.length)) *
      Assn.list (pCh + 10 * sp.cells.length) (chTab.drop (10 * sp.cells.length)) := by
    have h := Assn.list_append pCh (chTab.take (10 * sp.cells.length))
      (chTab.drop (10 * sp.cells.length))
    rwa [List.take_append_drop, htl] at h
  sep_apply hsplit
  sep_apply (show Assn.list (pW + 1 + 4 * sp.M.F + 18) [1 + 4 * sp.M.F, sp.fOpen, sp.fOut,
      sp.ports.length, sp.cells.length, sp.D.length, sp.Γ.length] =
      Assn.list (pW + 1 + 4 * sp.M.F + 18) [sp.M.encode.length, sp.fOpen, sp.fOut,
      sp.ports.length, sp.cells.length, sp.D.length, sp.Γ.length] by rw [hME])
  have hagree' : ∀ k < sp.cells.length, ∀ a ∈ (sp.cells.getD k emptyCell).ports,
      ∀ b ∈ (sp.cells.getD k emptyCell).ports,
        lpChordLookup10 (chTab.take (10 * sp.cells.length)) k a b = sp.chord k a b :=
    fun k hk a ha b hb => (letterChildCyl_lookup10_take chTab hk a b).trans (hagree k hk a ha b hb)
  have hPO : (csrListOffs (sp.cells.map Cell.ports)).length = sp.cells.length + 1 := by
    simp [csrListOffs]
  have hVO : (csrListOffs (sp.cells.map Cell.verts)).length = sp.cells.length + 1 := by
    simp [csrListOffs]
  have hEO : (csrListOffs (sp.cells.map Cell.edges)).length = sp.cells.length + 1 := by
    simp [csrListOffs]
  have hDvO : (csrListOffs (sp.D.map Cycle.verts)).length = sp.D.length + 1 := by
    simp [csrListOffs]
  have hDeO : (csrListOffs (sp.D.map Cycle.edges)).length = sp.D.length + 1 := by
    simp [csrListOffs]
  have hGfO : (csrListOffs sp.Γ).length = sp.Γ.length + 1 := by
    simp [csrListOffs]
  sep_words
  sep_step from (⟨sp, chTab.take (10 * sp.cells.length), pW, pPorts, pFace, pPF, pPO, pVF, pVO,
    pEF, pEO, pFA, pFB, pCh, pDvF, pDvO, pDeF, pDeO, pGfF, pGfO⟩ : PackSphereWordsInput)
  sep_apply hsplit.symm
  sep_apply (letterChildCyl_list_list_le_block (a := pS) (n := 25)
    (l₁ := [pW, pPorts, pFace, pPF, pPO, pVF, pVO, pEF, pEO, pFA, pFB, pCh, pDvF, pDvO, pDeF,
      pDeO, pGfF, pGfO])
    (l₂ := [sp.M.encode.length, sp.fOpen, sp.fOut, sp.ports.length, sp.cells.length,
      sp.D.length, sp.Γ.length]) (by simp) (by simp))
  sep_apply (letterChildCyl_list_block_le_block (a := pW) (l := sp.M.encode)
    (b := pS) (n := 25) (m := 1 + 4 * sp.M.F + 25) (by wr_omega) (by wr_omega))
  sep_run
end

end MinorDecomp
