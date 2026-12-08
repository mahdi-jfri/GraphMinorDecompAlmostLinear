module

public import MinorDecomp.Surface.PasteProg
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The paste into a cell, with the words of its output

The program of Lemma 10.8 pastes the renditions of the two children into the two holes of a disk
(`pasteEntrySpec`, Lemma 10.2 and Lemma 10.8). It uses the program
of the paste into a cell of Lemma 10.1 (`cellPasteMod`). The specification of that program
(`cellPasteSpec`) says what the output is up to the faces of its cells. The program of Lemma 10.8
also needs the map of the output, to show that the closed vortex disks stay disjoint
(`Rendition.ClosedVortexDisksDisjoint`). This file proves that the same program writes the words
`cellPasteWords idx cs₀ cs_c` for corners `cs₀` and `cs_c` of the two boundary cycles
(`IsCellPasteWords`, `l108CellSpec`). The proofs are those of `pcPasteBack_meets` and
`pcPaste_meets` with this stronger post.

* `l108Back_meets`: `pcPasteBack` meets `l108BackSpec`.
* `l108Paste_meets`: `pcPaste` meets `l108CellSpec w 10000`.
* `cellPasteMod_meetsW`: in a program that places `cellPasteMod`, the entry `"pc:paste"` meets
  `l108CellSpec w 10000`.
-/

@[expose] public section

namespace MinorDecomp
open WordRAM WordRAM.Sep WordRAM.Std

/-- `out` is the words of the paste on `idx` for some corners `cs₀` of the face of the cell, at
which its terminals appear in order, and some such corners `cs_c` of the outer face of the child. -/
def IsCellPasteWords (idx : CellPasteIdx) (out : List ℕ) : Prop :=
  ∃ cs₀ cs_c : List ℕ, idx.R.map.IsRimCornersAt idx.cell.face idx.cell.ports cs₀ ∧
    idx.child.map.IsRimCornersAt idx.child.outer idx.cell.ports cs_c ∧
    out = cellPasteWords idx cs₀ cs_c

/-- `cellPasteSpec` with the words of the output (`IsCellPasteWords`). -/
def l108CellSpec (w c : ℕ) : Spec CellPasteIdx where
  pre := fun idx args => ⨆ (rPtr : ℕ) (zPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, zPtr, idx.Z.length, bPtr, idx.B.encode.length,
        vPtr, idx.vEmb.length, ePtr, idx.eEmb.length, hp] ∧
      CellPastePre idx ∧
      rPtr + idx.R.words.length < 2 ^ w ∧ zPtr + idx.Z.length < 2 ^ w ∧
      bPtr + idx.B.encode.length < 2 ^ w ∧ vPtr + idx.vEmb.length < 2 ^ w ∧
      ePtr + idx.eEmb.length < 2 ^ w ∧ hp + idx.cost c + idx.rem < 2 ^ w⌝ *
    Assn.list rPtr idx.R.words * Assn.list zPtr idx.Z * Assn.list bPtr idx.B.encode *
    Assn.list vPtr idx.vEmb * Assn.list ePtr idx.eEmb *
    Assn.free hp (idx.cost c + idx.rem) * $ (idx.cost c : ℤ)
  post := fun idx args v =>
    ⨆ (rPtr : ℕ) (zPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ) (outPtr : ℕ)
      (out : List ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, zPtr, idx.Z.length, bPtr, idx.B.encode.length,
        vPtr, idx.vEmb.length, ePtr, idx.eEmb.length, hp] ∧
      hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧ v ≤ hp + idx.cost c ∧
      IsCellPasteWords idx out⌝ *
    Assn.list rPtr idx.R.words * Assn.list zPtr idx.Z * Assn.list bPtr idx.B.encode *
    Assn.list vPtr idx.vEmb * Assn.list ePtr idx.eEmb *
    (hp ↦ outPtr) * (hp + 1 ↦ out.length) * Assn.block (hp + 2) (outPtr - (hp + 2)) *
    Assn.list outPtr out * Assn.block (outPtr + out.length) (v - (outPtr + out.length)) *
    Assn.free v idx.rem

/-- `pcBackSpec` with the words of the output (`IsCellPasteWords`). -/
def l108BackSpec (w : ℕ) : Spec CellPasteIdx where
  pre := fun idx args => ⨆ (rPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, bPtr, idx.B.encode.length, vPtr,
        idx.vEmb.length, ePtr, idx.eEmb.length, hp, idx.R.map.F, idx.R.cells.length,
        4 * idx.R.map.F + 2 + ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length,
        idx.cell.ports.length, idx.cell.face, idx.cell.ports.foldl max 0, idx.child.map.F,
        idx.B.outer, idx.B.cells.length] ∧ CellPastePre idx ∧
      rPtr + idx.R.words.length < 2 ^ w ∧ bPtr + idx.B.encode.length < 2 ^ w ∧
      vPtr + idx.vEmb.length < 2 ^ w ∧ ePtr + idx.eEmb.length < 2 ^ w ∧
      hp + idx.cost 10000 + idx.rem < 2 ^ w⌝ *
    Assn.list rPtr idx.R.words * Assn.list bPtr idx.B.encode * Assn.list vPtr idx.vEmb *
    Assn.list ePtr idx.eEmb * Assn.free hp (idx.cost 10000 + idx.rem)
  post := fun idx args v => ⨆ (rPtr : ℕ) (bPtr : ℕ) (vPtr : ℕ) (ePtr : ℕ) (hp : ℕ)
      (outPtr : ℕ) (out : List ℕ),
    ⌜args = [rPtr, idx.R.words.length, idx.i₀, bPtr, idx.B.encode.length, vPtr,
        idx.vEmb.length, ePtr, idx.eEmb.length, hp, idx.R.map.F, idx.R.cells.length,
        4 * idx.R.map.F + 2 + ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length,
        idx.cell.ports.length, idx.cell.face, idx.cell.ports.foldl max 0, idx.child.map.F,
        idx.B.outer, idx.B.cells.length] ∧ hp + 2 ≤ outPtr ∧ outPtr + out.length ≤ v ∧
      v ≤ hp + idx.cost 10000 ∧ IsCellPasteWords idx out⌝ *
    Assn.list rPtr idx.R.words * Assn.list bPtr idx.B.encode * Assn.list vPtr idx.vEmb *
    Assn.list ePtr idx.eEmb * (hp ↦ outPtr) * (hp + 1 ↦ out.length) *
    Assn.block (hp + 2) (outPtr - (hp + 2)) * Assn.list outPtr out *
    Assn.block (outPtr + out.length) (v - (outPtr + out.length)) * Assn.free v idx.rem

attribute [local irreducible] surfCount surfMarkAt surfWalkAt NodeMap.rimFold NodeMap.pasteInLN
  NodeMap.pasteInRN surfHostOut surfChildOut surfMapOut cellPasteWords surfDictKey in
set_option maxHeartbeats 2000000 in
theorem l108Back_meets {w : ℕ} {p : Program} {f dict prepAt tail : ℕ}
    (hp : p.procs[f]? = some (pcPasteBack dict prepAt tail))
    (hdict : Meets w p dict ((pcDictSpec w).withCost fun x _ => 26 * x.2.2.1 + 12))
    (hprep : Meets w p prepAt ((pcPrepAtSpec w).withCost fun x _ =>
      pcPrepCost x.1.F x.2.2.2.2.2.1.length + 100))
    (htail : Meets w p tail ((pcTailSpec w).withCost fun x _ => 300 * (x.s1.K + x.s2.K) +
      40 * (x.cells1.flatMap Cell.encode).length + 70 * x.cells1.length +
      40 * (x.cells2.flatMap Cell.encode).length + 300 * x.cells2.length + 500)) :
    Meets w p f ((l108BackSpec w).withCost fun idx _ => idx.cost 9500) := by
  sep_enter idx with hpre hrw hbw hvw hew hcw
  obtain ⟨hR, hi, h4, -, hB⟩ := id hpre
  obtain ⟨hRv, -, hRcell, -⟩ := id hR
  obtain ⟨hnd, -, -, hface, happ⟩ := hRcell _ (List.getElem_mem hi)
  obtain ⟨hBv, -, ⟨hBo, hBapp⟩, -⟩ := id hB
  have hce := idx.cell_eq hi
  rw [← hce] at h4 hnd hBapp
  obtain ⟨hface, happ⟩ : ∃ h : idx.cell.face < idx.R.map.F,
      idx.R.map.AppearsAround ⟨idx.cell.face, h⟩ idx.cell.ports := hce ▸ ⟨hface, happ⟩
  obtain ⟨hRW, -, hRdrop⟩ := surf_rwords idx.R idx.vEmb
  obtain ⟨hBW, -, -, hBdrop⟩ := surf_bwords idx.B idx.vEmb idx.eEmb
  have hBW' : SurfMapWords idx.child.map idx.B.encode idx.vEmb 1 := hBW
  clear hBW
  have hpt2 : ∀ v ∈ idx.cell.ports, v + 2 ≤ List.foldl max 0 idx.cell.ports + 2 :=
    fun v hv => Nat.add_le_add_right (surf_le_foldl_max hv 0) 2
  have hRl := surf_encode_length idx.R.map
  have hBl := surf_encode_length idx.B.map
  have hRwl : idx.R.words.length = 1 + 4 * idx.R.map.F + 1 +
      (idx.R.cells.flatMap Cell.encode).length := by
    simp [SurfaceRendition.words, hRl]
    wr_omega
  have hBwl : idx.B.encode.length = 1 + 4 * idx.B.map.F + 2 +
      (idx.B.cells.flatMap Cell.encode).length + 1 := by
    simp [Rendition.encode, hBl]
    wr_omega
  have hFc : idx.child.map.F = idx.B.map.F := rfl
  have hcost : idx.cost 10000 = 10000 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hcost' : idx.cost 9500 = 9500 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hport : ∀ v ∈ idx.cell.ports, v + 1 ≤ idx.labBound :=
    fun v hv => idx.port_le_labBound hRv.1 happ hv
  have hmxb : idx.cell.ports.foldl max 0 + 1 ≤ idx.labBound := by
    have := surf_foldl_max_le (l := idx.cell.ports) (B := idx.labBound - 1)
      (fun v hv => by have := hport v hv; wr_omega) (a := 0) (Nat.zero_le _)
    have := hport _ (List.getElem_mem (show 0 < idx.cell.ports.length by wr_omega))
    wr_omega
  have hvE : ∀ x ∈ idx.vEmb, x + 1 < 2 ^ w := fun x hx => by
    have := idx.vEmb_le_labBound hx; wr_omega
  have hfl1 := surf_cells_length_le idx.R.cells
  have hfl2 := surf_cells_length_le idx.B.cells
  have hq := surf_drop_cells hRdrop idx.i₀
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc, ← hce] at hq
  obtain ⟨-, -, -, -, -, g6, -, -, -, g10⟩ := surf_cell_read hq
  clear hq hRcell hR hB
  have hnd' : (List.take idx.cell.ports.length (List.drop (4 * idx.R.map.F + 2 +
      (List.flatMap Cell.encode (List.take idx.i₀ idx.R.cells)).length + 1)
        idx.R.words)).Nodup := by
    rw [g6]; exact hnd
  have hpt2' : ∀ v ∈ List.take idx.cell.ports.length (List.drop (4 * idx.R.map.F + 2 +
      (List.flatMap Cell.encode (List.take idx.i₀ idx.R.cells)).length + 1) idx.R.words),
      v + 2 ≤ List.foldl max 0 idx.cell.ports + 2 := by
    rw [g6]; exact hpt2
  sep_step
  subst hdsz
  sep_step
  sep_step
  sep_step
  sep_apply (surf_free_layout2 (a2 := a2) (out := out)
    (S1 := 15 * idx.R.map.F + 33 * idx.cell.ports.length + 1)
    (S2 := 15 * idx.child.map.F + 33 * idx.cell.ports.length + 1) ha1 (by wr_omega) (by wr_omega)
    (X := idx.cost 10000 + idx.rem) (rem := idx.rem)
    (r := 4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2) (by wr_omega))
  sep_apply (surf_free_two hp_1)
  sep_step from (idx.R.words, 4 * idx.R.map.F + 2 +
      ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length + 1,
    idx.cell.ports.length, List.foldl max 0 idx.cell.ports + 2)
  obtain rfl : rPtr = base := by wr_omega
  rw [g6]
  sep_step from (⟨idx.R.map, idx.R.words, idx.vEmb, 0, ⟨idx.cell.face, hface⟩,
    idx.cell.ports, List.foldl max 0 idx.cell.ports + 2⟩ :
    (M : NodeMap) × List ℕ × List ℕ × ℕ × Fin M.F × List ℕ × ℕ)
  sep_step from (⟨idx.child.map, idx.B.encode, idx.vEmb, 1, ⟨idx.child.outer, hBo⟩,
    idx.cell.ports, List.foldl max 0 idx.cell.ports + 2⟩ :
    (M : NodeMap) × List ℕ × List ℕ × ℕ × Fin M.F × List ℕ × ℕ)
  subst hn1 hn2
  obtain ⟨hx₁, hc₁, hL₁⟩ := surf_rim_facts hRv h4 hnd h_1
  obtain ⟨hx₂, hc₂, hL₂⟩ := surf_rim_facts hBv h4 hnd h_3
  have hb1 : (surfSide (idx.R.map.rimFold csL) (idx.R.map.F + 2) idx.cell.ports.length
      (idx.R.map.F + 4 * idx.cell.ports.length)).Bounded
        (idx.child.map.F + 4 * idx.cell.ports.length) := by
    rw [← h_2]; exact surfSide_bounded hL₁ (by wr_omega)
  have hb2 : (surfSide (idx.child.map.rimFold csL_1) (idx.child.map.F + 2) idx.cell.ports.length
      (idx.child.map.F + 4 * idx.cell.ports.length)).Bounded
        (idx.R.map.F + 4 * idx.cell.ports.length) := by
    rw [← h_4]; exact surfSide_bounded hL₂ (by wr_omega)
  have hn1le := surfCount_le (fun u => surfMarkAt (idx.R.map.rimFold csL).toMap
    (idx.R.map.F + 2) idx.cell.ports.length u == 0) (idx.R.map.F + 4 * idx.cell.ports.length)
  have hn2le := surfCount_le (fun u => surfMarkAt (idx.child.map.rimFold csL_1).toMap
    (idx.child.map.F + 2) idx.cell.ports.length u == 0)
    (idx.child.map.F + 4 * idx.cell.ports.length)
  obtain ⟨t1, t2, t3, t4, t5⟩ := surf_tail_maps ⟨_, hx₁⟩ ⟨_, hx₂⟩ hc₁ hc₂ hL₁ hL₂ h_2 h_4
  have hHl := surfHostOut_length_le idx.R.cells idx.i₀
    (NodeMap.pasteInLN (idx.R.map.rimFold csL) ⟨_, hx₁⟩)
  have hCl := surfChildOut_length idx.B.cells idx.vEmb idx.eEmb
    (NodeMap.pasteInRN (idx.R.map.rimFold csL) (idx.child.map.rimFold csL_1) ⟨_, hx₁⟩ ⟨_, hx₂⟩)
  have hans : IsCellPasteWords idx (cellPasteWords idx csL csL_1) :=
    ⟨csL, csL_1, ⟨hface, h_1⟩, ⟨hBo, h_3⟩, rfl⟩
  have hwords := pcTailIdxOf_out hi hx₁ hx₂ hc₁ hc₂ hL₁ hL₂ h_2 h_4
    (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2)
  dsimp only at t1 t2 t3 t4 t5
  have hRex : ∃ rest, List.drop (4 * idx.R.map.F + 2) idx.R.words =
      List.flatMap Cell.encode idx.R.cells ++ rest := ⟨_, hRdrop⟩
  have hBex : ∃ rest, List.drop (4 * idx.child.map.F + 3) idx.B.encode =
      List.flatMap Cell.encode idx.B.cells ++ rest := ⟨_, hBdrop⟩
  -- isolate arithmetic proofs from large separation-logic terms in context
  have hK : idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length) + idx.R.words.length +
      idx.B.encode.length < 2 ^ w := by clear * - hRwl hBwl hFc hcw hcost g10; wr_omega
  have t6 : ∀ z, NodeMap.pasteInRN (idx.R.map.rimFold csL) (idx.child.map.rimFold csL_1)
      ⟨_, hx₁⟩ ⟨_, hx₂⟩ z < 2 ^ w := fun z => (t5 z).trans_lt (by clear * - hn1le hK; wr_omega)
  have hN : surfCount (fun u => surfMarkAt (idx.R.map.rimFold csL).toMap (idx.R.map.F + 2)
        idx.cell.ports.length u == 0) (idx.R.map.F + 4 * idx.cell.ports.length) +
      surfCount (fun u => surfMarkAt (idx.child.map.rimFold csL_1).toMap (idx.child.map.F + 2)
        idx.cell.ports.length u == 0) (idx.child.map.F + 4 * idx.cell.ports.length) +
      (idx.R.map.F + 4 * idx.cell.ports.length) + (idx.child.map.F + 4 * idx.cell.ports.length) <
      2 ^ w := by clear * - hn1le hn2le hRwl hBwl hFc hcw hcost g10; wr_omega
  have hA1 : a1 + 15 * idx.R.map.F + 33 * idx.cell.ports.length + 1 < 2 ^ w := by
    clear * - ha1 hmxb hRwl hBwl hFc hcw hcost g10; wr_omega
  have hA2 : a2 + 15 * idx.child.map.F + 33 * idx.cell.ports.length + 1 < 2 ^ w := by
    clear * - ha1 ha2 hmxb hRwl hBwl hFc hcw hcost g10; wr_omega
  have hlen : 1 + 4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + 1 +
      (surfHostOut idx.R.cells idx.i₀ (NodeMap.pasteInLN (idx.R.map.rimFold csL) ⟨_, hx₁⟩)
        idx.R.cells.length).length +
      (surfChildOut idx.B.cells idx.vEmb idx.eEmb (NodeMap.pasteInRN (idx.R.map.rimFold csL)
        (idx.child.map.rimFold csL_1) ⟨_, hx₁⟩ ⟨_, hx₂⟩) idx.B.cells.length).length ≤
      4 * (idx.R.map.F + 4 * idx.cell.ports.length +
        (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
        idx.B.encode.length + 2 := by clear * - hHl hCl hRwl hBwl hFc; wr_omega
  have hO : out + (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2) < 2 ^ w := by
    clear * - ha1 ha2 hout hmxb hRwl hBwl hFc hcw hcost g10; wr_omega
  have hC : idx.R.cells.length + idx.B.cells.length < 2 ^ w := by
    clear * - hfl1 hfl2 hRwl hBwl hcw hcost; wr_omega
  sep_step from (pcTailIdxOf idx csL csL_1 idx.cell.ports.length hx₁ hx₂
    (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2))
  rw [hwords] at hk ⊢
  have hWl := pcTailIdx_out_length_le (pcTailIdxOf idx csL csL_1 idx.cell.ports.length hx₁ hx₂
    (4 * (idx.R.map.F + 4 * idx.cell.ports.length +
      (idx.child.map.F + 4 * idx.cell.ports.length)) + idx.R.words.length +
      idx.B.encode.length + 2))
  rw [hwords] at hWl
  dsimp only [pcTailIdxOf, pcSideOf] at hWl
  sep_step
  sep_step
  subst hk
  sep_apply (pc_side_block (idx.R.map.rimFold csL) (idx.R.map.F + 2) idx.cell.ports.length
    idx.R.map.F a1)
  sep_apply (pc_side_block (idx.child.map.rimFold csL_1) (idx.child.map.F + 2)
    idx.cell.ports.length idx.child.map.F a2)
  sep_apply (surf_head_block (d := hp_1 + 2) (a1 := a1) (a2 := a2) (out := out)
    (D := tab (List.foldl max 0 idx.cell.ports + 2) (surfDictKey idx.cell.ports))
    (S1 := 15 * idx.R.map.F + 33 * idx.cell.ports.length + 1)
    (S2 := 15 * idx.child.map.F + 33 * idx.cell.ports.length + 1)
    (by simp only [tab, List.length_map, List.length_range]; wr_omega) (by wr_omega) (by wr_omega))
  sep_apply (surf_out_block out (cellPasteWords idx csL csL_1) _)
  have hW2 : out + (cellPasteWords idx csL csL_1).length ≤ out + 4 * (idx.R.map.F +
      4 * idx.cell.ports.length + (idx.child.map.F + 4 * idx.cell.ports.length)) +
      idx.R.words.length + idx.B.encode.length + 2 := by clear * - hWl hlen; wr_omega
  have hW3 : out + 4 * (idx.R.map.F + 4 * idx.cell.ports.length + (idx.child.map.F +
      4 * idx.cell.ports.length)) + idx.R.words.length + idx.B.encode.length + 2 ≤
      hp_1 + idx.cost 10000 := by clear * - ha1 ha2 hout hmxb hRwl hBwl hFc hcost g10; wr_omega
  have hpc1 : pcPrepCost idx.R.map.F idx.cell.ports.length =
      2000 * idx.R.map.F + 2000 * idx.cell.ports.length + 2000 := rfl
  have hpc2 : pcPrepCost idx.child.map.F idx.cell.ports.length =
      2000 * idx.child.map.F + 2000 * idx.cell.ports.length + 2000 := rfl
  sep_step

set_option maxHeartbeats 2000000 in
theorem l108Paste_meets {w : ℕ} {p : Program} {f locate maxp back : ℕ}
    (hp : p.procs[f]? = some (pcPaste locate maxp back))
    (hloc : Meets w p locate ((pcLocateSpec w).withCost fun x _ => 60 * x.2.2.2 + 10))
    (hmax : Meets w p maxp ((pcMaxSpec w).withCost fun x _ => 22 * x.2.2 + 15))
    (hback : Meets w p back ((l108BackSpec w).withCost fun idx _ => idx.cost 9500)) :
    Meets w p f (l108CellSpec w 10000) := by
  sep_enter idx with hpre hrw hzw hbw hvw hew hcw
  obtain ⟨-, hi, h4, -, -⟩ := id hpre
  have hce := idx.cell_eq hi
  rw [← hce] at h4
  obtain ⟨hRW, hnc1, hRdrop⟩ := surf_rwords idx.R idx.vEmb
  obtain ⟨hBW, hou, hnc2, -⟩ := surf_bwords idx.B idx.vEmb idx.eEmb
  have hRl := surf_encode_length idx.R.map
  have hBl := surf_encode_length idx.B.map
  have hRwl : idx.R.words.length = 1 + 4 * idx.R.map.F + 1 +
      (idx.R.cells.flatMap Cell.encode).length := by
    simp [SurfaceRendition.words, hRl]
    wr_omega
  have hBwl : idx.B.encode.length = 1 + 4 * idx.B.map.F + 2 +
      (idx.B.cells.flatMap Cell.encode).length + 1 := by
    simp [Rendition.encode, hBl]
    wr_omega
  have hFc : idx.child.map.F = idx.B.map.F := rfl
  have hcost : idx.cost 10000 = 10000 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hcost' : idx.cost 9500 = 9500 * (idx.R.words.length + idx.Z.length +
      idx.B.encode.length + idx.vEmb.length + idx.eEmb.length + idx.labBound + 1) := rfl
  have hfl1 := surf_cells_length_le idx.R.cells
  have hq := surf_drop_cells hRdrop idx.i₀
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc, ← hce] at hq
  obtain ⟨g1, g2, g3, g4, -, g6, -, -, -, g10⟩ := surf_cell_read hq
  clear hq
  sep_step
  obtain rfl : f1 = idx.R.map.F := hf1.trans (surf_getElem_of_getD hRW.1 rfl (by wr_omega))
  sep_step
  obtain rfl : nc1 = idx.R.cells.length :=
    hnc1_1.trans (surf_getElem_of_getD hnc1 (by wr_omega) (by wr_omega))
  sep_step from (idx.R.words, 4 * idx.R.map.F + 2, idx.R.cells, idx.i₀)
  subst hq
  sep_step
  obtain rfl : m = idx.cell.ports.length := hm.trans (surf_getElem_of_getD g1 rfl (by wr_omega))
  sep_step
  obtain rfl : b = idx.cell.verts.length :=
    hb.trans (surf_getElem_of_getD g2 (by wr_omega) (by wr_omega))
  sep_step
  obtain rfl : c = idx.cell.edges.length :=
    hc.trans (surf_getElem_of_getD g3 (by wr_omega) (by wr_omega))
  sep_step
  obtain rfl : f0 = idx.cell.face := hf0.trans (surf_getElem_of_getD g4 (by wr_omega) (by wr_omega))
  sep_step from (idx.R.words, 4 * idx.R.map.F + 2 +
    ((idx.R.cells.take idx.i₀).flatMap Cell.encode).length + 1, idx.cell.ports.length)
  obtain rfl : rPtr = base := by wr_omega
  rw [g6] at hmx
  subst hmx
  sep_step
  obtain rfl : f2 = idx.child.map.F := hf2.trans (surf_getElem_of_getD hBW.1 rfl (by wr_omega))
  sep_step
  obtain rfl : ou = idx.B.outer := hou_1.trans (surf_getElem_of_getD hou (by wr_omega) (by wr_omega))
  sep_step
  obtain rfl : nc2 = idx.B.cells.length :=
    hnc2_1.trans (surf_getElem_of_getD hnc2 (by wr_omega) (by wr_omega))
  sep_step from idx
  sep_step
  all_goals wr_omega

/-- **The paste into a cell, with the words of its output**: in a program that places
`cellPasteMod`, the entry `"pc:paste"` meets `l108CellSpec w 10000`. -/
theorem cellPasteMod_meetsW {w : ℕ} {p : Program} {idx : String → ℕ}
    (hpl : cellPasteMod.Placed p idx) :
    Meets w p (idx "pc:paste") (l108CellSpec w 10000) :=
  l108Paste_meets (hpl.get (n := "pc:paste")
    (b := fun i => pcPaste (i "pc:locate") (i "pc:max") (i "pc:back")) (by first | mem_step | simp [cellPasteMod]))
    (pcLocate_meets (hpl.get (n := "pc:locate") (b := fun _ => pcLocate) (by first | mem_step | simp [cellPasteMod])))
    (pcMax_meets (hpl.get (n := "pc:max") (b := fun _ => pcMax) (by first | mem_step | simp [cellPasteMod])))
    (l108Back_meets (hpl.get (n := "pc:back")
      (b := fun i => pcPasteBack (i "pc:dict") (i "pc:prepAt") (i "pc:tail"))
      (by first | mem_step | simp [cellPasteMod]))
      (pcDict_meets (hpl.get (n := "pc:dict") (b := fun _ => pcDict) (by first | mem_step | simp [cellPasteMod])))
      (cellPasteMod_prepAt_meets hpl) (cellPasteMod_tail_meets hpl))

end MinorDecomp
