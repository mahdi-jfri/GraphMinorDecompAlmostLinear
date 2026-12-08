/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunCutA
public import MinorDecomp.Nest.BandAlgoStripRectRunCutPick
import MinorDecomp.Nest.L107ChildPeelMath
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The cut phase of the rectangle of a strip: `bandStripRectCut`

The fourth phase of `bandStripRect` cuts the rectangle out of the traced map, in three steps.

1. `bandStripRectCutA` runs `bandRectCutMain`. Its post gives the tables of the boundary cycle map
   `MrimH`, the turned boundary `CG`, the kept flags, and the tables of `M_rect`.
2. The cut puts labels on the flags of the peeled map through a table, and it asks that the
   table send `0` to `0` when a flag has no label. The table `embV` of the decode phase need not
   do so, so the cut got a table of zeros. Here we put the labels of `G` on: the labels of the
   kept flags come from the label table of `MrimH` (`cropMapIdxSlice`, `kept_labs`), and
   `lcRelabelLabN` moves them to `G` through `embV` (slot `14`, `peel_relabel`).
3. `bandStripRectCutPick` finds the outer flag `f_rect` among the kept flags (`fRect_get`).

The phase has only calls, so its proof never reads the tables of the cut cell by cell. It uses
slots `52` to `80`: the cut (slots `52` to `77`), the labels of the kept flags (slot `78`), the
labels of `M_rect` (slot `79`), and `f_rect` (slot `80`).
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

public section

namespace BandStripRectInput

variable {x : BandStripRectInput}

/-- The turned boundary of the rectangle fits in a slot: it has a flag for each flag of the
boundary `ΓG`, and the boundary fits (`gamma_le`). -/
theorem CG_length_le (h : BandStripFacts x) (g : x.Guards) :
    ((CG g).map Fin.val).length ≤ 8 * x.unit := by
  have cf := cutFacts_of h
  have hgam := gamma_le h g
  have hle : (x.MtrG g.hOut).F ≤ (x.MrimH g.hOut g.hftr).F := by have := g.hrim; wr_omega
  have hR := bandRect_lcFlagsFin_length (M := x.MrimH g.hOut g.hftr) (fs := (trRG g).1)
    fun z hz => lt_of_lt_of_le ((cf.trR g).2.2.1 z hz) hle
  have hL := bandRect_lcFlagsFin_length (M := x.MrimH g.hOut g.hftr) (fs := (trLG g).1)
    fun z hz => lt_of_lt_of_le ((cf.trL g).2.2.1 z hz) hle
  simp only [CG, alignCycleBySideDet, ΓG, rectBoundaryCycleDet, List.length_map,
    List.length_append, List.length_range]
  wr_omega

end BandStripRectInput

end

/-! ### The program -/

@[expose] public section

/-- Cut the rectangle out of the traced map, put the labels of `G` on it, and find its outer
flag, in the slots of `S` words from `b`. -/
wram_def bandStripRectCut (cutA slice relabel pick : ℕ) (nS, nX, nSt, rF, b, S) {
  Fr := cutA(nS, nX, nSt, rF, b, S)
  r := slice(b + 70 * S, 0, Fr, b + 47 * S, b + 78 * S)
  r := relabel(b + 78 * S, Fr, b + 14 * S, b + 79 * S)
  r := pick(b + 69 * S, b + 64 * S, b + 70 * S, Fr, b + 80 * S)
  return Fr
}

/-- The cost of the cut phase: linear in the unit. -/
def bandStripRectCutCost (x : BandStripRectInput) : ℕ := 40000 * x.unit

/-- **The spec of the cut phase.** The pre owns the table `embV` (slot `14`), the boundary places
(slot `23`), the dictionary of the society vertices (slot `29`), the tables of the traced map with
room `S` (slots `44` to `47`), the boundary slot and the numbers that the paths phase wrote (slots
`50` and `51`), and slots `52` to `80`. The post gives the side of the rectangle (slot `67`), the
new numbers of the kept flags (slot `71`), the tables of `M_rect` (slots `72` to `74`), its labels
with room `S` (slot `79`), and `f_rect` (slot `80`). It keeps slots `14`, `23` and `51`, which the
later phases read. -/
def bandStripRectCutSpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    ⨆ (b : ℕ) (g : x.Guards),
      ⌜args = [x.Sst.sites.length, x.sp.XQ.length, x.Sst.graph.n, x.sp.R_st.map.F, b, S] ∧
        BandStripFacts x ∧ b + 81 * S < 2 ^ w⌝ *
      Assn.list (b + 14 * S) (x.origV.map (x.keptV.getD · 0)) *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 29 * S) (tab (x.Sst.graph.n + 2) (surfDictKey x.Sst.sites)) *
      Assn.list (b + 44 * S) (tab S (x.MtrG g.hOut).t0N) *
      Assn.list (b + 45 * S) (tab S (x.MtrG g.hOut).t1N) *
      Assn.list (b + 46 * S) (tab S (x.MtrG g.hOut).t2N) *
      Assn.list (b + 47 * S) (tab S (x.MtrG g.hOut).labN) *
      Assn.free (b + 50 * S) (x.iR - x.i1) *
      Assn.list (b + 50 * S + (x.iR - x.i1)) (BandStripRectInput.trRG g).1 *
      Assn.free (b + 50 * S + (x.iR - x.i1) + (BandStripRectInput.trRG g).1.length)
        (x.j1 - x.jR) *
      Assn.list (b + 50 * S + (x.iR - x.i1) + (BandStripRectInput.trRG g).1.length +
        (x.j1 - x.jR)) (BandStripRectInput.trLG g).1 *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.free (b + 52 * S) (29 * S)
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (b : ℕ) (g : x.Guards),
      ⌜args = [x.Sst.sites.length, x.sp.XQ.length, x.Sst.graph.n, x.sp.R_st.map.F, b, S] ∧
        ret = (BandStripRectInput.MrectG g).F ∧ (BandStripRectInput.MrectG g).F ≤ S⌝ *
      Assn.list (b + 14 * S) (x.origV.map (x.keptV.getD · 0)) *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 67 * S) (BandStripRectInput.sideG g) *
      Assn.list (b + 71 * S) (BandStripRectInput.otnG g) *
      Assn.list (b + 72 * S) (mapT0Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 73 * S) (mapT1Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 74 * S) (mapT2Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 79 * S) (tab S (BandStripRectInput.MrectG g).labN) *
      Assn.list (b + 80 * S) [BandStripRectInput.fRectG g]

end

/-! ### The proof -/

-- The proof below never unfolds the tables of the strip. Lean would try to unfold them when it
-- compares two facts that differ, which is slow, so they are irreducible here.
attribute [local irreducible] BandStripRectInput.Sst BandStripRectInput.MtrG
  BandStripRectInput.MrimH BandStripRectInput.csTrH BandStripRectInput.cs1G BandStripRectInput.trRG
  BandStripRectInput.trLG BandStripRectInput.i1 BandStripRectInput.iR BandStripRectInput.jR
  BandStripRectInput.j1 BandStripRectInput.unit BandStripRectInput.origV BandStripRectInput.cellsTrG
  BandStripRectInput.sideG BandStripRectInput.keptG BandStripRectInput.CG BandStripRectInput.ΓG
  BandStripRectInput.otnG BandStripRectInput.MrectG BandStripRectInput.fSideG
  BandStripRectInput.rRimG BandStripRectInput.pullR BandStripRectInput.pullL
  BandStripRectInput.railsG BandStripRectInput.rail1 BandStripRectInput.railR
  letterStripRectDet

open BandStripRectInput in
set_option maxHeartbeats 4000000 in
public theorem bandStripRectCut_meets {w : ℕ} {p : Program} {fn cutA slice relabel pick : ℕ}
    (hp : p.procs[fn]? = some (bandStripRectCut cutA slice relabel pick))
    (hA : Meets w p cutA ((bandStripRectCutASpec w).withCost fun x _ =>
      bandStripRectCutACost x))
    (hSl : Meets w p slice ((cropMapIdxSliceSpec w).withCost fun x _ =>
      cropMapIdxSliceCost x.len))
    (hRl : Meets w p relabel ((lcRelabelLabNSpec w).withCost fun x _ =>
      lcRelabelLabNCost x.1.F))
    (hPk : Meets w p pick ((bandStripRectCutPickSpec w).withCost fun x _ =>
      bandStripRectCutPickCost x.2.2.length)) :
    Meets w p fn ((bandStripRectCutSpec w).withCost fun x _ => bandStripRectCutCost x) := by
  sep_enter x with g h hb
  dsimp only [bandStripRectCutCost, bandStripRectCutACost, cropMapIdxSliceCost,
    lcRelabelLabNCost, bandStripRectCutPickCost] at *
  wr_set S := 8 * x.unit with hS
  have hU0 := unit_eq (x := x)
  have hSn := Sst_n_le (x := x)
  have hsplit : Assn.free (b + 52 * S) (29 * S) =
      Assn.free (b + 52 * S) (26 * S) * Assn.free (b + 78 * S) S * Assn.free (b + 79 * S) S *
      Assn.free (b + 80 * S) S := by
    conv_lhs => rw [bandRect_free_slotsK b S 52 26 3]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 78 2]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 79 1]
    simp only [Nat.reduceAdd, one_mul, mul_assoc]
  sep_apply hsplit
  -- The cut.
  sep_step from x
  subst hFr
  have hMS : (x.MrimH g.hOut g.hftr).F ≤ S := by assumption
  have hkl : (keptG g).length ≤ S := by
    unfold keptG
    exact (keptFlagsBySide_length_le _ _).trans hMS
  have hkml : ((keptG g).map Fin.val).length = (keptG g).length := List.length_map _
  have htab : (tab S (x.MrimH g.hOut g.hftr).labN).length = S := by simp [tab]
  have hkv := kept_lt_tab g hMS
  -- The labels of the kept flags, from the label table of the boundary cycle map.
  have hs1 : 0 + (keptG g).length ≤ ((keptG g).map Fin.val).length := by wr_omega
  have hs2 : b + 70 * S + ((keptG g).map Fin.val).length < 2 ^ w := by wr_omega
  have hs3 : b + 47 * S + (tab S (x.MrimH g.hOut g.hftr).labN).length < 2 ^ w := by wr_omega
  have hs4 : b + 78 * S + (keptG g).length < 2 ^ w := by wr_omega
  sep_apply (bandRect_free_take (b + 78 * S) S (keptG g).length hkl)
  sep_step from (⟨(keptG g).map Fin.val, 0, (keptG g).length,
    tab S (x.MrimH g.hOut g.hftr).labN⟩ : MapIdxSliceInput)
  sep_apply (congrArg (Assn.list (b + 78 * S)) (kept_labs g hMS))
  sep_apply (bandRect_list_free_tab_labN (b + 78 * S) S (keptG g).length
    (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)) rfl hkl)
  -- The labels of `G` on the peeled map.
  have hGn : x.G.n + 1 < 2 ^ w := by wr_omega
  have hpl := peel_lab h g hGn
  have hMspF : (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)).F =
      (keptG g).length := rfl
  have hvL : (x.origV.map (x.keptV.getD · 0)).length = x.Sst.graph.n := by
    rw [List.length_map, origV_length]
  have hr1 : (keptG g).length = (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)).F :=
    hMspF.symm
  have hr2 : (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g)).F ≤ S := by wr_omega
  have hr3 : b + 78 * S + S < 2 ^ w := by wr_omega
  have hr4 : b + 14 * S + (x.origV.map (x.keptV.getD · 0)).length < 2 ^ w := by wr_omega
  have hr5 : b + 79 * S + S < 2 ^ w := by wr_omega
  have hw2 : 2 < 2 ^ w := by wr_omega
  sep_step from (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g), S,
    x.origV.map (x.keptV.getD · 0))
  sep_apply (show Assn.list (b + 79 * S) (tab S (relabelNodeMap
      (concretePeelMap (x.MrimH g.hOut g.hftr) (CG g) (keptG g))
      fun u => (x.origV.map (x.keptV.getD · 0)).getD u 0).labN) =
    Assn.list (b + 79 * S) (tab S (MrectG g).labN) by rw [peel_relabel h g])
  -- The outer flag of the rectangle.
  have hC0 : 0 < ((CG g).map Fin.val).length := by rw [List.length_map]; exact CG_pos h g
  have hCh := CG_head_lt h g
  have hCt := CG_head_t2_lt (w := w) h g (by wr_omega)
  have hCl := CG_length_le h g
  have hT2l : (mapT2Table (x.MrimH g.hOut g.hftr).toMap).length =
      (x.MrimH g.hOut g.hftr).F := mapT2Table_length _
  have hp1 : (keptG g).length = ((keptG g).map Fin.val).length := hkml.symm
  have hp2 : b + 69 * S + ((CG g).map Fin.val).length < 2 ^ w := by wr_omega
  have hp3 : b + 64 * S + (mapT2Table (x.MrimH g.hOut g.hftr).toMap).length < 2 ^ w := by wr_omega
  have hp4 : b + 70 * S + ((keptG g).map Fin.val).length < 2 ^ w := by wr_omega
  have hp5 : b + 80 * S + 1 < 2 ^ w := by wr_omega
  sep_apply (bandRect_free_take (b + 80 * S) S 1 (by wr_omega))
  sep_step from ((CG g).map Fin.val, mapT2Table (x.MrimH g.hOut g.hftr).toMap,
    (keptG g).map Fin.val)
  sep_apply (show Assn.list (b + 80 * S) [((keptG g).map Fin.val).idxOf
      ((mapT2Table (x.MrimH g.hOut g.hftr).toMap).getD (((CG g).map Fin.val).getD 0 0) 0)] =
    Assn.list (b + 80 * S) [fRectG g] by rw [fRect_get h g])
  have hMrF := MrectG_F g
  sep_run

end MinorDecomp
