/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoStripRectRunCutLem
import MinorDecomp.Nest.L107ChildPeelAlgo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The cut of the rectangle of a strip: `bandStripRectCutA`

The first part of the cut phase of `bandStripRect` calls `bandRectCutMain` on the tables of the
traced map (slots `44` to `47`), the dictionary of the society vertices (slot `29`), and the
boundary slot (slot `50`) that the paths phase filled. It reads the boundary places (slot `23`) and
the numbers of the paths phase (slot `51`) first.

The cut folds the boundary cycle of the society vertices into the traced map and peels it along the
boundary of the rectangle. Its tables are stated in terms of the corners and the side that it finds.
The post of `bandStripRectCutA` states them as the tables of `MrimH`, `CG` and `MrectG`
(`BandStripRectInput.cut_side`, `cut_C`, `cut_toMap`), which is the form that the rest of the phase
reads. It also gives the side (slot `67`) and the new numbers of the kept flags (slot `71`).

The cut gets a table of zeros as its table `embV` (slot `76`), since it asks that the table send
`0` to `0`. The labels of `G` come later. The part uses slots `52` to `77`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Cut the rectangle out of the traced map, in the slots of `S` words from `b`. -/
wram_def bandStripRectCutA (cut : ℕ) (nS, nX, nSt, rF, b, S) {
  i1 := mem[b + 23 * S + 4]
  iR := mem[b + 23 * S + 5]
  jR := mem[b + 23 * S + 6]
  j1 := mem[b + 23 * S + 7]
  nR := mem[b + 51 * S]
  nL := mem[b + 51 * S + 1]
  F := mem[b + 51 * S + 2]
  Fr := cut(b + 44 * S, b + 45 * S, b + 46 * S, b + 47 * S, rF + 2, F, b + 29 * S, nSt + 2, nS,
    b + 52 * S, b + 61 * S, nX, i1, iR, jR, j1, nR - 1, nL - 1, b + 50 * S,
    b + 62 * S, b + 63 * S, b + 64 * S, b + 65 * S, b + 66 * S, b + 67 * S, b + 69 * S,
    b + 70 * S, b + 71 * S, b + 72 * S, b + 73 * S, b + 74 * S, b + 75 * S, b + 76 * S,
    b + 77 * S)
  return Fr
}

/-- The cost of `bandStripRectCutA`: linear in the unit. -/
def bandStripRectCutACost (x : BandStripRectInput) : ℕ := 25000 * x.unit

/-- **The spec of `bandStripRectCutA`.** The pre owns the boundary places (slot `23`), the
dictionary of the society vertices (slot `29`), the tables of the traced map with room `S` (slots
`44` to `47`), the boundary slot and the numbers that the paths phase wrote (slots `50` and `51`),
and slots `52` to `77`. The post gives the label table and the gluing table of `MrimH` (slots `47`
and `64`), the side (slot `67`), the turned boundary `CG` (slot `69`), the kept flags (slot `70`),
their new numbers (slot `71`), and the tables of `M_rect` (slots `72` to `74`). It keeps slots `23`
and `51`.
-/
def bandStripRectCutASpec (w : ℕ) : Spec BandStripRectInput where
  pre := fun x args =>
    let S := 8 * x.unit
    ⨆ (b : ℕ) (g : x.Guards),
      ⌜args = [x.Sst.sites.length, x.sp.XQ.length, x.Sst.graph.n, x.sp.R_st.map.F, b, S] ∧
        BandStripFacts x ∧ b + 81 * S < 2 ^ w⌝ *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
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
      Assn.free (b + 52 * S) (26 * S)
  post := fun x args ret =>
    let S := 8 * x.unit
    ⨆ (b : ℕ) (g : x.Guards),
      ⌜args = [x.Sst.sites.length, x.sp.XQ.length, x.Sst.graph.n, x.sp.R_st.map.F, b, S] ∧
        ret = (BandStripRectInput.keptG g).length ∧ (x.MrimH g.hOut g.hftr).F ≤ S⌝ *
      Assn.list (b + 23 * S) [x.rect.x1, x.rect.xR, x.rect.yR, x.rect.y1, x.i1, x.iR, x.jR, x.j1] *
      Assn.list (b + 51 * S) [(BandStripRectInput.trRG g).2.length,
        (BandStripRectInput.trLG g).2.length, (x.MtrG g.hOut).F] *
      Assn.list (b + 47 * S) (tab S (x.MrimH g.hOut g.hftr).labN) *
      Assn.list (b + 64 * S) (mapT2Table (x.MrimH g.hOut g.hftr).toMap) *
      Assn.list (b + 67 * S) (BandStripRectInput.sideG g) *
      Assn.list (b + 69 * S) ((BandStripRectInput.CG g).map Fin.val) *
      Assn.list (b + 70 * S) ((BandStripRectInput.keptG g).map Fin.val) *
      Assn.list (b + 71 * S) (BandStripRectInput.otnG g) *
      Assn.list (b + 72 * S) (mapT0Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 73 * S) (mapT1Table (BandStripRectInput.MrectG g).toMap) *
      Assn.list (b + 74 * S) (mapT2Table (BandStripRectInput.MrectG g).toMap)

end

/-! ### The proof -/

-- The proof below never unfolds the tables of the strip. Lean would try to unfold them when it
-- compares two facts that differ, which is slow, so they are irreducible here.
attribute [local irreducible] BandStripRectInput.Sst BandStripRectInput.MtrG
  BandStripRectInput.MrimH BandStripRectInput.csTrH BandStripRectInput.cs1G BandStripRectInput.trRG BandStripRectInput.trLG
  BandStripRectInput.i1 BandStripRectInput.iR BandStripRectInput.jR BandStripRectInput.j1
  BandStripRectInput.unit BandStripRectInput.origV BandStripRectInput.cellsTrG
  BandStripRectInput.sideG BandStripRectInput.keptG BandStripRectInput.CG BandStripRectInput.ΓG
  BandStripRectInput.otnG BandStripRectInput.MrectG BandStripRectInput.fSideG
  BandStripRectInput.rRimG BandStripRectInput.pullR BandStripRectInput.pullL
  BandStripRectInput.railsG BandStripRectInput.rail1 BandStripRectInput.railR
  letterStripRectDet

open BandStripRectInput in
set_option maxHeartbeats 16000000 in
public theorem bandStripRectCutA_meets {w : ℕ} {p : Program} {fn cut : ℕ}
    (hp : p.procs[fn]? = some (bandStripRectCutA cut))
    (hCut : Meets w p cut ((bandRectCutSpec w).withCost fun x _ => bandRectCutCost x)) :
    Meets w p fn ((bandStripRectCutASpec w).withCost fun x _ => bandStripRectCutACost x) := by
  sep_enter x with g h hb
  dsimp only [bandStripRectCutACost] at *
  wr_set S := 8 * x.unit with hS
  have cf := cutFacts_of h
  have hU0 := unit_eq (x := x)
  have hsl := Sst_sites_length (x := x)
  have hSn := Sst_n_le (x := x)
  have hmF := mtr_F_le h g
  have hrim := rim_le h g
  have hwork := work_le h g
  have hgam := gamma_le h g
  obtain ⟨hlR2, hlR1, hRF, hRn⟩ := cf.trR g
  obtain ⟨hlL2, hlL1, hLF, hLn⟩ := cf.trL g
  obtain ⟨hi, hiX, hj, hjY⟩ := banks_of h
  obtain ⟨hval, heul, happ, hlabT, hlabR⟩ := mtr_facts h g
  have hcyc := cut_cycle h g
  have hΦR := bandRect_lcFlagsFin_length hRF
  have hΦL := bandRect_lcFlagsFin_length hLF
  -- Read the boundary places and the numbers of the paths phase.
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hi1 hiR hjR hj1 hnR hnL hF
  subst hi1 hiR hjR hj1 hnR hnL hF
  -- Cut the slots `52` to `77`.
  have hsplit : Assn.free (b + 52 * S) (26 * S) =
      Assn.free (b + 52 * S) (9 * S) * Assn.free (b + 61 * S) S * Assn.free (b + 62 * S) S *
      Assn.free (b + 63 * S) S * Assn.free (b + 64 * S) S * Assn.free (b + 65 * S) S *
      Assn.free (b + 66 * S) S * Assn.free (b + 67 * S) (2 * S) * Assn.free (b + 69 * S) S *
      Assn.free (b + 70 * S) S * Assn.free (b + 71 * S) S * Assn.free (b + 72 * S) S *
      Assn.free (b + 73 * S) S * Assn.free (b + 74 * S) S * Assn.free (b + 75 * S) S *
      Assn.free (b + 76 * S) S * Assn.free (b + 77 * S) S := by
    conv_lhs => rw [bandRect_free_slotsK b S 52 9 17]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 61 16]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 62 15]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 63 14]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 64 13]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 65 12]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 66 11]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots2 b S 67 9]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 69 8]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 70 7]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 71 6]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 72 5]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 73 4]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 74 3]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 75 2]
    simp only [Nat.reduceAdd]
    conv_lhs => rw [bandRect_free_slots b S 76 1]
    simp only [Nat.reduceAdd, one_mul, mul_assoc]
  sep_apply hsplit
  -- The inputs of the cut.
  wr_set Frim := (x.MtrG g.hOut).F + 4 * x.Sst.sites.length with hFrim
  wr_set lenΓ := (x.iR - x.i1) + (lcFlagsFin (x.MtrG g.hOut) (trRG g).1).length + (x.j1 - x.jR) +
    (lcFlagsFin (x.MtrG g.hOut) (trLG g).1).length with hlenΓ
  sep_apply (bandRect_free_take (b + 52 * S) (9 * S)
    (4 * x.Sst.sites.length + 8 * (x.MtrG g.hOut).F) (by wr_omega))
  sep_apply (bandRect_free_take (b + 61 * S) S x.Sst.sites.length (by wr_omega))
  sep_apply (bandRect_free_take (b + 62 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 63 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 64 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 65 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 66 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 67 * S) (2 * S) (Frim + Frim) (by wr_omega))
  sep_apply (l107_free_to_tank (b + 67 * S) (Frim + Frim))
  sep_apply (bandRect_free_take (b + 69 * S) S lenΓ (by wr_omega))
  sep_apply (bandRect_free_take (b + 70 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 71 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 72 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 73 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 74 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 75 * S) S Frim (by wr_omega))
  sep_apply (bandRect_free_take (b + 76 * S) S x.Sst.graph.n (by wr_omega))
  sep_apply (show Assn.free (b + 76 * S) x.Sst.graph.n =
    Assn.list (b + 76 * S) (List.replicate x.Sst.graph.n 0) from rfl)
  sep_apply (bandRect_free_take (b + 77 * S) S Frim (by wr_omega))
  -- The boundary slot, with the traced flags as flags of the traced map.
  sep_apply (show Assn.list (b + 50 * S + (x.iR - x.i1)) (trRG g).1 =
    Assn.list (b + 50 * S + (x.iR - x.i1)) ((lcFlagsFin (x.MtrG g.hOut) (trRG g).1).map Fin.val)
    by rw [bandRect_lcFlagsFin_val hRF])
  sep_apply (bandRect_free_congr (b + 50 * S + (x.iR - x.i1) + (trRG g).1.length)
    (b + 50 * S + (x.iR - x.i1) + (lcFlagsFin (x.MtrG g.hOut) (trRG g).1).length)
    (x.j1 - x.jR) (x.j1 - x.jR) (by wr_omega) rfl)
  sep_apply (show Assn.list (b + 50 * S + (x.iR - x.i1) + (trRG g).1.length + (x.j1 - x.jR))
      (trLG g).1 =
    Assn.list (b + 50 * S + (x.iR - x.i1) + (lcFlagsFin (x.MtrG g.hOut) (trRG g).1).length +
      (x.j1 - x.jR)) ((lcFlagsFin (x.MtrG g.hOut) (trLG g).1).map Fin.val)
    by rw [bandRect_lcFlagsFin_val hLF, hΦR])
  have hsites := cf.hsites4
  have hnd : x.Sst.sites.Nodup := cf.hSst.2.1
  have hsv : ∀ v ∈ x.Sst.sites, v + 2 ≤ x.Sst.graph.n + 2 := fun v hv => by
    have := cf.hSst.2.2 v hv; wr_omega
  have hlab1 : ∀ z : Fin (x.MtrG g.hOut).F,
      ((x.MtrG g.hOut).lab z).getD 0 < (List.replicate x.Sst.graph.n 0).length := by
    intro z
    rw [List.length_replicate]
    cases hz : (x.MtrG g.hOut).lab z with
    | none =>
      obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos (show 0 < x.Sst.sites.length by wr_omega)
      have := cf.hSst.2.2 v hv
      simp only [Option.getD_none]
      wr_omega
    | some u => exact hlabT z u hz
  have hRw := R_words (x := x)
  have hRF2 : x.sp.R_st.map.F + 2 < 2 ^ w := by wr_omega
  have hlab0 : ∀ z : Fin (x.MtrG g.hOut).F, (x.MtrG g.hOut).lab z = none →
      (List.replicate x.Sst.graph.n 0).getD 0 0 = 0 := fun _ _ => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  -- The bounds of the cut, in the form that its spec asks for.
  have hXj : x.sp.XQ.length + x.jR < 2 ^ w := by wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hnR1 : (trRG g).2.length - 1 = (lcFlagsFin (x.MtrG g.hOut) (trRG g).1).length := by wr_omega
  have hnL1 : (trLG g).2.length - 1 = (lcFlagsFin (x.MtrG g.hOut) (trLG g).1).length := by wr_omega
  have hcap : Frim ≤ S := by wr_omega
  have hcap4 : S + 4 < 2 ^ w := by wr_omega
  have hb52 : b + 52 * S + (4 * x.Sst.sites.length + 8 * (x.MtrG g.hOut).F) < 2 ^ w := by wr_omega
  have hb61 : b + 61 * S + x.Sst.sites.length < 2 ^ w := by wr_omega
  have hb50 : b + 50 * S + lenΓ < 2 ^ w := by wr_omega
  have hb62 : b + 62 * S + Frim < 2 ^ w := by wr_omega
  have hb63 : b + 63 * S + Frim < 2 ^ w := by wr_omega
  have hb64 : b + 64 * S + Frim < 2 ^ w := by wr_omega
  have hb65 : b + 65 * S + Frim < 2 ^ w := by wr_omega
  have hb66 : b + 66 * S + Frim < 2 ^ w := by wr_omega
  have hb67 : b + 67 * S + Frim + Frim < 2 ^ w := by wr_omega
  have hb69 : b + 69 * S + lenΓ < 2 ^ w := by wr_omega
  have hb70 : b + 70 * S + Frim < 2 ^ w := by wr_omega
  have hb71 : b + 71 * S + Frim < 2 ^ w := by wr_omega
  have hb72 : b + 72 * S + Frim < 2 ^ w := by wr_omega
  have hb73 : b + 73 * S + Frim < 2 ^ w := by wr_omega
  have hb74 : b + 74 * S + Frim < 2 ^ w := by wr_omega
  have hb75 : b + 75 * S + Frim < 2 ^ w := by wr_omega
  have hb76 : b + 76 * S + (List.replicate x.Sst.graph.n 0).length < 2 ^ w := by
    rw [List.length_replicate]; wr_omega
  have hb77 : b + 77 * S + Frim < 2 ^ w := by wr_omega
  sep_step from (⟨x.MtrG g.hOut, S, ⟨x.sp.R_st.map.F + 2, g.hftr⟩, x.Sst.sites,
    x.Sst.graph.n + 2, x.sp.XQ.length, x.i1, x.iR, x.jR, x.j1,
    lcFlagsFin (x.MtrG g.hOut) (trRG g).1, lcFlagsFin (x.MtrG g.hOut) (trLG g).1, 0,
    List.replicate x.Sst.graph.n 0⟩ : BandRectCutInput)
  -- The corners are `csTrH`, so the boundary cycle map is `MrimH` and the side is `sideG`.
  have hR := cut_rim_eq g h_2
  have hp : (x.MtrG g.hOut).F + 2 < ((x.MtrG g.hOut).rimFold csL).F := by wr_omega
  have hle : (x.MtrG g.hOut).F ≤ ((x.MtrG g.hOut).rimFold csL).F := by wr_omega
  have hside : side = sideG g := cut_side h g hR hp hle h_5 h_6 h_7 hF
  subst hside
  rw [bandRect_peelMap_F, cut_kept_length g hR] at hFr
  subst hFr
  have hMS : (x.MrimH g.hOut g.hftr).F ≤ S := by
    have := cut_F_eq g hR
    wr_omega
  have hcost := cut_cost_le h g S
  have hpm := cut_toMap h g hR hp hle (fun u => (List.replicate x.Sst.graph.n 0).getD u 0)
  -- The tables of the cut, as tables of `MrimH`, `CG` and `MrectG`.
  sep_apply (congrArg (Assn.list (b + 47 * S)) (cut_lab g hR S))
  sep_apply (congrArg (Assn.list (b + 64 * S)) (cut_t2rim g hR))
  sep_apply (congrArg (Assn.list (b + 69 * S)) (cut_C h g hR hp hle))
  sep_apply (congrArg (Assn.list (b + 70 * S)) (cut_kept g hR))
  sep_apply (congrArg (Assn.list (b + 71 * S)) (cut_otn g hR))
  sep_apply (congrArg (Assn.list (b + 72 * S)) (congrArg mapT0Table hpm))
  sep_apply (congrArg (Assn.list (b + 73 * S)) (congrArg mapT1Table hpm))
  sep_apply (congrArg (Assn.list (b + 74 * S)) (congrArg mapT2Table hpm))
  have : ∀ a n, Affine (Assn.block a n) := fun a n => ⟨Assn.noDebt_block a n⟩
  sep_run

end MinorDecomp
