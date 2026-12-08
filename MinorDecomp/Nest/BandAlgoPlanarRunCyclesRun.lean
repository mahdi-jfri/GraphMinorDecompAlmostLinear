/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoPlanarRunCyclesWriteDesc
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The Tables of Stage (d) on the Plain Data (`lpRunCyclesRun`)

`lpRunCyclesRun` lays out the six CSR tables in one block at `t` (`lpRunCycOutPtrs`), runs the loop
`lpRunCyclesLoop` over the levels with the free words after the tables as the slots of the levels,
and writes the descriptor at `pd` (`lpRunCyclesWriteDesc`). Each table has `capV = nLev * cap`
words for its flat list, which is room for `nLev` level cycles of at most `cap` entries
(`LpRunCycIn.lv_flat_le`). The words after each flat list are left as garbage.

The result `lpRunCycOut` is the output of stage (d) written on the plain data: the tables of the
lists `LpRunCycIn.lvV`, `lvE`, `lvG` of all levels, in the order of `lpRunCyclesTabs`.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest

@[expose] public section

/-- Lay out the six tables at `t`, fill them level by level, and write the descriptor at `pd`. -/
wram_def lpRunCyclesRun (loopP descP : ℕ)
    (pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
      n, r, s, K, g, gn, cap, t, pd) {
  nLev := 3 * n + 2
  capV := nLev * cap
  W := capV + nLev + 1
  z := loopP(pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
    t, t + capV, t + W, t + W + capV, t + 2 * W, t + 2 * W + capV,
    t + 3 * W, t + 3 * W + capV, t + 4 * W, t + 4 * W + capV, t + 5 * W, t + 5 * W + capV,
    n, r, s, K, g, gn, nLev, t + 6 * W, cap)
  z2 := descP(pd, t, capV, nLev)
  return pd
}

/-- The descriptor of stage (d) on the plain data. -/
def lpRunCycOutDesc (x : LpRunCycIn) (pt : LpRunCyclesPtrs) : List ℕ :=
  [pt.pD1VF, pt.pD1VO, pt.pD1EF, pt.pD1EO, pt.pD2VF, pt.pD2VO, pt.pD2EF, pt.pD2EO,
    pt.pG1F, pt.pG1O, pt.pG2F, pt.pG2O,
    (x.lvV 0 x.nLev).flatten.length, (x.lvE 0 x.nLev).flatten.length,
    (x.lvV 1 x.nLev).flatten.length, (x.lvE 1 x.nLev).flatten.length,
    (x.lvG 0 x.nLev).flatten.length, (x.lvG 1 x.nLev).flatten.length]

/-- The output of stage (d) on the plain data, in the order of `lpRunCyclesTabs`. -/
def lpRunCycOut (x : LpRunCycIn) (pt : LpRunCyclesPtrs) : Assn :=
  Assn.list pt.pDesc (lpRunCycOutDesc x pt) *
  Assn.list pt.pD1VF (x.lvV 0 x.nLev).flatten * Assn.list pt.pD1VO (csrListOffs (x.lvV 0 x.nLev)) *
  Assn.list pt.pD1EF (x.lvE 0 x.nLev).flatten * Assn.list pt.pD1EO (csrListOffs (x.lvE 0 x.nLev)) *
  Assn.list pt.pD2VF (x.lvV 1 x.nLev).flatten * Assn.list pt.pD2VO (csrListOffs (x.lvV 1 x.nLev)) *
  Assn.list pt.pD2EF (x.lvE 1 x.nLev).flatten * Assn.list pt.pD2EO (csrListOffs (x.lvE 1 x.nLev)) *
  Assn.list pt.pG1F (x.lvG 0 x.nLev).flatten * Assn.list pt.pG1O (csrListOffs (x.lvG 0 x.nLev)) *
  Assn.list pt.pG2F (x.lvG 1 x.nLev).flatten * Assn.list pt.pG2O (csrListOffs (x.lvG 1 x.nLev))

/-- Input of `lpRunCyclesRun`: the plain data and the slot size. -/
structure LpRunCycRunIn where
  x : LpRunCycIn
  cap : ℕ

/-- The words of the block at `t`: the six tables and the slots of the levels. -/
def LpRunCycRunIn.space (y : LpRunCycRunIn) : ℕ :=
  6 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * (27 * y.cap)

/-- The pointers of `lpRunCyclesRun` fit in a word. -/
def LpRunCycRunFits (y : LpRunCycRunIn) (w pCyl pSel pBlk pBX0 pBY0 pTx pOffs isNodeP edgeCellP
    chordP t pd : ℕ) : Prop :=
  pCyl + (encParts y.x.cylPs).length < 2 ^ w ∧ pSel + y.x.selAll.length < 2 ^ w ∧
  pBlk + y.x.blk.length < 2 ^ w ∧ pBX0 + y.x.r < 2 ^ w ∧ pBY0 + y.x.r < 2 ^ w ∧
  pTx + y.x.railLen < 2 ^ w ∧ pOffs + y.x.rails.length < 2 ^ w ∧
  isNodeP + y.x.isNode.length < 2 ^ w ∧ edgeCellP + y.x.edgeCell.length < 2 ^ w ∧
  chordP + y.x.chTab.length < 2 ^ w ∧ t + y.space < 2 ^ w ∧ pd + 18 < 2 ^ w

/-- Spec of `lpRunCyclesRun`. -/
def lpRunCyclesRunSpec (w : ℕ) : Spec LpRunCycRunIn where
  pre := fun y args =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ) (t : ℕ) (pd : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
          y.x.n, y.x.r, y.x.s, y.x.K, y.x.g, y.x.gn, y.cap, t, pd] ∧ y.x.Ok ∧
        y.x.capOf ≤ y.cap ∧
        LpRunCycRunFits y w pCyl pSel pBlk pBX0 pBY0 pTx pOffs isNodeP edgeCellP chordP t pd⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP * Assn.free t y.space * Assn.free pd 18
  post := fun y args ret =>
    ⨆ (pCyl : ℕ) (pSel : ℕ) (pBlk : ℕ) (pBX0 : ℕ) (pBY0 : ℕ) (pTx : ℕ) (pOffs : ℕ)
      (isNodeP : ℕ) (edgeCellP : ℕ) (chordP : ℕ) (t : ℕ) (pd : ℕ),
      ⌜args = [pCyl, pSel, pBlk, pBX0, pBY0, pTx, pOffs, isNodeP, edgeCellP, chordP,
          y.x.n, y.x.r, y.x.s, y.x.K, y.x.g, y.x.gn, y.cap, t, pd] ∧ ret = pd⌝ *
      Assn.list pCyl (encParts y.x.cylPs) * lpRunCycRRIns y.x pSel pBlk pBX0 pBY0 pTx pOffs *
      lpRunCycTabs3 y.x isNodeP edgeCellP chordP *
      lpRunCycOut y.x (lpRunCycOutPtrs pd t (y.x.nLev * y.cap) y.x.nLev)

/-- Time of `lpRunCyclesRun`. -/
def lpRunCyclesRunCost (nLev cap : ℕ) : ℕ := nLev * (6200 * cap + 5000) + 500

end

/-! ## Helper lemmas -/

/-- A full CSR table is its flat list, the zeros after it, and its offsets. -/
private theorem lpCsrTab_full (pF pO cap nLev : ℕ) (Ls : List (List ℕ))
    (hL : Ls.length = nLev) :
    lpCsrTab pF pO cap nLev Ls = Assn.list pF Ls.flatten *
      Assn.list (pF + Ls.flatten.length) (List.replicate (cap - Ls.flatten.length) 0) *
      Assn.list pO (csrListOffs Ls) := by
  unfold lpCsrTab
  rw [Assn.list_append, hL, Nat.sub_self, List.replicate_zero, List.append_nil]

/-- The last offset of a CSR table is the length of its flat list. -/
private theorem lpCsr_offs_getD_last (Ls : List (List ℕ)) {k : ℕ} (hk : Ls.length = k) :
    (csrListOffs Ls).getD k 0 = Ls.flatten.length := by
  subst hk
  have h := lpCsr_offs_getElem Ls 0 (by simp [lpCsr_offs_length])
  simp only [List.replicate_zero, List.append_nil] at h
  rw [List.getD_eq_getElem _ _ (by simp [lpCsr_offs_length]), h]

/-- The descriptor that `lpRunCyclesWriteDesc` writes is `lpRunCycOutDesc`. -/
private theorem lpRunCyc_desc_eq (x : LpRunCycIn) (pd t capV : ℕ) :
    (⟨t, capV, x.nLev, csrListOffs (x.lvV 0 x.nLev), csrListOffs (x.lvE 0 x.nLev),
      csrListOffs (x.lvG 0 x.nLev), csrListOffs (x.lvV 1 x.nLev), csrListOffs (x.lvE 1 x.nLev),
      csrListOffs (x.lvG 1 x.nLev)⟩ : LpRunCycDescIn).desc pd =
    lpRunCycOutDesc x (lpRunCycOutPtrs pd t capV x.nLev) := by
  simp only [LpRunCycDescIn.desc, lpRunCycOutDesc]
  rw [lpCsr_offs_getD_last _ (LpRunCycIn.lv_length 0 x.nLev).1,
    lpCsr_offs_getD_last _ (LpRunCycIn.lv_length 0 x.nLev).2.1,
    lpCsr_offs_getD_last _ (LpRunCycIn.lv_length 0 x.nLev).2.2,
    lpCsr_offs_getD_last _ (LpRunCycIn.lv_length 1 x.nLev).1,
    lpCsr_offs_getD_last _ (LpRunCycIn.lv_length 1 x.nLev).2.1,
    lpCsr_offs_getD_last _ (LpRunCycIn.lv_length 1 x.nLev).2.2]

/-- The six full tables: the offsets, the flat lists, and the zeros after the flat lists. -/
private theorem lpRunCyc_csr6_full (x : LpRunCycIn) (capV p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    p12 : ℕ) :
    lpRunCycCsr6 x.nLev capV capV capV p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12
        (x.lvV 0 x.nLev) (x.lvE 0 x.nLev) (x.lvG 0 x.nLev) (x.lvV 1 x.nLev) (x.lvE 1 x.nLev)
        (x.lvG 1 x.nLev) =
      (Assn.list p2 (csrListOffs (x.lvV 0 x.nLev)) * Assn.list p4 (csrListOffs (x.lvE 0 x.nLev)) *
        Assn.list p6 (csrListOffs (x.lvG 0 x.nLev)) *
        Assn.list p8 (csrListOffs (x.lvV 1 x.nLev)) *
        Assn.list p10 (csrListOffs (x.lvE 1 x.nLev)) *
        Assn.list p12 (csrListOffs (x.lvG 1 x.nLev))) *
      (Assn.list p1 (x.lvV 0 x.nLev).flatten * Assn.list p3 (x.lvE 0 x.nLev).flatten *
        Assn.list p5 (x.lvG 0 x.nLev).flatten * Assn.list p7 (x.lvV 1 x.nLev).flatten *
        Assn.list p9 (x.lvE 1 x.nLev).flatten * Assn.list p11 (x.lvG 1 x.nLev).flatten) *
      (Assn.list (p1 + (x.lvV 0 x.nLev).flatten.length)
          (List.replicate (capV - (x.lvV 0 x.nLev).flatten.length) 0) *
        Assn.list (p3 + (x.lvE 0 x.nLev).flatten.length)
          (List.replicate (capV - (x.lvE 0 x.nLev).flatten.length) 0) *
        Assn.list (p5 + (x.lvG 0 x.nLev).flatten.length)
          (List.replicate (capV - (x.lvG 0 x.nLev).flatten.length) 0) *
        Assn.list (p7 + (x.lvV 1 x.nLev).flatten.length)
          (List.replicate (capV - (x.lvV 1 x.nLev).flatten.length) 0) *
        Assn.list (p9 + (x.lvE 1 x.nLev).flatten.length)
          (List.replicate (capV - (x.lvE 1 x.nLev).flatten.length) 0) *
        Assn.list (p11 + (x.lvG 1 x.nLev).flatten.length)
          (List.replicate (capV - (x.lvG 1 x.nLev).flatten.length) 0)) := by
  simp only [lpRunCycCsr6]
  rw [lpCsrTab_full _ _ _ _ _ (LpRunCycIn.lv_length 0 x.nLev).1,
    lpCsrTab_full _ _ _ _ _ (LpRunCycIn.lv_length 0 x.nLev).2.1,
    lpCsrTab_full _ _ _ _ _ (LpRunCycIn.lv_length 0 x.nLev).2.2,
    lpCsrTab_full _ _ _ _ _ (LpRunCycIn.lv_length 1 x.nLev).1,
    lpCsrTab_full _ _ _ _ _ (LpRunCycIn.lv_length 1 x.nLev).2.1,
    lpCsrTab_full _ _ _ _ _ (LpRunCycIn.lv_length 1 x.nLev).2.2]
  ac_rfl

/-- The block of free words at `t` is six empty tables and the slots of the levels. -/
private theorem lpRunCyc_free_csr6 (t capV nLev R : ℕ) :
    Assn.free t (6 * (capV + nLev + 1) + R) =
      lpRunCycCsr6 nLev capV capV capV t (t + capV) (t + (capV + nLev + 1))
        (t + (capV + nLev + 1) + capV) (t + 2 * (capV + nLev + 1))
        (t + 2 * (capV + nLev + 1) + capV) (t + 3 * (capV + nLev + 1))
        (t + 3 * (capV + nLev + 1) + capV) (t + 4 * (capV + nLev + 1))
        (t + 4 * (capV + nLev + 1) + capV) (t + 5 * (capV + nLev + 1))
        (t + 5 * (capV + nLev + 1) + capV) [] [] [] [] [] [] *
      Assn.free (t + 6 * (capV + nLev + 1)) R := by
  simp only [lpRunCycCsr6, ← lpCsrTab_nil]
  rw [show 6 * (capV + nLev + 1) + R = capV + ((nLev + 1) + (capV + ((nLev + 1) + (capV +
    ((nLev + 1) + (capV + ((nLev + 1) + (capV + ((nLev + 1) + (capV + ((nLev + 1) +
    R))))))))))) by ring]
  simp only [Assn.free_add', mul_assoc]
  ring_nf

/-- The pointers of each level fit in a word. -/
private theorem lpRunCycRun_fits {w : ℕ} (y : LpRunCycRunIn) {pCyl pSel pBlk pBX0 pBY0 pTx pOffs
    isNodeP edgeCellP chordP t pd : ℕ} (hx : y.x.Ok) (hcap : y.x.capOf ≤ y.cap)
    (hf : LpRunCycRunFits y w pCyl pSel pBlk pBX0 pBY0 pTx pOffs isNodeP edgeCellP chordP t pd)
    {i : ℕ} (hi : i < y.x.nLev) :
    LpRunCycLevelFits (y.x.levelIn i (y.x.nLev * y.cap) (y.x.nLev * y.cap) (y.x.nLev * y.cap)
      y.cap) w pCyl pSel pBlk pBX0 pBY0 pTx pOffs isNodeP edgeCellP chordP
      t (t + y.x.nLev * y.cap) (t + (y.x.nLev * y.cap + y.x.nLev + 1))
      (t + (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
      (t + 2 * (y.x.nLev * y.cap + y.x.nLev + 1))
      (t + 2 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
      (t + 3 * (y.x.nLev * y.cap + y.x.nLev + 1))
      (t + 3 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
      (t + 4 * (y.x.nLev * y.cap + y.x.nLev + 1))
      (t + 4 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
      (t + 5 * (y.x.nLev * y.cap + y.x.nLev + 1))
      (t + 5 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
      (t + 6 * (y.x.nLev * y.cap + y.x.nLev + 1) + i * (27 * y.cap)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hf
  have hc : 3 * y.x.E + y.x.railLen + 8 ≤ y.cap := hcap
  have hgn := hx.hgn
  have hn := hx.hn
  have hnl : y.x.nLev = 3 * y.x.n + 2 := rfl
  have hsp : y.space = 6 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * (27 * y.cap) := rfl
  have hcv : y.cap ≤ y.x.nLev * y.cap := Nat.le_mul_of_pos_left _ (by wr_omega)
  have h27 : i * (27 * y.cap) + 27 * y.cap ≤ y.x.nLev * (27 * y.cap) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have hn27 : y.x.nLev ≤ y.x.nLev * (27 * y.cap) := Nat.le_mul_of_pos_right _ (by wr_omega)
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, show 8 * y.x.n < 2 ^ w by wr_omega⟩, ?_⟩
  unfold LpRunCycPairFits
  simp only [LpRunCycIn.levelIn]
  wr_omega

set_option maxHeartbeats 2000000 in
public theorem lpRunCyclesRun_meets {w : ℕ} {p : Program} {fn loopP descP : ℕ}
    (hp : p.procs[fn]? = some (lpRunCyclesRun loopP descP))
    (hl : Meets w p loopP ((lpRunCyclesLoopSpec w).withCost fun y _ =>
      lpRunCyclesLoopCost y.x.nLev y.cap))
    (hd : Meets w p descP ((lpRunCyclesWriteDescSpec w).withCost fun _ _ =>
      lpRunCyclesWriteDescCost)) :
    Meets w p fn ((lpRunCyclesRunSpec w).withCost fun y _ =>
      lpRunCyclesRunCost y.x.nLev y.cap) := by
  sep_enter y with hx hcap hf
  dsimp only [lpRunCyclesRunCost, lpRunCyclesLoopCost, lpRunCyclesWriteDescCost] at *
  have hlev := fun i (hi : i < y.x.nLev) =>
    And.intro (LpRunCycIn.levelIn_ok hx hi hcap) (lpRunCycRun_fits y hx hcap hf hi)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht, hpd⟩ := id hf
  have hsp : y.space = 6 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * (27 * y.cap) := rfl
  have hn := hx.hn
  have hnl : y.x.nLev = 3 * y.x.n + 2 := rfl
  sep_apply (show Assn.free t y.space = Assn.free t (6 * (y.x.nLev * y.cap + y.x.nLev + 1) +
    y.x.nLev * (27 * y.cap)) from rfl)
  sep_apply (lpRunCyc_free_csr6 t (y.x.nLev * y.cap) y.x.nLev (y.x.nLev * (27 * y.cap)))
  sep_step; rw [show 3 * y.x.n + 2 = y.x.nLev from rfl] at hnLev; subst hnLev
  sep_step; subst hcapV
  sep_step; subst hW
  sep_step from (⟨y.x, y.x.nLev * y.cap, y.x.nLev * y.cap, y.x.nLev * y.cap, y.cap⟩ :
    LpRunCycLoopIn)
  sep_apply (lpRunCyc_csr6_full y.x (y.x.nLev * y.cap) _ _ _ _ _ _ _ _ _ _ _ _)
  sep_apply (show Assn.list (t + y.x.nLev * y.cap) (csrListOffs (y.x.lvV 0 y.x.nLev)) *
      Assn.list (t + (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
        (csrListOffs (y.x.lvE 0 y.x.nLev)) *
      Assn.list (t + 2 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
        (csrListOffs (y.x.lvG 0 y.x.nLev)) *
      Assn.list (t + 3 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
        (csrListOffs (y.x.lvV 1 y.x.nLev)) *
      Assn.list (t + 4 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
        (csrListOffs (y.x.lvE 1 y.x.nLev)) *
      Assn.list (t + 5 * (y.x.nLev * y.cap + y.x.nLev + 1) + y.x.nLev * y.cap)
        (csrListOffs (y.x.lvG 1 y.x.nLev)) =
      lpRunCycOffs ⟨t, y.x.nLev * y.cap, y.x.nLev, csrListOffs (y.x.lvV 0 y.x.nLev),
        csrListOffs (y.x.lvE 0 y.x.nLev), csrListOffs (y.x.lvG 0 y.x.nLev),
        csrListOffs (y.x.lvV 1 y.x.nLev), csrListOffs (y.x.lvE 1 y.x.nLev),
        csrListOffs (y.x.lvG 1 y.x.nLev)⟩ from rfl)
  have hOL : ∀ o, (csrListOffs (y.x.lvV o y.x.nLev)).length = y.x.nLev + 1 ∧
      (csrListOffs (y.x.lvE o y.x.nLev)).length = y.x.nLev + 1 ∧
      (csrListOffs (y.x.lvG o y.x.nLev)).length = y.x.nLev + 1 := by
    intro o; simp only [lpCsr_offs_length, LpRunCycIn.lv_length, and_self]
  have hO0 := hOL 0
  have hO1 := hOL 1
  sep_step from (⟨t, y.x.nLev * y.cap, y.x.nLev, csrListOffs (y.x.lvV 0 y.x.nLev),
    csrListOffs (y.x.lvE 0 y.x.nLev), csrListOffs (y.x.lvG 0 y.x.nLev),
    csrListOffs (y.x.lvV 1 y.x.nLev), csrListOffs (y.x.lvE 1 y.x.nLev),
    csrListOffs (y.x.lvG 1 y.x.nLev)⟩ : LpRunCycDescIn)
  rw [lpRunCyc_desc_eq]
  sep_run
  all_goals simp only [lpRunCycOut, lpRunCycOffs, lpRunCycOutPtrs]
  all_goals sep_entail

end MinorDecomp
