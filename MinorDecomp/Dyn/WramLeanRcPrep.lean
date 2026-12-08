module

public import MinorDecomp.Dyn.WramLeanBinStage
public import MinorDecomp.Dyn.WramLeanFlatOut
public import MinorDecomp.Dyn.WramShallowDriver

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage 2 Preparation Subroutines & Layout Helpers for `tdLeanToShallow` (`WramLeanRcPrep`)

Provides the small preparation procedures and reclamation/bundle helpers
used by Stage 2 (`WramLeanShallow.lean`):
* `tdWriteHdr9`: writes a 9-word header into `Assn.block p 9` (`O(1)`).
* `tdLeanRcPrepA`: remaps `cPar, cLeft, cRight` sentinels `mCap ↦ m` and initializes
  `pAct, pActNext, pRole, pPartner, pOutNode, pBotBL, pBotBag` (`O(m · (B0 + 1) + 1)`).
* `tdLeanRcPrepB`: initializes `pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag` (`O(m · (B0 + 1) + 1)`).
* Irreducible array bundles `rcOutArraysAssn`, `rcPrepWorkAssn`, and block-reclamation lemmas.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section LeanRcPrepHelpers

lemma block_nine_split_lp (p : ℕ) :
    Assn.block p 9 =
      (⨆ v0, p ↦ v0) * (⨆ v1, p + 1 ↦ v1) * (⨆ v2, p + 2 ↦ v2) *
      (⨆ v3, p + 3 ↦ v3) * (⨆ v4, p + 4 ↦ v4) * (⨆ v5, p + 5 ↦ v5) *
      (⨆ v6, p + 6 ↦ v6) * (⨆ v7, p + 7 ↦ v7) * (⨆ v8, p + 8 ↦ v8) := by
  have h9 : (9 : ℕ) = (((((((1 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1 := rfl
  conv_lhs => rw [h9]
  simp only [Assn.block_add, block_one_lb]

/-- Bundled irreducible ownership for the 5 flat output binary-TD arrays of `out : RcOutTD`. -/
irreducible_def rcOutArraysAssn (pOutPar capOut : ℕ) (out : RcOutTD) : Assn :=
  Assn.list pOutPar out.outPar *
  Assn.list (pOutPar + capOut) out.outLeft *
  Assn.list (pOutPar + capOut + capOut) out.outRight *
  Assn.list (pOutPar + capOut + capOut + capOut) out.outBL *
  Assn.list (pOutPar + capOut + capOut + capOut + capOut) out.outBag

/-- Bundled irreducible ownership for the 7 working arrays allocated in `[hp5, hp5 + 6*m + m*B0)`. -/
irreducible_def rcWorkPrefixAssn (hp5 m : ℕ) (act outNode botBL botBag : List ℕ) : Assn :=
  Assn.list hp5 act *
  Assn.block (hp5 + m) m *
  Assn.list (hp5 + m + m) (List.replicate m 0) *
  Assn.list (hp5 + m + m + m) (List.replicate m m) *
  Assn.list (hp5 + m + m + m + m) outNode *
  Assn.list (hp5 + m + m + m + m + m) botBL *
  Assn.list (hp5 + m + m + m + m + m + m) botBag

/-- Canonical initial `RcOutTD` produced by `tdLeanRcPrepB`. -/
def rcInitOutTD (m capOut B0 : ℕ) (topBL topBag : List ℕ) : RcOutTD :=
  { outPar := List.replicate capOut capOut
    outLeft := List.replicate capOut capOut
    outRight := List.replicate capOut capOut
    outBL := topBL ++ List.replicate (capOut - m) 0
    outBag := widenBagRowsModel topBag B0 m ++ List.replicate ((capOut - m) * (3 * B0)) 0 }

lemma rcInitOutTD_props {m capOut B0 : ℕ} {topBL topBag : List ℕ}
    (hm_cap : m ≤ capOut) (hbl : topBL.length = m) (hbag : topBag.length = m * B0) :
    let out0 := rcInitOutTD m capOut B0 topBL topBag
    out0.outPar.length = capOut ∧ out0.outLeft.length = capOut ∧
    out0.outRight.length = capOut ∧ out0.outBL.length = capOut ∧
    out0.outBag.length = capOut * (3 * B0) ∧
    (∀ x < m,
      out0.outLeft.getD x capOut = capOut ∧
      out0.outRight.getD x capOut = capOut ∧
      out0.outBL.getD x 0 = topBL.getD x 0 ∧
      flatRow out0.outBag (3 * B0) x = flatRow topBag B0 x ++ List.replicate (2 * B0) 0) := by
  have hwiden_len : (widenBagRowsModel topBag B0 m).length = m * (3 * B0) :=
    widenBagRowsModel_length hbag m le_rfl
  refine ⟨by simp [rcInitOutTD], by simp [rcInitOutTD], by simp [rcInitOutTD],
    by simp [rcInitOutTD, hbl]; wr_omega, ?_, fun x hx => ?_⟩
  · simp only [rcInitOutTD, List.length_append, hwiden_len, List.length_replicate,
      ← Nat.add_mul, Nat.add_sub_of_le hm_cap]
  · refine ⟨by simp [rcInitOutTD, show x < capOut by wr_omega],
      by simp [rcInitOutTD, show x < capOut by wr_omega], ?_, ?_⟩
    · dsimp only [rcInitOutTD]
      rw [List.getD_eq_getElem _ _ (by simp [hbl]; wr_omega),
        List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem _ _ (by wr_omega)]
    · dsimp only [rcInitOutTD]
      have h1 : flatRow (widenBagRowsModel topBag B0 m ++ List.replicate ((capOut - m) * (3 * B0)) 0) (3 * B0) x =
          flatRow (widenBagRowsModel topBag B0 m) (3 * B0) x := by
        unfold flatRow
        have hx1 : (x + 1) * (3 * B0) ≤ m * (3 * B0) := Nat.mul_le_mul_right (3 * B0) hx
        have hx2 : x * (3 * B0) + 3 * B0 = (x + 1) * (3 * B0) := by ring
        rw [List.drop_append_of_le_length (by rw [hwiden_len]; wr_omega),
          List.take_append_of_le_length (by rw [List.length_drop, hwiden_len]; wr_omega)]
      rw [h1, flatRow_widenBagRowsModel hbag hx le_rfl]

lemma reclaim_bin_arrays_lp {pTopBL mCap B0 m : ℕ}
    {topBLm topBagm cParm cLeftm cRightm : List ℕ} {stF : BinTreeState}
    (hm_cap : m ≤ mCap) (hblF : stF.topBL.length = mCap) (hbagF : stF.topBag.length = mCap * B0)
    (hpF : stF.cPar.length = mCap) (hlF : stF.cLeft.length = mCap) (hrF : stF.cRight.length = mCap)
    (hl1 : topBLm.length = m) (hl2 : topBagm.length = m * B0)
    (hl3 : cParm.length = m) (hl4 : cLeftm.length = m) (hl5 : cRightm.length = m) :
    let pTopBag := pTopBL + mCap
    let pCPar := pTopBag + mCap * B0
    let pCLeft := pCPar + mCap
    let pCRight := pCLeft + mCap
    let pRes2 := pCRight + mCap
    Assn.list pTopBL topBLm * Assn.list (pTopBL + m) (stF.topBL.drop m) *
      Assn.list pTopBag topBagm * Assn.list (pTopBag + m * B0) (stF.topBag.drop (m * B0)) *
      Assn.list pCPar cParm * Assn.list (pCPar + m) (stF.cPar.drop m) *
      Assn.list pCLeft cLeftm * Assn.list (pCLeft + m) (stF.cLeft.drop m) *
      Assn.list pCRight cRightm * Assn.list (pCRight + m) (stF.cRight.drop m) *
      Assn.block pRes2 2 ≤
      Assn.block pTopBL (4 * mCap + mCap * B0 + 2) := by
  dsimp only
  have hmB : m * B0 ≤ mCap * B0 := Nat.mul_le_mul_right B0 hm_cap
  have hc1 : Assn.list pTopBL topBLm ≤ Assn.block pTopBL m := hl1 ▸ list_le_block_lb _ _
  have hc2 : Assn.list (pTopBL + m) (stF.topBL.drop m) ≤ Assn.block (pTopBL + m) (mCap - m) := by
    simpa [hblF] using list_le_block_lb (pTopBL + m) (stF.topBL.drop m)
  have hc3 : Assn.list (pTopBL + mCap) topBagm ≤ Assn.block (pTopBL + mCap) (m * B0) := hl2 ▸ list_le_block_lb _ _
  have hc4 : Assn.list (pTopBL + mCap + m * B0) (stF.topBag.drop (m * B0)) ≤
      Assn.block (pTopBL + mCap + m * B0) (mCap * B0 - m * B0) := by
    simpa [hbagF] using list_le_block_lb (pTopBL + mCap + m * B0) (stF.topBag.drop (m * B0))
  have hc5 : Assn.list (pTopBL + mCap + mCap * B0) cParm ≤ Assn.block (pTopBL + mCap + mCap * B0) m :=
    hl3 ▸ list_le_block_lb _ _
  have hc6 : Assn.list (pTopBL + mCap + mCap * B0 + m) (stF.cPar.drop m) ≤
      Assn.block (pTopBL + mCap + mCap * B0 + m) (mCap - m) := by
    simpa [hpF] using list_le_block_lb _ (stF.cPar.drop m)
  have hc7 : Assn.list (pTopBL + mCap + mCap * B0 + mCap) cLeftm ≤
      Assn.block (pTopBL + mCap + mCap * B0 + mCap) m := hl4 ▸ list_le_block_lb _ _
  have hc8 : Assn.list (pTopBL + mCap + mCap * B0 + mCap + m) (stF.cLeft.drop m) ≤
      Assn.block (pTopBL + mCap + mCap * B0 + mCap + m) (mCap - m) := by
    simpa [hlF] using list_le_block_lb _ (stF.cLeft.drop m)
  have hc9 : Assn.list (pTopBL + mCap + mCap * B0 + mCap + mCap) cRightm ≤
      Assn.block (pTopBL + mCap + mCap * B0 + mCap + mCap) m := hl5 ▸ list_le_block_lb _ _
  have hc10 : Assn.list (pTopBL + mCap + mCap * B0 + mCap + mCap + m) (stF.cRight.drop m) ≤
      Assn.block (pTopBL + mCap + mCap * B0 + mCap + mCap + m) (mCap - m) := by
    simpa [hrF] using list_le_block_lb _ (stF.cRight.drop m)
  have hp1 : Assn.list pTopBL topBLm * Assn.list (pTopBL + m) (stF.topBL.drop m) ≤ Assn.block pTopBL mCap := by
    refine le_trans (mul_le_mul' hc1 hc2) (le_of_eq ?_)
    rw [← Assn.block_add]; congr 1; wr_omega
  have hp2 : Assn.list (pTopBL + mCap) topBagm *
      Assn.list (pTopBL + mCap + m * B0) (stF.topBag.drop (m * B0)) ≤
      Assn.block (pTopBL + mCap) (mCap * B0) := by
    refine le_trans (mul_le_mul' hc3 hc4) (le_of_eq ?_)
    rw [← Assn.block_add]; congr 1; wr_omega
  have hp3 : Assn.list (pTopBL + mCap + mCap * B0) cParm *
      Assn.list (pTopBL + mCap + mCap * B0 + m) (stF.cPar.drop m) ≤
      Assn.block (pTopBL + mCap + mCap * B0) mCap := by
    refine le_trans (mul_le_mul' hc5 hc6) (le_of_eq ?_)
    rw [← Assn.block_add]; congr 1; wr_omega
  have hp4 : Assn.list (pTopBL + mCap + mCap * B0 + mCap) cLeftm *
      Assn.list (pTopBL + mCap + mCap * B0 + mCap + m) (stF.cLeft.drop m) ≤
      Assn.block (pTopBL + mCap + mCap * B0 + mCap) mCap := by
    refine le_trans (mul_le_mul' hc7 hc8) (le_of_eq ?_)
    rw [← Assn.block_add]; congr 1; wr_omega
  have hp5 : Assn.list (pTopBL + mCap + mCap * B0 + mCap + mCap) cRightm *
      Assn.list (pTopBL + mCap + mCap * B0 + mCap + mCap + m) (stF.cRight.drop m) ≤
      Assn.block (pTopBL + mCap + mCap * B0 + mCap + mCap) mCap := by
    refine le_trans (mul_le_mul' hc9 hc10) (le_of_eq ?_)
    rw [← Assn.block_add]; congr 1; wr_omega
  have hc11 : Assn.block (pTopBL + mCap + mCap * B0 + mCap + mCap + mCap) 2 ≤
      Assn.block (pTopBL + mCap + mCap * B0 + mCap + mCap + mCap) 2 := le_rfl
  have hcomb := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hp1 hp2) hp3) hp4) hp5) hc11
  refine le_trans (le_of_eq (by ac_rfl)) (le_trans hcomb (le_of_eq ?_))
  rw [← Assn.block_add,
    show pTopBL + mCap + mCap * B0 = pTopBL + (mCap + mCap * B0) by wr_omega, ← Assn.block_add,
    show pTopBL + (mCap + mCap * B0) + mCap = pTopBL + (mCap + mCap * B0 + mCap) by wr_omega, ← Assn.block_add,
    show pTopBL + (mCap + mCap * B0 + mCap) + mCap = pTopBL + (mCap + mCap * B0 + mCap + mCap) by wr_omega,
    ← Assn.block_add,
    show pTopBL + (mCap + mCap * B0 + mCap + mCap) + mCap = pTopBL + (mCap + mCap * B0 + mCap + mCap + mCap) by wr_omega,
    ← Assn.block_add]
  congr 1; wr_omega

lemma reclaim_rc_work_prefix_lp {hp5 m B0 : ℕ} {actF outNodeF botBLF botBagF : List ℕ}
    (ha : actF.length = m) (ho : outNodeF.length = m) (hb : botBLF.length = m) (hbg : botBagF.length = m * B0) :
    rcWorkPrefixAssn hp5 m actF outNodeF botBLF botBagF ≤ Assn.block hp5 (6 * m + m * B0) := by
  rw [rcWorkPrefixAssn_def]
  have h1 : Assn.list hp5 actF ≤ Assn.block hp5 m := ha ▸ list_le_block_lb _ _
  have h3 : Assn.list (hp5 + m + m) (List.replicate m 0) ≤ Assn.block (hp5 + m + m) m := by
    simpa using list_le_block_lb (hp5 + m + m) (List.replicate m 0)
  have h4 : Assn.list (hp5 + m + m + m) (List.replicate m m) ≤ Assn.block (hp5 + m + m + m) m := by
    simpa using list_le_block_lb (hp5 + m + m + m) (List.replicate m m)
  have h5 : Assn.list (hp5 + m + m + m + m) outNodeF ≤ Assn.block (hp5 + m + m + m + m) m :=
    ho ▸ list_le_block_lb _ _
  have h6 : Assn.list (hp5 + m + m + m + m + m) botBLF ≤ Assn.block (hp5 + m + m + m + m + m) m :=
    hb ▸ list_le_block_lb _ _
  have h7 : Assn.list (hp5 + m + m + m + m + m + m) botBagF ≤ Assn.block (hp5 + m + m + m + m + m + m) (m * B0) :=
    hbg ▸ list_le_block_lb _ _
  have h2 : Assn.block (hp5 + m) m ≤ Assn.block (hp5 + m) m := le_rfl
  have hcomb := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
    (mul_le_mul' h1 h2) h3) h4) h5) h6) h7
  refine le_trans hcomb (le_of_eq ?_)
  rw [← Assn.block_add,
    show hp5 + m + m = hp5 + (m + m) by wr_omega, ← Assn.block_add,
    show hp5 + (m + m) + m = hp5 + (m + m + m) by wr_omega, ← Assn.block_add,
    show hp5 + (m + m + m) + m = hp5 + (m + m + m + m) by wr_omega, ← Assn.block_add,
    show hp5 + (m + m + m + m) + m = hp5 + (m + m + m + m + m) by wr_omega, ← Assn.block_add,
    show hp5 + (m + m + m + m + m) + m = hp5 + (m + m + m + m + m + m) by wr_omega, ← Assn.block_add]
  congr 1; wr_omega

end LeanRcPrepHelpers

/-! ## 1. `tdWriteHdr9` (`O(1)`) -/

section WriteHdr9

wram_def tdWriteHdr9 (p, v0, v1, v2, v3, v4, v5, v6, v7, v8) {
  mem[p] := v0
  mem[p + 1] := v1
  mem[p + 2] := v2
  mem[p + 3] := v3
  mem[p + 4] := v4
  mem[p + 5] := v5
  mem[p + 6] := v6
  mem[p + 7] := v7
  mem[p + 8] := v8
  return 0
}

structure WriteHdr9In where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  v3 : ℕ
  v4 : ℕ
  v5 : ℕ
  v6 : ℕ
  v7 : ℕ
  v8 : ℕ

def tdWriteHdr9Spec (ws : ℕ) : Spec WriteHdr9In where
  pre := fun d args =>
    ⨆ (p : ℕ),
      ⌜args = [p, d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7, d.v8] ∧
        p + 9 < 2 ^ ws ∧
        d.v0 < 2 ^ ws ∧ d.v1 < 2 ^ ws ∧ d.v2 < 2 ^ ws ∧ d.v3 < 2 ^ ws ∧
        d.v4 < 2 ^ ws ∧ d.v5 < 2 ^ ws ∧ d.v6 < 2 ^ ws ∧ d.v7 < 2 ^ ws ∧ d.v8 < 2 ^ ws⌝ *
      Assn.block p 9
  post := fun d args ret =>
    ⨆ (p : ℕ),
      ⌜args = [p, d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7, d.v8] ∧ ret = 0⌝ *
      Assn.list p [d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7, d.v8]

theorem tdWriteHdr9_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some tdWriteHdr9) :
    Meets ws prog f ((tdWriteHdr9Spec ws).withCost fun _ _ => 70) := by
  sep_enter d with hp hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8
  sep_words
  sep_apply block_nine_split_lp p
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (show (p ↦ d.v0) * (p + 1 ↦ d.v1) * (p + 2 ↦ d.v2) * (p + 3 ↦ d.v3) *
      (p + 4 ↦ d.v4) * (p + 5 ↦ d.v5) * (p + 6 ↦ d.v6) * (p + 7 ↦ d.v7) * (p + 8 ↦ d.v8) =
      Assn.list p [d.v0, d.v1, d.v2, d.v3, d.v4, d.v5, d.v6, d.v7, d.v8] by
    simp [Assn.list, mul_assoc])
  sep_step -- return 0

end WriteHdr9

/-! ## 2. `tdLeanRcPrepA`: Remap Sentinels & Initialize Working Prefix Arrays -/

section LeanRcPrepA

wram_def tdLeanRcPrepA (remapP initRangeP copyP fillP : ℕ)
    (m, mCap, B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5) {
  pAct := hp5
  pActNext := pAct + m
  pRole := pActNext + m
  pPartner := pRole + m
  pOutNode := pPartner + m
  pBotBL := pOutNode + m
  pBotBag := pBotBL + m
  pOutPar := pBotBag + m * B0
  _r1 := remapP(pCPar, m, mCap)
  _r2 := remapP(pCLeft, m, mCap)
  _r3 := remapP(pCRight, m, mCap)
  _r4 := initRangeP(pAct, m)
  _r5 := initRangeP(pOutNode, m)
  _r6 := fillP(pRole, m, 0)
  _r7 := fillP(pPartner, m, m)
  _r8 := copyP(pTopBL, pBotBL, m)
  _r9 := copyP(pTopBag, pBotBag, m * B0)
  return pOutPar
}

structure RcPrepAIn where
  m : ℕ
  mCap : ℕ
  B0 : ℕ
  topBL : List ℕ
  topBag : List ℕ
  cPar : List ℕ
  cLeft : List ℕ
  cRight : List ℕ

def tdLeanRcPrepASpec (ws : ℕ) : Spec RcPrepAIn where
  pre := fun d args =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (hp5 : ℕ),
      ⌜args = [d.m, d.mCap, d.B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5] ∧
        d.topBL.length = d.m ∧ d.topBag.length = d.m * d.B0 ∧
        d.cPar.length = d.m ∧ d.cLeft.length = d.m ∧ d.cRight.length = d.m ∧
        pTopBL + d.m < 2 ^ ws ∧ pTopBag + d.m * d.B0 < 2 ^ ws ∧
        pCPar + d.m < 2 ^ ws ∧ pCLeft + d.m < 2 ^ ws ∧ pCRight + d.m < 2 ^ ws ∧
        hp5 + 6 * d.m + d.m * d.B0 + 32 < 2 ^ ws ∧
        d.mCap + d.m + d.m * d.B0 + d.B0 + 32 < 2 ^ ws⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      Assn.list pCPar d.cPar * Assn.list pCLeft d.cLeft * Assn.list pCRight d.cRight *
      Assn.free hp5 (6 * d.m + d.m * d.B0)
  post := fun d args pOutPar =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pCPar : ℕ) (pCLeft : ℕ) (pCRight : ℕ) (hp5 : ℕ),
      ⌜args = [d.m, d.mCap, d.B0, pTopBL, pTopBag, pCPar, pCLeft, pCRight, hp5] ∧
        pOutPar = hp5 + 6 * d.m + d.m * d.B0⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      Assn.list pCPar (d.cPar.map fun v => if v = d.mCap then d.m else v) *
      Assn.list pCLeft (d.cLeft.map fun v => if v = d.mCap then d.m else v) *
      Assn.list pCRight (d.cRight.map fun v => if v = d.mCap then d.m else v) *
      rcWorkPrefixAssn hp5 d.m (List.range d.m) (List.range d.m) d.topBL d.topBag

private lemma carve_prepA_free (hp5 m B0 : ℕ) :
    Assn.free hp5 (6 * m + m * B0) ≤
      Assn.block hp5 m * Assn.block (hp5 + m) m *
      Assn.list (hp5 + m + m) (List.replicate m 0) *
      Assn.list (hp5 + m + m + m) (List.replicate m 0) *
      Assn.block (hp5 + m + m + m + m) m *
      Assn.list (hp5 + m + m + m + m + m) (List.replicate m 0) *
      Assn.list (hp5 + m + m + m + m + m + m) (List.replicate (m * B0) 0) := by
  have hsplit : 6 * m + m * B0 = m + (m + (m + (m + (m + (m + m * B0))))) := by wr_omega
  rw [hsplit, free_split_le hp5 m, free_split_le (hp5 + m) m, free_split_le (hp5 + m + m) m,
    free_split_le (hp5 + m + m + m) m, free_split_le (hp5 + m + m + m + m) m,
    free_split_le (hp5 + m + m + m + m + m) m]
  exact le_trans (mul_le_mul' (free_le_block_lb _ _) (mul_le_mul' (free_le_block_lb _ _)
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' (free_le_block_lb _ _)
      (mul_le_mul' le_rfl le_rfl)))))) (le_of_eq (by unfold Assn.free; ac_rfl))

theorem tdLeanRcPrepA_meets {ws : ℕ} {prog : Program}
    {f remapP initRangeP copyP fillP : ℕ} {Krem Krg Kcopy Kfill : ℕ}
    (hf : prog.procs[f]? = some (tdLeanRcPrepA remapP initRangeP copyP fillP))
    (hrem : Meets ws prog remapP ((tdRemapSentinelSpec ws).withCost fun (m, _, _) _ => Krem * (m + 1)))
    (hrg : Meets ws prog initRangeP ((tdInitRangeSpec ws).withCost fun m _ => Krg * (m + 1)))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => Kcopy * (xs.length + 1)))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1))) :
    Meets ws prog f ((tdLeanRcPrepASpec ws).withCost fun d _ =>
      3 * (Krem * (d.m + 1)) + 2 * (Krg * (d.m + 1)) + 2 * (Kfill * (d.m + 1)) +
        Kcopy * (d.m + 1) + Kcopy * (d.m * d.B0 + 1) + 140) := by
  sep_enter d with hbl hbag hp0 hl0 hr0 hpBL hpBag hpP hpL hpR hhp5 hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- pAct := hp5
  sep_step -- pActNext := pAct + m
  try subst hpActNext
  sep_step -- pRole := pActNext + m
  try subst hpRole
  sep_step -- pPartner := pRole + m
  try subst hpPartner
  sep_step -- pOutNode := pPartner + m
  try subst hpOutNode
  sep_step -- pBotBL := pOutNode + m
  try subst hpBotBL
  sep_step -- pBotBag := pBotBL + m
  try subst hpBotBag
  sep_step -- pOutPar := pBotBag + m * B0
  try subst hpOutPar
  sep_apply carve_prepA_free hp5 d.m d.B0
  sep_step from (d.m, d.mCap, d.cPar)
  sep_step from (d.m, d.mCap, d.cLeft)
  sep_step from (d.m, d.mCap, d.cRight)
  sep_step from d.m
  sep_step from d.m
  sep_step from (List.replicate d.m 0, 0)
  sep_step from (List.replicate d.m 0, d.m)
  sep_step from (d.topBL, List.replicate d.m 0)
  sep_step from (d.topBag, List.replicate (d.m * d.B0) 0)
  sep_apply (show Assn.list hp5 (List.range d.m) * Assn.block (hp5 + d.m) d.m *
      Assn.list (hp5 + d.m + d.m) (List.replicate (List.replicate d.m 0).length 0) *
      Assn.list (hp5 + d.m + d.m + d.m) (List.replicate (List.replicate d.m 0).length d.m) *
      Assn.list (hp5 + d.m + d.m + d.m + d.m) (List.range d.m) *
      Assn.list (hp5 + d.m + d.m + d.m + d.m + d.m) d.topBL *
      Assn.list (hp5 + d.m + d.m + d.m + d.m + d.m + d.m) d.topBag =
      rcWorkPrefixAssn hp5 d.m (List.range d.m) (List.range d.m) d.topBL d.topBag by
    rw [rcWorkPrefixAssn_def]; simp)
  sep_step -- return pOutPar
  simp only [List.length_replicate, hbl, hbag]; push_cast; wr_linarith

end LeanRcPrepA

/-! ## 3. `tdLeanRcPrepB`: Initialize Output Binary-TD Arrays -/

section LeanRcPrepB

wram_def tdLeanRcPrepB (copyP fillP widenP : ℕ) (m, capOut, B0, pTopBL, pTopBag, pOutPar) {
  B3 := 3 * B0
  pOutLeft := pOutPar + capOut
  pOutRight := pOutLeft + capOut
  pOutBL := pOutRight + capOut
  pOutBag := pOutBL + capOut
  pTmp := pOutBag + capOut * B3
  _r1 := fillP(pOutPar, capOut, capOut)
  _r2 := fillP(pOutLeft, capOut, capOut)
  _r3 := fillP(pOutRight, capOut, capOut)
  _r4 := copyP(pTopBL, pOutBL, m)
  _r5 := widenP(pTopBag, pOutBag, m, B0)
  return pTmp
}

structure RcPrepBIn where
  m : ℕ
  capOut : ℕ
  B0 : ℕ
  topBL : List ℕ
  topBag : List ℕ

def tdLeanRcPrepBSpec (ws : ℕ) : Spec RcPrepBIn where
  pre := fun d args =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pOutPar : ℕ),
      ⌜args = [d.m, d.capOut, d.B0, pTopBL, pTopBag, pOutPar] ∧
        d.m ≤ d.capOut ∧
        d.topBL.length = d.m ∧ d.topBag.length = d.m * d.B0 ∧
        pTopBL + d.m < 2 ^ ws ∧ pTopBag + d.m * d.B0 < 2 ^ ws ∧
        pOutPar + 4 * d.capOut + d.capOut * (3 * d.B0) + 32 < 2 ^ ws ∧
        d.capOut * (3 * d.B0) + d.capOut + 3 * d.B0 + d.m + 32 < 2 ^ ws⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      Assn.free pOutPar (4 * d.capOut + d.capOut * (3 * d.B0))
  post := fun d args pTmp =>
    ⨆ (pTopBL : ℕ) (pTopBag : ℕ) (pOutPar : ℕ),
      ⌜args = [d.m, d.capOut, d.B0, pTopBL, pTopBag, pOutPar] ∧
        pTmp = pOutPar + 4 * d.capOut + d.capOut * (3 * d.B0)⌝ *
      Assn.list pTopBL d.topBL * Assn.list pTopBag d.topBag *
      rcOutArraysAssn pOutPar d.capOut (rcInitOutTD d.m d.capOut d.B0 d.topBL d.topBag)

private lemma carve_prepB_free (pOutPar m capOut B0 : ℕ) (hm : m ≤ capOut) :
    Assn.free pOutPar (4 * capOut + capOut * (3 * B0)) =
      Assn.list pOutPar (List.replicate capOut 0) *
      Assn.list (pOutPar + capOut) (List.replicate capOut 0) *
      Assn.list (pOutPar + capOut + capOut) (List.replicate capOut 0) *
      Assn.list (pOutPar + capOut + capOut + capOut) (List.replicate m 0) *
      Assn.free (pOutPar + capOut + capOut + capOut + m) (capOut - m) *
      Assn.list (pOutPar + capOut + capOut + capOut + capOut) (List.replicate (m * (3 * B0)) 0) *
      Assn.free (pOutPar + capOut + capOut + capOut + capOut + m * (3 * B0)) ((capOut - m) * (3 * B0)) := by
  have h1 : m * (3 * B0) + (capOut - m) * (3 * B0) = capOut * (3 * B0) := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hm]
  have hsplit : 4 * capOut + capOut * (3 * B0) =
      capOut + (capOut + (capOut + (m + ((capOut - m) + (m * (3 * B0) + (capOut - m) * (3 * B0)))))) := by
    wr_omega
  rw [hsplit, free_split_le pOutPar capOut, free_split_le (pOutPar + capOut) capOut,
    free_split_le (pOutPar + capOut + capOut) capOut,
    free_split_le (pOutPar + capOut + capOut + capOut) m,
    free_split_le (pOutPar + capOut + capOut + capOut + m) (capOut - m),
    show pOutPar + capOut + capOut + capOut + m + (capOut - m) = pOutPar + capOut + capOut + capOut + capOut by wr_omega,
    free_split_le (pOutPar + capOut + capOut + capOut + capOut) (m * (3 * B0))]
  unfold Assn.free; ac_rfl

private lemma assemble_prepB_out (pOutPar m capOut B0 : ℕ) (topBL topBag : List ℕ)
    (hbl : topBL.length = m) (hbag : topBag.length = m * B0) :
    Assn.list pOutPar (List.replicate capOut capOut) *
      Assn.list (pOutPar + capOut) (List.replicate capOut capOut) *
      Assn.list (pOutPar + capOut + capOut) (List.replicate capOut capOut) *
      Assn.list (pOutPar + capOut + capOut + capOut) topBL *
      Assn.free (pOutPar + capOut + capOut + capOut + m) (capOut - m) *
      Assn.list (pOutPar + capOut + capOut + capOut + capOut) (widenBagRowsModel topBag B0 m) *
      Assn.free (pOutPar + capOut + capOut + capOut + capOut + m * (3 * B0)) ((capOut - m) * (3 * B0)) =
      rcOutArraysAssn pOutPar capOut (rcInitOutTD m capOut B0 topBL topBag) := by
  rw [rcOutArraysAssn_def]
  unfold rcInitOutTD Assn.free
  dsimp only
  rw [Assn.list_append, Assn.list_append, hbl, widenBagRowsModel_length hbag m le_rfl]
  ac_rfl

theorem tdLeanRcPrepB_meets {ws : ℕ} {prog : Program}
    {f copyP fillP widenP : ℕ} {Kcopy Kfill Kwid : ℕ}
    (hf : prog.procs[f]? = some (tdLeanRcPrepB copyP fillP widenP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => Kcopy * (xs.length + 1)))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1)))
    (hwid : Meets ws prog widenP ((tdWidenBagRowsSpec ws).withCost fun (m, B0, _) _ => Kwid * (m * (B0 + 1) + 1))) :
    Meets ws prog f ((tdLeanRcPrepBSpec ws).withCost fun d _ =>
      3 * (Kfill * (d.capOut + 1)) + Kcopy * (d.m + 1) + Kwid * (d.m * (d.B0 + 1) + 1) + 120) := by
  sep_enter d with hm_cap hbl hbag hpBL hpBag hpOut hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hm3B_le : d.m * (3 * d.B0) ≤ d.capOut * (3 * d.B0) := Nat.mul_le_mul_right _ hm_cap
  sep_step -- B3 := 3 * B0
  try subst hB3
  sep_step -- pOutLeft := pOutPar + capOut
  try subst hpOutLeft
  sep_step -- pOutRight := pOutLeft + capOut
  try subst hpOutRight
  sep_step -- pOutBL := pOutRight + capOut
  try subst hpOutBL
  sep_step -- pOutBag := pOutBL + capOut
  try subst hpOutBag
  sep_step -- pTmp := pOutBag + capOut * B3
  try subst hpTmp
  sep_apply carve_prepB_free pOutPar d.m d.capOut d.B0 hm_cap
  sep_step from (List.replicate d.capOut 0, d.capOut)
  sep_step from (List.replicate d.capOut 0, d.capOut)
  sep_step from (List.replicate d.capOut 0, d.capOut)
  sep_step from (d.topBL, List.replicate d.m 0)
  sep_step from (d.m, d.B0, d.topBag)
  sep_apply (show Assn.list pOutPar (List.replicate (List.replicate d.capOut 0).length d.capOut) *
      Assn.list (pOutPar + d.capOut) (List.replicate (List.replicate d.capOut 0).length d.capOut) *
      Assn.list (pOutPar + d.capOut + d.capOut) (List.replicate (List.replicate d.capOut 0).length d.capOut) *
      Assn.list (pOutPar + d.capOut + d.capOut + d.capOut) d.topBL *
      Assn.free (pOutPar + d.capOut + d.capOut + d.capOut + d.m) (d.capOut - d.m) *
      Assn.list (pOutPar + d.capOut + d.capOut + d.capOut + d.capOut) (widenBagRowsModel d.topBag d.B0 d.m) *
      Assn.free (pOutPar + d.capOut + d.capOut + d.capOut + d.capOut + d.m * (3 * d.B0)) ((d.capOut - d.m) * (3 * d.B0)) =
      rcOutArraysAssn pOutPar d.capOut (rcInitOutTD d.m d.capOut d.B0 d.topBL d.topBag) by
    simpa only [List.length_replicate] using assemble_prepB_out pOutPar d.m d.capOut d.B0 d.topBL d.topBag hbl hbag)
  sep_step -- return pTmp
  simp only [List.length_replicate, hbl]; push_cast; wr_linarith

end LeanRcPrepB

end MinorDecomp.Dyn
