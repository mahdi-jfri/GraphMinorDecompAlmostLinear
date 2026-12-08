module

public import MinorDecomp.Dyn.WramImproveHeightSub
public import MinorDecomp.Dyn.WramDynInitCalc

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Live-Node Unbalanced-Prefix Driver and Reversed-Prefix Wrapper (`[Dyn2023, §6.2]`)

Verifies three Word-RAM components used by `dynImproveHeight`:
1. `dynImproveUnbalStep_meets`: live-node-only specification for `hiGetUnbalStep`
   (`WramHeightDriver.lean`) calling `dynImproveLongestPath_meets` and `hiFilterPush_meets`.
2. `dynImproveUnbalLoop_meets`: tight `O(|W|)` specification for `hiGetUnbalLoop`
   (`WramHeightDriver.lean`), charging each step `460 * H` against the exact growth
   `lp.1.length = H` of `outW`.
3. `dynImproveUnbalPrefix` and `dynImproveUnbalPrefix_meets`: computes `a := dynFindSeqLen`,
   fills `seqH[2..a]` and `seqN[2..a]` overflow-safely via `dynImproveFillSeqs`, runs
   `hiGetUnbalLoop` from `(root, 1)`, reverses `pOutW[0..wLen)` in place via
   `dynImproveReverse` into bottom-up `RefPrefixOk` order, and repacks the scratch arena.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Pure Model Lemmas and Live-Node `hiGetUnbalStep` -/

section LiveUnbalStep

private lemma block_one_split_unb (p : ℕ) :
    Assn.block p 1 = ⨆ v : ℕ, Assn.list p [v] := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

private lemma block_two_split_unb (p : ℕ) :
    Assn.block p 2 = ⨆ a : ℕ, ⨆ b : ℕ, Assn.list p [a, b] := by
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 2
    · cases l with
      | nil => simp at hl
      | cons a l1 =>
        cases l1 with
        | nil => simp at hl
        | cons b l2 =>
          cases l2 with
          | nil =>
            simp only [hl, Assn.pure_true, one_mul]
            exact le_trans (le_iSup (fun b' => Assn.list p [a, b']) b)
              (le_iSup (fun a' => ⨆ b', Assn.list p [a', b']) a)
          | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a; rw [iSup_le_iff]; intro b
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 2⌝ * Assn.list p l) [a, b])

private lemma list_split_last_block_unb (p : ℕ) (l : List ℕ) (cap : ℕ)
    (hne : 0 < l.length) (hle : l.length ≤ cap) :
    Assn.list p l * Assn.block (p + l.length) (cap - l.length) ≤
      Assn.list p (l.take (l.length - 1)) *
        Assn.block (p + (l.length - 1)) (cap - (l.length - 1)) := by
  have hlen : (l.take (l.length - 1)).length = l.length - 1 := by simp
  have hdecomp : l = l.take (l.length - 1) ++ [l[l.length - 1]'(by wr_omega)] := by
    have := List.take_append_drop (l.length - 1) l
    have hdrop : l.drop (l.length - 1) = [l[l.length - 1]'(by wr_omega)] := by
      apply List.ext_getElem
      · simp; wr_omega
      · intro i hi1 hi2
        simp only [List.length_singleton] at hi2
        have hi0 : i = 0 := by wr_omega
        subst hi0
        simp [List.getElem_drop]
    rw [hdrop] at this; exact this.symm
  have hA : Assn.list p l =
      Assn.list p (l.take (l.length - 1)) * Assn.list (p + (l.length - 1)) [l[l.length - 1]'(by wr_omega)] := by
    conv_lhs => rw [hdecomp]
    rw [Assn.list_append, hlen]
  rw [hA]
  have h1 : Assn.list (p + (l.length - 1)) [l[l.length - 1]'(by wr_omega)] ≤
      Assn.block (p + (l.length - 1)) 1 := Assn.list_le_block rfl
  have h2 : Assn.block (p + (l.length - 1)) 1 * Assn.block (p + l.length) (cap - l.length) =
      Assn.block (p + (l.length - 1)) (cap - (l.length - 1)) := by
    have haddr : p + l.length = p + (l.length - 1) + 1 := by wr_omega
    have hsz : 1 + (cap - l.length) = cap - (l.length - 1) := by wr_omega
    rw [haddr, ← Assn.block_add, hsz]
  calc Assn.list p (l.take (l.length - 1)) *
        Assn.list (p + (l.length - 1)) [l[l.length - 1]'(by wr_omega)] *
        Assn.block (p + l.length) (cap - l.length)
      = Assn.list p (l.take (l.length - 1)) *
        (Assn.list (p + (l.length - 1)) [l[l.length - 1]'(by wr_omega)] *
         Assn.block (p + l.length) (cap - l.length)) := by ac_rfl
    _ ≤ Assn.list p (l.take (l.length - 1)) *
        (Assn.block (p + (l.length - 1)) 1 * Assn.block (p + l.length) (cap - l.length)) :=
      Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le h1 le_rfl)
    _ = _ := by rw [h2]

private lemma hiLongestPathModel_len_le_unb (cap : ℕ) (leftList rightList heightList : List ℕ) :
    ∀ fuel cur,
      (hiLongestPathModel cap leftList rightList heightList fuel cur).1.length ≤ fuel ∧
      (hiLongestPathModel cap leftList rightList heightList fuel cur).2.length ≤ fuel
  | 0, _ => by simp [hiLongestPathModel]
  | fuel + 1, cur => by
    dsimp only [hiLongestPathModel]
    split_ifs with hc
    · have ih := hiLongestPathModel_len_le_unb cap leftList rightList heightList fuel
        (hiPathStep cap leftList rightList heightList cur).1
      constructor
      · simp only [List.length_cons]; wr_omega
      · cases (hiPathStep cap leftList rightList heightList cur).2 <;> simp only [List.length_cons] <;> wr_omega
    · simp

/-- Live-node specification for `hiGetUnbalStep` (`WramHeightDriver.lean`). -/
def dynImproveUnbalStepSpec (ws : ℕ) (Live : ℕ → Prop) : Spec HiUnbalStepIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pSize : ℕ) (pSeqH : ℕ) (pSeqN : ℕ)
      (pStN : ℕ) (pStJ : ℕ) (pOutW : ℕ) (pSide : ℕ) (pSLenBox : ℕ) (oldSLen : ℕ) (pRes : ℕ),
      ⌜args = [pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
          pStN, pStJ, d.st.stN.length, pOutW, d.st.outW.length, pSide, pSLenBox, pRes, d.cap, d.a] ∧
        pRes + 2 < 2 ^ ws ∧ pOutW + d.capW ≤ 2 ^ ws ∧ HiUnbalStepLivePre ws Live d⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.list pSeqH d.seqHList * Assn.list pSeqN d.seqNList *
      Assn.list pStN d.st.stN * Assn.block (pStN + d.st.stN.length) (d.capSt - d.st.stN.length) *
      Assn.list pStJ d.st.stJ * Assn.block (pStJ + d.st.stJ.length) (d.capSt - d.st.stJ.length) *
      Assn.list pOutW d.st.outW * Assn.block (pOutW + d.st.outW.length) (d.capW - d.st.outW.length) *
      Assn.block pSide d.capSide * (pSLenBox ↦ oldSLen) * Assn.block pRes 2
  post := fun d args r =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pSize : ℕ) (pSeqH : ℕ) (pSeqN : ℕ)
      (pStN : ℕ) (pStJ : ℕ) (pOutW : ℕ) (pSide : ℕ) (pSLenBox : ℕ) (newSLen : ℕ) (pRes : ℕ),
      let st' := hiUnbalStepModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList d.st
      ⌜args = [pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
          pStN, pStJ, d.st.stN.length, pOutW, d.st.outW.length, pSide, pSLenBox, pRes, d.cap, d.a] ∧
        r = 0⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.list pSeqH d.seqHList * Assn.list pSeqN d.seqNList *
      Assn.list pStN st'.stN * Assn.block (pStN + st'.stN.length) (d.capSt - st'.stN.length) *
      Assn.list pStJ st'.stJ * Assn.block (pStJ + st'.stJ.length) (d.capSt - st'.stJ.length) *
      Assn.list pOutW st'.outW * Assn.block (pOutW + st'.outW.length) (d.capW - st'.outW.length) *
      Assn.block pSide d.capSide * (pSLenBox ↦ newSLen) *
      Assn.list pRes [st'.stN.length, st'.outW.length]

set_option maxHeartbeats 800000 in
theorem dynImproveUnbalStep_meets {ws : ℕ} {Live : ℕ → Prop} {prog : Program}
    {f longPathP filterPushP : ℕ}
    (hp : prog.procs[f]? = some (hiGetUnbalStep longPathP filterPushP))
    (hLP : Meets ws prog longPathP ((dynImproveLongestPathSpec ws Live).withCost fun d _ =>
      100 * d.heightList.getD d.r 0 + 50))
    (hFP : Meets ws prog filterPushP ((hiFilterPushSpec ws).withCost fun d _ =>
      80 * d.side.length + 40)) :
    Meets ws prog f ((dynImproveUnbalStepSpec ws Live).withCost fun d _ =>
      let r := d.st.stN.getD (d.st.stN.length - 1) 0
      200 * d.heightList.getD r 0 + 200) := by
  sep_enter d with hpRes_ws hpOutW_ws hpre
  rcases hpre with ⟨htop_pos, hstJ_len, htop_cap, hllen, hrlen, hhlen, hslen, hseqH_len, hseqN_len,
    hr_live, hlive, hlp_len1_eq, houtW_cap, hside_cap, hpush_cap, hside_lt, hja_ws, hws⟩
  sep_apply (block_two_split_unb pRes)
  sep_words
  wr_set top := d.st.stN.length
  wr_set top1 := top - 1
  wr_set r0 := d.st.stN.getD top1 0
  wr_set j0 := d.st.stJ.getD top1 0
  wr_set H := d.heightList.getD r0 0
  wr_set lp := hiLongestPathModel d.cap d.leftList d.rightList d.heightList H r0
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hH_pos : 1 ≤ H := (hlive r0 hr_live).2.2.2.2.2
  have hpOutW_add_ws : pOutW + d.st.outW.length < 2 ^ ws := by wr_omega
  have hr_get : d.st.stN[top1]'(by wr_omega) = r0 := (List.getD_eq_getElem d.st.stN 0 (by wr_omega)).symm
  have hj_get : d.st.stJ[top1]'(by wr_omega) = j0 := (List.getD_eq_getElem d.st.stJ 0 (by wr_omega)).symm
  have hlp_len1 : lp.1.length ≤ H := le_of_eq hlp_len1_eq
  have hlp_len2 : lp.2.length ≤ H := (hiLongestPathModel_len_le_unb d.cap d.leftList d.rightList d.heightList H r0).2
  have hstN1_len : (d.st.stN.take top1).length = top1 := by simp [top1, top]
  have hstJ1_len : (d.st.stJ.take top1).length = top1 := by simp [top1, hstJ_len, top]
  sep_step -- top1 := top - 1
  sep_step -- r := mem[pStN + top1]
  sep_step -- j := mem[pStJ + top1]
  have hr_eq : r = r0 := by rw [hr, hr_get]
  have hj_eq : j = j0 := by rw [hj, hj_get]
  rw [hr_eq, hj_eq]
  have hremW : d.capW - d.st.outW.length = H + (d.capW - d.st.outW.length - H) := by wr_omega
  sep_apply (show Assn.block (pOutW + d.st.outW.length) (d.capW - d.st.outW.length) =
    Assn.block (pOutW + d.st.outW.length) H *
    Assn.block (pOutW + d.st.outW.length + H) (d.capW - d.st.outW.length - H) by
    conv_lhs => rw [hremW, Assn.block_add])
  have hremS : d.capSide = H + (d.capSide - H) := by wr_omega
  sep_apply (show Assn.block pSide d.capSide =
    Assn.block pSide H * Assn.block (pSide + H) (d.capSide - H) by
    conv_lhs => rw [hremS, Assn.block_add])
  sep_step from (HiLongestPathIn.mk d.cap r0 d.leftList d.rightList d.heightList H H)
  have hpLen_le : pLen ≤ H := by rw [hpLen]; exact hlp_len1
  sep_step -- wLen1 := wLen + pLen
  have houtW_merge : Assn.list pOutW d.st.outW * Assn.list (pOutW + d.st.outW.length) lp.1 =
      Assn.list pOutW (d.st.outW ++ lp.1) := (Assn.list_append ..).symm
  sep_apply houtW_merge
  have houtW_tail : Assn.block (pOutW + d.st.outW.length + lp.1.length) (H - lp.1.length) *
      Assn.block (pOutW + d.st.outW.length + H) (d.capW - d.st.outW.length - H) =
      Assn.block (pOutW + (d.st.outW ++ lp.1).length) (d.capW - (d.st.outW ++ lp.1).length) := by
    have h1 : pOutW + d.st.outW.length + lp.1.length + (H - lp.1.length) = pOutW + d.st.outW.length + H := by wr_omega
    have h2 : pOutW + d.st.outW.length + lp.1.length = pOutW + (d.st.outW ++ lp.1).length := by simp; wr_omega
    have h3 : (H - lp.1.length) + (d.capW - d.st.outW.length - H) = d.capW - (d.st.outW ++ lp.1).length := by simp; wr_omega
    rw [← h1, ← Assn.block_add, h2, h3]
  sep_apply houtW_tail
  sep_apply (list_split_last_block_unb pStN d.st.stN d.capSt htop_pos htop_cap)
  sep_apply (list_split_last_block_unb pStJ d.st.stJ d.capSt (by wr_omega) (by wr_omega))
  sep_apply (show Assn.list pStJ (d.st.stJ.take (d.st.stJ.length - 1)) =
    Assn.list pStJ (d.st.stJ.take top1) by rw [show d.st.stJ.length - 1 = top1 by wr_omega])
  sep_apply (show Assn.block (pStN + (d.st.stN.length - 1)) (d.capSt - (d.st.stN.length - 1)) =
    Assn.block (pStN + (d.st.stN.take top1).length) (d.capSt - (d.st.stN.take top1).length) by
    rw [hstN1_len])
  sep_apply (show Assn.block (pStJ + (d.st.stJ.length - 1)) (d.capSt - (d.st.stJ.length - 1)) =
    Assn.block (pStJ + (d.st.stJ.take top1).length) (d.capSt - (d.st.stJ.take top1).length) by
    rw [hstJ1_len, show d.st.stJ.length - 1 = top1 by wr_omega])
  sep_step -- if j < a
  · have hja : j0 < d.a := by assumption
    have hja_ws' := hja_ws hja
    have hHnext_get : d.seqHList[j0 + 1]'(by wr_omega) = d.seqHList.getD (j0 + 1) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hNnext_get : d.seqNList[j0 + 1]'(by wr_omega) = d.seqNList.getD (j0 + 1) 0 :=
      (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- j1 := j + 1
    sep_step -- hNext := mem[pSeqH + j1]
    sep_step -- nNext := mem[pSeqN + j1]
    sep_step -- sLen := mem[pSLenBox]
    have hhN : hNext = d.seqHList.getD (j0 + 1) 0 := by rw [hhNext, hHnext_get]
    have hnN : nNext = d.seqNList.getD (j0 + 1) 0 := by rw [hnNext, hNnext_get]
    rw [hhN, hnN]
    sep_step from (HiFilterPushIn.mk d.cap lp.2 d.heightList d.sizeList
      (d.seqHList.getD (j0 + 1) 0) (d.seqNList.getD (j0 + 1) 0) (j0 + 1)
      (d.st.stN.take top1) (d.st.stJ.take top1) d.capSt)
    have hside_back : Assn.list pSide lp.2 * Assn.block (pSide + lp.2.length) (H - lp.2.length) *
        Assn.block (pSide + H) (d.capSide - H) ≤ Assn.block pSide d.capSide := by
      calc Assn.list pSide lp.2 * Assn.block (pSide + lp.2.length) (H - lp.2.length) *
              Assn.block (pSide + H) (d.capSide - H)
          ≤ Assn.block pSide lp.2.length * Assn.block (pSide + lp.2.length) (H - lp.2.length) *
              Assn.block (pSide + H) (d.capSide - H) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) le_rfl
        _ = Assn.block pSide H * Assn.block (pSide + H) (d.capSide - H) := by
            rw [← Assn.block_add, show lp.2.length + (H - lp.2.length) = H by wr_omega]
        _ = Assn.block pSide d.capSide := by rw [← Assn.block_add, ← hremS]
    sep_apply hside_back
    sep_step -- mem[pRes] := top2
    sep_step -- mem[pRes + 1] := wLen1
    have hst'_eq : hiUnbalStepModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList d.st =
        { stN := d.st.stN.take top1 ++ hiFilterPushModel lp.2 d.heightList d.sizeList
            (d.seqHList.getD (j0 + 1) 0) (d.seqNList.getD (j0 + 1) 0),
          stJ := d.st.stJ.take top1 ++ List.replicate
            (hiFilterPushModel lp.2 d.heightList d.sizeList
              (d.seqHList.getD (j0 + 1) 0) (d.seqNList.getD (j0 + 1) 0)).length (j0 + 1),
          outW := d.st.outW ++ lp.1 } := by
      dsimp only [hiUnbalStepModel]; split_ifs; rfl; contradiction
    rw [hst'_eq]
    dsimp only
    rw [List.length_append, ← hpLen, ← hwLen1]
    sep_apply (show Assn.list pRes (([a, b].set 0 top2).set 1 wLen1) =
      Assn.list pRes [(d.st.stN.take top1 ++
        hiFilterPushModel lp.2 d.heightList d.sizeList (d.seqHList.getD (j0 + 1) 0)
          (d.seqNList.getD (j0 + 1) 0)).length, wLen1] by
      congr 1; simp [htop2, List.length_append])
    sep_step -- return 0
  · have hjna : ¬ j0 < d.a := by wr_omega
    have hside_back : Assn.list pSide lp.2 * Assn.block (pSide + lp.2.length) (H - lp.2.length) *
        Assn.block (pSide + H) (d.capSide - H) ≤ Assn.block pSide d.capSide := by
      calc Assn.list pSide lp.2 * Assn.block (pSide + lp.2.length) (H - lp.2.length) *
              Assn.block (pSide + H) (d.capSide - H)
          ≤ Assn.block pSide lp.2.length * Assn.block (pSide + lp.2.length) (H - lp.2.length) *
              Assn.block (pSide + H) (d.capSide - H) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) le_rfl
        _ = Assn.block pSide H * Assn.block (pSide + H) (d.capSide - H) := by
            rw [← Assn.block_add, show lp.2.length + (H - lp.2.length) = H by wr_omega]
        _ = Assn.block pSide d.capSide := by rw [← Assn.block_add, ← hremS]
    sep_apply hside_back
    sep_step -- mem[pRes] := top1
    sep_step -- mem[pRes + 1] := wLen1
    have hst'_eq : hiUnbalStepModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList d.st =
        { stN := d.st.stN.take top1, stJ := d.st.stJ.take top1, outW := d.st.outW ++ lp.1 } := by
      dsimp only [hiUnbalStepModel]; split_ifs; contradiction; rfl
    rw [hst'_eq]
    dsimp only
    rw [List.length_append, ← hpLen, ← hwLen1]
    sep_apply (show Assn.list pRes (([a, b].set 0 (top - 1)).set 1 wLen1) =
      Assn.list pRes [(d.st.stN.take top1).length, wLen1] by
      congr 1; simp [hstN1_len, top1])
    sep_step -- return 0

end LiveUnbalStep

/-! ## Section 2: Tight `O(|W|)` Outer Loop (`dynImproveUnbalLoop_meets`) -/

section LiveUnbalLoop

private lemma hiFilterPushModel_len_le_unb (side heightList sizeList : List ℕ) (hLim nLim : ℕ) :
    (hiFilterPushModel side heightList sizeList hLim nLim).length ≤ side.length :=
  List.length_filter_le _ side

/-- Along any run satisfying `HiUnbalLoopLivePre`, `outW` only grows and all buffer lengths stay
within their capacities. -/
lemma hiUnbalLoopModel_bounds {ws : ℕ} {Live : ℕ → Prop} {d : HiUnbalStepIn} :
    ∀ fuel (st : HiUnbalState),
      HiUnbalLoopLivePre ws Live { d with st := st } fuel →
      st.stN.length ≤ d.capSt → st.stJ.length ≤ d.capSt → st.outW.length ≤ d.capW →
      let stEnd := hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList fuel st
      st.outW.length ≤ stEnd.outW.length ∧
      stEnd.stN.length ≤ d.capSt ∧ stEnd.stJ.length ≤ d.capSt ∧ stEnd.outW.length ≤ d.capW := by
  intro fuel
  induction fuel with
  | zero =>
    intro st _ hN hJ hW
    exact ⟨le_rfl, hN, hJ, hW⟩
  | succ f ih =>
    intro st hpre hN hJ hW
    dsimp only [hiUnbalLoopModel]
    by_cases hpos : 0 < st.stN.length
    · simp only [hpos, ↓reduceIte]
      dsimp only [HiUnbalLoopLivePre] at hpre
      simp only [hpos, ↓reduceIte] at hpre
      rcases hpre with ⟨hstep, hrem⟩
      dsimp only [HiUnbalStepLivePre] at hstep
      rcases hstep with ⟨htop_pos, hstJ_len, htop_cap, _, _, _, _, _, _, _, _, hlp1_eq, houtW_cap,
        _, hpush_cap, _, _, _⟩
      wr_set st' := hiUnbalStepModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList st
      have hst'_outW : st'.outW.length = st.outW.length +
          d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0 := by
        dsimp only [st', hiUnbalStepModel]
        split_ifs <;> simp only [List.length_append, hlp1_eq]
      have hst'_stN : st'.stN.length ≤ d.capSt := by
        dsimp only [st', hiUnbalStepModel]
        split_ifs
        · simp only [List.length_append, List.length_take]
          have hfp := hiFilterPushModel_len_le_unb
            (hiLongestPathModel d.cap d.leftList d.rightList d.heightList
              (d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0)
              (st.stN.getD (st.stN.length - 1) 0)).2
            d.heightList d.sizeList
            (d.seqHList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
            (d.seqNList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
          wr_omega
        · simp only [List.length_take]; wr_omega
      have hst'_stJ : st'.stJ.length ≤ d.capSt := by
        dsimp only [st', hiUnbalStepModel]
        split_ifs
        · simp only [List.length_append, List.length_take, List.length_replicate]
          have hfp := hiFilterPushModel_len_le_unb
            (hiLongestPathModel d.cap d.leftList d.rightList d.heightList
              (d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0)
              (st.stN.getD (st.stN.length - 1) 0)).2
            d.heightList d.sizeList
            (d.seqHList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
            (d.seqNList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
          wr_omega
        · simp only [List.length_take]; wr_omega
      obtain ⟨hgrow, hN', hJ', hW'⟩ := ih st' hrem hst'_stN hst'_stJ (by wr_omega)
      exact ⟨by wr_omega, hN', hJ', hW'⟩
    · simp only [hpos, ↓reduceIte]
      exact ⟨le_rfl, hN, hJ, hW⟩

/-- Tight `O(|W|)` live-node specification for `hiGetUnbalLoop` (`WramHeightDriver.lean`). -/
def dynImproveUnbalLoopSpec (ws : ℕ) (Live : ℕ → Prop) : Spec (HiUnbalStepIn × ℕ) where
  pre := fun (d, fuel) args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pSize : ℕ) (pSeqH : ℕ) (pSeqN : ℕ)
      (pStN : ℕ) (pStJ : ℕ) (pOutW : ℕ) (pSide : ℕ) (pSLenBox : ℕ) (oldSLen : ℕ) (pRes : ℕ),
      ⌜args = [pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
          pStN, pStJ, d.st.stN.length, pOutW, d.st.outW.length, pSide, pSLenBox, pRes, d.cap, d.a] ∧
        pRes + 2 < 2 ^ ws ∧ pOutW + d.capW ≤ 2 ^ ws ∧ HiUnbalLoopLivePre ws Live d fuel⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.list pSeqH d.seqHList * Assn.list pSeqN d.seqNList *
      Assn.list pStN d.st.stN * Assn.block (pStN + d.st.stN.length) (d.capSt - d.st.stN.length) *
      Assn.list pStJ d.st.stJ * Assn.block (pStJ + d.st.stJ.length) (d.capSt - d.st.stJ.length) *
      Assn.list pOutW d.st.outW * Assn.block (pOutW + d.st.outW.length) (d.capW - d.st.outW.length) *
      Assn.block pSide d.capSide * (pSLenBox ↦ oldSLen) * Assn.block pRes 2
  post := fun (d, fuel) args wLenOut =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pSize : ℕ) (pSeqH : ℕ) (pSeqN : ℕ)
      (pStN : ℕ) (pStJ : ℕ) (pOutW : ℕ) (pSide : ℕ) (pSLenBox : ℕ) (newSLen : ℕ) (pRes : ℕ),
      let stF := hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList fuel d.st
      ⌜args = [pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
          pStN, pStJ, d.st.stN.length, pOutW, d.st.outW.length, pSide, pSLenBox, pRes, d.cap, d.a] ∧
        wLenOut = stF.outW.length⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.list pSeqH d.seqHList * Assn.list pSeqN d.seqNList *
      Assn.list pStN stF.stN * Assn.block (pStN + stF.stN.length) (d.capSt - stF.stN.length) *
      Assn.list pStJ stF.stJ * Assn.block (pStJ + stF.stJ.length) (d.capSt - stF.stJ.length) *
      Assn.list pOutW stF.outW * Assn.block (pOutW + stF.outW.length) (d.capW - stF.outW.length) *
      Assn.block pSide d.capSide * (pSLenBox ↦ newSLen) * Assn.block pRes 2

private irreducible_def DynImpLoopInv (ws : ℕ) (Live : ℕ → Prop) (d : HiUnbalStepIn)
    (fuel rem : ℕ) (st : HiUnbalState) : Prop :=
  HiUnbalLoopLivePre ws Live { d with st := st } rem ∧
  hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList d.seqHList d.seqNList rem st =
    hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList d.seqHList d.seqNList fuel d.st

set_option maxHeartbeats 800000 in
theorem dynImproveUnbalLoop_meets {ws : ℕ} {Live : ℕ → Prop} {prog : Program} {f stepP : ℕ}
    (hp : prog.procs[f]? = some (hiGetUnbalLoop stepP))
    (hstep : Meets ws prog stepP ((dynImproveUnbalStepSpec ws Live).withCost fun d _ =>
      let r := d.st.stN.getD (d.st.stN.length - 1) 0
      200 * d.heightList.getD r 0 + 200)) :
    Meets ws prog f ((dynImproveUnbalLoopSpec ws Live).withCost fun (d, fuel) _ =>
      let stF := hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList fuel d.st
      460 * (stF.outW.length - d.st.outW.length) + 60) := by
  sep_enter ⟨d, fuel⟩ with hpRes_ws hpOutW_ws hpre
  sep_apply (block_two_split_unb pRes)
  sep_words
  wr_set stF := hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
    d.seqHList d.seqNList fuel d.st
  sep_step -- top := top0
  sep_step -- wLen := wLen0
  sep_while (fun st : ℕ × HiUnbalState × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pLeft, pRight, pHeight, pSize, pSeqH, pSeqN, pStN, pStJ, d.st.stN.length,
       pOutW, d.st.outW.length, pSide, pSLenBox, pRes, d.cap, d.a,
       st.2.1.stN.length, st.2.1.outW.length, st.2.2.2.2.2],
      DynImpLoopInv ws Live d fuel st.1 st.2.1,
      460 * (stF.outW.length - st.2.1.outW.length) + 12,
      [Assn.list pLeft d.leftList, Assn.list pRight d.rightList,
       Assn.list pHeight d.heightList, Assn.list pSize d.sizeList,
       Assn.list pSeqH d.seqHList, Assn.list pSeqN d.seqNList,
       Assn.list pStN st.2.1.stN, Assn.block (pStN + st.2.1.stN.length) (d.capSt - st.2.1.stN.length),
       Assn.list pStJ st.2.1.stJ, Assn.block (pStJ + st.2.1.stJ.length) (d.capSt - st.2.1.stJ.length),
       Assn.list pOutW st.2.1.outW, Assn.block (pOutW + st.2.1.outW.length) (d.capW - st.2.1.outW.length),
       Assn.block pSide d.capSide, (pSLenBox ↦ st.2.2.1),
       Assn.list pRes [st.2.2.2.1, st.2.2.2.2.1]]⟩ : SInv))
    (fun st => st.1)
    from (fuel, d.st, oldSLen, a, b, 0)
    with ⟨rem, st, sLen0, ra, rb, rr⟩
  · rw [DynImpLoopInv_def] at hinv
    rcases hinv with ⟨hloopPre, hloopEq⟩
    cases rem with
    | zero =>
      dsimp only [HiUnbalLoopLivePre] at hloopPre; wr_omega
    | succ rem' =>
      dsimp only [HiUnbalLoopLivePre] at hloopPre
      simp only [hcond, ↓reduceIte] at hloopPre
      rcases hloopPre with ⟨hstepPre, hremPre⟩
      have hstepPre' := hstepPre
      dsimp only [HiUnbalStepLivePre] at hstepPre'
      rcases hstepPre' with ⟨_, hstJ_l, htop_c, _, _, _, _, _, _, hr_lv, hlv, hlp1_eq, houtW_c,
        _, hpush_c, _, _, _⟩
      have hH_pos : 1 ≤ d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0 :=
        (hlv _ hr_lv).2.2.2.2.2
      wr_set st' := hiUnbalStepModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList st
      have hst'_outW_len : st'.outW.length = st.outW.length +
          d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0 := by
        dsimp only [st', hiUnbalStepModel]
        split_ifs <;> simp only [List.length_append, hlp1_eq]
      have hst'_le_stF : st'.outW.length ≤ stF.outW.length := by
        have hst'_bounds := hiUnbalLoopModel_bounds (d := d) rem' st' hremPre
          (by
            dsimp only [st', hiUnbalStepModel]
            split_ifs
            · simp only [List.length_append, List.length_take]
              have hfp := hiFilterPushModel_len_le_unb
                (hiLongestPathModel d.cap d.leftList d.rightList d.heightList
                  (d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0)
                  (st.stN.getD (st.stN.length - 1) 0)).2
                d.heightList d.sizeList
                (d.seqHList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
                (d.seqNList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
              wr_omega
            · simp only [List.length_take]; wr_omega)
          (by
            dsimp only [st', hiUnbalStepModel]
            split_ifs
            · simp only [List.length_append, List.length_take, List.length_replicate]
              have hfp := hiFilterPushModel_len_le_unb
                (hiLongestPathModel d.cap d.leftList d.rightList d.heightList
                  (d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0)
                  (st.stN.getD (st.stN.length - 1) 0)).2
                d.heightList d.sizeList
                (d.seqHList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
                (d.seqNList.getD (st.stJ.getD (st.stN.length - 1) 0 + 1) 0)
              wr_omega
            · simp only [List.length_take]; wr_omega)
          (by wr_omega)
        have hloop' : hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
            d.seqHList d.seqNList rem' st' = stF := by
          dsimp only [stF]; rw [← hloopEq]; simp only [hiUnbalLoopModel, hcond, ↓reduceIte]; rfl
        rw [← hloop']; exact hst'_bounds.1
      sep_apply (Assn.list_le_block (a := pRes) (l := [ra, rb]) (n := 2) rfl)
      sep_step from (HiUnbalStepIn.mk d.cap d.a d.capSt d.capW d.capSide
        d.leftList d.rightList d.heightList d.sizeList d.seqHList d.seqNList st)
      sep_step -- top := mem[pRes]
      sep_step -- wLen := mem[pRes + 1]
      have hinv' : DynImpLoopInv ws Live d fuel rem' st' := by
        rw [DynImpLoopInv_def]
        refine ⟨hremPre, ?_⟩
        rw [← hloopEq]; simp only [hiUnbalLoopModel, hcond, ↓reduceIte]; rfl
      refine le_trans ?_ (Assn.mul_le_mul_of_le
        (le_iSup _ (rem', st', newSLen, st'.stN.length, st'.outW.length, 0)) le_rfl)
      wr_set Hcur := d.heightList.getD (st.stN.getD (st.stN.length - 1) 0) 0
      have h1 : ($ (460 * ((stF.outW.length : ℤ) - (st.outW.length : ℤ)) + 12 - 4 -
            ((200 * Hcur + 200 : ℕ) : ℤ) - 27) : Assn) ≤
          ($ (460 * ((stF.outW.length : ℤ) - (st'.outW.length : ℤ)) + 12) : Assn) * Assn.gc := by
        rw [show (460 * ((stF.outW.length : ℤ) - (st.outW.length : ℤ)) + 12 - 4 -
              ((200 * Hcur + 200 : ℕ) : ℤ) - 27) =
            (460 * ((stF.outW.length : ℤ) - (st'.outW.length : ℤ)) + 12) +
            ((460 * ((stF.outW.length : ℤ) - (st.outW.length : ℤ)) + 12 - 4 -
              ((200 * Hcur + 200 : ℕ) : ℤ) - 27) -
             (460 * ((stF.outW.length : ℤ) - (st'.outW.length : ℤ)) + 12)) by ring]
        rw [Assn.credits_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega))
      calc _ ≤ ($ (460 * ((stF.outW.length : ℤ) - (st'.outW.length : ℤ)) + 12) * Assn.gc) * _ :=
              Assn.mul_le_mul_of_le h1 le_rfl
        _ = (⌜rem' < rem' + 1⌝ * (⌜argRegs
              [pLeft, pRight, pHeight, pSize, pSeqH, pSeqN, pStN, pStJ, d.st.stN.length,
               pOutW, d.st.outW.length, pSide, pSLenBox, pRes, d.cap, d.a,
               top, [st'.stN.length, st'.outW.length][1], 0] =
              argRegs [pLeft, pRight, pHeight, pSize, pSeqH, pSeqN, pStN, pStJ, d.st.stN.length,
               pOutW, d.st.outW.length, pSide, pSLenBox, pRes, d.cap, d.a,
               st'.stN.length, st'.outW.length, 0] ∧
              DynImpLoopInv ws Live d fuel rem' st'⌝ *
              $ (460 * ((stF.outW.length : ℤ) - (st'.outW.length : ℤ)) + 12) * _)) * Assn.gc := by
            simp only [htop, List.getElem_cons_zero, List.getElem_cons_succ, Nat.lt_succ_self,
              hinv', st', and_self, Assn.pure_true, one_mul]; ac_rfl
  · rw [DynImpLoopInv_def] at hinv
    rcases hinv with ⟨_, hloopEq⟩
    have hstop : st = stF := by
      dsimp only [stF]
      rw [← hloopEq]
      cases rem with
      | zero => rfl
      | succ rem' => simp only [hiUnbalLoopModel, show ¬ 0 < st.stN.length by wr_omega, ↓reduceIte]
    sep_apply (Assn.list_le_block (a := pRes) (l := [ra, rb]) (n := 2) rfl)
    rw [hstop]
    sep_step -- return wLen

end LiveUnbalLoop

/-! ## Section 3: Full Reversed-Prefix Wrapper (`dynImproveUnbalPrefix`) -/

section DynImproveUnbalPrefix

/-- Canonical sequence lists `seqH c a` and `seqN c a` of length `a + 1` used to name the output
of `hiUnbalLoopModel` independently of the unused entries `0` and `1`. -/
def dynImproveCanonSeqH (c a : ℕ) : List ℕ :=
  (List.range (a + 1)).map (fun i => seqH c a i)

def dynImproveCanonSeqN (c a : ℕ) : List ℕ :=
  (List.range (a + 1)).map (fun i => seqN c a i)

lemma dynImproveCanonSeqH_len (c a : ℕ) : (dynImproveCanonSeqH c a).length = a + 1 := by
  simp [dynImproveCanonSeqH]

lemma dynImproveCanonSeqN_len (c a : ℕ) : (dynImproveCanonSeqN c a).length = a + 1 := by
  simp [dynImproveCanonSeqN]

lemma dynImproveCanonSeq_getD (c a i : ℕ) (hi : i ≤ a) :
    (dynImproveCanonSeqH c a).getD i 0 = seqH c a i ∧
    (dynImproveCanonSeqN c a).getD i 0 = seqN c a i := by
  constructor
  · rw [List.getD_eq_getElem _ _ (by simp [dynImproveCanonSeqH]; wr_omega)]
    simp [dynImproveCanonSeqH]
  · rw [List.getD_eq_getElem _ _ (by simp [dynImproveCanonSeqN]; wr_omega)]
    simp [dynImproveCanonSeqN]

/-- `hiUnbalLoopModel` only reads `seqH[j + 1]` and `seqN[j + 1]` for `1 ≤ j < a`, so any two
`(hs, ns)` agreeing on `2..a` yield the exact same final state when `st.stJ` starts with `≥ 1`. -/
lemma hiUnbalLoopModel_eq_of_seq_agree (cap a : ℕ)
    (leftList rightList heightList sizeList hs1 ns1 hs2 ns2 : List ℕ)
    (hagree : ∀ i, 2 ≤ i → i ≤ a →
      hs1.getD i 0 = hs2.getD i 0 ∧ ns1.getD i 0 = ns2.getD i 0) :
    ∀ fuel (st : HiUnbalState),
      st.stJ.length = st.stN.length →
      (∀ x ∈ st.stJ, 1 ≤ x) →
      hiUnbalLoopModel cap a leftList rightList heightList sizeList hs1 ns1 fuel st =
        hiUnbalLoopModel cap a leftList rightList heightList sizeList hs2 ns2 fuel st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ f ih =>
    intro st hlen hJ1
    dsimp only [hiUnbalLoopModel]
    by_cases hpos : 0 < st.stN.length
    · simp only [hpos, ↓reduceIte]
      wr_set j := st.stJ.getD (st.stN.length - 1) 0
      have hj1 : 1 ≤ j := by
        have hget : j = st.stJ[st.stN.length - 1]'(by wr_omega) :=
          List.getD_eq_getElem st.stJ 0 (by wr_omega)
        rw [hget]; exact hJ1 _ (List.getElem_mem _)
      have hstep_eq : hiUnbalStepModel cap a leftList rightList heightList sizeList hs1 ns1 st =
          hiUnbalStepModel cap a leftList rightList heightList sizeList hs2 ns2 st := by
        dsimp only [hiUnbalStepModel]
        by_cases hja : j < a
        · simp only [j] at hja
          simp only [hja, ↓reduceIte]
          obtain ⟨hH, hN⟩ := hagree (j + 1) (by wr_omega) (by wr_omega)
          simp only [j] at hH hN
          rw [hH, hN]
        · simp only [j] at hja
          simp only [hja, ↓reduceIte]
      rw [hstep_eq]
      apply ih
      · dsimp only [hiUnbalStepModel]
        split_ifs <;> simp [hlen]
      · intro x hx
        dsimp only [hiUnbalStepModel] at hx
        split_ifs at hx with hja
        · simp only [List.mem_append, List.mem_replicate] at hx
          rcases hx with hx | ⟨_, rfl⟩
          · exact hJ1 x (List.mem_of_mem_take hx)
          · wr_omega
        · exact hJ1 x (List.mem_of_mem_take hx)
    · simp only [hpos, ↓reduceIte]

/-- Computes an unbalanced tree prefix in bottom-up (`RefPrefixOk`) order (`[Dyn2023, §6.2]`):
computes `a := findLenP(heightC, shrinkT)`, fills `seqH[2..a]` and `seqN[2..a]` via `fillSeqsP`,
runs `unbalLoopP` from `(root, 1)`, and reverses `pOutW[0..wLen)` in place via `revP`. -/
wram_def dynImproveUnbalPrefix (findLenP fillSeqsP unbalLoopP revP : ℕ)
    (pLeft, pRight, pHeight, pSize, cap, root, heightC, shrinkT, pOutW, pScr) {
  a := findLenP(heightC, shrinkT)
  a1 := a + 1
  pSeqH := pScr
  pSeqN := pSeqH + a1
  pStN := pSeqN + a1
  pStJ := pStN + cap
  pSide := pStJ + cap
  pSLenBox := pSide + cap
  pRes := pSLenBox + 1
  _r1 := fillSeqsP(heightC, a, pSeqH, pSeqN)
  mem[pStN] := root
  mem[pStJ] := 1
  wLen := unbalLoopP(pLeft, pRight, pHeight, pSize, pSeqH, pSeqN,
                     pStN, pStJ, 1, pOutW, 0, pSide, pSLenBox, pRes, cap, a)
  _r2 := revP(pOutW, wLen)
  return wLen
}

/-- Input data for `dynImproveUnbalPrefixSpec`. -/
structure DynImproveUnbalPrefixIn where
  cap : ℕ
  root : ℕ
  heightC : ℕ
  shrinkT : ℕ
  fuel : ℕ
  scrWords : ℕ
  leftList : List ℕ
  rightList : List ℕ
  heightList : List ℕ
  sizeList : List ℕ

/-- Canonical output state of `dynImproveUnbalPrefix`. -/
def DynImproveUnbalPrefixIn.canonState (d : DynImproveUnbalPrefixIn) : HiUnbalState :=
  let a := heightSeqLen d.heightC d.shrinkT
  hiUnbalLoopModel d.cap a d.leftList d.rightList d.heightList d.sizeList
    (dynImproveCanonSeqH d.heightC a) (dynImproveCanonSeqN d.heightC a) d.fuel ⟨[d.root], [1], []⟩

/-- Specification for `dynImproveUnbalPrefix`: writes `stF.outW.reverse` to `pOutW[0..wLen)`,
leaves `pOutW[wLen..cap)` as a block, and repacks `pScr[0..scrWords)` completely. -/
def dynImproveUnbalPrefixSpec (ws : ℕ) (Live : ℕ → Prop) : Spec DynImproveUnbalPrefixIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pSize : ℕ) (pOutW : ℕ) (pScr : ℕ),
      let a := heightSeqLen d.heightC d.shrinkT
      ⌜args = [pLeft, pRight, pHeight, pSize, d.cap, d.root, d.heightC, d.shrinkT, pOutW, pScr] ∧
        2 ≤ d.heightC ∧ 2 ≤ d.shrinkT ∧ 2 ≤ a ∧ 1 ≤ d.cap ∧
        dynImproveUnbalScrWords d.heightC d.shrinkT d.cap ≤ d.scrWords ∧
        d.heightC + d.shrinkT + 16 < 2 ^ ws ∧
        seqN d.heightC a 2 + seqH d.heightC a 2 + a + 32 < 2 ^ ws ∧
        pScr + d.scrWords < 2 ^ ws ∧
        pOutW + d.cap ≤ 2 ^ ws ∧
        d.cap + 4 < 2 ^ ws ∧
        (∀ hs ns : List ℕ,
          hs.length = a + 1 → ns.length = a + 1 →
          (∀ i, 2 ≤ i → i ≤ a → hs.getD i 0 = seqH d.heightC a i ∧ ns.getD i 0 = seqN d.heightC a i) →
          HiUnbalLoopLivePre ws Live
            ⟨d.cap, a, d.cap, d.cap, d.cap, d.leftList, d.rightList, d.heightList, d.sizeList,
              hs, ns, ⟨[d.root], [1], []⟩⟩
            d.fuel)⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.block pOutW d.cap * Assn.block pScr d.scrWords
  post := fun d args wLenOut =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pHeight : ℕ) (pSize : ℕ) (pOutW : ℕ) (pScr : ℕ),
      let stF := d.canonState
      ⌜args = [pLeft, pRight, pHeight, pSize, d.cap, d.root, d.heightC, d.shrinkT, pOutW, pScr] ∧
        wLenOut = stF.outW.length⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pHeight d.heightList * Assn.list pSize d.sizeList *
      Assn.list pOutW stF.outW.reverse *
      Assn.block (pOutW + stF.outW.length) (d.cap - stF.outW.length) *
      Assn.block pScr d.scrWords

set_option maxHeartbeats 800000 in
theorem dynImproveUnbalPrefix_meets {ws : ℕ} {Live : ℕ → Prop} {prog : Program}
    {f findLenP fillSeqsP unbalLoopP revP : ℕ}
    (hp : prog.procs[f]? = some (dynImproveUnbalPrefix findLenP fillSeqsP unbalLoopP revP))
    (hFind : Meets ws prog findLenP ((dynFindSeqLenSpec ws).withCost fun (c, N) _ =>
      60 * heightSeqLen c N + 60))
    (hFill : Meets ws prog fillSeqsP ((dynImproveFillSeqsSpec ws).withCost fun (_, a) _ =>
      70 * a + 40))
    (hLoop : Meets ws prog unbalLoopP ((dynImproveUnbalLoopSpec ws Live).withCost fun (d, fuel) _ =>
      let stF := hiUnbalLoopModel d.cap d.a d.leftList d.rightList d.heightList d.sizeList
        d.seqHList d.seqNList fuel d.st
      460 * (stF.outW.length - d.st.outW.length) + 60))
    (hRev : Meets ws prog revP ((dynImproveReverseSpec ws).withCost fun l _ =>
      60 * l.length + 40)) :
    Meets ws prog f ((dynImproveUnbalPrefixSpec ws Live).withCost fun d _ =>
      130 * heightSeqLen d.heightC d.shrinkT + 520 * d.canonState.outW.length + 450) := by
  sep_enter d with hc2 hN2 ha2 hcap1 hscr_le hcN_ws hseq_ws hpScr_ws hpOutW_ws hcap4_ws hloopAll
  sep_words
  wr_set a0 := heightSeqLen d.heightC d.shrinkT
  wr_set uWords := dynImproveUnbalScrWords d.heightC d.shrinkT d.cap
  have huWords_eq : uWords = 2 * (a0 + 1) + 3 * d.cap + 3 := rfl
  have ha1_ws : a0 + 1 < 2 ^ ws := by wr_omega
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have h0_ws : 0 < 2 ^ ws := by wr_omega
  have hscr_8 : Assn.block pScr d.scrWords =
      Assn.block pScr (a0 + 1) *
      Assn.block (pScr + (a0 + 1)) (a0 + 1) *
      Assn.block (pScr + (a0 + 1) + (a0 + 1)) d.cap *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap) d.cap *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap) d.cap *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap) 1 *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap + 1) 2 *
      Assn.block (pScr + uWords) (d.scrWords - uWords) := by
    have hsp : d.scrWords = uWords + (d.scrWords - uWords) := by wr_omega
    rw [show Assn.block pScr d.scrWords =
      Assn.block pScr uWords * Assn.block (pScr + uWords) (d.scrWords - uWords) by
      conv_lhs => rw [hsp, Assn.block_add]]
    congr 1
    wr_set s1 := a0 + 1
    wr_set p1 := pScr + s1
    wr_set p2 := p1 + s1
    wr_set p3 := p2 + d.cap
    wr_set p4 := p3 + d.cap
    wr_set p5 := p4 + d.cap
    wr_set p6 := p5 + 1
    have hu : uWords = ((((((s1 + s1) + d.cap) + d.cap) + d.cap) + 1) + 2) := by wr_omega
    rw [hu, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
    have e1 : pScr + s1 = p1 := rfl
    have e2 : pScr + (s1 + s1) = p2 := by wr_omega
    have e3 : pScr + (s1 + s1 + d.cap) = p3 := by wr_omega
    have e4 : pScr + (s1 + s1 + d.cap + d.cap) = p4 := by wr_omega
    have e5 : pScr + (s1 + s1 + d.cap + d.cap + d.cap) = p5 := by wr_omega
    have e6 : pScr + (s1 + s1 + d.cap + d.cap + d.cap + 1) = p6 := by wr_omega
    rw [e1, e2, e3, e4, e5, e6]
  sep_apply hscr_8
  sep_apply (show Assn.block (pScr + (a0 + 1) + (a0 + 1)) d.cap =
      Assn.block (pScr + (a0 + 1) + (a0 + 1)) 1 *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + 1) (d.cap - 1) by
    conv_lhs => rw [show d.cap = 1 + (d.cap - 1) by wr_omega, Assn.block_add])
  sep_apply (show Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap) d.cap =
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap) 1 *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + 1) (d.cap - 1) by
    have h1 := Assn.block_add (pScr + (a0 + 1) + (a0 + 1) + d.cap) 1 (d.cap - 1)
    rwa [show 1 + (d.cap - 1) = d.cap by wr_omega] at h1)
  sep_apply (block_one_split_unb (pScr + (a0 + 1) + (a0 + 1)))
  sep_apply (block_one_split_unb (pScr + (a0 + 1) + (a0 + 1) + d.cap))
  sep_apply (block_one_split_unb (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap))
  sep_step from (d.heightC, d.shrinkT) -- a := findLenP(heightC, shrinkT)
  sep_step -- a1 := a + 1
  sep_step -- pSeqH := pScr
  sep_step -- pSeqN := pSeqH + a1
  sep_step -- pStN := pSeqN + a1
  sep_step -- pStJ := pStN + cap
  sep_step -- pSide := pStJ + cap
  sep_step -- pSLenBox := pSide + cap
  sep_step -- pRes := pSLenBox + 1
  sep_step from (d.heightC, a0) -- _r1 := fillSeqsP(heightC, a, pSeqH, pSeqN)
  have hhs_len : hs.length = a0 + 1 := by assumption
  have hns_len : ns.length = a0 + 1 := by assumption
  have hseq_eq : ∀ i, 2 ≤ i → i ≤ a0 →
      hs.getD i 0 = seqH d.heightC a0 i ∧ ns.getD i 0 = seqN d.heightC a0 i := by assumption
  sep_step -- mem[pStN] := root
  sep_step -- mem[pStJ] := 1
  have hloopPre_hs : HiUnbalLoopLivePre ws Live
      ⟨d.cap, a0, d.cap, d.cap, d.cap, d.leftList, d.rightList, d.heightList, d.sizeList,
        hs, ns, ⟨[d.root], [1], []⟩⟩ d.fuel :=
    hloopAll hs ns hhs_len hns_len hseq_eq
  wr_set stepIn0 : HiUnbalStepIn :=
    ⟨d.cap, a0, d.cap, d.cap, d.cap, d.leftList, d.rightList, d.heightList, d.sizeList,
      hs, ns, ⟨[d.root], [1], []⟩⟩
  have hstF_eq : hiUnbalLoopModel d.cap a0 d.leftList d.rightList d.heightList d.sizeList
      hs ns d.fuel ⟨[d.root], [1], []⟩ = d.canonState := by
    apply hiUnbalLoopModel_eq_of_seq_agree d.cap a0 d.leftList d.rightList d.heightList d.sizeList
      hs ns (dynImproveCanonSeqH d.heightC a0) (dynImproveCanonSeqN d.heightC a0)
    · intro i hi2 hia
      obtain ⟨h1, h2⟩ := hseq_eq i hi2 hia
      obtain ⟨c1, c2⟩ := dynImproveCanonSeq_getD d.heightC a0 i hia
      exact ⟨h1.trans c1.symm, h2.trans c2.symm⟩
    · rfl
    · simp
  have hstF_bounds := hiUnbalLoopModel_bounds (d := stepIn0) d.fuel ⟨[d.root], [1], []⟩
    hloopPre_hs (by simp; wr_omega) (by simp; wr_omega) (by simp)
  rw [hstF_eq] at hstF_bounds
  sep_apply (show Assn.block pOutW d.cap =
      Assn.list pOutW ([] : List ℕ) * Assn.block (pOutW + ([] : List ℕ).length) (d.cap - ([] : List ℕ).length) by
    simp)
  sep_apply (show Assn.list (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap) [v_2] =
      (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap ↦ v_2) by simp)
  sep_apply (show Assn.block (pScr + (a0 + 1) + (a0 + 1) + 1) (d.cap - 1) =
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + stepIn0.st.stN.length) (stepIn0.capSt - stepIn0.st.stN.length) by
    rfl)
  sep_apply (show Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + 1) (d.cap - 1) =
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + stepIn0.st.stJ.length) (stepIn0.capSt - stepIn0.st.stJ.length) by
    rfl)
  sep_step from (stepIn0, d.fuel) -- wLen := unbalLoopP(...)
  dsimp only [stepIn0] at hstF_bounds hwLen ⊢
  rw [hstF_eq] at hwLen ⊢
  have hrev_ws : d.canonState.outW.length + 4 < 2 ^ ws := by wr_omega
  sep_step from d.canonState.outW -- _r2 := revP(pOutW, wLen)
  rw [hpSLenBox, hpSide, hpStJ, hpStN, hpSeqN, ha]
  have hrepack :
      Assn.list pScr hs * Assn.list (pScr + (a0 + 1)) ns *
      (Assn.list (pScr + (a0 + 1) + (a0 + 1)) d.canonState.stN *
        Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.canonState.stN.length) (d.cap - d.canonState.stN.length)) *
      (Assn.list (pScr + (a0 + 1) + (a0 + 1) + d.cap) d.canonState.stJ *
        Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.canonState.stJ.length) (d.cap - d.canonState.stJ.length)) *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap) d.cap *
      (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap ↦ newSLen) *
      Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap + 1) 2 *
      Assn.block (pScr + uWords) (d.scrWords - uWords) ≤
      Assn.block pScr d.scrWords := by
    have h1 : Assn.list pScr hs ≤ Assn.block pScr (a0 + 1) := Assn.list_le_block hhs_len
    have h2 : Assn.list (pScr + (a0 + 1)) ns ≤ Assn.block (pScr + (a0 + 1)) (a0 + 1) :=
      Assn.list_le_block hns_len
    have h3 : Assn.list (pScr + (a0 + 1) + (a0 + 1)) d.canonState.stN *
        Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.canonState.stN.length) (d.cap - d.canonState.stN.length) ≤
        Assn.block (pScr + (a0 + 1) + (a0 + 1)) d.cap := by
      calc _ ≤ Assn.block (pScr + (a0 + 1) + (a0 + 1)) d.canonState.stN.length *
              Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.canonState.stN.length) (d.cap - d.canonState.stN.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
        _ = Assn.block (pScr + (a0 + 1) + (a0 + 1)) d.cap := by
            rw [← Assn.block_add, show d.canonState.stN.length + (d.cap - d.canonState.stN.length) = d.cap by wr_omega]
    have h4 : Assn.list (pScr + (a0 + 1) + (a0 + 1) + d.cap) d.canonState.stJ *
        Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.canonState.stJ.length) (d.cap - d.canonState.stJ.length) ≤
        Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap) d.cap := by
      calc _ ≤ Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap) d.canonState.stJ.length *
              Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.canonState.stJ.length) (d.cap - d.canonState.stJ.length) :=
            Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl
        _ = Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap) d.cap := by
            rw [← Assn.block_add, show d.canonState.stJ.length + (d.cap - d.canonState.stJ.length) = d.cap by wr_omega]
    have h5 : (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap ↦ newSLen) ≤
        Assn.block (pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap) 1 := by
      simpa using Assn.list_le_block (a := pScr + (a0 + 1) + (a0 + 1) + d.cap + d.cap + d.cap) (l := [newSLen]) (n := 1) rfl
    rw [hscr_8]
    gcongr
  sep_apply hrepack
  sep_step -- return wLen

end DynImproveUnbalPrefix

end MinorDecomp.Dyn
