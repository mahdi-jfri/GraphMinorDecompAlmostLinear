module

public import MinorDecomp.Dyn.WramShrinkMath
public import WordRAM.Std.Array

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Verified Word-RAM Helper Procedures for `dynShrink` (`[Dyn2023, §6 & Lemma 3.9]`)

Implements and verifies the deterministic Word-RAM building blocks invoked by `dynShrink`:

* `tdCopyRemapCap` (`O(ms + 1)`): copies `src[0..ms)` into `dst[0..ms)`, remapping sentinel
  `capOut ↦ cap`.
* `tdWidenBags` (`O(ms * B + 1)`): widens `ms` bag rows from stride `B3` to stride `B` with zero
  padding via `copy` and `fill`.
* `tdInitFreeSuffix` (`O(cap - ms + 1)`): populates `pFree[i] := ms + i` for `0 ≤ i < cap - ms`.
* `tdShrinkInstall` (`O(cap * B² + 1)`): installs `RcOutTD` arrays from `tdLeanToShallow` into
  the active TD arrays, zeroing retired slots and all edge matrices and resetting `pFree`.
* `tdBfsOrders` (`O(ms + 1)`): builds top-down BFS order `topOrd` and bottom-up reverse order
  `botOrd` on `0 .. ms - 1`.
* `tdPlaceAllEdges` (`O(mG * (B + 1) + 1)`): inserts every edge of `G₀.edges` into `pEdges` via
  `tdPlaceEdge`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: `tdCopyRemapCap`, `tdWidenBags`, `tdInitFreeSuffix` -/

section ShrinkSmallHelpers

/-- Copies `src[0..ms)` into `dst[0..ms)`, replacing every entry equal to `capOut` with `cap`. -/
wram_def tdCopyRemapCap (pSrc, pDst, ms, capOut, cap) {
  i := 0
  while i < ms {
    v := mem[pSrc + i]
    if v == capOut {
      v := cap
    }
    mem[pDst + i] := v
    i := i + 1
  }
  return 0
}

def remapPrefix (src dst : List ℕ) (ms capOut cap : ℕ) : List ℕ :=
  (src.take ms).map (fun v => if v = capOut then cap else v) ++ dst.drop ms

lemma remapPrefix_length {src dst : List ℕ} {ms capOut cap : ℕ}
    (hs : ms ≤ src.length) (hd : ms ≤ dst.length) :
    (remapPrefix src dst ms capOut cap).length = dst.length := by
  unfold remapPrefix
  rw [List.length_append, List.length_map, List.length_take, List.length_drop]
  wr_omega

lemma remapPrefix_getD_lt {src dst : List ℕ} {ms capOut cap x : ℕ}
    (hs : ms ≤ src.length) (hx : x < ms) :
    (remapPrefix src dst ms capOut cap).getD x cap =
      if src.getD x capOut = capOut then cap else src.getD x capOut := by
  unfold remapPrefix
  have hl : ((src.take ms).map (fun v => if v = capOut then cap else v)).length = ms := by
    rw [List.length_map, List.length_take]; wr_omega
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hl]; wr_omega),
    List.getElem_append_left (by wr_omega), List.getElem_map, List.getElem_take,
    ← List.getD_eq_getElem _ capOut (by wr_omega)]

lemma remapPrefix_getD_ge {src dst : List ℕ} {ms capOut cap x : ℕ}
    (hs : ms ≤ src.length) (hx : ms ≤ x) (hxd : x < dst.length) :
    (remapPrefix src dst ms capOut cap).getD x cap = dst.getD x cap := by
  unfold remapPrefix
  have hl : ((src.take ms).map (fun v => if v = capOut then cap else v)).length = ms := by
    rw [List.length_map, List.length_take]; wr_omega
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hl, List.length_drop]; wr_omega),
    List.getElem_append_right (by wr_omega), List.getElem_drop,
    List.getD_eq_getElem _ cap hxd]
  congr 1; wr_omega

def tdCopyRemapCapSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (src, dst, ms, capOut, cap) args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, pDst, ms, capOut, cap] ∧
        ms ≤ src.length ∧ ms ≤ dst.length ∧
        cap < 2 ^ ws ∧ capOut < 2 ^ ws ∧ ms + 16 < 2 ^ ws⌝ *
      Assn.list pSrc src * Assn.list pDst dst
  post := fun (src, dst, ms, capOut, cap) args o =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, pDst, ms, capOut, cap] ∧ o = 0⌝ *
      Assn.list pSrc src * Assn.list pDst (remapPrefix src dst ms capOut cap)

private irreducible_def CopyRemapInv (src dst : List ℕ) (ms capOut cap i : ℕ) (cur : List ℕ) : Prop :=
  i ≤ ms ∧ cur = remapPrefix src dst i capOut cap

theorem tdCopyRemapCap_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdCopyRemapCap) :
    Meets ws prog f ((tdCopyRemapCapSpec ws).withCost fun (_, _, ms, _, _) _ => 60 * ms + 30) := by
  sep_enter ⟨src, dst, ms, capOut, cap⟩ with hms_s hms_d hcap hcapO hms_ws
  sep_words
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pSrc, pDst, ms, capOut, cap, st.1, st.2.2],
      CopyRemapInv src dst ms capOut cap st.1 st.2.1,
      60 * (ms - st.1) + 12,
      [Assn.list pSrc src, Assn.list pDst st.2.1]⟩ : SInv))
    (fun st => ms - st.1)
    from (0, dst, 0) with ⟨i, cur, v0⟩
  · rw [CopyRemapInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur⟩
    have hi_lt : i < ms := by wr_omega
    have hcur_len : cur.length = dst.length := by
      rw [hcur, remapPrefix_length (by wr_omega) (by wr_omega)]
    have hpS_i : pSrc + i < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpD_i : pDst + i < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hstep_set : ∀ w, w = (if src[i]'(by wr_omega) = capOut then cap else src[i]'(by wr_omega)) →
        cur.set i w = remapPrefix src dst (i + 1) capOut cap := by
      intro w hw; subst hw; rw [hcur]; unfold remapPrefix
      have hpref : ((src.take i).map (fun v => if v = capOut then cap else v)).length = i := by
        rw [List.length_map, List.length_take]; wr_omega
      rw [List.take_succ_eq_append_getElem (by wr_omega), List.map_append, List.map_singleton,
        List.append_assoc]
      have hdrop : dst.drop i = dst[i]'(by wr_omega) :: dst.drop (i + 1) :=
        List.drop_eq_getElem_cons (by wr_omega)
      rw [List.set_append, hpref]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, hdrop, List.set_cons_zero]
      rfl
    sep_step -- v := mem[pSrc + i]
    sep_step -- if v == capOut
    · sep_step -- v := cap
      sep_step -- mem[pDst + i] := cap
      have hinv' : CopyRemapInv src dst ms capOut cap (i + 1) (cur.set i cap) := by
        rw [CopyRemapInv_def]
        exact ⟨by wr_omega, hstep_set cap (by simp [hcond_1])⟩
      sep_step -- i := i + 1
    · sep_step -- skip
      sep_step -- mem[pDst + i] := src[i]
      have hinv' : CopyRemapInv src dst ms capOut cap (i + 1) (cur.set i (src[i]'(by wr_omega))) := by
        rw [CopyRemapInv_def]
        exact ⟨by wr_omega, hstep_set (src[i]'(by wr_omega)) (by simp [hcond_1])⟩
      sep_step -- i := i + 1
  · rw [CopyRemapInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur⟩
    have hi_eq : i = ms := by wr_omega
    subst hi_eq; subst hcur
    sep_step -- return 0
  · rw [CopyRemapInv_def]; exact ⟨Nat.zero_le _, by simp [remapPrefix]⟩

/-- Widens `ms` bag rows from stride `B3` at `pOutBag` into stride `B ≥ B3` at `pBag`, zero-padding
columns `B3 .. B - 1` of each row. -/
wram_def tdWidenBags (copyP fillP : ℕ) (pOutBag, pBag, ms, B3, B) {
  pad := B - B3
  x := 0
  while x < ms {
    src := pOutBag + x * B3
    dst := pBag + x * B
    _r1 := copyP(src, dst, B3)
    _r2 := fillP(dst + B3, pad, 0)
    x := x + 1
  }
  return 0
}

def widenBagsModel (outBag bag : List ℕ) (ms B3 B : ℕ) : ℕ → List ℕ
  | 0 => bag
  | x + 1 =>
    flatSetRow (widenBagsModel outBag bag ms B3 B x) B x
      (flatRow outBag B3 x ++ List.replicate (B - B3) 0)

lemma widenBagsModel_length {outBag bag : List ℕ} {cap ms B3 B : ℕ}
    (ho : outBag.length ≥ ms * B3) (hb : bag.length = cap * B) (hB : B3 ≤ B) (hms : ms ≤ cap) :
    ∀ k ≤ ms, (widenBagsModel outBag bag ms B3 B k).length = cap * B := by
  intro k hk
  induction k with
  | zero => exact hb
  | succ k ih =>
    dsimp only [widenBagsModel]
    have hrow : (flatRow outBag B3 k ++ List.replicate (B - B3) 0).length = B := by
      unfold flatRow
      rw [List.length_append, List.length_take, List.length_drop, List.length_replicate]
      have h1 : (k + 1) * B3 ≤ ms * B3 := Nat.mul_le_mul_right B3 hk
      have h2 : k * B3 + B3 = (k + 1) * B3 := by ring
      wr_omega
    exact flatSetRow_length (ih (by wr_omega)) hrow (by wr_omega)

lemma widenBagsModel_flatRow_lt {outBag bag : List ℕ} {cap ms B3 B : ℕ}
    (ho : outBag.length ≥ ms * B3) (hb : bag.length = cap * B) (hB : B3 ≤ B) (hms : ms ≤ cap) :
    ∀ k ≤ ms, ∀ x < k,
      flatRow (widenBagsModel outBag bag ms B3 B k) B x =
        flatRow outBag B3 x ++ List.replicate (B - B3) 0 := by
  intro k hk
  induction k with
  | zero => intro x hx; wr_omega
  | succ k ih =>
    intro x hx
    dsimp only [widenBagsModel]
    have hlen := widenBagsModel_length ho hb hB hms k (by wr_omega)
    have hrow : (flatRow outBag B3 k ++ List.replicate (B - B3) 0).length = B := by
      unfold flatRow
      rw [List.length_append, List.length_take, List.length_drop, List.length_replicate]
      have h1 : (k + 1) * B3 ≤ ms * B3 := Nat.mul_le_mul_right B3 hk
      have h2 : k * B3 + B3 = (k + 1) * B3 := by ring
      wr_omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hx) with hlt | rfl
    · rw [flatRow_flatSetRow_ne hlen hrow (by wr_omega) (by wr_omega) (by wr_omega)]
      exact ih (by wr_omega) x hlt
    · exact flatRow_flatSetRow_self hlen hrow (by wr_omega)

lemma encodeBagRow_widen {B3 B : ℕ} {S : Finset ℕ} (hS : S.card ≤ B3) (hB : B3 ≤ B) :
    encodeBagRow B3 S ++ List.replicate (B - B3) 0 = encodeBagRow B S := by
  unfold encodeBagRow
  rw [List.append_assoc, ← List.replicate_add]
  congr 2; wr_omega

structure WidenBagsIn where
  capOut : ℕ
  cap : ℕ
  ms : ℕ
  B3 : ℕ
  B : ℕ
  outBag : List ℕ
  bag : List ℕ

def tdWidenBagsSpec (ws : ℕ) : Spec WidenBagsIn where
  pre := fun d args =>
    ⨆ (pOutBag : ℕ) (pBag : ℕ),
      ⌜args = [pOutBag, pBag, d.ms, d.B3, d.B] ∧
        d.ms ≤ d.capOut ∧ d.ms ≤ d.cap ∧ d.B3 < d.B ∧ 1 ≤ d.B ∧
        d.outBag.length = d.capOut * d.B3 ∧ d.bag.length = d.cap * d.B ∧
        d.cap * d.B + d.capOut * d.B3 + d.B + 32 < 2 ^ ws⌝ *
      Assn.list pOutBag d.outBag * Assn.list pBag d.bag
  post := fun d args o =>
    ⨆ (pOutBag : ℕ) (pBag : ℕ),
      ⌜args = [pOutBag, pBag, d.ms, d.B3, d.B] ∧ o = 0⌝ *
      Assn.list pOutBag d.outBag *
      Assn.list pBag (widenBagsModel d.outBag d.bag d.ms d.B3 d.B d.ms)

private irreducible_def WidenBagsInv (d : WidenBagsIn) (x : ℕ) (cur : List ℕ) : Prop :=
  x ≤ d.ms ∧ cur = widenBagsModel d.outBag d.bag d.ms d.B3 d.B x

set_option maxHeartbeats 600000 in
theorem tdWidenBags_meets {ws : ℕ} {prog : Program} {f copyP fillP : ℕ} {Kcopy Kfill : ℕ}
    (hp : prog.procs[f]? = some (tdWidenBags copyP fillP))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kcopy * (x.1.length + 1)))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1))) :
    Meets ws prog f ((tdWidenBagsSpec ws).withCost fun d _ =>
      d.ms * ((Kcopy + Kfill) * (d.B + 1) + 70) + 40) := by
  sep_enter d with hms_o hms_c hB3B hB1 ho_len hb_len hws
  sep_words
  wr_set stepC := (Kcopy + Kfill) * (d.B + 1) + 70 with hsc_def
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have ho_ge : d.outBag.length ≥ d.ms * d.B3 := by
    rw [ho_len]; exact Nat.mul_le_mul_right d.B3 hms_o
  sep_step -- pad := B - B3
  sep_step -- x := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pOutBag, pBag, d.ms, d.B3, d.B, d.B - d.B3, st.1,
        st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      WidenBagsInv d st.1 st.2.1,
      (d.ms - st.1) * stepC + 12,
      [Assn.list pOutBag d.outBag, Assn.list pBag st.2.1]⟩ : SInv))
    (fun st => d.ms - st.1)
    from (0, d.bag, 0, 0, 0, 0) with ⟨x, cur, src0, dst0, r10, r20⟩
  · rw [WidenBagsInv_def] at hinv
    rcases hinv with ⟨hx_le, hcur⟩
    have hx_lt : x < d.ms := by wr_omega
    have hcur_len : cur.length = d.cap * d.B := by
      rw [hcur]; exact widenBagsModel_length ho_ge hb_len (le_of_lt hB3B) hms_c x hx_le
    have hxB3_lt : x * d.B3 ≤ d.capOut * d.B3 := Nat.mul_le_mul_right d.B3 (by wr_omega)
    have hxB_lt : x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right (by wr_omega) (by wr_omega)
    have hx1B_le : (x + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B (by wr_omega)
    have hxB_add : x * d.B + d.B = (x + 1) * d.B := by ring
    have hpO_x : pOutBag + x * d.B3 < 2 ^ ws := by
      by_cases hB30 : d.B3 = 0
      · simp [hB30] at *; wr_omega
      · have hpos : 0 < d.capOut * d.B3 := Nat.mul_pos (by wr_omega) (by wr_omega)
        have := hwords (List.ne_nil_of_length_pos (by wr_omega))
        have h1 : (x + 1) * d.B3 ≤ d.capOut * d.B3 := Nat.mul_le_mul_right d.B3 (by wr_omega)
        have h2 : x * d.B3 + d.B3 = (x + 1) * d.B3 := by ring
        wr_omega
    have hpB_x : pBag + x * d.B < 2 ^ ws := by
      have hpos : 0 < d.cap * d.B := Nat.mul_pos (by wr_omega) (by wr_omega)
      have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
      wr_omega
    have hpB_x3 : pBag + x * d.B + d.B3 < 2 ^ ws := by
      have hpos : 0 < d.cap * d.B := Nat.mul_pos (by wr_omega) (by wr_omega)
      have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega))
      wr_omega
    have hrow_o : (flatRow d.outBag d.B3 x).length = d.B3 := flatRow_length ho_len (by wr_omega)
    have hrow_c : (flatRow cur d.B x).length = d.B := flatRow_length hcur_len (by wr_omega)
    have hsplit_row : Assn.list (pBag + x * d.B) (flatRow cur d.B x) =
        Assn.list (pBag + x * d.B) ((flatRow cur d.B x).take d.B3) *
        Assn.list (pBag + x * d.B + d.B3) ((flatRow cur d.B x).drop d.B3) := by
      conv_lhs => rw [← List.take_append_drop d.B3 (flatRow cur d.B x)]
      rw [Assn.list_append, List.length_take, hrow_c, Nat.min_eq_left (le_of_lt hB3B)]
    sep_step -- src := pOutBag + x * B3
    subst hsrc
    sep_step -- dst := pBag + x * B
    subst hdst
    sep_apply (assn_flat_split_row pOutBag ho_len (by wr_omega : x < d.capOut))
    sep_apply (assn_flat_split_row pBag hcur_len (by wr_omega : x < d.cap))
    sep_apply hsplit_row
    sep_step from (flatRow d.outBag d.B3 x, (flatRow cur d.B x).take d.B3) -- copyP
    have hdrop_len : d.B - d.B3 = ((flatRow cur d.B x).drop d.B3).length := by
      rw [List.length_drop, hrow_c]
    sep_step from ((flatRow cur d.B x).drop d.B3, 0) -- fillP
    sep_apply (show Assn.list (pBag + x * d.B) (flatRow d.outBag d.B3 x) *
        Assn.list (pBag + x * d.B + d.B3) (List.replicate ((flatRow cur d.B x).drop d.B3).length 0) =
        Assn.list (pBag + x * d.B) (flatRow d.outBag d.B3 x ++ List.replicate (d.B - d.B3) 0) by
      rw [Assn.list_append, hrow_o, List.length_drop, hrow_c])
    have hnew_len : (flatRow d.outBag d.B3 x ++ List.replicate (d.B - d.B3) 0).length = d.B := by
      rw [List.length_append, hrow_o, List.length_replicate]; wr_omega
    sep_apply (assn_flat_split_row pOutBag ho_len (by wr_omega : x < d.capOut)).symm
    sep_apply (assn_flat_set_row pBag hcur_len hnew_len (by wr_omega : x < d.cap)).symm
    have hcr1 : Kcopy * (d.B3 + 1) ≤ Kcopy * (d.B + 1) := Nat.mul_le_mul_left Kcopy (by wr_omega)
    have hcr2 : Kfill * (d.B - d.B3 + 1) ≤ Kfill * (d.B + 1) := Nat.mul_le_mul_left Kfill (by wr_omega)
    have hcr3 : (Kcopy + Kfill) * (d.B + 1) = Kcopy * (d.B + 1) + Kfill * (d.B + 1) := by ring
    have hsplit_c : ((d.ms : ℤ) - (x : ℤ)) * (stepC : ℤ) =
        ((d.ms : ℤ) - ((x + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have hinv' : WidenBagsInv d (x + 1)
        (flatSetRow cur d.B x (flatRow d.outBag d.B3 x ++ List.replicate (d.B - d.B3) 0)) := by
      rw [WidenBagsInv_def]; exact ⟨by wr_omega, by rw [hcur]; rfl⟩
    sep_step -- x := x + 1
    rw [hrow_o, ← hdrop_len]; wr_omega
  · rw [WidenBagsInv_def] at hinv
    rcases hinv with ⟨hx_le, hcur⟩
    have hx_eq : x = d.ms := by wr_omega
    subst hx_eq; subst hcur
    sep_step -- return 0
  · rw [WidenBagsInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Initializes the free-ID stack `pFree[i] := ms + i` for `0 ≤ i < cap - ms`. -/
wram_def tdInitFreeSuffix (pFree, ms, cap) {
  nFree := cap - ms
  i := 0
  while i < nFree {
    mem[pFree + i] := ms + i
    i := i + 1
  }
  return nFree
}

def freeSuffixList (free0 : List ℕ) (ms cap : ℕ) : List ℕ :=
  (List.range (cap - ms)).map (ms + ·) ++ free0.drop (cap - ms)

lemma freeSuffixList_length {free0 : List ℕ} {ms cap : ℕ}
    (hf : free0.length = cap) (hms : ms ≤ cap) :
    (freeSuffixList free0 ms cap).length = cap := by
  unfold freeSuffixList
  rw [List.length_append, List.length_map, List.length_range, List.length_drop, hf]
  wr_omega

lemma freeSuffixList_take {free0 : List ℕ} {ms cap : ℕ} :
    (freeSuffixList free0 ms cap).take (cap - ms) = (List.range (cap - ms)).map (ms + ·) := by
  unfold freeSuffixList
  rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]

def tdInitFreeSuffixSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (free0, ms, cap) args =>
    ⨆ pFree : ℕ,
      ⌜args = [pFree, ms, cap] ∧ free0.length = cap ∧ ms ≤ cap ∧ cap + 16 < 2 ^ ws⌝ *
      Assn.list pFree free0
  post := fun (free0, ms, cap) args o =>
    ⨆ pFree : ℕ,
      ⌜args = [pFree, ms, cap] ∧ o = cap - ms⌝ *
      Assn.list pFree (freeSuffixList free0 ms cap)

private irreducible_def InitFreeInv (free0 : List ℕ) (ms cap i : ℕ) (cur : List ℕ) : Prop :=
  i ≤ cap - ms ∧ cur = (List.range i).map (ms + ·) ++ free0.drop i

theorem tdInitFreeSuffix_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdInitFreeSuffix) :
    Meets ws prog f ((tdInitFreeSuffixSpec ws).withCost fun (_, ms, cap) _ => 40 * (cap - ms) + 30) := by
  sep_enter ⟨free0, ms, cap⟩ with hflen hms hws
  sep_words
  sep_step -- nFree := cap - ms
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ =>
    (⟨[pFree, ms, cap, cap - ms, st.1],
      InitFreeInv free0 ms cap st.1 st.2,
      40 * (cap - ms - st.1) + 12,
      [Assn.list pFree st.2]⟩ : SInv))
    (fun st => cap - ms - st.1)
    from (0, free0) with ⟨i, cur⟩
  · rw [InitFreeInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur⟩
    have hi_lt : i < cap - ms := by wr_omega
    have hcur_len : cur.length = cap := by
      rw [hcur, List.length_append, List.length_map, List.length_range, List.length_drop, hflen]; wr_omega
    have hpF_i : pFree + i < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    sep_step -- mem[pFree + i] := ms + i
    have hinv' : InitFreeInv free0 ms cap (i + 1) (cur.set i (ms + i)) := by
      rw [InitFreeInv_def]
      refine ⟨by wr_omega, ?_⟩
      rw [hcur]
      have hl : ((List.range i).map (ms + ·)).length = i := by simp
      have hdrop : free0.drop i = free0[i]'(by wr_omega) :: free0.drop (i + 1) :=
        List.drop_eq_getElem_cons (by wr_omega)
      rw [List.set_append, hl]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, hdrop, List.set_cons_zero,
        List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
      rfl
    sep_step -- i := i + 1
  · rw [InitFreeInv_def] at hinv
    rcases hinv with ⟨hi_le, hcur⟩
    have hi_eq : i = cap - ms := by wr_omega
    subst hi_eq; subst hcur
    sep_step -- return nFree

end ShrinkSmallHelpers

/-! ## Section 2: `tdShrinkInstall`, `tdBfsOrders`, and `tdPlaceAllEdges` -/

section ShrinkStageProcs

/-- Installs `RcOutTD` arrays into active TD slots `0 .. ms - 1`, zeroes `bagLen`/`edges` and sets
`par`/`left`/`right` to `cap` on retired slots, and initializes `pFree[0 .. cap - ms)`. -/
wram_def tdShrinkInstall (fillP copyP remapP widenP initFreeP : ℕ)
    (pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, ms, capOut, B3,
     pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree, cap, B) {
  _r1 := fillP(pPar, cap, cap)
  _r2 := fillP(pLeft, cap, cap)
  _r3 := fillP(pRight, cap, cap)
  _r4 := fillP(pBagLen, cap, 0)
  _r5 := fillP(pEdges, cap * (B * B), 0)
  _r6 := remapP(pOutPar, pPar, ms, capOut, cap)
  _r7 := remapP(pOutLeft, pLeft, ms, capOut, cap)
  _r8 := remapP(pOutRight, pRight, ms, capOut, cap)
  _r9 := copyP(pOutBL, pBagLen, ms)
  _r10 := widenP(pOutBag, pBag, ms, B3, B)
  nFree := initFreeP(pFree, ms, cap)
  return nFree
}

structure ShrinkInstallIn where
  ms : ℕ
  capOut : ℕ
  cap : ℕ
  B3 : ℕ
  B : ℕ
  D_out : RootedTD (Fin ms)
  out : RcOutTD
  par0 : List ℕ
  left0 : List ℕ
  right0 : List ℕ
  bl0 : List ℕ
  bag0 : List ℕ
  edges0 : List ℕ
  free0 : List ℕ

def tdShrinkInstallSpec (ws : ℕ) : Spec ShrinkInstallIn where
  pre := fun d args =>
    ⨆ (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ)
      (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ),
      ⌜args = [pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, d.ms, d.capOut, d.B3,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree, d.cap, d.B] ∧
        d.ms ≤ d.cap ∧ d.B3 < d.B ∧ 1 ≤ d.B ∧
        d.out.outPar.getD d.D_out.tree.root.1 d.capOut = d.capOut ∧
        FlatOutTDMatches d.D_out d.out d.capOut d.B3 ∧
        d.par0.length = d.cap ∧ d.left0.length = d.cap ∧ d.right0.length = d.cap ∧
        d.bl0.length = d.cap ∧ d.bag0.length = d.cap * d.B ∧
        d.edges0.length = d.cap * (d.B * d.B) ∧ d.free0.length = d.cap ∧
        d.cap * (d.B * d.B) + d.capOut * d.B3 + d.capOut + d.cap + d.B + 64 < 2 ^ ws⌝ *
      Assn.list pOutPar d.out.outPar * Assn.list pOutLeft d.out.outLeft *
      Assn.list pOutRight d.out.outRight * Assn.list pOutBL d.out.outBL *
      Assn.list pOutBag d.out.outBag *
      Assn.list pPar d.par0 * Assn.list pLeft d.left0 * Assn.list pRight d.right0 *
      Assn.list pBagLen d.bl0 * Assn.list pBag d.bag0 * Assn.list pEdges d.edges0 *
      Assn.list pFree d.free0
  post := fun d args nFree =>
    ⨆ (pOutPar : ℕ) (pOutLeft : ℕ) (pOutRight : ℕ) (pOutBL : ℕ) (pOutBag : ℕ)
      (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (pFree : ℕ)
      (par' : List ℕ) (left' : List ℕ) (right' : List ℕ) (bl' : List ℕ) (bag' : List ℕ)
      (free' : List ℕ),
      ⌜args = [pOutPar, pOutLeft, pOutRight, pOutBL, pOutBag, d.ms, d.capOut, d.B3,
          pPar, pLeft, pRight, pBagLen, pBag, pEdges, pFree, d.cap, d.B] ∧
        nFree = d.cap - d.ms ∧
        FlatBinTree d.ms d.cap d.D_out par' left' right' ∧
        bl'.length = d.cap ∧ bag'.length = d.cap * d.B ∧ free'.length = d.cap ∧
        (∀ x : Fin d.ms, bl'.getD x.1 0 = (d.D_out.bag x).card ∧
          flatRow bag' d.B x.1 = encodeBagRow d.B (d.D_out.bag x)) ∧
        (∀ x < d.cap, d.ms ≤ x → bl'.getD x 0 = 0 ∧ par'.getD x d.cap = d.cap) ∧
        free'.take (d.cap - d.ms) = (List.range (d.cap - d.ms)).map (d.ms + ·)⌝ *
      Assn.list pOutPar d.out.outPar * Assn.list pOutLeft d.out.outLeft *
      Assn.list pOutRight d.out.outRight * Assn.list pOutBL d.out.outBL *
      Assn.list pOutBag d.out.outBag *
      Assn.list pPar par' * Assn.list pLeft left' * Assn.list pRight right' *
      Assn.list pBagLen bl' * Assn.list pBag bag' *
      Assn.list pEdges (List.replicate (d.cap * (d.B * d.B)) 0) *
      Assn.list pFree free'

set_option maxHeartbeats 800000 in
theorem tdShrinkInstall_meets {ws : ℕ} {prog : Program} {f fillP copyP remapP widenP initFreeP : ℕ}
    {Kfill Kcopy Krem Kwid Kfree : ℕ}
    (hp : prog.procs[f]? = some (tdShrinkInstall fillP copyP remapP widenP initFreeP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun x _ => Kfill * (x.1.length + 1)))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun x _ => Kcopy * (x.1.length + 1)))
    (hremap : Meets ws prog remapP ((tdCopyRemapCapSpec ws).withCost fun (_, _, ms, _, _) _ => Krem * (ms + 1)))
    (hwiden : Meets ws prog widenP ((tdWidenBagsSpec ws).withCost fun d _ => Kwid * (d.ms * (d.B + 1) + 1)))
    (hfree : Meets ws prog initFreeP ((tdInitFreeSuffixSpec ws).withCost fun (_, _, cap) _ => Kfree * (cap + 1))) :
    Meets ws prog f ((tdShrinkInstallSpec ws).withCost fun d _ =>
      (5 * Kfill + Kcopy + 3 * Krem + 2 * Kwid + Kfree + 200) * (d.cap * (d.B * d.B) + 1)) := by
  sep_enter d with hms_c hB3B hB1 hroot_par hflat hp0 hl0 hr0 hbl0 hbag0 hedg0 hfree0 hws
  sep_words
  rcases hflat with ⟨hms_o, hoP, hoL, hoR, hoBL, hoBag, hnodes⟩
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hBB_ws : d.B * d.B < 2 ^ ws := by
    by_cases hcap0 : d.cap = 0
    · have := d.D_out.tree.root.isLt; wr_omega
    · have : 1 * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega
  have hcapBB_ws : d.cap * (d.B * d.B) < 2 ^ ws := by wr_omega
  have hB_le_BB : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have hcapB_le : d.cap * d.B ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_left d.cap hB_le_BB
  sep_step from (d.par0, d.cap) -- fill pPar
  sep_step from (d.left0, d.cap) -- fill pLeft
  sep_step from (d.right0, d.cap) -- fill pRight
  sep_step from (d.bl0, 0) -- fill pBagLen
  sep_step from (d.edges0, 0) -- fill pEdges
  sep_step from (d.out.outPar, List.replicate d.cap d.cap, d.ms, d.capOut, d.cap) -- remap par
  sep_step from (d.out.outLeft, List.replicate d.cap d.cap, d.ms, d.capOut, d.cap) -- remap left
  sep_step from (d.out.outRight, List.replicate d.cap d.cap, d.ms, d.capOut, d.cap) -- remap right
  -- Split `outBL` and `bagLen` at `d.ms` for `copyP`:
  have hsplit_oBL : Assn.list pOutBL d.out.outBL =
      Assn.list pOutBL (d.out.outBL.take d.ms) * Assn.list (pOutBL + d.ms) (d.out.outBL.drop d.ms) := by
    conv_lhs => rw [← List.take_append_drop d.ms d.out.outBL]
    rw [Assn.list_append, List.length_take, hoBL, Nat.min_eq_left hms_o]
  have hsplit_bl : Assn.list pBagLen (List.replicate d.cap 0) =
      Assn.list pBagLen (List.replicate d.ms 0) * Assn.list (pBagLen + d.ms) (List.replicate (d.cap - d.ms) 0) := by
    conv_lhs => rw [show d.cap = d.ms + (d.cap - d.ms) by wr_omega, List.replicate_add]
    rw [Assn.list_append, List.length_replicate]
  sep_apply hsplit_oBL
  sep_apply hsplit_bl
  sep_step from (d.out.outBL.take d.ms, List.replicate d.ms 0) -- copy bagLen
  sep_apply hsplit_oBL.symm
  sep_apply (show Assn.list pBagLen (d.out.outBL.take d.ms) *
      Assn.list (pBagLen + d.ms) (List.replicate (d.cap - d.ms) 0) =
      Assn.list pBagLen (d.out.outBL.take d.ms ++ List.replicate (d.cap - d.ms) 0) by
    rw [Assn.list_append, List.length_take, hoBL, Nat.min_eq_left hms_o])
  sep_step from (WidenBagsIn.mk d.capOut d.cap d.ms d.B3 d.B d.out.outBag d.bag0) -- widenBags
  sep_step from (d.free0, d.ms, d.cap) -- initFreeSuffix
  -- Assemble pure postconditions:
  wr_set par' := remapPrefix d.out.outPar (List.replicate d.cap d.cap) d.ms d.capOut d.cap
  wr_set left' := remapPrefix d.out.outLeft (List.replicate d.cap d.cap) d.ms d.capOut d.cap
  wr_set right' := remapPrefix d.out.outRight (List.replicate d.cap d.cap) d.ms d.capOut d.cap
  wr_set bl' := d.out.outBL.take d.ms ++ List.replicate (d.cap - d.ms) 0
  wr_set bag' := widenBagsModel d.out.outBag d.bag0 d.ms d.B3 d.B d.ms
  wr_set free' := freeSuffixList d.free0 d.ms d.cap
  have hpar_len : par'.length = d.cap := by
    rw [remapPrefix_length (by wr_omega) (by simp; wr_omega)]; simp
  have hleft_len : left'.length = d.cap := by
    rw [remapPrefix_length (by wr_omega) (by simp; wr_omega)]; simp
  have hright_len : right'.length = d.cap := by
    rw [remapPrefix_length (by wr_omega) (by simp; wr_omega)]; simp
  have hbl_len : bl'.length = d.cap := by
    simp [bl', hoBL]; wr_omega
  have hbag_len : bag'.length = d.cap * d.B :=
    widenBagsModel_length (by rw [hoBag]; exact Nat.mul_le_mul_right d.B3 hms_o) hbag0 (le_of_lt hB3B) hms_c d.ms le_rfl
  have hfree_len : free'.length = d.cap := freeSuffixList_length hfree0 hms_c
  have htree : FlatBinTree d.ms d.cap d.D_out par' left' right' := by
    refine ⟨hms_c, hpar_len, hleft_len, hright_len, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [remapPrefix_getD_lt (by wr_omega) x.isLt]
      cases hp' : d.D_out.tree.parent x with
      | none =>
        have hxr : x = d.D_out.tree.root := d.D_out.tree.parent_eq_none_iff.mp hp'
        subst hxr; rw [hroot_par]; simp
      | some p =>
        have hne : x ≠ d.D_out.tree.root := fun h => by rw [h, d.D_out.tree.parent_root] at hp'; cases hp'
        have hpeq := (hnodes x).2.2.1 hne p hp'
        have hplt : p.1 < d.capOut := lt_of_lt_of_le p.isLt hms_o
        rw [hpeq]; simp [show p.1 ≠ d.capOut by wr_omega]
    · intro x
      rw [remapPrefix_getD_lt (by wr_omega) x.isLt, remapPrefix_getD_lt (by wr_omega) x.isLt]
      rcases (hnodes x).2.2.2.1 with h1 | ⟨hlt, hpar, hne⟩
      · left; rw [h1]; simp
      · right
        have hlt_o : d.out.outLeft.getD x.1 d.capOut ≠ d.capOut := by wr_omega
        simp only [hlt_o, ↓reduceIte]
        refine ⟨hlt, hpar, ?_⟩
        split_ifs with hr
        · wr_omega
        · exact hne
    · intro x
      rw [remapPrefix_getD_lt (by wr_omega) x.isLt]
      rcases (hnodes x).2.2.2.2.1 with h1 | ⟨hlt, hpar⟩
      · left; rw [h1]; simp
      · right
        have hlt_o : d.out.outRight.getD x.1 d.capOut ≠ d.capOut := by wr_omega
        simp only [hlt_o, ↓reduceIte]
        exact ⟨hlt, hpar⟩
    · intro x y hy
      rw [remapPrefix_getD_lt (by wr_omega) x.isLt, remapPrefix_getD_lt (by wr_omega) x.isLt]
      have hylt : y.1 ≠ d.capOut := by have := y.isLt; wr_omega
      rcases (hnodes x).2.2.2.2.2 y hy with h1 | h2
      · left; rw [h1]; simp [hylt]
      · right; rw [h2]; simp [hylt]
  have hlive_bags : ∀ x : Fin d.ms, bl'.getD x.1 0 = (d.D_out.bag x).card ∧
      flatRow bag' d.B x.1 = encodeBagRow d.B (d.D_out.bag x) := by
    intro x
    refine ⟨?_, ?_⟩
    · dsimp only [bl']
      rw [List.getD_eq_getElem _ _ (by simp [hoBL]; wr_omega),
        List.getElem_append_left (by rw [List.length_take, hoBL]; wr_omega),
        List.getElem_take, ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact (hnodes x).1
    · rw [widenBagsModel_flatRow_lt (by rw [hoBag]; exact Nat.mul_le_mul_right d.B3 hms_o)
        hbag0 (le_of_lt hB3B) hms_c d.ms le_rfl x.1 x.isLt, (hnodes x).2.1]
      have hcard : (d.D_out.bag x).card ≤ d.B3 := by
        have hl := flatRow_length hoBag (lt_of_lt_of_le x.isLt hms_o)
        rw [(hnodes x).2.1] at hl
        unfold encodeBagRow at hl
        rw [List.length_append, Finset.length_sort] at hl; wr_omega
      exact encodeBagRow_widen hcard (le_of_lt hB3B)
  have hret : ∀ x < d.cap, d.ms ≤ x → bl'.getD x 0 = 0 ∧ par'.getD x d.cap = d.cap := by
    intro x hx hge
    refine ⟨?_, ?_⟩
    · dsimp only [bl']
      have ht : (d.out.outBL.take d.ms).length = d.ms := by rw [List.length_take, hoBL]; wr_omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, ht, List.length_replicate]; wr_omega),
        List.getElem_append_right (by wr_omega), List.getElem_replicate]
    · rw [remapPrefix_getD_ge (by wr_omega) hge (by simp; wr_omega)]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate]
  have hfree_tk : free'.take (d.cap - d.ms) = (List.range (d.cap - d.ms)).map (d.ms + ·) :=
    freeSuffixList_take
  -- Credit bound:
  have h1 : d.cap + 1 ≤ d.cap * (d.B * d.B) + 1 := by
    have : d.cap * 1 ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_left d.cap (Nat.mul_pos hB1 hB1)
    wr_omega
  have h2 : d.ms + 1 ≤ d.cap * (d.B * d.B) + 1 := by wr_omega
  have h3 : d.ms * (d.B + 1) + 1 ≤ 2 * (d.cap * (d.B * d.B) + 1) := by
    have hmsB : d.ms * d.B ≤ d.cap * (d.B * d.B) := le_trans (Nat.mul_le_mul_right d.B hms_c) hcapB_le
    have hms1 : d.ms ≤ d.cap * (d.B * d.B) := le_trans hms_c (Nat.le_mul_of_pos_right _ (Nat.mul_pos hB1 hB1))
    have hmul : d.ms * (d.B + 1) = d.ms * d.B + d.ms := by ring
    wr_omega
  have hcr : 4 * (Kfill * (d.cap + 1)) + Kfill * (d.cap * (d.B * d.B) + 1) +
      3 * (Krem * (d.ms + 1)) + Kcopy * (d.ms + 1) +
      Kwid * (d.ms * (d.B + 1) + 1) + Kfree * (d.cap + 1) + 180 ≤
      (5 * Kfill + Kcopy + 3 * Krem + 2 * Kwid + Kfree + 200) * (d.cap * (d.B * d.B) + 1) := by
    wr_set X := d.cap * (d.B * d.B) + 1
    have ha : Kfill * (d.cap + 1) ≤ Kfill * X := Nat.mul_le_mul_left Kfill h1
    have hb : Krem * (d.ms + 1) ≤ Krem * X := Nat.mul_le_mul_left Krem h2
    have hc : Kcopy * (d.ms + 1) ≤ Kcopy * X := Nat.mul_le_mul_left Kcopy h2
    have hd : Kwid * (d.ms * (d.B + 1) + 1) ≤ Kwid * (2 * X) := Nat.mul_le_mul_left Kwid h3
    have he : Kfree * (d.cap + 1) ≤ Kfree * X := Nat.mul_le_mul_left Kfree h1
    have h180 : 180 ≤ 200 * X := by dsimp only [X]; wr_omega
    have hrhs : (5 * Kfill + Kcopy + 3 * Krem + 2 * Kwid + Kfree + 200) * X =
        5 * (Kfill * X) + Kcopy * X + 3 * (Krem * X) + Kwid * (2 * X) + Kfree * X + 200 * X := by ring
    wr_omega
  have hbl_take_len : (d.out.outBL.take d.ms).length = d.ms := by rw [List.length_take, hoBL]; wr_omega
  sep_step -- return nFree
  rw [hp0, hl0, hr0, hbl0, hedg0, hbl_take_len]; wr_omega

/-- Builds the BFS top-down order `topOrd[0..ms)` and its bottom-up reverse `botOrd[0..ms)` from
`root` using `left`/`right` arrays (`O(ms + 1)`). -/
wram_def tdBfsOrders (root, ms, cap, pLeft, pRight, pTopOrd, pBotOrd) {
  mem[pTopOrd] := root
  head := 0
  tail := 1
  while head < tail {
    x := mem[pTopOrd + head]
    l := mem[pLeft + x]
    if l < cap {
      mem[pTopOrd + tail] := l
      tail := tail + 1
    }
    r := mem[pRight + x]
    if r < cap {
      mem[pTopOrd + tail] := r
      tail := tail + 1
    }
    head := head + 1
  }
  i := 0
  while i < ms {
    v := mem[pTopOrd + (ms - 1 - i)]
    mem[pBotOrd + i] := v
    i := i + 1
  }
  return 0
}

structure BfsOrdersIn where
  ms : ℕ
  cap : ℕ
  D : RootedTD (Fin ms)
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ

def tdBfsOrdersSpec (ws : ℕ) : Spec BfsOrdersIn where
  pre := fun d args =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pTopOrd : ℕ) (pBotOrd : ℕ),
      ⌜args = [d.D.tree.root.1, d.ms, d.cap, pLeft, pRight, pTopOrd, pBotOrd] ∧
        FlatBinTree d.ms d.cap d.D d.parList d.leftList d.rightList ∧
        pTopOrd + d.cap < 2 ^ ws ∧ pBotOrd + d.cap < 2 ^ ws ∧
        d.cap + 32 < 2 ^ ws⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.block pTopOrd d.cap * Assn.block pBotOrd d.cap
  post := fun d args o =>
    ⨆ (pLeft : ℕ) (pRight : ℕ) (pTopOrd : ℕ) (pBotOrd : ℕ),
      let topOrd := bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 d.ms
      ⌜args = [d.D.tree.root.1, d.ms, d.cap, pLeft, pRight, pTopOrd, pBotOrd] ∧ o = 0⌝ *
      Assn.list pLeft d.leftList * Assn.list pRight d.rightList *
      Assn.list pTopOrd topOrd * Assn.block (pTopOrd + d.ms) (d.cap - d.ms) *
      Assn.list pBotOrd topOrd.reverse * Assn.block (pBotOrd + d.ms) (d.cap - d.ms)

private lemma block_pop_one_sh (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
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

private irreducible_def BfsLoopInv (d : BfsOrdersIn) (head : ℕ) (q : List ℕ) : Prop :=
  head ≤ d.ms ∧ q = bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head

private irreducible_def RevLoopInv (topOrd : List ℕ) (ms i : ℕ) (acc : List ℕ) : Prop :=
  i ≤ ms ∧ acc = topOrd.reverse.take i

set_option maxHeartbeats 800000 in
theorem tdBfsOrders_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdBfsOrders) :
    Meets ws prog f ((tdBfsOrdersSpec ws).withCost fun d _ => 140 * d.ms + 60) := by
  sep_enter d with htree hpT_ws hpB_ws hws
  have hms_pos : 1 ≤ d.ms := Nat.lt_of_le_of_lt (Nat.zero_le _) d.D.tree.root.isLt
  have hms_c : d.ms ≤ d.cap := htree.ms_le
  have hbfs := bfsQueueRun_correct htree
  have hq_ms_len : (bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 d.ms).length = d.ms := hbfs.2.2.1
  sep_apply (block_pop_one_sh pTopOrd d.cap (by wr_omega))
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_step -- mem[pTopOrd] := root
  sep_step -- head := 0
  sep_step -- tail := 1
  sep_apply (show Assn.list pTopOrd ([v].set 0 d.D.tree.root.1) = Assn.list pTopOrd [d.D.tree.root.1] from rfl)
  sep_apply (show Assn.block (pTopOrd + 1) (d.cap - 1) =
      Assn.block (pTopOrd + [d.D.tree.root.1].length) (d.cap - [d.D.tree.root.1].length) from rfl)
  have hbfs_init : BfsLoopInv d 0 [d.D.tree.root.1] := by rw [BfsLoopInv_def]; exact ⟨Nat.zero_le _, rfl⟩
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[d.D.tree.root.1, d.ms, d.cap, pLeft, pRight, pTopOrd, pBotOrd,
        st.1, st.2.1.length, st.2.2.1, st.2.2.2.1, st.2.2.2.2, 0, 0],
      BfsLoopInv d st.1 st.2.1,
      90 * (d.ms - st.1) + 50 * d.ms + 30,
      [Assn.list pLeft d.leftList, Assn.list pRight d.rightList,
       Assn.list pTopOrd st.2.1, Assn.block (pTopOrd + st.2.1.length) (d.cap - st.2.1.length),
       Assn.block pBotOrd d.cap]⟩ : SInv))
    (fun st => d.ms - st.1)
    from (0, [d.D.tree.root.1], 0, 0, 0) with ⟨head, q, x0, l0, r0⟩
  · rw [BfsLoopInv_def] at hinv
    rcases hinv with ⟨hh_le, hq⟩
    have hh_lt : head < d.ms := by
      by_contra hge
      have hheq : head = d.ms := by wr_omega
      subst hheq; rw [hq, hq_ms_len] at hcond; wr_omega
    have hq_le_ms : q.length ≤ d.ms :=
      le_trans (hq ▸ bfsQueueRun_length_mono d.cap d.leftList d.rightList d.D.tree.root.1 hh_le)
        (le_of_eq hq_ms_len)
    have hq_step_le : (bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 (head + 1)).length ≤ d.ms :=
      le_trans (bfsQueueRun_length_mono d.cap d.leftList d.rightList d.D.tree.root.1 (by wr_omega))
        (le_of_eq hq_ms_len)
    have hh_q : head < q.length := by wr_omega
    wr_set x := q[head]'hh_q
    have hx_get : q.getD head 0 = x := List.getD_eq_getElem _ _ hh_q
    have hx_lt_ms : x < d.ms := (hbfs.1 head hh_le).2 x (hq ▸ List.getElem_mem hh_q)
    have hllen := htree.left_len
    have hrlen := htree.right_len
    have hl_get : d.leftList[x]'(by wr_omega) = d.leftList.getD x d.cap := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hr_get : d.rightList[x]'(by wr_omega) = d.rightList.getD x d.cap := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hpL_x : pLeft + x < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpR_x : pRight + x < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpT_h : pTopOrd + head < 2 ^ ws := by wr_omega
    have hstep_len_eq : (bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 (head + 1)).length =
        q.length + (if d.leftList.getD x d.cap < d.cap then 1 else 0) +
        (if d.rightList.getD x d.cap < d.cap then 1 else 0) := by
      change (bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head ++
        bfsChildrenOf d.cap d.leftList d.rightList ((bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head).getD head 0)).length = _
      rw [← hq, hx_get, List.length_append, bfsChildrenOf, List.length_append]
      split_ifs <;> simp
    sep_step -- x := mem[pTopOrd + head]
    sep_step -- l := mem[pLeft + x]
    (try subst l)
    sep_step -- seq_assoc
    sep_step -- if l < cap
    · have hl_lt : d.leftList.getD x d.cap < d.cap := by rw [← hl_get]; exact hcond_1
      have hq1_lt : q.length < d.cap := by
        simp only [hl_lt, ↓reduceIte] at hstep_len_eq; wr_omega
      sep_apply (block_pop_one_sh (pTopOrd + q.length) (d.cap - q.length) (by wr_omega))
      sep_step -- mem[pTopOrd + tail] := l
      sep_step -- tail := tail + 1
      sep_apply (show Assn.list pTopOrd q * Assn.list (pTopOrd + q.length) ([v_1].set 0 (d.leftList[x]'(by wr_omega))) =
          Assn.list pTopOrd (q ++ [d.leftList.getD x d.cap]) by
        rw [Assn.list_append, hl_get]; simp only [List.set_cons_zero])
      sep_apply (show Assn.block (pTopOrd + q.length + 1) (d.cap - q.length - 1) =
          Assn.block (pTopOrd + (q ++ [d.leftList.getD x d.cap]).length) (d.cap - (q ++ [d.leftList.getD x d.cap]).length) by
        simp [Nat.add_assoc, Nat.sub_sub])
      wr_set q1 := q ++ [d.leftList.getD x d.cap]
      have hq1_len : q1.length = q.length + 1 := by simp [q1]
      sep_step -- r := mem[pRight + x]
      (try subst r)
      sep_step -- seq_assoc
      sep_step -- if r < cap
      · have hr_lt : d.rightList.getD x d.cap < d.cap := by rw [← hr_get]; exact hcond_2
        have hq2_lt : q1.length < d.cap := by
          simp only [hl_lt, hr_lt, ↓reduceIte] at hstep_len_eq; wr_omega
        sep_apply (block_pop_one_sh (pTopOrd + q1.length) (d.cap - q1.length) (by wr_omega))
        sep_step -- mem[pTopOrd + tail] := r
        sep_step -- tail := tail + 1
        sep_apply (show Assn.list pTopOrd q1 * Assn.list (pTopOrd + q1.length) ([v_2].set 0 (d.rightList[x]'(by wr_omega))) =
            Assn.list pTopOrd (q1 ++ [d.rightList.getD x d.cap]) by
          rw [hr_get, List.set_cons_zero, Assn.list_append (l₁ := q1)])
        sep_apply (show Assn.block (pTopOrd + q1.length + 1) (d.cap - q1.length - 1) =
            Assn.block (pTopOrd + (q1 ++ [d.rightList.getD x d.cap]).length) (d.cap - (q1 ++ [d.rightList.getD x d.cap]).length) by
          simp [Nat.add_assoc, Nat.sub_sub])
        have hinv' : BfsLoopInv d (head + 1) (q1 ++ [d.rightList.getD x d.cap]) := by
          rw [BfsLoopInv_def]; refine ⟨by wr_omega, ?_⟩
          change q ++ [d.leftList.getD x d.cap] ++ [d.rightList.getD x d.cap] =
            bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head ++
              bfsChildrenOf d.cap d.leftList d.rightList ((bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head).getD head 0)
          rw [← hq, hx_get, bfsChildrenOf]
          simp only [hl_lt, hr_lt, ↓reduceIte, List.append_assoc]
        sep_step -- head := head + 1
      · have hr_nlt : ¬ d.rightList.getD x d.cap < d.cap := Nat.not_lt.mpr (by rw [← hr_get]; exact hcond_2)
        sep_step -- skip
        have hinv' : BfsLoopInv d (head + 1) q1 := by
          rw [BfsLoopInv_def]; refine ⟨by wr_omega, ?_⟩
          change q ++ [d.leftList.getD x d.cap] =
            bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head ++
              bfsChildrenOf d.cap d.leftList d.rightList ((bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head).getD head 0)
          rw [← hq, hx_get, bfsChildrenOf]
          simp only [hl_lt, hr_nlt, ↓reduceIte, List.append_nil]
        sep_step -- head := head + 1
    · have hl_nlt : ¬ d.leftList.getD x d.cap < d.cap := Nat.not_lt.mpr (by rw [← hl_get]; exact hcond_1)
      sep_step -- skip
      sep_step -- r := mem[pRight + x]
      (try subst r)
      sep_step -- seq_assoc
      sep_step -- if r < cap
      · have hr_lt : d.rightList.getD x d.cap < d.cap := by rw [← hr_get]; exact hcond_2
        have hq2_lt : q.length < d.cap := by
          simp only [hl_nlt, hr_lt, ↓reduceIte] at hstep_len_eq; wr_omega
        sep_apply (block_pop_one_sh (pTopOrd + q.length) (d.cap - q.length) (by wr_omega))
        sep_step -- mem[pTopOrd + tail] := r
        sep_step -- tail := tail + 1
        sep_apply (show Assn.list pTopOrd q * Assn.list (pTopOrd + q.length) ([v_1].set 0 (d.rightList[x]'(by wr_omega))) =
            Assn.list pTopOrd (q ++ [d.rightList.getD x d.cap]) by
          rw [Assn.list_append, hr_get]; simp only [List.set_cons_zero])
        sep_apply (show Assn.block (pTopOrd + q.length + 1) (d.cap - q.length - 1) =
            Assn.block (pTopOrd + (q ++ [d.rightList.getD x d.cap]).length) (d.cap - (q ++ [d.rightList.getD x d.cap]).length) by
          simp [Nat.add_assoc, Nat.sub_sub])
        have hinv' : BfsLoopInv d (head + 1) (q ++ [d.rightList.getD x d.cap]) := by
          rw [BfsLoopInv_def]; refine ⟨by wr_omega, ?_⟩
          change q ++ [d.rightList.getD x d.cap] =
            bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head ++
              bfsChildrenOf d.cap d.leftList d.rightList ((bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head).getD head 0)
          rw [← hq, hx_get, bfsChildrenOf]
          simp only [hl_nlt, hr_lt, ↓reduceIte, List.nil_append]
        sep_step -- head := head + 1
      · have hr_nlt : ¬ d.rightList.getD x d.cap < d.cap := Nat.not_lt.mpr (by rw [← hr_get]; exact hcond_2)
        sep_step -- skip
        have hinv' : BfsLoopInv d (head + 1) q := by
          rw [BfsLoopInv_def]; refine ⟨by wr_omega, ?_⟩
          change q = bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head ++
              bfsChildrenOf d.cap d.leftList d.rightList ((bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 head).getD head 0)
          rw [← hq, hx_get, bfsChildrenOf]
          simp only [hl_nlt, hr_nlt, ↓reduceIte, List.append_nil]
        sep_step -- head := head + 1
  · rw [BfsLoopInv_def] at hinv
    rcases hinv with ⟨hh_le, hq⟩
    have hh_eq : head = d.ms := by
      by_contra hne
      have := hbfs.2.1 head (by wr_omega)
      rw [← hq] at this; wr_omega
    subst hh_eq; subst hq
    wr_set topOrd := bfsQueueRun d.cap d.leftList d.rightList d.D.tree.root.1 d.ms
    sep_step -- i := 0
    sep_apply (show Assn.block pBotOrd d.cap =
        Assn.list pBotOrd (topOrd.reverse.take 0) * Assn.block (pBotOrd + 0) (d.cap - 0) by simp)
    have hrev_init : RevLoopInv topOrd d.ms 0 [] := by rw [RevLoopInv_def]; exact ⟨Nat.zero_le _, rfl⟩
    sep_while (fun st : ℕ × List ℕ × ℕ =>
      (⟨[d.D.tree.root.1, d.ms, d.cap, pLeft, pRight, pTopOrd, pBotOrd,
          d.ms, topOrd.length, x0, l0, r0, st.1, st.2.2],
        RevLoopInv topOrd d.ms st.1 st.2.1,
        50 * (d.ms - st.1) + 12,
        [Assn.list pLeft d.leftList, Assn.list pRight d.rightList,
         Assn.list pTopOrd topOrd, Assn.block (pTopOrd + topOrd.length) (d.cap - topOrd.length),
         Assn.list pBotOrd st.2.1, Assn.block (pBotOrd + st.1) (d.cap - st.1)]⟩ : SInv))
      (fun st => d.ms - st.1)
      from (0, [], 0) with ⟨i, acc, v1⟩
    · rw [RevLoopInv_def] at hinv
      rcases hinv with ⟨hi_le, hacc⟩
      have hi_lt : i < d.ms := by wr_omega
      have hidx_lt : d.ms - 1 - i < topOrd.length := by wr_omega
      have hacc_len : acc.length = i := by
        rw [hacc, List.length_take, List.length_reverse, hq_ms_len]; wr_omega
      sep_apply (block_pop_one_sh (pBotOrd + i) (d.cap - i) (by wr_omega))
      sep_step -- v := mem[pTopOrd + (ms - 1 - i)]
      sep_step -- mem[pBotOrd + i] := v
      have htake_eq : topOrd.reverse.take (i + 1) = acc ++ [topOrd[d.ms - 1 - i]'hidx_lt] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_reverse, hq_ms_len]; exact hi_lt),
          ← hacc]
        congr 1; simp [List.getElem_reverse, hq_ms_len]
      sep_apply (show Assn.list pBotOrd acc * Assn.list (pBotOrd + i) ([v_2].set 0 (topOrd[d.ms - 1 - i]'hidx_lt)) =
          Assn.list pBotOrd (topOrd.reverse.take (i + 1)) by
        rw [htake_eq, Assn.list_append, hacc_len]; simp)
      sep_apply (show Assn.block (pBotOrd + i + 1) (d.cap - i - 1) =
          Assn.block (pBotOrd + (i + 1)) (d.cap - (i + 1)) by
        rw [Nat.add_assoc, Nat.sub_sub])
      have hinv' : RevLoopInv topOrd d.ms (i + 1) (topOrd.reverse.take (i + 1)) := by
        rw [RevLoopInv_def]; exact ⟨by wr_omega, rfl⟩
      sep_step -- i := i + 1
    · rw [RevLoopInv_def] at hinv
      rcases hinv with ⟨hi_le, hacc⟩
      have hi_eq : i = d.ms := by wr_omega
      subst hi_eq; subst hacc
      rw [List.take_of_length_le (by rw [List.length_reverse, hq_ms_len])]
      rw [hq_ms_len]
      sep_step -- return 0

/-- Places all `mG` edges stored as flat pairs `[u₀, v₀, ...]` at `pPairs` into `pEdges` using
`tdPlaceEdge` (`O(mG * (B + 1) + 1)`). -/
wram_def tdPlaceAllEdges (placeEdgeP : ℕ) (pPairs, mG, pTop, pDep, pBagLen, pBag, pEdges, B) {
  i := 0
  while i < mG {
    off := 2 * i
    u := mem[pPairs + off]
    v := mem[pPairs + off + 1]
    _r := placeEdgeP(pTop, pDep, pBagLen, pBag, pEdges, B, u, v)
    i := i + 1
  }
  return 0
}

structure PlaceAllEdgesIn where
  cap : ℕ
  ms : ℕ
  n : ℕ
  B : ℕ
  G0 : Graph
  D : RootedTD (Fin ms)
  hD : D.IsRootedTD G0.adj (Finset.range n)
  topList : List ℕ
  depList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ

def tdPlaceAllEdgesSpec (ws : ℕ) : Spec PlaceAllEdgesIn where
  pre := fun d args =>
    ⨆ (pPairs : ℕ) (pTop : ℕ) (pDep : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      ⌜args = [pPairs, d.G0.m, pTop, pDep, pBagLen, pBag, pEdges, d.B] ∧
        d.G0.IsSimple ∧ d.G0.n = d.n ∧ d.ms ≤ d.cap ∧
        d.topList.length = d.n ∧ d.depList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧
        (∀ u (hu : u < d.n), d.topList.getD u 0 = (d.D.topNode d.hD (Finset.mem_range.mpr hu)).1) ∧
        (∀ x : Fin d.ms, d.depList.getD x.1 0 = d.D.tree.depth x ∧
          d.blList.getD x.1 0 = (d.D.bag x).card ∧ (d.D.bag x).card ≤ d.B ∧
          flatRow d.bagFlat d.B x.1 = encodeBagRow d.B (d.D.bag x)) ∧
        d.cap * (d.B * d.B) + d.n + 2 * d.G0.m + 64 < 2 ^ ws⌝ *
      Assn.list pPairs (flatPairs d.G0.edges) *
      Assn.list pTop d.topList * Assn.list pDep d.depList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges (List.replicate (d.cap * (d.B * d.B)) 0)
  post := fun d args o =>
    ⨆ (pPairs : ℕ) (pTop : ℕ) (pDep : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ) (edges' : List ℕ),
      ⌜args = [pPairs, d.G0.m, pTop, pDep, pBagLen, pBag, pEdges, d.B] ∧ o = 0 ∧
        edges'.length = d.cap * (d.B * d.B) ∧
        (∀ x : Fin d.ms, flatRow edges' (d.B * d.B) x.1 =
          encodeClAdj d.B (bagFinGraph (d.D.bag x) ((annotatedOfRootedTD d.D d.hD).edges x)))⌝ *
      Assn.list pPairs (flatPairs d.G0.edges) *
      Assn.list pTop d.topList * Assn.list pDep d.depList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges edges'

private lemma flatPairs_getElem (ps : List (ℕ × ℕ)) {i : ℕ} (hi : i < ps.length) :
    (flatPairs ps)[2 * i]'(by rw [flatPairs_length]; wr_omega) = (ps[i]'hi).1 ∧
    (flatPairs ps)[2 * i + 1]'(by rw [flatPairs_length]; wr_omega) = (ps[i]'hi).2 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p tl ih =>
    cases i with
    | zero => simp [flatPairs]
    | succ i =>
      have h1 := ih (i := i) (by simpa using hi)
      simp only [flatPairs, List.flatMap_cons, List.cons_append, List.nil_append,
        Nat.mul_add, List.getElem_cons_succ] at h1 ⊢
      exact h1

private irreducible_def PlaceAllInv (d : PlaceAllEdgesIn) (i : ℕ) (edgesCur : List ℕ) : Prop :=
  i ≤ d.G0.edges.length ∧
  edgesCur.length = d.cap * (d.B * d.B) ∧
  ∀ x : Fin d.ms, flatRow edgesCur (d.B * d.B) x.1 =
    encodeClAdj d.B (bagFinGraph (d.D.bag x) (placeEdgesPrefix d.D d.hD d.G0.edges i x))

set_option maxHeartbeats 700000 in
theorem tdPlaceAllEdges_meets {ws : ℕ} {prog : Program} {f placeEdgeP : ℕ} {Kpl : ℕ}
    (hp : prog.procs[f]? = some (tdPlaceAllEdges placeEdgeP))
    (hpl : Meets ws prog placeEdgeP ((tdPlaceEdgeSpec ws).withCost fun d _ => Kpl * (d.B + 1))) :
    Meets ws prog f ((tdPlaceAllEdgesSpec ws).withCost fun d _ =>
      d.G0.m * (Kpl * (d.B + 1) + 60) + 30) := by
  sep_enter d with hsimp hGn hms_c htlen hdlen hbllen hbaglen htop hnodes hws
  sep_words
  wr_set stepC := Kpl * (d.B + 1) + 60 with hsc_def
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pPairs, d.G0.m, pTop, pDep, pBagLen, pBag, pEdges, d.B,
        st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
      PlaceAllInv d st.1 st.2.1,
      (d.G0.m - st.1) * stepC + 12,
      [Assn.list pPairs (flatPairs d.G0.edges), Assn.list pTop d.topList,
       Assn.list pDep d.depList, Assn.list pBagLen d.blList,
       Assn.list pBag d.bagFlat, Assn.list pEdges st.2.1]⟩ : SInv))
    (fun st => d.G0.m - st.1)
    from (0, List.replicate (d.cap * (d.B * d.B)) 0, 0, 0, 0, 0)
    with ⟨i, edgesCur, off0, u0, v0, r0⟩
  · rw [PlaceAllInv_def] at hinv
    rcases hinv with ⟨hi_le, he_len, hrows⟩
    have hi_lt : i < d.G0.edges.length := by change i < d.G0.m; wr_omega
    wr_set u := (d.G0.edges[i]'hi_lt).1
    wr_set v := (d.G0.edges[i]'hi_lt).2
    have huv_lt := hsimp.1 (d.G0.edges[i]'hi_lt) (List.getElem_mem hi_lt)
    have hu_n : u < d.n := hGn ▸ huv_lt.1
    have hv_n : v < d.n := hGn ▸ huv_lt.2
    have huv_ne : u ≠ v := hsimp.2.1 (d.G0.edges[i]'hi_lt) (List.getElem_mem hi_lt)
    have hadj : d.G0.adj.Adj u v := ⟨huv_ne, d.G0.edges[i]'hi_lt, List.getElem_mem hi_lt, Or.inl ⟨rfl, rfl⟩⟩
    have hfp := flatPairs_getElem d.G0.edges hi_lt
    have hfp_len : (flatPairs d.G0.edges).length = 2 * d.G0.edges.length := flatPairs_length d.G0.edges
    have hpP_end : pPairs + 2 * d.G0.edges.length ≤ 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by rw [flatPairs_length]; wr_omega))
      rw [flatPairs_length] at this; exact this
    have hpP_0 : pPairs + 2 * i < 2 ^ ws := by wr_omega
    have hpP_1 : pPairs + 2 * i + 1 < 2 ^ ws := by wr_omega
    wr_set tx : Fin d.ms := d.D.topEdgeNode d.hD (Finset.mem_range.mpr hu_n) (Finset.mem_range.mpr hv_n)
    wr_set Hx : FinGraph := bagFinGraph (d.D.bag tx) (placeEdgesPrefix d.D d.hD d.G0.edges i tx)
    have hpe_node : tdPlaceEdgeNode (TdPlaceEdgeIn.mk d.cap d.n d.B u v d.topList d.depList d.blList d.bagFlat edgesCur Hx) = tx.1 := by
      unfold tdPlaceEdgeNode
      dsimp only
      rw [htop u hu_n, htop v hv_n,
        (hnodes (d.D.topNode d.hD (Finset.mem_range.mpr hu_n))).1,
        (hnodes (d.D.topNode d.hD (Finset.mem_range.mpr hv_n))).1]
      unfold tx RootedTD.topEdgeNode
      by_cases hle : d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hu_n)) ≤
          d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hv_n))
      · by_cases heq : d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hv_n)) ≤
            d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hu_n))
        · have hdeq : d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hu_n)) =
              d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hv_n)) := le_antisymm hle heq
          -- Both topNodes have equal depth and share a common descendant (some bag containing `u, v`), hence are equal!
          obtain ⟨s, hus, hvs⟩ := d.hD.2.2.1 u (Finset.mem_range.mpr hu_n) v (Finset.mem_range.mpr hv_n) hadj
          have htu_s := d.D.topNode_ancestor_of_mem_bag d.hD (Finset.mem_range.mpr hu_n) hus
          have htv_s := d.D.topNode_ancestor_of_mem_bag d.hD (Finset.mem_range.mpr hv_n) hvs
          have htop_eq : d.D.topNode d.hD (Finset.mem_range.mpr hu_n) =
              d.D.topNode d.hD (Finset.mem_range.mpr hv_n) := by
            rcases d.D.tree.ancestor_total htu_s htv_s with h1 | h2
            · exact d.D.tree.eq_of_ancestor_of_depth_eq h1 hdeq
            · exact (d.D.tree.eq_of_ancestor_of_depth_eq h2 hdeq.symm).symm
          simp only [hle, heq, ↓reduceIte]; exact congrArg Fin.val htop_eq
        · simp only [hle, heq, ↓reduceIte]
      · have hgt : d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hv_n)) ≤
            d.D.tree.depth (d.D.topNode d.hD (Finset.mem_range.mpr hu_n)) := by wr_omega
        simp only [hle, hgt, ↓reduceIte]
    have huv_bag := (d.D.topEdgeNode_spec d.hD (Finset.mem_range.mpr hu_n) (Finset.mem_range.mpr hv_n) hadj).1
    have hsplit_c : ((d.G0.m : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((d.G0.m : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- off := 2 * i
    sep_step -- u := mem[pPairs + off]
    have hu_eq : u_1 = u := by rw [hu_1]; exact hfp.1
    subst hu_eq
    sep_step -- v := mem[pPairs + off + 1]
    have hv_eq : v_1 = v := by rw [hv_1]; exact hfp.2
    subst hv_eq
    wr_set peIn : TdPlaceEdgeIn :=
      TdPlaceEdgeIn.mk d.cap d.n d.B u v d.topList d.depList d.blList d.bagFlat edgesCur Hx
    have htu_cap : d.topList.getD u 0 < d.cap := by
      rw [htop u hu_n]; exact lt_of_lt_of_le (d.D.topNode d.hD (Finset.mem_range.mpr hu_n)).isLt hms_c
    have htv_cap : d.topList.getD v 0 < d.cap := by
      rw [htop v hv_n]; exact lt_of_lt_of_le (d.D.topNode d.hD (Finset.mem_range.mpr hv_n)).isLt hms_c
    have hHx_can : peIn.H.IsCanonical := bagFinGraph_isCanonical _ _
    have hHx_card : peIn.H.verts.card ≤ peIn.B := (hnodes tx).2.2.1
    have hu_Hx : peIn.u ∈ peIn.H.verts := huv_bag.1
    have hv_Hx : peIn.v ∈ peIn.H.verts := huv_bag.2
    have hpe_bl : peIn.blList.getD (tdPlaceEdgeNode peIn) 0 = peIn.H.verts.card := by
      rw [hpe_node]; exact (hnodes tx).2.1
    have hpe_bag : flatRow peIn.bagFlat peIn.B (tdPlaceEdgeNode peIn) = encodeBagRow peIn.B peIn.H.verts := by
      rw [hpe_node]; exact (hnodes tx).2.2.2
    have hpe_edg : flatRow peIn.edgesFlat (peIn.B * peIn.B) (tdPlaceEdgeNode peIn) = encodeClAdj peIn.B peIn.H := by
      rw [hpe_node]; exact hrows tx
    have hpe_ws : peIn.cap * (peIn.B * peIn.B) + peIn.n + 32 < 2 ^ ws := by dsimp only [peIn]; wr_omega
    sep_step from peIn
    -- Update invariant:
    have hHx_upd : (⟨Hx.verts, insert s(u, v) Hx.edges⟩ : FinGraph) =
        bagFinGraph (d.D.bag tx) (insert s(u, v) (placeEdgesPrefix d.D d.hD d.G0.edges i tx)) := by
      unfold Hx bagFinGraph; congr 1
      ext e; simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · refine ⟨Or.inl rfl, by simpa [Sym2.mk_isDiag_iff] using huv_ne, fun z hz => ?_⟩
          rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> [exact huv_bag.1; exact huv_bag.2]
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    have hinv' : PlaceAllInv d (i + 1)
        (flatSetRow edgesCur (d.B * d.B)
          (tdPlaceEdgeNode ⟨d.cap, d.n, d.B, u, v, d.topList, d.depList, d.blList, d.bagFlat, edgesCur, Hx⟩)
          (encodeClAdj d.B ⟨Hx.verts, insert s(u, v) Hx.edges⟩)) := by
      rw [PlaceAllInv_def, hpe_node]
      refine ⟨by wr_omega, flatSetRow_length he_len (encodeClAdj_length d.B _) (lt_of_lt_of_le tx.isLt hms_c), fun x => ?_⟩
      rw [placeEdgesPrefix_succ d.D d.hD hi_lt hu_n hv_n x]
      by_cases htx : tx = x
      · subst htx
        have hif : (if d.D.topEdgeNode d.hD (Finset.mem_range.mpr hu_n) (Finset.mem_range.mpr hv_n) = tx then
            insert s(u, v) (placeEdgesPrefix d.D d.hD d.G0.edges i tx)
            else placeEdgesPrefix d.D d.hD d.G0.edges i tx) =
            insert s(u, v) (placeEdgesPrefix d.D d.hD d.G0.edges i tx) := by
          simp [tx]
        rw [hif]
        rw [flatRow_flatSetRow_self he_len (encodeClAdj_length d.B _) (lt_of_lt_of_le tx.isLt hms_c), hHx_upd]
      · have hif : (if d.D.topEdgeNode d.hD (Finset.mem_range.mpr hu_n) (Finset.mem_range.mpr hv_n) = x then
            insert s(u, v) (placeEdgesPrefix d.D d.hD d.G0.edges i x)
            else placeEdgesPrefix d.D d.hD d.G0.edges i x) =
            placeEdgesPrefix d.D d.hD d.G0.edges i x := by
          simp [tx, htx]
        rw [hif]
        have hne_val : x.1 ≠ tx.1 := fun h => htx (Fin.ext h.symm)
        rw [flatRow_flatSetRow_ne he_len (encodeClAdj_length d.B _) (lt_of_lt_of_le tx.isLt hms_c)
          (lt_of_lt_of_le x.isLt hms_c) hne_val]
        exact hrows x
    have hcr_step : (0 : ℤ) ≤ ((d.G0.m : ℤ) - (i : ℤ)) * (stepC : ℤ) + 12 - 23 -
        ((Kpl * (peIn.B + 1) : ℕ) : ℤ) - 14 - (((d.G0.m : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 12) := by
      have hpe_cost : Kpl * (peIn.B + 1) = Kpl * (d.B + 1) := rfl
      rw [hpe_cost, hsplit_c, hsc_def]; push_cast; wr_linarith
    sep_step -- i := i + 1
  · rw [PlaceAllInv_def] at hinv
    rcases hinv with ⟨hi_le, he_len, hrows⟩
    have hm_eq : d.G0.m = d.G0.edges.length := rfl
    have hi_eq : i = d.G0.edges.length := by wr_omega
    subst hi_eq
    have hrows_full : ∀ x : Fin d.ms, flatRow edgesCur (d.B * d.B) x.1 =
        encodeClAdj d.B (bagFinGraph (d.D.bag x) ((annotatedOfRootedTD d.D d.hD).edges x)) := by
      intro x
      rw [hrows x, placeEdgesPrefix_full hsimp hGn d.D d.hD x]
    have hcr_fin : (0 : ℤ) ≤ ((d.G0.m : ℤ) - (d.G0.edges.length : ℤ)) * (stepC : ℤ) + 12 - 6 := by
      rw [hm_eq]; norm_num
    sep_step -- return 0
  · rw [PlaceAllInv_def]
    refine ⟨Nat.zero_le _, List.length_replicate, fun x => ?_⟩
    rw [placeEdgesPrefix_zero, bagFinGraph_empty_encodeClAdj]
    unfold flatRow
    have h1 : (x.1 + 1) * (d.B * d.B) ≤ d.cap * (d.B * d.B) :=
      Nat.mul_le_mul_right _ (lt_of_lt_of_le x.isLt hms_c)
    have h2 : x.1 * (d.B * d.B) + d.B * d.B = (x.1 + 1) * (d.B * d.B) := by ring
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by wr_omega)]

end ShrinkStageProcs

end MinorDecomp.Dyn
