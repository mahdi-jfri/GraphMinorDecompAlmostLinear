module

public import MinorDecomp.Wall.Claim13AEscapeAlgo
public import MinorDecomp.Wall.Claim13ASpiderExtend
public import MinorDecomp.Wall.Claim13ASpiderPrune
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Spider-Forest Apex Finder for Claim 13.A (`[RS95, (9.4), (9.6)]`)

This file completes the Word-RAM implementation and verification of the spider-forest apex finder
used inside Claim 13.A (`MinorDecomp/Wall/Claim13AAlgo.lean`):

1. `zeroBlock_meets`: lifts `zeroArr` from `Assn.list` to `Assn.block` (`40 * len + 35` steps).
2. `spiderPrepareMasks`: branchless `O(n)` pass computing `(mSrc, mTgt, mBlk)` for subwall `m`
   from `(inId, subId, mW, mF)`.
3. `spiderCountLeafOcc`, `spiderScanRowHighDeg`, `spiderFindHighDeg`: `O_k(1)` scan finding either
   a spider center of degree `≥ l` or a leaf appearing in `≥ l` spiders.
4. `spiderProcessOneStep`: executes one outer iteration of `[RS95, (9.4)]` (coverage test →
   `spiderRebuildMF` → `spiderPrepareMasks` → `escapeBfs` → `spiderExtend` → `spiderPrune`).
5. `spiderFindApex`: runs `k` iterations of `spiderProcessOneStep` from the empty forest and calls
   `spiderFindHighDeg`, certifying by `rawForest_sound_and_complete` that in a `K_p`-minor-free
   graph `G` with `k = theorem_9_2_boundK l mStar p` non-dividing spaced subwalls, the returned
   vertex `v < G.n` satisfies `v ∉ Z` and is the center of an `(l, mStar)`-star over `H_drawn` in
   `G` (`GM13.IsLMStarOver`), in deterministic linear time `O_k(G.n + G.m + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram GraphMinor GraphMinor.GM09

namespace MinorDecomp.Wall

local notation "V(" G ")" => _root_.Graph.vertexSet G
local notation "E(" G ")" => _root_.Graph.edgeSet G

/-! ## 1. `zeroArr` on `Assn.block` -/

def zeroBlockSpec (w : ℕ) : Spec ℕ where
  pre := fun len args =>
    ⨆ p : ℕ, ⌜args = [p, len] ∧ p + len < 2 ^ w ∧ 1 < 2 ^ w⌝ * Assn.block p len
  post := fun len args r =>
    ⨆ p : ℕ, ⌜args = [p, len] ∧ r = 0⌝ * Assn.list p (List.replicate len 0)

theorem zeroBlock_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some zeroArr) :
    Meets w prog f ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35) := by
  obtain ⟨body, hbp, htri⟩ := zeroArr_meets (w := w) hproc
  refine ⟨body, hbp, fun len args st ω h hf c₀ hpre hd hin hok hw => ?_⟩
  obtain ⟨hregs, hpre'⟩ := Assn.pure_mul_apply.mp hpre
  have hle : ((zeroBlockSpec w).withCost fun len _ => 40 * len + 35).pre len args ≤
      ⨆ L : List ℕ, ((zeroArrSpec w).withCost fun (len, _) _ => 40 * len + 35).pre (len, L) args := by
    simp only [Spec.withCost, zeroBlockSpec, zeroArrSpec]
    rw [Assn.iSup_mul]
    refine Assn.iSup_le_iff'.mpr fun p => ?_
    rw [Assn.block, mul_assoc, Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun L => ?_
    refine Assn.le_iSup_of L ?_
    rw [Assn.iSup_mul]
    refine Assn.le_iSup_of p ?_
    intro g c hgc
    rcases Assn.pure_mul_apply.mp hgc with ⟨⟨hargs, hfit, hw1⟩, h1⟩
    rcases Assn.mul_apply.mp h1 with ⟨h₁, h₂, c₁, c₂, hd1, rfl, rfl, hL, hc⟩
    rcases Assn.pure_mul_apply.mp hL with ⟨hLlen, hlist⟩
    exact Assn.mul_intro hd1 (Assn.pure_mul_apply.mpr ⟨⟨hargs, hLlen, hfit, hw1⟩, hlist⟩) hc
  have h1 := hle _ _ hpre'
  rw [Assn.iSup_apply] at h1
  obtain ⟨L, hL⟩ := h1
  exact htri (len, L) args st ω h hf c₀ (Assn.pure_mul_apply.mpr ⟨hregs, hL⟩) hd hin hok hw

/-! ## 2. `spiderPrepareMasks`: Branchless `O(n)` Escape-BFS Mask Setup -/

/-- Fill `mSrc`, `mTgt`, `mBlk` for subwall tag `tag = m + 1` in a single branchless `O(n)` pass. -/
wram_def spiderPrepareMasks (n, inId, subId, mW, mF, mSrc, mTgt, mBlk, tag) {
  s := 0
  inF := 0
  inW := 0
  notSub := 0
  for v in 0 .. n {
    s := (mem[inId + v] == tag)
    inF := ((mem[mF + v] == 0) == 0)
    inW := ((mem[mW + v] == 0) == 0)
    notSub := ((mem[subId + v] == tag) == 0)
    mem[mSrc + v] := s
    mem[mTgt + v] := inF + (inW * notSub)
    mem[mBlk + v] := inF + inW
  }
  return 0
}

def prepSrcPrefix (inId M_src : List ℕ) (tag : ℕ) : ℕ → List ℕ
  | 0 => M_src
  | k + 1 => (prepSrcPrefix inId M_src tag k).set k (if inId.getD k 0 = tag then 1 else 0)

def prepTgtPrefix (subId M_W M_F M_tgt : List ℕ) (tag : ℕ) : ℕ → List ℕ
  | 0 => M_tgt
  | k + 1 =>
    let inF := if M_F.getD k 0 = 0 then 0 else 1
    let inW := if M_W.getD k 0 = 0 then 0 else 1
    let notSub := if subId.getD k 0 = tag then 0 else 1
    (prepTgtPrefix subId M_W M_F M_tgt tag k).set k (inF + inW * notSub)

def prepBlkPrefix (M_W M_F M_blk : List ℕ) : ℕ → List ℕ
  | 0 => M_blk
  | k + 1 =>
    let inF := if M_F.getD k 0 = 0 then 0 else 1
    let inW := if M_W.getD k 0 = 0 then 0 else 1
    (prepBlkPrefix M_W M_F M_blk k).set k (inF + inW)

private lemma length_prepSrcPrefix (inId M_src : List ℕ) (tag k : ℕ) :
    (prepSrcPrefix inId M_src tag k).length = M_src.length := by
  induction k with | zero => rfl | succ k ih => simp [prepSrcPrefix, ih]

private lemma length_prepTgtPrefix (subId M_W M_F M_tgt : List ℕ) (tag k : ℕ) :
    (prepTgtPrefix subId M_W M_F M_tgt tag k).length = M_tgt.length := by
  induction k with | zero => rfl | succ k ih => simp [prepTgtPrefix, ih]

private lemma length_prepBlkPrefix (M_W M_F M_blk : List ℕ) (k : ℕ) :
    (prepBlkPrefix M_W M_F M_blk k).length = M_blk.length := by
  induction k with | zero => rfl | succ k ih => simp [prepBlkPrefix, ih]

private lemma getD_prepSrcPrefix {inId M_src : List ℕ} {tag k v : ℕ}
    (hv : v < k) (hk : k ≤ M_src.length) :
    (prepSrcPrefix inId M_src tag k).getD v 0 = if inId.getD v 0 = tag then 1 else 0 := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    have hlen := length_prepSrcPrefix inId M_src tag k
    simp only [prepSrcPrefix]
    by_cases hvk : v = k
    · subst hvk; rw [getD_set_self (by wr_omega)]
    · rw [getD_set_ne hvk]; exact ih (by wr_omega) (by wr_omega)

private lemma getD_prepTgtPrefix {subId M_W M_F M_tgt : List ℕ} {tag k v : ℕ}
    (hv : v < k) (hk : k ≤ M_tgt.length) :
    (prepTgtPrefix subId M_W M_F M_tgt tag k).getD v 0 =
      (if M_F.getD v 0 = 0 then 0 else 1) +
        (if M_W.getD v 0 = 0 then 0 else 1) * (if subId.getD v 0 = tag then 0 else 1) := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    have hlen := length_prepTgtPrefix subId M_W M_F M_tgt tag k
    simp only [prepTgtPrefix]
    by_cases hvk : v = k
    · subst hvk; rw [getD_set_self (by wr_omega)]
    · rw [getD_set_ne hvk]; exact ih (by wr_omega) (by wr_omega)

private lemma getD_prepBlkPrefix {M_W M_F M_blk : List ℕ} {k v : ℕ}
    (hv : v < k) (hk : k ≤ M_blk.length) :
    (prepBlkPrefix M_W M_F M_blk k).getD v 0 =
      (if M_F.getD v 0 = 0 then 0 else 1) + (if M_W.getD v 0 = 0 then 0 else 1) := by
  induction k with
  | zero => wr_omega
  | succ k ih =>
    have hlen := length_prepBlkPrefix M_W M_F M_blk k
    simp only [prepBlkPrefix]
    by_cases hvk : v = k
    · subst hvk; rw [getD_set_self (by wr_omega)]
    · rw [getD_set_ne hvk]; exact ih (by wr_omega) (by wr_omega)

lemma markSet_prepSrcPrefix {n tag : ℕ} {inId M_src : List ℕ} (hSrc : M_src.length = n) :
    markSet (prepSrcPrefix inId M_src tag n) = {v | v < n ∧ inId.getD v 0 = tag} := by
  ext v
  simp only [markSet, Set.mem_ofPred_eq, length_prepSrcPrefix, hSrc]
  constructor
  · rintro ⟨hv, hne⟩
    rw [getD_prepSrcPrefix hv (by wr_omega)] at hne
    refine ⟨hv, ?_⟩
    by_contra h
    rw [ite_eq_right_iff.mpr (fun heq => (h heq).elim)] at hne
    exact hne rfl
  · rintro ⟨hv, heq⟩
    refine ⟨hv, ?_⟩
    rw [getD_prepSrcPrefix hv (by wr_omega), ite_eq_left_iff.mpr (fun h => (h heq).elim)]
    exact one_ne_zero

lemma markSet_prepTgtPrefix {n tag : ℕ} {subId M_W M_F M_tgt : List ℕ}
    (hW : M_W.length = n) (hF : M_F.length = n) (hTgt : M_tgt.length = n) :
    markSet (prepTgtPrefix subId M_W M_F M_tgt tag n) =
      (markSet M_W \ {v | v < n ∧ subId.getD v 0 = tag}) ∪ markSet M_F := by
  ext v
  simp only [markSet, Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq,
    length_prepTgtPrefix, hW, hF, hTgt]
  constructor
  · rintro ⟨hv, hne⟩
    rw [getD_prepTgtPrefix hv (by wr_omega)] at hne
    by_cases hFv : M_F.getD v 0 = 0
    · left
      refine ⟨⟨hv, ?_⟩, fun ⟨_, hsub⟩ => ?_⟩
      · intro hWv; split_ifs at hne <;> wr_omega
      · split_ifs at hne <;> wr_omega
    · exact Or.inr ⟨hv, hFv⟩
  · rintro (⟨⟨hv, hWv⟩, hnotSub⟩ | ⟨hv, hFv⟩)
    · refine ⟨hv, ?_⟩
      rw [getD_prepTgtPrefix hv (by wr_omega)]
      have hsub : subId.getD v 0 ≠ tag := fun h => hnotSub ⟨hv, h⟩
      split_ifs <;> wr_omega
    · refine ⟨hv, ?_⟩
      rw [getD_prepTgtPrefix hv (by wr_omega)]
      split_ifs <;> wr_omega

lemma markSet_prepBlkPrefix {n : ℕ} {M_W M_F M_blk : List ℕ}
    (hW : M_W.length = n) (hF : M_F.length = n) (hBlk : M_blk.length = n) :
    markSet (prepBlkPrefix M_W M_F M_blk n) = markSet M_W ∪ markSet M_F := by
  ext v
  simp only [markSet, Set.mem_union, Set.mem_ofPred_eq, length_prepBlkPrefix, hW, hF, hBlk]
  constructor
  · rintro ⟨hv, hne⟩
    rw [getD_prepBlkPrefix hv (by wr_omega)] at hne
    by_cases hFv : M_F.getD v 0 = 0
    · left; refine ⟨hv, fun hWv => ?_⟩; split_ifs at hne; wr_omega
    · exact Or.inr ⟨hv, hFv⟩
  · rintro (⟨hv, hWv⟩ | ⟨hv, hFv⟩)
    · refine ⟨hv, ?_⟩; rw [getD_prepBlkPrefix hv (by wr_omega)]; split_ifs <;> wr_omega
    · refine ⟨hv, ?_⟩; rw [getD_prepBlkPrefix hv (by wr_omega)]; split_ifs <;> wr_omega

def spiderPrepareMasksCost (n : ℕ) : ℕ :=
  190 * n + 65

def spiderPrepareMasksSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (n, inId, subId, M_W, M_F, M_src, M_tgt, M_blk, tag) args =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ) (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ),
      ⌜args = [n, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, tag] ∧
        inId.length = n ∧ subId.length = n ∧ M_W.length = n ∧ M_F.length = n ∧
        M_src.length = n ∧ M_tgt.length = n ∧ M_blk.length = n ∧
        pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧ pW + n < 2 ^ w ∧ pF + n < 2 ^ w ∧
        pSrc + n < 2 ^ w ∧ pTgt + n < 2 ^ w ∧ pBlk + n < 2 ^ w ∧
        tag < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pW M_W * Assn.list pF M_F *
      Assn.list pSrc M_src * Assn.list pTgt M_tgt * Assn.list pBlk M_blk
  post := fun (n, inId, subId, M_W, M_F, _M_src, _M_tgt, _M_blk, tag) args res =>
    ⨆ (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ) (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ)
      (M_src' : List ℕ) (M_tgt' : List ℕ) (M_blk' : List ℕ),
      ⌜args = [n, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, tag] ∧ res = 0 ∧
        M_src'.length = n ∧ M_tgt'.length = n ∧ M_blk'.length = n ∧
        markSet M_src' = {v | v < n ∧ inId.getD v 0 = tag} ∧
        markSet M_tgt' = (markSet M_W \ {v | v < n ∧ subId.getD v 0 = tag}) ∪ markSet M_F ∧
        markSet M_blk' = markSet M_W ∪ markSet M_F⌝ *
      Assn.list pIn inId * Assn.list pSub subId * Assn.list pW M_W * Assn.list pF M_F *
      Assn.list pSrc M_src' * Assn.list pTgt M_tgt' * Assn.list pBlk M_blk'

theorem spiderPrepareMasks_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hproc : prog.procs[f]? = some spiderPrepareMasks) :
    Meets w prog f ((spiderPrepareMasksSpec w).withCost fun (n, _, _, _, _, _, _, _, _) _ =>
      spiderPrepareMasksCost n) := by
  sep_enter ⟨n, inId, subId, M_W, M_F, M_src, M_tgt, M_blk, tag⟩ with
    hInLen hSubLen hWlen hFlen hSlen hTlen hBlen hinfit hsubfit hwfit hffit hsfit htfit hbfit htagfit hw2
  sep_step -- s := 0
  sep_step -- inF := 0
  sep_step -- inW := 0
  sep_step -- notSub := 0
  sep_for (fun v (g : ℕ × ℕ × ℕ × ℕ) =>
    ⟨[n, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, tag, g.1, g.2.1, g.2.2.1, g.2.2.2, v],
      v ≤ n, 170 * (n - v) + 20,
      [Assn.list pIn inId, Assn.list pSub subId, Assn.list pW M_W, Assn.list pF M_F,
        Assn.list pSrc (prepSrcPrefix inId M_src tag v),
        Assn.list pTgt (prepTgtPrefix subId M_W M_F M_tgt tag v),
        Assn.list pBlk (prepBlkPrefix M_W M_F M_blk v)]⟩) with ⟨s_t, inF_t, inW_t, notSub_t⟩
  · have hlenS := length_prepSrcPrefix inId M_src tag v
    have hlenT := length_prepTgtPrefix subId M_W M_F M_tgt tag v
    have hlenB := length_prepBlkPrefix M_W M_F M_blk v
    have hgetIn : inId[v]'(by wr_omega) = inId.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetSub : subId[v]'(by wr_omega) = subId.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetW : M_W[v]'(by wr_omega) = M_W.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetF : M_F[v]'(by wr_omega) = M_F.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    wr_set s_v : ℕ := if inId.getD v 0 = tag then 1 else 0
    wr_set inF_v : ℕ := if M_F.getD v 0 = 0 then 0 else 1
    wr_set inW_v : ℕ := if M_W.getD v 0 = 0 then 0 else 1
    wr_set notSub_v : ℕ := if subId.getD v 0 = tag then 0 else 1
    have heqF : (if (if M_F.getD v 0 = 0 then 1 else 0) = 0 then 1 else 0) = inF_v := by
      dsimp only [inF_v]; split_ifs <;> wr_omega
    have heqW : (if (if M_W.getD v 0 = 0 then 1 else 0) = 0 then 1 else 0) = inW_v := by
      dsimp only [inW_v]; split_ifs <;> wr_omega
    have heqSub : (if (if subId.getD v 0 = tag then 1 else 0) = 0 then 1 else 0) = notSub_v := by
      dsimp only [notSub_v]; split_ifs <;> wr_omega
    have hs_le : s_v ≤ 1 := by dsimp only [s_v]; split_ifs <;> wr_omega
    have hinF_le : inF_v ≤ 1 := by dsimp only [inF_v]; split_ifs <;> wr_omega
    have hinW_le : inW_v ≤ 1 := by dsimp only [inW_v]; split_ifs <;> wr_omega
    have hnotSub_le : notSub_v ≤ 1 := by dsimp only [notSub_v]; split_ifs <;> wr_omega
    have hmul_le : inW_v * notSub_v ≤ 1 := by
      have := Nat.mul_le_mul hinW_le hnotSub_le; wr_omega
    have hnextS : (prepSrcPrefix inId M_src tag v).set v s_v = prepSrcPrefix inId M_src tag (v + 1) := rfl
    have hnextT : (prepTgtPrefix subId M_W M_F M_tgt tag v).set v (inF_v + inW_v * notSub_v) =
        prepTgtPrefix subId M_W M_F M_tgt tag (v + 1) := rfl
    sep_step -- s := (mem[inId + v] == tag)
    rw [hgetIn] at hs; change s = s_v at hs; subst hs
    sep_step -- inF := ((mem[mF + v] == 0) == 0)
    rw [hgetF, heqF] at hinF; subst hinF
    sep_step -- inW := ((mem[mW + v] == 0) == 0)
    rw [hgetW, heqW] at hinW; subst hinW
    sep_step -- notSub := ((mem[subId + v] == tag) == 0)
    rw [hgetSub, heqSub] at hnotSub; subst hnotSub
    sep_step -- mem[mSrc + v] := s
    rw [hnextS]
    sep_step -- mem[mTgt + v] := inF + (inW * notSub)
    rw [hnextT]
    sep_step -- mem[mBlk + v] := inF + inW
  · sep_run
    · exact length_prepSrcPrefix inId M_src tag n |>.trans hSlen
    · exact length_prepTgtPrefix subId M_W M_F M_tgt tag n |>.trans hTlen
    · exact length_prepBlkPrefix M_W M_F M_blk n |>.trans hBlen
    · exact markSet_prepSrcPrefix hSlen
    · exact markSet_prepTgtPrefix hWlen hFlen hTlen
    · exact markSet_prepBlkPrefix hWlen hFlen hBlen
  · simp only [spiderPrepareMasksCost]; wr_omega

/-! ## 3. High-Degree Center / Shared-Leaf Apex Scanner -/

/-- Number of spiders in `F` having `v` as a leaf. -/
def leafOccCount (F : List RawSpider) (v : ℕ) : ℕ :=
  ((List.finRange F.length).filter (fun j : Fin F.length => v ∈ (F[j.1]'j.2).leaves)).length

def leafOccPrefix (F : List RawSpider) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
    leafOccPrefix F v j +
      if h : j < F.length then (if v ∈ (F[j]'h).leaves then 1 else 0) else 0

private lemma leafOccPrefix_le (F : List RawSpider) (v j : ℕ) :
    leafOccPrefix F v j ≤ j := by
  induction j with
  | zero => simp [leafOccPrefix]
  | succ j ih => simp only [leafOccPrefix]; split_ifs <;> wr_omega

private lemma leafOccPrefix_eq_take (F : List RawSpider) (v : ℕ) :
    ∀ k ≤ F.length,
      leafOccPrefix F v k =
        (((List.finRange F.length).take k).filter
          (fun j : Fin F.length => v ∈ (F[j.1]'j.2).leaves)).length := by
  intro k
  induction k with
  | zero => intro _; simp [leafOccPrefix]
  | succ k ih =>
    intro hk
    have hlt : k < (List.finRange F.length).length := by simp; wr_omega
    rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.length_append,
      ← ih (by wr_omega), leafOccPrefix]
    have hfin : (List.finRange F.length)[k]'hlt = ⟨k, by wr_omega⟩ := List.getElem_finRange hlt
    rw [hfin]
    have hk' : k < F.length := by wr_omega
    simp only [hk', ↓reduceDIte, List.filter_cons, List.filter_nil]
    by_cases hmem : v ∈ (F[k]'hk').leaves
    · simp [hmem]
    · simp [hmem]

lemma leafOccPrefix_eq_leafOccCount (F : List RawSpider) (v : ℕ) :
    leafOccPrefix F v F.length = leafOccCount F v := by
  rw [leafOccPrefix_eq_take F v F.length le_rfl]
  have htake : (List.finRange F.length).take F.length = List.finRange F.length := by
    rw [List.take_of_length_le (by simp)]
  rw [htake]; rfl

lemma SpiderMem.leafTbl_mem_iff {n k cap maxSlots : ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ} {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j : ℕ} (hj : j < F.length) (v : ℕ) :
    (∃ q < leafCnt.getD j 0, leafTbl.getD (j * cap + q) 0 = v) ↔ v ∈ (F[j]'hj).leaves := by
  have hlc := hMem.leafCnt_eq hj
  constructor
  · rintro ⟨q, hq, hqv⟩
    have hq' : q < (F[j]'hj).leaves.length := by wr_omega
    rw [hMem.leafTbl_eq hj hq'] at hqv
    rw [← hqv]; exact List.getElem_mem hq'
  · intro hv
    rcases List.mem_iff_getElem.mp hv with ⟨q, hq, rfl⟩
    refine ⟨q, by wr_omega, hMem.leafTbl_eq hj hq⟩

lemma SpiderMem.sCenter_eq_center {n k cap maxSlots : ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ} {F : List RawSpider}
    (hMem : SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F)
    {j : ℕ} (hj : j < F.length) (h3 : 3 ≤ (F[j]'hj).leaves.length) :
    sCenter.getD j 0 = (F[j]'hj).center := by
  have hrep := hMem.spider_rep j hj
  cases hFj : F[j]'hj with
  | two L => rw [hFj] at h3; simp [RawSpider.leaves] at h3
  | many c rs => rw [hFj] at hrep; exact hrep.2.1

/-- Count in how many spiders of `F` vertex `v` appears as a leaf. -/
wram_def spiderCountLeafOcc (findP : ℕ) (cap, fMeta, leafCnt, leafTbl, v) {
  sc := mem[fMeta + 0]
  cnt := 0
  deg := 0
  pos := 0
  for j in 0 .. sc {
    deg := mem[leafCnt + j]
    pos := findP(leafTbl, j * cap, deg, v)
    if pos < deg {
      cnt := cnt + 1
    }
  }
  return cnt
}

def spiderCountLeafOccCost (k cap : ℕ) : ℕ :=
  k * (60 * cap + 100) + 60

def spiderCountLeafOccSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List RawSpider × ℕ) where
  pre := fun (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, v) args =>
    ⨆ (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pMeta, pLCnt, pLTbl, v] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        pMeta + 2 < 2 ^ w ∧ pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧
        k < 2 ^ w ∧ cap < 2 ^ w ∧ v < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pMeta fMeta * Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl
  post := fun (_n, _k, cap, _maxSlots, fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, F, v) args res =>
    ⨆ (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ),
      ⌜args = [cap, pMeta, pLCnt, pLTbl, v] ∧ res = leafOccCount F v⌝ *
      Assn.list pMeta fMeta * Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl

theorem spiderCountLeafOcc_meets {w : ℕ} {prog : Program} {f findP : ℕ}
    (hproc : prog.procs[f]? = some (spiderCountLeafOcc findP))
    (hfind : Meets w prog findP ((findInSliceSpec w).withCost fun (_, _, len, _) _ => 60 * len + 45)) :
    Meets w prog f ((spiderCountLeafOccSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderCountLeafOccCost k cap) := by
  sep_enter ⟨n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, v⟩ with hMem hmfit hlcfit hltfit hk_w hcap_w hv_w hw1
  have hmlen := hMem.meta_len
  have hsc_eq := hMem.sCount_eq
  have hsc_le := hMem.sCount_le
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hsc_eq
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step -- cnt := 0
  sep_step -- deg := 0
  sep_step -- pos := 0
  sep_for (fun j (g : ℕ × ℕ) =>
    ⟨[cap, pMeta, pLCnt, pLTbl, v, F.length, leafOccPrefix F v j, g.1, g.2, j],
      j ≤ F.length, (((F.length - j) * (60 * cap + 85) + 15 : ℕ) : ℤ),
      [Assn.list pMeta fMeta, Assn.list pLCnt leafCnt, Assn.list pLTbl leafTbl]⟩) with ⟨deg_t, pos_t⟩
  · have hj : j < F.length := by wr_omega
    have hlc_le := hMem.leafCnt_le_cap hj
    wr_set d0 := leafCnt.getD j 0
    have hgetD : leafCnt[j]'(by wr_omega) = d0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hrow_le : j * cap + d0 ≤ k * cap := by
      have h1 : (j + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
    have hrow_fit : j * cap < 2 ^ w := by wr_omega
    have hcnt_le : leafOccPrefix F v j ≤ j := leafOccPrefix_le F v j
    have h1 : (F.length - j) * (60 * cap + 85) =
        (F.length - (j + 1)) * (60 * cap + 85) + (60 * cap + 85) := by
      rw [show F.length - j = F.length - (j + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    have h2 : 60 * d0 ≤ 60 * cap := Nat.mul_le_mul_left 60 hlc_le
    sep_step -- deg := mem[leafCnt + j]
    simp only [hgetD]
    sep_step from (leafTbl, j * cap, d0, v) with hpos_le hpos_hit hpos_miss -- pos := findP(...)
    sep_step -- if pos < deg
    · have hv_mem : v ∈ (F[j]'hj).leaves :=
        (hMem.leafTbl_mem_iff hj v).mp ⟨pos, hcond, hpos_hit hcond⟩
      have hnext : leafOccPrefix F v (j + 1) = leafOccPrefix F v j + 1 := by
        simp only [leafOccPrefix, hj, ↓reduceDIte, hv_mem, ↓reduceIte]
      rw [hnext]; sep_run
    · have hv_nmem : v ∉ (F[j]'hj).leaves := by
        intro hmem
        obtain ⟨q, hq, hqv⟩ := (hMem.leafTbl_mem_iff hj v).mpr hmem
        exact hpos_miss (by wr_omega) q hq hqv
      have hnext : leafOccPrefix F v (j + 1) = leafOccPrefix F v j := by
        simp only [leafOccPrefix, hj, ↓reduceDIte, hv_nmem, ↓reduceIte, Nat.add_zero]
      rw [hnext]; sep_run
  · rw [leafOccPrefix_eq_leafOccCount]; sep_run
  · simp only [spiderCountLeafOccCost, Nat.sub_zero]
    have h1 : F.length * (60 * cap + 85) + F.length * 9 ≤ F.length * (60 * cap + 100) := by
      have : F.length * (60 * cap + 85) + F.length * 9 = F.length * (60 * cap + 94) := by ring
      rw [this]; exact Nat.mul_le_mul_left F.length (by wr_omega)
    have h2 : F.length * (60 * cap + 100) ≤ k * (60 * cap + 100) :=
      Nat.mul_le_mul_right _ hsc_le
    wr_omega

/-- Scan all leaves of spider `j`; if any leaf `v` appears in `≥ l` spiders, record `(1, v)` in
`hitBuf`. -/
wram_def spiderScanRowHighDeg (countOccP : ℕ) (cap, fMeta, leafCnt, leafTbl, j, l, hitBuf) {
  deg := mem[leafCnt + j]
  rowOff := j * cap
  v := 0
  cnt := 0
  for q in 0 .. deg {
    if mem[hitBuf + 0] == 0 {
      v := mem[leafTbl + rowOff + q]
      cnt := countOccP(cap, fMeta, leafCnt, leafTbl, v)
      if cnt < l {
      } else {
        mem[hitBuf + 0] := 1
        mem[hitBuf + 1] := v
      }
    }
  }
  return 0
}

def spiderScanRowHighDegCost (k cap : ℕ) : ℕ :=
  cap * (spiderCountLeafOccCost k cap + 100) + 60

def spiderScanRowHighDegSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List RawSpider × ℕ × ℕ × List ℕ) where
  pre := fun (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, j, l, H) args =>
    ⨆ (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pHit : ℕ),
      ⌜args = [cap, pMeta, pLCnt, pLTbl, j, l, pHit] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        j < F.length ∧ H.length = 4 ∧ (H.getD 0 0 = 0 ∨ H.getD 0 0 = 1) ∧
        pMeta + 2 < 2 ^ w ∧ pLCnt + k < 2 ^ w ∧ pLTbl + k * cap < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        n < 2 ^ w ∧ k < 2 ^ w ∧ cap < 2 ^ w ∧ l < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pMeta fMeta * Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl * Assn.list pHit H
  post := fun (_n, _k, cap, _maxSlots, fMeta, _sKind, _sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, F, j, l, H) args res =>
    ⨆ (pMeta : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pHit : ℕ) (H' : List ℕ),
      ⌜args = [cap, pMeta, pLCnt, pLTbl, j, l, pHit] ∧ res = 0 ∧
        H'.length = 4 ∧ (H'.getD 0 0 = 0 ∨ H'.getD 0 0 = 1) ∧
        (H.getD 0 0 = 1 → H' = H) ∧
        (H.getD 0 0 = 0 → H'.getD 0 0 = 1 → l ≤ leafOccCount F (H'.getD 1 0)) ∧
        (H'.getD 0 0 = 0 → ∀ hj : j < F.length, ∀ v ∈ (F[j]'hj).leaves, leafOccCount F v < l)⌝ *
      Assn.list pMeta fMeta * Assn.list pLCnt leafCnt * Assn.list pLTbl leafTbl * Assn.list pHit H'

theorem spiderScanRowHighDeg_meets {w : ℕ} {prog : Program} {f countOccP : ℕ}
    (hproc : prog.procs[f]? = some (spiderScanRowHighDeg countOccP))
    (hcnt : Meets w prog countOccP ((spiderCountLeafOccSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderCountLeafOccCost k cap)) :
    Meets w prog f ((spiderScanRowHighDegSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderScanRowHighDegCost k cap) := by
  sep_enter ⟨n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, j, l, H⟩ with
    hMem hj hHlen hH01 hmfit hlcfit hltfit hhfit hn_w hk_w hcap_w hl_w hw1
  have hsc_le := hMem.sCount_le
  have hLClen := hMem.leafCnt_len
  have hLTlen := hMem.leafTbl_len
  have hlc_eq := hMem.leafCnt_eq hj
  have hlc_le := hMem.leafCnt_le_cap hj
  wr_set d0 := leafCnt.getD j 0
  have hgetD : leafCnt[j]'(by wr_omega) = d0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
  have hrow_fit : j * cap < 2 ^ w := by
    have h1 : (j + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  sep_step -- deg := mem[leafCnt + j]
  simp only [hgetD]
  sep_step -- rowOff := j * cap
  sep_step -- v := 0
  sep_step -- cnt := 0
  sep_for (fun q (g : List ℕ × ℕ × ℕ) =>
    ⟨[cap, pMeta, pLCnt, pLTbl, j, l, pHit, d0, j * cap, g.2.1, g.2.2, q],
      q ≤ d0 ∧ g.1.length = 4 ∧ (g.1.getD 0 0 = 0 ∨ g.1.getD 0 0 = 1) ∧
        (H.getD 0 0 = 1 → g.1 = H) ∧
        (H.getD 0 0 = 0 → g.1.getD 0 0 = 1 → l ≤ leafOccCount F (g.1.getD 1 0)) ∧
        (g.1.getD 0 0 = 0 → ∀ t (ht : t < q), leafOccCount F (leafTbl.getD (j * cap + t) 0) < l),
      (((d0 - q) * (spiderCountLeafOccCost k cap + 80) + 15 : ℕ) : ℤ),
      [Assn.list pMeta fMeta, Assn.list pLCnt leafCnt, Assn.list pLTbl leafTbl, Assn.list pHit g.1]⟩)
    with ⟨Ht, v_t, cnt_t⟩
  · have hHt_len : Ht.length = 4 := hinv_1
    have hHt01 : Ht.getD 0 0 = 0 ∨ Ht.getD 0 0 = 1 := hinv_2
    have hHt_eq1 := hinv_3
    have hHt_hit := hinv_4
    have hHt_miss := hinv_5
    have hgetH0 : Ht[0]'(by wr_omega) = Ht.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have h1 : (d0 - q) * (spiderCountLeafOccCost k cap + 80) =
        (d0 - (q + 1)) * (spiderCountLeafOccCost k cap + 80) + (spiderCountLeafOccCost k cap + 80) := by
      rw [show d0 - q = d0 - (q + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step -- if mem[hitBuf + 0] == 0
    · have hHt0 : Ht.getD 0 0 = 0 := by rw [← hgetH0]; exact hcond
      have hH0 : H.getD 0 0 = 0 := by
        rcases hH01 with h0 | h1'; exact h0; rw [hHt_eq1 h1'] at hHt0; wr_omega
      have hrow_q_lt : j * cap + q < k * cap := by
        have h2 : (j + 1) * cap ≤ k * cap := Nat.mul_le_mul_right cap (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h2; wr_omega
      wr_set v0 := leafTbl.getD (j * cap + q) 0
      have hv0_lt : v0 < n := hMem.leafTbl_lt hj (by wr_omega)
      have hgetV : leafTbl[j * cap + q]'(by wr_omega) = v0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- v := mem[leafTbl + rowOff + q]
      rw [hgetV] at hv; subst hv
      sep_step from (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
          rayLen, rayBuf, F, v0) -- cnt := countOccP(...)
      sep_step -- if cnt < l
      · sep_step -- skip
        intro h0 t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
        · exact hHt_miss h0 t ht'
        · exact hcond_1
      · sep_step -- mem[hitBuf + 0] := 1
        sep_step -- mem[hitBuf + 1] := v
        · right; rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
        · intro _
          have h1 : ((Ht.set 0 1).set 1 v0).getD 0 0 = 1 := by
            rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
          wr_omega
    · sep_step -- skip
  · sep_run
    intro h0 _ v hv
    rcases List.mem_iff_getElem.mp hv with ⟨t, ht, rfl⟩
    rw [← hMem.leafTbl_eq hj ht]
    exact hinv_5 h0 t (by wr_omega)
  · simp only [spiderScanRowHighDegCost, Nat.sub_zero]
    have h1 : d0 * (spiderCountLeafOccCost k cap + 80) + d0 * 9 ≤
        d0 * (spiderCountLeafOccCost k cap + 100) := by
      have : d0 * (spiderCountLeafOccCost k cap + 80) + d0 * 9 =
          d0 * (spiderCountLeafOccCost k cap + 89) := by ring
      rw [this]; exact Nat.mul_le_mul_left d0 (by wr_omega)
    have h2 : d0 * (spiderCountLeafOccCost k cap + 100) ≤
        cap * (spiderCountLeafOccCost k cap + 100) := Nat.mul_le_mul_right _ hlc_le
    wr_omega

/-- Find either a spider center of degree `≥ l` or a leaf appearing in `≥ l` spiders; records
`(found, ans)` in `hitBuf[0 .. 1]` and returns `ans`. -/
wram_def spiderFindHighDeg (scanRowP : ℕ) (cap, fMeta, sCenter, leafCnt, leafTbl, l, hitBuf) {
  mem[hitBuf + 0] := 0
  mem[hitBuf + 1] := 0
  sc := mem[fMeta + 0]
  deg := 0
  for j in 0 .. sc {
    if mem[hitBuf + 0] == 0 {
      deg := mem[leafCnt + j]
      if deg < l {
      } else {
        mem[hitBuf + 0] := 1
        mem[hitBuf + 1] := mem[sCenter + j]
      }
    }
  }
  tmp := 0
  for j in 0 .. sc {
    if mem[hitBuf + 0] == 0 {
      tmp := scanRowP(cap, fMeta, leafCnt, leafTbl, j, l, hitBuf)
      tmp := 0
    }
  }
  ans := mem[hitBuf + 1]
  return ans
}

def spiderFindHighDegCost (k cap : ℕ) : ℕ :=
  k * (spiderScanRowHighDegCost k cap + 130) + 120

def spiderFindHighDegSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List RawSpider × ℕ × List ℕ) where
  pre := fun (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, l, H) args =>
    ⨆ (pMeta : ℕ) (pCen : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pHit : ℕ),
      ⌜args = [cap, pMeta, pCen, pLCnt, pLTbl, l, pHit] ∧
        SpiderMem n k cap maxSlots fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf F ∧
        3 ≤ l ∧ H.length = 4 ∧
        pMeta + 2 < 2 ^ w ∧ pCen + k < 2 ^ w ∧ pLCnt + k < 2 ^ w ∧
        pLTbl + k * cap < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
        n < 2 ^ w ∧ k < 2 ^ w ∧ cap < 2 ^ w ∧ l < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list pMeta fMeta * Assn.list pCen sCenter * Assn.list pLCnt leafCnt *
      Assn.list pLTbl leafTbl * Assn.list pHit H
  post := fun (_n, _k, cap, _maxSlots, fMeta, _sKind, sCenter, _sDeg, _sSlot, leafCnt, leafTbl,
      _rayLen, _rayBuf, F, l, _H) args ans =>
    ⨆ (pMeta : ℕ) (pCen : ℕ) (pLCnt : ℕ) (pLTbl : ℕ) (pHit : ℕ) (H' : List ℕ),
      ⌜args = [cap, pMeta, pCen, pLCnt, pLTbl, l, pHit] ∧
        H'.length = 4 ∧ (H'.getD 0 0 = 0 ∨ H'.getD 0 0 = 1) ∧ ans = H'.getD 1 0 ∧
        (H'.getD 0 0 = 1 →
          (∃ (j : ℕ) (hj : j < F.length), l ≤ (F[j]'hj).leaves.length ∧ ans = (F[j]'hj).center) ∨
          l ≤ leafOccCount F ans) ∧
        (H'.getD 0 0 = 0 →
          (∀ j (hj : j < F.length), (F[j]'hj).leaves.length < l) ∧
          (∀ v : ℕ, leafOccCount F v < l))⌝ *
      Assn.list pMeta fMeta * Assn.list pCen sCenter * Assn.list pLCnt leafCnt *
      Assn.list pLTbl leafTbl * Assn.list pHit H'

theorem spiderFindHighDeg_meets {w : ℕ} {prog : Program} {f scanRowP : ℕ}
    (hproc : prog.procs[f]? = some (spiderFindHighDeg scanRowP))
    (hscan : Meets w prog scanRowP ((spiderScanRowHighDegSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderScanRowHighDegCost k cap)) :
    Meets w prog f ((spiderFindHighDegSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderFindHighDegCost k cap) := by
  sep_enter ⟨n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
      rayLen, rayBuf, F, l, H⟩ with
    hMem hl3 hHlen hmfit hcenfit hlcfit hltfit hhfit hn_w hk_w hcap_w hl_w hw1
  have hmlen := hMem.meta_len
  have hsc_eq := hMem.sCount_eq
  have hsc_le := hMem.sCount_le
  have hClen := hMem.sCenter_len
  have hLClen := hMem.leafCnt_len
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hsc_eq
  sep_step -- mem[hitBuf + 0] := 0
  sep_step -- mem[hitBuf + 1] := 0
  wr_set H0 := (H.set 0 0).set 1 0
  have hH0_len : H0.length = 4 := by simp [H0, hHlen]
  have hH0_0 : H0.getD 0 0 = 0 := by rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step -- deg := 0
  sep_for (fun j (g : List ℕ × ℕ) =>
    ⟨[cap, pMeta, pCen, pLCnt, pLTbl, l, pHit, F.length, g.2, j, 0, 0],
      j ≤ F.length ∧ g.1.length = 4 ∧ (g.1.getD 0 0 = 0 ∨ g.1.getD 0 0 = 1) ∧
        (g.1.getD 0 0 = 1 →
          ∃ (j' : ℕ) (hj' : j' < F.length), l ≤ (F[j']'hj').leaves.length ∧ g.1.getD 1 0 = (F[j']'hj').center) ∧
        (g.1.getD 0 0 = 0 → ∀ q (hq : q < F.length), q < j → (F[q]'hq).leaves.length < l),
      (((F.length - j) * 65 + F.length * (spiderScanRowHighDegCost k cap + 55) + 45 : ℕ) : ℤ),
      [Assn.list pMeta fMeta, Assn.list pCen sCenter, Assn.list pLCnt leafCnt,
        Assn.list pLTbl leafTbl, Assn.list pHit g.1]⟩) with ⟨H1, deg_t⟩
  · have hH1_len : H1.length = 4 := hinv_1
    have hH1_01 : H1.getD 0 0 = 0 ∨ H1.getD 0 0 = 1 := hinv_2
    have hH1_hit := hinv_3
    have hH1_miss := hinv_4
    have hgetH0 : H1[0]'(by wr_omega) = H1.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hj : j < F.length := by wr_omega
    have hlc_eq := hMem.leafCnt_eq hj
    wr_set d0 := leafCnt.getD j 0
    have hgetD : leafCnt[j]'(by wr_omega) = d0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetC : sCenter[j]'(by wr_omega) = sCenter.getD j 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- if mem[hitBuf + 0] == 0
    · sep_step -- deg := mem[leafCnt + j]
      simp only [hgetD]
      sep_step -- if deg < l
      · sep_step -- skip
        intro h0 q hq hqj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hqj with hq' | rfl
        · exact hH1_miss h0 q hq hq'
        · wr_omega
      · have hlj : l ≤ (F[j]'hj).leaves.length := by wr_omega
        have hcen_eq := hMem.sCenter_eq_center hj (by wr_omega)
        sep_step -- mem[hitBuf + 0] := 1
        sep_step -- mem[hitBuf + 1] := mem[sCenter + j]
        · right; rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]
        · intro _; refine ⟨j, hj, hlj, ?_⟩
          rw [getD_set_self (by simp [hH1_len]), hgetC, hcen_eq]
        · intro h0; rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)] at h0; wr_omega
    · sep_step -- skip
  · have hH1_len : H1.length = 4 := hinv_1
    have hH1_01 : H1.getD 0 0 = 0 ∨ H1.getD 0 0 = 1 := hinv_2
    have hH1_hit := hinv_3
    have hH1_miss := hinv_4
    clear hinv hinv_1 hinv_2 hinv_3 hinv_4
    sep_step -- tmp := 0
    sep_for (fun j (g : List ℕ × ℕ) =>
      ⟨[cap, pMeta, pCen, pLCnt, pLTbl, l, pHit, F.length, deg_t, j, g.2, 0],
        j ≤ F.length ∧ g.1.length = 4 ∧ (g.1.getD 0 0 = 0 ∨ g.1.getD 0 0 = 1) ∧
          (g.1.getD 0 0 = 1 →
            (∃ (j' : ℕ) (hj' : j' < F.length), l ≤ (F[j']'hj').leaves.length ∧ g.1.getD 1 0 = (F[j']'hj').center) ∨
            l ≤ leafOccCount F (g.1.getD 1 0)) ∧
          (g.1.getD 0 0 = 0 →
            (∀ q (hq : q < F.length), (F[q]'hq).leaves.length < l) ∧
            (∀ q (hq : q < F.length), q < j → ∀ v ∈ (F[q]'hq).leaves, leafOccCount F v < l)),
        (((F.length - j) * (spiderScanRowHighDegCost k cap + 45) + 25 : ℕ) : ℤ),
        [Assn.list pMeta fMeta, Assn.list pCen sCenter, Assn.list pLCnt leafCnt,
          Assn.list pLTbl leafTbl, Assn.list pHit g.1]⟩) with ⟨H2, tmp_t⟩
    · have hH2_len : H2.length = 4 := hinv_1
      have hH2_01 : H2.getD 0 0 = 0 ∨ H2.getD 0 0 = 1 := hinv_2
      have hH2_hit := hinv_3
      have hH2_miss := hinv_4
      have hgetH0 : H2[0]'(by wr_omega) = H2.getD 0 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have h1 : (F.length - j) * (spiderScanRowHighDegCost k cap + 45) =
          (F.length - (j + 1)) * (spiderScanRowHighDegCost k cap + 45) +
            (spiderScanRowHighDegCost k cap + 45) := by
        rw [show F.length - j = F.length - (j + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
      sep_step -- if mem[hitBuf + 0] == 0
      · have hH20 : H2.getD 0 0 = 0 := by rw [← hgetH0]; exact hcond
        sep_step from (n, k, cap, maxSlots, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl,
            rayLen, rayBuf, F, j, l, H2)
          with hH3len hH301 _ hH3hit hH3miss -- tmp := scanRowP(...)
        sep_step -- tmp := 0
        intro h0'
        refine ⟨(hH2_miss hH20).1, fun q hq hqj v hv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hqj with hq' | rfl
        · exact (hH2_miss hH20).2 q hq hq' v hv
        · exact hH3miss h0' hq v hv
      · sep_step -- skip
    · have hH2_len : H2.length = 4 := hinv_1
      have hgetH1 : H2[1]'(by wr_omega) = H2.getD 1 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- ans := mem[hitBuf + 1]
      simp only [hgetH1]
      sep_run
      intro h0
      refine ⟨(hinv_4 h0).1, fun v => ?_⟩
      by_cases hex : ∃ (q : ℕ) (hq : q < F.length), v ∈ (F[q]'hq).leaves
      · rcases hex with ⟨q, hq, hv⟩
        exact (hinv_4 h0).2 q hq hq v hv
      · have hzero : leafOccCount F v = 0 := by
          unfold leafOccCount
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q _ hmem
          exact hex ⟨q.1, q.2, of_decide_eq_true hmem⟩
        wr_omega
    · intro h1; exact Or.inl (hH1_hit h1)
  · simp only [spiderFindHighDegCost, Nat.sub_zero]
    have h1 : F.length * 65 + F.length * (spiderScanRowHighDegCost k cap + 55) + F.length * 9 ≤
        F.length * (spiderScanRowHighDegCost k cap + 130) := by
      have : F.length * 65 + F.length * (spiderScanRowHighDegCost k cap + 55) + F.length * 9 =
          F.length * (spiderScanRowHighDegCost k cap + 129) := by ring
      rw [this]; exact Nat.mul_le_mul_left F.length (by wr_omega)
    have h2 : F.length * (spiderScanRowHighDegCost k cap + 130) ≤
        k * (spiderScanRowHighDegCost k cap + 130) := Nat.mul_le_mul_right _ hsc_le
    wr_omega

/-! ## 4. Pure Bridge Lemmas for One Outer Step -/

lemma RawForestLocalMin.mono {k m₁ m₂ : ℕ} {H_sub : Fin k → GM13.Wall ℕ ℕ} {F : List RawSpider}
    (hle : m₁ ≤ m₂) (hloc : RawForestLocalMin H_sub m₁ F) :
    RawForestLocalMin H_sub m₂ F :=
  ⟨fun j₀ hj₀ hall => hloc.1 j₀ hj₀ (fun i hi => hall i (lt_of_lt_of_le hi hle)),
   fun j₀ hj₀ w₀ h3 hw₀ hall => hloc.2 j₀ hj₀ w₀ h3 hw₀ (fun i hi => hall i (lt_of_lt_of_le hi hle))⟩

lemma rawForestValid_of_spiderExtendResult {G_off : Graph} {W_V : Set ℕ} {k m : ℕ}
    {H_sub : Fin k → GM13.Wall ℕ ℕ}
    (hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ W_V)
    (hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)))
    (hm : m < k)
    {F F' : List RawSpider}
    (hF : RawForestValid G_off W_V H_sub m F)
    (hloc : RawForestLocalMin H_sub m F)
    (huncov : ∀ j (hj : j < F.length), ¬ (F[j]'hj).Covers (H_sub ⟨m, hm⟩))
    {vs : List ℕ}
    (hvs : IsEscapePath G_off (H_sub ⟨m, hm⟩).insideVerts
      ((W_V \ V((H_sub ⟨m, hm⟩).graph)) ∪ rawForestOffWall W_V F)
      (W_V ∪ rawForestOffWall W_V F) vs)
    (hres : spiderExtendResult F vs W_V F') :
    RawForestValid G_off W_V H_sub (m + 1) F' := by
  rcases hres with ⟨hy_notF, rfl⟩ | ⟨hy_notW, j, hj, hcase⟩
  · have hyW : vs.headD 0 ∈ W_V := by
      rcases hvs.2.2.2.1 with hW | hF'
      · exact hW.1
      · exact (hy_notF hF').elim
    exact rawForestCase1_valid hsubV hm hF hvs hyW
  · rcases hcase with ⟨L, pos, hFj, hpos, hy_eq, rfl⟩ |
        ⟨c, rs, hFj, hy_eq, rfl⟩ |
        ⟨c, rs, r, hr, pos, hFj, hpos, hy_eq, hy_ne, rfl⟩
    · exact rawForestCase2_valid hsubV hdisj hm hF hloc huncov hvs hj hFj hpos hy_eq hy_notW
    · exact rawForestCase3_valid hsubV hdisj hm hF hloc huncov hvs hj hFj hy_eq
    · exact rawForestCase4_valid hsubV hdisj hm hF hloc huncov hvs hj hFj hr hpos hy_eq hy_ne hy_notW

lemma spiderPruneCost_mono {n k cap m₁ m₂ pb₁ pb₂ : ℕ} (hm : m₁ ≤ m₂) (hpb : pb₁ ≤ pb₂) :
    spiderPruneCost n k cap m₁ pb₁ ≤ spiderPruneCost n k cap m₂ pb₂ := by
  have h1 : spiderAllCoveredCost k cap m₁ ≤ spiderAllCoveredCost k cap m₂ := by
    simp only [spiderAllCoveredCost]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
  have h2 : spiderFindRedSpiderCost k cap m₁ ≤ spiderFindRedSpiderCost k cap m₂ := by
    simp only [spiderFindRedSpiderCost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.add_le_add_right h1 _)) _
  have h3 : spiderFindRedLeafInRowCost k cap m₁ ≤ spiderFindRedLeafInRowCost k cap m₂ := by
    simp only [spiderFindRedLeafInRowCost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left cap (Nat.add_le_add_right h1 _)) _
  have h4 : spiderFindRedLeafCost k cap m₁ ≤ spiderFindRedLeafCost k cap m₂ := by
    simp only [spiderFindRedLeafCost]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.add_le_add_right h3 _)) _
  have h5 : spiderPruneStepCost n k cap m₁ ≤ spiderPruneStepCost n k cap m₂ := by
    simp only [spiderPruneStepCost]; wr_omega
  simp only [spiderPruneCost]
  have h6 : (pb₁ + 1) * (spiderPruneStepCost n k cap m₁ + 45) ≤
      (pb₂ + 1) * (spiderPruneStepCost n k cap m₂ + 45) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  wr_omega

private lemma getD_padList {n : ℕ} {vs : List ℕ} {t : ℕ} (ht : t < vs.length) :
    (padList n vs).getD t 0 = vs[t]'ht := by
  simp only [padList]
  rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left ht]

private lemma spiderMem_empty {n k cap maxSlots : ℕ}
    {fMeta sKind sCenter sDeg sSlot leafCnt leafTbl rayLen rayBuf : List ℕ}
    (hcap : cap = k + 2)
    (hmlen : fMeta.length = 2) (hKlen : sKind.length = k) (hClen : sCenter.length = k)
    (hDlen : sDeg.length = k) (hSlen : sSlot.length = k * cap) (hLClen : leafCnt.length = k)
    (hLTlen : leafTbl.length = k * cap) (hRLlen : rayLen.length = maxSlots)
    (hRBlen : rayBuf.length = maxSlots * n) :
    SpiderMem n k cap maxSlots ((fMeta.set 0 0).set 1 0) sKind sCenter sDeg sSlot
      leafCnt leafTbl rayLen rayBuf [] := by
  refine ⟨hcap, by simp [hmlen], hKlen, hClen, hDlen, hSlen, hLClen, hLTlen, hRLlen, hRBlen,
    ?_, by simp, ?_, fun j hj => by simp at hj⟩
  · rw [getD_set_ne (by wr_omega), getD_set_self (by wr_omega)]; rfl
  · rw [getD_set_self (by simp [hmlen])]; exact Nat.zero_le _

/-! ## 5. `spiderProcessOneStep`: One Outer Iteration of `[RS95, (9.4)]` -/

/-- Execute step `m` of the `[RS95, (9.4)]` spider-forest construction: if subwall `m` is already
covered, do nothing; otherwise rebuild `mF`, prepare `(mSrc, mTgt, mBlk)`, find an escape path via
`escapeBfs`, extend the forest (Cases 1–4), and prune back to local minimality. -/
wram_def spiderProcessOneStep
    (isCovP rebuildMFP prepMasksP zeroP escBfsP extendP pruneP : ℕ)
    (o, b, n, cap, inId, subId, mW, mF, mSrc, mTgt, mBlk, work, pathBuf, hitBuf,
     fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, m) {
  sc := mem[fMeta + 0]
  cov := isCovP(cap, inId, subId, fMeta, leafCnt, leafTbl, m, sc, sc, 0)
  if cov {
    return 0
  } else {
    tmp := rebuildMFP(n, cap, mW, mF, fMeta, sDeg, sSlot, rayLen, rayBuf)
    tmp := prepMasksP(n, inId, subId, mW, mF, mSrc, mTgt, mBlk, m + 1)
    tmp := zeroP(work, n + n)
    tmp := zeroP(pathBuf, n)
    len := escBfsP(o, b, n, mSrc, mTgt, mBlk, work, pathBuf)
    tmp := extendP(n, cap, mF, pathBuf, len, hitBuf,
      fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf)
    tmp := pruneP(n, cap, inId, subId, hitBuf,
      fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf,
      m + 1, 5 * (m + 1) + 1)
    return 0
  }
}

def spiderProcessOneStepCost (n mE k cap : ℕ) : ℕ :=
  spiderIsCoveredCost k cap +
  spiderRebuildMFCost n k cap +
  spiderPrepareMasksCost n +
  (40 * (n + n) + 35) +
  (40 * n + 35) +
  escapeBfsCost n mE +
  spiderExtendCost n k cap +
  spiderPruneCost n k cap k (5 * k) +
  350

structure SpiderStepArg where
  n : ℕ
  k : ℕ
  cap : ℕ
  maxSlots : ℕ
  m : ℕ
  G_off : Graph
  W_V : Set ℕ
  H_sub : Fin k → GM13.Wall ℕ ℕ
  inId : List ℕ
  subId : List ℕ
  M_W : List ℕ
  M_F : List ℕ
  M_src : List ℕ
  M_tgt : List ℕ
  M_blk : List ℕ
  pathBuf : List ℕ
  H : List ℕ
  fMeta : List ℕ
  sKind : List ℕ
  sCenter : List ℕ
  sDeg : List ℕ
  sSlot : List ℕ
  leafCnt : List ℕ
  leafTbl : List ℕ
  rayLen : List ℕ
  rayBuf : List ℕ
  F : List RawSpider

def SpiderStepPtrsFit (w n mE k cap maxSlots o b pIn pSub pW pF pSrc pTgt pBlk pWork pPath pHit
    pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf : ℕ) : Prop :=
  o + n + 1 < 2 ^ w ∧
  b + mE < 2 ^ w ∧
  pIn + n < 2 ^ w ∧ pSub + n < 2 ^ w ∧
  pW + n < 2 ^ w ∧ pF + n < 2 ^ w ∧
  pSrc + n < 2 ^ w ∧ pTgt + n < 2 ^ w ∧ pBlk + n < 2 ^ w ∧
  pWork + n + n < 2 ^ w ∧ pPath + n < 2 ^ w ∧ pHit + 4 < 2 ^ w ∧
  SpiderPtrsFit w n k cap maxSlots pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf

def spiderProcessOneStepSpec (w : ℕ) : Spec SpiderStepArg where
  pre := fun a args =>
    ⨆ (o : ℕ) (b : ℕ) (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ)
      (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (pWork : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [o, b, a.n, a.cap, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, pWork, pPath, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, a.m] ∧
        a.G_off.IsValid ∧ a.G_off.n = a.n ∧ a.m < a.k ∧ 5 * a.k + 4 ≤ a.maxSlots ∧
        (∀ i : Fin a.k, V((a.H_sub i).graph) ⊆ a.W_V) ∧
        Pairwise (fun i₁ i₂ : Fin a.k => Disjoint V((a.H_sub i₁).graph) V((a.H_sub i₂).graph)) ∧
        (∀ hm : a.m < a.k, ∃ vs : List ℕ, IsEscapePath a.G_off (a.H_sub ⟨a.m, hm⟩).insideVerts
          ((a.W_V \ V((a.H_sub ⟨a.m, hm⟩).graph)) ∪ rawForestOffWall a.W_V a.F)
          (a.W_V ∪ rawForestOffWall a.W_V a.F) vs) ∧
        SubwallLabels a.n a.k a.H_sub a.inId a.subId ∧
        a.M_W.length = a.n ∧ markSet a.M_W = a.W_V ∧
        a.M_F.length = a.n ∧ a.M_src.length = a.n ∧ a.M_tgt.length = a.n ∧
        a.M_blk.length = a.n ∧ a.pathBuf.length = a.n ∧ a.H.length = 4 ∧
        SpiderMem a.n a.k a.cap a.maxSlots a.fMeta a.sKind a.sCenter a.sDeg a.sSlot
          a.leafCnt a.leafTbl a.rayLen a.rayBuf a.F ∧
        RawForestValid a.G_off a.W_V a.H_sub a.m a.F ∧
        RawForestLocalMin a.H_sub a.m a.F ∧
        a.fMeta.getD 1 0 + totalLeaves a.F ≤ 5 * a.m ∧
        SpiderStepPtrsFit w a.n (start (incNbrList a.G_off) a.n) a.k a.cap a.maxSlots
          o b pIn pSub pW pF pSrc pTgt pBlk pWork pPath pHit
          pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.adj o b a.n (incNbrList a.G_off) *
      Assn.list pIn a.inId * Assn.list pSub a.subId *
      Assn.list pW a.M_W * Assn.list pF a.M_F *
      Assn.list pSrc a.M_src * Assn.list pTgt a.M_tgt * Assn.list pBlk a.M_blk *
      Assn.block pWork (a.n + a.n) * Assn.list pPath a.pathBuf * Assn.list pHit a.H *
      Assn.list pMeta a.fMeta * Assn.list pKind a.sKind * Assn.list pCen a.sCenter *
      Assn.list pDeg a.sDeg * Assn.list pSlot a.sSlot * Assn.list pLCnt a.leafCnt *
      Assn.list pLTbl a.leafTbl * Assn.list pRLen a.rayLen * Assn.list pRBuf a.rayBuf
  post := fun a args res =>
    ⨆ (o : ℕ) (b : ℕ) (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ)
      (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (pWork : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (M_F' : List ℕ) (M_src' : List ℕ) (M_tgt' : List ℕ) (M_blk' : List ℕ)
      (pathBuf' : List ℕ) (H' : List ℕ)
      (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ) (sSlot' : List ℕ)
      (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [o, b, a.n, a.cap, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, pWork, pPath, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, a.m] ∧ res = 0 ∧
        M_F'.length = a.n ∧ M_src'.length = a.n ∧ M_tgt'.length = a.n ∧
        M_blk'.length = a.n ∧ pathBuf'.length = a.n ∧ H'.length = 4 ∧
        ∃ F' : List RawSpider,
          SpiderMem a.n a.k a.cap a.maxSlots fMeta' sKind' sCenter' sDeg' sSlot'
            leafCnt' leafTbl' rayLen' rayBuf' F' ∧
          RawForestValid a.G_off a.W_V a.H_sub (a.m + 1) F' ∧
          RawForestLocalMin a.H_sub (a.m + 1) F' ∧
          fMeta'.getD 1 0 + totalLeaves F' ≤ 5 * (a.m + 1)⌝ *
      Assn.adj o b a.n (incNbrList a.G_off) *
      Assn.list pIn a.inId * Assn.list pSub a.subId *
      Assn.list pW a.M_W * Assn.list pF M_F' *
      Assn.list pSrc M_src' * Assn.list pTgt M_tgt' * Assn.list pBlk M_blk' *
      Assn.block pWork (a.n + a.n) * Assn.list pPath pathBuf' * Assn.list pHit H' *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

set_option maxHeartbeats 1200000 in
theorem spiderProcessOneStep_meets {w : ℕ} {prog : Program}
    {f isCovP rebuildMFP prepMasksP zeroP escBfsP extendP pruneP : ℕ}
    (hproc : prog.procs[f]? = some (spiderProcessOneStep isCovP rebuildMFP prepMasksP zeroP escBfsP extendP pruneP))
    (hcov : Meets w prog isCovP ((spiderIsCoveredSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderIsCoveredCost k cap))
    (hreb : Meets w prog rebuildMFP ((spiderRebuildMFSpec w).withCost fun (n, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderRebuildMFCost n k cap))
    (hprep : Meets w prog prepMasksP ((spiderPrepareMasksSpec w).withCost fun (n, _, _, _, _, _, _, _, _) _ =>
      spiderPrepareMasksCost n))
    (hzero : prog.procs[zeroP]? = some zeroArr)
    (hesc : Meets w prog escBfsP ((escapeBfsSpec w).withCost fun (G_off, _, _, _) _ =>
      escapeBfsCost G_off.n G_off.m))
    (hext : Meets w prog extendP ((spiderExtendSpec w).withCost fun (n, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderExtendCost n k cap))
    (hprune : Meets w prog pruneP ((spiderPruneSpec w).withCost fun a _ =>
      spiderPruneCost a.n a.k a.cap a.m a.potBound)) :
    Meets w prog f ((spiderProcessOneStepSpec w).withCost fun a _ =>
      spiderProcessOneStepCost a.n a.G_off.m a.k a.cap) := by
  have hzeroArr := zeroArr_meets (w := w) hzero
  have hzeroBlk := zeroBlock_meets (w := w) hzero
  sep_enter a with hGval hGn hmk hms_ge hsubV hdisj hEsc hLab hWlen hWset
    hFlen hSlen hTlen hBlen hPBl hHlen hMem hValid hloc hpot hstepfit
  rcases a with ⟨n, k, cap, maxSlots, m, G_off, W_V, H_sub, inId, subId, M_W, M_F, M_src, M_tgt,
    M_blk, pathBuf, H, fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F⟩
  dsimp only at *
  rcases hstepfit with ⟨hofit, hbfit, hinfit, hsubfit, hwfit, hffit, hsfit, htfit, hblkfit,
    hworkfit, hpbfit, hhfit, hfit⟩
  have hfit' := hfit
  rcases hfit with ⟨hmfit, hkfit, hcenfit, hdfit, hsfit', hlcfit, hltfit, hrlfit, hrbfit,
    hn_w, hk_w, hcap_w, hms_w, hw1⟩
  have hw2 : 2 < 2 ^ w := by wr_omega
  have hmlen := hMem.meta_len
  have hsc_eq := hMem.sCount_eq
  have hsc_le := hMem.sCount_le
  have hInLen : inId.length = n := hLab.1
  have hSubLen : subId.length = n := hLab.2.1
  have hgetSc : fMeta[0]'(by wr_omega) = F.length := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hsc_eq
  sep_step -- sc := mem[fMeta + 0]
  simp only [hgetSc]
  sep_step from (n, k, cap, maxSlots, inId, subId, fMeta, sKind, sCenter, sDeg, sSlot,
      leafCnt, leafTbl, rayLen, rayBuf, F, m, F.length, F.length, 0)
    with hcov01 hcov_iff -- cov := isCovP(...)
  sep_step -- if cov
  · -- Already covered: keep `F`!
    have hcov1 : cov = 1 := by wr_omega
    have hcov_m : ∃ (j : ℕ) (hj : j < F.length), (F[j]'hj).Covers (H_sub ⟨m, hmk⟩) := by
      rcases hcov_iff.mp hcov1 with ⟨j, hj, _, hrow⟩
      rw [ite_eq_right_iff.mpr (fun h => by wr_omega)] at hrow
      exact ⟨j, hj, (hMem.rowCoversSkip_noSkip_iff hLab hj ⟨m, hmk⟩).mp hrow⟩
    have hValid' : RawForestValid G_off W_V H_sub (m + 1) F :=
      ⟨hValid.spiders_valid, hValid.pairwise_disj, fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq
        · exact hValid.covers i hi'
        · have hi_m : i = ⟨m, hmk⟩ := Fin.ext hi_eq
          subst hi_m; exact hcov_m⟩
    sep_run
    · simp only [spiderProcessOneStepCost]; wr_omega
    · exact ⟨F, hMem, hValid', hloc.mono (by wr_omega), by wr_omega⟩
  · -- Uncovered: rebuild `mF`, prepare masks, run `escapeBfs`, extend, prune!
    have huncov : ∀ j (hj : j < F.length), ¬ (F[j]'hj).Covers (H_sub ⟨m, hmk⟩) := by
      intro j hj hcov_j
      have hfc : ForestCoversSkip inId subId leafCnt leafTbl cap F.length F.length F.length 0 m := by
        refine ⟨j, hj, by wr_omega, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h => by wr_omega)]
        exact (hMem.rowCoversSkip_noSkip_iff hLab hj ⟨m, hmk⟩).mpr hcov_j
      have := hcov_iff.mpr hfc; wr_omega
    sep_step from (n, k, cap, maxSlots, M_W, M_F, fMeta, sKind, sCenter, sDeg, sSlot,
        leafCnt, leafTbl, rayLen, rayBuf, F)
      with hMF1_len hMF1_set -- tmp := rebuildMFP(...)
    rw [hWset] at hMF1_set
    sep_step from (n, inId, subId, M_W, M_F', M_src, M_tgt, M_blk, m + 1)
      with hS1_len hT1_len hB1_len hS1_set hT1_set hB1_set -- tmp := prepMasksP(...)
    -- Rewrite `hS1_set`, `hT1_set`, `hB1_set` to exact mathematical sets for `H_sub ⟨m, hmk⟩`
    have hSrc_eq : markSet M_src' = (H_sub ⟨m, hmk⟩).insideVerts := by
      rw [hS1_set]; ext v; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hv, heq⟩ => (hLab.2.2.1 v hv ⟨m, hmk⟩).mp heq,
        fun hv => by
          have hvlt : v < n := by
            have := hsubV ⟨m, hmk⟩ ((H_sub ⟨m, hmk⟩).insideVerts_subset hv)
            rw [← hWset] at this; exact hWlen ▸ this.1
          exact ⟨hvlt, (hLab.2.2.1 v hvlt ⟨m, hmk⟩).mpr hv⟩⟩
    have hSub_eq : {v | v < n ∧ subId.getD v 0 = m + 1} = V((H_sub ⟨m, hmk⟩).graph) := by
      ext v; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨hv, heq⟩ => (hLab.2.2.2 v hv ⟨m, hmk⟩).mp heq,
        fun hv => by
          have hvlt : v < n := by
            have := hsubV ⟨m, hmk⟩ hv
            rw [← hWset] at this; exact hWlen ▸ this.1
          exact ⟨hvlt, (hLab.2.2.2 v hvlt ⟨m, hmk⟩).mpr hv⟩⟩
    have hTgt_eq : markSet M_tgt' =
        (W_V \ V((H_sub ⟨m, hmk⟩).graph)) ∪ rawForestOffWall W_V F := by
      rw [hT1_set, hWset, hSub_eq, hMF1_set]
    have hBlk_eq : markSet M_blk' = W_V ∪ rawForestOffWall W_V F := by
      rw [hB1_set, hWset, hMF1_set]
    have hST_disj : Disjoint (markSet M_src') (markSet M_tgt') := by
      rw [hSrc_eq, hTgt_eq, Set.disjoint_left]
      rintro v hv (⟨_, hvNotSub⟩ | ⟨_, _, _, hvNotW⟩)
      · exact hvNotSub ((H_sub ⟨m, hmk⟩).insideVerts_subset hv)
      · exact hvNotW (hsubV ⟨m, hmk⟩ ((H_sub ⟨m, hmk⟩).insideVerts_subset hv))
    have hnn_fit : pWork + (n + n) < 2 ^ w := by wr_omega
    sep_step from (n + n) -- tmp := zeroP(work, n + n)
    clear hzeroBlk
    sep_step from (n, pathBuf) -- tmp := zeroP(pathBuf, n)
    have hGn_adj : Assn.adj o b n (incNbrList G_off) = Assn.adj o b G_off.n (incNbrList G_off) := by
      rw [hGn]
    sep_step from (G_off, M_src', M_tgt', M_blk')
      with _ hvs_le hlen0 hlen_ne -- len := escBfsP(...)
    · -- Continuation after `escapeBfs`
      have hlen_ne0 : vs.length ≠ 0 := by
        intro h0
        obtain ⟨ws, hws⟩ := hEsc hmk
        rw [← hSrc_eq, ← hTgt_eq, ← hBlk_eq] at hws
        exact hlen0 h0 ws hws
      have hvs_esc_raw := hlen_ne hlen_ne0
      have hvs_esc : IsEscapePath G_off (H_sub ⟨m, hmk⟩).insideVerts
          ((W_V \ V((H_sub ⟨m, hmk⟩).graph)) ∪ rawForestOffWall W_V F)
          (W_V ∪ rawForestOffWall W_V F) vs := by
        rwa [hSrc_eq, hTgt_eq, hBlk_eq] at hvs_esc_raw
      have hvs2 : 2 ≤ vs.length := hvs_esc.1
      have hvs_lt : ∀ v ∈ vs, v < n := fun v hv => hGn ▸ hvs_esc.2.2.1 v hv
      have hPB_len : (padList G_off.n vs).length = n := by rw [length_padList hvs_le, hGn]
      have hPB_vs : ∀ t (ht : t < vs.length), (padList G_off.n vs).getD t 0 = vs[t]'ht :=
        fun t ht => getD_padList ht
      have hF_lt_k : F.length < k := by
        have := hloc.length_le (by wr_omega) hValid; wr_omega
      have hleaves_lt : ∀ j (hj : j < F.length), (F[j]'hj).leaves.length < cap := by
        intro j hj
        have h1 := hloc.leaves_le (by wr_omega) hdisj hValid j hj
        have := hMem.cap_eq; wr_omega
      have hns_room : fMeta.getD 1 0 + 3 ≤ maxSlots := by wr_omega
      have hcase2_int : ∀ (j : ℕ) (hj : j < F.length) (L : List ℕ) (pos : ℕ) (hpos : pos < L.length),
          vs.headD 0 ∉ W_V → F[j]'hj = RawSpider.two L → vs.headD 0 = L[pos]'hpos →
          0 < pos ∧ pos + 1 < L.length := by
        intro j hj L pos hpos hy_notW hFj hy_eq
        have hS := hFj ▸ hValid.spiders_valid _ (List.getElem_mem hj)
        rcases hS with ⟨hP, hheadW, hlastW, _⟩
        constructor
        · by_contra h0; have hp0 : pos = 0 := by wr_omega
          subst hp0
          rw [← list_headD_eq_getElem0 (by have := hP.1; wr_omega)] at hy_eq
          exact hy_notW (hy_eq ▸ hheadW)
        · by_contra h1
          have hl : L[pos]'hpos = L.getLastD 0 := by
            rw [list_getLastD_eq_getElem (by have := hP.1; wr_omega)]; congr 1; wr_omega
          rw [hl] at hy_eq; exact hy_notW (hy_eq ▸ hlastW)
      have hdem_safe : ∀ (j : ℕ) (hj : j < F.length) (c : ℕ) (rs : List (List ℕ)) (r : ℕ)
          (hr : r < rs.length), F[j]'hj = RawSpider.many c rs → rs.length = 3 →
          ((swapPop rs r).getD 0 []).length + (((swapPop rs r).getD 1 []).length - 1) ≤ n := by
        intro j hj c rs r hr hFj h3eq
        rw [← hGn]
        exact rawForestValid_dropRay_demote_le hValid hj hFj hr h3eq
      have hcase4_safe : ∀ (j : ℕ) (hj : j < F.length) (c : ℕ) (rs : List (List ℕ)) (r : ℕ)
          (hr : r < rs.length) (pos : ℕ) (hpos : pos < (rs[r]'hr).length),
          vs.headD 0 ∉ W_V → F[j]'hj = RawSpider.many c rs →
          vs.headD 0 = (rs[r]'hr)[pos]'hpos → vs.headD 0 ≠ c →
          ((rs[r]'hr).length - pos) + (vs.length - 1) ≤ n := by
        intro j hj c rs r hr pos hpos hy_notW hFj hy_eq hy_ne
        have hV4 := rawForestCase4_valid hsubV hdisj hmk hValid hloc huncov hvs_esc
          hj hFj hr hpos hy_eq hy_ne hy_notW
        wr_set Lnew := ((rs.getD r []).drop pos).reverse ++ vs.tail
        have hmem_new : RawSpider.two Lnew ∈ rawForestCase4 F j c r pos rs vs := by
          simp [rawForestCase4, Lnew]
        have hPnew := (hV4.spiders_valid _ hmem_new).1
        have hle := nodup_length_le_of_lt hPnew.2.1 (fun v hv => hGn ▸ hPnew.2.2.1 v hv)
        have hgetR : rs.getD r [] = rs[r]'hr := List.getD_eq_getElem _ _ hr
        simp only [Lnew, hgetR, List.length_append, List.length_reverse, List.length_drop,
          List.length_tail] at hle
        exact hle
      sep_step from (n, k, cap, maxSlots, W_V, M_F', padList G_off.n vs, vs, H,
          fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, F)
        with hH1_len hEx1 -- tmp := extendP(...)
      · -- Continuation after `spiderExtend`
        rcases hEx1 with ⟨F1, hMem1, hres1, hpot1⟩
        have hValid1 : RawForestValid G_off W_V H_sub (m + 1) F1 :=
          rawForestValid_of_spiderExtendResult hsubV hdisj hmk hValid hloc huncov hvs_esc hres1
        have hpot1_le : fMeta'.getD 1 0 + totalLeaves F1 ≤ 5 * (m + 1) := by wr_omega
        have hprune_cost : spiderPruneCost n k cap (m + 1) (5 * (m + 1)) ≤
            spiderPruneCost n k cap k (5 * k) :=
          spiderPruneCost_mono (by wr_omega) (by wr_omega)
        sep_step from (⟨n, k, cap, maxSlots, m + 1, G_off, W_V, H_sub, inId, subId, H',
            fMeta', sKind', sCenter', sDeg', sSlot', leafCnt', leafTbl', rayLen', rayBuf',
            F1, 5 * (m + 1)⟩ : PruneArg)
          with hH2_len hEx2 -- tmp := pruneP(...)
        sep_run
        have hpb : (spiderPruneCost n k cap (m + 1) (5 * (m + 1)) : ℤ) ≤
            (spiderPruneCost n k cap k (5 * k) : ℤ) := by exact_mod_cast hprune_cost
        have htot : (spiderProcessOneStepCost n G_off.m k cap : ℤ) =
            (spiderIsCoveredCost k cap : ℤ) + (spiderRebuildMFCost n k cap : ℤ) +
            (spiderPrepareMasksCost n : ℤ) + (40 * (n + n) + 35 : ℕ) + (40 * n + 35 : ℕ) +
            (escapeBfsCost n G_off.m : ℤ) + (spiderExtendCost n k cap : ℤ) +
            (spiderPruneCost n k cap k (5 * k) : ℤ) + 350 := by
          unfold spiderProcessOneStepCost; push_cast; ring
        rw [htot, hGn]
        wr_linarith

/-! ## 6. `spiderFindApex`: Full Spider-Forest Apex Finder (`[RS95, (9.4), (9.6)]`) -/

/-- Run `k` steps of the `[RS95, (9.4)]` spider-forest construction starting from the empty forest,
then scan for a high-degree spider center or shared leaf (`≥ l`) and return it. -/
wram_def spiderFindApex (stepP findHighDegP : ℕ)
    (o, b, n, k, cap, l, inId, subId, mW, mF, mSrc, mTgt, mBlk, work, pathBuf, hitBuf,
     fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf) {
  mem[fMeta + 0] := 0
  mem[fMeta + 1] := 0
  tmp := 0
  for m in 0 .. k {
    tmp := stepP(o, b, n, cap, inId, subId, mW, mF, mSrc, mTgt, mBlk, work, pathBuf, hitBuf,
      fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf, m)
    tmp := 0
  }
  v := findHighDegP(cap, fMeta, sCenter, leafCnt, leafTbl, l, hitBuf)
  return v
}

def spiderFindApexCost (n mE k cap : ℕ) : ℕ :=
  k * (spiderProcessOneStepCost n mE k cap + 65) + spiderFindHighDegCost k cap + 120

structure SpiderApexArg where
  G : Graph
  hG : G.IsValid
  H_drawn : GM13.DrawnWall ℕ ℕ
  we : List ℕ
  mz : List ℕ
  Z : Set ℕ
  l : ℕ
  mStar : ℕ
  p : ℕ
  cap : ℕ
  maxSlots : ℕ
  H_sub : Fin (GM13.theorem_9_2_boundK l mStar p) → GM13.Wall ℕ ℕ
  inId : List ℕ
  subId : List ℕ
  M_W : List ℕ
  M_F : List ℕ
  M_src : List ℕ
  M_tgt : List ℕ
  M_blk : List ℕ
  pathBuf : List ℕ
  H : List ℕ
  fMeta : List ℕ
  sKind : List ℕ
  sCenter : List ℕ
  sDeg : List ℕ
  sSlot : List ℕ
  leafCnt : List ℕ
  leafTbl : List ℕ
  rayLen : List ℕ
  rayBuf : List ℕ

def spiderFindApexSpec (w : ℕ) : Spec SpiderApexArg where
  pre := fun a args =>
    let k := GM13.theorem_9_2_boundK a.l a.mStar a.p
    let G_off := offWallGraph a.G a.we a.mz
    let G' := GM09.subgraphUnion (a.G.toGMGraph a.hG)
      ((a.G.toGMGraph a.hG).induce (V(a.G.toGMGraph a.hG) \ a.Z)) a.H_drawn.graph
    ⨆ (o : ℕ) (b : ℕ) (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ)
      (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (pWork : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ),
      ⌜args = [o, b, a.G.n, k, a.cap, a.l, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, pWork, pPath, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf] ∧
        a.H_drawn.IsFigure1 ∧ a.H_drawn.graph ≤ a.G.toGMGraph a.hG ∧
        (∀ j < a.G.m, a.we.getD j 0 ≠ 0 ↔ j ∈ E(a.H_drawn.graph)) ∧
        (∀ v < a.G.n, a.mz.getD v 0 ≠ 0 ↔ v ∈ a.Z) ∧
        3 ≤ a.l ∧ a.l < 2 ^ w ∧
        a.cap = k + 2 ∧ 5 * k + 4 ≤ a.maxSlots ∧
        (∀ i : Fin k, (a.H_sub i).IsSubwallOf a.H_drawn.toWall) ∧
        (∀ i₁ i₂ : Fin k, i₁ ≠ i₂ →
          GM13.theorem_9_2_boundR a.l a.mStar a.p ≤
            GM13.wallSubgraphDist a.H_drawn (a.H_sub i₁).graph (a.H_sub i₂).graph) ∧
        (∀ i : Fin k, GM13.IsNonDividingSubwall G' a.H_drawn.toWall (a.H_sub i)) ∧
        SubwallLabels a.G.n k a.H_sub a.inId a.subId ∧
        a.M_W.length = a.G.n ∧ markSet a.M_W = V(a.H_drawn.graph) ∧
        a.M_F.length = a.G.n ∧ a.M_src.length = a.G.n ∧ a.M_tgt.length = a.G.n ∧
        a.M_blk.length = a.G.n ∧ a.pathBuf.length = a.G.n ∧ a.H.length = 4 ∧
        a.fMeta.length = 2 ∧ a.sKind.length = k ∧ a.sCenter.length = k ∧ a.sDeg.length = k ∧
        a.sSlot.length = k * a.cap ∧ a.leafCnt.length = k ∧ a.leafTbl.length = k * a.cap ∧
        a.rayLen.length = a.maxSlots ∧ a.rayBuf.length = a.maxSlots * a.G.n ∧
        SpiderStepPtrsFit w a.G.n (start (incNbrList G_off) a.G.n) k a.cap a.maxSlots
          o b pIn pSub pW pF pSrc pTgt pBlk pWork pPath pHit
          pMeta pKind pCen pDeg pSlot pLCnt pLTbl pRLen pRBuf⌝ *
      Assn.adj o b a.G.n (incNbrList G_off) *
      Assn.list pIn a.inId * Assn.list pSub a.subId *
      Assn.list pW a.M_W * Assn.list pF a.M_F *
      Assn.list pSrc a.M_src * Assn.list pTgt a.M_tgt * Assn.list pBlk a.M_blk *
      Assn.block pWork (a.G.n + a.G.n) * Assn.list pPath a.pathBuf * Assn.list pHit a.H *
      Assn.list pMeta a.fMeta * Assn.list pKind a.sKind * Assn.list pCen a.sCenter *
      Assn.list pDeg a.sDeg * Assn.list pSlot a.sSlot * Assn.list pLCnt a.leafCnt *
      Assn.list pLTbl a.leafTbl * Assn.list pRLen a.rayLen * Assn.list pRBuf a.rayBuf
  post := fun a args v =>
    let k := GM13.theorem_9_2_boundK a.l a.mStar a.p
    let G_off := offWallGraph a.G a.we a.mz
    ⨆ (o : ℕ) (b : ℕ) (pIn : ℕ) (pSub : ℕ) (pW : ℕ) (pF : ℕ)
      (pSrc : ℕ) (pTgt : ℕ) (pBlk : ℕ) (pWork : ℕ) (pPath : ℕ) (pHit : ℕ)
      (pMeta : ℕ) (pKind : ℕ) (pCen : ℕ) (pDeg : ℕ) (pSlot : ℕ)
      (pLCnt : ℕ) (pLTbl : ℕ) (pRLen : ℕ) (pRBuf : ℕ)
      (M_F' : List ℕ) (M_src' : List ℕ) (M_tgt' : List ℕ) (M_blk' : List ℕ)
      (pathBuf' : List ℕ) (H' : List ℕ)
      (fMeta' : List ℕ) (sKind' : List ℕ) (sCenter' : List ℕ) (sDeg' : List ℕ) (sSlot' : List ℕ)
      (leafCnt' : List ℕ) (leafTbl' : List ℕ) (rayLen' : List ℕ) (rayBuf' : List ℕ),
      ⌜args = [o, b, a.G.n, k, a.cap, a.l, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, pWork, pPath, pHit,
          pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf] ∧
        M_F'.length = a.G.n ∧ M_src'.length = a.G.n ∧ M_tgt'.length = a.G.n ∧
        M_blk'.length = a.G.n ∧ pathBuf'.length = a.G.n ∧ H'.length = 4 ∧
        fMeta'.length = 2 ∧ sKind'.length = k ∧ sCenter'.length = k ∧ sDeg'.length = k ∧
        sSlot'.length = k * a.cap ∧ leafCnt'.length = k ∧ leafTbl'.length = k * a.cap ∧
        rayLen'.length = a.maxSlots ∧ rayBuf'.length = a.maxSlots * a.G.n ∧
        (H'.getD 0 0 = 0 ∨ H'.getD 0 0 = 1) ∧
        (H'.getD 0 0 = 1 →
          v < a.G.n ∧ v ∉ a.Z ∧ ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v) ∧
        (¬ GM13.HasGraphModel (GM16.completeGraph a.p) (a.G.toGMGraph a.hG) →
          H'.getD 0 0 = 1 ∧ v < a.G.n ∧ v ∉ a.Z ∧
            ∃ S, GM13.IsLMStarOver (a.G.toGMGraph a.hG) a.H_drawn a.l a.mStar S v)⌝ *
      Assn.adj o b a.G.n (incNbrList G_off) *
      Assn.list pIn a.inId * Assn.list pSub a.subId *
      Assn.list pW a.M_W * Assn.list pF M_F' *
      Assn.list pSrc M_src' * Assn.list pTgt M_tgt' * Assn.list pBlk M_blk' *
      Assn.block pWork (a.G.n + a.G.n) * Assn.list pPath pathBuf' * Assn.list pHit H' *
      Assn.list pMeta fMeta' * Assn.list pKind sKind' * Assn.list pCen sCenter' *
      Assn.list pDeg sDeg' * Assn.list pSlot sSlot' * Assn.list pLCnt leafCnt' *
      Assn.list pLTbl leafTbl' * Assn.list pRLen rayLen' * Assn.list pRBuf rayBuf'

set_option maxHeartbeats 800000 in
theorem spiderFindApex_meets {w : ℕ} {prog : Program} {f stepP findHighDegP : ℕ}
    (hproc : prog.procs[f]? = some (spiderFindApex stepP findHighDegP))
    (hstep : Meets w prog stepP ((spiderProcessOneStepSpec w).withCost fun a _ =>
      spiderProcessOneStepCost a.n a.G_off.m a.k a.cap))
    (hhigh : Meets w prog findHighDegP ((spiderFindHighDegSpec w).withCost fun (_, k, cap, _, _, _, _, _, _, _, _, _, _, _, _, _) _ =>
      spiderFindHighDegCost k cap)) :
    Meets w prog f ((spiderFindApexSpec w).withCost fun a _ =>
      spiderFindApexCost a.G.n (offWallGraph a.G a.we a.mz).m (GM13.theorem_9_2_boundK a.l a.mStar a.p) a.cap) := by
  sep_enter a with hfig hHG hWE hZ hl3 hl_w hcap_eq hms_ge hsub hdist hndiv hLab
    hWlen hWset hFlen hSlen hTlen hBlen hPBl hHlen
    hmlen hKlen hClen hDlen hSlen' hLClen hLTlen hRLlen hRBlen hstepfit
  rcases a with ⟨G, hG, H_drawn, we, mz, Z, l, mStar, p, cap, maxSlots, H_sub,
    inId, subId, M_W, M_F, M_src, M_tgt, M_blk, pathBuf, H,
    fMeta, sKind, sCenter, sDeg, sSlot, leafCnt, leafTbl, rayLen, rayBuf⟩
  dsimp only at *
  let k := GM13.theorem_9_2_boundK l mStar p
  let G_off := offWallGraph G we mz
  have hGoff_val : G_off.IsValid := offWallGraph_isValid hG we mz
  have hGoff_n : G_off.n = G.n := rfl
  have hsubV : ∀ i : Fin k, V((H_sub i).graph) ⊆ V(H_drawn.graph) := fun i =>
    (hsub i).graph_le'.vertexSet_mono
  have hr_pos : 0 < GM13.theorem_9_2_boundR l mStar p := by
    have h1 : 64 ≤ GM13.theorem_9_2_boundR l mStar p :=
      le_trans (by wr_omega) ((le_max_right _ _).trans (le_max_right _ _))
    wr_omega
  have hdisj : Pairwise (fun i₁ i₂ : Fin k => Disjoint V((H_sub i₁).graph) V((H_sub i₂).graph)) :=
    fun i₁ i₂ hne => GM13.disjoint_of_pos_wallSubgraphDist (lt_of_lt_of_le hr_pos (hdist i₁ i₂ hne))
  have hstepfit' := hstepfit
  rcases hstepfit with ⟨hofit, hbfit, hinfit, hsubfit, hwfit, hffit, hsfit, htfit, hblkfit,
    hworkfit, hpbfit, hhfit, hfit⟩
  rcases hfit with ⟨hmfit, hkfit, hcenfit, hdfit, hsfit', hlcfit, hltfit, hrlfit, hrbfit,
    hn_w, hk_w, hcap_w, hms_w, hw1⟩
  sep_step -- mem[fMeta + 0] := 0
  sep_step -- mem[fMeta + 1] := 0
  wr_set fMeta0 := (fMeta.set 0 0).set 1 0
  have hMem0 : SpiderMem G.n k cap maxSlots fMeta0 sKind sCenter sDeg sSlot
      leafCnt leafTbl rayLen rayBuf [] :=
    spiderMem_empty hcap_eq hmlen hKlen hClen hDlen hSlen' hLClen hLTlen hRLlen hRBlen
  have hValid0 : RawForestValid G_off V(H_drawn.graph) H_sub 0 [] :=
    ⟨fun _ h => by simp at h, fun _ _ hi => by simp at hi, fun _ hi => by wr_omega⟩
  have hloc0 : RawForestLocalMin H_sub 0 [] :=
    ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  have hpot0 : fMeta0.getD 1 0 + totalLeaves [] ≤ 5 * 0 := by
    simp only [fMeta0, totalLeaves_nil, Nat.add_zero, Nat.mul_zero]
    rw [getD_set_self (by simp [hmlen])]
  sep_step -- tmp := 0
  sep_for (fun m (g : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) =>
    ⟨[o, b, G.n, k, cap, l, pIn, pSub, pW, pF, pSrc, pTgt, pBlk, pWork, pPath, pHit,
        pMeta, pKind, pCen, pDeg, pSlot, pLCnt, pLTbl, pRLen, pRBuf, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, m, 0],
      m ≤ k ∧
        g.1.length = G.n ∧ g.2.1.length = G.n ∧ g.2.2.1.length = G.n ∧
        g.2.2.2.1.length = G.n ∧ g.2.2.2.2.1.length = G.n ∧ g.2.2.2.2.2.1.length = 4 ∧
        ∃ Fm : List RawSpider,
          SpiderMem G.n k cap maxSlots
            g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.1
            g.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.1
            g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Fm ∧
          RawForestValid G_off V(H_drawn.graph) H_sub m Fm ∧
          RawForestLocalMin H_sub m Fm ∧
          g.2.2.2.2.2.2.1.getD 1 0 + totalLeaves Fm ≤ 5 * m,
      (((k - m) * (spiderProcessOneStepCost G.n G_off.m k cap + 55) +
        spiderFindHighDegCost k cap + 40 : ℕ) : ℤ),
      [Assn.adj o b G.n (incNbrList G_off),
        Assn.list pIn inId, Assn.list pSub subId, Assn.list pW M_W,
        Assn.list pF g.1, Assn.list pSrc g.2.1, Assn.list pTgt g.2.2.1, Assn.list pBlk g.2.2.2.1,
        Assn.block pWork (G.n + G.n), Assn.list pPath g.2.2.2.2.1, Assn.list pHit g.2.2.2.2.2.1,
        Assn.list pMeta g.2.2.2.2.2.2.1, Assn.list pKind g.2.2.2.2.2.2.2.1,
        Assn.list pCen g.2.2.2.2.2.2.2.2.1, Assn.list pDeg g.2.2.2.2.2.2.2.2.2.1,
        Assn.list pSlot g.2.2.2.2.2.2.2.2.2.2.1, Assn.list pLCnt g.2.2.2.2.2.2.2.2.2.2.2.1,
        Assn.list pLTbl g.2.2.2.2.2.2.2.2.2.2.2.2.1, Assn.list pRLen g.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Assn.list pRBuf g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩)
    with ⟨M_Fm, M_srcm, M_tgtm, M_blkm, pathBufm, Hm, fMetam, sKindm, sCenterm, sDegm,
      sSlotm, leafCntm, leafTblm, rayLenm, rayBufm, tmp_m⟩
  · have hMFm : M_Fm.length = G.n := hinv_1
    have hSrcm : M_srcm.length = G.n := hinv_2
    have hTgtm : M_tgtm.length = G.n := hinv_3
    have hBlkm : M_blkm.length = G.n := hinv_4
    have hPBm : pathBufm.length = G.n := hinv_5
    have hHm : Hm.length = 4 := hinv_6
    rcases hinv_7 with ⟨Fm, hMemm, hValidm, hlocm, hpotm⟩
    have h1 : (k - m) * (spiderProcessOneStepCost G.n G_off.m k cap + 55) =
        (k - (m + 1)) * (spiderProcessOneStepCost G.n G_off.m k cap + 55) +
          (spiderProcessOneStepCost G.n G_off.m k cap + 55) := by
      rw [show k - m = k - (m + 1) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_step from (⟨G.n, k, cap, maxSlots, m, G_off, V(H_drawn.graph), H_sub,
        inId, subId, M_W, M_Fm, M_srcm, M_tgtm, M_blkm, pathBufm, Hm,
        fMetam, sKindm, sCenterm, sDegm, sSlotm, leafCntm, leafTblm, rayLenm, rayBufm, Fm⟩ : SpiderStepArg)
      with hMF1 hS1 hT1 hB1 hPB1 hH1 hEx1 -- tmp := stepP(...)
    · sep_step -- tmp := 0
    · exact fun hm => rawForest_exists_escape_of_uncovered hG hHG hWE hZ hsubV Fm ⟨m, hm⟩ (hndiv ⟨m, hm⟩)
  · rcases hinv_7 with ⟨Fk, hMemk, hValidk, hlock, hpotk⟩
    sep_step from (G.n, k, cap, maxSlots, fMetam, sKindm, sCenterm, sDegm, sSlotm,
        leafCntm, leafTblm, rayLenm, rayBufm, Fk, l, Hm)
      with hH'len hH'01 hH'miss hH'hit -- v := findHighDegP(...)
    have ⟨hsound_cen, hsound_leaf, hcomp⟩ :=
      rawForest_sound_and_complete hG hfig hHG hWE hZ hl3 hsub hdist hValidk hlock
    have hsound : H'.getD 0 0 = 1 →
        H'.getD 1 0 < G.n ∧ H'.getD 1 0 ∉ Z ∧
          ∃ S, GM13.IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S (H'.getD 1 0) := by
      intro h1
      rcases hH'hit h1 with ⟨j, hj, hlj, heq⟩ | hdeg
      · rw [heq]; exact hsound_cen j hj hlj
      · exact hsound_leaf (H'.getD 1 0) hdeg
    have hcomp' : ¬ GM13.HasGraphModel (GM16.completeGraph p) (G.toGMGraph hG) →
        H'.getD 0 0 = 1 ∧ H'.getD 1 0 < G.n ∧ H'.getD 1 0 ∉ Z ∧
          ∃ S, GM13.IsLMStarOver (G.toGMGraph hG) H_drawn l mStar S (H'.getD 1 0) := by
      intro hnoKp
      have h1 : H'.getD 0 0 = 1 := by
        rcases hH'01 with h0 | h1
        · exfalso
          obtain ⟨hmiss_cen, hmiss_leaf⟩ := hH'miss h0
          rcases hcomp hnoKp with ⟨j, hj, hlj⟩ | ⟨u, hlu⟩
          · have := hmiss_cen j hj; wr_omega
          · have := hmiss_leaf u; unfold leafOccCount at this; wr_omega
        · exact h1
      exact ⟨h1, hsound h1⟩
    sep_run
    · exact hMemk.meta_len
    · exact hMemk.sKind_len
    · exact hMemk.sCenter_len
    · exact hMemk.sDeg_len
    · exact hMemk.sSlot_len
    · exact hMemk.leafCnt_len
    · exact hMemk.leafTbl_len
    · exact hMemk.rayLen_len
    · exact hMemk.rayBuf_len
  · simp only [spiderFindApexCost, Nat.sub_zero]
    have h1 : k * (spiderProcessOneStepCost G.n G_off.m k cap + 55) + k * 9 ≤
        k * (spiderProcessOneStepCost G.n G_off.m k cap + 65) := by
      have : k * (spiderProcessOneStepCost G.n G_off.m k cap + 55) + k * 9 =
          k * (spiderProcessOneStepCost G.n G_off.m k cap + 64) := by ring
      rw [this]; exact Nat.mul_le_mul_left k (by wr_omega)
    dsimp only [k, G_off] at h1 ⊢
    wr_omega
  · exact ⟨[], hMem0, hValid0, hloc0, hpot0⟩

end MinorDecomp.Wall
