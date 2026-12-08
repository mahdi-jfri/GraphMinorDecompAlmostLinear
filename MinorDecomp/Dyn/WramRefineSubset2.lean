module

public import MinorDecomp.Dyn.WramRefineSubset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Bag Remapping Driver and Subset-Tree Expansion Verification (`WramRefineSubset2`)

Verifies the multi-bag remapping driver (`refRemapAllBags`), single-bag subset-tree builder
(`refBuildSubsetSubtree`), and full Lemma 5.5 subset-tree expander (`refExpandAllSubsets`),
together with the `O(B)` bitmask-to-leaf lookup theorem proving that every subset `S ⊆ D_out.bag t`
occurs as the exact bag of leaf `subBase[t] + subsetMaskLeafGo (maskOf S) (D_out.bag t).card`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: `refRemapAllBags` Verification (`O(ms · (B² + 1) + 1)`) -/

section RefRemapAll

private lemma flatSetRow_take_drop_eq {xs row : List ℕ} {cap B t : ℕ}
    (hlen : xs.length = cap * B) (hrow : row.length = B) (ht : t < cap) :
    (flatSetRow xs B t row).take (t * B) = xs.take (t * B) ∧
    (flatSetRow xs B t row).drop ((t + 1) * B) = xs.drop ((t + 1) * B) := by
  have h1 : t * B ≤ xs.length := by rw [hlen]; exact Nat.mul_le_mul_right B (by wr_omega)
  have h2 : (xs.take (t * B)).length = t * B := by rw [List.length_take, Nat.min_eq_left h1]
  have h3 : (xs.take (t * B) ++ row).length = (t + 1) * B := by
    rw [List.length_append, h2, hrow]; ring
  unfold flatSetRow
  constructor
  · rw [List.append_assoc, List.take_append_of_le_length (le_of_eq h2.symm), List.take_of_length_le (le_of_eq h2)]
  · rw [List.drop_append, h3, Nat.sub_self, List.drop_zero, ← h3, List.drop_length, List.nil_append]

/-- Focuses the prefix `S.sort` of row `t` of a flat bag table `bagFlat` (length `cap * B`),
exposing `Assn.list (pBag + t * B) (S.sort)` while framing the zero tail and all other rows. -/
private lemma bag_row_focus_remap {cap B t : ℕ} {bagFlat : List ℕ} {S : Finset ℕ} (pBag : ℕ)
    (ht : t < cap) (hlen : bagFlat.length = cap * B) (hcard : S.card ≤ B)
    (hrow : flatRow bagFlat B t = encodeBagRow B S) :
    ∃ F : Assn,
      (Assn.list pBag bagFlat = flatFrameAtom F * Assn.list (pBag + t * B) (S.sort (· ≤ ·))) ∧
      (∀ ys : List ℕ, ys.length = S.card →
        flatFrameAtom F * Assn.list (pBag + t * B) ys =
          Assn.list pBag (flatSetRow bagFlat B t (ys ++ List.replicate (B - S.card) 0))) := by
  have hfull := assn_flat_split_row pBag hlen ht
  rw [hrow] at hfull
  unfold encodeBagRow at hfull
  rw [Assn.list_append, Finset.length_sort] at hfull
  refine ⟨Assn.list pBag (bagFlat.take (t * B)) *
      Assn.list (pBag + t * B + S.card) (List.replicate (B - S.card) 0) *
      Assn.list (pBag + (t + 1) * B) (bagFlat.drop ((t + 1) * B)), ?_, ?_⟩
  · rw [flatFrameAtom_def, hfull]; ac_rfl
  · intro ys hylen
    have hrow_len : (ys ++ List.replicate (B - S.card) 0).length = B := by simp [hylen]; wr_omega
    have htd := flatSetRow_take_drop_eq hlen hrow_len ht
    have hset := assn_flat_split_row pBag (flatSetRow_length hlen hrow_len ht) ht
    rw [flatRow_flatSetRow_self hlen hrow_len ht, htd.1, htd.2, Assn.list_append, hylen] at hset
    rw [flatFrameAtom_def, hset]; ac_rfl

/-- Pure invariant of `refRemapAllBags`: rows `< t` hold remapped sorted bags `(bagOf r).image f`,
while rows `t .. cap - 1` remain untouched. -/
def RemapAllInv (cap B _ms : ℕ) (bag0 bagCur xToV : List ℕ) (bagOf : ℕ → Finset ℕ) (t : ℕ) : Prop :=
  bagCur.length = cap * B ∧
  (∀ r < t, flatRow bagCur B r = encodeBagRow B ((bagOf r).image fun a => xToV.getD a 0)) ∧
  (∀ r, t ≤ r → r < cap → flatRow bagCur B r = flatRow bag0 B r)

structure RefRemapAllIn where
  ms : ℕ
  cap : ℕ
  B : ℕ
  blList : List ℕ
  bagFlat : List ℕ
  xToV : List ℕ
  bagOf : ℕ → Finset ℕ

def refRemapAllBagsSpec (ws : ℕ) : Spec RefRemapAllIn where
  pre := fun d args =>
    ⨆ (pOutBL : ℕ) (pOutBag : ℕ) (pXToV : ℕ),
      ⌜args = [d.ms, d.B, pOutBL, pOutBag, pXToV] ∧
        d.ms ≤ d.cap ∧ 1 ≤ d.B ∧
        d.blList.length = d.cap ∧ d.bagFlat.length = d.cap * d.B ∧
        d.xToV.Nodup ∧
        (∀ r < d.ms,
          (d.bagOf r).card ≤ d.B ∧
          d.blList.getD r 0 = (d.bagOf r).card ∧
          flatRow d.bagFlat d.B r = encodeBagRow d.B (d.bagOf r) ∧
          (∀ a ∈ d.bagOf r, a < d.xToV.length)) ∧
        d.cap * d.B + d.xToV.length + 64 < 2 ^ ws⌝ *
      Assn.list pOutBL d.blList *
      Assn.list pOutBag d.bagFlat *
      Assn.list pXToV d.xToV
  post := fun d args res =>
    ⨆ (pOutBL : ℕ) (pOutBag : ℕ) (pXToV : ℕ) (bagF : List ℕ),
      ⌜args = [d.ms, d.B, pOutBL, pOutBag, pXToV] ∧ res = 0 ∧
        RemapAllInv d.cap d.B d.ms d.bagFlat bagF d.xToV d.bagOf d.ms⌝ *
      Assn.list pOutBL d.blList *
      Assn.list pOutBag bagF *
      Assn.list pXToV d.xToV

private lemma remap_bag_image_sort {S : Finset ℕ} {xToV ys : List ℕ}
    (hnd_x : xToV.Nodup) (hlt : ∀ a ∈ S, a < xToV.length)
    (hperm : ys.Perm ((S.sort (· ≤ ·)).map fun a => xToV.getD a 0))
    (hpw : ys.Pairwise (· ≤ ·)) :
    ys = (S.image fun a => xToV.getD a 0).sort (· ≤ ·) ∧
    (S.image fun a => xToV.getD a 0).card = S.card := by
  have hnd_s : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hinj : ∀ a ∈ S.sort (· ≤ ·), ∀ b ∈ S.sort (· ≤ ·), xToV.getD a 0 = xToV.getD b 0 → a = b := by
    intro a ha b hb heq
    have ha' : a < xToV.length := hlt a ((Finset.mem_sort _).mp ha)
    have hb' : b < xToV.length := hlt b ((Finset.mem_sort _).mp hb)
    rw [List.getD_eq_getElem _ 0 ha', List.getD_eq_getElem _ 0 hb'] at heq
    exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd_x) (a₁ := ⟨a, ha'⟩) (a₂ := ⟨b, hb'⟩) heq)
  have hnd_map : ((S.sort (· ≤ ·)).map fun a => xToV.getD a 0).Nodup :=
    List.Nodup.map_on hinj hnd_s
  have htoFin : ((S.sort (· ≤ ·)).map fun a => xToV.getD a 0).toFinset = S.image (fun a => xToV.getD a 0) := by
    ext v; simp [Finset.mem_sort]
  have hcard : (S.image fun a => xToV.getD a 0).card = S.card := by
    rw [← htoFin, List.toFinset_card_of_nodup hnd_map, List.length_map, Finset.length_sort]
  have hsort := sorted_perm_eq_finset_sort hnd_map hperm hpw
  rw [htoFin] at hsort
  exact ⟨hsort, hcard⟩

theorem refRemapAllBags_meets {ws : ℕ} {prog : Program} {f remapOneP : ℕ} {Kone : ℕ}
    (hf : prog.procs[f]? = some (refRemapAllBags remapOneP))
    (hone : Meets ws prog remapOneP ((refRemapOneBagSpec ws).withCost fun (bag, _) _ =>
      Kone * (bag.length * bag.length + 1))) :
    Meets ws prog f ((refRemapAllBagsSpec ws).withCost fun d _ =>
      d.ms * (Kone * (d.B * d.B + 1) + 60) + 35) := by
  sep_enter d with hms_cap hB_pos hbllen hbaglen hnd_x hbags hws
  sep_words
  wr_set stepC := Kone * (d.B * d.B + 1) + 60 with hsc_def
  have hinv0 : RemapAllInv d.cap d.B d.ms d.bagFlat d.bagFlat d.xToV d.bagOf 0 :=
    ⟨hbaglen, fun _ hr => by wr_omega, fun _ _ _ => rfl⟩
  sep_step -- t := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    let t := st.1
    let bagCur := st.2.1
    (⟨[d.ms, d.B, pOutBL, pOutBag, pXToV, t, st.2.2.1, st.2.2.2],
      t ≤ d.ms ∧ RemapAllInv d.cap d.B d.ms d.bagFlat bagCur d.xToV d.bagOf t,
      (d.ms - t) * stepC + 12,
      [Assn.list pOutBL d.blList, Assn.list pOutBag bagCur, Assn.list pXToV d.xToV]⟩ : SInv))
    (fun st => d.ms - st.1)
    from (0, d.bagFlat, 0, 0) with ⟨t, bagCur, bl0, r0⟩
  · have ht_lt : t < d.ms := by wr_omega
    have ht_cap : t < d.cap := by wr_omega
    rcases hinv_1 with ⟨hcurlen, hdone, hrem⟩
    obtain ⟨hcard, hblt, hrow0, hmem_x⟩ := hbags t ht_lt
    have hrow_cur : flatRow bagCur d.B t = encodeBagRow d.B (d.bagOf t) := by
      rw [hrem t le_rfl ht_cap]; exact hrow0
    have hcap_pos : 1 ≤ d.cap := by wr_omega
    have hpBag_end : pOutBag + d.cap * d.B ≤ 2 ^ ws := by
      have := ‹d.bagFlat ≠ [] → pOutBag + d.bagFlat.length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos hcap_pos hB_pos))
      rwa [hbaglen] at this
    have htB_lt : t * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right ht_cap hB_pos
    have hstep_split : ((d.ms : ℤ) - (t : ℤ)) * (stepC : ℤ) =
        ((d.ms : ℤ) - ((t + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    sep_step -- bl := mem[pOutBL + t]
    have hbl_eq : bl = (d.bagOf t).card := by
      rw [hbl, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblt
    subst hbl_eq
    obtain ⟨Fbag, hFbag, hFrebuild⟩ := bag_row_focus_remap pOutBag ht_cap hcurlen hcard hrow_cur
    sep_apply hFbag
    have hsort_len : ((d.bagOf t).sort (· ≤ ·)).length = (d.bagOf t).card := Finset.length_sort _
    have hmem_sort : ∀ a ∈ (d.bagOf t).sort (· ≤ ·), a < d.xToV.length := fun a ha =>
      hmem_x a ((Finset.mem_sort _).mp ha)
    have hws_one : ((d.bagOf t).sort (· ≤ ·)).length + d.xToV.length + 32 < 2 ^ ws := by
      have : d.B ≤ d.cap * d.B := Nat.le_mul_of_pos_left _ hcap_pos
      wr_omega
    sep_step from ((d.bagOf t).sort (· ≤ ·), d.xToV) -- _r := remapOneP(...)
    obtain ⟨hys_sort, himg_card⟩ := remap_bag_image_sort hnd_x hmem_x ‹ys.Perm _› ‹ys.Pairwise _›
    have hys_len : ys.length = (d.bagOf t).card := by
      rw [‹ys.Perm _›.length_eq, List.length_map, hsort_len]
    sep_apply (hFrebuild ys hys_len)
    wr_set newRow := ys ++ List.replicate (d.B - (d.bagOf t).card) 0
    have hnewRow_eq : newRow = encodeBagRow d.B ((d.bagOf t).image fun a => d.xToV.getD a 0) := by
      dsimp only [newRow]; unfold encodeBagRow; rw [hys_sort, himg_card]
    have hnewRow_len : newRow.length = d.B := by simp [newRow, hys_len]; wr_omega
    have hinv' : RemapAllInv d.cap d.B d.ms d.bagFlat (flatSetRow bagCur d.B t newRow) d.xToV d.bagOf (t + 1) := by
      refine ⟨flatSetRow_length hcurlen hnewRow_len ht_cap, fun r hr => ?_, fun r hr1 hr2 => ?_⟩
      · by_cases hrt : r = t
        · subst hrt; rw [flatRow_flatSetRow_self hcurlen hnewRow_len ht_cap, hnewRow_eq]
        · rw [flatRow_flatSetRow_ne hcurlen hnewRow_len ht_cap (by wr_omega) hrt]
          exact hdone r (by wr_omega)
      · rw [flatRow_flatSetRow_ne hcurlen hnewRow_len ht_cap hr2 (by wr_omega)]
        exact hrem r (by wr_omega) hr2
    have hcost_le : Kone * (((d.bagOf t).sort (· ≤ ·)).length * ((d.bagOf t).sort (· ≤ ·)).length + 1) ≤
        Kone * (d.B * d.B + 1) := by
      rw [hsort_len]
      exact Nat.mul_le_mul_left Kone (by have := Nat.mul_le_mul hcard hcard; wr_omega)
    sep_step -- t := t + 1
  · have hteq : t = d.ms := by wr_omega
    subst hteq
    sep_step -- return 0

end RefRemapAll

/-! ## Section 2: `refBuildSubsetSubtree` Verification (`O(2^(bl+1) · (bl + 1) + 1)`) -/

section RefBuildSubtree

/-- Pure subset-tree invariant after filling local nodes `0 .. j - 1` at `base .. base + j - 1`. -/
def BuildSubsetInv (hostPar bl B capX base : ℕ) (srcBag : List ℕ)
    (par0 left0 right0 bl0 bag0 : List ℕ)
    (parCur leftCur rightCur blCur bagCur masksCur depCur : List ℕ) (j : ℕ) : Prop :=
  let sz := 2 ^ (bl + 1) - 1
  parCur.length = capX ∧ leftCur.length = capX ∧ rightCur.length = capX ∧
  blCur.length = capX ∧ bagCur.length = capX * B ∧
  masksCur.length = j ∧ depCur.length = j ∧
  (∀ r < j, masksCur.getD r 0 = subsetNodeMask bl r ∧ depCur.getD r 0 = Nat.log 2 (r + 1)) ∧
  (∀ r < j,
    let u := base + r
    let m := subsetNodeMask bl r
    let sb := maskSubList srcBag m
    parCur.getD u capX = (if r = 0 then hostPar else base + (r - 1) / 2) ∧
    leftCur.getD u capX = (if 2 * r + 1 < sz then base + (2 * r + 1) else capX) ∧
    rightCur.getD u capX = (if 2 * r + 1 < sz then base + (2 * r + 2) else capX) ∧
    blCur.getD u 0 = sb.length ∧
    (flatRow bagCur B u).take sb.length = sb) ∧
  (∀ u < capX, (u < base ∨ base + j ≤ u) →
    parCur.getD u capX = par0.getD u capX ∧
    leftCur.getD u capX = left0.getD u capX ∧
    rightCur.getD u capX = right0.getD u capX ∧
    blCur.getD u 0 = bl0.getD u 0 ∧
    flatRow bagCur B u = flatRow bag0 B u)

structure RefBuildSubsetIn where
  hostPar : ℕ
  srcBag : List ℕ
  B : ℕ
  capX : ℕ
  base : ℕ
  par0 : List ℕ
  left0 : List ℕ
  right0 : List ℕ
  bl0 : List ℕ
  bag0 : List ℕ

def refBuildSubsetSubtreeSpec (ws : ℕ) : Spec RefBuildSubsetIn where
  pre := fun d args =>
    ⨆ (pSrcBag : ℕ) (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBL : ℕ) (pBag : ℕ)
      (pMasks : ℕ) (pSubDep : ℕ),
      let bl := d.srcBag.length
      let sz := 2 ^ (bl + 1) - 1
      ⌜args = [d.hostPar, pSrcBag, bl, d.B, d.capX, pPar, pLeft, pRight, pBL, pBag,
          pMasks, pSubDep, d.base] ∧
        bl ≤ d.B ∧ 1 ≤ d.B ∧
        d.hostPar ≤ d.capX ∧ d.base + sz ≤ d.capX ∧
        d.par0.length = d.capX ∧ d.left0.length = d.capX ∧ d.right0.length = d.capX ∧
        d.bl0.length = d.capX ∧ d.bag0.length = d.capX * d.B ∧
        d.capX * d.B + 2 ^ (bl + 1) + 2 * d.B + 64 < 2 ^ ws ∧
        pMasks + sz ≤ 2 ^ ws ∧ pSubDep + sz ≤ 2 ^ ws⌝ *
      Assn.list pSrcBag d.srcBag *
      Assn.list pPar d.par0 *
      Assn.list pLeft d.left0 *
      Assn.list pRight d.right0 *
      Assn.list pBL d.bl0 *
      Assn.list pBag d.bag0 *
      Assn.block pMasks sz *
      Assn.block pSubDep sz
  post := fun d args nxt =>
    ⨆ (pSrcBag : ℕ) (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBL : ℕ) (pBag : ℕ)
      (pMasks : ℕ) (pSubDep : ℕ)
      (parF : List ℕ) (leftF : List ℕ) (rightF : List ℕ) (blF : List ℕ) (bagF : List ℕ),
      let bl := d.srcBag.length
      let sz := 2 ^ (bl + 1) - 1
      ⌜args = [d.hostPar, pSrcBag, bl, d.B, d.capX, pPar, pLeft, pRight, pBL, pBag,
          pMasks, pSubDep, d.base] ∧
        nxt = d.base + sz ∧
        ∃ masksF depF, BuildSubsetInv d.hostPar bl d.B d.capX d.base d.srcBag
          d.par0 d.left0 d.right0 d.bl0 d.bag0
          parF leftF rightF blF bagF masksF depF sz⌝ *
      Assn.list pSrcBag d.srcBag *
      Assn.list pPar parF *
      Assn.list pLeft leftF *
      Assn.list pRight rightF *
      Assn.list pBL blF *
      Assn.list pBag bagF *
      Assn.block pMasks sz *
      Assn.block pSubDep sz

private lemma block_pop_one_sub (p k : ℕ) (h : 0 < k) :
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
  · rw [iSup_le_iff]; intro v
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [v])

private lemma subsetNodeMask_lt_two_pow_sub (bl : ℕ) :
    ∀ j < 2 ^ (bl + 1) - 1, subsetNodeMask bl j < 2 ^ bl := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hjlt
    by_cases h0 : j = 0
    · subst h0; rw [subsetNodeMask_zero, Nat.one_shiftLeft]
      exact Nat.sub_lt (Nat.two_pow_pos bl) Nat.one_pos
    · wr_set p := (j - 1) / 2
      have hp_lt : p < 2 ^ (bl + 1) - 1 := by wr_omega
      have hpm := ih p (by wr_omega) hp_lt
      by_cases hodd : j % 2 = 1
      · have hj : j = 2 * p + 1 := by wr_omega
        conv_lhs => rw [hj]
        rw [(subsetNodeMask_even_odd bl p).1]; exact hpm
      · have hj : j = 2 * p + 2 := by wr_omega
        conv_lhs => rw [hj]
        rw [(subsetNodeMask_even_odd bl p).2, Nat.one_shiftLeft]
        have hp1_lt : p + 1 < 2 ^ bl := by
          have : 2 * (p + 1) ≤ 2 ^ (bl + 1) - 1 := by wr_omega
          rw [Nat.pow_succ] at this; wr_omega
        have hlog_lt : Nat.log 2 (p + 1) < bl :=
          (Nat.log_lt_iff_lt_pow (by decide) (by wr_omega)).mpr hp1_lt
        have hpow_lt : 2 ^ Nat.log 2 (p + 1) < 2 ^ bl := Nat.pow_lt_pow_right (by decide) hlog_lt
        exact Nat.xor_lt_two_pow hpm hpow_lt

private lemma flatRow_focus_block_sub {capX B u : ℕ} {bagCur : List ℕ} (pBag : ℕ)
    (hu : u < capX) (hlen : bagCur.length = capX * B) :
    ∃ F : Assn,
      (Assn.list pBag bagCur ≤ flatFrameAtom F * Assn.block (pBag + u * B) B) ∧
      (∀ ys : List ℕ, ys.length ≤ B →
        flatFrameAtom F * Assn.list (pBag + u * B) ys * Assn.block (pBag + u * B + ys.length) (B - ys.length) ≤
          ⨆ tail : List ℕ, ⌜tail.length = B - ys.length⌝ *
            Assn.list pBag (flatSetRow bagCur B u (ys ++ tail))) := by
  have hfull := assn_flat_split_row pBag hlen hu
  wr_set F := Assn.list pBag (bagCur.take (u * B)) * Assn.list (pBag + (u + 1) * B) (bagCur.drop ((u + 1) * B))
  refine ⟨F, ?_, ?_⟩
  · rw [hfull, flatFrameAtom_def]
    have h1 := Assn.list_le_block (a := pBag + u * B) (flatRow_length hlen hu)
    refine le_trans (le_of_eq (by dsimp only [F]; ac_rfl)) (Assn.mul_le_mul_of_le le_rfl h1)
  · intro ys hyl
    change flatFrameAtom F * Assn.list (pBag + u * B) ys *
        (⨆ tail : List ℕ, ⌜tail.length = B - ys.length⌝ * Assn.list (pBag + u * B + ys.length) tail) ≤ _
    rw [Assn.mul_iSup]
    refine iSup_le fun tail => ?_
    refine le_trans ?_ (le_iSup _ tail)
    by_cases ht : tail.length = B - ys.length
    · simp only [ht, Assn.pure_true, one_mul]
      have hrow_len : (ys ++ tail).length = B := by simp [ht]; wr_omega
      have htd := flatSetRow_take_drop_eq hlen hrow_len hu
      have hset := assn_flat_split_row pBag (flatSetRow_length hlen hrow_len hu) hu
      rw [flatRow_flatSetRow_self hlen hrow_len hu, htd.1, htd.2, Assn.list_append] at hset
      exact le_of_eq (by rw [flatFrameAtom_def, hset]; dsimp only [F]; ac_rfl)
    · simp only [ht, Assn.pure_false_mul, Assn.mul_bot]; exact bot_le

private lemma buildSubsetInv_step {hostPar bl B capX base j parVal leftVal rightVal : ℕ}
    {srcBag par0 left0 right0 bl0 bag0 parCur leftCur rightCur blCur bagCur masksCur depCur tail : List ℕ}
    (hinv : BuildSubsetInv hostPar bl B capX base srcBag par0 left0 right0 bl0 bag0
      parCur leftCur rightCur blCur bagCur masksCur depCur j)
    (hj_lt : j < 2 ^ (bl + 1) - 1) (hbase_end : base + (2 ^ (bl + 1) - 1) ≤ capX)
    (hbl_le : srcBag.length ≤ B)
    (htail : tail.length = B - (maskSubList srcBag (subsetNodeMask bl j)).length)
    (hpar : parVal = if j = 0 then hostPar else base + (j - 1) / 2)
    (hleft : leftVal = if 2 * j + 1 < 2 ^ (bl + 1) - 1 then base + (2 * j + 1) else capX)
    (hright : rightVal = if 2 * j + 1 < 2 ^ (bl + 1) - 1 then base + (2 * j + 2) else capX) :
    let sb := maskSubList srcBag (subsetNodeMask bl j)
    BuildSubsetInv hostPar bl B capX base srcBag par0 left0 right0 bl0 bag0
      (parCur.set (base + j) parVal) (leftCur.set (base + j) leftVal) (rightCur.set (base + j) rightVal)
      (blCur.set (base + j) sb.length) (flatSetRow bagCur B (base + j) (sb ++ tail))
      (masksCur ++ [subsetNodeMask bl j]) (depCur ++ [Nat.log 2 (j + 1)]) (j + 1) := by
  intro sb
  rcases hinv with ⟨hpC, hlC, hrC, hblC, hbagC, hmC, hdC, hmd_prev, hnode_prev, hpres_prev⟩
  have hu_lt : base + j < capX := by wr_omega
  have hsb_le : sb.length ≤ B := le_trans (maskSubList_len_le _ _) hbl_le
  have hrow_len : (sb ++ tail).length = B := by
    dsimp only [sb] at hsb_le ⊢
    rw [List.length_append, htail]; wr_omega
  refine ⟨by rw [List.length_set, hpC], by rw [List.length_set, hlC], by rw [List.length_set, hrC],
    by rw [List.length_set, hblC], flatSetRow_length hbagC hrow_len hu_lt,
    by simp [hmC], by simp [hdC], ?_, ?_, ?_⟩
  · intro r hr
    by_cases hrj : r = j
    · subst hrj
      constructor
      · rw [List.getD_eq_getElem _ 0 (by simp [hmC]), List.getElem_append_right (by wr_omega)]
        simp [hmC]
      · rw [List.getD_eq_getElem _ 0 (by simp [hdC]), List.getElem_append_right (by wr_omega)]
        simp [hdC]
    · have hr' : r < j := by wr_omega
      constructor
      · rw [List.getD_eq_getElem _ 0 (by simp [hmC]; wr_omega), List.getElem_append_left (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
        exact (hmd_prev r hr').1
      · rw [List.getD_eq_getElem _ 0 (by simp [hdC]; wr_omega), List.getElem_append_left (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
        exact (hmd_prev r hr').2
  · intro r hr
    by_cases hrj : r = j
    · subst hrj
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hpC]; exact hu_lt),
            List.getElem_set_self, hpar]
      · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hlC]; exact hu_lt),
            List.getElem_set_self, hleft]
      · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hrC]; exact hu_lt),
            List.getElem_set_self, hright]
      · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, hblC]; exact hu_lt),
            List.getElem_set_self]
      · rw [flatRow_flatSetRow_self hbagC hrow_len hu_lt, List.take_left]
    · have hr' : r < j := by wr_omega
      have hne : base + j ≠ base + r := by wr_omega
      have hur : base + r < capX := by wr_omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := hnode_prev r hr'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hpC]; exact hur),
            List.getElem_set_ne hne, ← List.getD_eq_getElem _ capX (by wr_omega)]; exact h1
      · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hlC]; exact hur),
            List.getElem_set_ne hne, ← List.getD_eq_getElem _ capX (by wr_omega)]; exact h2
      · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hrC]; exact hur),
            List.getElem_set_ne hne, ← List.getD_eq_getElem _ capX (by wr_omega)]; exact h3
      · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, hblC]; exact hur),
            List.getElem_set_ne hne, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact h4
      · rw [flatRow_flatSetRow_ne hbagC hrow_len hu_lt hur (Ne.symm hne)]; exact h5
  · intro u hu hrange
    have hne : base + j ≠ u := by wr_omega
    obtain ⟨h1, h2, h3, h4, h5⟩ := hpres_prev u hu (by wr_omega)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hpC]; exact hu),
          List.getElem_set_ne hne, ← List.getD_eq_getElem _ capX (by wr_omega)]; exact h1
    · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hlC]; exact hu),
          List.getElem_set_ne hne, ← List.getD_eq_getElem _ capX (by wr_omega)]; exact h2
    · rw [List.getD_eq_getElem _ capX (by rw [List.length_set, hrC]; exact hu),
          List.getElem_set_ne hne, ← List.getD_eq_getElem _ capX (by wr_omega)]; exact h3
    · rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, hblC]; exact hu),
          List.getElem_set_ne hne, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact h4
    · rw [flatRow_flatSetRow_ne hbagC hrow_len hu_lt hu (Ne.symm hne)]; exact h5

structure RefMaskDepIn where
  hostPar : ℕ
  bl : ℕ
  base : ℕ
  sz : ℕ
  j : ℕ
  masks : List ℕ
  dep : List ℕ

def refBuildSubsetMaskDepSpec (ws : ℕ) : Spec RefMaskDepIn where
  pre := fun d args =>
    ⨆ (pMasks : ℕ) (pSubDep : ℕ),
      ⌜args = [d.hostPar, d.bl, pMasks, pSubDep, d.base, d.j] ∧
        d.sz = 2 ^ (d.bl + 1) - 1 ∧ d.j < d.sz ∧
        d.masks.length = d.j ∧ d.dep.length = d.j ∧
        (∀ r < d.j, d.masks.getD r 0 = subsetNodeMask d.bl r ∧ d.dep.getD r 0 = Nat.log 2 (r + 1)) ∧
        d.hostPar < 2 ^ ws ∧ d.base + d.sz < 2 ^ ws ∧
        pMasks + d.sz ≤ 2 ^ ws ∧ pSubDep + d.sz ≤ 2 ^ ws ∧
        2 ^ (d.bl + 1) + 64 < 2 ^ ws⌝ *
      Assn.list pMasks d.masks * Assn.block (pMasks + d.j) (d.sz - d.j) *
      Assn.list pSubDep d.dep * Assn.block (pSubDep + d.j) (d.sz - d.j)
  post := fun d args parOut =>
    ⨆ (pMasks : ℕ) (pSubDep : ℕ),
      ⌜args = [d.hostPar, d.bl, pMasks, pSubDep, d.base, d.j] ∧
        parOut = (if d.j = 0 then d.hostPar else d.base + (d.j - 1) / 2)⌝ *
      Assn.list pMasks (d.masks ++ [subsetNodeMask d.bl d.j]) *
      Assn.block (pMasks + (d.j + 1)) (d.sz - (d.j + 1)) *
      Assn.list pSubDep (d.dep ++ [Nat.log 2 (d.j + 1)]) *
      Assn.block (pSubDep + (d.j + 1)) (d.sz - (d.j + 1))

theorem refBuildSubsetMaskDep_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hf : prog.procs[f]? = some refBuildSubsetMaskDep) :
    Meets ws prog f ((refBuildSubsetMaskDepSpec ws).withCost fun _ _ => 80) := by
  sep_enter d with hsz hj_lt hmC hdC hmd_prev hhost_ws hbase_ws hpM_end hpD_end hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpow_pos : 1 ≤ 2 ^ d.bl := Nat.two_pow_pos d.bl
  have hpow1_eq : 2 ^ (d.bl + 1) = 2 * 2 ^ d.bl := by rw [Nat.pow_succ]; ring
  have hsh_bl : 1 <<< d.bl = 2 ^ d.bl := Nat.one_shiftLeft d.bl
  have hmask_j_lt : subsetNodeMask d.bl d.j < 2 ^ d.bl := subsetNodeMask_lt_two_pow_sub d.bl d.j (by wr_omega)
  sep_apply (block_pop_one_sub (pMasks + d.j) (d.sz - d.j) (by wr_omega))
  sep_apply (block_pop_one_sub (pSubDep + d.j) (d.sz - d.j) (by wr_omega))
  have hM_m : Assn.list pMasks d.masks * Assn.list (pMasks + d.j) [subsetNodeMask d.bl d.j] =
      Assn.list pMasks (d.masks ++ [subsetNodeMask d.bl d.j]) := by rw [Assn.list_append, hmC]
  have hD_m : Assn.list pSubDep d.dep * Assn.list (pSubDep + d.j) [Nat.log 2 (d.j + 1)] =
      Assn.list pSubDep (d.dep ++ [Nat.log 2 (d.j + 1)]) := by rw [Assn.list_append, hdC]
  sep_step -- if j == 0
  · sep_step -- flatten
    sep_step -- mask := (1 <<< bl) - 1
    subst mask; rw [hsh_bl]
    have hm0_eq : 2 ^ d.bl - 1 = subsetNodeMask d.bl d.j := by rw [hcond, subsetNodeMask_zero, hsh_bl]
    rw [hm0_eq]
    sep_step -- flatten
    sep_step -- dep := 0
    have hd0_eq : (0 : ℕ) = Nat.log 2 (d.j + 1) := by simp [hcond]
    sep_step -- par := hostPar
    sep_step -- mem[pMasks + j] := mask
    sep_step -- mem[pSubDep + j] := dep
    have hD_m0 : Assn.list pSubDep d.dep * Assn.list (pSubDep + d.j) [0] =
        Assn.list pSubDep (d.dep ++ [Nat.log 2 (d.j + 1)]) := by rw [hd0_eq]; exact hD_m
    sep_apply hM_m; sep_apply hD_m0
    sep_step -- return par
    simp [hcond]
  · wr_set pj := (d.j - 1) / 2
    have hpj_lt : pj < d.j := by wr_omega
    have hlog_step : Nat.log 2 (pj + 1) + 1 = Nat.log 2 (d.j + 1) := by
      have hdiv : (d.j + 1) / 2 = pj + 1 := by wr_omega
      rw [Nat.log_of_one_lt_of_le (by decide) (by wr_omega : 2 ≤ d.j + 1), hdiv]
    have hpdep_eq : d.dep[pj]'(by wr_omega) = Nat.log 2 (pj + 1) := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact (hmd_prev pj hpj_lt).2
    have hpmask_eq : d.masks[pj]'(by wr_omega) = subsetNodeMask d.bl pj := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact (hmd_prev pj hpj_lt).1
    have hlog_lt : Nat.log 2 (pj + 1) + 1 < 2 ^ ws := by
      have h1 : Nat.log 2 (pj + 1) ≤ pj + 1 := Nat.log_le_self 2 (pj + 1)
      wr_omega
    have hbit_pow_lt : 1 <<< Nat.log 2 (pj + 1) < 2 ^ d.bl := by
      rw [Nat.one_shiftLeft]
      have hp1_lt : pj + 1 < 2 ^ d.bl := by
        have : 2 * (pj + 1) ≤ 2 ^ (d.bl + 1) - 1 := by wr_omega
        wr_omega
      exact Nat.pow_lt_pow_right (by decide) ((Nat.log_lt_iff_lt_pow (by decide) (by wr_omega)).mpr hp1_lt)
    sep_step -- flatten
    sep_step -- pj := (j - 1) / 2
    have hpj_eq : pj_1 = pj := hpj_1
    subst pj_1
    sep_step -- flatten
    sep_step -- par := base + pj
    subst par
    sep_step -- flatten
    sep_step -- pdep := mem[pSubDep + pj]
    subst pdep
    rw [hpdep_eq]
    sep_step -- flatten
    sep_step -- dep := pdep + 1
    subst dep; rw [hlog_step]
    sep_step -- flatten
    sep_step -- pmask := mem[pMasks + pj]
    subst pmask
    rw [hpmask_eq]
    sep_step -- if (j &&& 1) == 1
    · have hj_eq : d.j = 2 * pj + 1 := by rw [Nat.and_one_is_mod] at hcond_1; wr_omega
      have hm_eq : subsetNodeMask d.bl pj = subsetNodeMask d.bl d.j := by
        rw [hj_eq]; exact (subsetNodeMask_even_odd d.bl pj).1.symm
      sep_step -- mask := pmask
      rw [hm_eq]
      sep_step -- mem[pMasks + j] := mask
      sep_step -- mem[pSubDep + j] := dep
      sep_apply hM_m; sep_apply hD_m
      sep_step -- return par
    · have hj_eq : d.j = 2 * pj + 2 := by rw [Nat.and_one_is_mod] at hcond_1; wr_omega
      have hm_eq : subsetNodeMask d.bl pj ^^^ (1 <<< Nat.log 2 (pj + 1)) = subsetNodeMask d.bl d.j := by
        rw [hj_eq]; exact (subsetNodeMask_even_odd d.bl pj).2.symm
      sep_step -- mask := pmask ^^^ (1 <<< pdep)
      subst mask; rw [hm_eq]
      sep_step -- mem[pMasks + j] := mask
      sep_step -- mem[pSubDep + j] := dep
      sep_apply hM_m; sep_apply hD_m
      sep_step -- return par
      simp [hcond, pj]

structure RefWriteNodeIn where
  B : ℕ
  capX : ℕ
  base : ℕ
  sz : ℕ
  j : ℕ
  parV : ℕ
  mask : ℕ
  srcBag : List ℕ
  parCur : List ℕ
  leftCur : List ℕ
  rightCur : List ℕ
  blCur : List ℕ
  bagCur : List ℕ

def refBuildSubsetWriteNodeSpec (ws : ℕ) : Spec RefWriteNodeIn where
  pre := fun d args =>
    ⨆ (pSrcBag : ℕ) (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBL : ℕ) (pBag : ℕ),
      ⌜args = [pSrcBag, d.srcBag.length, d.B, d.capX, pPar, pLeft, pRight, pBL, pBag,
          d.base, d.sz, d.j, d.parV, d.mask] ∧
        d.srcBag.length ≤ d.B ∧ 1 ≤ d.B ∧
        d.base + d.sz ≤ d.capX ∧ d.j < d.sz ∧
        d.parCur.length = d.capX ∧ d.leftCur.length = d.capX ∧ d.rightCur.length = d.capX ∧
        d.blCur.length = d.capX ∧ d.bagCur.length = d.capX * d.B ∧
        d.parV < 2 ^ ws ∧ d.mask < 2 ^ ws ∧
        d.capX * d.B + d.sz + 2 * d.B + 64 < 2 ^ ws⌝ *
      Assn.list pSrcBag d.srcBag * Assn.list pPar d.parCur * Assn.list pLeft d.leftCur *
      Assn.list pRight d.rightCur * Assn.list pBL d.blCur * Assn.list pBag d.bagCur
  post := fun d args r =>
    ⨆ (pSrcBag : ℕ) (pPar : ℕ) (pLeft : ℕ) (pRight : ℕ) (pBL : ℕ) (pBag : ℕ) (tail : List ℕ),
      let u := d.base + d.j
      let lj := 2 * d.j + 1
      let lVal := if lj < d.sz then d.base + lj else d.capX
      let rVal := if lj < d.sz then d.base + lj + 1 else d.capX
      let sub := maskSubList d.srcBag d.mask
      ⌜args = [pSrcBag, d.srcBag.length, d.B, d.capX, pPar, pLeft, pRight, pBL, pBag,
          d.base, d.sz, d.j, d.parV, d.mask] ∧ r = 0 ∧
        tail.length = d.B - sub.length⌝ *
      Assn.list pSrcBag d.srcBag * Assn.list pPar (d.parCur.set u d.parV) *
      Assn.list pLeft (d.leftCur.set u lVal) * Assn.list pRight (d.rightCur.set u rVal) *
      Assn.list pBL (d.blCur.set u sub.length) *
      Assn.list pBag (flatSetRow d.bagCur d.B u (sub ++ tail))

theorem refBuildSubsetWriteNode_meets {ws : ℕ} {prog : Program} {f maskBagP : ℕ} {Kmask : ℕ}
    (hf : prog.procs[f]? = some (refBuildSubsetWriteNode maskBagP))
    (hmask : Meets ws prog maskBagP ((refSubsetMaskBagSpec ws).withCost fun (bag, _, _) _ =>
      Kmask * (bag.length + 1))) :
    Meets ws prog f ((refBuildSubsetWriteNodeSpec ws).withCost fun d _ =>
      Kmask * (d.srcBag.length + 1) + 70) := by
  sep_enter d with hbl_le hB_pos hbase_end hj_lt hpC hlC hrC hblC hbagC hpar_ws hmask_ws hws
  sep_words
  have hu_lt : d.base + d.j < d.capX := by wr_omega
  have hcap_pos : 1 ≤ d.capX := by wr_omega
  have hsz_le_capB : d.sz ≤ d.capX * d.B := le_trans (by wr_omega) (Nat.le_mul_of_pos_right d.capX hB_pos)
  have h2j_ws : 2 * d.j + 1 < 2 ^ ws := by wr_omega
  have hpBag_end : pBag + d.capX * d.B ≤ 2 ^ ws := by
    have := hwords_6 (List.ne_nil_of_length_pos (by rw [hbagC]; exact Nat.mul_pos hcap_pos hB_pos))
    rwa [hbagC] at this
  have huB_lt : (d.base + d.j) * d.B < d.capX * d.B := Nat.mul_lt_mul_of_pos_right hu_lt hB_pos
  sep_step -- u := base + j
  subst u
  sep_step -- mem[pPar + u] := par
  sep_step -- lj := 2 * j + 1
  subst lj
  sep_step -- if lj < sz
  · sep_step -- flatten
    sep_step -- mem[pLeft + u] := base + lj
    sep_step -- mem[pRight + u] := base + lj + 1
    obtain ⟨Fb, hFb, hFset⟩ := flatRow_focus_block_sub pBag hu_lt hbagC
    sep_apply hFb
    sep_step from (d.srcBag, d.mask, d.B)
    sep_apply (hFset (maskSubList d.srcBag d.mask) (le_trans (maskSubList_len_le _ _) hbl_le))
    sep_step -- mem[pBL + u] := blU
    have hLs : d.leftCur.set (d.base + d.j) (d.base + (2 * d.j + 1)) =
        d.leftCur.set (d.base + d.j) (if 2 * d.j + 1 < d.sz then d.base + (2 * d.j + 1) else d.capX) := by
      simp [show 2 * d.j + 1 < d.sz by wr_omega]
    have hRs : d.rightCur.set (d.base + d.j) (d.base + (2 * d.j + 1) + 1) =
        d.rightCur.set (d.base + d.j) (if 2 * d.j + 1 < d.sz then d.base + (2 * d.j + 1) + 1 else d.capX) := by
      simp [show 2 * d.j + 1 < d.sz by wr_omega]
    rw [hLs, hRs]
    sep_step -- return 0
  · sep_step -- flatten
    sep_step -- mem[pLeft + u] := capX
    sep_step -- mem[pRight + u] := capX
    obtain ⟨Fb, hFb, hFset⟩ := flatRow_focus_block_sub pBag hu_lt hbagC
    sep_apply hFb
    sep_step from (d.srcBag, d.mask, d.B)
    sep_apply (hFset (maskSubList d.srcBag d.mask) (le_trans (maskSubList_len_le _ _) hbl_le))
    sep_step -- mem[pBL + u] := blU
    have hnot : ¬ (2 * d.j + 1 < d.sz) := by wr_omega
    have hLs : d.leftCur.set (d.base + d.j) d.capX =
        d.leftCur.set (d.base + d.j) (if 2 * d.j + 1 < d.sz then d.base + (2 * d.j + 1) else d.capX) := by
      simp [hnot]
    have hRs : d.rightCur.set (d.base + d.j) d.capX =
        d.rightCur.set (d.base + d.j) (if 2 * d.j + 1 < d.sz then d.base + (2 * d.j + 1) + 1 else d.capX) := by
      simp [hnot]
    rw [hLs, hRs]
    sep_step -- return 0

private structure SubtreeLoopSt where
  j : ℕ
  parCur : List ℕ
  leftCur : List ℕ
  rightCur : List ℕ
  blCur : List ℕ
  bagCur : List ℕ
  masksCur : List ℕ
  depCur : List ℕ
  par0 : ℕ
  m0 : ℕ
  r0 : ℕ

private irreducible_def subTreeHeap (pSrcBag pPar pLeft pRight pBL pBag pMasks pSubDep sz j : ℕ)
    (srcBag parCur leftCur rightCur blCur bagCur masksCur depCur : List ℕ) : Assn :=
  Assn.list pSrcBag srcBag * Assn.list pPar parCur * Assn.list pLeft leftCur *
  Assn.list pRight rightCur * Assn.list pBL blCur * Assn.list pBag bagCur *
  Assn.list pMasks masksCur * Assn.block (pMasks + j) (sz - j) *
  Assn.list pSubDep depCur * Assn.block (pSubDep + j) (sz - j)

theorem refBuildSubsetSubtree_meets {ws : ℕ} {prog : Program} {f maskDepP writeNodeP : ℕ} {Kmask : ℕ}
    (hf : prog.procs[f]? = some (refBuildSubsetSubtree maskDepP writeNodeP))
    (hmd : Meets ws prog maskDepP ((refBuildSubsetMaskDepSpec ws).withCost fun _ _ => 80))
    (hwn : Meets ws prog writeNodeP ((refBuildSubsetWriteNodeSpec ws).withCost fun d _ =>
      Kmask * (d.srcBag.length + 1) + 70)) :
    Meets ws prog f ((refBuildSubsetSubtreeSpec ws).withCost fun d _ =>
      (2 ^ (d.srcBag.length + 1) - 1) * (Kmask * (d.srcBag.length + 1) + 190) + 45) := by
  sep_enter d with hbl_le hB_pos hhost_le hbase_end hplen hllen hrlen hbllen hbaglen hws hpM_end hpD_end
  sep_words
  wr_set bl := d.srcBag.length
  wr_set sz := 2 ^ (bl + 1) - 1
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hpow_pos : 1 ≤ 2 ^ bl := Nat.two_pow_pos bl
  have hpow1_eq : 2 ^ (bl + 1) = 2 * 2 ^ bl := by rw [Nat.pow_succ]; ring
  have hsz_pos : 1 ≤ sz := by dsimp only [sz]; wr_omega
  have hsh_sz : 1 <<< (bl + 1) = 2 ^ (bl + 1) := Nat.one_shiftLeft (bl + 1)
  wr_set stepC := Kmask * (bl + 1) + 190 with hsc_def
  sep_apply (show Assn.block pMasks sz =
    Assn.list pMasks ([] : List ℕ) * Assn.block (pMasks + 0) (sz - 0) from by simp)
  sep_apply (show Assn.block pSubDep sz =
    Assn.list pSubDep ([] : List ℕ) * Assn.block (pSubDep + 0) (sz - 0) from by simp)
  sep_apply (subTreeHeap_def pSrcBag pPar pLeft pRight pBL pBag pMasks pSubDep sz 0
    d.srcBag d.par0 d.left0 d.right0 d.bl0 d.bag0 [] []).symm
  have hinv0 : BuildSubsetInv d.hostPar bl d.B d.capX d.base d.srcBag
      d.par0 d.left0 d.right0 d.bl0 d.bag0
      d.par0 d.left0 d.right0 d.bl0 d.bag0 [] [] 0 :=
    ⟨hplen, hllen, hrlen, hbllen, hbaglen, rfl, rfl,
     fun _ hr => by wr_omega, fun _ hr => by wr_omega, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  sep_step -- sz := (1 <<< (bl + 1)) - 1
  have hsz_eq : (1 <<< (bl + 1)) - 1 = sz := by rw [hsh_sz]
  try subst sz_1
  try rw [hsz_eq]
  sep_step -- j := 0
  sep_while (fun st : SubtreeLoopSt =>
    (⟨[d.hostPar, pSrcBag, bl, d.B, d.capX, pPar, pLeft, pRight, pBL, pBag,
        pMasks, pSubDep, d.base, sz, st.j, st.par0, st.m0, st.r0],
      st.j ≤ sz ∧ BuildSubsetInv d.hostPar bl d.B d.capX d.base d.srcBag
        d.par0 d.left0 d.right0 d.bl0 d.bag0
        st.parCur st.leftCur st.rightCur st.blCur st.bagCur st.masksCur st.depCur st.j,
      ((sz : ℤ) - (st.j : ℤ)) * (stepC : ℤ) + 14,
      [subTreeHeap pSrcBag pPar pLeft pRight pBL pBag pMasks pSubDep sz st.j
        d.srcBag st.parCur st.leftCur st.rightCur st.blCur st.bagCur st.masksCur st.depCur]⟩ : SInv))
    (fun st => sz - st.j)
    from (⟨0, d.par0, d.left0, d.right0, d.bl0, d.bag0, [], [], 0, 0, 0⟩ : SubtreeLoopSt)
    with ⟨j, parCur, leftCur, rightCur, blCur, bagCur, masksCur, depCur, par0, m0, r0⟩
  · have hj_lt : j < sz := by wr_omega
    have hinv_full := hinv_1
    rcases hinv_1 with ⟨hpC, hlC, hrC, hblC, hbagC, hmC, hdC, hmd_prev, _, _⟩
    have hstep_split : ((sz : ℤ) - (j : ℤ)) * (stepC : ℤ) =
        ((sz : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by push_cast; ring
    have hmask_j_lt : subsetNodeMask bl j < 2 ^ bl := subsetNodeMask_lt_two_pow_sub bl j hj_lt
    sep_apply (subTreeHeap_def pSrcBag pPar pLeft pRight pBL pBag pMasks pSubDep sz j
      d.srcBag parCur leftCur rightCur blCur bagCur masksCur depCur)
    sep_step from (⟨d.hostPar, bl, d.base, sz, j, masksCur, depCur⟩ : RefMaskDepIn)
    have hmask_get : (masksCur ++ [subsetNodeMask bl j])[j]'(by simp [hmC]) = subsetNodeMask bl j := by
      rw [List.getElem_append_right (by wr_omega)]; simp [hmC]
    sep_step -- mask := mem[pMasks + j]
    subst mask
    rw [hmask_get]
    have hws_wn : d.capX * d.B + sz + 2 * d.B + 64 < 2 ^ ws := by dsimp only [sz]; wr_omega
    sep_step from (⟨d.B, d.capX, d.base, sz, j, par, subsetNodeMask bl j, d.srcBag,
      parCur, leftCur, rightCur, blCur, bagCur⟩ : RefWriteNodeIn)
    have hinv' := buildSubsetInv_step hinv_full hj_lt hbase_end hbl_le ‹tail.length = _›
      ‹par = _› rfl rfl
    have hr_add : d.base + (2 * j + 1) + 1 = d.base + (2 * j + 2) := by wr_omega
    rw [hr_add]
    sep_apply (subTreeHeap_def pSrcBag pPar pLeft pRight pBL pBag pMasks pSubDep sz (j + 1)
      d.srcBag
      (parCur.set (d.base + j) par)
      (leftCur.set (d.base + j) (if 2 * j + 1 < sz then d.base + (2 * j + 1) else d.capX))
      (rightCur.set (d.base + j) (if 2 * j + 1 < sz then d.base + (2 * j + 2) else d.capX))
      (blCur.set (d.base + j) (maskSubList d.srcBag (subsetNodeMask bl j)).length)
      (flatSetRow bagCur d.B (d.base + j) (maskSubList d.srcBag (subsetNodeMask bl j) ++ tail))
      (masksCur ++ [subsetNodeMask bl j])
      (depCur ++ [Nat.log 2 (j + 1)])).symm
    sep_step -- j := j + 1
    refine le_trans ?_ (Assn.mul_le_mul_of_le (le_iSup _ (⟨j + 1,
      parCur.set (d.base + j) par,
      leftCur.set (d.base + j) (if 2 * j + 1 < sz then d.base + (2 * j + 1) else d.capX),
      rightCur.set (d.base + j) (if 2 * j + 1 < sz then d.base + (2 * j + 2) else d.capX),
      blCur.set (d.base + j) (maskSubList d.srcBag (subsetNodeMask bl j)).length,
      flatSetRow bagCur d.B (d.base + j) (maskSubList d.srcBag (subsetNodeMask bl j) ++ tail),
      masksCur ++ [subsetNodeMask bl j],
      depCur ++ [Nat.log 2 (j + 1)],
      par, subsetNodeMask bl j, 0⟩ : SubtreeLoopSt)) le_rfl)
    have hcr : (0 : ℤ) ≤ ((sz : ℤ) - (j : ℤ)) * (stepC : ℤ) + 14 - 4 - 80 - 14 -
        ↑(Kmask * (d.srcBag.length + 1) + 70) - 20 - (((sz : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) := by
      have hsc_z : (stepC : ℤ) = ↑(Kmask * (d.srcBag.length + 1)) + 190 := by dsimp only [stepC, bl]; push_cast; ring
      rw [hstep_split, hsc_z]; push_cast; wr_omega
    have h1 : ($ (((sz : ℤ) - (j : ℤ)) * (stepC : ℤ) + 14 - 4 - 80 - 14 -
          ↑(Kmask * (d.srcBag.length + 1) + 70) - 20) : Assn) ≤
        ($ (((sz : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) : Assn) * Assn.gc := by
      have heq : ((sz : ℤ) - (j : ℤ)) * (stepC : ℤ) + 14 - 4 - 80 - 14 -
            ↑(Kmask * (d.srcBag.length + 1) + 70) - 20 =
          (((sz : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) +
          ((((sz : ℤ) - (j : ℤ)) * (stepC : ℤ) + 14 - 4 - 80 - 14 -
            ↑(Kmask * (d.srcBag.length + 1) + 70) - 20) -
           (((sz : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14)) := by ring
      rw [heq, Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc hcr)
    have hlt_m : sz - (j + 1) < sz - j := by wr_omega
    have hle_j : j + 1 ≤ sz := by wr_omega
    have hinv'' : BuildSubsetInv d.hostPar bl d.B d.capX d.base d.srcBag d.par0 d.left0 d.right0 d.bl0 d.bag0
        (parCur.set (d.base + j) par)
        (leftCur.set (d.base + j) (if 2 * j + 1 < sz then d.base + (2 * j + 1) else d.capX))
        (rightCur.set (d.base + j) (if 2 * j + 1 < sz then d.base + (2 * j + 2) else d.capX))
        (blCur.set (d.base + j) (maskSubList d.srcBag (subsetNodeMask bl j)).length)
        (flatSetRow bagCur d.B (d.base + j) (maskSubList d.srcBag (subsetNodeMask bl j) ++ tail))
        (masksCur ++ [subsetNodeMask bl j]) (depCur ++ [Nat.log 2 (j + 1)]) (j + 1) := hinv'
    simp only [hlt_m, hle_j, hinv'', true_and, and_self, Assn.pure_true, one_mul]
    calc _ ≤ ($ (((sz : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + 14) * Assn.gc) * _ :=
            Assn.mul_le_mul_of_le h1 le_rfl
      _ = _ := by ac_rfl
  · have hjeq : j = sz := by wr_omega
    subst hjeq
    have hinv_ex : ∃ masksF depF, BuildSubsetInv d.hostPar bl d.B d.capX d.base d.srcBag
        d.par0 d.left0 d.right0 d.bl0 d.bag0 parCur leftCur rightCur blCur bagCur masksF depF sz :=
      ⟨masksCur, depCur, hinv_1⟩
    sep_apply (subTreeHeap_def pSrcBag pPar pLeft pRight pBL pBag pMasks pSubDep sz sz
      d.srcBag parCur leftCur rightCur blCur bagCur masksCur depCur)
    sep_apply (Assn.list_le_block (a := pMasks) (n := sz) hinv_1.2.2.2.2.2.1)
    sep_apply (Assn.list_le_block (a := pSubDep) (n := sz) hinv_1.2.2.2.2.2.2.1)
    sep_apply (show Assn.block (pMasks + sz) (sz - sz) = 1 from by simp)
    sep_apply (show Assn.block (pSubDep + sz) (sz - sz) = 1 from by simp)
    sep_step -- return base + sz

end RefBuildSubtree

end MinorDecomp.Dyn

