module

public import MinorDecomp.Dyn.WramLeanShallowInv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Compress Preservation and the Loop Invariant for `rcShallowLoop`

Gives two parts of the pure mathematical bridge for `rcShallowLoop` (`[BH98, Lemma 2.2]`):
* `rcCoreInv_comp_one`: single-step Compress preservation on `RcCoreInv`.
* `RcLoopInv`: the invariant of the rounds of `rcShallowLoop`. It holds at the start
  (`rcLoopInv_init`) and after each round (`rcLoopInv_round`, `WramLeanShallowRound.lean`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section CompOne

private lemma getD_set_eq_c {l : List ℕ} {i d v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne_c {l : List ℕ} {i j d v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

/-- Single-step **Compress** preservation on `RcCoreInv`: given an active cluster `u` with
unique active child `v`, executing `rcApplyCompOneModel` erases `v` from `actSet`, increments
`hLim` ONLY at `u` by `1`, increases `sumLim` by `hLim u + 1`, and preserves `RcCoreInv`! -/
lemma rcCoreInv_comp_one {m capOut B0 sumLim : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {Dbin : RootedTD (Fin m)} (hD : Dbin.IsRootedTD G VG)
    (hW : ∀ x : Fin m, (Dbin.bag x).card ≤ B0)
    {topBL topBag : List ℕ} {actSet : Finset ℕ} {hLim : ℕ → ℕ} {st : RcPassState}
    (hI : RcCoreInv G VG Dbin capOut B0 topBL topBag actSet hLim sumLim st)
    {u v : ℕ} (hu_a : u ∈ actSet) (hv_a : v ∈ actSet)
    (huc : rcUniqueChildVal (st.cLeft.getD u m) (st.cRight.getD u m) m = v)
    (hh_le : hLim v ≤ hLim u) :
    let z := st.nextOut
    let res := rcApplyCompOneModel m capOut B0 (3 * B0) u v z
      st.cPar st.cLeft st.cRight st.outNode topBL st.botBL topBag st.botBag st.out
    let st' : RcPassState :=
      { cPar := res.1, cLeft := res.2.1, cRight := res.2.2.1, outNode := res.2.2.2.1,
        botBL := res.2.2.2.2.1, botBag := res.2.2.2.2.2.1, out := res.2.2.2.2.2.2, nextOut := z + 1 }
    RcCoreInv G VG Dbin capOut B0 topBL topBag (actSet.erase v)
      (fun x => if x = u then hLim u + 1 else hLim x) (sumLim + (hLim u + 1)) st' := by
  intro z res st'
  have hu_lt : u < m := hI.hTree.sub_m u hu_a
  have hv_lt : v < m := hI.hTree.sub_m v hv_a
  have hpar_v : st.cPar.getD v m = u := by
    have h1 := (rcUniqueChildVal_mem hI.hTree hu_a (by rw [huc]; exact hv_lt)).2.1
    rwa [huc] at h1
  have huv : u ≠ v := by intro h; exact hI.hTree.par_ne_self hv_a (hpar_v.trans h)
  have hch_v : (st.cLeft.getD u m = v ∧ st.cRight.getD u m = m) ∨
      (st.cLeft.getD u m = m ∧ st.cRight.getD u m = v) := by
    unfold rcUniqueChildVal at huc
    split_ifs at huc with h1 h2
    · exact Or.inl ⟨huc, h1.2⟩
    · exact Or.inr ⟨h2.1, huc⟩
    · wr_omega
  have hz_lt_cap : z < capOut := by
    have h2 : 2 ≤ actSet.card := Finset.one_lt_card.mpr ⟨u, hu_a, v, hv_a, huv⟩
    have := hI.hnext; have := hI.hcap; wr_omega
  have hcard_er : (actSet.erase v).card + 1 = actSet.card := Finset.card_erase_add_one hv_a
  have hroot_ne_v : Dbin.tree.root.1 ≠ v := by
    intro h; rw [← h, hI.hroot_eq.2] at hpar_v; wr_omega
  have hst_ok := hI.hOk
  rcases hst_ok with ⟨hcp_l, hcl_l, hcr_l, hon_l, hbbl_l, hbbag_l, hop_l, hol_l, hor_l, hobl_l, hobag_l, _, hon_lt, hbot_ok⟩
  obtain ⟨bot, outNs, bt, hcl_all, hdisj_ns, hbi_ns, hsum_bt⟩ := hI.hclusters
  have hU := hcl_all u hu_a
  have hV := hcl_all v hv_a
  rcases hU with ⟨hbotU_cov, hblU, hbagU, hparLU, hparRU, hsubU, hconnU, hverU, hrtU, hallU, hexU, hhU⟩
  rcases hV with ⟨hbotV_cov, hblV, hbagV, hparLV, hparRV, hsubV, hconnV, hverV, hrtV, hallV, hexV, hhV⟩
  have hDpar_v : Dbin.tree.parent ⟨v, hv_lt⟩ = some (bot u) := by
    rcases hch_v with ⟨hl, _⟩ | ⟨_, hr⟩
    · have hlt : st.cLeft.getD u m < m := by rw [hl]; exact hv_lt
      have heq : (⟨v, hv_lt⟩ : Fin m) = ⟨st.cLeft.getD u m, hlt⟩ := Fin.ext hl.symm
      rw [heq]; exact hparLU hlt
    · have hlt : st.cRight.getD u m < m := by rw [hr]; exact hv_lt
      have heq : (⟨v, hv_lt⟩ : Fin m) = ⟨st.cRight.getD u m, hlt⟩ := Fin.ext hr.symm
      rw [heq]; exact hparRU hlt
  wr_set lv := st.cLeft.getD v m
  wr_set rv := st.cRight.getD v m
  -- Exact formulas for `st'.cPar`, `st'.cLeft`, `st'.cRight`!
  have hcPar_eq : ∀ x ∈ actSet.erase v,
      st'.cPar.getD x m = if st.cPar.getD x m = v then u else st.cPar.getD x m := by
    intro x hx
    have hxa := Finset.mem_of_mem_erase hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    have hx_lt : x < m := hI.hTree.sub_m x hxa
    have hpar_iff : st.cPar.getD x m = v ↔ x = lv ∨ x = rv := by
      rw [hI.hTree.par_iff_ch v hv_a x hxa]; constructor <;> rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm; exact Or.inl h.symm; exact Or.inr h.symm]
    dsimp only [st', res, rcApplyCompOneModel]
    by_cases hxr : x = rv
    · subst x
      have hr_lt : rv < m := hx_lt
      rw [if_pos (hpar_iff.mpr (Or.inr rfl)), if_pos hr_lt]
      have hlen1 : (if lv < m then st.cPar.set lv u else st.cPar).length = m := by split_ifs <;> simp [hcp_l]
      exact getD_set_eq_c (by rw [hlen1]; exact hr_lt)
    · have hstep2 : (if rv < m then (if lv < m then st.cPar.set lv u else st.cPar).set rv u
          else if lv < m then st.cPar.set lv u else st.cPar).getD x m =
          (if lv < m then st.cPar.set lv u else st.cPar).getD x m := by
        by_cases hrv : rv < m
        · rw [if_pos hrv]; exact getD_set_ne_c (Ne.symm hxr)
        · rw [if_neg hrv]
      rw [hstep2]
      by_cases hxl : x = lv
      · subst x
        rw [if_pos (hpar_iff.mpr (Or.inl rfl)), if_pos hx_lt]
        exact getD_set_eq_c (by wr_omega)
      · have hne_pv : st.cPar.getD x m ≠ v := fun h => by rcases hpar_iff.mp h with h1 | h2 <;> [exact hxl h1; exact hxr h2]
        by_cases hlv : lv < m
        · rw [if_pos hlv, getD_set_ne_c (Ne.symm hxl), if_neg hne_pv]
        · rw [if_neg hlv, if_neg hne_pv]
  have hcLeft_u : st'.cLeft.getD u m = lv := by
    dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_eq_c (by wr_omega)
  have hcRight_u : st'.cRight.getD u m = rv := by
    dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_eq_c (by wr_omega)
  have hcLeft_ne : ∀ x, x ≠ u → st'.cLeft.getD x m = st.cLeft.getD x m := fun x hx => by
    dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_ne_c (Ne.symm hx)
  have hcRight_ne : ∀ x, x ≠ u → st'.cRight.getD x m = st.cRight.getD x m := fun x hx => by
    dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_ne_c (Ne.symm hx)
  have hcp_len' : st'.cPar.length = m := by
    dsimp only [st', res, rcApplyCompOneModel]; split_ifs <;> simp [hcp_l]
  have hcl_len' : st'.cLeft.length = m := by dsimp only [st', res, rcApplyCompOneModel]; simp [hcl_l]
  have hcr_len' : st'.cRight.length = m := by dsimp only [st', res, rcApplyCompOneModel]; simp [hcr_l]
  -- Build `RcActiveTree m (actSet.erase v) st'.cPar st'.cLeft st'.cRight`
  have hTree' : RcActiveTree m (actSet.erase v) st'.cPar st'.cLeft st'.cRight := by
    have hsub' : ∀ x ∈ actSet.erase v, x < m := fun x hx => hI.hTree.sub_m x (Finset.mem_of_mem_erase hx)
    refine ⟨hcp_len', hcl_len', hcr_len', hsub', ⟨u, Finset.mem_erase.mpr ⟨huv, hu_a⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [st', res, rcApplyCompOneModel]
        by_cases hxr : rv < m ∧ x = rv
        · have hlen1 : (if lv < m then st.cPar.set lv u else st.cPar).length = m := by split_ifs <;> simp [hcp_l]
          rw [if_pos hxr.1, hxr.2, getD_set_eq_c (by rw [hlen1]; exact hxr.1)]; exact le_of_lt hu_lt
        · have h1 : (if rv < m then (if lv < m then st.cPar.set lv u else st.cPar).set rv u
              else if lv < m then st.cPar.set lv u else st.cPar).getD x m =
              (if lv < m then st.cPar.set lv u else st.cPar).getD x m := by
            by_cases hr : rv < m
            · rw [if_pos hr]; exact getD_set_ne_c fun h => hxr ⟨hr, h.symm⟩
            · rw [if_neg hr]
          rw [h1]
          by_cases hl : lv < m
          · rw [if_pos hl]
            by_cases hxl : lv = x
            · subst x; rw [getD_set_eq_c (by wr_omega)]; exact le_of_lt hu_lt
            · rw [getD_set_ne_c hxl]; exact (hI.hTree.bounds x hx).1
          · rw [if_neg hl]; exact (hI.hTree.bounds x hx).1
      · by_cases hxu : x = u
        · subst x; rw [hcLeft_u]; exact (hI.hTree.bounds v hv_lt).2.1
        · rw [hcLeft_ne x hxu]; exact (hI.hTree.bounds x hx).2.1
      · by_cases hxu : x = u
        · subst x; rw [hcRight_u]; exact (hI.hTree.bounds v hv_lt).2.2
        · rw [hcRight_ne x hxu]; exact (hI.hTree.bounds x hx).2.2
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      by_cases hxu : x = u
      · subst x; rw [hcLeft_u] at hlt ⊢; rw [hcRight_u]; exact hI.hTree.distinct_ch v hv_a hlt
      · rw [hcLeft_ne x hxu] at hlt ⊢; rw [hcRight_ne x hxu]; exact hI.hTree.distinct_ch x hxa hlt
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      rw [hcPar_eq x hx] at hlt ⊢
      split_ifs at hlt ⊢ with hpv
      · exact Finset.mem_erase.mpr ⟨huv, hu_a⟩
      · exact Finset.mem_erase.mpr ⟨hpv, hI.hTree.par_mem x hxa hlt⟩
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      by_cases hxu : x = u
      · subst x; rw [hcLeft_u] at hlt ⊢
        have hlva := hI.hTree.left_mem v hv_a hlt
        exact Finset.mem_erase.mpr ⟨fun h => hI.hTree.par_ne_self hv_a ((hI.hTree.par_iff_ch v hv_a v hv_a).mpr (Or.inl h)), hlva⟩
      · rw [hcLeft_ne x hxu] at hlt ⊢
        have hla := hI.hTree.left_mem x hxa hlt
        refine Finset.mem_erase.mpr ⟨?_, hla⟩
        intro heq
        exact hxu (((hI.hTree.par_iff_ch x hxa v hv_a).mpr (Or.inl heq)).symm.trans hpar_v)
    · intro x hx hlt
      have hxa := Finset.mem_of_mem_erase hx
      by_cases hxu : x = u
      · subst x; rw [hcRight_u] at hlt ⊢
        have hrva := hI.hTree.right_mem v hv_a hlt
        exact Finset.mem_erase.mpr ⟨fun h => hI.hTree.par_ne_self hv_a ((hI.hTree.par_iff_ch v hv_a v hv_a).mpr (Or.inr h)), hrva⟩
      · rw [hcRight_ne x hxu] at hlt ⊢
        have hra := hI.hTree.right_mem x hxa hlt
        refine Finset.mem_erase.mpr ⟨?_, hra⟩
        intro heq
        exact hxu (((hI.hTree.par_iff_ch x hxa v hv_a).mpr (Or.inr heq)).symm.trans hpar_v)
    · intro a ha b hb
      have haa := Finset.mem_of_mem_erase ha
      have hba := Finset.mem_of_mem_erase hb
      have hbv : b ≠ v := (Finset.mem_erase.mp hb).1
      rw [hcPar_eq b hb]
      by_cases hau : a = u
      · subst a; rw [hcLeft_u, hcRight_u]
        have hnot_u : st.cPar.getD b m ≠ u := by
          intro hbu
          have hchb := (hI.hTree.par_iff_ch u hu_a b hba).mp hbu
          rcases hch_v with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rcases hchb with h1 | h2
          · exact hbv (h1.symm.trans hl)
          · have := hsub' b hb; wr_omega
          · have := hsub' b hb; wr_omega
          · exact hbv (h2.symm.trans hr)
        rw [← hI.hTree.par_iff_ch v hv_a b hba]
        by_cases hpv : st.cPar.getD b m = v
        · rw [if_pos hpv]; exact ⟨fun _ => hpv, fun _ => rfl⟩
        · rw [if_neg hpv]; exact ⟨fun h => absurd h hnot_u, fun h => absurd h hpv⟩
      · rw [hcLeft_ne a hau, hcRight_ne a hau, ← hI.hTree.par_iff_ch a haa b hba]
        by_cases hpv : st.cPar.getD b m = v
        · rw [if_pos hpv]
          have hva : v ≠ a := (Finset.mem_erase.mp ha).1.symm
          exact ⟨fun h => absurd h.symm hau, fun h => absurd (hpv.symm.trans h) hva⟩
        · rw [if_neg hpv]
    · obtain ⟨r, hr_a, hr_p, hr_r⟩ := hI.hTree.root_unique
      have hr_v : r ≠ v := by intro h; subst h; have := (hr_p r hr_a).mpr rfl; wr_omega
      refine ⟨r, Finset.mem_erase.mpr ⟨hr_v, hr_a⟩, ?_, ?_⟩
      · intro x hx
        rw [hcPar_eq x hx]
        split_ifs with hpv
        · constructor
          · intro h; wr_omega
          · intro hrx; subst x; have := (hr_p r hr_a).mpr rfl; wr_omega
        · exact hr_p x (Finset.mem_of_mem_erase hx)
      · intro x hx
        -- Climb in old tree; every step `y ↦ v ↦ u` takes 1 step in new tree!
        wr_set fOld : Option ℕ → Option ℕ := fun o => o.bind fun y => if st.cPar.getD y m < m then some (st.cPar.getD y m) else none
        wr_set fNew : Option ℕ → Option ℕ := fun o => o.bind fun y => if st'.cPar.getD y m < m then some (st'.cPar.getD y m) else none
        have hreach : ∀ k (y : ℕ), y ∈ actSet.erase v → fOld^[k] (some y) = some r →
            ∃ d, fNew^[d] (some y) = some r := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro y hy hfk
            cases k with
            | zero =>
              dsimp only [Function.iterate_zero, id_eq] at hfk
              exact ⟨0, hfk⟩
            | succ k1 =>
              rw [Function.iterate_succ_apply] at hfk
              have hya := Finset.mem_of_mem_erase hy
              by_cases hpy_lt : st.cPar.getD y m < m
              · have hstep : fOld (some y) = some (st.cPar.getD y m) := by
                  dsimp only [fOld]; rw [Option.bind_some, if_pos hpy_lt]
                rw [hstep] at hfk
                by_cases hpy_v : st.cPar.getD y m = v
                · cases k1 with
                  | zero =>
                    dsimp only [Function.iterate_zero, id_eq] at hfk
                    exact absurd (Option.some.inj hfk).symm (hpy_v ▸ hr_v)
                  | succ k2 =>
                    rw [Function.iterate_succ_apply] at hfk
                    have hstep2 : fOld (some (st.cPar.getD y m)) = some u := by
                      dsimp only [fOld]; rw [Option.bind_some, hpy_v, hpar_v, if_pos hu_lt]
                    rw [hstep2] at hfk
                    obtain ⟨d, hd⟩ := ih k2 (by wr_omega) u (Finset.mem_erase.mpr ⟨huv, hu_a⟩) hfk
                    refine ⟨d + 1, ?_⟩
                    rw [Function.iterate_succ_apply]
                    have hnew : fNew (some y) = some u := by
                      dsimp only [fNew]; rw [Option.bind_some, hcPar_eq y hy, if_pos hpy_v, if_pos hu_lt]
                    rw [hnew]; exact hd
                · have hpy_mem : st.cPar.getD y m ∈ actSet.erase v :=
                    Finset.mem_erase.mpr ⟨hpy_v, hI.hTree.par_mem y hya hpy_lt⟩
                  obtain ⟨d, hd⟩ := ih k1 (by wr_omega) _ hpy_mem hfk
                  refine ⟨d + 1, ?_⟩
                  rw [Function.iterate_succ_apply]
                  have hnew : fNew (some y) = some (st.cPar.getD y m) := by
                    dsimp only [fNew]; rw [Option.bind_some, hcPar_eq y hy, if_neg hpy_v, if_pos hpy_lt]
                  rw [hnew]; exact hd
              · have hstep : fOld (some y) = none := by
                  dsimp only [fOld]; rw [Option.bind_some, if_neg hpy_lt]
                rw [hstep] at hfk
                have hnone : ∀ n, fOld^[n] none = none := fun n => by
                  induction n with | zero => rfl | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
                rw [hnone] at hfk; cases hfk
        obtain ⟨k, hk⟩ := hr_r x (Finset.mem_of_mem_erase hx)
        exact hreach k x hx hk
  -- BagZ = `Dbin.bag u ∪ Dbin.bag v ∪ Dbin.bag (bot v)`!
  wr_set B3 := 3 * B0
  wr_set bagZSet : Finset ℕ := Dbin.bag ⟨u, hu_lt⟩ ∪ Dbin.bag ⟨v, hv_lt⟩ ∪ Dbin.bag (bot v)
  have hbagZ_eq :
      sortedUnion (sortedUnion ((flatRow topBag B0 u).take (topBL.getD u 0))
        ((flatRow topBag B0 v).take (topBL.getD v 0)))
        ((flatRow st.botBag B0 v).take (st.botBL.getD v 0)) = bagZSet.sort (· ≤ ·) := by
    rw [(hI.htop_eq ⟨u, hu_lt⟩).1, (hI.htop_eq ⟨u, hu_lt⟩).2,
      (hI.htop_eq ⟨v, hv_lt⟩).1, (hI.htop_eq ⟨v, hv_lt⟩).2, hblV, hbagV,
      encodeBagRow_take_card (hW _), encodeBagRow_take_card (hW _), encodeBagRow_take_card (hW _)]
    exact sortedUnion3_eq_finset_union
  have hbagZ_card : bagZSet.card ≤ B3 := by
    calc bagZSet.card ≤ (Dbin.bag ⟨u, hu_lt⟩ ∪ Dbin.bag ⟨v, hv_lt⟩).card + (Dbin.bag (bot v)).card := Finset.card_union_le _ _
      _ ≤ (Dbin.bag ⟨u, hu_lt⟩).card + (Dbin.bag ⟨v, hv_lt⟩).card + (Dbin.bag (bot v)).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ B0 + B0 + B0 := by have := hW ⟨u, hu_lt⟩; have := hW ⟨v, hv_lt⟩; have := hW (bot v); wr_omega
      _ = B3 := by wr_omega
  have hrowV_len : (flatRow st.botBag B0 v).length = B0 := by
    unfold flatRow; rw [List.length_take, List.length_drop, hbbag_l]
    have : (v + 1) * B0 ≤ m * B0 := Nat.mul_le_mul_right B0 (by wr_omega)
    have : v * B0 + B0 = (v + 1) * B0 := by ring
    wr_omega
  have hOk' : RcPassStateOk m capOut B0 st' := by
    have hrow_len : (bagZSet.sort (· ≤ ·) ++ List.replicate (B3 - (bagZSet.sort (· ≤ ·)).length) 0).length = B3 := by
      simp [Finset.length_sort]; wr_omega
    refine ⟨hTree'.lenP, hTree'.lenL, hTree'.lenR, by simp [st', res, rcApplyCompOneModel, hon_l],
      by simp [st', res, rcApplyCompOneModel, hbbl_l],
      flatSetRow_length hbbag_l hrowV_len hu_lt,
      by simp [st', res, rcApplyCompOneModel, hop_l],
      by simp [st', res, rcApplyCompOneModel, hol_l],
      by simp [st', res, rcApplyCompOneModel, hor_l],
      by simp [st', res, rcApplyCompOneModel, hobl_l],
      ?_, by dsimp only [st']; wr_omega, ?_, ?_⟩
    · dsimp only [st', res, rcApplyCompOneModel]; rw [hbagZ_eq]
      exact flatSetRow_length hobag_l hrow_len hz_lt_cap
    · intro x hx
      dsimp only [st', res, rcApplyCompOneModel]
      by_cases hxu : x = u
      · subst x; rw [getD_set_eq_c (by wr_omega)]; exact hz_lt_cap
      · rw [getD_set_ne_c (Ne.symm hxu)]; exact hon_lt x hx
    · intro x hx
      dsimp only [st', res, rcApplyCompOneModel]
      by_cases hxu : x = u
      · subst x; rw [getD_set_eq_c (by wr_omega), flatRow_flatSetRow_self hbbag_l hrowV_len hu_lt]
        exact hbot_ok v hv_lt
      · rw [getD_set_ne_c (Ne.symm hxu), flatRow_flatSetRow_ne hbbag_l hrowV_len hu_lt hx hxu]
        exact hbot_ok x hx
  -- Cov identity for `u`!
  have hcovU_eq : rcClusterCov Dbin st'.cLeft st'.cRight ⟨u, hu_lt⟩ =
      rcClusterCov Dbin st.cLeft st.cRight ⟨u, hu_lt⟩ ∪ rcClusterCov Dbin st.cLeft st.cRight ⟨v, hv_lt⟩ := by
    have hanc_u_b : Dbin.tree.Ancestor ⟨u, hu_lt⟩ (bot u) := (mem_rcClusterCov_iff.mp hbotU_cov).1
    have hcovU_simp : ∀ x : Fin m, x ∈ rcClusterCov Dbin st.cLeft st.cRight ⟨u, hu_lt⟩ ↔
        Dbin.tree.Ancestor ⟨u, hu_lt⟩ x ∧ ¬ Dbin.tree.Ancestor ⟨v, hv_lt⟩ x := by
      intro x; rw [mem_rcClusterCov_iff]
      rcases hch_v with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · constructor
        · rintro ⟨h1, hnl, _⟩
          have hlt : st.cLeft.getD u m < m := by rw [hl]; exact hv_lt
          have heq : (⟨v, hv_lt⟩ : Fin m) = ⟨st.cLeft.getD u m, hlt⟩ := Fin.ext hl.symm
          exact ⟨h1, heq ▸ hnl hlt⟩
        · rintro ⟨h1, hnv⟩
          refine ⟨h1, fun hlt => ?_, fun hrt => absurd hrt (by rw [hr]; exact Nat.lt_irrefl m)⟩
          have heq : (⟨st.cLeft.getD u m, hlt⟩ : Fin m) = ⟨v, hv_lt⟩ := Fin.ext hl
          rw [heq]; exact hnv
      · constructor
        · rintro ⟨h1, _, hnr⟩
          have hlt : st.cRight.getD u m < m := by rw [hr]; exact hv_lt
          have heq : (⟨v, hv_lt⟩ : Fin m) = ⟨st.cRight.getD u m, hlt⟩ := Fin.ext hr.symm
          exact ⟨h1, heq ▸ hnr hlt⟩
        · rintro ⟨h1, hnv⟩
          refine ⟨h1, fun hlt => absurd hlt (by rw [hl]; exact Nat.lt_irrefl m), fun hrt => ?_⟩
          have heq : (⟨st.cRight.getD u m, hrt⟩ : Fin m) = ⟨v, hv_lt⟩ := Fin.ext hr
          rw [heq]; exact hnv
    ext x
    rw [Finset.mem_union, hcovU_simp, mem_rcClusterCov_iff, mem_rcClusterCov_iff, hcLeft_u, hcRight_u]
    constructor
    · rintro ⟨hux, hnl, hnr⟩
      by_cases hvx : Dbin.tree.Ancestor ⟨v, hv_lt⟩ x
      · exact Or.inr ⟨hvx, hnl, hnr⟩
      · exact Or.inl ⟨hux, hvx⟩
    · rintro (⟨hux, hnv⟩ | ⟨hvx, hnl, hnr⟩)
      · refine ⟨hux, ?_, ?_⟩
        · intro hl hax
          exact hnv (ancestor_of_parent_chain (mem_rcClusterCov_iff.mp hbotV_cov).1 (hparLV hl) hax)
        · intro hr hax
          exact hnv (ancestor_of_parent_chain (mem_rcClusterCov_iff.mp hbotV_cov).1 (hparRV hr) hax)
      · exact ⟨ancestor_of_parent_chain hanc_u_b hDpar_v hvx, hnl, hnr⟩
  have hno_v : ∀ x ∈ rcClusterCov Dbin st.cLeft st.cRight ⟨u, hu_lt⟩, ¬ Dbin.tree.Ancestor ⟨v, hv_lt⟩ x := by
    intro x hx
    obtain ⟨_, hnl, hnr⟩ := mem_rcClusterCov_iff.mp hx
    rcases hch_v with ⟨hl, _⟩ | ⟨_, hr⟩
    · have hlt : st.cLeft.getD u m < m := by rw [hl]; exact hv_lt
      have heq : (⟨v, hv_lt⟩ : Fin m) = ⟨st.cLeft.getD u m, hlt⟩ := Fin.ext hl.symm
      rw [heq]; exact hnl hlt
    · have hlt : st.cRight.getD u m < m := by rw [hr]; exact hv_lt
      have heq : (⟨v, hv_lt⟩ : Fin m) = ⟨st.cRight.getD u m, hlt⟩ := Fin.ext hr.symm
      rw [heq]; exact hnr hlt
  have hsub_v_cov : ∀ x ∈ rcClusterCov Dbin st.cLeft st.cRight ⟨v, hv_lt⟩, Dbin.tree.Ancestor ⟨v, hv_lt⟩ x :=
    fun x hx => (mem_rcClusterCov_iff.mp hx).1
  have hbt_cp := rc_comp_btree_correct hD hW hDpar_v hsub_v_cov hno_v
    hconnU hconnV hverU hverV hrtU hrtV hallU hallV
  -- Assemble `FlatOutSubtree` for all surviving clusters!
  let bot' : ℕ → Fin m := fun c => if c = u then bot v else bot c
  let outNs' : ℕ → Finset ℕ := fun c => if c = u then insert z (outNs u ∪ outNs v) else outNs c
  let bt' : ℕ → BTree := fun c => if c = u then BTree.binary bagZSet (bt u) (bt v) else bt c
  have hpres_sub : ∀ c (hc : c ∈ actSet),
      FlatOutSubtree st'.out capOut B3 (z + 1) (st.outNode.getD c 0) (outNs c) (bt c) := by
    intro c hc
    have hsubC := (hcl_all c hc).2.2.2.2.2.1
    have hrow_len : (bagZSet.sort (· ≤ ·) ++ List.replicate (B3 - (bagZSet.sort (· ≤ ·)).length) 0).length = B3 := by
      simp [Finset.length_sort]; wr_omega
    have hnu_mem : st.outNode.getD u 0 ∈ outNs u := hsubU.root_mem
    have hnv_mem : st.outNode.getD v 0 ∈ outNs v := hsubV.root_mem
    refine hsubC.preserve_append (by wr_omega) ?_ ?_ ?_ ?_ ?_
    · intro y hy; have hylt := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_ne_c (by wr_omega)
    · intro y hy; have hylt := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyCompOneModel]; rw [hbagZ_eq]
      exact flatRow_flatSetRow_ne hobag_l hrow_len hz_lt_cap (lt_trans hylt hz_lt_cap) (by wr_omega)
    · intro y hy; have hylt := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_ne_c (by wr_omega)
    · intro y hy; have hylt := hsubC.nodes_lt y hy
      dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_ne_c (by wr_omega)
    · intro y hy hy_ne; have hylt := hsubC.nodes_lt y hy
      have hy_ne_nu : y ≠ st.outNode.getD u 0 := by
        intro heq; subst heq
        by_cases hcu : c = u
        · exact hy_ne (by rw [hcu])
        · exact Finset.disjoint_left.mp (hdisj_ns c hc u hu_a hcu) hy hnu_mem
      have hy_ne_nv : y ≠ st.outNode.getD v 0 := by
        intro heq; subst heq
        by_cases hcv : c = v
        · exact hy_ne (by rw [hcv])
        · exact Finset.disjoint_left.mp (hdisj_ns c hc v hv_a hcv) hy hnv_mem
      dsimp only [st', res, rcApplyCompOneModel]
      rw [getD_set_ne_c hy_ne_nv.symm, getD_set_ne_c hy_ne_nu.symm, getD_set_ne_c (by wr_omega)]
  have hsubU' : FlatOutSubtree st'.out capOut B3 (z + 1) z (insert z (outNs u ∪ outNs v))
      (BTree.binary bagZSet (bt u) (bt v)) := by
    have hrow_len : (bagZSet.sort (· ≤ ·) ++ List.replicate (B3 - (bagZSet.sort (· ≤ ·)).length) 0).length = B3 := by
      simp [Finset.length_sort]; wr_omega
    have hnu_ne_nv : st.outNode.getD u 0 ≠ st.outNode.getD v 0 := fun h =>
      Finset.disjoint_left.mp (hdisj_ns u hu_a v hv_a huv) hsubU.root_mem (h ▸ hsubV.root_mem)
    refine .binary (Nat.lt_succ_self z) hbagZ_card ?_ ?_ ?_ ?_ ?_ ?_
      (hdisj_ns u hu_a v hv_a huv)
      (fun h => Nat.lt_irrefl z (hsubU.nodes_lt z h))
      (fun h => Nat.lt_irrefl z (hsubV.nodes_lt z h))
      (hpres_sub u hu_a) (hpres_sub v hv_a)
    · dsimp only [st', res, rcApplyCompOneModel]; rw [hbagZ_eq, getD_set_eq_c (by wr_omega), Finset.length_sort]
    · dsimp only [st', res, rcApplyCompOneModel]; rw [hbagZ_eq, flatRow_flatSetRow_self hobag_l hrow_len hz_lt_cap]
      exact encodeBagRow_eq_of_sort
    · dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_eq_c (by wr_omega)
    · dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_eq_c (by wr_omega)
    · dsimp only [st', res, rcApplyCompOneModel]
      rw [getD_set_ne_c hnu_ne_nv.symm, getD_set_eq_c (by rw [List.length_set, hop_l]; exact hon_lt u hu_lt)]
    · dsimp only [st', res, rcApplyCompOneModel]
      exact getD_set_eq_c (by rw [List.length_set, List.length_set, hop_l]; exact hon_lt v hv_lt)
  have hroot_par' : st'.cPar.getD Dbin.tree.root.1 m = m := by
    rw [hcPar_eq _ (Finset.mem_erase.mpr ⟨hroot_ne_v, hI.hroot_eq.1⟩), hI.hroot_eq.2, if_neg (by wr_omega)]
  refine ⟨hI.hm_pos, hI.hcap, hI.htop_bl_len, hI.htop_bag_len, hI.htop_eq, hTree', hOk',
    by dsimp only [st']; have := hI.hnext; wr_omega,
    ⟨Finset.mem_erase.mpr ⟨hroot_ne_v, hI.hroot_eq.1⟩, hroot_par'⟩,
    ⟨bot', outNs', bt', ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    have hca := Finset.mem_of_mem_erase hc
    have hc_lt : c < m := hTree'.sub_m c hc
    by_cases hcu : c = u
    · subst c
      have hon_u : st'.outNode.getD u 0 = z := by
        dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_eq_c (by wr_omega)
      have hbl_u' : st'.botBL.getD u 0 = (Dbin.bag (bot v)).card := by
        dsimp only [st', res, rcApplyCompOneModel]; rw [getD_set_eq_c (by wr_omega)]; exact hblV
      have hbag_u' : flatRow st'.botBag B0 u = encodeBagRow B0 (Dbin.bag (bot v)) := by
        dsimp only [st', res, rcApplyCompOneModel]; rw [flatRow_flatSetRow_self hbbag_l hrowV_len hu_lt]; exact hbagV
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [bot', ↓reduceIte]; rw [hcovU_eq]; exact Finset.mem_union_right _ hbotV_cov
      · simp only [bot', ↓reduceIte]; exact hbl_u'
      · simp only [bot', ↓reduceIte]; exact hbag_u'
      · intro hl; simp only [bot', ↓reduceIte]
        have hl' : lv < m := by rwa [hcLeft_u] at hl
        have heq : (⟨st'.cLeft.getD u m, hl⟩ : Fin m) = ⟨lv, hl'⟩ := Fin.ext hcLeft_u
        rw [heq]; exact hparLV hl'
      · intro hr; simp only [bot', ↓reduceIte]
        have hr' : rv < m := by rwa [hcRight_u] at hr
        have heq : (⟨st'.cRight.getD u m, hr⟩ : Fin m) = ⟨rv, hr'⟩ := Fin.ext hcRight_u
        rw [heq]; exact hparRV hr'
      · simp only [outNs', bt', ↓reduceIte, hon_u]; exact hsubU'
      · simp only [bt', ↓reduceIte]; exact hbt_cp.1
      · simp only [bt', ↓reduceIte]; rw [hcovU_eq]; exact hbt_cp.2.1
      · simp only [bot', bt', ↓reduceIte]; exact hbt_cp.2.2.1
      · simp only [bt', ↓reduceIte]; exact hbt_cp.2.2.2.1
      · intro x hx; simp only [bt', ↓reduceIte]
        rw [hcovU_eq, Finset.mem_union] at hx
        rcases hx with hxU | hxV
        · exact btree_existsBag_left (hexU x hxU)
        · exact btree_existsBag_right (hexV x hxV)
      · simp only [bt', ↓reduceIte]; rw [hbt_cp.2.2.2.2]; wr_omega
    · have hC := hcl_all c hca
      rcases hC with ⟨hbotC, hblC, hbagC, hparLC, hparRC, _, hconnC, hverC, hrtC, hallC, hexC, hhC⟩
      have hcovC_eq : rcClusterCov Dbin st'.cLeft st'.cRight ⟨c, hc_lt⟩ =
          rcClusterCov Dbin st.cLeft st.cRight ⟨c, hc_lt⟩ := by
        ext x; simp only [mem_rcClusterCov_iff, hcLeft_ne c hcu, hcRight_ne c hcu]
      have hon_c : st'.outNode.getD c 0 = st.outNode.getD c 0 := by
        dsimp only [st', res, rcApplyCompOneModel]; exact getD_set_ne_c (Ne.symm hcu)
      have hbl_c' : st'.botBL.getD c 0 = (Dbin.bag (bot c)).card := by
        dsimp only [st', res, rcApplyCompOneModel]; rw [getD_set_ne_c (Ne.symm hcu)]; exact hblC
      have hbag_c' : flatRow st'.botBag B0 c = encodeBagRow B0 (Dbin.bag (bot c)) := by
        dsimp only [st', res, rcApplyCompOneModel]; rw [flatRow_flatSetRow_ne hbbag_l hrowV_len hu_lt hc_lt hcu]; exact hbagC
      refine ⟨by simp only [bot', hcu, ↓reduceIte]; rw [hcovC_eq]; exact hbotC,
        by simp only [bot', hcu, ↓reduceIte]; exact hbl_c',
        by simp only [bot', hcu, ↓reduceIte]; exact hbag_c', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hl; simp only [bot', hcu, ↓reduceIte]
        have hl' : st.cLeft.getD c m < m := by rwa [hcLeft_ne c hcu] at hl
        have heq : (⟨st'.cLeft.getD c m, hl⟩ : Fin m) = ⟨st.cLeft.getD c m, hl'⟩ := Fin.ext (hcLeft_ne c hcu)
        rw [heq]; exact hparLC hl'
      · intro hr; simp only [bot', hcu, ↓reduceIte]
        have hr' : st.cRight.getD c m < m := by rwa [hcRight_ne c hcu] at hr
        have heq : (⟨st'.cRight.getD c m, hr⟩ : Fin m) = ⟨st.cRight.getD c m, hr'⟩ := Fin.ext (hcRight_ne c hcu)
        rw [heq]; exact hparRC hr'
      · simp only [outNs', bt', hcu, ↓reduceIte, hon_c]; exact hpres_sub c hca
      · simp only [bt', hcu, ↓reduceIte]; exact hconnC
      · simp only [bt', hcu, ↓reduceIte, hcovC_eq]; exact hverC
      · simp only [bot', bt', hcu, ↓reduceIte]; exact hrtC
      · simp only [bt', hcu, ↓reduceIte]; exact hallC
      · intro x hx; simp only [bt', hcu, ↓reduceIte]; rw [hcovC_eq] at hx; exact hexC x hx
      · simp only [bt', hcu, ↓reduceIte]; exact hhC
  · intro c1 hc1 c2 hc2 hne
    have h1a := Finset.mem_of_mem_erase hc1
    have h2a := Finset.mem_of_mem_erase hc2
    have h1v : c1 ≠ v := (Finset.mem_erase.mp hc1).1
    have h2v : c2 ≠ v := (Finset.mem_erase.mp hc2).1
    dsimp only [outNs']
    by_cases h1u : c1 = u <;> by_cases h2u : c2 = u
    · exact absurd (h1u.trans h2u.symm) hne
    · rw [if_pos h1u, if_neg h2u]
      rw [Finset.disjoint_insert_left, Finset.disjoint_union_left]
      exact ⟨fun h => Nat.lt_irrefl z ((hcl_all c2 h2a).2.2.2.2.2.1.nodes_lt z h),
        hdisj_ns u hu_a c2 h2a (h1u ▸ hne), hdisj_ns v hv_a c2 h2a h2v.symm⟩
    · rw [if_neg h1u, if_pos h2u]
      rw [Finset.disjoint_insert_right, Finset.disjoint_union_right]
      exact ⟨fun h => Nat.lt_irrefl z ((hcl_all c1 h1a).2.2.2.2.2.1.nodes_lt z h),
        hdisj_ns c1 h1a u hu_a (h2u ▸ hne), hdisj_ns c1 h1a v hv_a h1v⟩
    · rw [if_neg h1u, if_neg h2u]
      exact hdisj_ns c1 h1a c2 h2a hne
  · ext y
    dsimp only [st']
    simp only [Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
    rw [← Finset.mem_range, ← hbi_ns, Finset.mem_biUnion]
    constructor
    · rintro ⟨c, hc, hy⟩
      have hca := Finset.mem_of_mem_erase hc
      dsimp only [outNs'] at hy
      split_ifs at hy with hcu
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact Or.inr rfl
        · left; rcases Finset.mem_union.mp hy' with h1 | h2
          · exact ⟨u, hu_a, h1⟩
          · exact ⟨v, hv_a, h2⟩
      · exact Or.inl ⟨c, hca, hy⟩
    · rintro (⟨c, hc, hy⟩ | rfl)
      · by_cases hcv : c = v
        · subst c
          refine ⟨u, Finset.mem_erase.mpr ⟨huv, hu_a⟩, ?_⟩
          simp only [outNs', ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hy)
        · by_cases hcu : c = u
          · subst c
            refine ⟨u, Finset.mem_erase.mpr ⟨huv, hu_a⟩, ?_⟩
            simp only [outNs', ↓reduceIte]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
          · refine ⟨c, Finset.mem_erase.mpr ⟨hcv, hc⟩, ?_⟩
            simp only [outNs', hcu, ↓reduceIte]; exact hy
      · refine ⟨u, Finset.mem_erase.mpr ⟨huv, hu_a⟩, ?_⟩
        simp only [outNs', ↓reduceIte]; exact Finset.mem_insert_self _ _
  · have hu_er : u ∈ actSet.erase v := Finset.mem_erase.mpr ⟨huv, hu_a⟩
    have hsum_new : ∑ c ∈ actSet.erase v, btreeHeightSum (bt' c) =
        (BTree.binary bagZSet (bt u) (bt v)).height + ∑ c ∈ actSet, btreeHeightSum (bt c) := by
      rw [← Finset.add_sum_erase _ _ hu_er]
      have hrest : ∑ c ∈ (actSet.erase v).erase u, btreeHeightSum (bt' c) =
          ∑ c ∈ (actSet.erase v).erase u, btreeHeightSum (bt c) :=
        Finset.sum_congr rfl fun c hc => by
          have hcu : c ≠ u := (Finset.mem_erase.mp hc).1
          simp only [bt', hcu, ↓reduceIte]
      rw [hrest]
      have hsplit : ∑ c ∈ actSet, btreeHeightSum (bt c) =
          btreeHeightSum (bt v) + (btreeHeightSum (bt u) +
            ∑ c ∈ (actSet.erase v).erase u, btreeHeightSum (bt c)) := by
        rw [← Finset.add_sum_erase _ _ hv_a, ← Finset.add_sum_erase _ _ hu_er]
      simp only [bt', ↓reduceIte, btreeHeightSum]
      wr_omega
    rw [hsum_new, hbt_cp.2.2.2.2]
    wr_omega

end CompOne

section LoopInvariant

/-- Full loop invariant for `rcShallowLoop` (`WramShallowDriver.lean`) over `Dbin : RootedTD (Fin m)`:
tracks the round count `r` with `6 ^ r * alive ≤ 5 ^ r * m`, a linear height-sum budget
`sumLim + (r + 8) * alive ≤ 9 * m`, and `RcCoreInv` at height limit `r + 1`. -/
def RcLoopInv {m : ℕ} (G : SimpleGraph ℕ) (VG : Finset ℕ) (Dbin : RootedTD (Fin m))
    (capOut B0 : ℕ) (topBL topBag : List ℕ) (alive : ℕ) (active : List ℕ) (st : RcPassState) : Prop :=
  ∃ (r sumLim : ℕ),
    1 ≤ alive ∧ alive ≤ m ∧ active.length = m ∧ (active.take alive).Nodup ∧
    6 ^ r * alive ≤ 5 ^ r * m ∧
    sumLim + (r + 8) * alive ≤ 9 * m ∧
    RcCoreInv G VG Dbin capOut B0 topBL topBag (active.take alive).toFinset (fun _ => r + 1) sumLim st

end LoopInvariant

end MinorDecomp.Dyn
