module

public import MinorDecomp.Dyn.WramLeanBinBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Binarized Tree Model — Inner Fold Invariant (`binNodeFold_preserves`)

Proves `binNodeFold_preserves`: one node's inner loop `binNodeFold` (`WramTDBinarize.lean`)
preserves `BinFoldInv` (`WramLeanBinBridge.lean`) across all `k ≤ (Ga u).length`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section BinNodeModelProof

private lemma getD_set_eq_bm {l : List ℕ} {i d v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne_bm {l : List ℕ} {i j d v : ℕ} (hne : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_set_ne hne]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

private lemma filter_take_succ {α : Type*} (p : α → Bool) (xs : List α) {k : ℕ} (hk : k < xs.length) :
    (xs.take (k + 1)).filter p =
      (xs.take k).filter p ++ if p (xs[k]'hk) then [xs[k]'hk] else [] := by
  rw [List.take_succ_eq_append_getElem hk, List.filter_append, List.filter_cons, List.filter_nil]

set_option maxHeartbeats 500000 in
/-- Standalone preservation lemma for the dummy-allocation branch of `binAttachOne`
(`st.cLeft[cur] ≠ mCap ∧ rem ≠ 1`). Keeping it isolated from `binNodeFold` makes elaboration instant. -/
private lemma binAttachOne_alloc_step {mCap B0 u v rem cur tcLen : ℕ}
    {chPre : List ℕ} {stInit st : BinTreeState}
    (hu_lt : u < stInit.nextId)
    (hcap : stInit.nextId + tcLen ≤ mCap)
    (hch_lt_v : v < stInit.nextId ∧ v ≠ u)
    (hch_lt_pre : ∀ w ∈ chPre, w < stInit.nextId ∧ w ≠ u)
    (hv_not_pre : v ∉ chPre)
    (hch_le_tc : chPre.length + 1 ≤ tcLen)
    (hbl : st.topBL.length = mCap) (hbag : st.topBag.length = mCap * B0)
    (hp : st.cPar.length = mCap) (hl : st.cLeft.length = mCap) (hr : st.cRight.length = mCap)
    (hlo : stInit.nextId ≤ st.nextId) (hhi : st.nextId ≤ stInit.nextId + chPre.length)
    (hrem : rem + chPre.length = tcLen)
    (hcur_loc : cur = u ∨ (stInit.nextId ≤ cur ∧ cur < st.nextId))
    (hcur_r : 0 < rem → st.cRight.getD cur mCap = mCap)
    (hspine : ∀ x, stInit.nextId ≤ x → x < st.nextId →
      st.topBL.getD x 0 = stInit.topBL.getD u 0 ∧
      flatRow st.topBag B0 x = flatRow stInit.topBag B0 u ∧
      (st.cPar.getD x mCap = u ∨ (stInit.nextId ≤ st.cPar.getD x mCap ∧ st.cPar.getD x mCap < x)) ∧
      st.cRight.getD (st.cPar.getD x mCap) mCap = x ∧
      st.cLeft.getD x mCap ∈ chPre ∧
      (x = cur → 0 < rem → st.cRight.getD x mCap = mCap) ∧
      (x ≠ cur → stInit.nextId ≤ st.cRight.getD x mCap ∧ st.cRight.getD x mCap < st.nextId ∧
        st.cPar.getD (st.cRight.getD x mCap) mCap = x))
    (hunt_bag : ∀ x < stInit.nextId, st.topBL.getD x 0 = stInit.topBL.getD x 0 ∧
      flatRow st.topBag B0 x = flatRow stInit.topBag B0 x)
    (hunt_ch : ∀ x < stInit.nextId, x ≠ u → st.cLeft.getD x mCap = stInit.cLeft.getD x mCap ∧
      st.cRight.getD x mCap = stInit.cRight.getD x mCap)
    (hunt_par : ∀ x < stInit.nextId, x ∉ chPre → st.cPar.getD x mCap = stInit.cPar.getD x mCap)
    (hfr : ∀ x, st.nextId ≤ x → x < mCap →
      st.cPar.getD x mCap = mCap ∧ st.cLeft.getD x mCap = mCap ∧ st.cRight.getD x mCap = mCap)
    (hch_par : ∀ w ∈ chPre,
      let pw := st.cPar.getD w mCap
      (pw = u ∨ (stInit.nextId ≤ pw ∧ pw < st.nextId)) ∧
      (st.cLeft.getD pw mCap = w ∨ st.cRight.getD pw mCap = w))
    (hpar_ch : ∀ x, (x = u ∨ (stInit.nextId ≤ x ∧ x < st.nextId)) →
      (st.cLeft.getD x mCap < mCap →
        st.cLeft.getD x mCap ∈ chPre ∧ st.cPar.getD (st.cLeft.getD x mCap) mCap = x ∧
        st.cLeft.getD x mCap ≠ st.cRight.getD x mCap) ∧
      (st.cRight.getD x mCap < mCap →
        (st.cRight.getD x mCap ∈ chPre ∨ (stInit.nextId ≤ st.cRight.getD x mCap ∧ st.cRight.getD x mCap < st.nextId)) ∧
        st.cPar.getD (st.cRight.getD x mCap) mCap = x))
    (hcl_lt : st.cLeft.getD cur mCap < mCap)
    (hrem1 : rem ≠ 1) :
    let z := st.nextId
    let rowU := flatRow st.topBag B0 u
    let st' : BinTreeState :=
      { nextId := z + 1
        topBL := st.topBL.set z (st.topBL.getD u 0)
        topBag := flatSetRow st.topBag B0 z rowU
        cPar := (st.cPar.set z cur).set v z
        cLeft := st.cLeft.set z v
        cRight := st.cRight.set cur z }
    let chNew := chPre ++ [v]
    st'.topBL.length = mCap ∧ st'.topBag.length = mCap * B0 ∧
    st'.cPar.length = mCap ∧ st'.cLeft.length = mCap ∧ st'.cRight.length = mCap ∧
    stInit.nextId ≤ st'.nextId ∧ st'.nextId ≤ stInit.nextId + chNew.length ∧
    (rem - 1) + chNew.length = tcLen ∧
    (z = u ∨ (stInit.nextId ≤ z ∧ z < st'.nextId)) ∧
    (0 < rem - 1 → st'.cRight.getD z mCap = mCap) ∧
    (chNew.length = 0 → z = u ∧ st'.cLeft.getD u mCap = mCap) ∧
    (0 < chNew.length → st'.cLeft.getD z mCap < mCap) ∧
    (∀ x, stInit.nextId ≤ x → x < st'.nextId →
      st'.topBL.getD x 0 = stInit.topBL.getD u 0 ∧
      flatRow st'.topBag B0 x = flatRow stInit.topBag B0 u ∧
      (st'.cPar.getD x mCap = u ∨ (stInit.nextId ≤ st'.cPar.getD x mCap ∧ st'.cPar.getD x mCap < x)) ∧
      st'.cRight.getD (st'.cPar.getD x mCap) mCap = x ∧
      st'.cLeft.getD x mCap ∈ chNew ∧
      (x = z → 0 < rem - 1 → st'.cRight.getD x mCap = mCap) ∧
      (x ≠ z → stInit.nextId ≤ st'.cRight.getD x mCap ∧ st'.cRight.getD x mCap < st'.nextId ∧
        st'.cPar.getD (st'.cRight.getD x mCap) mCap = x)) ∧
    (∀ x < stInit.nextId, st'.topBL.getD x 0 = stInit.topBL.getD x 0 ∧
      flatRow st'.topBag B0 x = flatRow stInit.topBag B0 x) ∧
    (∀ x < stInit.nextId, x ≠ u → st'.cLeft.getD x mCap = stInit.cLeft.getD x mCap ∧
      st'.cRight.getD x mCap = stInit.cRight.getD x mCap) ∧
    (∀ x < stInit.nextId, x ∉ chNew → st'.cPar.getD x mCap = stInit.cPar.getD x mCap) ∧
    (∀ x, st'.nextId ≤ x → x < mCap →
      st'.cPar.getD x mCap = mCap ∧ st'.cLeft.getD x mCap = mCap ∧ st'.cRight.getD x mCap = mCap) ∧
    (∀ w ∈ chNew,
      let pw := st'.cPar.getD w mCap
      (pw = u ∨ (stInit.nextId ≤ pw ∧ pw < st'.nextId)) ∧
      (st'.cLeft.getD pw mCap = w ∨ st'.cRight.getD pw mCap = w)) ∧
    (∀ x, (x = u ∨ (stInit.nextId ≤ x ∧ x < st'.nextId)) →
      (st'.cLeft.getD x mCap < mCap →
        st'.cLeft.getD x mCap ∈ chNew ∧ st'.cPar.getD (st'.cLeft.getD x mCap) mCap = x ∧
        st'.cLeft.getD x mCap ≠ st'.cRight.getD x mCap) ∧
      (st'.cRight.getD x mCap < mCap →
        (st'.cRight.getD x mCap ∈ chNew ∨ (stInit.nextId ≤ st'.cRight.getD x mCap ∧ st'.cRight.getD x mCap < st'.nextId)) ∧
        st'.cPar.getD (st'.cRight.getD x mCap) mCap = x)) := by
  intro z rowU st' chNew
  obtain ⟨hv_lt_init, hv_ne_u⟩ := hch_lt_v
  have hrem_pos : 0 < rem := by wr_omega
  have hcur_r_m : st.cRight.getD cur mCap = mCap := hcur_r hrem_pos
  have hcur_lt_z : cur < z := by rcases hcur_loc with rfl | ⟨_, h2⟩ <;> wr_omega
  have hz_lt_cap : z < mCap := by wr_omega
  have hv_lt_cap : v < mCap := by wr_omega
  have hcur_lt_cap : cur < mCap := by wr_omega
  have hz_ne_v : z ≠ v := by wr_omega
  have hz_ne_cur : z ≠ cur := by wr_omega
  have hfr_z := hfr z le_rfl hz_lt_cap
  have hcl_info := (hpar_ch cur hcur_loc).1 hcl_lt
  have hcl_ne_v : st.cLeft.getD cur mCap ≠ v := fun heq => hv_not_pre (heq ▸ hcl_info.1)
  have hrowU_len : rowU.length = B0 := by
    unfold rowU flatRow; rw [List.length_take, List.length_drop, hbag]
    have : (u + 1) * B0 ≤ mCap * B0 := Nat.mul_le_mul_right B0 (by wr_omega)
    have : u * B0 + B0 = (u + 1) * B0 := by ring
    wr_omega
  have hbl' : st'.topBL.length = mCap := by simp [st', hbl]
  have hbag' : st'.topBag.length = mCap * B0 := flatSetRow_length hbag hrowU_len hz_lt_cap
  have hp' : st'.cPar.length = mCap := by simp [st', hp]
  have hl' : st'.cLeft.length = mCap := by simp [st', hl]
  have hr' : st'.cRight.length = mCap := by simp [st', hr]
  have hcp_len1 : (st.cPar.set z cur).length = mCap := by simp [hp]
  have hbl_z : z < st.topBL.length := hbl.symm ▸ hz_lt_cap
  have hl_z : z < st.cLeft.length := hl.symm ▸ hz_lt_cap
  have hr_cur : cur < st.cRight.length := hr.symm ▸ hcur_lt_cap
  have hp_z : z < st.cPar.length := hp.symm ▸ hz_lt_cap
  have hp1_v : v < (st.cPar.set z cur).length := hcp_len1.symm ▸ hv_lt_cap
  refine ⟨hbl', hbag', hp', hl', hr', by dsimp [st']; wr_omega, by simp [st', chNew]; wr_omega,
    by simp [chNew]; wr_omega, Or.inr ⟨hlo, Nat.lt_succ_self z⟩,
    fun _ => by dsimp [st']; rw [getD_set_ne_bm hz_ne_cur.symm]; exact hfr_z.2.2,
    fun h => by simp [chNew] at h,
    fun _ => by dsimp [st']; rw [getD_set_eq_bm hl_z]; exact hv_lt_cap,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Spine invariant
    intro x hx1 hx2
    dsimp only [st'] at hx2 ⊢
    by_cases hxz : x = z
    · rw [hxz]
      refine ⟨by rw [getD_set_eq_bm hbl_z]; exact (hunt_bag u hu_lt).1,
        by rw [flatRow_flatSetRow_self hbag hrowU_len hz_lt_cap]; exact (hunt_bag u hu_lt).2,
        by rw [getD_set_ne_bm hz_ne_v.symm, getD_set_eq_bm hp_z]; exact hcur_loc,
        by rw [getD_set_ne_bm hz_ne_v.symm, getD_set_eq_bm hp_z, getD_set_eq_bm hr_cur],
        by rw [getD_set_eq_bm hl_z]; simp [chNew],
        fun _ _ => by rw [getD_set_ne_bm hz_ne_cur.symm]; exact hfr_z.2.2,
        fun h => absurd rfl h⟩
    · have hx_lt_z : x < z := by wr_omega
      obtain ⟨hs1, hs2, hs3, hs3r, hs4, hs5, hs6⟩ := hspine x hx1 hx_lt_z
      have hx_ne_v : x ≠ v := by wr_omega
      have hpx_ne_cur : st.cPar.getD x mCap ≠ cur := by
        intro heq; rw [heq, hcur_r_m] at hs3r; wr_omega
      refine ⟨by rw [getD_set_ne_bm (Ne.symm hxz)]; exact hs1,
        by rw [flatRow_flatSetRow_ne hbag hrowU_len hz_lt_cap (lt_trans hx_lt_z hz_lt_cap) hxz]; exact hs2,
        by rw [getD_set_ne_bm hx_ne_v.symm, getD_set_ne_bm (Ne.symm hxz)]; exact hs3,
        by rw [getD_set_ne_bm hx_ne_v.symm, getD_set_ne_bm (Ne.symm hxz), getD_set_ne_bm hpx_ne_cur.symm]; exact hs3r,
        by rw [getD_set_ne_bm (Ne.symm hxz)]; exact List.mem_append_left _ hs4,
        fun h => absurd h hxz, ?_⟩
      intro _
      by_cases hxcur : x = cur
      · rw [hxcur, getD_set_eq_bm hr_cur]
        refine ⟨hlo, Nat.lt_succ_self z, ?_⟩
        rw [getD_set_ne_bm hz_ne_v.symm, getD_set_eq_bm hp_z]
      · obtain ⟨h1, h2, h3⟩ := hs6 hxcur
        rw [getD_set_ne_bm (Ne.symm hxcur)]
        refine ⟨h1, by wr_omega, by rw [getD_set_ne_bm (by wr_omega), getD_set_ne_bm (by wr_omega)]; exact h3⟩
  · -- Untouched bags
    intro x hx; dsimp only [st']
    exact ⟨by rw [getD_set_ne_bm (by wr_omega)]; exact (hunt_bag x hx).1,
      by rw [flatRow_flatSetRow_ne hbag hrowU_len hz_lt_cap (by wr_omega) (by wr_omega)]; exact (hunt_bag x hx).2⟩
  · -- Untouched children
    intro x hx hxu; dsimp only [st']
    have hx_ne_cur : x ≠ cur := by rcases hcur_loc with h | ⟨h1, _⟩; exact h ▸ hxu; wr_omega
    exact ⟨by rw [getD_set_ne_bm (by wr_omega)]; exact (hunt_ch x hx hxu).1,
      by rw [getD_set_ne_bm hx_ne_cur.symm]; exact (hunt_ch x hx hxu).2⟩
  · -- Untouched parents
    intro x hx hxnot; dsimp only [st']
    simp only [chNew, List.mem_append, List.mem_singleton, not_or] at hxnot
    rw [getD_set_ne_bm (Ne.symm hxnot.2), getD_set_ne_bm (by wr_omega)]; exact hunt_par x hx hxnot.1
  · -- Free slots
    intro x hx1 hx2; dsimp only [st'] at hx1 ⊢
    have h1 := hfr x (by wr_omega) hx2
    exact ⟨by rw [getD_set_ne_bm (by wr_omega), getD_set_ne_bm (by wr_omega)]; exact h1.1,
      by rw [getD_set_ne_bm (by wr_omega)]; exact h1.2.1,
      by rw [getD_set_ne_bm (by wr_omega)]; exact h1.2.2⟩
  · -- Attached children `w ∈ chNew`
    intro w hw; dsimp only [st']
    simp only [chNew, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw_pre | rfl
    · have hne_v : w ≠ v := fun h => hv_not_pre (h ▸ hw_pre)
      have hw_lt_init := (hch_lt_pre w hw_pre).1
      obtain ⟨hpw_loc, hpw_ch⟩ := hch_par w hw_pre
      rw [getD_set_ne_bm hne_v.symm, getD_set_ne_bm (by wr_omega)]
      have hpw_ne_z : st.cPar.getD w mCap ≠ z := by rcases hpw_loc with h | ⟨_, h⟩ <;> wr_omega
      refine ⟨hpw_loc.imp id (fun h => ⟨h.1, by wr_omega⟩), ?_⟩
      rcases hpw_ch with hl_w | hr_w
      · exact Or.inl (by rw [getD_set_ne_bm hpw_ne_z.symm]; exact hl_w)
      · have hpw_ne_cur : st.cPar.getD w mCap ≠ cur := by
          intro heq; rw [heq, hcur_r_m] at hr_w; wr_omega
        exact Or.inr (by rw [getD_set_ne_bm hpw_ne_cur.symm]; exact hr_w)
    · rw [getD_set_eq_bm hp1_v]
      exact ⟨Or.inr ⟨hlo, Nat.lt_succ_self z⟩, Or.inl (getD_set_eq_bm hl_z)⟩
  · -- Parent → child consistency
    intro x hx; dsimp only [st'] at hx ⊢
    by_cases hxz : x = z
    · subst x
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · rw [getD_set_eq_bm hl_z, getD_set_eq_bm hp1_v,
          getD_set_ne_bm hz_ne_cur.symm, hfr_z.2.2]
        exact ⟨by simp [chNew], rfl, by wr_omega⟩
      · rw [getD_set_ne_bm hz_ne_cur.symm, hfr_z.2.2] at h; wr_omega
    · have hx_old : x = u ∨ (stInit.nextId ≤ x ∧ x < z) := by
        rcases hx with rfl | ⟨h1, h2⟩; exact Or.inl rfl; exact Or.inr ⟨h1, by wr_omega⟩
      obtain ⟨hxL, hxR⟩ := hpar_ch x hx_old
      by_cases hxcur : x = cur
      · subst x
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · have hcl_lt_init := (hch_lt_pre _ hcl_info.1).1
          rw [getD_set_ne_bm hz_ne_cur, getD_set_eq_bm hr_cur,
            getD_set_ne_bm hcl_ne_v.symm, getD_set_ne_bm (by wr_omega)]
          exact ⟨List.mem_append_left _ hcl_info.1, hcl_info.2.1, by wr_omega⟩
        · rw [getD_set_eq_bm hr_cur, getD_set_ne_bm hz_ne_v.symm, getD_set_eq_bm hp_z]
          exact ⟨Or.inr ⟨hlo, Nat.lt_succ_self z⟩, rfl⟩
      · refine ⟨fun hlx => ?_, fun hrx => ?_⟩
        · rw [getD_set_ne_bm (Ne.symm hxz)] at hlx ⊢
          obtain ⟨h1, h2, h3⟩ := hxL hlx
          have hne_v : st.cLeft.getD x mCap ≠ v := fun h => hv_not_pre (h ▸ h1)
          have hlt_z : st.cLeft.getD x mCap < z := by have := (hch_lt_pre _ h1).1; wr_omega
          rw [getD_set_ne_bm hne_v.symm, getD_set_ne_bm (by wr_omega), getD_set_ne_bm (Ne.symm hxcur)]
          exact ⟨List.mem_append_left _ h1, h2, h3⟩
        · rw [getD_set_ne_bm (Ne.symm hxcur)] at hrx ⊢
          obtain ⟨h1, h2⟩ := hxR hrx
          have hne_v : st.cRight.getD x mCap ≠ v := by
            rcases h1 with h1a | ⟨h1b, _⟩
            · exact fun h => hv_not_pre (h ▸ h1a)
            · wr_omega
          have hlt_z : st.cRight.getD x mCap < z := by
            rcases h1 with h1a | ⟨_, h1b⟩
            · have := (hch_lt_pre _ h1a).1; wr_omega
            · exact h1b
          rw [getD_set_ne_bm hne_v.symm, getD_set_ne_bm (by wr_omega)]
          exact ⟨h1.imp (fun h => List.mem_append_left _ h) (fun h => ⟨h.1, by wr_omega⟩), h2⟩

set_option maxHeartbeats 500000 in
lemma binNodeFold_preserves {Ga : ℕ → List ℕ} {dist : List ℕ} {mCap B0 u : ℕ}
    {stInit : BinTreeState}
    (hu_lt : u < stInit.nextId)
    (hcap : stInit.nextId + (treeChildren Ga dist u).length ≤ mCap)
    (hnd : (Ga u).Nodup)
    (hch_lt : ∀ v ∈ treeChildren Ga dist u, v < stInit.nextId ∧ v ≠ u)
    (hbl0 : stInit.topBL.length = mCap) (hbag0 : stInit.topBag.length = mCap * B0)
    (hp0 : stInit.cPar.length = mCap) (hl0 : stInit.cLeft.length = mCap) (hr0 : stInit.cRight.length = mCap)
    (hu_l : stInit.cLeft.getD u mCap = mCap) (hu_r : stInit.cRight.getD u mCap = mCap)
    (hfree : ∀ x, stInit.nextId ≤ x → x < mCap →
      stInit.cPar.getD x mCap = mCap ∧ stInit.cLeft.getD x mCap = mCap ∧ stInit.cRight.getD x mCap = mCap) :
    ∀ k ≤ (Ga u).length,
      let r := binNodeFold Ga dist u mCap B0 k (treeChildren Ga dist u).length u stInit
      BinFoldInv Ga dist mCap B0 u stInit k r.1 r.2.1 r.2.2 := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only [binNodeFold, BinFoldInv]
    refine ⟨hbl0, hbag0, hp0, hl0, hr0, le_rfl, le_rfl, by simp, Or.inl rfl, fun _ => hu_r,
      fun _ => ⟨rfl, hu_l⟩, fun h => by simp at h,
      fun x h1 h2 => by wr_omega, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ => rfl, hfree, fun v hv => by simp at hv, ?_⟩
    intro x hx
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨fun h => by wr_omega, fun h => by wr_omega⟩
    · wr_omega
  | succ k ih =>
    intro hk
    have hk_lt : k < (Ga u).length := by wr_omega
    have hinv := ih (by wr_omega)
    rcases hprev : binNodeFold Ga dist u mCap B0 k (treeChildren Ga dist u).length u stInit with ⟨rem, cur, st⟩
    rw [hprev] at hinv
    dsimp only at hinv
    rcases hinv with ⟨hbl, hbag, hp, hl, hr, hlo, hhi, hrem, hcur_loc, hcur_r, h0, hpos,
      hspine, hunt_bag, hunt_ch, hunt_par, hfr, hch_par, hpar_ch⟩
    wr_set v := (Ga u).getD k 0
    have hv_eq : v = (Ga u)[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
    wr_set chPre := ((Ga u).take k).filter fun w => decide (dist.getD u 0 < dist.getD w 0)
    have hch_succ : ((Ga u).take (k + 1)).filter (fun w => decide (dist.getD u 0 < dist.getD w 0)) =
        chPre ++ if dist.getD u 0 < dist.getD v 0 then [v] else [] := by
      rw [filter_take_succ _ _ hk_lt, ← hv_eq]
      by_cases hlt : dist.getD u 0 < dist.getD v 0 <;> simp [chPre]
    have hchPre_sub : ∀ w ∈ chPre, w ∈ treeChildren Ga dist u := fun w hw => by
      simp only [chPre, List.mem_filter, decide_eq_true_eq] at hw
      simp only [treeChildren, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_of_mem_take hw.1, hw.2⟩
    have hstep_eq : binNodeFold Ga dist u mCap B0 (k + 1) (treeChildren Ga dist u).length u stInit =
        if dist.getD u 0 < dist.getD v 0 then
          let r := binAttachOne u mCap B0 v rem cur st
          (rem - 1, r.1, r.2)
        else (rem, cur, st) := by
      dsimp only [binNodeFold]; rw [hprev]
    rw [hstep_eq]
    by_cases hlt : dist.getD u 0 < dist.getD v 0
    · rw [if_pos hlt]
      have hv_tc : v ∈ treeChildren Ga dist u := by
        simp only [treeChildren, List.mem_filter, decide_eq_true_eq]
        exact ⟨hv_eq ▸ List.getElem_mem hk_lt, hlt⟩
      obtain ⟨hv_lt_init, hv_ne_u⟩ := hch_lt v hv_tc
      have hv_not_pre : v ∉ chPre := by
        intro hmem
        have hv_tk : v ∈ (Ga u).take k := (List.mem_filter.mp hmem).1
        obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv_tk
        rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hj
        have hget : (Ga u)[j]'(by wr_omega) = (Ga u)[k]'hk_lt := by
          rw [← hv_eq, ← hjv, List.getElem_take]
        have := (List.Nodup.getElem_inj_iff hnd).mp hget
        wr_omega
      have hch_eq_p : ((Ga u).take (k + 1)).filter (fun w => decide (dist.getD u 0 < dist.getD w 0)) =
          chPre ++ [v] := by rw [hch_succ, if_pos hlt]
      have hch_le_tc : chPre.length + 1 ≤ (treeChildren Ga dist u).length := by
        have hsublist : ((Ga u).take (k + 1)).Sublist (Ga u) := List.take_sublist _ _
        have hfl := (hsublist.filter (fun w => decide (dist.getD u 0 < dist.getD w 0))).length_le
        rw [hch_eq_p, List.length_append, List.length_singleton] at hfl
        exact hfl
      have hrem_pos : 0 < rem := by wr_omega
      have hcur_r_m : st.cRight.getD cur mCap = mCap := hcur_r hrem_pos
      have hcur_lt_next : cur < st.nextId := by rcases hcur_loc with rfl | ⟨_, h2⟩ <;> wr_omega
      have hcur_lt_cap : cur < mCap := by wr_omega
      have hv_lt_cap : v < mCap := by wr_omega
      unfold binAttachOne
      by_cases hcl_m : st.cLeft.getD cur mCap = mCap
      · rw [if_pos hcl_m]
        dsimp only [BinFoldInv]
        have hpre0 : chPre.length = 0 := by
          by_contra hne; have := hpos (by wr_omega); wr_omega
        have hpre_nil : chPre = [] := List.eq_nil_of_length_eq_zero hpre0
        have hcur_u : cur = u := (h0 hpre0).1
        subst hcur_u
        refine ⟨hbl, hbag, by simp [hp], by simp [hl], hr, hlo, by rw [hch_eq_p]; simp; wr_omega,
          by rw [hch_eq_p]; simp; wr_omega, Or.inl rfl, fun _ => hcur_r_m,
          fun h => by rw [hch_eq_p] at h; simp at h,
          fun _ => by rw [getD_set_eq_bm (by wr_omega)]; exact hv_lt_cap, ?_, hunt_bag, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx1 hx2; wr_omega
        · intro x hx hxu; exact ⟨by rw [getD_set_ne_bm (Ne.symm hxu)]; exact (hunt_ch x hx hxu).1, (hunt_ch x hx hxu).2⟩
        · intro x hx hxnot
          rw [hch_eq_p, hpre_nil, List.nil_append, List.mem_singleton] at hxnot
          rw [getD_set_ne_bm (Ne.symm hxnot)]; exact hunt_par x hx (by simp [hpre_nil])
        · intro x hx1 hx2
          exact ⟨by rw [getD_set_ne_bm (by wr_omega)]; exact (hfr x hx1 hx2).1,
            by rw [getD_set_ne_bm (by wr_omega)]; exact (hfr x hx1 hx2).2.1, (hfr x hx1 hx2).2.2⟩
        · intro w hw
          rw [hch_eq_p, hpre_nil, List.nil_append, List.mem_singleton] at hw; subst hw
          refine ⟨Or.inl (getD_set_eq_bm (by wr_omega)), Or.inl ?_⟩
          rw [getD_set_eq_bm (by wr_omega), getD_set_eq_bm (by wr_omega)]
        · intro x hx
          rcases hx with rfl | ⟨h1, h2⟩
          · refine ⟨fun _ => ?_, fun h => by wr_omega⟩
            rw [getD_set_eq_bm (by wr_omega), getD_set_eq_bm (by wr_omega), hch_eq_p, hpre_nil]
            exact ⟨by simp, rfl, by wr_omega⟩
          · wr_omega
      · rw [if_neg hcl_m]
        have hpre_pos : 0 < chPre.length := by
          by_contra h0'; push Not at h0'
          have h0e : chPre.length = 0 := by wr_omega
          have := (h0 h0e).1; subst this; exact hcl_m (h0 h0e).2
        have hcl_lt : st.cLeft.getD cur mCap < mCap := hpos hpre_pos
        have hcl_info := (hpar_ch cur hcur_loc).1 hcl_lt
        have hcl_ne_v : st.cLeft.getD cur mCap ≠ v := fun heq => hv_not_pre (heq ▸ hcl_info.1)
        by_cases hrem1 : rem = 1
        · rw [if_pos hrem1]
          dsimp only [BinFoldInv]
          refine ⟨hbl, hbag, by simp [hp], hl, by simp [hr], hlo, by rw [hch_eq_p]; simp; wr_omega,
            by rw [hch_eq_p]; simp; wr_omega, hcur_loc, fun h => by wr_omega,
            fun h => by rw [hch_eq_p] at h; simp at h, fun _ => hcl_lt, ?_, hunt_bag, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx1 hx2
            obtain ⟨hs1, hs2, hs3, hs3r, hs4, hs5, hs6⟩ := hspine x hx1 hx2
            have hx_ne_v : x ≠ v := by wr_omega
            have hpx_ne_cur : st.cPar.getD x mCap ≠ cur := by
              intro heq; rw [heq, hcur_r_m] at hs3r; wr_omega
            refine ⟨hs1, hs2, by rw [getD_set_ne_bm hx_ne_v.symm]; exact hs3,
              by rw [getD_set_ne_bm hx_ne_v.symm, getD_set_ne_bm hpx_ne_cur.symm]; exact hs3r,
              by rw [hch_eq_p]; exact List.mem_append_left _ hs4, fun _ h => by wr_omega, ?_⟩
            intro hxne
            obtain ⟨h1, h2, h3⟩ := hs6 hxne
            rw [getD_set_ne_bm (Ne.symm hxne)]
            refine ⟨h1, h2, by rw [getD_set_ne_bm (by wr_omega)]; exact h3⟩
          · intro x hx hxu
            have hx_ne_cur : x ≠ cur := by rcases hcur_loc with rfl | ⟨h1, _⟩; exact hxu; wr_omega
            exact ⟨(hunt_ch x hx hxu).1, by rw [getD_set_ne_bm hx_ne_cur.symm]; exact (hunt_ch x hx hxu).2⟩
          · intro x hx hxnot
            rw [hch_eq_p, List.mem_append, List.mem_singleton] at hxnot
            push Not at hxnot
            rw [getD_set_ne_bm (Ne.symm hxnot.2)]; exact hunt_par x hx hxnot.1
          · intro x hx1 hx2
            exact ⟨by rw [getD_set_ne_bm (by wr_omega)]; exact (hfr x hx1 hx2).1, (hfr x hx1 hx2).2.1,
              by rw [getD_set_ne_bm (by wr_omega)]; exact (hfr x hx1 hx2).2.2⟩
          · intro w hw
            rw [hch_eq_p, List.mem_append, List.mem_singleton] at hw
            rcases hw with hw_pre | rfl
            · have hne : w ≠ v := fun h => hv_not_pre (h ▸ hw_pre)
              obtain ⟨hpw_loc, hpw_ch⟩ := hch_par w hw_pre
              rw [getD_set_ne_bm hne.symm]
              refine ⟨hpw_loc, ?_⟩
              rcases hpw_ch with hl_w | hr_w
              · exact Or.inl hl_w
              · have hpw_ne_cur : st.cPar.getD w mCap ≠ cur := by
                  intro heq; rw [heq, hcur_r_m] at hr_w
                  have := (hch_lt w (hchPre_sub w hw_pre)).1; wr_omega
                exact Or.inr (by rw [getD_set_ne_bm hpw_ne_cur.symm]; exact hr_w)
            · refine ⟨by rw [getD_set_eq_bm (hp.symm ▸ hv_lt_cap)]; exact hcur_loc, Or.inr ?_⟩
              rw [getD_set_eq_bm (hp.symm ▸ hv_lt_cap), getD_set_eq_bm (hr.symm ▸ hcur_lt_cap)]
          · intro x hx
            by_cases hxcur : x = cur
            · subst x
              refine ⟨fun _ => ?_, fun _ => ?_⟩
              · rw [getD_set_eq_bm (hr.symm ▸ hcur_lt_cap), getD_set_ne_bm hcl_ne_v.symm, hch_eq_p]
                exact ⟨List.mem_append_left _ hcl_info.1, hcl_info.2.1, hcl_ne_v⟩
              · rw [getD_set_eq_bm (hr.symm ▸ hcur_lt_cap), getD_set_eq_bm (hp.symm ▸ hv_lt_cap), hch_eq_p]
                exact ⟨Or.inl (by simp), rfl⟩
            · obtain ⟨hxL, hxR⟩ := hpar_ch x hx
              refine ⟨fun hlx => ?_, fun hrx => ?_⟩
              · obtain ⟨h1, h2, h3⟩ := hxL hlx
                have hne_v : st.cLeft.getD x mCap ≠ v := fun h => hv_not_pre (h ▸ h1)
                rw [getD_set_ne_bm hne_v.symm, getD_set_ne_bm (Ne.symm hxcur), hch_eq_p]
                exact ⟨List.mem_append_left _ h1, h2, h3⟩
              · rw [getD_set_ne_bm (Ne.symm hxcur)] at hrx ⊢
                obtain ⟨h1, h2⟩ := hxR hrx
                have hne_v : st.cRight.getD x mCap ≠ v := by
                  rcases h1 with h1a | ⟨h1b, _⟩
                  · exact fun h => hv_not_pre (h ▸ h1a)
                  · wr_omega
                rw [getD_set_ne_bm hne_v.symm, hch_eq_p]
                exact ⟨h1.imp (fun h => List.mem_append_left _ h) id, h2⟩
        · rw [if_neg hrem1]
          dsimp only [BinFoldInv]
          rw [hch_eq_p]
          exact binAttachOne_alloc_step hu_lt hcap ⟨hv_lt_init, hv_ne_u⟩
            (fun w hw => hch_lt w (hchPre_sub w hw)) hv_not_pre hch_le_tc
            hbl hbag hp hl hr hlo hhi hrem hcur_loc hcur_r hspine hunt_bag hunt_ch hunt_par
            hfr hch_par hpar_ch hcl_lt hrem1
    · rw [if_neg hlt]
      dsimp only [BinFoldInv]
      have hch_eq : ((Ga u).take (k + 1)).filter (fun w => decide (dist.getD u 0 < dist.getD w 0)) = chPre := by
        rw [hch_succ, if_neg hlt, List.append_nil]
      rw [hch_eq]
      exact ⟨hbl, hbag, hp, hl, hr, hlo, hhi, hrem, hcur_loc, hcur_r, h0, hpos,
        hspine, hunt_bag, hunt_ch, hunt_par, hfr, hch_par, hpar_ch⟩

end BinNodeModelProof

end MinorDecomp.Dyn
