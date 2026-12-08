module

public import MinorDecomp.Dyn.WramLeanShallowComp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Full Round Preservation & Initialization for `rcShallowLoop` (`[BH98, Lemma 2.2]`)

Connects `RcLoopInv` (`WramLeanShallowComp.lean`) directly to `rcShallowLoopSpec`
(`WramShallowDriver.lean`):
* `rcLoopInv_init`: initial single-node clusters from any flat binary `RootedTD (Fin m)` satisfy
  `RcLoopInv` at `r = 0`, `alive = m`, `active = List.range m`, `nextOut = m`.
* `rcLoopInv_round`: whenever `1 < alive` and `RcLoopInv` holds, one `rcRoundModel` round
  satisfies `RcRoundPre`, achieves `alive' ≤ alive` and `alive + 1 ≤ 6 * (alive - alive')`, and
  preserves `RcLoopInv` on `(alive', res.1 ++ active.drop alive', res.2.2)`!
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section InitAndRound

private lemma rcCoreInv_mono_hLim {m capOut B0 sumLim : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {Dbin : RootedTD (Fin m)} {topBL topBag : List ℕ} {actSet : Finset ℕ}
    {hLim1 hLim2 : ℕ → ℕ} {st : RcPassState}
    (hI : RcCoreInv G VG Dbin capOut B0 topBL topBag actSet hLim1 sumLim st)
    (hle : ∀ c ∈ actSet, hLim1 c ≤ hLim2 c) :
    RcCoreInv G VG Dbin capOut B0 topBL topBag actSet hLim2 sumLim st := by
  refine ⟨hI.hm_pos, hI.hcap, hI.htop_bl_len, hI.htop_bag_len, hI.htop_eq, hI.hTree, hI.hOk,
    hI.hnext, hI.hroot_eq, ?_⟩
  obtain ⟨bot, outNs, bt, hcl, hdisj, hbi, hsum⟩ := hI.hclusters
  refine ⟨bot, outNs, bt, fun c hc => ?_, hdisj, hbi, hsum⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hcl c hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, le_trans h12 (hle c hc)⟩

/-- Initial single-node cluster state from a flat binary `RootedTD (Fin m)` with
`botBL := topBL`, `botBag := topBag`, `active := List.range m`, `outNode := List.range m`,
and `out[0..m)` initialized to leaves holding `Dbin.bag x`. -/
theorem rcLoopInv_init {m capOut B0 : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {Dbin : RootedTD (Fin m)} (hD : Dbin.IsRootedTD G VG)
    (hW : ∀ x : Fin m, (Dbin.bag x).card ≤ B0)
    (hm_pos : 1 ≤ m) (hcap : 2 * m ≤ capOut)
    {cPar cLeft cRight topBL topBag : List ℕ}
    (hTree : RcActiveTree m (Finset.range m) cPar cLeft cRight)
    (hroot_par : cPar.getD Dbin.tree.root.1 m = m)
    (hDparL : ∀ x (hx : x < m) (hl : cLeft.getD x m < m),
      Dbin.tree.parent ⟨cLeft.getD x m, hl⟩ = some ⟨x, hx⟩)
    (hDparR : ∀ x (hx : x < m) (hr : cRight.getD x m < m),
      Dbin.tree.parent ⟨cRight.getD x m, hr⟩ = some ⟨x, hx⟩)
    (hDch_cov : ∀ (x y : Fin m), Dbin.tree.parent y = some x →
      cLeft.getD x.1 m = y.1 ∨ cRight.getD x.1 m = y.1)
    (htop_bl_len : topBL.length = m) (htop_bag_len : topBag.length = m * B0)
    (htop_eq : ∀ x : Fin m,
      topBL.getD x.1 0 = (Dbin.bag x).card ∧
      flatRow topBag B0 x.1 = encodeBagRow B0 (Dbin.bag x))
    {out0 : RcOutTD}
    (hout_lens : out0.outPar.length = capOut ∧ out0.outLeft.length = capOut ∧
      out0.outRight.length = capOut ∧ out0.outBL.length = capOut ∧
      out0.outBag.length = capOut * (3 * B0))
    (hout_leaves : ∀ x : Fin m,
      out0.outLeft.getD x.1 capOut = capOut ∧
      out0.outRight.getD x.1 capOut = capOut ∧
      out0.outBL.getD x.1 0 = (Dbin.bag x).card ∧
      flatRow out0.outBag (3 * B0) x.1 = encodeBagRow (3 * B0) (Dbin.bag x)) :
    let st0 : RcPassState :=
      { cPar := cPar, cLeft := cLeft, cRight := cRight,
        outNode := List.range m, botBL := topBL, botBag := topBag,
        out := out0, nextOut := m }
    RcLoopInv G VG Dbin capOut B0 topBL topBag m (List.range m) st0 := by
  intro st0
  have htake : (List.range m).take m = List.range m := List.take_of_length_le (by simp)
  have hset : ((List.range m).take m).toFinset = Finset.range m := by
    rw [htake]; ext x; simp
  refine ⟨0, m, hm_pos, le_rfl, by simp, by rw [htake]; exact List.nodup_range, by simp, by wr_omega, ?_⟩
  rw [hset]
  have hOk : RcPassStateOk m capOut B0 st0 := by
    refine ⟨hTree.lenP, hTree.lenL, hTree.lenR, by simp [st0], htop_bl_len, htop_bag_len,
      hout_lens.1, hout_lens.2.1, hout_lens.2.2.1, hout_lens.2.2.2.1, hout_lens.2.2.2.2,
      by dsimp only [st0]; wr_omega, ?_, ?_⟩
    · intro x hx
      have hget : (List.range m).getD x 0 = x := by
        rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_range]
      dsimp only [st0]; rw [hget]; wr_omega
    · intro x hx
      dsimp only [st0]
      rw [(htop_eq ⟨x, hx⟩).1, (htop_eq ⟨x, hx⟩).2]
      exact ⟨hW ⟨x, hx⟩, encodeBagRow_pairwise_lt (hW ⟨x, hx⟩)⟩
  -- For every `c : Fin m`, `rcClusterCov Dbin cLeft cRight c = {c}`!
  have hcov_sing : ∀ c : Fin m, rcClusterCov Dbin cLeft cRight c = {c} := by
    intro c; ext x
    rw [mem_rcClusterCov_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hcx, hnl, hnr⟩
      by_contra hne
      -- Climb from `x` to `c`; the node directly below `c` is a child of `c` in `Dbin`, hence `cLeft` or `cRight`!
      obtain ⟨d, hd⟩ := hcx
      have hex_ch : ∃ y : Fin m, Dbin.tree.parent y = some c ∧ Dbin.tree.Ancestor y x := by
        clear hnl hnr
        induction d generalizing x with
        | zero =>
          dsimp only [Function.iterate_zero, id_eq] at hd
          exact absurd (Option.some.inj hd) hne
        | succ d ih =>
          rw [Function.iterate_succ_apply] at hd
          cases hp : Dbin.tree.parent x with
          | none =>
            have hnone : ∀ k, (parentStep Dbin.tree.parent)^[k] none = none := fun k => by
              induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply]; exact ihk
            change (parentStep Dbin.tree.parent)^[d] (Dbin.tree.parent x) = some c at hd
            rw [hp, hnone] at hd; cases hd
          | some p =>
            change (parentStep Dbin.tree.parent)^[d] (Dbin.tree.parent x) = some c at hd
            rw [hp] at hd
            by_cases hpc : p = c
            · subst hpc; exact ⟨x, hp, Dbin.tree.ancestor_refl x⟩
            · obtain ⟨y, hyp, hyx⟩ := ih p hpc hd
              exact ⟨y, hyp, Dbin.tree.ancestor_trans hyx (Dbin.tree.ancestor_of_parent hp)⟩
      obtain ⟨y, hy_par, hyx⟩ := hex_ch
      rcases hDch_cov c y hy_par with hl | hr
      · have hlt : cLeft.getD c.1 m < m := by rw [hl]; exact y.2
        have heq : (⟨cLeft.getD c.1 m, hlt⟩ : Fin m) = y := Fin.ext hl
        exact hnl hlt (heq ▸ hyx)
      · have hlt : cRight.getD c.1 m < m := by rw [hr]; exact y.2
        have heq : (⟨cRight.getD c.1 m, hlt⟩ : Fin m) = y := Fin.ext hr
        exact hnr hlt (heq ▸ hyx)
    · rintro h; subst x
      refine ⟨Dbin.tree.ancestor_refl c, ?_, ?_⟩
      · intro hl hanc
        have hpc := Dbin.tree.ancestor_of_parent (hDparL c.1 c.2 hl)
        have heq := Dbin.tree.ancestor_antisymm hanc hpc
        have hpar_self : Dbin.tree.parent c = some c := by
          have h1 := hDparL c.1 c.2 hl; rw [heq] at h1; exact h1
        obtain ⟨d, hd⟩ := Dbin.tree.reaches_root c
        have hfix : ∀ k, (parentStep Dbin.tree.parent)^[k] (some c) = some c := fun k => by
          induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', ihk]; exact hpar_self
        have hcr := Option.some.inj ((hfix d).symm.trans hd)
        rw [hcr, Dbin.tree.parent_root] at hpar_self; cases hpar_self
      · intro hr hanc
        have hpc := Dbin.tree.ancestor_of_parent (hDparR c.1 c.2 hr)
        have heq := Dbin.tree.ancestor_antisymm hanc hpc
        have hpar_self : Dbin.tree.parent c = some c := by
          have h1 := hDparR c.1 c.2 hr; rw [heq] at h1; exact h1
        obtain ⟨d, hd⟩ := Dbin.tree.reaches_root c
        have hfix : ∀ k, (parentStep Dbin.tree.parent)^[k] (some c) = some c := fun k => by
          induction k with | zero => rfl | succ k ihk => rw [Function.iterate_succ_apply', ihk]; exact hpar_self
        have hcr := Option.some.inj ((hfix d).symm.trans hd)
        rw [hcr, Dbin.tree.parent_root] at hpar_self; cases hpar_self
  refine ⟨hm_pos, hcap, htop_bl_len, htop_bag_len, htop_eq, hTree, hOk,
    by simp [st0]; wr_omega, ⟨Finset.mem_range.mpr Dbin.tree.root.2, hroot_par⟩, ?_⟩
  let bot : ℕ → Fin m := fun c => if h : c < m then ⟨c, h⟩ else ⟨0, hm_pos⟩
  let outNs : ℕ → Finset ℕ := fun c => {c}
  let bt : ℕ → BTree := fun c => BTree.leaf (Dbin.bag (bot c))
  refine ⟨bot, outNs, bt, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hc_lt : c < m := Finset.mem_range.mp hc
    have hbot_eq : bot c = ⟨c, hc_lt⟩ := by simp [bot, hc_lt]
    have hget_on : st0.outNode.getD c 0 = c := by
      dsimp only [st0]; rw [List.getD_eq_getElem _ _ (by simp [hc_lt]), List.getElem_range]
    have hlf := hout_leaves ⟨c, hc_lt⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcov_sing, Finset.mem_singleton, hbot_eq]
    · rw [hbot_eq]; exact (htop_eq ⟨c, hc_lt⟩).1
    · rw [hbot_eq]; exact (htop_eq ⟨c, hc_lt⟩).2
    · intro hl; rw [hbot_eq]; exact hDparL c hc_lt hl
    · intro hr; rw [hbot_eq]; exact hDparR c hc_lt hr
    · rw [hget_on]; dsimp only [outNs, bt]; rw [hbot_eq]
      exact .leaf hc_lt (le_trans (hW ⟨c, hc_lt⟩) (by wr_omega)) hlf.2.2.1 hlf.2.2.2 hlf.1 hlf.2.1
    · dsimp only [bt]; trivial
    · dsimp only [bt, BTree.allVerts]; rw [hbot_eq, hcov_sing, Finset.singleton_biUnion]
    · dsimp only [bt, BTree.rootBag]; rw [hbot_eq]; simp
    · dsimp only [bt, BTree.AllBags]; rw [hbot_eq]; exact ⟨le_trans (hW _) (by wr_omega), hD.1 _⟩
    · intro x hx; rw [hcov_sing, Finset.mem_singleton] at hx; subst x
      dsimp only [bt, BTree.ExistsBag]; rw [hbot_eq]
    · dsimp only [bt, BTree.height]; wr_omega
  · intro c1 _ c2 _ hne; exact Finset.disjoint_singleton.mpr hne
  · ext y; simp [outNs, st0]
  · simp [bt, btreeHeightSum]

/-- **Full round preservation (`rcShallowRound` → `rcShallowLoop`):**
Given `RcLoopInv` with `1 < alive` and word-size headroom, one `rcRoundModel` round satisfies
`RcRoundPre`, reduces `alive` by `≥ (alive + 1) / 6`, and preserves `RcLoopInv`! -/
theorem rcLoopInv_round {ws m capOut B0 capTmp alive : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {Dbin : RootedTD (Fin m)} (hD : Dbin.IsRootedTD G VG)
    (hW : ∀ x : Fin m, (Dbin.bag x).card ≤ B0)
    (hcapTmp : 2 * B0 ≤ capTmp)
    (hws : m * B0 + capOut * (3 * B0) + capTmp + 3 * B0 + 2 * m + 64 < 2 ^ ws)
    {topBL topBag active : List ℕ} {st : RcPassState}
    (hal_gt : 1 < alive)
    (hL : RcLoopInv G VG Dbin capOut B0 topBL topBag alive active st) :
    let res := rcRoundModel m capOut B0 topBL topBag active alive st
    RcRoundPre ws m alive capOut B0 capTmp active topBL topBag st ∧
    res.2.1 ≤ alive ∧ alive + 1 ≤ 6 * (alive - res.2.1) ∧
    RcLoopInv G VG Dbin capOut B0 topBL topBag res.2.1 (res.1 ++ active.drop res.2.1) res.2.2 := by
  intro res
  rcases hL with ⟨r, sumLim, hal1, halm, hact_l, hnd, hgeo, hsum_bd, hI⟩
  wr_set actSet := (active.take alive).toFinset
  have hact_mem : ∀ j < alive, active.getD j m ∈ actSet := fun j hj => by
    rw [List.mem_toFinset]
    have hj_len : j < (active.take alive).length := by rw [List.length_take, Nat.min_eq_left (by wr_omega)]; wr_omega
    have hgt : active[j]'(by wr_omega) = (active.take alive)[j]'hj_len := (List.getElem_take).symm
    rw [List.getD_eq_getElem _ _ (by wr_omega), hgt]
    exact List.getElem_mem hj_len
  have hact_inj : ∀ j1 < alive, ∀ j2 < alive, active.getD j1 m = active.getD j2 m → j1 = j2 := by
    intro j1 h1 j2 h2 heq
    have hl1 : j1 < (active.take alive).length := by rw [List.length_take, Nat.min_eq_left (by wr_omega)]; wr_omega
    have hl2 : j2 < (active.take alive).length := by rw [List.length_take, Nat.min_eq_left (by wr_omega)]; wr_omega
    have hg1 : active.getD j1 m = (active.take alive)[j1]'hl1 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take]
    have hg2 : active.getD j2 m = (active.take alive)[j2]'hl2 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_take]
    rw [hg1, hg2] at heq
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  wr_set r12 := rcRakeStep m st.cPar st.cLeft st.cRight active alive
  wr_set r22 := rcCompressStep m st.cLeft st.cRight active r12.1 r12.2 alive
  have hrk_inv := rcRakeStep_inv hI.hTree hact_mem alive le_rfl
  have hcp_inv := rcCompressStep_inv hI.hTree hact_mem hrk_inv alive le_rfl
  have hshrink := rcMark_shrink_and_reset hI.hTree (by wr_omega) (by wr_omega) hnd rfl
  rcases hrk_inv with ⟨hr1l, hp1l, hout1, h012_1, h1ok1, h2ok1, hne2_1, hcov1⟩
  rcases hcp_inv with ⟨hr2l, hp2l, hout2, hle4, hpres, h1eq, h2eq, h3ok, h4ok, hmax⟩
  -- **Pass 1: Rake application loop induction over `k ≤ alive`**
  let rkIdx (k : ℕ) : Finset ℕ := (Finset.range k).filter fun j => r22.1.getD (active.getD j m) 0 = 2
  let rkElim (k : ℕ) : Finset ℕ := (rkIdx k).image fun j => r22.2.getD (active.getD j m) m
  let rkHLim (k : ℕ) : ℕ → ℕ := fun x =>
    if ∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 2 then r + 2 else r + 1
  have hrk_loop : ∀ k ≤ alive,
      let stk := rcRakeApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st k
      RcCoreInv G VG Dbin capOut B0 topBL topBag (actSet \ rkElim k) (rkHLim k)
        (sumLim + (rkElim k).card * (r + 2)) stk ∧
      stk.cPar = st.cPar ∧
      (∀ x < m, (∀ j < k, r22.1.getD (active.getD j m) 0 = 2 → active.getD j m ≠ x) →
        stk.cLeft.getD x m = st.cLeft.getD x m ∧ stk.cRight.getD x m = st.cRight.getD x m) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : rkElim 0 = ∅ := by simp [rkElim, rkIdx]
      have hh0 : rkHLim 0 = fun _ => r + 1 := by ext x; simp [rkHLim]
      rw [hempty, Finset.sdiff_empty, hh0]
      simp only [Finset.card_empty, Nat.zero_mul, Nat.add_zero]
      exact ⟨hI, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨hIk, hpar_k, hch_k⟩ := ih (by wr_omega)
      wr_set stk := rcRakeApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st k
      wr_set p := active.getD k m
      have hp_a : p ∈ actSet := hact_mem k (by wr_omega)
      have hp_lt : p < m := hI.hTree.sub_m p hp_a
      have hstep_eq : rcRakeApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st (k + 1) =
          if r22.1.getD p 0 = 2 then
            let u := r22.2.getD p m
            let res1 := rcApplyRakeOneModel m capOut B0 (3 * B0) p u stk.nextOut
              stk.cLeft stk.cRight stk.outNode topBL stk.botBL topBag stk.botBag stk.out
            { stk with cLeft := res1.1, cRight := res1.2.1, outNode := res1.2.2.1,
                       out := res1.2.2.2, nextOut := stk.nextOut + 1 }
          else stk := rfl
      rw [hstep_eq]
      by_cases hp2 : r22.1.getD p 0 = 2
      · rw [if_pos hp2]
        obtain ⟨hp2_1, hpart_p⟩ := h2eq p hp_lt hp2
        obtain ⟨hu_a, hup_ne, hpar_u, hlu, hru, hu1_1⟩ := h2ok1 p hp_a hp2_1
        wr_set u := r22.2.getD p m
        have hu_eq : u = r12.2.getD p m := hpart_p
        rw [← hu_eq] at hu_a hup_ne hpar_u hlu hru hu1_1
        have hu_lt : u < m := hI.hTree.sub_m u hu_a
        have hu1_2 : r22.1.getD u 0 = 1 := by rw [(hpres u hu_lt (by wr_omega)).1, hu1_1]
        have hp_not_elim : p ∉ rkElim k := by
          intro hmem
          obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hmem
          obtain ⟨hjk, hj2⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hjk
          have hja := hact_mem j (by wr_omega)
          obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ hja) hj2
          have h1 := (h2ok1 _ hja hj2_1).2.2.2.2.2
          have h1' : r22.1.getD p 0 = 1 := by
            rw [← hju, hjp, (hpres _ (hI.hTree.sub_m _ (h2ok1 _ hja hj2_1).1) (by wr_omega)).1, h1]
          wr_omega
        have hu_not_elim : u ∉ rkElim k := by
          intro hmem
          obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hmem
          obtain ⟨hjk, hj2⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hjk
          have hja := hact_mem j (by wr_omega)
          obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ hja) hj2
          have hpar_j := (h2ok1 _ hja hj2_1).2.2.1
          rw [← hjp, hju, hpar_u] at hpar_j
          have hjk_eq : j = k := hact_inj j (by wr_omega) k (by wr_omega) hpar_j.symm
          wr_omega
        have hp_mem_k : p ∈ actSet \ rkElim k := Finset.mem_sdiff.mpr ⟨hp_a, hp_not_elim⟩
        have hu_mem_k : u ∈ actSet \ rkElim k := Finset.mem_sdiff.mpr ⟨hu_a, hu_not_elim⟩
        have hu_not_proc : ∀ j < k, r22.1.getD (active.getD j m) 0 = 2 → active.getD j m ≠ u := by
          intro j _ hj2 heq; rw [heq] at hj2; wr_omega
        have hch_u_k := hch_k u hu_lt hu_not_proc
        have hhh_u : rkHLim k u = r + 1 := by
          simp only [rkHLim]; rw [if_neg]; rintro ⟨j, _, _, h2⟩; wr_omega
        have hhh_p : rkHLim k p = r + 1 := by
          simp only [rkHLim]; rw [if_neg]; rintro ⟨j, hj, hjp, _⟩
          have := hact_inj j (by wr_omega) k (by wr_omega) hjp; wr_omega
        have hstep := rcCoreInv_rake_one hD hW hIk hp_mem_k hu_mem_k
          (by rw [hpar_k]; exact hpar_u) ⟨by rw [hch_u_k.1]; exact hlu, by rw [hch_u_k.2]; exact hru⟩
          (by wr_omega)
        have hset_eq : (actSet \ rkElim k).erase u = actSet \ rkElim (k + 1) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, rkElim, rkIdx, Finset.mem_image,
            Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨hxu, hxa, hnot⟩
            refine ⟨hxa, ?_⟩
            rintro ⟨j, ⟨hj | rfl, hj2⟩, hjx⟩
            · exact hnot ⟨j, ⟨hj, hj2⟩, hjx⟩
            · exact hxu hjx.symm
          · rintro ⟨hxa, hnot⟩
            refine ⟨fun h => hnot ⟨k, ⟨Or.inr rfl, hp2⟩, h.symm⟩, hxa, ?_⟩
            rintro ⟨j, ⟨hj, hj2⟩, hjx⟩
            exact hnot ⟨j, ⟨Or.inl hj, hj2⟩, hjx⟩
        have hlim_eq : (fun x => if x = p then rkHLim k p + 1 else rkHLim k x) = rkHLim (k + 1) := by
          ext x; simp only [rkHLim]
          by_cases hxp : x = p
          · subst x
            have hex : ∃ j < k + 1, active.getD j m = p ∧ r22.1.getD p 0 = 2 := ⟨k, Nat.lt_succ_self k, rfl, hp2⟩
            rw [if_pos rfl, if_pos hex]
            have hnot : ¬ ∃ j < k, active.getD j m = p ∧ r22.1.getD p 0 = 2 := by
              rintro ⟨j, hj, hjp, _⟩; have := hact_inj j (by wr_omega) k (by wr_omega) hjp; wr_omega
            rw [if_neg hnot]
          · rw [if_neg hxp]
            have hiff : (∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 2) ↔
                (∃ j < k + 1, active.getD j m = x ∧ r22.1.getD x 0 = 2) := by
              constructor
              · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by wr_omega, h1, h2⟩
              · rintro ⟨j, hj, h1, h2⟩
                rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                · exact ⟨j, hlt, h1, h2⟩
                · exact absurd h1.symm hxp
            by_cases h : ∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 2
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        have hrk_ins : rkElim (k + 1) = insert u (rkElim k) := by
          ext x
          simp only [rkElim, rkIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
            Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨j, ⟨hj | rfl, hj2⟩, rfl⟩
            · exact Or.inr ⟨j, ⟨hj, hj2⟩, rfl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨j, ⟨hj, hj2⟩, rfl⟩)
            · exact ⟨k, ⟨Or.inr rfl, hp2⟩, rfl⟩
            · exact ⟨j, ⟨Or.inl hj, hj2⟩, rfl⟩
        have hrk_sum : sumLim + (rkElim k).card * (r + 2) + (rkHLim k p + 1) =
            sumLim + (rkElim (k + 1)).card * (r + 2) := by
          rw [hrk_ins, Finset.card_insert_of_notMem hu_not_elim, hhh_p]; ring
        rw [hset_eq, hlim_eq, hrk_sum] at hstep
        refine ⟨hstep, hpar_k, ?_⟩
        intro x hx hnot
        have hxp : p ≠ x := hnot k (Nat.lt_succ_self k) hp2
        have hprev := hch_k x hx (fun j hj => hnot j (by wr_omega))
        dsimp only [rcApplyRakeOneModel]
        constructor
        · split_ifs
          · rw [List.getD_eq_getElem _ _ (by simp [hIk.hOk.2.1, hx]), List.getElem_set_ne hxp,
              ← List.getD_eq_getElem _ _ (by rw [hIk.hOk.2.1]; exact hx), hprev.1]
          · exact hprev.1
        · split_ifs
          · rw [List.getD_eq_getElem _ _ (by simp [hIk.hOk.2.2.1, hx]), List.getElem_set_ne hxp,
              ← List.getD_eq_getElem _ _ (by rw [hIk.hOk.2.2.1]; exact hx), hprev.2]
          · exact hprev.2
      · rw [if_neg hp2]
        have hset_eq : actSet \ rkElim k = actSet \ rkElim (k + 1) := by
          ext x
          simp only [Finset.mem_sdiff, rkElim, rkIdx, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨hxa, hnot⟩; refine ⟨hxa, ?_⟩
            rintro ⟨j, ⟨hj | rfl, hj2⟩, hjx⟩
            · exact hnot ⟨j, ⟨hj, hj2⟩, hjx⟩
            · exact absurd hj2 hp2
          · rintro ⟨hxa, hnot⟩; refine ⟨hxa, ?_⟩
            rintro ⟨j, ⟨hj, hj2⟩, hjx⟩; exact hnot ⟨j, ⟨Or.inl hj, hj2⟩, hjx⟩
        have hlim_eq : rkHLim k = rkHLim (k + 1) := by
          ext x; simp only [rkHLim]
          have hiff : (∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 2) ↔
              (∃ j < k + 1, active.getD j m = x ∧ r22.1.getD x 0 = 2) := by
            constructor
            · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, by wr_omega, h1, h2⟩
            · rintro ⟨j, hj, h1, h2⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
              · exact ⟨j, hlt, h1, h2⟩
              · rw [← h1] at h2; exact absurd h2 hp2
          by_cases h : ∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 2
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        have hrk_eq : rkElim (k + 1) = rkElim k := by
          ext x
          simp only [rkElim, rkIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
            Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨j, ⟨hj | rfl, hj2⟩, rfl⟩
            · exact ⟨j, ⟨hj, hj2⟩, rfl⟩
            · exact absurd hj2 hp2
          · rintro ⟨j, ⟨hj, hj2⟩, rfl⟩
            exact ⟨j, ⟨Or.inl hj, hj2⟩, rfl⟩
        rw [← hset_eq, ← hlim_eq, hrk_eq]
        refine ⟨hIk, hpar_k, fun x hx hnot => hch_k x hx (fun j hj => hnot j (by wr_omega))⟩
  -- **Pass 2: Compress application loop induction over `k ≤ alive`**
  wr_set st1 := rcRakeApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st alive
  obtain ⟨hI1, hpar1, hch1⟩ := hrk_loop alive le_rfl
  let cpIdx (k : ℕ) : Finset ℕ := (Finset.range k).filter fun j => r22.1.getD (active.getD j m) 0 = 3
  let cpElim (k : ℕ) : Finset ℕ := (cpIdx k).image fun j => r22.2.getD (active.getD j m) m
  let cpHLim (k : ℕ) : ℕ → ℕ := fun x =>
    if r22.1.getD x 0 = 2 ∨ (∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 3) then r + 2 else r + 1
  have hrkHLim_le : ∀ x ∈ actSet \ rkElim alive, rkHLim alive x ≤ cpHLim 0 x := by
    intro x _
    simp only [rkHLim, cpHLim]
    split_ifs with h1 h2
    · exact le_rfl
    · rcases h1 with ⟨_, _, _, h2x⟩; exact absurd (Or.inl h2x) h2
    · wr_omega
    · exact le_rfl
  have hI1' : RcCoreInv G VG Dbin capOut B0 topBL topBag (actSet \ rkElim alive) (cpHLim 0)
      (sumLim + (rkElim alive).card * (r + 2)) st1 :=
    rcCoreInv_mono_hLim hI1 hrkHLim_le
  have hcp_loop : ∀ k ≤ alive,
      let stk := rcCompApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st1 k
      RcCoreInv G VG Dbin capOut B0 topBL topBag ((actSet \ rkElim alive) \ cpElim k) (cpHLim k)
        (sumLim + (rkElim alive).card * (r + 2) + (cpElim k).card * (r + 2)) stk ∧
      (∀ x < m, (∀ j < k, r22.1.getD (active.getD j m) 0 = 3 → active.getD j m ≠ x) →
        stk.cLeft.getD x m = st1.cLeft.getD x m ∧ stk.cRight.getD x m = st1.cRight.getD x m) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : cpElim 0 = ∅ := by simp [cpElim, cpIdx]
      rw [hempty, Finset.sdiff_empty]
      simp only [Finset.card_empty, Nat.zero_mul, Nat.add_zero]
      exact ⟨hI1', fun _ _ _ => ⟨rfl, rfl⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨hIk, hch_k⟩ := ih (by wr_omega)
      wr_set stk := rcCompApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st1 k
      wr_set u := active.getD k m
      have hu_a : u ∈ actSet := hact_mem k (by wr_omega)
      have hu_lt : u < m := hI.hTree.sub_m u hu_a
      have hstep_eq : rcCompApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st1 (k + 1) =
          if r22.1.getD u 0 = 3 then
            let v := r22.2.getD u m
            let res1 := rcApplyCompOneModel m capOut B0 (3 * B0) u v stk.nextOut
              stk.cPar stk.cLeft stk.cRight stk.outNode topBL stk.botBL topBag stk.botBag stk.out
            { cPar := res1.1, cLeft := res1.2.1, cRight := res1.2.2.1, outNode := res1.2.2.2.1,
              botBL := res1.2.2.2.2.1, botBag := res1.2.2.2.2.2.1, out := res1.2.2.2.2.2.2,
              nextOut := stk.nextOut + 1 }
          else stk := rfl
      rw [hstep_eq]
      by_cases hu3 : r22.1.getD u 0 = 3
      · rw [if_pos hu3]
        obtain ⟨hv_a, hvu_ne, huc_u, hpar_v, hr1u, hr1v, hv4⟩ := h3ok u hu_a hu3
        wr_set v := r22.2.getD u m
        have hv_lt : v < m := hI.hTree.sub_m v hv_a
        have hnot_rk : ∀ x, r22.1.getD x 0 ≠ 1 → x ∉ rkElim alive := by
          intro x hx1 hmem
          obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hmem
          obtain ⟨hja_lt, hj2⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hja_lt
          have hja := hact_mem j hja_lt
          obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ hja) hj2
          have h1 := (h2ok1 _ hja hj2_1).2.2.2.2.2
          have h1' : r22.1.getD x 0 = 1 := by
            rw [← hjx, hjp, (hpres _ (hI.hTree.sub_m _ (h2ok1 _ hja hj2_1).1) (by wr_omega)).1, h1]
          exact hx1 h1'
        have hu_not_cp : u ∉ cpElim k := by
          intro hmem
          obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hmem
          obtain ⟨hjk, hj3⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hjk
          have h4 : r22.1.getD (r22.2.getD (active.getD j m) m) 0 = 4 :=
            (h3ok _ (hact_mem j (by wr_omega)) hj3).2.2.2.2.2.2
          rw [hju] at h4; wr_omega
        have hv_not_cp : v ∉ cpElim k := by
          intro hmem
          obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp hmem
          obtain ⟨hjk, hj3⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hjk
          have hpar_j := (h3ok _ (hact_mem j (by wr_omega)) hj3).2.2.2.1
          rw [hjv, hpar_v] at hpar_j
          have hjk_eq : j = k := hact_inj j (by wr_omega) k (by wr_omega) hpar_j.symm
          wr_omega
        have hv4' : r22.1.getD v 0 = 4 := hv4
        have hu_mem_k : u ∈ (actSet \ rkElim alive) \ cpElim k :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu_a, hnot_rk u (by wr_omega)⟩, hu_not_cp⟩
        have hv_mem_k : v ∈ (actSet \ rkElim alive) \ cpElim k :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv_a, hnot_rk v (by wr_omega)⟩, hv_not_cp⟩
        have hu_ch1 : st1.cLeft.getD u m = st.cLeft.getD u m ∧ st1.cRight.getD u m = st.cRight.getD u m :=
          hch1 u hu_lt (fun j _ hj2 heq => by rw [heq] at hj2; wr_omega)
        have hu_chk : stk.cLeft.getD u m = st1.cLeft.getD u m ∧ stk.cRight.getD u m = st1.cRight.getD u m :=
          hch_k u hu_lt (fun j hj _ heq => by have := hact_inj j (by wr_omega) k (by wr_omega) heq; wr_omega)
        have huc_k : rcUniqueChildVal (stk.cLeft.getD u m) (stk.cRight.getD u m) m = v := by
          rw [hu_chk.1, hu_chk.2, hu_ch1.1, hu_ch1.2]; exact huc_u
        have hhh_v : cpHLim k v = r + 1 := by
          simp only [cpHLim]; rw [if_neg]; rintro (h2 | ⟨j, _, _, h3⟩) <;> (change r22.1.getD v 0 = 4 at hv4; wr_omega)
        have hhh_u : cpHLim k u = r + 1 := by
          simp only [cpHLim]; rw [if_neg]; rintro (h2 | ⟨j, hj, hju, _⟩)
          · wr_omega
          · have := hact_inj j (by wr_omega) k (by wr_omega) hju; wr_omega
        have hstep := rcCoreInv_comp_one hD hW hIk hu_mem_k hv_mem_k huc_k (by wr_omega)
        have hset_eq : ((actSet \ rkElim alive) \ cpElim k).erase v = (actSet \ rkElim alive) \ cpElim (k + 1) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, cpElim, cpIdx, Finset.mem_image,
            Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨hxv, hxa, hnot⟩
            refine ⟨hxa, ?_⟩
            rintro ⟨j, ⟨hj | rfl, hj3⟩, hjx⟩
            · exact hnot ⟨j, ⟨hj, hj3⟩, hjx⟩
            · exact hxv hjx.symm
          · rintro ⟨hxa, hnot⟩
            refine ⟨fun h => hnot ⟨k, ⟨Or.inr rfl, hu3⟩, h.symm⟩, hxa, ?_⟩
            rintro ⟨j, ⟨hj, hj3⟩, hjx⟩
            exact hnot ⟨j, ⟨Or.inl hj, hj3⟩, hjx⟩
        have hlim_eq : (fun x => if x = u then cpHLim k u + 1 else cpHLim k x) = cpHLim (k + 1) := by
          ext x; simp only [cpHLim]
          by_cases hxu : x = u
          · subst x
            have hex : r22.1.getD u 0 = 2 ∨ ∃ j < k + 1, active.getD j m = u ∧ r22.1.getD u 0 = 3 :=
              Or.inr ⟨k, Nat.lt_succ_self k, rfl, hu3⟩
            rw [if_pos rfl, if_pos hex]
            have hnot : ¬ (r22.1.getD u 0 = 2 ∨ ∃ j < k, active.getD j m = u ∧ r22.1.getD u 0 = 3) := by
              rintro (h2 | ⟨j, hj, hju, _⟩)
              · wr_omega
              · have := hact_inj j (by wr_omega) k (by wr_omega) hju; wr_omega
            rw [if_neg hnot]
          · rw [if_neg hxu]
            have hiff : (r22.1.getD x 0 = 2 ∨ ∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 3) ↔
                (r22.1.getD x 0 = 2 ∨ ∃ j < k + 1, active.getD j m = x ∧ r22.1.getD x 0 = 3) := by
              constructor
              · rintro (h2 | ⟨j, hj, h1, h3⟩)
                · exact Or.inl h2
                · exact Or.inr ⟨j, by wr_omega, h1, h3⟩
              · rintro (h2 | ⟨j, hj, h1, h3⟩)
                · exact Or.inl h2
                · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                  · exact Or.inr ⟨j, hlt, h1, h3⟩
                  · exact absurd h1.symm hxu
            by_cases h : r22.1.getD x 0 = 2 ∨ ∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 3
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        have hcp_ins : cpElim (k + 1) = insert v (cpElim k) := by
          ext x
          simp only [cpElim, cpIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
            Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨j, ⟨hj | rfl, hj3⟩, rfl⟩
            · exact Or.inr ⟨j, ⟨hj, hj3⟩, rfl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨j, ⟨hj, hj3⟩, rfl⟩)
            · exact ⟨k, ⟨Or.inr rfl, hu3⟩, rfl⟩
            · exact ⟨j, ⟨Or.inl hj, hj3⟩, rfl⟩
        have hcp_sum : sumLim + (rkElim alive).card * (r + 2) + (cpElim k).card * (r + 2) + (cpHLim k u + 1) =
            sumLim + (rkElim alive).card * (r + 2) + (cpElim (k + 1)).card * (r + 2) := by
          rw [hcp_ins, Finset.card_insert_of_notMem hv_not_cp, hhh_u]; ring
        rw [hset_eq, hlim_eq, hcp_sum] at hstep
        refine ⟨hstep, ?_⟩
        intro x hx hnot
        have hxu : u ≠ x := hnot k (Nat.lt_succ_self k) hu3
        have hprev := hch_k x hx (fun j hj => hnot j (by wr_omega))
        dsimp only [rcApplyCompOneModel]
        exact ⟨by rw [List.getD_eq_getElem _ _ (by simp [hIk.hOk.2.1, hx]), List.getElem_set_ne hxu,
            ← List.getD_eq_getElem _ _ (by rw [hIk.hOk.2.1]; exact hx), hprev.1],
          by rw [List.getD_eq_getElem _ _ (by simp [hIk.hOk.2.2.1, hx]), List.getElem_set_ne hxu,
            ← List.getD_eq_getElem _ _ (by rw [hIk.hOk.2.2.1]; exact hx), hprev.2]⟩
      · rw [if_neg hu3]
        have hset_eq : (actSet \ rkElim alive) \ cpElim k = (actSet \ rkElim alive) \ cpElim (k + 1) := by
          ext x
          simp only [Finset.mem_sdiff, cpElim, cpIdx, Finset.mem_image, Finset.mem_filter,
            Finset.mem_range, Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨hxa, hnot⟩; refine ⟨hxa, ?_⟩
            rintro ⟨j, ⟨hj | rfl, hj3⟩, hjx⟩
            · exact hnot ⟨j, ⟨hj, hj3⟩, hjx⟩
            · exact absurd hj3 hu3
          · rintro ⟨hxa, hnot⟩; refine ⟨hxa, ?_⟩
            rintro ⟨j, ⟨hj, hj3⟩, hjx⟩; exact hnot ⟨j, ⟨Or.inl hj, hj3⟩, hjx⟩
        have hlim_eq : cpHLim k = cpHLim (k + 1) := by
          ext x; simp only [cpHLim]
          have hiff : (r22.1.getD x 0 = 2 ∨ ∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 3) ↔
              (r22.1.getD x 0 = 2 ∨ ∃ j < k + 1, active.getD j m = x ∧ r22.1.getD x 0 = 3) := by
            constructor
            · rintro (h2 | ⟨j, hj, h1, h3⟩)
              · exact Or.inl h2
              · exact Or.inr ⟨j, by wr_omega, h1, h3⟩
            · rintro (h2 | ⟨j, hj, h1, h3⟩)
              · exact Or.inl h2
              · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
                · exact Or.inr ⟨j, hlt, h1, h3⟩
                · rw [← h1] at h3; exact absurd h3 hu3
          by_cases h : r22.1.getD x 0 = 2 ∨ ∃ j < k, active.getD j m = x ∧ r22.1.getD x 0 = 3
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        have hcp_eq : cpElim (k + 1) = cpElim k := by
          ext x
          simp only [cpElim, cpIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
            Nat.lt_succ_iff_lt_or_eq]
          constructor
          · rintro ⟨j, ⟨hj | rfl, hj3⟩, rfl⟩
            · exact ⟨j, ⟨hj, hj3⟩, rfl⟩
            · exact absurd hj3 hu3
          · rintro ⟨j, ⟨hj, hj3⟩, rfl⟩
            exact ⟨j, ⟨Or.inl hj, hj3⟩, rfl⟩
        rw [← hset_eq, ← hlim_eq, hcp_eq]
        exact ⟨hIk, fun x hx hnot => hch_k x hx (fun j hj => hnot j (by wr_omega))⟩
  -- Assemble `RcRoundPre`, shrinkage, and `RcLoopInv` for the next round!
  obtain ⟨hI2, _⟩ := hcp_loop alive le_rfl
  wr_set comp := rcCompactStep m active r22.1 r22.2 alive
  have hcomp_sp := rcCompactStep_spec (by wr_omega) hnd (fun j hj => hI.hTree.sub_m _ (hact_mem j hj))
    hr2l hp2l (fun x _ hnot => hout2 x (fun hxm => by
      rw [List.mem_toFinset] at hxm
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hxm
      rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hj
      exact hnot j hj (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [List.getElem_take] using hget)))
    alive le_rfl
  -- Identify `(actSet \ rkElim alive) \ cpElim alive = comp.1.toFinset`!
  have hfinal_set : (actSet \ rkElim alive) \ cpElim alive = comp.1.toFinset := by
    ext x
    have hcmem : x ∈ comp.1 ↔ ∃ j < alive, active.getD j m = x ∧
        (r22.1.getD x 0 = 0 ∨ r22.1.getD x 0 = 2 ∨ r22.1.getD x 0 = 3) := hcomp_sp.2.1 x
    rw [Finset.mem_sdiff, Finset.mem_sdiff, show (x ∈ comp.1.toFinset) ↔ x ∈ comp.1 from List.mem_toFinset, hcmem]
    have hmem_iff : ∀ y, y ∈ actSet ↔ ∃ j < alive, active.getD j m = y := fun y => by
      rw [List.mem_toFinset]
      constructor
      · intro hy; obtain ⟨j, hj, hg⟩ := List.getElem_of_mem hy
        rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hj
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [List.getElem_take] using hg⟩
      · rintro ⟨j, hj, rfl⟩; exact List.mem_toFinset.mp (hact_mem j hj)
    have hrk_iff : x ∈ rkElim alive ↔ x ∈ actSet ∧ r22.1.getD x 0 = 1 := by
      simp only [rkElim, rkIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨j, ⟨hj, hj2⟩, hjx⟩
        have hja := hact_mem j hj
        obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ hja) hj2
        obtain ⟨hua, _, _, _, _, hu1⟩ := h2ok1 _ hja hj2_1
        rw [← hjp, hjx] at hua hu1
        exact ⟨hua, by rw [(hpres x (hI.hTree.sub_m x hua) (by wr_omega)).1, hu1]⟩
      · rintro ⟨hxa, hx1⟩
        have hx1_1 := h1eq x (hI.hTree.sub_m x hxa) hx1
        obtain ⟨_, _, hpx_lt, hp2_1, hpp⟩ := h1ok1 x hxa hx1_1
        have hpa := hI.hTree.par_mem x hxa hpx_lt
        obtain ⟨j, hj, hjp⟩ := (hmem_iff _).mp hpa
        have hp2_2 : r22.1.getD (active.getD j m) 0 = 2 := by
          rw [hjp, (hpres _ hpx_lt (by wr_omega)).1, hp2_1]
        refine ⟨j, ⟨hj, hp2_2⟩, ?_⟩
        rw [hjp, (hpres _ hpx_lt (by wr_omega)).2, hpp]
    have hcp_iff : x ∈ cpElim alive ↔ x ∈ actSet ∧ r22.1.getD x 0 = 4 := by
      simp only [cpElim, cpIdx, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨j, ⟨hj, hj3⟩, hjx⟩
        have hja := hact_mem j hj
        obtain ⟨hva, _, _, _, _, _, hv4⟩ := h3ok _ hja hj3
        rw [hjx] at hva hv4; exact ⟨hva, hv4⟩
      · rintro ⟨hxa, hx4⟩
        obtain ⟨_, hpa, hp3, hpp⟩ := h4ok x hxa hx4
        obtain ⟨j, hj, hjp⟩ := (hmem_iff _).mp hpa
        exact ⟨j, ⟨hj, by rwa [hjp]⟩, by rwa [hjp]⟩
    rw [hrk_iff, hcp_iff]
    constructor
    · rintro ⟨⟨hxa, hne1⟩, hne4⟩
      obtain ⟨j, hj, hjx⟩ := (hmem_iff x).mp hxa
      have hle : r22.1.getD x 0 ≤ 4 := hle4 x (hI.hTree.sub_m x hxa)
      have h1 : r22.1.getD x 0 ≠ 1 := fun h => hne1 ⟨hxa, h⟩
      have h4 : r22.1.getD x 0 ≠ 4 := fun h => hne4 ⟨hxa, h⟩
      exact ⟨j, hj, hjx, by wr_omega⟩
    · rintro ⟨j, hj, hjx, h023⟩
      have hxa : x ∈ actSet := (hmem_iff x).mpr ⟨j, hj, hjx⟩
      exact ⟨⟨hxa, fun h => by wr_omega⟩, fun h => by wr_omega⟩
  have hcomp_len : comp.1.length ≤ alive := (rcCompactStep_lengths m active r22.1 r22.2 hr2l hp2l alive).1
  have hact'_len : (comp.1 ++ active.drop comp.1.length).length = m := by
    rw [List.length_append, List.length_drop, hact_l]; wr_omega
  have hact'_take : (comp.1 ++ active.drop comp.1.length).take comp.1.length = comp.1 := by
    rw [List.take_left]
  -- Prove `RcRoundPre`!
  have hRPre : RcRoundPre ws m alive capOut B0 capTmp active topBL topBag st := by
    refine ⟨by wr_omega, hact_l, hI.htop_bl_len, hI.htop_bag_len,
      fun x hx => by rw [(hI.htop_eq ⟨x, hx⟩).1, (hI.htop_eq ⟨x, hx⟩).2]; exact ⟨hW _, encodeBagRow_pairwise_lt (hW _)⟩,
      hI.hOk, hI.hTree.bounds, fun i hi => hI.hTree.sub_m _ (hact_mem i hi),
      ?_, ?_, hshrink.2.2.2.1, hshrink.2.2.2.2, hcapTmp, hws⟩
    · intro i hi hi2
      have hia := hact_mem i hi
      have hi_lt := hI.hTree.sub_m _ hia
      obtain ⟨hi2_1, hpart_i⟩ := h2eq _ hi_lt hi2
      obtain ⟨hua, hup_ne, _, _, _, _⟩ := h2ok1 _ hia hi2_1
      have hIi := (hrk_loop i (by wr_omega)).1
      -- `active[i]` and `partner[active[i]]` are both still in `actSet \ rkElim i`, so `card ≥ 2`, hence `nextOut < capOut`!
      have h2card : 2 ≤ (actSet \ rkElim i).card := by
        have hp_in : active.getD i m ∈ actSet \ rkElim i := by
          refine Finset.mem_sdiff.mpr ⟨hia, ?_⟩
          intro hmem
          obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hmem
          obtain ⟨hji, hj2⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hji
          obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ (hact_mem j (by wr_omega))) hj2
          have h1 := (h2ok1 _ (hact_mem j (by wr_omega)) hj2_1).2.2.2.2.2
          have h1' : r22.1.getD (active.getD i m) 0 = 1 := by
            rw [← hju, hjp, (hpres _ (hI.hTree.sub_m _ (h2ok1 _ (hact_mem j (by wr_omega)) hj2_1).1) (by wr_omega)).1, h1]
          have hi2' : r22.1.getD (active.getD i m) 0 = 2 := hi2
          wr_omega
        have hu_in : r22.2.getD (active.getD i m) m ∈ actSet \ rkElim i := by
          refine Finset.mem_sdiff.mpr ⟨hpart_i ▸ hua, ?_⟩
          intro hmem
          obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hmem
          obtain ⟨hji, hj2⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hji
          obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ (hact_mem j (by wr_omega))) hj2
          have hpar_j := (h2ok1 _ (hact_mem j (by wr_omega)) hj2_1).2.2.1
          have hpar_i := (h2ok1 _ hia hi2_1).2.2.1
          rw [← hjp, hju, hpart_i, hpar_i] at hpar_j
          have := hact_inj j (by wr_omega) i hi hpar_j.symm; wr_omega
        exact Finset.one_lt_card.mpr ⟨_, hp_in, _, hu_in, by rw [hpart_i]; exact hup_ne.symm⟩
      refine ⟨hI.hTree.sub_m _ (hpart_i ▸ hua), by rw [hpart_i]; exact hup_ne.symm, ?_⟩
      change (rcRakeApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st i).nextOut < capOut
      have hnx := hIi.hnext; have hcp := hI.hcap; wr_omega
    · intro i hi hi3
      have hia := hact_mem i hi
      have hi3' : r22.1.getD (active.getD i m) 0 = 3 := hi3
      obtain ⟨hva, hvu_ne, _, hpar_v, _, _, hv4⟩ := h3ok _ hia hi3
      have hIi := (hcp_loop i (by wr_omega)).1
      have hnot_rk : ∀ x, r22.1.getD x 0 ≠ 1 → x ∉ rkElim alive := by
        intro x hx1 hmem
        obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hmem
        obtain ⟨hja_lt, hj2⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_range] at hja_lt
        obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ (hact_mem j hja_lt)) hj2
        have h1 := (h2ok1 _ (hact_mem j hja_lt) hj2_1).2.2.2.2.2
        have h1' : r22.1.getD x 0 = 1 := by
          rw [← hjx, hjp, (hpres _ (hI.hTree.sub_m _ (h2ok1 _ (hact_mem j hja_lt) hj2_1).1) (by wr_omega)).1, h1]
        exact hx1 h1'
      have hu_in : active.getD i m ∈ (actSet \ rkElim alive) \ cpElim i := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hia, hnot_rk _ (by wr_omega)⟩, ?_⟩
        intro hmem; obtain ⟨j, hj, hju⟩ := Finset.mem_image.mp hmem
        obtain ⟨hji, hj3⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_range] at hji
        have h4 : r22.1.getD (r22.2.getD (active.getD j m) m) 0 = 4 :=
          (h3ok _ (hact_mem j (by wr_omega)) hj3).2.2.2.2.2.2
        rw [hju] at h4; wr_omega
      have hv_in : r22.2.getD (active.getD i m) m ∈ (actSet \ rkElim alive) \ cpElim i := by
        have hv4' : r22.1.getD (r22.2.getD (active.getD i m) m) 0 = 4 := hv4
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hva, hnot_rk _ (by wr_omega)⟩, ?_⟩
        intro hmem; obtain ⟨j, hj, hjv⟩ := Finset.mem_image.mp hmem
        obtain ⟨hji, hj3⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_range] at hji
        have hpar_j := (h3ok _ (hact_mem j (by wr_omega)) hj3).2.2.2.1
        rw [hjv, hpar_v] at hpar_j
        have := hact_inj j (by wr_omega) i hi hpar_j.symm; wr_omega
      have h2card : 2 ≤ ((actSet \ rkElim alive) \ cpElim i).card :=
        Finset.one_lt_card.mpr ⟨_, hu_in, _, hv_in, hvu_ne.symm⟩
      refine ⟨hI.hTree.sub_m _ hva, hvu_ne.symm, ?_⟩
      change (rcCompApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st1 i).nextOut < capOut
      have hnx := hIi.hnext; have hcp := hI.hcap; wr_omega
  -- Next `RcLoopInv` at round `r + 1`!
  wr_set sumLim' := sumLim + (rkElim alive).card * (r + 2) + (cpElim alive).card * (r + 2)
  have hI2_final : RcCoreInv G VG Dbin capOut B0 topBL topBag
      ((comp.1 ++ active.drop comp.1.length).take comp.1.length).toFinset (fun _ => (r + 1) + 1) sumLim'
      (rcCompApplyLoopModel m capOut B0 active r22.1 r22.2 topBL topBag st1 alive) := by
    rw [hact'_take, ← hfinal_set]
    exact rcCoreInv_mono_hLim hI2 fun x _ => by simp only [cpHLim]; split_ifs <;> wr_omega
  have hsh1 : comp.1.length + ((actSet.filter fun p => r22.1.getD p 0 = 2).card +
      (actSet.filter fun u => r22.1.getD u 0 = 3).card) = alive := hshrink.1
  have hsh2 : 6 * ((actSet.filter fun p => r22.1.getD p 0 = 2).card +
      (actSet.filter fun u => r22.1.getD u 0 = 3).card) ≥ alive + 1 := hshrink.2.1
  have hgeo' : 6 ^ (r + 1) * comp.1.length ≤ 5 ^ (r + 1) * m :=
    rc_geo_step hgeo (by wr_omega)
  have hcard_elim : comp.1.length + (rkElim alive).card + (cpElim alive).card = alive := by
    have hact_card : actSet.card = alive := by
      rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left (by wr_omega)]
    have hcomp_card : comp.1.toFinset.card = comp.1.length := List.toFinset_card_of_nodup hcomp_sp.1
    have hrk_sub : rkElim alive ⊆ actSet := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hja_lt, hj2⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hja_lt
      have hja := hact_mem j hja_lt
      obtain ⟨hj2_1, hjp⟩ := h2eq _ (hI.hTree.sub_m _ hja) hj2
      rw [hjp]; exact (h2ok1 _ hja hj2_1).1
    have hcp_sub : cpElim alive ⊆ actSet \ rkElim alive := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hja_lt, hj3⟩ := Finset.mem_filter.mp hj
      rw [Finset.mem_range] at hja_lt
      have hja := hact_mem j hja_lt
      obtain ⟨hva, _, _, _, _, _, hv4⟩ := h3ok _ hja hj3
      refine Finset.mem_sdiff.mpr ⟨hva, fun hmem => ?_⟩
      obtain ⟨j', hj', hj'x⟩ := Finset.mem_image.mp hmem
      obtain ⟨hj'lt, hj'2⟩ := Finset.mem_filter.mp hj'
      rw [Finset.mem_range] at hj'lt
      have hj'a := hact_mem j' hj'lt
      obtain ⟨hj'2_1, hj'p⟩ := h2eq _ (hI.hTree.sub_m _ hj'a) hj'2
      have h1 := (h2ok1 _ hj'a hj'2_1).2.2.2.2.2
      have hv4' : r22.1.getD (r22.2.getD (active.getD j m) m) 0 = 4 := hv4
      have h1' : r22.1.getD (r22.2.getD (active.getD j m) m) 0 = 1 := by
        rw [← hj'x, hj'p, (hpres _ (hI.hTree.sub_m _ (h2ok1 _ hj'a hj'2_1).1) (by wr_omega)).1, h1]
      wr_omega
    have h1 := Finset.card_sdiff_add_card_eq_card hrk_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hcp_sub
    rw [hfinal_set, hcomp_card] at h2
    wr_omega
  have hsum_bd' : sumLim' + (r + 1 + 8) * comp.1.length ≤ 9 * m := by
    have h76 : 7 * comp.1.length ≤ 6 * alive := by wr_omega
    have hdist : sumLim' + (r + 1 + 8) * comp.1.length =
        sumLim + (comp.1.length + (rkElim alive).card + (cpElim alive).card) * (r + 2) + 7 * comp.1.length := by
      dsimp only [sumLim']; ring
    have hr8 : (r + 8) * alive = alive * (r + 2) + 6 * alive := by ring
    rw [hdist, hcard_elim]; wr_omega
  dsimp only [res, rcRoundModel]
  exact ⟨hRPre, hcomp_len, by wr_omega,
    ⟨r + 1, sumLim', hshrink.2.2.1, by wr_omega, hact'_len, by rw [hact'_take]; exact hcomp_sp.1, hgeo', hsum_bd', hI2_final⟩⟩

end InitAndRound

end MinorDecomp.Dyn
