module

public import MinorDecomp.Grid.ApexGridBfs
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 1b Word-RAM procedures for `[KPS, Lemma 5.7]`

This file builds on `MinorDecomp.Grid.ApexGridBfs` to implement and verify `agPruneAndFind`,
`agCollectStar`, `agSelectRows`, and the Phase 1 module `agTreeMod`.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Procedure 4: `agPruneAndFind` -/

/-- Reverse-BFS pass computing `hasLeaf`, `childHas`, and propagated `repLeaf`, followed by a
forward scan returning the first `v ∈ bfsOrd[0 .. s - 1]` with `leafDeg[v] + childHas[v] ≥ d`,
or `n` if every vertex in `S_apex` has degree `< d` in the pruned tree. -/
wram_def agPruneAndFind (bfsOrd, s, r0, par, leafDeg, childHas, hasLeaf, repLeaf, d, n) {
  t := 0
  v := 0
  ld := 0
  ch := 0
  pv := 0
  while t < s {
    v := mem[bfsOrd + (s - 1 - t)]
    ld := mem[leafDeg + v]
    ch := mem[childHas + v]
    if 0 < ld + ch {
      mem[hasLeaf + v] := 1
      if v == r0 {
        skip
      } else {
        pv := mem[par + v]
        mem[childHas + pv] := mem[childHas + pv] + 1
        mem[repLeaf + pv] := mem[repLeaf + v]
      }
    }
    t := t + 1
  }
  i := 0
  deg := 0
  while i < s {
    v := mem[bfsOrd + i]
    deg := mem[leafDeg + v] + mem[childHas + v]
    if deg < d {
      skip
    } else {
      return v
    }
    i := i + 1
  }
  return n
}

/-- Reverse-BFS loop invariant for `agPruneAndFind` after `t ≤ s` steps. -/
def AgPruneInv (T₀ : RootedTree) (n numY : ℕ) (Q : List ℕ) (attach : ℕ → ℕ)
    (lDeg cHas hLeaf rLeaf : List ℕ) (t : ℕ) : Prop :=
  cHas.length = n ∧ hLeaf.length = n ∧ rLeaf.length = n ∧
  let proc : Finset ℕ := (Q.drop (Q.length - t)).toFinset
  (∀ v ∈ T₀.nodes, v ∈ proc →
    (hLeaf.getD v 0 = 1 ↔ ∃ idx < numY, T₀.isAnc v (attach idx)) ∧
    (hLeaf.getD v 0 = 0 ∨ hLeaf.getD v 0 = 1) ∧
    (hLeaf.getD v 0 = 1 → rLeaf.getD v 0 < numY ∧ T₀.isAnc v (attach (rLeaf.getD v 0)))) ∧
  (∀ v ∈ T₀.nodes, v ∉ proc →
    hLeaf.getD v 0 = 0 ∧
    (0 < lDeg.getD v 0 + cHas.getD v 0 → rLeaf.getD v 0 < numY ∧ T₀.isAnc v (attach (rLeaf.getD v 0)))) ∧
  (∀ v ∈ T₀.nodes,
    cHas.getD v 0 = ({c ∈ T₀.children v | c ∈ proc ∧ ∃ idx < numY, T₀.isAnc c (attach idx)}).card)

/-- Specification of `agPruneAndFind`. -/
def agPruneAndFindSpec (w : ℕ) :
    Spec (RootedTree × ℕ × ℕ × ℕ × List ℕ × (ℕ → ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (T₀, n, numY, d, Q, attach, lDeg, rLeaf0, par) args =>
    ⨆ (bfsOrdA : ℕ) (parA : ℕ) (ldA : ℕ) (chA : ℕ) (hlA : ℕ) (rlA : ℕ),
    ⌜args = [bfsOrdA, Q.length, T₀.root, parA, ldA, chA, hlA, rlA, d, n] ∧
      Q.Nodup ∧ 1 ≤ Q.length ∧ Q.toFinset = T₀.nodes ∧ T₀.nodes ⊆ Finset.range n ∧
      par.length = n ∧ lDeg.length = n ∧ rLeaf0.length = n ∧
      (∀ v ∈ T₀.nodes, par.getD v 0 = T₀.par v) ∧
      (∀ a b, a < b → b < Q.length → T₀.depth (Q.getD a 0) ≤ T₀.depth (Q.getD b 0)) ∧
      (∀ idx < numY, attach idx ∈ T₀.nodes) ∧
      (∀ v ∈ T₀.nodes, lDeg.getD v 0 = ((Finset.range numY).filter fun idx => attach idx = v).card) ∧
      (∀ v ∈ T₀.nodes, 0 < lDeg.getD v 0 → rLeaf0.getD v 0 < numY ∧ attach (rLeaf0.getD v 0) = v) ∧
      numY + n + d + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0) *
      Assn.list parA par *
      Assn.list ldA lDeg *
      Assn.list chA (List.replicate n 0) *
      Assn.list hlA (List.replicate n 0) *
      Assn.list rlA rLeaf0
  post := fun (T₀, n, numY, d, Q, attach, lDeg, _, par) args res =>
    ⨆ (bfsOrdA : ℕ) (parA : ℕ) (ldA : ℕ) (chA : ℕ) (hlA : ℕ) (rlA : ℕ)
      (cHas : List ℕ) (hLeaf : List ℕ) (rLeaf : List ℕ),
    ⌜args = [bfsOrdA, Q.length, T₀.root, parA, ldA, chA, hlA, rlA, d, n] ∧
      cHas.length = n ∧ hLeaf.length = n ∧ rLeaf.length = n ∧
      (∀ v ∈ T₀.nodes,
        (hLeaf.getD v 0 = 1 ↔ ∃ idx < numY, T₀.isAnc v (attach idx)) ∧
        (hLeaf.getD v 0 = 0 ∨ hLeaf.getD v 0 = 1) ∧
        (hLeaf.getD v 0 = 1 → rLeaf.getD v 0 < numY ∧ T₀.isAnc v (attach (rLeaf.getD v 0))) ∧
        cHas.getD v 0 = ({c ∈ T₀.children v | ∃ idx < numY, T₀.isAnc c (attach idx)}).card) ∧
      ((res < n ∧ res ∈ T₀.nodes ∧ d ≤ lDeg.getD res 0 + cHas.getD res 0) ∨
       (res = n ∧ ∀ v ∈ T₀.nodes, lDeg.getD v 0 + cHas.getD v 0 < d))⌝ *
      Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0) *
      Assn.list parA par *
      Assn.list ldA lDeg *
      Assn.list chA cHas *
      Assn.list hlA hLeaf *
      Assn.list rlA rLeaf

def agPruneAndFindCost (n : ℕ) : ℕ := 125 * n + 80

private def AgPruneLoopInv (T₀ : RootedTree) (n numY : ℕ) (Q : List ℕ) (attach : ℕ → ℕ)
    (lDeg cHas hLeaf rLeaf : List ℕ) (t : ℕ) : Prop :=
  t ≤ Q.length ∧ AgPruneInv T₀ n numY Q attach lDeg cHas hLeaf rLeaf t

private def AgFindLoopInv (Q lDeg cHas : List ℕ) (d i : ℕ) : Prop :=
  i ≤ Q.length ∧ ∀ k < i, lDeg.getD (Q.getD k 0) 0 + cHas.getD (Q.getD k 0) 0 < d

theorem agPruneAndFind_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some agPruneAndFind) :
    Meets w prog f ((agPruneAndFindSpec w).withCost fun x _ => agPruneAndFindCost x.2.1) := by
  sep_enter ⟨T₀, n, numY, d, Q, attach, lDeg, rLeaf0, par⟩
    with hQnd hQpos hQset hTsub hparL hldL hrl0L hparEq hmono hattMem hldEq hrl0Spec hfitW hw1
  have hQle_n : Q.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hQnd, hQset]
    exact (Finset.card_le_card hTsub).trans (by simp)
  have hQ_len_n : (Q ++ List.replicate (n - Q.length) 0).length = n := by
    rw [List.length_append, List.length_replicate]; wr_omega
  have hchild_idx_gt : ∀ {a b : ℕ}, a < Q.length → b < Q.length →
      Q.getD b 0 ∈ T₀.children (Q.getD a 0) → a < b := by
    intro a b ha hb hc
    have hpar := ((T₀.mem_children_iff).mp hc).2.2
    have hne := ((T₀.mem_children_iff).mp hc).2.1
    have hcmem := ((T₀.mem_children_iff).mp hc).1
    have hdp := T₀.depth_par _ hcmem hne
    rw [hpar] at hdp
    by_contra hle
    rcases eq_or_lt_of_le (show b ≤ a by wr_omega) with rfl | hlt
    · wr_omega
    · have := hmono b a hlt ha; wr_omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hinv0 : AgPruneLoopInv T₀ n numY Q attach lDeg (List.replicate n 0) (List.replicate n 0) rLeaf0 0 := by
    refine ⟨Nat.zero_le _, by simp, by simp, hrl0L, ?_, ?_, ?_⟩
    · intro v _ hv; simp at hv
    · intro v hv _
      refine ⟨getD_replicate_zero, fun hpos => ?_⟩
      rw [getD_replicate_zero, Nat.add_zero] at hpos
      have ⟨hlt, heq⟩ := hrl0Spec v hv hpos
      exact ⟨hlt, heq.symm ▸ T₀.isAnc_refl v⟩
    · intro v _; rw [getD_replicate_zero]; simp
  sep_while
    (fun (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let cHas := st.1; let hLeaf := st.2.1; let rLeaf := st.2.2.1
      let t := st.2.2.2.1; let v_ := st.2.2.2.2.1; let ld_ := st.2.2.2.2.2.1
      let ch_ := st.2.2.2.2.2.2.1; let pv_ := st.2.2.2.2.2.2.2
      ⟨[bfsOrdA, Q.length, T₀.root, parA, ldA, chA, hlA, rlA, d, n, t, v_, ld_, ch_, pv_, 0, 0],
       AgPruneLoopInv T₀ n numY Q attach lDeg cHas hLeaf rLeaf t,
       80 * (Q.length - t) + 35 * Q.length + 30,
       [Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0),
        Assn.list parA par,
        Assn.list ldA lDeg,
        Assn.list chA cHas,
        Assn.list hlA hLeaf,
        Assn.list rlA rLeaf]⟩)
    (fun st => Q.length - st.2.2.2.1)
    from (List.replicate n 0, List.replicate n 0, rLeaf0, 0, 0, 0, 0, 0)
    with ⟨cHas, hLeaf, rLeaf, t, v_, ld_, ch_, pv_⟩
  · have ht_lt : t < Q.length := by wr_omega
    wr_set k0 := Q.length - 1 - t
    have hk0 : k0 < Q.length := by wr_omega
    have hv_get : (Q ++ List.replicate (n - Q.length) 0)[k0]'(by rw [hQ_len_n]; wr_omega) = Q[k0]'hk0 :=
      List.getElem_append_left hk0
    sep_step -- v
    wr_set v0 := Q[k0]'hk0
    have hv_eq : v = v0 := by rw [hv]; exact hv_get
    clear hv; subst v
    have hv0_mem : v0 ∈ T₀.nodes := by rw [← hQset, List.mem_toFinset]; exact List.getElem_mem hk0
    have hv0_lt : v0 < n := Finset.mem_range.mp (hTsub hv0_mem)
    have hcHasL : cHas.length = n := hinv.2.1
    have hhLeafL : hLeaf.length = n := hinv.2.2.1
    have hrLeafL : rLeaf.length = n := hinv.2.2.2.1
    have hdrop_succ : (Q.drop (Q.length - (t + 1))).toFinset = insert v0 (Q.drop (Q.length - t)).toFinset := by
      have hidx : Q.length - (t + 1) = k0 := by wr_omega
      have hidx2 : k0 + 1 = Q.length - t := by wr_omega
      rw [hidx, List.drop_eq_getElem_cons hk0, List.toFinset_cons, hidx2]
    have hv0_not_proc : v0 ∉ (Q.drop (Q.length - t)).toFinset := by
      intro hmem
      rcases List.getElem_of_mem (List.mem_toFinset.mp hmem) with ⟨j, hj, hEq⟩
      rw [List.getElem_drop] at hEq
      have hEq' : Q[Q.length - t + j]'(by rw [List.length_drop] at hj; wr_omega) = Q[k0]'hk0 := hEq
      have hidx_eq := (List.Nodup.getElem_inj_iff hQnd).mp hEq'
      wr_omega
    have hch_in_proc : ∀ c ∈ T₀.children v0, c ∈ (Q.drop (Q.length - t)).toFinset := by
      intro c hc
      have hcQ : c ∈ Q := List.mem_toFinset.mp (hQset.symm ▸ ((T₀.mem_children_iff).mp hc).1)
      rcases List.getElem_of_mem hcQ with ⟨kc, hkc, rfl⟩
      have hlt_k : k0 < kc := by
        apply hchild_idx_gt hk0 hkc
        rw [List.getD_eq_getElem _ _ hk0, List.getD_eq_getElem _ _ hkc]; exact hc
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨kc - (Q.length - t), by rw [List.length_drop]; wr_omega, by rw [List.getElem_drop]; congr 1; wr_omega⟩
    have hch_eq_all : {c ∈ T₀.children v0 | c ∈ (Q.drop (Q.length - t)).toFinset ∧ ∃ idx < numY, T₀.isAnc c (attach idx)} =
        {c ∈ T₀.children v0 | ∃ idx < numY, T₀.isAnc c (attach idx)} := by
      ext c; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hch_in_proc c h1, h3⟩⟩
    have hanc_iff : (0 < lDeg.getD v0 0 + cHas.getD v0 0) ↔ (∃ idx < numY, T₀.isAnc v0 (attach idx)) := by
      rw [hldEq v0 hv0_mem, hinv.2.2.2.2.2.2 v0 hv0_mem, hch_eq_all]
      constructor
      · intro hpos
        by_cases h1 : 0 < ((Finset.range numY).filter fun idx => attach idx = v0).card
        · obtain ⟨idx, hidx⟩ := Finset.card_pos.mp h1
          rw [Finset.mem_filter, Finset.mem_range] at hidx
          exact ⟨idx, hidx.1, hidx.2.symm ▸ T₀.isAnc_refl v0⟩
        · have h2 : 0 < ({c ∈ T₀.children v0 | ∃ idx < numY, T₀.isAnc c (attach idx)}).card := by wr_omega
          obtain ⟨c, hc⟩ := Finset.card_pos.mp h2
          rw [Finset.mem_filter] at hc
          rcases hc.2 with ⟨idx, hidx, hanc⟩
          have hc_par := (T₀.mem_children_iff).mp hc.1
          exact ⟨idx, hidx, T₀.isAnc_trans (hattMem idx hidx) (hc_par.2.2 ▸ T₀.isAnc_par hc_par.1 hc_par.2.1) hanc⟩
      · rintro ⟨idx, hidx, hanc⟩
        by_cases hEq : v0 = attach idx
        · have : idx ∈ (Finset.range numY).filter fun i => attach i = v0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, hEq.symm⟩
          have := Finset.card_pos.mpr ⟨idx, this⟩; wr_omega
        · have hsub_ch : ∃ c ∈ T₀.children v0, T₀.isAnc c (attach idx) := by
            have hgo : ∀ (fuel : ℕ) (x : ℕ), x ∈ T₀.nodes → T₀.depth x ≤ fuel →
                T₀.isAncFuel fuel v0 x → v0 ≠ x → ∃ c ∈ T₀.children v0, T₀.isAnc c x := by
              intro fuel; induction fuel with
              | zero => intro x _ _ hf hne; rcases hf with rfl; exact (hne rfl).elim
              | succ m ih =>
                intro x hx hd hf hne
                rcases hf with rfl | ⟨hxne, hfp⟩
                · exact (hne rfl).elim
                · by_cases hpv : v0 = T₀.par x
                  · exact ⟨x, (T₀.mem_children_iff).mpr ⟨hx, hxne, hpv.symm⟩, T₀.isAnc_refl x⟩
                  · have hpm := T₀.par_mem x hx hxne
                    have hdp := T₀.depth_par x hx hxne
                    obtain ⟨c, hc, hca⟩ := ih (T₀.par x) hpm (by wr_omega) hfp hpv
                    exact ⟨c, hc, T₀.isAnc_of_isAnc_par hx hxne hca⟩
            exact hgo (T₀.depth (attach idx)) (attach idx) (hattMem idx hidx) (le_refl _) hanc hEq
          obtain ⟨c, hc, hca⟩ := hsub_ch
          have : c ∈ {c ∈ T₀.children v0 | ∃ idx < numY, T₀.isAnc c (attach idx)} :=
            Finset.mem_filter.mpr ⟨hc, ⟨idx, hidx, hca⟩⟩
          have := Finset.card_pos.mpr ⟨c, this⟩; wr_omega
    have hld_le : lDeg.getD v0 0 ≤ numY := by
      rw [hldEq v0 hv0_mem]; exact (Finset.card_filter_le _ _).trans (by simp)
    have hch_le : cHas.getD v0 0 ≤ n := by
      rw [hinv.2.2.2.2.2.2 v0 hv0_mem]
      have hsub : {c ∈ T₀.children v0 | c ∈ (Q.drop (Q.length - t)).toFinset ∧ ∃ idx < numY, T₀.isAnc c (attach idx)} ⊆ T₀.nodes :=
        fun c hc => ((T₀.mem_children_iff).mp (Finset.mem_filter.mp hc).1).1
      exact ((Finset.card_le_card hsub).trans (Finset.card_le_card hTsub)).trans (by simp)
    have hld_v0 : lDeg[v0]'(by wr_omega) = lDeg.getD v0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hch_v0 : cHas[v0]'(by wr_omega) = cHas.getD v0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hsum_w : lDeg[v0]'(by wr_omega) + cHas[v0]'(by wr_omega) < 2 ^ w := by
      rw [hld_v0, hch_v0]; wr_omega
    sep_step; sep_step
    sep_step -- if 0 < ld + ch
    · have hpos_v0 : 0 < lDeg.getD v0 0 + cHas.getD v0 0 := by rw [← hld_v0, ← hch_v0]; wr_omega
      have hv0_has : ∃ idx < numY, T₀.isAnc v0 (attach idx) := hanc_iff.mp hpos_v0
      have hv0_rep := (hinv.2.2.2.2.2.1 v0 hv0_mem hv0_not_proc).2 hpos_v0
      sep_step; sep_step -- seq_assoc, mem[hasLeaf + v0] := 1
      sep_step -- if v0 == r0
      · have hv0_r0 : v0 = T₀.root := by wr_omega
        sep_run
        refine ⟨by wr_omega, hcHasL, by simp [hhLeafL], hrLeafL, ?_, ?_, ?_⟩
        · intro w hw hwp
          rw [hdrop_succ, Finset.mem_insert] at hwp
          rcases hwp with rfl | hw_old
          · rw [getD_set_self_ag (by wr_omega)]
            exact ⟨by simp [hv0_has], Or.inr rfl, fun _ => hv0_rep⟩
          · have hne : w ≠ v0 := fun h => hv0_not_proc (h ▸ hw_old)
            rw [getD_set_ne_ag (by rw [hhLeafL]; exact Finset.mem_range.mp (hTsub hw)) hne.symm]
            exact hinv.2.2.2.2.1 w hw hw_old
        · intro w hw hwnp
          rw [hdrop_succ, Finset.mem_insert] at hwnp
          push Not at hwnp
          rw [getD_set_ne_ag (by rw [hhLeafL]; exact Finset.mem_range.mp (hTsub hw)) (Ne.symm hwnp.1)]
          exact hinv.2.2.2.2.2.1 w hw hwnp.2
        · intro w hw
          rw [hdrop_succ, hinv.2.2.2.2.2.2 w hw]
          congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hc, hc_old, hca⟩; exact ⟨hc, Or.inr hc_old, hca⟩
          · rintro ⟨hc, rfl | hc_old, hca⟩
            · exact (((T₀.mem_children_iff).mp hc).2.1 hv0_r0).elim
            · exact ⟨hc, hc_old, hca⟩
      · have hv0_ne_r0 : v0 ≠ T₀.root := by wr_omega
        have hpv_mem : T₀.par v0 ∈ T₀.nodes := T₀.par_mem v0 hv0_mem hv0_ne_r0
        have hpv_lt : T₀.par v0 < n := Finset.mem_range.mp (hTsub hpv_mem)
        have hv0_ch_pv : v0 ∈ T₀.children (T₀.par v0) := (T₀.mem_children_iff).mpr ⟨hv0_mem, hv0_ne_r0, rfl⟩
        have hpv_not_proc : T₀.par v0 ∉ insert v0 (Q.drop (Q.length - t)).toFinset := by
          rw [Finset.mem_insert]; push Not
          refine ⟨fun h => by have := T₀.depth_par v0 hv0_mem hv0_ne_r0; rw [h] at this; wr_omega, fun hm => ?_⟩
          rcases List.getElem_of_mem (List.mem_toFinset.mp hm) with ⟨j, hj, hEq⟩
          rw [List.getElem_drop] at hEq
          have hlt := hchild_idx_gt (a := Q.length - t + j) (b := k0) (by rw [List.length_drop] at hj; wr_omega) hk0 (by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_drop] at hj; wr_omega), hEq,
                List.getD_eq_getElem _ _ hk0]; exact hv0_ch_pv)
          wr_omega
        have hpv_ch_lt : cHas.getD (T₀.par v0) 0 < n := by
          rw [hinv.2.2.2.2.2.2 _ hpv_mem]
          have hsub : {c ∈ T₀.children (T₀.par v0) | c ∈ (Q.drop (Q.length - t)).toFinset ∧ ∃ idx < numY, T₀.isAnc c (attach idx)} ⊂ T₀.nodes :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨fun c hc => ((T₀.mem_children_iff).mp (Finset.mem_filter.mp hc).1).1,
               fun hEq => hv0_not_proc (Finset.mem_filter.mp (hEq.symm ▸ hv0_mem)).2.1⟩
          calc _ < T₀.nodes.card := Finset.card_lt_card hsub
            _ ≤ (Finset.range n).card := Finset.card_le_card hTsub
            _ = n := Finset.card_range n
        have hpv_val : par[v0]'(by wr_omega) = T₀.par v0 := by
          rw [← hparEq v0 hv0_mem, List.getD_eq_getElem _ _ (by wr_omega)]
        have hpv_lt_ch : par[v0]'(by wr_omega) < cHas.length := by rw [hpv_val]; wr_omega
        have hpv_lt_rl : par[v0]'(by wr_omega) < rLeaf.length := by rw [hpv_val]; wr_omega
        have hpv_ch_w : cHas[par[v0]'(by wr_omega)]'hpv_lt_ch + 1 < 2 ^ w := by
          simp only [hpv_val, ← List.getD_eq_getElem _ 0 (by wr_omega : T₀.par v0 < cHas.length)]; wr_omega
        have hpv_ne_v0 : T₀.par v0 ≠ v0 := fun h => by
          have := T₀.depth_par v0 hv0_mem hv0_ne_r0; rw [h] at this; wr_omega
        sep_run
        refine ⟨by wr_omega, by simp [hcHasL], by simp [hhLeafL], by simp [hrLeafL], ?_, ?_, ?_⟩
        · intro w hw hwp
          have hw_ne_pv : w ≠ T₀.par v0 := fun h => hpv_not_proc (h ▸ hdrop_succ ▸ hwp)
          rw [hdrop_succ, Finset.mem_insert] at hwp
          rcases hwp with rfl | hw_old
          · simp only [hpv_val, getD_set_self_ag (by wr_omega : v0 < hLeaf.length),
                getD_set_ne_ag (by wr_omega : v0 < rLeaf.length) hpv_ne_v0]
            exact ⟨by simp [hv0_has], Or.inr trivial, fun _ => hv0_rep⟩
          · have hne : w ≠ v0 := fun h => hv0_not_proc (h ▸ hw_old)
            simp only [hpv_val, getD_set_ne_ag (by rw [hhLeafL]; exact Finset.mem_range.mp (hTsub hw)) hne.symm,
                getD_set_ne_ag (by rw [hrLeafL]; exact Finset.mem_range.mp (hTsub hw)) hw_ne_pv.symm]
            exact hinv.2.2.2.2.1 w hw hw_old
        · intro w hw hwnp
          rw [hdrop_succ, Finset.mem_insert] at hwnp
          push Not at hwnp
          simp only [hpv_val, getD_set_ne_ag (by rw [hhLeafL]; exact Finset.mem_range.mp (hTsub hw)) (Ne.symm hwnp.1)]
          refine ⟨(hinv.2.2.2.2.2.1 w hw hwnp.2).1, fun hpos => ?_⟩
          by_cases hwpv : w = T₀.par v0
          · subst hwpv
            rw [getD_set_self_ag (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega : v0 < rLeaf.length)]
            exact ⟨hv0_rep.1, T₀.isAnc_trans (hattMem _ hv0_rep.1) (T₀.isAnc_par hv0_mem hv0_ne_r0) hv0_rep.2⟩
          · rw [getD_set_ne_ag (by rw [hcHasL]; exact Finset.mem_range.mp (hTsub hw)) (Ne.symm hwpv)] at hpos
            rw [getD_set_ne_ag (by rw [hrLeafL]; exact Finset.mem_range.mp (hTsub hw)) (Ne.symm hwpv)]
            exact (hinv.2.2.2.2.2.1 w hw hwnp.2).2 hpos
        · intro w hw
          rw [hdrop_succ]
          by_cases hwpv : w = T₀.par v0
          · subst hwpv
            simp only [hpv_val, getD_set_self_ag (by wr_omega : T₀.par v0 < cHas.length),
                ← List.getD_eq_getElem _ 0 (by wr_omega : T₀.par v0 < cHas.length),
                hinv.2.2.2.2.2.2 _ hpv_mem]
            have hset_ins : {c ∈ T₀.children (T₀.par v0) | c ∈ insert v0 (Q.drop (Q.length - t)).toFinset ∧ ∃ idx < numY, T₀.isAnc c (attach idx)} =
                insert v0 {c ∈ T₀.children (T₀.par v0) | c ∈ (Q.drop (Q.length - t)).toFinset ∧ ∃ idx < numY, T₀.isAnc c (attach idx)} := by
              ext c; simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨hc, rfl | hc_old, hca⟩; exact Or.inl rfl; exact Or.inr ⟨hc, hc_old, hca⟩
              · rintro (rfl | ⟨hc, hc_old, hca⟩); exact ⟨hv0_ch_pv, Or.inl rfl, hv0_has⟩; exact ⟨hc, Or.inr hc_old, hca⟩
            rw [hset_ins, Finset.card_insert_of_notMem fun hm => hv0_not_proc (Finset.mem_filter.mp hm).2.1]
          · simp only [hpv_val, getD_set_ne_ag (by rw [hcHasL]; exact Finset.mem_range.mp (hTsub hw)) (Ne.symm hwpv),
                hinv.2.2.2.2.2.2 w hw]
            congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hc, hc_old, hca⟩; exact ⟨hc, Or.inr hc_old, hca⟩
            · rintro ⟨hc, rfl | hc_old, hca⟩
              · exact (hwpv ((T₀.mem_children_iff).mp hc).2.2.symm).elim
              · exact ⟨hc, hc_old, hca⟩
    · have hzero_v0 : ¬ (0 < lDeg.getD v0 0 + cHas.getD v0 0) := by rw [← hld_v0, ← hch_v0]; wr_omega
      have hv0_no : ¬ ∃ idx < numY, T₀.isAnc v0 (attach idx) := fun hex => hzero_v0 (hanc_iff.mpr hex)
      sep_step; sep_step
      refine ⟨by wr_omega, hcHasL, hhLeafL, hrLeafL, ?_, ?_, ?_⟩
      · intro w hw hwp
        rw [hdrop_succ, Finset.mem_insert] at hwp
        rcases hwp with rfl | hw_old
        · have h0 := (hinv.2.2.2.2.2.1 v0 hv0_mem hv0_not_proc).1
          rw [h0]; exact ⟨by simp [hv0_no], Or.inl rfl, fun h => by wr_omega⟩
        · exact hinv.2.2.2.2.1 w hw hw_old
      · intro w hw hwnp
        rw [hdrop_succ, Finset.mem_insert] at hwnp
        push Not at hwnp
        exact hinv.2.2.2.2.2.1 w hw hwnp.2
      · intro w hw
        rw [hdrop_succ, hinv.2.2.2.2.2.2 w hw]
        congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hc, hc_old, hca⟩; exact ⟨hc, Or.inr hc_old, hca⟩
        · rintro ⟨hc, rfl | hc_old, hca⟩
          · exact (hv0_no hca).elim
          · exact ⟨hc, hc_old, hca⟩
  · have ht_eq : t = Q.length := by have := hinv.1; wr_omega
    subst t
    have hcHasL : cHas.length = n := hinv.2.1
    have hhLeafL : hLeaf.length = n := hinv.2.2.1
    have hrLeafL : rLeaf.length = n := hinv.2.2.2.1
    have hdrop_all : (Q.drop (Q.length - Q.length)).toFinset = T₀.nodes := by simp [hQset]
    have hpost_tree : ∀ v ∈ T₀.nodes,
        (hLeaf.getD v 0 = 1 ↔ ∃ idx < numY, T₀.isAnc v (attach idx)) ∧
        (hLeaf.getD v 0 = 0 ∨ hLeaf.getD v 0 = 1) ∧
        (hLeaf.getD v 0 = 1 → rLeaf.getD v 0 < numY ∧ T₀.isAnc v (attach (rLeaf.getD v 0))) ∧
        cHas.getD v 0 = ({c ∈ T₀.children v | ∃ idx < numY, T₀.isAnc c (attach idx)}).card := by
      intro v hv
      have h1 := hinv.2.2.2.2.1 v hv (hdrop_all.symm ▸ hv)
      have h2 := hinv.2.2.2.2.2.2 v hv
      rw [hdrop_all] at h2
      have hfilt : {c ∈ T₀.children v | c ∈ T₀.nodes ∧ ∃ idx < numY, T₀.isAnc c (attach idx)} =
          {c ∈ T₀.children v | ∃ idx < numY, T₀.isAnc c (attach idx)} := by
        ext c; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, ((T₀.mem_children_iff).mp h1).1, h3⟩⟩
      rw [hfilt] at h2
      exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
    sep_step; sep_step -- i := 0, deg := 0
    sep_while
      (fun (st : ℕ × ℕ × ℕ) =>
        let i := st.1; let vi := st.2.1; let degi := st.2.2
        ⟨[bfsOrdA, Q.length, T₀.root, parA, ldA, chA, hlA, rlA, d, n, Q.length, vi, ld_, ch_, pv_, i, degi],
         AgFindLoopInv Q lDeg cHas d i,
         35 * (Q.length - i) + 15,
         [Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0),
          Assn.list parA par,
          Assn.list ldA lDeg,
          Assn.list chA cHas,
          Assn.list hlA hLeaf,
          Assn.list rlA rLeaf]⟩)
      (fun st => Q.length - st.1)
      from (0, v_, 0)
      with ⟨i, vi, degi⟩
    · have hi_lt : i < Q.length := by wr_omega
      have hv_get : (Q ++ List.replicate (n - Q.length) 0)[i]'(by rw [hQ_len_n]; wr_omega) = Q[i]'hi_lt :=
        List.getElem_append_left hi_lt
      sep_step -- v
      wr_set v0 := Q[i]'hi_lt
      have hv_eq : v = v0 := by rw [hv]; exact hv_get
      clear hv; subst v
      have hv0_mem : v0 ∈ T₀.nodes := by rw [← hQset, List.mem_toFinset]; exact List.getElem_mem hi_lt
      have hv0_lt : v0 < n := Finset.mem_range.mp (hTsub hv0_mem)
      have hld_le : lDeg.getD v0 0 ≤ numY := by
        rw [hldEq v0 hv0_mem]; exact (Finset.card_filter_le _ _).trans (by simp)
      have hch_le : cHas.getD v0 0 ≤ n := by
        rw [(hpost_tree v0 hv0_mem).2.2.2]
        have hsub : {c ∈ T₀.children v0 | ∃ idx < numY, T₀.isAnc c (attach idx)} ⊆ T₀.nodes :=
          fun c hc => ((T₀.mem_children_iff).mp (Finset.mem_filter.mp hc).1).1
        exact ((Finset.card_le_card hsub).trans (Finset.card_le_card hTsub)).trans (by simp)
      have hld_eq_v0 : lDeg[v0]'(by wr_omega) = lDeg.getD v0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hch_eq_v0 : cHas[v0]'(by wr_omega) = cHas.getD v0 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hdeg_lt_w : lDeg[v0]'(by wr_omega) + cHas[v0]'(by wr_omega) < 2 ^ w := by rw [hld_eq_v0, hch_eq_v0]; wr_omega
      sep_step -- deg
      sep_step -- if deg < d
      · have hdeg_lt_d : lDeg.getD v0 0 + cHas.getD v0 0 < d := by rw [← hld_eq_v0, ← hch_eq_v0]; wr_omega
        sep_run
        refine ⟨by wr_omega, fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hinv_1.2 k hlt
        · rw [List.getD_eq_getElem _ _ hi_lt]; exact hdeg_lt_d
      · have hdeg_ge_d : d ≤ lDeg.getD v0 0 + cHas.getD v0 0 := by rw [← hld_eq_v0, ← hch_eq_v0]; wr_omega
        have hret_ok : (v0 < n ∧ v0 ∈ T₀.nodes ∧ d ≤ lDeg.getD v0 0 + cHas.getD v0 0) ∨
            (v0 = n ∧ ∀ v ∈ T₀.nodes, lDeg.getD v 0 + cHas.getD v 0 < d) :=
          Or.inl ⟨hv0_lt, hv0_mem, hdeg_ge_d⟩
        sep_step -- return v0
    · have hi_eq : i = Q.length := by have := hinv_1.1; wr_omega
      subst i
      have hret_ok : (n < n ∧ n ∈ T₀.nodes ∧ d ≤ lDeg.getD n 0 + cHas.getD n 0) ∨
          (n = n ∧ ∀ v ∈ T₀.nodes, lDeg.getD v 0 + cHas.getD v 0 < d) :=
        Or.inr ⟨rfl, fun v hv => by
          have hvQ : v ∈ Q := List.mem_toFinset.mp (hQset.symm ▸ hv)
          rcases List.getElem_of_mem hvQ with ⟨k, hk, rfl⟩
          have hqk := hinv_1.2 k hk
          rwa [List.getD_eq_getElem _ _ hk] at hqk⟩
      sep_step -- return n
  · unfold agPruneAndFindCost; push_cast; wr_omega

/-! ## Procedure 5: `agCollectStar` -/

/-- Given high-degree vertex `u ∈ T₀.nodes` with `leafDeg[u] + childHas[u] ≥ p4`, collect `p4`
distinct children of `u` in the pruned tree `T` into `starLeaf[0 .. p4 - 1]` and
`starChild[0 .. p4 - 1]` (`n` sentinel = direct leaf child attached to `u`). -/
wram_def agCollectStar (u, r0, bfsOrd, s, par, hasLeaf, repLeaf, attach, numY, p4, n, starLeaf, starChild) {
  cnt := 0
  idx := 0
  while idx < numY {
    if cnt < p4 {
      if mem[attach + idx] == u {
        mem[starLeaf + cnt] := idx
        mem[starChild + cnt] := n
        cnt := cnt + 1
      }
    }
    idx := idx + 1
  }
  t := 0
  c := 0
  while t < s {
    if cnt < p4 {
      c := mem[bfsOrd + t]
      if c == r0 {
        skip
      } else {
        if mem[par + c] == u {
          if mem[hasLeaf + c] == 1 {
            mem[starLeaf + cnt] := mem[repLeaf + c]
            mem[starChild + cnt] := c
            cnt := cnt + 1
          }
        }
      }
    }
    t := t + 1
  }
  return 0
}

/-- Postcondition property for the collected `p4` star children of `u`. -/
def ValidStarList (T₀ : RootedTree) (n numY p4 u : ℕ) (attArr sLeaf sChild : List ℕ) (cnt : ℕ) : Prop :=
  sLeaf.length = p4 ∧ sChild.length = p4 ∧ cnt ≤ p4 ∧
  (∀ j < cnt, sLeaf.getD j 0 < numY ∧
    ((sChild.getD j 0 = n ∧ attArr.getD (sLeaf.getD j 0) 0 = u) ∨
     (sChild.getD j 0 ∈ T₀.children u ∧ T₀.isAnc (sChild.getD j 0) (attArr.getD (sLeaf.getD j 0) 0)))) ∧
  (∀ j₁ < cnt, ∀ j₂ < cnt, j₁ ≠ j₂ →
    sLeaf.getD j₁ 0 ≠ sLeaf.getD j₂ 0 ∧
    (sChild.getD j₁ 0 < n → sChild.getD j₂ 0 < n → sChild.getD j₁ 0 ≠ sChild.getD j₂ 0))

/-- Specification of `agCollectStar`. -/
def agCollectStarSpec (w : ℕ) :
    Spec (RootedTree × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (T₀, n, numY, p4, u, Q, par, hLeaf, rLeaf, attArr) args =>
    ⨆ (bfsOrdA : ℕ) (parA : ℕ) (hlA : ℕ) (rlA : ℕ) (attA : ℕ) (slA : ℕ) (scA : ℕ),
    ⌜args = [u, T₀.root, bfsOrdA, Q.length, parA, hlA, rlA, attA, numY, p4, n, slA, scA] ∧
      Q.Nodup ∧ Q.toFinset = T₀.nodes ∧ T₀.nodes ⊆ Finset.range n ∧ u ∈ T₀.nodes ∧
      par.length = n ∧ hLeaf.length = n ∧ rLeaf.length = n ∧ attArr.length = numY ∧
      (∀ v ∈ T₀.nodes, par.getD v 0 = T₀.par v) ∧
      (∀ idx < numY, attArr.getD idx 0 ∈ T₀.nodes) ∧
      (∀ v ∈ T₀.nodes,
        (hLeaf.getD v 0 = 1 ↔ ∃ idx < numY, T₀.isAnc v (attArr.getD idx 0)) ∧
        (hLeaf.getD v 0 = 1 → rLeaf.getD v 0 < numY ∧ T₀.isAnc v (attArr.getD (rLeaf.getD v 0) 0))) ∧
      p4 ≤ ((Finset.range numY).filter fun idx => attArr.getD idx 0 = u).card +
           ({c ∈ T₀.children u | ∃ idx < numY, T₀.isAnc c (attArr.getD idx 0)}).card ∧
      numY + n + p4 + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0) *
      Assn.list parA par *
      Assn.list hlA hLeaf *
      Assn.list rlA rLeaf *
      Assn.list attA attArr *
      Assn.list slA (List.replicate p4 0) *
      Assn.list scA (List.replicate p4 0)
  post := fun (T₀, n, numY, p4, u, Q, par, hLeaf, rLeaf, attArr) args res =>
    ⨆ (bfsOrdA : ℕ) (parA : ℕ) (hlA : ℕ) (rlA : ℕ) (attA : ℕ) (slA : ℕ) (scA : ℕ)
      (sLeaf : List ℕ) (sChild : List ℕ),
    ⌜args = [u, T₀.root, bfsOrdA, Q.length, parA, hlA, rlA, attA, numY, p4, n, slA, scA] ∧ res = 0 ∧
      ValidStarList T₀ n numY p4 u attArr sLeaf sChild p4⌝ *
      Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0) *
      Assn.list parA par *
      Assn.list hlA hLeaf *
      Assn.list rlA rLeaf *
      Assn.list attA attArr *
      Assn.list slA sLeaf *
      Assn.list scA sChild

def agCollectStarCost (numY n : ℕ) : ℕ := 50 * numY + 70 * n + 80

private def AgStarLoop1Inv (T₀ : RootedTree) (n numY p4 u : ℕ) (attArr sLeaf sChild : List ℕ) (cnt idx : ℕ) : Prop :=
  idx ≤ numY ∧
  cnt = min p4 ((Finset.range idx).filter fun i => attArr.getD i 0 = u).card ∧
  ValidStarList T₀ n numY p4 u attArr sLeaf sChild cnt ∧
  (∀ j < cnt, sLeaf.getD j 0 < idx ∧ sChild.getD j 0 = n)

private def AgStarLoop2Inv (T₀ : RootedTree) (n numY p4 u leafCnt : ℕ)
    (Q attArr sLeaf sChild : List ℕ) (cnt t : ℕ) : Prop :=
  t ≤ Q.length ∧
  cnt = min p4 (leafCnt + ({c ∈ (Q.take t).toFinset | c ∈ T₀.children u ∧ ∃ idx < numY, T₀.isAnc c (attArr.getD idx 0)}).card) ∧
  ValidStarList T₀ n numY p4 u attArr sLeaf sChild cnt ∧
  (∀ j < cnt, sChild.getD j 0 < n → sChild.getD j 0 ∈ (Q.take t).toFinset)

set_option maxHeartbeats 800000 in
theorem agCollectStar_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some agCollectStar) :
    Meets w prog f ((agCollectStarSpec w).withCost fun x _ => agCollectStarCost x.2.2.1 x.2.1) := by
  sep_enter ⟨T₀, n, numY, p4, u, Q, par, hLeaf, rLeaf, attArr⟩
    with hQnd hQset hTsub huT hparL hhlL hrlL hattL hparEq hattMem hhlSpec hp4Le hfitW hw1
  have hQle_n : Q.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hQnd, hQset]
    exact (Finset.card_le_card hTsub).trans (by simp)
  have hQ_len_n : (Q ++ List.replicate (n - Q.length) 0).length = n := by
    rw [List.length_append, List.length_replicate]; wr_omega
  sep_step; sep_step -- cnt := 0, idx := 0
  sep_while
    (fun (st : List ℕ × List ℕ × ℕ × ℕ) =>
      let sLeaf := st.1; let sChild := st.2.1; let cnt := st.2.2.1; let idx := st.2.2.2
      ⟨[u, T₀.root, bfsOrdA, Q.length, parA, hlA, rlA, attA, numY, p4, n, slA, scA, cnt, idx, 0, 0],
       AgStarLoop1Inv T₀ n numY p4 u attArr sLeaf sChild cnt idx,
       45 * (numY - idx) + 65 * Q.length + 35,
       [Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0),
        Assn.list parA par,
        Assn.list hlA hLeaf,
        Assn.list rlA rLeaf,
        Assn.list attA attArr,
        Assn.list slA sLeaf,
        Assn.list scA sChild]⟩)
    (fun st => numY - st.2.2.2)
    from (List.replicate p4 0, List.replicate p4 0, 0, 0)
    with ⟨sLeaf, sChild, cnt, idx⟩
  · have hidx_lt : idx < numY := by wr_omega
    have hcnt_eq := hinv.2.1
    have hval := hinv.2.2.1
    have hslL : sLeaf.length = p4 := hval.1
    have hscL : sChild.length = p4 := hval.2.1
    sep_step -- if cnt < p4
    · sep_step -- if mem[attach + idx] == u
      · have hatt_eq : attArr.getD idx 0 = u := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        sep_run
        refine ⟨by wr_omega, ?_, ?_, ?_⟩
        · rw [filter_range_succ_pos (fun i => attArr.getD i 0 = u) hatt_eq]; wr_omega
        · refine ⟨by simp [hslL], by simp [hscL], by wr_omega, fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt),
                  getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt)]
              exact hval.2.2.2.1 j hlt
            · rw [getD_set_self_ag (by wr_omega), getD_set_self_ag (by wr_omega)]
              exact ⟨hidx_lt, Or.inl ⟨rfl, hatt_eq⟩⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with h1 | rfl <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2 | rfl
            · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h1),
                  getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2),
                  getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h1),
                  getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2)]
              exact hval.2.2.2.2 j₁ h1 j₂ h2 hne
            · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h1),
                  getD_set_self_ag (by wr_omega),
                  getD_set_self_ag (by wr_omega)]
              exact ⟨Nat.ne_of_lt (hinv.2.2.2 j₁ h1).1, fun _ h => by wr_omega⟩
            · rw [getD_set_self_ag (by wr_omega),
                  getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2),
                  getD_set_self_ag (by wr_omega)]
              exact ⟨Nat.ne_of_gt (hinv.2.2.2 j₂ h2).1, fun h _ => by wr_omega⟩
            · exact (hne rfl).elim
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt),
                getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt)]
            exact ⟨Nat.lt_succ_of_lt (hinv.2.2.2 j hlt).1, (hinv.2.2.2 j hlt).2⟩
          · rw [getD_set_self_ag (by wr_omega), getD_set_self_ag (by wr_omega)]
            exact ⟨Nat.lt_succ_self _, rfl⟩
      · have hatt_ne : attArr.getD idx 0 ≠ u := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        sep_run
        refine ⟨by wr_omega, ?_, hval, fun j hj => ⟨Nat.lt_succ_of_lt (hinv.2.2.2 j hj).1, (hinv.2.2.2 j hj).2⟩⟩
        rw [filter_range_succ_neg (fun i => attArr.getD i 0 = u) hatt_ne]; exact hinv.2.1
    · sep_run
      refine ⟨by wr_omega, ?_, hval, fun j hj => ⟨Nat.lt_succ_of_lt (hinv.2.2.2 j hj).1, (hinv.2.2.2 j hj).2⟩⟩
      have hle := filter_range_mono_card (fun i => attArr.getD i 0 = u) idx
      wr_omega
  · have hidx_eq : idx = numY := by have := hinv.1; wr_omega
    subst idx
    wr_set leafCnt := ((Finset.range numY).filter fun i => attArr.getD i 0 = u).card
    have hcnt1_eq : cnt = min p4 leafCnt := hinv.2.1
    sep_step; sep_step -- t := 0, c := 0
    sep_while
      (fun (st : List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
        let sLeaf' := st.1; let sChild' := st.2.1; let cnt' := st.2.2.1; let t := st.2.2.2.1; let ci := st.2.2.2.2
        ⟨[u, T₀.root, bfsOrdA, Q.length, parA, hlA, rlA, attA, numY, p4, n, slA, scA, cnt', numY, t, ci],
         AgStarLoop2Inv T₀ n numY p4 u leafCnt Q attArr sLeaf' sChild' cnt' t,
         65 * (Q.length - t) + 15,
         [Assn.list bfsOrdA (Q ++ List.replicate (n - Q.length) 0),
          Assn.list parA par,
          Assn.list hlA hLeaf,
          Assn.list rlA rLeaf,
          Assn.list attA attArr,
          Assn.list slA sLeaf',
          Assn.list scA sChild']⟩)
      (fun st => Q.length - st.2.2.2.1)
      from (sLeaf, sChild, cnt, 0, 0)
      with ⟨sLeaf', sChild', cnt', t, ci⟩
    · have ht_lt : t < Q.length := by wr_omega
      have hcnt'_eq := hinv_1.2.1
      have hval := hinv_1.2.2.1
      have hslL : sLeaf'.length = p4 := hval.1
      have hscL : sChild'.length = p4 := hval.2.1
      have htake_succ : (Q.take (t + 1)).toFinset = insert (Q[t]'ht_lt) (Q.take t).toFinset := by
        ext x
        simp only [List.mem_toFinset, Finset.mem_insert, List.take_succ_eq_append_getElem ht_lt,
          List.mem_append, List.mem_singleton, or_comm]
      have hQt_not : Q[t]'ht_lt ∉ (Q.take t).toFinset := by
        intro hmem; rcases List.getElem_of_mem (List.mem_toFinset.mp hmem) with ⟨j, hj, hEq⟩
        rw [List.getElem_take] at hEq
        have := (List.Nodup.getElem_inj_iff hQnd).mp hEq
        rw [List.length_take] at hj; wr_omega
      have hc_get : (Q ++ List.replicate (n - Q.length) 0)[t]'(by rw [hQ_len_n]; wr_omega) = Q[t]'ht_lt :=
        List.getElem_append_left ht_lt
      sep_step -- if cnt' < p4
      · sep_step -- seq_assoc
        sep_step -- c := mem[bfsOrd + t]
        wr_set c0 := Q[t]'ht_lt
        have hc_eq : c = c0 := by rw [hc]; exact hc_get
        clear hc; subst hc_eq
        have hc0_mem : c0 ∈ T₀.nodes := by rw [← hQset, List.mem_toFinset]; exact List.getElem_mem ht_lt
        have hc0_lt : c0 < n := Finset.mem_range.mp (hTsub hc0_mem)
        sep_step -- if c0 == r0
        · have hc0_r0 : c0 = T₀.root := by wr_omega
          sep_run
          refine ⟨by wr_omega, ?_, hval, fun j hj hlt => by
            rw [htake_succ]; exact Finset.mem_insert_of_mem (hinv_1.2.2.2 j hj hlt)⟩
          rw [htake_succ, Finset.filter_insert]
          have hnot : ¬ (c0 ∈ T₀.children u ∧ ∃ idx < numY, T₀.isAnc c0 (attArr.getD idx 0)) :=
            fun h => ((T₀.mem_children_iff).mp h.1).2.1 hc0_r0
          simp only [hnot, ↓reduceIte]; exact hinv_1.2.1
        · have hc0_ne_r0 : c0 ≠ T₀.root := by wr_omega
          sep_step -- if mem[par + c0] == u
          · have hpar_c0 : T₀.par c0 = u := by
              rw [← hparEq c0 hc0_mem, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
            have hc0_ch : c0 ∈ T₀.children u := (T₀.mem_children_iff).mpr ⟨hc0_mem, hc0_ne_r0, hpar_c0⟩
            sep_step -- if mem[hasLeaf + c0] == 1
            · have hhl1 : hLeaf.getD c0 0 = 1 := by
                rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
              have hanc_ex : ∃ idx < numY, T₀.isAnc c0 (attArr.getD idx 0) := (hhlSpec c0 hc0_mem).1.mp hhl1
              have hrep := (hhlSpec c0 hc0_mem).2 hhl1
              sep_run
              refine ⟨by wr_omega, ?_, ?_, ?_⟩
              · rw [htake_succ, Finset.filter_insert]
                simp only [hc0_ch, hanc_ex, and_self, ↓reduceIte]
                rw [Finset.card_insert_of_notMem fun hm => hQt_not (Finset.mem_filter.mp hm).1]
                wr_omega
              · refine ⟨by simp [hslL], by simp [hscL], by wr_omega, fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ hne => ?_⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
                  · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt)]
                    exact hval.2.2.2.1 j hlt
                  · rw [getD_set_self_ag (by wr_omega), getD_set_self_ag (by wr_omega),
                        ← List.getD_eq_getElem _ 0 (by wr_omega : c0 < rLeaf.length)]
                    exact ⟨hrep.1, Or.inr ⟨hc0_ch, hrep.2⟩⟩
                · have hfresh : ∀ j < cnt', sLeaf'.getD j 0 ≠ rLeaf.getD c0 0 ∧ (sChild'.getD j 0 < n → sChild'.getD j 0 ≠ c0) := by
                    intro j hj
                    have hne_c : sChild'.getD j 0 < n → sChild'.getD j 0 ≠ c0 := fun hlt heq =>
                      hQt_not (heq ▸ hinv_1.2.2.2 j hj hlt)
                    refine ⟨fun hEq => ?_, hne_c⟩
                    rcases (hval.2.2.2.1 j hj).2 with ⟨_, hatt_u⟩ | ⟨hcj, hanc_j⟩
                    · rw [hEq] at hatt_u
                      have hmem_sub : u ∈ T₀.subtree c0 := (T₀.mem_subtree_iff).mpr ⟨huT, hatt_u ▸ hrep.2⟩
                      exact T₀.not_mem_subtree_child hc0_ch hmem_sub
                    · have hcj_lt : sChild'.getD j 0 < n := Finset.mem_range.mp (hTsub ((T₀.mem_children_iff).mp hcj).1)
                      have hsub1 : attArr.getD (rLeaf.getD c0 0) 0 ∈ T₀.subtree (sChild'.getD j 0) :=
                        (T₀.mem_subtree_iff).mpr ⟨hattMem _ hrep.1, hEq ▸ hanc_j⟩
                      have hsub2 : attArr.getD (rLeaf.getD c0 0) 0 ∈ T₀.subtree c0 :=
                        (T₀.mem_subtree_iff).mpr ⟨hattMem _ hrep.1, hrep.2⟩
                      exact Finset.disjoint_left.mp (T₀.subtree_child_disjoint hcj hc0_ch (hne_c hcj_lt)) hsub1 hsub2
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with h1 | rfl <;>
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2 | rfl
                  · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h1),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h1),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2)]
                    exact hval.2.2.2.2 j₁ h1 j₂ h2 hne
                  · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h1),
                        getD_set_self_ag (by wr_omega),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h1),
                        getD_set_self_ag (by wr_omega),
                        ← List.getD_eq_getElem _ 0 (by wr_omega : c0 < rLeaf.length)]
                    exact ⟨(hfresh j₁ h1).1, fun hlt _ => (hfresh j₁ h1).2 hlt⟩
                  · rw [getD_set_self_ag (by wr_omega),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2),
                        getD_set_self_ag (by wr_omega),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2),
                        ← List.getD_eq_getElem _ 0 (by wr_omega : c0 < rLeaf.length)]
                    exact ⟨(hfresh j₂ h2).1.symm, fun _ hlt => (hfresh j₂ h2).2 hlt |>.symm⟩
                  · exact (hne rfl).elim
              · intro j hj hlt
                rw [htake_succ]
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hltj | rfl
                · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hltj)] at hlt ⊢
                  exact Finset.mem_insert_of_mem (hinv_1.2.2.2 j hltj hlt)
                · rw [getD_set_self_ag (by wr_omega)]
                  exact Finset.mem_insert_self _ _
            · have hhl0 : ¬ ∃ idx < numY, T₀.isAnc c0 (attArr.getD idx 0) := fun h => by
                have h1 := (hhlSpec c0 hc0_mem).1.mpr h
                rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1; wr_omega
              sep_run
              refine ⟨by wr_omega, ?_, hval, fun j hj hlt => by
                rw [htake_succ]; exact Finset.mem_insert_of_mem (hinv_1.2.2.2 j hj hlt)⟩
              rw [htake_succ, Finset.filter_insert]
              have hnot : ¬ (c0 ∈ T₀.children u ∧ ∃ idx < numY, T₀.isAnc c0 (attArr.getD idx 0)) := fun h => hhl0 h.2
              simp only [hnot, ↓reduceIte]; exact hinv_1.2.1
          · have hpar_ne : T₀.par c0 ≠ u := by
              rw [← hparEq c0 hc0_mem, List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
            sep_run
            refine ⟨by wr_omega, ?_, hval, fun j hj hlt => by
              rw [htake_succ]; exact Finset.mem_insert_of_mem (hinv_1.2.2.2 j hj hlt)⟩
            rw [htake_succ, Finset.filter_insert]
            have hnot : ¬ (c0 ∈ T₀.children u ∧ ∃ idx < numY, T₀.isAnc c0 (attArr.getD idx 0)) :=
              fun h => hpar_ne ((T₀.mem_children_iff).mp h.1).2.2
            simp only [hnot, ↓reduceIte]; exact hinv_1.2.1
      · sep_run
        refine ⟨by wr_omega, ?_, hval, fun j hj hlt => by
          rw [htake_succ]; exact Finset.mem_insert_of_mem (hinv_1.2.2.2 j hj hlt)⟩
        have hsub : (Q.take t).toFinset ⊆ (Q.take (t + 1)).toFinset := by
          rw [htake_succ]; exact Finset.subset_insert _ _
        have hle := Finset.card_le_card (Finset.filter_subset_filter
          (fun c => c ∈ T₀.children u ∧ ∃ idx < numY, T₀.isAnc c (attArr.getD idx 0)) hsub)
        wr_omega
    · have ht_eq : t = Q.length := by have := hinv_1.1; wr_omega
      subst t
      have hcnt_eq : cnt' = p4 := by
        have h1 := hinv_1.2.1
        rw [List.take_length, hQset] at h1
        have hfilt : {c ∈ T₀.nodes | c ∈ T₀.children u ∧ ∃ idx < numY, T₀.isAnc c (attArr.getD idx 0)} =
            {c ∈ T₀.children u | ∃ idx < numY, T₀.isAnc c (attArr.getD idx 0)} := by
          ext c; simp only [Finset.mem_filter]
          exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨((T₀.mem_children_iff).mp h2).1, h2, h3⟩⟩
        rw [hfilt] at h1; wr_omega
      have hvalid_post : ValidStarList T₀ n numY p4 u attArr sLeaf' sChild' p4 := hcnt_eq ▸ hinv_1.2.2.1
      sep_step -- return 0
    · exact ⟨Nat.zero_le _, by simp [hcnt1_eq], hinv.2.2.1, fun j hj hlt => by have := (hinv.2.2.2 j hj).2; wr_omega⟩
  · unfold agCollectStarCost; push_cast; wr_omega
  · exact ⟨Nat.zero_le _, by simp, ⟨by simp, by simp, Nat.zero_le _, fun j hj => by wr_omega, fun j₁ hj₁ => by wr_omega⟩,
      fun j hj => by wr_omega⟩

/-! ## Procedure 6: `agSelectRows` -/

/-- Zero-sort `O(q + p^4)` row/column pigeonhole scan: selects `p2 = p * p` indices
`selIdx[0 .. p2 - 1]` (each `< p4`, pairwise distinct) with strictly increasing coordinates
`selRows[0 .. p2 - 1]` in `[mgn, q - 1 - mgn]`, returning `0` (direct rows) or `1` (transposed columns). -/
wram_def agSelectRows (starLeaf, coordR, coordC, p4, p2, q, rowWho, rowCnt, colWho, selIdx, selRows) {
  j := 0
  idx := 0
  r := 0
  while j < p4 {
    idx := mem[starLeaf + j]
    r := mem[coordR + idx]
    if mem[rowWho + r] == 0 {
      mem[rowWho + r] := j + 1
    }
    mem[rowCnt + r] := mem[rowCnt + r] + 1
    j := j + 1
  }
  numR := 0
  bestR := 0
  r := 0
  while r < q {
    if 0 < mem[rowWho + r] {
      numR := numR + 1
    }
    if mem[rowCnt + r] < p2 {
      skip
    } else {
      bestR := r
    }
    r := r + 1
  }
  cnt := 0
  w := 0
  c := 0
  if numR < p2 {
    j := 0
    while j < p4 {
      idx := mem[starLeaf + j]
      if mem[coordR + idx] == bestR {
        c := mem[coordC + idx]
        mem[colWho + c] := j + 1
      }
      j := j + 1
    }
    cnt := 0
    c := 0
    while c < q {
      if cnt < p2 {
        w := mem[colWho + c]
        if 0 < w {
          mem[selIdx + cnt] := w - 1
          mem[selRows + cnt] := c
          cnt := cnt + 1
        }
      }
      c := c + 1
    }
    return 1
  } else {
    cnt := 0
    r := 0
    while r < q {
      if cnt < p2 {
        w := mem[rowWho + r]
        if 0 < w {
          mem[selIdx + cnt] := w - 1
          mem[selRows + cnt] := r
          cnt := cnt + 1
        }
      }
      r := r + 1
    }
    return 0
  }
}

/-- Specification of `agSelectRows`. -/
def agSelectRowsSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (p, q, mgn, numY, sLeaf, cR, cC) args =>
    ⨆ (slA : ℕ) (crA : ℕ) (ccA : ℕ) (rwA : ℕ) (rcA : ℕ) (cwA : ℕ) (siA : ℕ) (srA : ℕ),
    ⌜args = [slA, crA, ccA, p ^ 4, p * p, q, rwA, rcA, cwA, siA, srA] ∧
      1 ≤ p ∧ p ≤ mgn ∧ 2 * mgn < q ∧
      sLeaf.length = p ^ 4 ∧ cR.length = numY ∧ cC.length = numY ∧
      (∀ j < p ^ 4, sLeaf.getD j 0 < numY ∧
        mgn ≤ cR.getD (sLeaf.getD j 0) 0 ∧ cR.getD (sLeaf.getD j 0) 0 + mgn < q ∧
        mgn ≤ cC.getD (sLeaf.getD j 0) 0 ∧ cC.getD (sLeaf.getD j 0) 0 + mgn < q) ∧
      (∀ j₁ < p ^ 4, ∀ j₂ < p ^ 4, j₁ ≠ j₂ →
        cR.getD (sLeaf.getD j₁ 0) 0 ≠ cR.getD (sLeaf.getD j₂ 0) 0 ∨
        cC.getD (sLeaf.getD j₁ 0) 0 ≠ cC.getD (sLeaf.getD j₂ 0) 0) ∧
      p ^ 4 + q + numY + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list slA sLeaf *
      Assn.list crA cR *
      Assn.list ccA cC *
      Assn.list rwA (List.replicate q 0) *
      Assn.list rcA (List.replicate q 0) *
      Assn.list cwA (List.replicate q 0) *
      Assn.list siA (List.replicate (p * p) 0) *
      Assn.list srA (List.replicate (p * p) 0)
  post := fun (p, q, mgn, _, sLeaf, cR, cC) args tr =>
    ⨆ (slA : ℕ) (crA : ℕ) (ccA : ℕ) (rwA : ℕ) (rcA : ℕ) (cwA : ℕ) (siA : ℕ) (srA : ℕ)
      (rowWho : List ℕ) (rowCnt : List ℕ) (colWho : List ℕ) (selIdx : List ℕ) (selRows : List ℕ),
    ⌜args = [slA, crA, ccA, p ^ 4, p * p, q, rwA, rcA, cwA, siA, srA] ∧
      (tr = 0 ∨ tr = 1) ∧
      rowWho.length = q ∧ rowCnt.length = q ∧ colWho.length = q ∧
      selIdx.length = p * p ∧ ValidMarkedRows q p mgn (q - 1 - mgn) selRows ∧
      (∀ t < p * p, selIdx.getD t 0 < p ^ 4 ∧
        ((tr = 0 ∧ cR.getD (sLeaf.getD (selIdx.getD t 0) 0) 0 = selRows.getD t 0) ∨
         (tr = 1 ∧ cC.getD (sLeaf.getD (selIdx.getD t 0) 0) 0 = selRows.getD t 0))) ∧
      (∀ t₁ < p * p, ∀ t₂ < p * p, t₁ ≠ t₂ → selIdx.getD t₁ 0 ≠ selIdx.getD t₂ 0)⌝ *
      Assn.list slA sLeaf *
      Assn.list crA cR *
      Assn.list ccA cC *
      Assn.list rwA rowWho *
      Assn.list rcA rowCnt *
      Assn.list cwA colWho *
      Assn.list siA selIdx *
      Assn.list srA selRows

def agSelectRowsCost (p q : ℕ) : ℕ := 130 * (p ^ 4) + 130 * q + 160

private def AgSelLoop1Inv (p4 q : ℕ) (rOf : ℕ → ℕ) (rWho rCnt : List ℕ) (j : ℕ) : Prop :=
  j ≤ p4 ∧ rWho.length = q ∧ rCnt.length = q ∧
  (∀ r < q, rCnt.getD r 0 = ((Finset.range j).filter fun i => rOf i = r).card) ∧
  (∀ r < q, (0 < rWho.getD r 0 ↔ ∃ i < j, rOf i = r) ∧
    (0 < rWho.getD r 0 → rWho.getD r 0 - 1 < j ∧ rOf (rWho.getD r 0 - 1) = r))

private def AgSelLoop2Inv (p2 q : ℕ) (rWho rCnt : List ℕ) (numR bestR r : ℕ) : Prop :=
  r ≤ q ∧ numR = ((Finset.range r).filter fun r' => 0 < rWho.getD r' 0).card ∧
  ((∃ r' < r, p2 ≤ rCnt.getD r' 0) → bestR < q ∧ p2 ≤ rCnt.getD bestR 0)

private def AgSelColInv (p4 q bestR : ℕ) (rOf cOf : ℕ → ℕ) (cWho : List ℕ) (j : ℕ) : Prop :=
  j ≤ p4 ∧ cWho.length = q ∧
  (∀ c < q, (0 < cWho.getD c 0 ↔ ∃ i < j, rOf i = bestR ∧ cOf i = c) ∧
    (0 < cWho.getD c 0 → cWho.getD c 0 - 1 < j ∧ rOf (cWho.getD c 0 - 1) = bestR ∧
      cOf (cWho.getD c 0 - 1) = c))

private def AgSelScanInv (p4 p2 q : ℕ) (coordOf : ℕ → ℕ) (who sIdx sRows : List ℕ) (cnt k : ℕ) : Prop :=
  k ≤ q ∧ sIdx.length = p2 ∧ sRows.length = p2 ∧
  cnt = min p2 ((Finset.range k).filter fun r' => 0 < who.getD r' 0).card ∧
  (∀ t < cnt, sIdx.getD t 0 < p4 ∧ sRows.getD t 0 < k ∧ coordOf (sIdx.getD t 0) = sRows.getD t 0) ∧
  (∀ t₁ < cnt, ∀ t₂ < cnt, t₁ < t₂ → sRows.getD t₁ 0 < sRows.getD t₂ 0)

set_option maxHeartbeats 800000 in
theorem agSelectRows_meets {w : ℕ} {prog : Program} {f : ℕ} (hp : prog.procs[f]? = some agSelectRows) :
    Meets w prog f ((agSelectRowsSpec w).withCost fun x _ => agSelectRowsCost x.1 x.2.1) := by
  sep_enter ⟨p, q, mgn, numY, sLeaf, cR, cC⟩ with hp1 hmgn hq2m hslL hcrL hccL hbox hinj hfitW hw1
  wr_set p4 := p ^ 4
  wr_set p2 := p * p
  have hp4_eq : p4 = p2 * p2 := by dsimp only [p4, p2]; ring
  let rOf : ℕ → ℕ := fun j => cR.getD (sLeaf.getD j 0) 0
  let cOf : ℕ → ℕ := fun j => cC.getD (sLeaf.getD j 0) 0
  sep_step; sep_step; sep_step -- j, idx, r
  sep_while
    (fun (st : List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      let rWho := st.1; let rCnt := st.2.1; let j := st.2.2.1; let idxi := st.2.2.2.1; let ri := st.2.2.2.2
      ⟨[slA, crA, ccA, p4, p2, q, rwA, rcA, cwA, siA, srA, j, idxi, ri, 0, 0, 0, 0, 0],
       AgSelLoop1Inv p4 q rOf rWho rCnt j,
       55 * (p4 - j) + 60 * p4 + 105 * q + 80,
       [Assn.list slA sLeaf, Assn.list crA cR, Assn.list ccA cC,
        Assn.list rwA rWho, Assn.list rcA rCnt, Assn.list cwA (List.replicate q 0),
        Assn.list siA (List.replicate p2 0), Assn.list srA (List.replicate p2 0)]⟩)
    (fun st => p4 - st.2.2.1)
    from (List.replicate q 0, List.replicate q 0, 0, 0, 0)
    with ⟨rWho, rCnt, j, idxi, ri⟩
  · have hj_lt : j < p4 := by wr_omega
    have hbj := hbox j hj_lt
    have hrWhoL : rWho.length = q := hinv.2.1
    have hrCntL : rCnt.length = q := hinv.2.2.1
    have hr_lt : rOf j < q := by dsimp only [rOf]; wr_omega
    have hrc_le : rCnt.getD (rOf j) 0 ≤ j := by
      rw [hinv.2.2.2.1 _ hr_lt]; exact (Finset.card_filter_le _ _).trans (by simp)
    have hsj_lt_cR : sLeaf[j]'(by wr_omega) < cR.length := by
      have := hbj.1; rwa [List.getD_eq_getElem _ _ (by wr_omega), ← hcrL] at this
    have hrOf_eq : cR[sLeaf[j]'(by wr_omega)]'hsj_lt_cR = rOf j := by
      simp only [rOf, List.getD_eq_getElem _ _ (by wr_omega : j < sLeaf.length), List.getD_eq_getElem _ _ hsj_lt_cR]
    sep_step -- idx
    sep_step -- r
    have hr_eq : r = rOf j := by rw [hr]; exact hrOf_eq
    clear hr; subst hr_eq
    have hrc_elem : rCnt[rOf j]'(by wr_omega) + 1 < 2 ^ w := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; wr_omega
    sep_step -- if mem[rowWho + r] == 0
    · sep_run
      refine ⟨by wr_omega, by simp [hrWhoL], by simp [hrCntL], fun r' hr' => ?_, fun r' hr' => ?_⟩
      · by_cases hEq : rOf j = r'
        · subst hEq
          rw [filter_range_succ_pos (fun i => rOf i = rOf j) rfl, getD_set_self_ag (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega : rOf j < rCnt.length), hinv.2.2.2.1 _ hr']
        · rw [filter_range_succ_neg (fun i => rOf i = r') hEq, getD_set_ne_ag (by wr_omega) hEq, hinv.2.2.2.1 _ hr']
      · by_cases hEq : rOf j = r'
        · subst hEq
          rw [getD_set_self_ag (by wr_omega)]
          exact ⟨⟨fun _ => ⟨j, Nat.lt_succ_self _, rfl⟩, fun _ => by wr_omega⟩, fun _ => ⟨by wr_omega, by simp⟩⟩
        · rw [getD_set_ne_ag (by wr_omega) hEq]
          have h1 := hinv.2.2.2.2 r' hr'
          refine ⟨⟨fun h => by obtain ⟨i, hi, heq⟩ := h1.1.mp h; exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩,
            fun ⟨i, hi, heq⟩ => h1.1.mpr ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl; exact h; exact (hEq heq).elim, heq⟩⟩,
            fun h => ⟨Nat.lt_succ_of_lt (h1.2 h).1, (h1.2 h).2⟩⟩
    · sep_run
      refine ⟨by wr_omega, hrWhoL, by simp [hrCntL], fun r' hr' => ?_, fun r' hr' => ?_⟩
      · by_cases hEq : rOf j = r'
        · subst hEq
          rw [filter_range_succ_pos (fun i => rOf i = rOf j) rfl, getD_set_self_ag (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega : rOf j < rCnt.length), hinv.2.2.2.1 _ hr']
        · rw [filter_range_succ_neg (fun i => rOf i = r') hEq, getD_set_ne_ag (by wr_omega) hEq, hinv.2.2.2.1 _ hr']
      · have h1 := hinv.2.2.2.2 r' hr'
        by_cases hEq : rOf j = r'
        · subst hEq
          have hpos : 0 < rWho.getD (rOf j) 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
          exact ⟨⟨fun _ => ⟨j, Nat.lt_succ_self _, rfl⟩, fun _ => hpos⟩,
            fun h => ⟨Nat.lt_succ_of_lt (h1.2 h).1, (h1.2 h).2⟩⟩
        · refine ⟨⟨fun h => by obtain ⟨i, hi, heq⟩ := h1.1.mp h; exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩,
            fun ⟨i, hi, heq⟩ => h1.1.mpr ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl; exact h; exact (hEq heq).elim, heq⟩⟩,
            fun h => ⟨Nat.lt_succ_of_lt (h1.2 h).1, (h1.2 h).2⟩⟩
  · have hj_eq : j = p4 := by have := hinv.1; wr_omega
    subst j
    have hrWhoL : rWho.length = q := hinv.2.1
    have hrCntL : rCnt.length = q := hinv.2.2.1
    sep_step; sep_step; sep_step -- numR, bestR, r
    sep_while
      (fun (st : ℕ × ℕ × ℕ) =>
        let numR := st.1; let bestR := st.2.1; let r := st.2.2
        ⟨[slA, crA, ccA, p4, p2, q, rwA, rcA, cwA, siA, srA, p4, idxi, r, numR, bestR, 0, 0, 0],
         AgSelLoop2Inv p2 q rWho rCnt numR bestR r,
         40 * (q - r) + 60 * p4 + 60 * q + 60,
         [Assn.list slA sLeaf, Assn.list crA cR, Assn.list ccA cC,
          Assn.list rwA rWho, Assn.list rcA rCnt, Assn.list cwA (List.replicate q 0),
          Assn.list siA (List.replicate p2 0), Assn.list srA (List.replicate p2 0)]⟩)
      (fun st => q - st.2.2)
      from (0, 0, 0)
      with ⟨numR, bestR, r⟩
    · have hr_lt : r < q := by wr_omega
      have hnumR_eq := hinv_1.2.1
      have hnumR_le : numR ≤ r := by
        rw [hnumR_eq]; exact (Finset.card_filter_le _ _).trans (by simp)
      sep_step -- if 0 < mem[rowWho + r]
      · have hrw_pos : 0 < rWho.getD r 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        sep_step -- numR := numR + 1
        sep_step -- if mem[rowCnt + r] < p2
        · sep_run
          refine ⟨by wr_omega, ?_, fun ⟨r', hr', hle⟩ => hinv_1.2.2 ⟨r', by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
            · exact h
            · rw [List.getD_eq_getElem _ _ (by wr_omega)] at hle; wr_omega, hle⟩⟩
          rw [filter_range_succ_pos (fun r' => 0 < rWho.getD r' 0) hrw_pos]; wr_omega
        · sep_run
          refine ⟨by wr_omega, ?_, fun _ => ⟨hr_lt, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega⟩⟩
          rw [filter_range_succ_pos (fun r' => 0 < rWho.getD r' 0) hrw_pos]; wr_omega
      · have hrw_zero : ¬ (0 < rWho.getD r 0) := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        sep_step; sep_step -- skip, if mem[rowCnt + r] < p2
        · sep_run
          refine ⟨by wr_omega, ?_, fun ⟨r', hr', hle⟩ => hinv_1.2.2 ⟨r', by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | rfl
            · exact h
            · rw [List.getD_eq_getElem _ _ (by wr_omega)] at hle; wr_omega, hle⟩⟩
          rw [filter_range_succ_neg (fun r' => 0 < rWho.getD r' 0) hrw_zero]; exact hinv_1.2.1
        · sep_run
          refine ⟨by wr_omega, ?_, fun _ => ⟨hr_lt, by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega⟩⟩
          rw [filter_range_succ_neg (fun r' => 0 < rWho.getD r' 0) hrw_zero]; exact hinv_1.2.1
    · have hr_eq : r = q := by have := hinv_1.1; wr_omega
      subst r
      sep_step; sep_step; sep_step -- cnt, w, c
      sep_step -- if numR < p2
      · -- Case B (`numR < p2`): pigeonhole guarantees `p2 ≤ rCnt[bestR]`!
        have hex_best : ∃ r' < q, p2 ≤ rCnt.getD r' 0 := by
          by_contra hno; push Not at hno
          have hsum : (Finset.range p4).card = ∑ r' ∈ (Finset.range q).filter (fun r' => 0 < rWho.getD r' 0),
              ((Finset.range p4).filter fun i => rOf i = r').card := by
            apply Finset.card_eq_sum_card_fiberwise (f := rOf)
            intro i hi
            rw [Finset.mem_coe, Finset.mem_range] at hi
            have hb := hbox i hi
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
            exact ⟨by dsimp only [rOf]; wr_omega, (hinv.2.2.2.2 (rOf i) (by dsimp only [rOf]; wr_omega)).1.mpr ⟨i, hi, rfl⟩⟩
          have hle : ∑ r' ∈ (Finset.range q).filter (fun r' => 0 < rWho.getD r' 0),
              ((Finset.range p4).filter fun i => rOf i = r').card ≤
              ∑ _r' ∈ (Finset.range q).filter (fun r' => 0 < rWho.getD r' 0), (p2 - 1) := by
            apply Finset.sum_le_sum; intro r' hr'
            have hr'_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr').1
            rw [← hinv.2.2.2.1 r' hr'_lt]; have := hno r' hr'_lt; wr_omega
          rw [Finset.sum_const, smul_eq_mul, ← hinv_1.2.1] at hle
          conv_lhs at hsum => rw [Finset.card_range, hp4_eq]
          have hp2_pos : 1 ≤ p2 := by dsimp only [p2]; wr_nlinarith
          have h1 : numR * (p2 - 1) ≤ (p2 - 1) * (p2 - 1) := Nat.mul_le_mul_right _ (by wr_omega)
          have h2 : (p2 - 1) * (p2 - 1) < p2 * p2 := by zify [hp2_pos]; wr_nlinarith
          wr_omega
        have ⟨hbest_lt, hbest_ge⟩ := hinv_1.2.2 hex_best
        sep_step -- j := 0
        sep_while
          (fun (st : List ℕ × ℕ × ℕ × ℕ) =>
            let cWho := st.1; let j := st.2.1; let idxj := st.2.2.1; let cj := st.2.2.2
            ⟨[slA, crA, ccA, p4, p2, q, rwA, rcA, cwA, siA, srA, j, idxj, q, numR, bestR, 0, 0, cj],
             AgSelColInv p4 q bestR rOf cOf cWho j,
             50 * (p4 - j) + 55 * q + 35,
             [Assn.list slA sLeaf, Assn.list crA cR, Assn.list ccA cC,
              Assn.list rwA rWho, Assn.list rcA rCnt, Assn.list cwA cWho,
              Assn.list siA (List.replicate p2 0), Assn.list srA (List.replicate p2 0)]⟩)
          (fun st => p4 - st.2.1)
          from (List.replicate q 0, 0, idxi, 0)
          with ⟨cWho, j, idxj, cj⟩
        · have hj_lt : j < p4 := by wr_omega
          have hbj := hbox j hj_lt
          have hcWhoL : cWho.length = q := hinv_2.2.1
          have hsj_lt_cR : sLeaf[j]'(by wr_omega) < cR.length := by
            have := hbj.1; rwa [List.getD_eq_getElem _ _ (by wr_omega), ← hcrL] at this
          have hsj_lt_cC : sLeaf[j]'(by wr_omega) < cC.length := by
            have := hbj.1; rwa [List.getD_eq_getElem _ _ (by wr_omega), ← hccL] at this
          have hrOf_eq : cR[sLeaf[j]'(by wr_omega)]'hsj_lt_cR = rOf j := by
            simp only [rOf, List.getD_eq_getElem _ _ (by wr_omega : j < sLeaf.length), List.getD_eq_getElem _ _ hsj_lt_cR]
          have hcOf_eq : cC[sLeaf[j]'(by wr_omega)]'hsj_lt_cC = cOf j := by
            simp only [cOf, List.getD_eq_getElem _ _ (by wr_omega : j < sLeaf.length), List.getD_eq_getElem _ _ hsj_lt_cC]
          have hcj_lt : cOf j < q := by dsimp only [cOf]; wr_omega
          sep_step -- idx
          sep_step -- if mem[coordR + idx] == bestR
          · have hrj : rOf j = bestR := by rw [← hrOf_eq]; wr_omega
            sep_step -- seq_assoc
            sep_step -- c
            have hc_eq : c = cOf j := by rw [hc]; exact hcOf_eq
            clear hc; subst hc_eq
            sep_run
            refine ⟨by wr_omega, by simp [hcWhoL], fun c' hc' => ?_⟩
            by_cases hEq : cOf j = c'
            · subst hEq
              rw [getD_set_self_ag (by wr_omega)]
              exact ⟨⟨fun _ => ⟨j, Nat.lt_succ_self _, hrj, rfl⟩, fun _ => by wr_omega⟩,
                fun _ => ⟨by wr_omega, by simp [hrj], by simp⟩⟩
            · rw [getD_set_ne_ag (by wr_omega) hEq]
              have h1 := hinv_2.2.2 c' hc'
              refine ⟨⟨fun h => by obtain ⟨i, hi, hri, hci⟩ := h1.1.mp h; exact ⟨i, Nat.lt_succ_of_lt hi, hri, hci⟩,
                fun ⟨i, hi, hri, hci⟩ => h1.1.mpr ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl; exact h; exact (hEq hci).elim, hri, hci⟩⟩,
                fun h => ⟨Nat.lt_succ_of_lt (h1.2 h).1, (h1.2 h).2⟩⟩
          · have hrj_ne : rOf j ≠ bestR := by rw [← hrOf_eq]; wr_omega
            sep_run
            refine ⟨by wr_omega, hcWhoL, fun c' hc' => ?_⟩
            have h1 := hinv_2.2.2 c' hc'
            refine ⟨⟨fun h => by obtain ⟨i, hi, hri, hci⟩ := h1.1.mp h; exact ⟨i, Nat.lt_succ_of_lt hi, hri, hci⟩,
              fun ⟨i, hi, hri, hci⟩ => h1.1.mpr ⟨i, by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl; exact h; exact (hrj_ne hri).elim, hri, hci⟩⟩,
              fun h => ⟨Nat.lt_succ_of_lt (h1.2 h).1, (h1.2 h).2⟩⟩
        · have hj_eq : j = p4 := by have := hinv_2.1; wr_omega
          subst j
          have hcWhoL : cWho.length = q := hinv_2.2.1
          have hcWho_cnt_ge : p2 ≤ ((Finset.range q).filter fun c => 0 < cWho.getD c 0).card := by
            let fib := (Finset.range p4).filter fun i => rOf i = bestR
            have hfib_ge : p2 ≤ fib.card := by rw [← hinv.2.2.2.1 bestR hbest_lt]; exact hbest_ge
            have himg_sub : fib.image cOf ⊆ (Finset.range q).filter fun c => 0 < cWho.getD c 0 := by
              intro c hc; rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
              rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
              have hbi := hbox i hi.1
              have hci : cOf i < q := by dsimp only [cOf]; wr_omega
              exact ⟨hci, (hinv_2.2.2 _ hci).1.mpr ⟨i, hi.1, hi.2, rfl⟩⟩
            have hinj_on : Set.InjOn cOf (fib : Set ℕ) := by
              intro i₁ hi₁ i₂ hi₂ hEq
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
              by_contra hne
              rcases hinj i₁ hi₁.1 i₂ hi₂.1 hne with h1 | h2
              · exact h1 (hi₁.2.trans hi₂.2.symm)
              · exact h2 hEq
            calc p2 ≤ fib.card := hfib_ge
              _ = (fib.image cOf).card := (Finset.card_image_of_injOn hinj_on).symm
              _ ≤ ((Finset.range q).filter fun c => 0 < cWho.getD c 0).card := Finset.card_le_card himg_sub
          sep_step; sep_step -- cnt := 0, c := 0
          sep_while
            (fun (st : List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
              let sIdx := st.1; let sRows := st.2.1; let cnt := st.2.2.1; let c := st.2.2.2.1; let wi := st.2.2.2.2
              ⟨[slA, crA, ccA, p4, p2, q, rwA, rcA, cwA, siA, srA, p4, idxj, q, numR, bestR, cnt, wi, c],
               AgSelScanInv p4 p2 q cOf cWho sIdx sRows cnt c,
               50 * (q - c) + 15,
               [Assn.list slA sLeaf, Assn.list crA cR, Assn.list ccA cC,
                Assn.list rwA rWho, Assn.list rcA rCnt, Assn.list cwA cWho,
                Assn.list siA sIdx, Assn.list srA sRows]⟩)
            (fun st => q - st.2.2.2.1)
            from (List.replicate p2 0, List.replicate p2 0, 0, 0, 0)
            with ⟨sIdx, sRows, cnt, c, wi⟩
          · have hc_lt : c < q := by wr_omega
            have hcnt_eq := hinv_3.2.2.2.1
            have hsIdxL : sIdx.length = p2 := hinv_3.2.1
            have hsRowsL : sRows.length = p2 := hinv_3.2.2.1
            sep_step -- if cnt < p2
            · sep_step -- seq_assoc
              sep_step -- w := mem[colWho + c]
              sep_step -- if 0 < w
              · have hcw_pos : 0 < cWho.getD c 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
                have hwho := (hinv_2.2.2 c hc_lt).2 hcw_pos
                sep_run
                refine ⟨by wr_omega, by simp [hsIdxL], by simp [hsRowsL], ?_, fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ h12 => ?_⟩
                · rw [filter_range_succ_pos (fun r' => 0 < cWho.getD r' 0) hcw_pos]; wr_omega
                · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
                  · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt)]
                    have h := hinv_3.2.2.2.2.1 t hlt
                    exact ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩
                  · rw [getD_set_self_ag (by wr_omega), getD_set_self_ag (by wr_omega),
                        ← List.getD_eq_getElem _ 0 (by wr_omega : c < cWho.length)]
                    exact ⟨hwho.1, Nat.lt_succ_self _, hwho.2.2⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp ht₂ with h2 | rfl
                  · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt (lt_trans h12 h2)),
                        getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2)]
                    exact hinv_3.2.2.2.2.2 t₁ (lt_trans h12 h2) t₂ h2 h12
                  · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h12),
                        getD_set_self_ag (by wr_omega)]
                    exact (hinv_3.2.2.2.2.1 t₁ h12).2.1
              · have hcw_zero : ¬ (0 < cWho.getD c 0) := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
                sep_run
                refine ⟨by wr_omega, hsIdxL, hsRowsL, ?_,
                  fun t ht => ⟨(hinv_3.2.2.2.2.1 t ht).1, Nat.lt_succ_of_lt (hinv_3.2.2.2.2.1 t ht).2.1, (hinv_3.2.2.2.2.1 t ht).2.2⟩,
                  hinv_3.2.2.2.2.2⟩
                rw [filter_range_succ_neg (fun r' => 0 < cWho.getD r' 0) hcw_zero]; exact hinv_3.2.2.2.1
            · sep_run
              refine ⟨by wr_omega, hsIdxL, hsRowsL, ?_,
                fun t ht => ⟨(hinv_3.2.2.2.2.1 t ht).1, Nat.lt_succ_of_lt (hinv_3.2.2.2.2.1 t ht).2.1, (hinv_3.2.2.2.2.1 t ht).2.2⟩,
                hinv_3.2.2.2.2.2⟩
              have hle := filter_range_mono_card (fun c' => 0 < cWho.getD c' 0) c
              wr_omega
          · have hc_eq : c = q := by have := hinv_3.1; wr_omega
            subst c
            have hcnt_eq : cnt = p2 := by rw [hinv_3.2.2.2.1]; wr_omega
            subst cnt
            have hsIdxL : sIdx.length = p2 := hinv_3.2.1
            have hsRowsL : sRows.length = p2 := hinv_3.2.2.1
            have hvalidM : ValidMarkedRows q p mgn (q - 1 - mgn) sRows := by
              refine ⟨hp1, hmgn, by wr_omega, by wr_omega, hsRowsL, ?_, ?_⟩
              · rw [List.pairwise_iff_getElem]
                intro t₁ t₂ ht₁ ht₂ h12
                rw [← List.getD_eq_getElem _ 0 ht₁, ← List.getD_eq_getElem _ 0 ht₂]
                exact hinv_3.2.2.2.2.2 t₁ (by wr_omega) t₂ (by wr_omega) h12
              · intro x hx; rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
                rw [← List.getD_eq_getElem _ 0 ht]; exact (hinv_3.2.2.2.2.1 t (by wr_omega)).2.1
            have hsel_ok : ∀ t < p2, sIdx.getD t 0 < p4 ∧
                ((1 = 0 ∧ cR.getD (sLeaf.getD (sIdx.getD t 0) 0) 0 = sRows.getD t 0) ∨
                 (1 = 1 ∧ cC.getD (sLeaf.getD (sIdx.getD t 0) 0) 0 = sRows.getD t 0)) := by
              intro t ht; have h := hinv_3.2.2.2.2.1 t ht; exact ⟨h.1, Or.inr ⟨rfl, h.2.2⟩⟩
            have hsel_inj : ∀ t₁ < p2, ∀ t₂ < p2, t₁ ≠ t₂ → sIdx.getD t₁ 0 ≠ sIdx.getD t₂ 0 := by
              intro t₁ ht₁ t₂ ht₂ hne hEq
              have h1 := (hinv_3.2.2.2.2.1 t₁ ht₁).2.2
              have h2 := (hinv_3.2.2.2.2.1 t₂ ht₂).2.2
              rw [hEq] at h1
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have := hinv_3.2.2.2.2.2 t₁ ht₁ t₂ ht₂ hlt; wr_omega
              · have := hinv_3.2.2.2.2.2 t₂ ht₂ t₁ ht₁ hgt; wr_omega
            have htr01 : (1 : ℕ) = 0 ∨ (1 : ℕ) = 1 := Or.inr rfl
            sep_step -- return 1
      · -- Case A (`p2 ≤ numR`): scan `r = 0 .. q - 1` collecting `p2` distinct rows!
        sep_step; sep_step -- cnt := 0, r := 0
        sep_while
          (fun (st : List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
            let sIdx := st.1; let sRows := st.2.1; let cnt := st.2.2.1; let r := st.2.2.2.1; let wi := st.2.2.2.2
            ⟨[slA, crA, ccA, p4, p2, q, rwA, rcA, cwA, siA, srA, p4, idxi, r, numR, bestR, cnt, wi, 0],
             AgSelScanInv p4 p2 q rOf rWho sIdx sRows cnt r,
             50 * (q - r) + 15,
             [Assn.list slA sLeaf, Assn.list crA cR, Assn.list ccA cC,
              Assn.list rwA rWho, Assn.list rcA rCnt, Assn.list cwA (List.replicate q 0),
              Assn.list siA sIdx, Assn.list srA sRows]⟩)
          (fun st => q - st.2.2.2.1)
          from (List.replicate p2 0, List.replicate p2 0, 0, 0, 0)
          with ⟨sIdx, sRows, cnt, r, wi⟩
        · have hr_lt : r < q := by wr_omega
          have hcnt_eq := hinv_2.2.2.2.1
          have hsIdxL : sIdx.length = p2 := hinv_2.2.1
          have hsRowsL : sRows.length = p2 := hinv_2.2.2.1
          sep_step -- if cnt < p2
          · sep_step -- seq_assoc
            sep_step -- w := mem[rowWho + r]
            sep_step -- if 0 < w
            · have hrw_pos : 0 < rWho.getD r 0 := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
              have hwho := (hinv.2.2.2.2 r hr_lt).2 hrw_pos
              sep_run
              refine ⟨by wr_omega, by simp [hsIdxL], by simp [hsRowsL], ?_, fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ h12 => ?_⟩
              · rw [filter_range_succ_pos (fun r' => 0 < rWho.getD r' 0) hrw_pos]; wr_omega
              · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
                · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt),
                      getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt hlt)]
                  have h := hinv_2.2.2.2.2.1 t hlt
                  exact ⟨h.1, Nat.lt_succ_of_lt h.2.1, h.2.2⟩
                · rw [getD_set_self_ag (by wr_omega), getD_set_self_ag (by wr_omega),
                      ← List.getD_eq_getElem _ 0 (by wr_omega : r < rWho.length)]
                  exact ⟨hwho.1, Nat.lt_succ_self _, hwho.2⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp ht₂ with h2 | rfl
                · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt (lt_trans h12 h2)),
                      getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h2)]
                  exact hinv_2.2.2.2.2.2 t₁ (lt_trans h12 h2) t₂ h2 h12
                · rw [getD_set_ne_ag (by wr_omega) (Nat.ne_of_gt h12),
                      getD_set_self_ag (by wr_omega)]
                  exact (hinv_2.2.2.2.2.1 t₁ h12).2.1
            · have hrw_zero : ¬ (0 < rWho.getD r 0) := by rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
              sep_run
              refine ⟨by wr_omega, hsIdxL, hsRowsL, ?_,
                fun t ht => ⟨(hinv_2.2.2.2.2.1 t ht).1, Nat.lt_succ_of_lt (hinv_2.2.2.2.2.1 t ht).2.1, (hinv_2.2.2.2.2.1 t ht).2.2⟩,
                hinv_2.2.2.2.2.2⟩
              rw [filter_range_succ_neg (fun r' => 0 < rWho.getD r' 0) hrw_zero]; exact hinv_2.2.2.2.1
          · sep_run
            refine ⟨by wr_omega, hsIdxL, hsRowsL, ?_,
              fun t ht => ⟨(hinv_2.2.2.2.2.1 t ht).1, Nat.lt_succ_of_lt (hinv_2.2.2.2.2.1 t ht).2.1, (hinv_2.2.2.2.2.1 t ht).2.2⟩,
              hinv_2.2.2.2.2.2⟩
            have hle := filter_range_mono_card (fun r' => 0 < rWho.getD r' 0) r
            wr_omega
        · have hr_eq : r = q := by have := hinv_2.1; wr_omega
          subst r
          have hcnt_eq : cnt = p2 := by rw [hinv_2.2.2.2.1, ← hinv_1.2.1]; wr_omega
          subst cnt
          have hsIdxL : sIdx.length = p2 := hinv_2.2.1
          have hsRowsL : sRows.length = p2 := hinv_2.2.2.1
          have hcWhoL : (List.replicate q 0).length = q := List.length_replicate
          have hvalidM : ValidMarkedRows q p mgn (q - 1 - mgn) sRows := by
            refine ⟨hp1, hmgn, by wr_omega, by wr_omega, hsRowsL, ?_, ?_⟩
            · rw [List.pairwise_iff_getElem]
              intro t₁ t₂ ht₁ ht₂ h12
              rw [← List.getD_eq_getElem _ 0 ht₁, ← List.getD_eq_getElem _ 0 ht₂]
              exact hinv_2.2.2.2.2.2 t₁ (by wr_omega) t₂ (by wr_omega) h12
            · intro x hx; rcases List.getElem_of_mem hx with ⟨t, ht, rfl⟩
              rw [← List.getD_eq_getElem _ 0 ht]; exact (hinv_2.2.2.2.2.1 t (by wr_omega)).2.1
          have hsel_ok : ∀ t < p2, sIdx.getD t 0 < p4 ∧
              ((0 = 0 ∧ cR.getD (sLeaf.getD (sIdx.getD t 0) 0) 0 = sRows.getD t 0) ∨
               (0 = 1 ∧ cC.getD (sLeaf.getD (sIdx.getD t 0) 0) 0 = sRows.getD t 0)) := by
            intro t ht; have h := hinv_2.2.2.2.2.1 t ht; exact ⟨h.1, Or.inl ⟨rfl, h.2.2⟩⟩
          have hsel_inj : ∀ t₁ < p2, ∀ t₂ < p2, t₁ ≠ t₂ → sIdx.getD t₁ 0 ≠ sIdx.getD t₂ 0 := by
            intro t₁ ht₁ t₂ ht₂ hne hEq
            have h1 := (hinv_2.2.2.2.2.1 t₁ ht₁).2.2
            have h2 := (hinv_2.2.2.2.2.1 t₂ ht₂).2.2
            rw [hEq] at h1
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hinv_2.2.2.2.2.2 t₁ ht₁ t₂ ht₂ hlt; wr_omega
            · have := hinv_2.2.2.2.2.2 t₂ ht₂ t₁ ht₁ hgt; wr_omega
          have htr01 : (0 : ℕ) = 0 ∨ (0 : ℕ) = 1 := Or.inl rfl
          sep_step -- return 0
  · unfold agSelectRowsCost; dsimp only [p4]; wr_omega

/-! ## Phase 1 module -/

/-- Phase 1 Word-RAM module for `[KPS, Lemma 5.7]`. -/
def agTreeMod : Module String :=
  ⟨[("agMarkApex", fun _ => agMarkApex),
    ("agApexBfs", fun _ => agApexBfs),
    ("agAttach", fun _ => agAttach),
    ("agPruneAndFind", fun _ => agPruneAndFind),
    ("agCollectStar", fun _ => agCollectStar),
    ("agSelectRows", fun _ => agSelectRows)]⟩

theorem agTreeMod_noRand : agTreeMod.NoRand := by
  unfold agTreeMod; wram_no_rand

end

end MinorDecomp
