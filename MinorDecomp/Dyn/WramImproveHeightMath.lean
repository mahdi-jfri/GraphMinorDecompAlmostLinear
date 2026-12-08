module

public import MinorDecomp.Dyn.WramImproveHeightPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Combinatorial Correctness of `hiUnbalLoopModel` on `DynTDCoreValid` (`[Dyn2023, §6, Claims 6.3–6.4]`)

Proves:
* `dynImprove_claim_6_3`: Claim 6.3 for arbitrary longest paths with strict `< n_{j+1}` filtering
  (matching `hiFilterPushModel`).
* `dynImprove_unbalLoop_correct`: proves that whenever `DynTDCoreValid M k φ h a s D nid`,
  `m < leanShrinkThreshLin M k s.n`, and `leanHeightLimitLin M k s.n ≤ D.tree.height D.tree.root`,
  `hiUnbalLoopModel` terminates in at most `m` steps, satisfies `HiUnbalLoopLivePre` throughout,
  and reversing its output produces `W_fin : List (Fin m)` with `W_fin.map nid = stF.outW.reverse`,
  `RefPrefixOk D W_fin`, and Claim 6.4 (`2 * refPotSlack M k D.toRootedTD W_fin.toFinset ≤
  ∑ t ∈ W_fin.toFinset, D.tree.height t`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section UnbalLoopCorrectness

/-- Strict-size unbalanced appendices matching `hiFilterPushModel` (`height ≥ h_{j+1} ∧ size < n_{j+1}`). -/
noncomputable def ubAppStrict {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (h n : ℕ → ℕ) (P : Finset V) (j : ℕ) : Finset V :=
  (T.appendices P).filter fun t' => h (j + 1) ≤ T.height t' ∧ T.size t' < n (j + 1)

/-- **Claim 6.3 for any longest path `P` and strict `< n_{j+1}` filter (`[Dyn2023, §6.2]`):**
the proof follows Claim 6.3 of `[Dyn2023, §6.2]`, and the set `Pbig` only needs
`n (j + 1) ≤ size t`. -/
lemma dynImprove_claim_6_3 {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) (h n : ℕ → ℕ) {j C L c : ℕ} {r : V} {P : Finset V}
    (hP_card : P.card = T.height r)
    (hP_sum : T.height r * T.height r ≤ 2 * ∑ t ∈ P, T.height t)
    (hP_app : ∀ a ∈ T.appendices P, a ∈ T.subtree r ∧ T.height a ≤ P.card)
    (hP_disj : Set.PairwiseDisjoint (T.appendices P : Set V) T.subtree)
    (hP_appCard : (T.appendices P).card ≤ 2 * P.card)
    (hdeep : h j ≤ T.height r) (hsmall : T.size r ≤ n j)
    (hrel_n : n j = n (j + 1) * h (j + 1)) (hrel_h : c * h (j + 1) = h j)
    (hh_pos : 1 ≤ h (j + 1)) (hn_pos : 1 ≤ n (j + 1))
    (hc_ge : 20 * C * L ≤ c) :
    let Pfound := T.appendices P \ ubAppStrict T h n P j
    2 * C * (P.card + ∑ t ∈ Pfound, T.height t) * L ≤ ∑ t ∈ P, T.height t := by
  intro Pfound
  let Pshal := Pfound.filter fun t => T.height t < h (j + 1)
  let Pbig := Pfound.filter fun t => n (j + 1) ≤ T.size t
  have hcover : Pfound ⊆ Pshal ∪ Pbig := fun t ht => by
    obtain ⟨htApp, htNotUB⟩ := Finset.mem_sdiff.mp ht
    simp only [ubAppStrict, Finset.mem_filter, not_and] at htNotUB
    by_cases hsh : T.height t < h (j + 1)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hsh⟩)
    · have hdeep' : h (j + 1) ≤ T.height t := by wr_omega
      have hbig' : n (j + 1) ≤ T.size t := Nat.le_of_not_lt (htNotUB htApp hdeep')
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hbig'⟩)
  have hsum_shal : ∑ t ∈ Pshal, T.height t ≤ 2 * P.card * h (j + 1) := by
    calc ∑ t ∈ Pshal, T.height t
        ≤ ∑ _t ∈ Pshal, h (j + 1) := Finset.sum_le_sum fun t ht => le_of_lt (Finset.mem_filter.mp ht).2
      _ = Pshal.card * h (j + 1) := by simp
      _ ≤ (T.appendices P).card * h (j + 1) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.sdiff_subset))
      _ ≤ 2 * P.card * h (j + 1) := Nat.mul_le_mul_right _ hP_appCard
  have hcard_big : Pbig.card ≤ h (j + 1) := by
    have hdisj_big : Set.PairwiseDisjoint (Pbig : Set V) T.subtree :=
      hP_disj.subset ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    have hsub_r : Pbig.biUnion T.subtree ⊆ T.subtree r := by
      intro x hx
      obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
      have htApp : t ∈ T.appendices P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
      exact (T.mem_subtree_iff).mpr
        (T.ancestor_trans ((T.mem_subtree_iff).mp (hP_app t htApp).1) ((T.mem_subtree_iff).mp hxt))
    have hsum_sz : Pbig.card * n (j + 1) ≤ T.size r := by
      calc Pbig.card * n (j + 1)
          = ∑ _t ∈ Pbig, n (j + 1) := by simp
        _ ≤ ∑ t ∈ Pbig, T.size t := Finset.sum_le_sum fun t ht => (Finset.mem_filter.mp ht).2
        _ = (Pbig.biUnion T.subtree).card := (Finset.card_biUnion hdisj_big).symm
        _ ≤ T.size r := Finset.card_le_card hsub_r
    have hmul_le : Pbig.card * n (j + 1) ≤ h (j + 1) * n (j + 1) := by
      calc Pbig.card * n (j + 1) ≤ T.size r := hsum_sz
        _ ≤ n j := hsmall
        _ = n (j + 1) * h (j + 1) := hrel_n
        _ = h (j + 1) * n (j + 1) := Nat.mul_comm _ _
    exact Nat.le_of_mul_le_mul_right hmul_le (by wr_omega)
  have hsum_big : ∑ t ∈ Pbig, T.height t ≤ P.card * h (j + 1) := by
    calc ∑ t ∈ Pbig, T.height t
        ≤ ∑ _t ∈ Pbig, P.card := Finset.sum_le_sum fun t ht =>
            (hP_app t (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1).2
      _ = Pbig.card * P.card := by simp
      _ ≤ h (j + 1) * P.card := Nat.mul_le_mul_right _ hcard_big
      _ = P.card * h (j + 1) := Nat.mul_comm _ _
  have hsum_found : P.card + ∑ t ∈ Pfound, T.height t ≤ 5 * P.card * h (j + 1) := by
    have h1 : ∑ t ∈ Pfound, T.height t ≤ ∑ t ∈ Pshal ∪ Pbig, T.height t :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Nat.zero_le _)
    have h2 : ∑ t ∈ Pshal ∪ Pbig, T.height t ≤ (∑ t ∈ Pshal, T.height t) + ∑ t ∈ Pbig, T.height t := by
      have := Finset.sum_union_inter (s₁ := Pshal) (s₂ := Pbig) (f := T.height); wr_omega
    have h3 : P.card ≤ P.card * h (j + 1) := Nat.le_mul_of_pos_right _ hh_pos
    have h5 : 5 * P.card * h (j + 1) = P.card * h (j + 1) + 2 * P.card * h (j + 1) +
        P.card * h (j + 1) + P.card * h (j + 1) := by ring
    wr_omega
  have hP_lb : P.card * (20 * C * L * h (j + 1)) ≤ 2 * ∑ t ∈ P, T.height t := by
    have h1 : P.card * h j ≤ T.height r * T.height r := by
      rw [hP_card]; exact Nat.mul_le_mul_left _ hdeep
    have h2 : 20 * C * L * h (j + 1) ≤ h j := by
      rw [← hrel_h]; exact Nat.mul_le_mul_right _ hc_ge
    exact le_trans (Nat.mul_le_mul_left _ h2) (le_trans h1 hP_sum)
  have hlhs_le : 2 * (2 * C * (P.card + ∑ t ∈ Pfound, T.height t) * L) ≤
      P.card * (20 * C * L * h (j + 1)) := by
    calc 2 * (2 * C * (P.card + ∑ t ∈ Pfound, T.height t) * L)
        ≤ 2 * (2 * C * (5 * P.card * h (j + 1)) * L) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L (Nat.mul_le_mul_left (2 * C) hsum_found))
      _ = P.card * (20 * C * L * h (j + 1)) := by ring
  have h2le := le_trans hlhs_le hP_lb
  wr_omega

/-- Loop invariant for the stack-driven DFS `hiUnbalLoopModel` on `T = D.tree`. -/
private structure DynUnbalLoopInvAt {m : ℕ} (T : RootedTree (Fin m)) (nid : Fin m → ℕ)
    (c a C L : ℕ) (st : HiUnbalState) (stN_fin outW_fin : List (Fin m)) : Prop where
  stN_map : stN_fin.map nid = st.stN
  outW_map : outW_fin.map nid = st.outW
  stJ_len : st.stJ.length = stN_fin.length
  stN_nodup : stN_fin.Nodup
  outW_nodup : outW_fin.Nodup
  stack_ok : ∀ i (hi : i < stN_fin.length),
    let r := stN_fin[i]'hi
    let j := st.stJ.getD i 0
    1 ≤ j ∧ j < a ∧ seqH c a j ≤ T.height r ∧ T.size r < seqN c a j
  stack_disj_pair : Set.PairwiseDisjoint (stN_fin.toFinset : Set (Fin m)) T.subtree
  stack_disj_outW : ∀ r ∈ stN_fin, Disjoint (T.subtree r) outW_fin.toFinset
  prefix_or_init :
    (outW_fin = [] ∧ stN_fin = [T.root] ∧ st.stJ = [1]) ∨
    (T.root ∈ outW_fin ∧ T.IsPrefix outW_fin.toFinset ∧
      stN_fin.toFinset ⊆ T.appendices outW_fin.toFinset)
  topDown : ∀ i j (hi : i < outW_fin.length) (hj : j < outW_fin.length),
    T.parent outW_fin[i] = some outW_fin[j] → j < i
  pot_ineq :
    2 * C * (outW_fin.toFinset.card +
      ∑ t ∈ T.appendices outW_fin.toFinset \ stN_fin.toFinset, T.height t) * L ≤
      ∑ t ∈ outW_fin.toFinset, T.height t

private def DynUnbalLoopInv {m : ℕ} (T : RootedTree (Fin m)) (nid : Fin m → ℕ)
    (c a C L : ℕ) (st : HiUnbalState) : Prop :=
  ∃ stN_fin outW_fin : List (Fin m), DynUnbalLoopInvAt T nid c a C L st stN_fin outW_fin

/-- Every node in `T.appendices P` is disjoint from `P` when `P` is a subtree prefix at `r`. -/
private lemma disjoint_subtree_of_mem_appendices {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) {r : V} {P : Finset V} (hP : IsSubtreePrefix T r P)
    {a : V} (ha : a ∈ T.appendices P) : Disjoint (T.subtree a) P := by
  rw [Finset.disjoint_left]
  intro x hxa hxP
  obtain ⟨ha_not, -, -, -⟩ := (T.mem_appendices_iff).mp ha
  have hax : T.Ancestor a x := (T.mem_subtree_iff).mp hxa
  have ha_sub : T.Ancestor r a := by
    obtain ⟨-, p, hpP, hap⟩ := (T.mem_appendices_iff).mp ha
    exact T.ancestor_trans ((T.mem_subtree_iff).mp (hP.2.1 hpP)) (T.ancestor_of_parent hap)
  suffices hwalk : ∀ d : ℕ, ∀ w ∈ P, T.depth w = d → T.Ancestor a w → a ∈ P from
    ha_not (hwalk (T.depth x) x hxP rfl hax)
  intro d
  induction d with
  | zero =>
    intro w hw hdw haw
    have hwr := (T.depth_eq_zero_iff).mp hdw
    have har := T.ancestor_antisymm (T.root_ancestor a) (hwr ▸ haw)
    exact (hwr ▸ har) ▸ hw
  | succ d ih =>
    intro w hw hdw haw
    by_cases hwa : w = a
    · exact hwa ▸ hw
    · by_cases hwr : w = r
      · exact absurd (T.ancestor_antisymm ha_sub (hwr ▸ haw)) (hwr ▸ hwa)
      · cases hpw : T.parent w with
        | none => rw [T.parent_eq_none_iff.mp hpw, T.depth_root] at hdw; wr_omega
        | some q =>
          have hqP := hP.2.2 w hw hwr q hpw
          have hdq := T.depth_eq_succ_of_parent hpw
          exact ih q hqP (by wr_omega) (T.ancestor_parent_of_ne haw (Ne.symm hwa) hpw)

/-- Single-step preservation of `DynUnbalLoopInv` and `HiUnbalStepLivePre`, separated with plain
numeric parameters so `omega` and `whnf` never expand `leanHeightStepCLin` or `leanRefinePotConst`. -/
private lemma dynImprove_unbalStep_pres {ws m cap c N aLen Cpot Llog hLim : ℕ}
    {T : RootedTree (Fin m)} {nid : Fin m → ℕ}
    {leftL rightL heightL sizeL hs ns : List ℕ}
    (hL_len : leftL.length = cap) (hR_len : rightL.length = cap)
    (hH_len : heightL.length = cap) (hS_len : sizeL.length = cap)
    (hhs_len : hs.length = aLen + 1) (hns_len : ns.length = aLen + 1)
    (hnid_lt : ∀ v, nid v < cap)
    (hch : ∀ v : Fin m,
      let l := leftL.getD (nid v) cap
      let r := rightL.getD (nid v) cap
      (l = cap → r = cap → T.children v = ∅) ∧
      (l < cap → r = cap → ∃ y : Fin m, nid y = l ∧ T.children v = {y}) ∧
      (l = cap → r < cap → ∃ z : Fin m, nid z = r ∧ T.children v = {z}) ∧
      (l < cap → r < cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        T.children v = {y, z}) ∧
      l ≤ cap ∧ r ≤ cap)
    (hH : ∀ v : Fin m, heightL.getD (nid v) 0 = T.height v)
    (hSz : ∀ v : Fin m, sizeL.getD (nid v) 0 = T.size v)
    (hlive : DynImproveLive cap leftL rightL heightL (fun x => ∃ v : Fin m, nid v = x))
    (hc2 : 2 ≤ c) (ha2 : 2 ≤ aLen) (hm_le_cap : m ≤ cap)
    (hN_le_cap : N ≤ cap) (ha_le_cap : aLen ≤ cap) (ha_le_hLim : aLen ≤ hLim)
    (hseqN2_lt : seqN c aLen 2 < N) (hseqH2_le : seqH c aLen 2 ≤ hLim)
    (hna_lt_ha : seqN c aLen aLen < seqH c aLen aLen)
    (hrel : ∀ i, 1 ≤ i → i < aLen →
      seqN c aLen i = seqN c aLen (i + 1) * seqH c aLen (i + 1) ∧
      c * seqH c aLen (i + 1) = seqH c aLen i ∧ seqH c aLen i ≤ seqN c aLen i)
    (hc_ge_pot : 20 * Cpot * Llog ≤ c)
    (hws_scal : c + hLim + 4 * cap + 64 < 2 ^ ws)
    (hseq_eq : ∀ i, 2 ≤ i → i ≤ aLen →
      hs.getD i 0 = seqH c aLen i ∧ ns.getD i 0 = seqN c aLen i)
    {st : HiUnbalState}
    (hinv_ex : DynUnbalLoopInv T nid c aLen Cpot Llog st) (hpos : 0 < st.stN.length) :
    HiUnbalStepLivePre ws (fun x => ∃ v : Fin m, nid v = x)
      ⟨cap, aLen, cap, cap, cap, leftL, rightL, heightL, sizeL, hs, ns, st⟩ ∧
    let st' := hiUnbalStepModel cap aLen leftL rightL heightL sizeL hs ns st
    DynUnbalLoopInv T nid c aLen Cpot Llog st' ∧
    st.outW.length < st'.outW.length := by
  obtain ⟨stN_fin, outW_fin, hinv⟩ := hinv_ex
  wr_set top := st.stN.length
  wr_set top1 := top - 1
  have hstN_len : stN_fin.length = top := by dsimp only [top]; rw [← hinv.stN_map, List.length_map]
  have htop1_lt : top1 < stN_fin.length := by wr_omega
  wr_set r : Fin m := stN_fin[top1]'htop1_lt
  wr_set j : ℕ := st.stJ.getD top1 0
  have hr_nid : st.stN.getD top1 0 = nid r := by
    rw [← hinv.stN_map, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map]
  obtain ⟨hj1, hja, hr_deep, hr_small⟩ := hinv.stack_ok top1 htop1_lt
  have hr_live : ∃ v : Fin m, nid v = nid r := ⟨r, rfl⟩
  have hHr : heightL.getD (nid r) 0 = T.height r := hH r
  obtain ⟨P, side, hPmap, hSmap, hPnd, hSnd, hPlen, hSlen, hPref, hTop, hSum, hAppEq, hAppP,
    hAppD, hAppC⟩ :=
    hiLongestPathModel_tree_props T leftL rightL heightL nid hnid_lt hch hH (T.height r) r le_rfl
  wr_set lp := hiLongestPathModel cap leftL rightL heightL (heightL.getD (nid r) 0) (nid r)
  have hPmap' : P.map nid = lp.1 := by rw [hPmap, ← hHr]
  have hSmap' : side.map nid = lp.2 := by rw [hSmap, ← hHr]
  wr_set stN1_fin := stN_fin.take top1
  have hstN1_len : stN1_fin.length = top1 := by simp [stN1_fin, hstN_len, top1]
  have hstN_split : stN_fin = stN1_fin ++ [r] := by
    have h1 := List.take_append_drop top1 stN_fin
    have h2 : stN_fin.drop top1 = [r] := by
      apply List.ext_getElem
      · simp; wr_omega
      · intro idx hi1 hi2
        simp only [List.length_singleton] at hi2
        have hi0 : idx = 0 := by wr_omega
        subst hi0; simp [List.getElem_drop, r]
    rw [h2] at h1; exact h1.symm
  have hr_not_stN1 : r ∉ stN1_fin := by
    have hnd := hinv.stN_nodup
    rw [hstN_split, List.nodup_append] at hnd
    exact fun hm => hnd.2.2 r hm r (List.mem_singleton.mpr rfl) rfl
  have hstN1_nodup : stN1_fin.Nodup := by
    have hnd := hinv.stN_nodup
    rw [hstN_split, List.nodup_append] at hnd; exact hnd.1
  have hr_mem_stN : r ∈ stN_fin := List.getElem_mem htop1_lt
  have houtW_add_H : st.outW.length + T.height r ≤ m := by
    have hdisj := hinv.stack_disj_outW r hr_mem_stN
    have h1 : outW_fin.toFinset.card + (T.subtree r).card ≤ m := by
      have hu := Finset.card_union_of_disjoint hdisj.symm
      have hle := Finset.card_le_univ (outW_fin.toFinset ∪ T.subtree r)
      rw [Fintype.card_fin] at hle; wr_omega
    have h2 : st.outW.length = outW_fin.toFinset.card := by
      rw [← hinv.outW_map, List.length_map, List.toFinset_card_of_nodup hinv.outW_nodup]
    have h3 : T.height r ≤ (T.subtree r).card := T.height_le_size r
    wr_omega
  have htop1_add_side : top1 + side.length ≤ m := by
    have hdisj_st : Disjoint stN1_fin.toFinset side.toFinset := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hx1)
      have hxr : x ≠ r := fun heq => hr_not_stN1 (heq ▸ List.mem_toFinset.mp hx1)
      have hx_sub : x ∈ T.subtree r := (hAppP x (hAppEq ▸ hx2)).1
      have hd := hinv.stack_disj_pair (List.mem_toFinset.mpr hx_stN) (List.mem_toFinset.mpr hr_mem_stN) hxr
      exact Finset.disjoint_left.mp hd (T.self_mem_subtree x) hx_sub
    have h1 : stN1_fin.toFinset.card + side.toFinset.card ≤ m := by
      have hu := Finset.card_union_of_disjoint hdisj_st
      have hle := Finset.card_le_univ (stN1_fin.toFinset ∪ side.toFinset)
      rw [Fintype.card_fin] at hle; wr_omega
    rw [List.toFinset_card_of_nodup hstN1_nodup, List.toFinset_card_of_nodup hSnd, hstN1_len] at h1
    exact h1
  have htop_le_m : top ≤ m := by
    have h1 : stN_fin.toFinset.card ≤ m := by
      have := Finset.card_le_univ stN_fin.toFinset; rwa [Fintype.card_fin] at this
    rw [List.toFinset_card_of_nodup hinv.stN_nodup, hstN_len] at h1; exact h1
  have hside_lt_cap : ∀ x ∈ lp.2, x < cap := by
    intro x hx; rw [← hSmap', List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx; exact hnid_lt v
  have hlp2_len : lp.2.length = side.length := by rw [← hSmap', List.length_map]
  have hja_ws : j < aLen →
      cap + cap + hs.getD (j + 1) 0 + ns.getD (j + 1) 0 + (j + 1) + 32 < 2 ^ ws := by
    intro hlt
    obtain ⟨hhj, hnj⟩ := hseq_eq (j + 1) (by wr_omega) (by wr_omega)
    have hH_le_2 : seqH c aLen (j + 1) ≤ seqH c aLen 2 := by
      unfold seqH; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have hN_le_2 : seqN c aLen (j + 1) ≤ seqN c aLen 2 := by
      unfold seqN; apply Nat.pow_le_pow_right (by wr_omega)
      have h1 := two_mul_triNum (aLen - (j + 1) + 1)
      have h2 := two_mul_triNum (aLen - 2 + 1)
      have h3 : (aLen - (j + 1) + 1) * (aLen - (j + 1) + 1 + 1) ≤
          (aLen - 2 + 1) * (aLen - 2 + 1 + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
      wr_omega
    rw [hhj, hnj]; wr_omega
  have hstepPre : HiUnbalStepLivePre ws (fun x => ∃ v : Fin m, nid v = x)
      ⟨cap, aLen, cap, cap, cap, leftL, rightL, heightL, sizeL, hs, ns, st⟩ := by
    refine ⟨hpos, by rw [hinv.stJ_len, hstN_len], by dsimp only; wr_omega,
      hL_len, hR_len, hH_len, hS_len, hhs_len, hns_len,
      hr_nid ▸ hr_live, hlive, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (hiLongestPathModel cap leftL rightL heightL
        (heightL.getD (st.stN.getD top1 0) 0) (st.stN.getD top1 0)).1.length =
        heightL.getD (st.stN.getD top1 0) 0
      rw [hr_nid]; change lp.1.length = heightL.getD (nid r) 0
      rw [← hPmap', List.length_map, hPlen, hHr]
    · change st.outW.length + heightL.getD (st.stN.getD top1 0) 0 ≤ cap
      rw [hr_nid, hHr]; wr_omega
    · change heightL.getD (st.stN.getD top1 0) 0 ≤ cap
      rw [hr_nid, hHr]; wr_omega
    · change top1 + (hiLongestPathModel cap leftL rightL heightL
        (heightL.getD (st.stN.getD top1 0) 0) (st.stN.getD top1 0)).2.length ≤ cap
      rw [hr_nid]; change top1 + lp.2.length ≤ cap; wr_omega
    · intro s0 hs0
      change s0 ∈ (hiLongestPathModel cap leftL rightL heightL
        (heightL.getD (st.stN.getD top1 0) 0) (st.stN.getD top1 0)).2 at hs0
      rw [hr_nid] at hs0; exact hside_lt_cap s0 hs0
    · intro hlt; exact hja_ws hlt
    · dsimp only; wr_omega
  wr_set hNext := hs.getD (j + 1) 0
  wr_set nNext := ns.getD (j + 1) 0
  obtain ⟨hhNext_eq, hnNext_eq⟩ := hseq_eq (j + 1) (by wr_omega) (by wr_omega)
  wr_set pushed_fin : List (Fin m) := side.filter fun t =>
    decide (seqH c aLen (j + 1) ≤ T.height t ∧ T.size t < seqN c aLen (j + 1))
  have hpushed_map : pushed_fin.map nid =
      hiFilterPushModel lp.2 heightL sizeL hNext nNext := by
    unfold hiFilterPushModel
    rw [← hSmap', List.filter_map]
    congr 1
    apply List.filter_congr
    intro t _
    simp only [Function.comp_apply, hNext, nNext, hH t, hSz t, hhNext_eq, hnNext_eq]
  have hpushed_toFinset : pushed_fin.toFinset =
      ubAppStrict T (seqH c aLen) (seqN c aLen) P.toFinset j := by
    ext t
    simp only [pushed_fin, ubAppStrict, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      Finset.mem_filter, ← hAppEq]
  have hst'_eq : hiUnbalStepModel cap aLen leftL rightL heightL sizeL hs ns st =
      { stN := (stN1_fin ++ pushed_fin).map nid,
        stJ := st.stJ.take top1 ++ List.replicate pushed_fin.length (j + 1),
        outW := (outW_fin ++ P).map nid } := by
    unfold hiUnbalStepModel
    dsimp only
    have hr_nid' : st.stN.getD (st.stN.length - 1) 0 = nid r := hr_nid
    have hj_eq' : st.stJ.getD (st.stN.length - 1) 0 = j := rfl
    have hja' : j < aLen := hja
    simp only [hr_nid', hj_eq', hja', ↓reduceIte]
    have htake_map : st.stN.take top1 = stN1_fin.map nid := by
      rw [← hinv.stN_map, List.map_take]
    have hplen : (hiFilterPushModel lp.2 heightL sizeL hNext nNext).length =
        pushed_fin.length := by rw [← hpushed_map, List.length_map]
    congr 1
    · rw [List.map_append, ← htake_map, hpushed_map]
    · rw [← hplen]
    · rw [List.map_append, hinv.outW_map, hPmap']
  have hP_disj_outW : Disjoint P.toFinset outW_fin.toFinset :=
    (hinv.stack_disj_outW r hr_mem_stN).mono_left hPref.2.1
  have hP_disj_stN1 : ∀ x ∈ stN1_fin, Disjoint (T.subtree x) P.toFinset := by
    intro x hx
    have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ hx
    have hxr : x ≠ r := fun heq => hr_not_stN1 (heq ▸ hx)
    exact (hinv.stack_disj_pair (List.mem_toFinset.mpr hx_stN)
      (List.mem_toFinset.mpr hr_mem_stN) hxr).mono_right hPref.2.1
  have hpushed_sub_side : ∀ t ∈ pushed_fin, t ∈ side := fun t ht => (List.mem_filter.mp ht).1
  have hpushed_sub_appP : ∀ t ∈ pushed_fin, t ∈ T.appendices P.toFinset := fun t ht =>
    hAppEq ▸ List.mem_toFinset.mpr (hpushed_sub_side t ht)
  have hpushed_sub_subr : ∀ t ∈ pushed_fin, T.subtree t ⊆ T.subtree r := fun t ht z hz =>
    (T.mem_subtree_iff).mpr (T.ancestor_trans
      ((T.mem_subtree_iff).mp (hAppP t (hpushed_sub_appP t ht)).1)
      ((T.mem_subtree_iff).mp hz))
  have hstN'_nodup : (stN1_fin ++ pushed_fin).Nodup := by
    rw [List.nodup_append]
    refine ⟨hstN1_nodup, hSnd.filter _, fun x hx y hy hxy => ?_⟩
    subst hxy
    have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ hx
    have hxr : x ≠ r := fun heq => hr_not_stN1 (heq ▸ hx)
    have hx_subr : x ∈ T.subtree r := (hAppP x (hpushed_sub_appP x hy)).1
    exact Finset.disjoint_left.mp
      (hinv.stack_disj_pair (List.mem_toFinset.mpr hx_stN) (List.mem_toFinset.mpr hr_mem_stN) hxr)
      (T.self_mem_subtree x) hx_subr
  have houtW'_nodup : (outW_fin ++ P).Nodup := by
    rw [List.nodup_append]
    refine ⟨hinv.outW_nodup, hPnd, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp hP_disj_outW (List.mem_toFinset.mpr hy) (List.mem_toFinset.mpr hx)
  have hstack'_ok : ∀ i (hi : i < (stN1_fin ++ pushed_fin).length),
      let r' := (stN1_fin ++ pushed_fin)[i]'hi
      let j' := (st.stJ.take top1 ++ List.replicate pushed_fin.length (j + 1)).getD i 0
      1 ≤ j' ∧ j' < aLen ∧ seqH c aLen j' ≤ T.height r' ∧ T.size r' < seqN c aLen j' := by
    intro i hi
    dsimp only
    by_cases hilt : i < top1
    · have hr'_eq : (stN1_fin ++ pushed_fin)[i]'hi = stN_fin[i]'(by wr_omega) := by
        rw [List.getElem_append_left (by wr_omega)]; simp [stN1_fin]
      have hj'_eq : (st.stJ.take top1 ++ List.replicate pushed_fin.length (j + 1)).getD i 0 =
          st.stJ.getD i 0 := by
        have htake_len : (st.stJ.take top1).length = top1 := by
          rw [List.length_take]; have := hinv.stJ_len; wr_omega
        rw [List.getD_eq_getElem _ _ (by simp [htake_len]; wr_omega),
          List.getElem_append_left (by wr_omega), List.getElem_take,
          List.getD_eq_getElem _ _ (by have := hinv.stJ_len; wr_omega)]
      rw [hr'_eq, hj'_eq]
      exact hinv.stack_ok i (by wr_omega)
    · have htake_len : (st.stJ.take top1).length = top1 := by
        rw [List.length_take]; have := hinv.stJ_len; wr_omega
      have hi_sub : i - top1 < pushed_fin.length := by simp at hi; wr_omega
      have hr'_mem : (stN1_fin ++ pushed_fin)[i]'hi ∈ pushed_fin := by
        rw [List.getElem_append_right (by wr_omega)]
        exact List.getElem_mem (by rw [hstN1_len]; exact hi_sub)
      have hj'_eq : (st.stJ.take top1 ++ List.replicate pushed_fin.length (j + 1)).getD i 0 = j + 1 := by
        rw [List.getD_eq_getElem _ _ (by simp [htake_len]; wr_omega),
          List.getElem_append_right (by wr_omega), List.getElem_replicate]
      rw [hj'_eq]
      have hfilt := decide_eq_true_eq.mp (List.mem_filter.mp hr'_mem).2
      have hj1_lt : j + 1 < aLen := by
        by_contra hnot
        have heq : j + 1 = aLen := by wr_omega
        have hhs := T.height_le_size ((stN1_fin ++ pushed_fin)[i]'hi)
        rw [heq] at hfilt; wr_omega
      exact ⟨by wr_omega, hj1_lt, hfilt.1, hfilt.2⟩
  have hstack'_disj_pair : Set.PairwiseDisjoint ((stN1_fin ++ pushed_fin).toFinset : Set (Fin m)) T.subtree := by
    intro x hx y hy hne
    change Disjoint (T.subtree x) (T.subtree y)
    rw [Finset.mem_coe, List.toFinset_append, Finset.mem_union] at hx hy
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hx1)
      have hy_stN : y ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hy1)
      exact hinv.stack_disj_pair (List.mem_toFinset.mpr hx_stN) (List.mem_toFinset.mpr hy_stN) hne
    · have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hx1)
      have hxr : x ≠ r := fun heq => hr_not_stN1 (heq ▸ List.mem_toFinset.mp hx1)
      exact (hinv.stack_disj_pair (List.mem_toFinset.mpr hx_stN) (List.mem_toFinset.mpr hr_mem_stN) hxr).mono_right
        (hpushed_sub_subr y (List.mem_toFinset.mp hy2))
    · have hy_stN : y ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hy1)
      have hyr : y ≠ r := fun heq => hr_not_stN1 (heq ▸ List.mem_toFinset.mp hy1)
      exact (hinv.stack_disj_pair (List.mem_toFinset.mpr hr_mem_stN) (List.mem_toFinset.mpr hy_stN) hyr.symm).mono_left
        (hpushed_sub_subr x (List.mem_toFinset.mp hx2))
    · exact hAppD (hpushed_sub_appP x (List.mem_toFinset.mp hx2))
        (hpushed_sub_appP y (List.mem_toFinset.mp hy2)) hne
  have hstack'_disj_outW : ∀ x ∈ stN1_fin ++ pushed_fin, Disjoint (T.subtree x) (outW_fin ++ P).toFinset := by
    intro x hx
    rw [List.toFinset_append, Finset.disjoint_union_right]
    rcases List.mem_append.mp hx with hx1 | hx2
    · have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ hx1
      exact ⟨hinv.stack_disj_outW x hx_stN, hP_disj_stN1 x hx1⟩
    · exact ⟨(hinv.stack_disj_outW r hr_mem_stN).mono_left (hpushed_sub_subr x hx2),
        disjoint_subtree_of_mem_appendices T hPref (hpushed_sub_appP x hx2)⟩
  have hprefix' : T.root ∈ outW_fin ++ P ∧
      T.IsPrefix (outW_fin ++ P).toFinset ∧
      (stN1_fin ++ pushed_fin).toFinset ⊆ T.appendices (outW_fin ++ P).toFinset := by
    rcases hinv.prefix_or_init with ⟨hout_nil, hstN_root, -⟩ | ⟨hroot_in, hpref_out, hstN_app⟩
    · have hr_root : r = T.root := by
        have : r ∈ [T.root] := hstN_root ▸ hr_mem_stN; simpa using this
      have hstN1_nil : stN1_fin = [] := by
        have : stN1_fin.length = 0 := by rw [hstN1_len]; simp [top1, top, ← hstN_len, hstN_root]
        exact List.eq_nil_of_length_eq_zero this
      rw [hout_nil, List.nil_append, hstN1_nil, List.nil_append]
      have hpr := isPrefix_of_isSubtreePrefix_root T (hr_root ▸ hPref)
      refine ⟨List.mem_toFinset.mp (hr_root ▸ hPref.1), hpr.1, fun x hx =>
        hpushed_sub_appP x (List.mem_toFinset.mp hx)⟩
    · have hr_app : r ∈ T.appendices outW_fin.toFinset :=
        hstN_app (List.mem_toFinset.mpr hr_mem_stN)
      refine ⟨List.mem_append_left _ hroot_in, ?_, ?_⟩
      · intro v hv p hp
        rw [List.toFinset_append, Finset.mem_union] at hv ⊢
        rcases hv with hvO | hvP
        · exact Or.inl (hpref_out v hvO p hp)
        · by_cases hvr : v = r
          · obtain ⟨-, q, hqO, hqr⟩ := (T.mem_appendices_iff).mp hr_app
            have : p = q := Option.some.inj (hp.symm.trans (hvr ▸ hqr))
            exact Or.inl (this ▸ hqO)
          · exact Or.inr (hPref.2.2 v hvP hvr p hp)
      · intro x hx
        rw [List.toFinset_append, Finset.mem_union] at hx
        rw [T.mem_appendices_iff, List.toFinset_append]
        rcases hx with hx1 | hx2
        · have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hx1)
          obtain ⟨hx_notO, p, hpO, hpx⟩ := (T.mem_appendices_iff).mp (hstN_app (List.mem_toFinset.mpr hx_stN))
          refine ⟨?_, p, Finset.mem_union_left _ hpO, hpx⟩
          rw [Finset.mem_union]; rintro (hxO | hxP)
          · exact hx_notO hxO
          · exact Finset.disjoint_left.mp (hP_disj_stN1 x (List.mem_toFinset.mp hx1))
              (T.self_mem_subtree x) hxP
        · obtain ⟨hx_notP, p, hpP, hpx⟩ := (T.mem_appendices_iff).mp (hpushed_sub_appP x (List.mem_toFinset.mp hx2))
          refine ⟨?_, p, Finset.mem_union_right _ hpP, hpx⟩
          rw [Finset.mem_union]; rintro (hxO | hxP)
          · exact Finset.disjoint_left.mp (hinv.stack_disj_outW r hr_mem_stN)
              (hAppP x (hpushed_sub_appP x (List.mem_toFinset.mp hx2))).1 hxO
          · exact hx_notP hxP
  have htopDown' : ∀ i j (hi : i < (outW_fin ++ P).length) (hj : j < (outW_fin ++ P).length),
      T.parent (outW_fin ++ P)[i] = some (outW_fin ++ P)[j] → j < i := by
    intro i j hi hj hpij
    by_cases hiO : i < outW_fin.length <;> by_cases hjO : j < outW_fin.length
    · rw [List.getElem_append_left hiO, List.getElem_append_left hjO] at hpij
      exact hinv.topDown i j hiO hjO hpij
    · exfalso
      rw [List.getElem_append_left hiO, List.getElem_append_right (by wr_omega)] at hpij
      rcases hinv.prefix_or_init with ⟨hout_nil, -⟩ | ⟨-, hpref_out, -⟩
      · simp [hout_nil] at hiO
      · have hv_in : P[j - outW_fin.length]'(by simp at hj; wr_omega) ∈ outW_fin.toFinset :=
          hpref_out _ (List.mem_toFinset.mpr (List.getElem_mem hiO)) _ hpij
        exact Finset.disjoint_left.mp hP_disj_outW
          (List.mem_toFinset.mpr (List.getElem_mem (by simp at hj; wr_omega))) hv_in
    · wr_omega
    · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega)] at hpij
      have := hTop (i - outW_fin.length) (j - outW_fin.length)
        (by simp at hi; wr_omega) (by simp at hj; wr_omega) hpij
      wr_omega
  have happ_done_eq :
      T.appendices (outW_fin ++ P).toFinset \ (stN1_fin ++ pushed_fin).toFinset =
      (T.appendices outW_fin.toFinset \ stN_fin.toFinset) ∪
        (T.appendices P.toFinset \ pushed_fin.toFinset) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, List.toFinset_append, T.mem_appendices_iff]
    have hstN_fin_eq : stN_fin.toFinset = insert r stN1_fin.toFinset := by
      rw [hstN_split, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      ext y; simp [or_comm]
    rw [hstN_fin_eq]
    constructor
    · rintro ⟨⟨hx_notOP, p, hpOP, hpx⟩, hx_notSt⟩
      push Not at hx_notOP hx_notSt
      rcases hpOP with hpO | hpP
      · left
        refine ⟨⟨hx_notOP.1, p, hpO, hpx⟩, ?_⟩
        rw [Finset.mem_insert]; rintro (rfl | hx1)
        · exact hx_notOP.2 hPref.1
        · exact hx_notSt.1 hx1
      · right
        exact ⟨⟨hx_notOP.2, p, hpP, hpx⟩, hx_notSt.2⟩
    · rintro (⟨⟨hx_notO, p, hpO, hpx⟩, hx_notStN⟩ | ⟨⟨hx_notP, p, hpP, hpx⟩, hx_notPush⟩)
      · rw [Finset.mem_insert] at hx_notStN; push Not at hx_notStN
        refine ⟨⟨?_, p, Or.inl hpO, hpx⟩, ?_⟩
        · rintro (hxO | hxP)
          · exact hx_notO hxO
          · have hx_subr : x ∈ T.subtree r := hPref.2.1 hxP
            have hax : T.Ancestor r x := (T.mem_subtree_iff).mp hx_subr
            have hqp : T.Ancestor r p := T.ancestor_parent_of_ne hax hx_notStN.1.symm hpx
            exact Finset.disjoint_left.mp (hinv.stack_disj_outW r hr_mem_stN)
              ((T.mem_subtree_iff).mpr hqp) hpO
        · rintro (hx1 | hx2)
          · exact hx_notStN.2 hx1
          · have hx_subr : x ∈ T.subtree r := (hAppP x (hpushed_sub_appP x (List.mem_toFinset.mp hx2))).1
            have hax : T.Ancestor r x := (T.mem_subtree_iff).mp hx_subr
            have hqp : T.Ancestor r p := T.ancestor_parent_of_ne hax hx_notStN.1.symm hpx
            exact Finset.disjoint_left.mp (hinv.stack_disj_outW r hr_mem_stN)
              ((T.mem_subtree_iff).mpr hqp) hpO
      · refine ⟨⟨?_, p, Or.inr hpP, hpx⟩, ?_⟩
        · rintro (hxO | hxP)
          · exact Finset.disjoint_left.mp (hinv.stack_disj_outW r hr_mem_stN)
              (hAppP x ((T.mem_appendices_iff).mpr ⟨hx_notP, p, hpP, hpx⟩)).1 hxO
          · exact hx_notP hxP
        · rintro (hx1 | hx2)
          · have hx_stN : x ∈ stN_fin := by rw [hstN_split]; exact List.mem_append_left _ (List.mem_toFinset.mp hx1)
            have hxr : x ≠ r := fun heq => hr_not_stN1 (heq ▸ List.mem_toFinset.mp hx1)
            have hx_subr : x ∈ T.subtree r :=
              (hAppP x ((T.mem_appendices_iff).mpr ⟨hx_notP, p, hpP, hpx⟩)).1
            exact Finset.disjoint_left.mp
              (hinv.stack_disj_pair (List.mem_toFinset.mpr hx_stN) (List.mem_toFinset.mpr hr_mem_stN) hxr)
              (T.self_mem_subtree x) hx_subr
          · exact hx_notPush hx2
  have happ_done_disj :
      Disjoint (T.appendices outW_fin.toFinset \ stN_fin.toFinset)
        (T.appendices P.toFinset \ pushed_fin.toFinset) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨hx1_app, hx1_notSt⟩ := Finset.mem_sdiff.mp hx1
    obtain ⟨hx2_app, -⟩ := Finset.mem_sdiff.mp hx2
    obtain ⟨-, p, hpO, hpx⟩ := (T.mem_appendices_iff).mp hx1_app
    have hx_ne_r : x ≠ r := fun heq => hx1_notSt (heq ▸ List.mem_toFinset.mpr hr_mem_stN)
    have hx_subr : x ∈ T.subtree r := (hAppP x hx2_app).1
    have hqp : T.Ancestor r p :=
      T.ancestor_parent_of_ne ((T.mem_subtree_iff).mp hx_subr) hx_ne_r.symm hpx
    exact Finset.disjoint_left.mp (hinv.stack_disj_outW r hr_mem_stN)
      ((T.mem_subtree_iff).mpr hqp) hpO
  have hP_claim := dynImprove_claim_6_3 T (seqH c aLen) (seqN c aLen)
    (by rw [List.toFinset_card_of_nodup hPnd, hPlen]) hSum hAppP hAppD hAppC
    hr_deep (le_of_lt hr_small) (hrel j hj1 hja).1 (hrel j hj1 hja).2.1
    (Nat.one_le_pow _ _ (by wr_omega)) (Nat.one_le_pow _ _ (by wr_omega)) hc_ge_pot
  rw [← hpushed_toFinset] at hP_claim
  have hpot_ineq' :
      2 * Cpot * ((outW_fin ++ P).toFinset.card +
        ∑ t ∈ T.appendices (outW_fin ++ P).toFinset \ (stN1_fin ++ pushed_fin).toFinset,
          T.height t) * Llog ≤
        ∑ t ∈ (outW_fin ++ P).toFinset, T.height t := by
    rw [happ_done_eq, Finset.sum_union happ_done_disj, List.toFinset_append,
      Finset.card_union_of_disjoint hP_disj_outW.symm, Finset.sum_union hP_disj_outW.symm]
    have hprev := hinv.pot_ineq
    have hdist :
        2 * Cpot * (outW_fin.toFinset.card + P.toFinset.card +
          ((∑ t ∈ T.appendices outW_fin.toFinset \ stN_fin.toFinset, T.height t) +
           ∑ t ∈ T.appendices P.toFinset \ pushed_fin.toFinset, T.height t)) * Llog =
        2 * Cpot * (outW_fin.toFinset.card +
          ∑ t ∈ T.appendices outW_fin.toFinset \ stN_fin.toFinset, T.height t) * Llog +
        2 * Cpot * (P.toFinset.card +
          ∑ t ∈ T.appendices P.toFinset \ pushed_fin.toFinset, T.height t) * Llog := by
      ring
    rw [hdist]; wr_omega
  have hinv' : DynUnbalLoopInv T nid c aLen Cpot Llog
      (hiUnbalStepModel cap aLen leftL rightL heightL sizeL hs ns st) := by
    rw [hst'_eq]
    exact ⟨stN1_fin ++ pushed_fin, outW_fin ++ P,
      ⟨rfl, rfl, by simp [List.length_take, hinv.stJ_len, hstN1_len, top1]; wr_omega,
       hstN'_nodup, houtW'_nodup, hstack'_ok, hstack'_disj_pair, hstack'_disj_outW,
       Or.inr hprefix', htopDown', hpot_ineq'⟩⟩
  have hgrow : st.outW.length <
      (hiUnbalStepModel cap aLen leftL rightL heightL sizeL hs ns st).outW.length := by
    rw [hst'_eq, ← hinv.outW_map]
    have hH1 : 1 ≤ T.height r := T.one_le_height r
    simp [List.length_append, hPlen]; wr_omega
  exact ⟨hstepPre, hinv', hgrow⟩

/-- **Full combinatorial correctness of `hiUnbalLoopModel` on `DynTDCoreValid`:**
when `m < leanShrinkThreshLin M k s.n` and `leanHeightLimitLin M k s.n ≤ D.tree.height D.tree.root`,
proves `c < N`, `2 ≤ a = heightSeqLen c N`, `HiUnbalLoopLivePre` for `fuel = m`, termination with
empty stack, and existence of `W_fin : List (Fin m)` whose `nid`-map equals `stF.outW.reverse`,
satisfying `RefPrefixOk D W_fin` and Claim 6.4 (`2 * refPotSlack ≤ ∑ height`). -/
theorem dynImprove_unbalLoop_correct {ws numColors m M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {aArr : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h aArr s D nid)
    (hm_lt : m < leanShrinkThreshLin M k s.n)
    (hh_ge : leanHeightLimitLin M k s.n ≤ D.tree.height D.tree.root)
    (hws_scal : leanHeightStepCLin M k s.n + leanHeightLimitLin M k s.n + 4 * h.cap + 64 < 2 ^ ws)
    {hs ns : List ℕ}
    (hhs_len : hs.length = heightSeqLen (leanHeightStepCLin M k s.n) (leanShrinkThreshLin M k s.n) + 1)
    (hns_len : ns.length = heightSeqLen (leanHeightStepCLin M k s.n) (leanShrinkThreshLin M k s.n) + 1)
    (hseq_eq : ∀ i, 2 ≤ i → i ≤ heightSeqLen (leanHeightStepCLin M k s.n) (leanShrinkThreshLin M k s.n) →
      hs.getD i 0 = seqH (leanHeightStepCLin M k s.n)
        (heightSeqLen (leanHeightStepCLin M k s.n) (leanShrinkThreshLin M k s.n)) i ∧
      ns.getD i 0 = seqN (leanHeightStepCLin M k s.n)
        (heightSeqLen (leanHeightStepCLin M k s.n) (leanShrinkThreshLin M k s.n)) i) :
    let c := leanHeightStepCLin M k s.n
    let N := leanShrinkThreshLin M k s.n
    let aLen := heightSeqLen c N
    let Live : ℕ → Prop := fun x => ∃ v : Fin m, nid v = x
    let stepIn : HiUnbalStepIn :=
      ⟨h.cap, aLen, h.cap, h.cap, h.cap, aArr.left, aArr.right, aArr.height, aArr.size,
        hs, ns, ⟨[h.root], [1], []⟩⟩
    let stF := hiUnbalLoopModel h.cap aLen aArr.left aArr.right aArr.height aArr.size hs ns
      m ⟨[h.root], [1], []⟩
    c < N ∧ 2 ≤ aLen ∧
    seqN c aLen 2 < N ∧ seqH c aLen 2 ≤ leanHeightLimitLin M k s.n ∧
    HiUnbalLoopLivePre ws Live stepIn m ∧
    stF.stN.length = 0 ∧ stF.outW.length ≤ m ∧
    ∃ W_fin : List (Fin m),
      W_fin.map nid = stF.outW.reverse ∧
      RefPrefixOk D W_fin ∧
      2 * refPotSlack M k D.toRootedTD W_fin.toFinset ≤
        ∑ t ∈ W_fin.toFinset, D.tree.height t := by
  intro c N aLen Live stepIn stF
  have hcl := hv.clRep
  have hcap_eq : h.cap = dynCap M k s.n := hv.params.2.2.2.2.2.2.1
  have hm_le_cap : m ≤ h.cap := le_of_lt (lt_of_lt_of_le hm_lt (hcap_eq ▸ dynShrinkThreshLin_le_dynCap M k s.n))
  have hsz_root : D.tree.size D.tree.root = m := by
    unfold RootedTree.size
    have huniv : D.tree.subtree D.tree.root = Finset.univ := by
      ext v; simp [RootedTree.mem_subtree_iff, D.tree.root_ancestor]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hh_le_m : D.tree.height D.tree.root ≤ m :=
    le_trans (D.tree.height_le_size D.tree.root) (le_of_eq hsz_root)
  have hc2 : 2 ≤ c := le_max_left 2 _
  have hc1_le_hL : c + 1 ≤ leanHeightLimitLin M k s.n := le_max_right _ _
  have hh1_le_hL : seqH c aLen 1 ≤ leanHeightLimitLin M k s.n := le_max_left _ _
  have hc_lt_N : c < N := by wr_omega
  obtain ⟨ha2, hh_dec, hn_dec, hN_le_n1, ⟨h1_lt_na, hna_lt_ha⟩, hrel, -⟩ := lemma_6_2 hc2 hc_lt_N
  have hseqN2_lt : seqN c aLen 2 < N := by
    have hmin := (heightSeqLen_spec (c := c) (N := N) hc2).2.2
    have hlt := hmin (aLen - 1) (by wr_omega) (by wr_omega)
    unfold seqN
    rwa [show aLen - 2 + 1 = aLen - 1 by wr_omega]
  have hseqH2_le : seqH c aLen 2 ≤ leanHeightLimitLin M k s.n :=
    le_trans (le_of_lt (hh_dec 1 le_rfl (by wr_omega))) hh1_le_hL
  have hlive : DynImproveLive h.cap aArr.left aArr.right aArr.height Live :=
    dynImproveLive_of_core hv
  have hL_le : Nat.log 2 m + 1 ≤ Nat.log 2 N + 1 :=
    Nat.add_le_add_right (Nat.log_mono_right (le_of_lt hm_lt)) 1
  have hc_ge_pot : 20 * leanRefinePotConst M k (leanSmallClosureC k) * (Nat.log 2 m + 1) ≤ c := by
    have h1 : 20 * leanRefinePotConst M k (leanSmallClosureC k) * (Nat.log 2 N + 1) ≤ c :=
      le_max_right _ _
    exact le_trans (Nat.mul_le_mul_left _ hL_le) h1
  wr_set Cpot := leanRefinePotConst M k (leanSmallClosureC k)
  wr_set Llog := Nat.log 2 m + 1
  have hN_le_cap : N ≤ h.cap := hcap_eq ▸ dynShrinkThreshLin_le_dynCap M k s.n
  have ha_le_cap : aLen ≤ h.cap :=
    le_trans (heightSeqLen_le_N hc2 (by have := leanShrinkThreshLin_pos M k s.n; wr_omega)) hN_le_cap
  have ha_le_hLim : aLen ≤ leanHeightLimitLin M k s.n := by
    have h1 : aLen ≤ 2 ^ aLen := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ aLen ≤ c ^ aLen := Nat.pow_le_pow_left hc2 aLen
    have h3 : c ^ aLen ≤ seqH c aLen 1 := by
      unfold seqH; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    wr_omega
  have hstep_pres : ∀ (st : HiUnbalState),
      DynUnbalLoopInv D.tree nid c aLen Cpot Llog st → 0 < st.stN.length →
      HiUnbalStepLivePre ws Live
        ⟨h.cap, aLen, h.cap, h.cap, h.cap, aArr.left, aArr.right, aArr.height, aArr.size, hs, ns, st⟩ ∧
      let st' := hiUnbalStepModel h.cap aLen aArr.left aArr.right aArr.height aArr.size hs ns st
      DynUnbalLoopInv D.tree nid c aLen Cpot Llog st' ∧
      st.outW.length < st'.outW.length :=
    fun _ hinv hpos =>
      dynImprove_unbalStep_pres hcl.wellSized.2.2.1 hcl.wellSized.2.2.2.1
        hcl.wellSized.2.2.2.2.2.2.2.1 hcl.wellSized.2.2.2.2.2.2.2.2.1 hhs_len hns_len
        hcl.nid_lt hcl.children_eq hcl.height_eq hcl.size_eq hlive hc2 ha2 hm_le_cap
        hN_le_cap ha_le_cap ha_le_hLim hseqN2_lt hseqH2_le hna_lt_ha hrel hc_ge_pot hws_scal hseq_eq hinv hpos
  have hloop_ind : ∀ fuel (st : HiUnbalState),
      DynUnbalLoopInv D.tree nid c aLen Cpot Llog st →
      m - st.outW.length ≤ fuel →
      HiUnbalLoopLivePre ws Live
        ⟨h.cap, aLen, h.cap, h.cap, h.cap, aArr.left, aArr.right, aArr.height, aArr.size, hs, ns, st⟩
        fuel ∧
      let stEnd := hiUnbalLoopModel h.cap aLen aArr.left aArr.right aArr.height aArr.size hs ns fuel st
      stEnd.stN.length = 0 ∧
      DynUnbalLoopInv D.tree nid c aLen Cpot Llog stEnd := by
    intro fuel
    induction fuel with
    | zero =>
      intro st hinv hrem
      obtain ⟨stN_fin, outW_fin, hinvA⟩ := hinv
      have hout_le : st.outW.length ≤ m := by
        have h1 := Finset.card_le_univ outW_fin.toFinset
        rw [Fintype.card_fin, List.toFinset_card_of_nodup hinvA.outW_nodup] at h1
        rw [← hinvA.outW_map, List.length_map]; exact h1
      have hstN0 : st.stN.length = 0 := by
        by_contra hne
        have hpos : 0 < st.stN.length := by wr_omega
        obtain ⟨-, ⟨stN', outW', hinv'⟩, hgrow⟩ := hstep_pres st ⟨stN_fin, outW_fin, hinvA⟩ hpos
        have h1 := Finset.card_le_univ outW'.toFinset
        rw [Fintype.card_fin, List.toFinset_card_of_nodup hinv'.outW_nodup] at h1
        rw [← hinv'.outW_map, List.length_map] at hgrow
        wr_omega
      exact ⟨hstN0, hstN0, ⟨stN_fin, outW_fin, hinvA⟩⟩
    | succ f ih =>
      intro st hinv hrem
      by_cases hpos : 0 < st.stN.length
      · obtain ⟨hstepPre, hinv', hgrow⟩ := hstep_pres st hinv hpos
        obtain ⟨hloopPre', hst0', hinvEnd⟩ := ih _ hinv' (by wr_omega)
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [HiUnbalLoopLivePre]; simp only [hpos, ↓reduceIte]
          exact ⟨hstepPre, hloopPre'⟩
        · dsimp only [hiUnbalLoopModel]; simp only [hpos, ↓reduceIte]; exact hst0'
        · dsimp only [hiUnbalLoopModel]; simp only [hpos, ↓reduceIte]; exact hinvEnd
      · refine ⟨?_, ?_, ?_⟩
        · dsimp only [HiUnbalLoopLivePre]; simp only [hpos, ↓reduceIte]
        · dsimp only [hiUnbalLoopModel]; simp only [hpos, ↓reduceIte]; wr_omega
        · dsimp only [hiUnbalLoopModel]; simp only [hpos, ↓reduceIte]; exact hinv
  have hinv0 : DynUnbalLoopInv D.tree nid c aLen Cpot Llog ⟨[h.root], [1], []⟩ := by
    refine ⟨[D.tree.root], [], ⟨?_, rfl, rfl, List.nodup_singleton _, List.nodup_nil, ?_, ?_, ?_,
      Or.inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩⟩
    · exact congrArg (· :: []) hcl.root_eq.symm
    · intro i hi
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by wr_omega
      subst hi0
      simp only [List.getElem_cons_zero, List.getD_cons_zero]
      exact ⟨le_rfl, by wr_omega, le_trans hh1_le_hL hh_ge,
        lt_of_lt_of_le (by rw [hsz_root]; exact hm_lt) hN_le_n1⟩
    · simp
    · simp
    · intro i _ hi; simp at hi
    · have hemp : D.tree.appendices ∅ = ∅ := by
        ext v; simp [RootedTree.mem_appendices_iff]
      simp [hemp]
  obtain ⟨hloopPre, hstN0, ⟨stN_finF, outW_finF, hinvF⟩⟩ :=
    hloop_ind m ⟨[h.root], [1], []⟩ hinv0 (by simp)
  have hstN_fin_nil : stN_finF = [] := by
    have : stN_finF.length = 0 := by
      have := congrArg List.length hinvF.stN_map; simp at this; wr_omega
    exact List.eq_nil_of_length_eq_zero this
  have hprefF : D.tree.root ∈ outW_finF ∧ D.tree.IsPrefix outW_finF.toFinset := by
    rcases hinvF.prefix_or_init with ⟨-, hroot, -⟩ | ⟨h1, h2, -⟩
    · rw [hstN_fin_nil] at hroot; cases hroot
    · exact ⟨h1, h2⟩
  wr_set W_fin := outW_finF.reverse
  have hW_toFinset : W_fin.toFinset = outW_finF.toFinset := List.toFinset_reverse
  have hW_len_le : stF.outW.length ≤ m := by
    have h1 := Finset.card_le_univ outW_finF.toFinset
    rw [Fintype.card_fin, List.toFinset_card_of_nodup hinvF.outW_nodup] at h1
    rw [← hinvF.outW_map, List.length_map]; exact h1
  have hW_ok : RefPrefixOk D W_fin := by
    refine ⟨?_, List.nodup_reverse.mpr hinvF.outW_nodup, hW_toFinset ▸ hprefF.2, ?_⟩
    · intro hnil
      have : outW_finF = [] := List.reverse_eq_nil_iff.mp hnil
      rw [this] at hprefF; exact List.not_mem_nil hprefF.1
    · intro i j hi hj hpij
      wr_set L := outW_finF.length
      have hi' : L - 1 - i < L := by simp [W_fin] at hi; wr_omega
      have hj' : L - 1 - j < L := by simp [W_fin] at hj; wr_omega
      have hgi : W_fin[i]'hi = outW_finF[L - 1 - i]'hi' := List.getElem_reverse hi
      have hgj : W_fin[j]'hj = outW_finF[L - 1 - j]'hj' := List.getElem_reverse hj
      rw [hgi, hgj] at hpij
      have hlt := hinvF.topDown (L - 1 - i) (L - 1 - j) hi' hj' hpij
      simp only [W_fin, List.length_reverse] at hi hj
      wr_omega
  have hW_claim : 2 * refPotSlack M k D.toRootedTD W_fin.toFinset ≤
      ∑ t ∈ W_fin.toFinset, D.tree.height t := by
    have hp := hinvF.pot_ineq
    rw [hstN_fin_nil, List.toFinset_nil, Finset.sdiff_empty, ← hW_toFinset] at hp
    unfold refPotSlack
    simpa only [Cpot, Llog, Nat.mul_assoc] using hp
  refine ⟨hc_lt_N, ha2, hseqN2_lt, hseqH2_le, hloopPre, hstN0, hW_len_le,
    W_fin, ?_, hW_ok, hW_claim⟩
  rw [← hinvF.outW_map, List.map_reverse]

end UnbalLoopCorrectness

end MinorDecomp.Dyn
