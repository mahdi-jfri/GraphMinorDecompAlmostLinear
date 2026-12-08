module

public import MinorDecomp.Dyn.WramLeanBinModel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Outer Binarization Invariant & `RootedTD` Construction (`binTreeModel_to_rootedTD`)

Inducts over `t = 0 .. D.k` on `binTreeModel` (`WramTDBinarize.lean`) using `binNodeFold_preserves`,
and constructs the binary `RootedTD (Fin m)` `Dbin` of `(G.adj, Finset.range G.n)` satisfying
`RcActiveTree` and all hypotheses of `rcLoopInv_init` (`WramLeanShallowRound.lean`) after
remapping sentinel `mCap ↦ m := st'.nextId`!
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp
open scoped Classical

section BinTreeOuter

/-- Outer invariant of `binTreeModel` after processing nodes `0 .. t - 1` (`t ≤ D.k`). -/
def BinTreeOuterInv {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    (mCap B0 t : ℕ) (st : BinTreeState) : Prop :=
  let K := D.k
  let R := treeDecompToRootedTD hD
  K ≤ st.nextId ∧ st.nextId ≤ K + t + (Finset.range t).sum (fun u =>
    if hu : u < K then (R.tree.children ⟨u, hu⟩).card else 0) ∧
  st.topBL.length = mCap ∧ st.topBag.length = mCap * B0 ∧
  st.cPar.length = mCap ∧ st.cLeft.length = mCap ∧ st.cRight.length = mCap ∧
  -- Free slots above `nextId`:
  (∀ x, st.nextId ≤ x → x < mCap →
    st.cPar.getD x mCap = mCap ∧ st.cLeft.getD x mCap = mCap ∧ st.cRight.getD x mCap = mCap) ∧
  -- Unprocessed real nodes `t ≤ u < K` still have no children attached:
  (∀ u, t ≤ u → u < K → st.cLeft.getD u mCap = mCap ∧ st.cRight.getD u mCap = mCap) ∧
  -- Root `0` has `cPar[0] = mCap`:
  st.cPar.getD 0 mCap = mCap ∧
  -- Origin map `orig : ℕ → Fin K` assigning each node `< st.nextId` to its original bag in `R`:
  ∃ orig : ℕ → Fin K,
    (∀ u (hu : u < K), orig u = ⟨u, hu⟩) ∧
    (∀ z, K ≤ z → z < st.nextId → (orig z).1 < t) ∧
    (∀ x < st.nextId,
      st.topBL.getD x 0 = (R.bag (orig x)).card ∧
      flatRow st.topBag B0 x = encodeBagRow B0 (R.bag (orig x))) ∧
    -- Every dummy node `z ∈ [K, nextId)` has a parent on the same `orig z` spine (strictly earlier, or `= orig z`):
    (∀ z, K ≤ z → z < st.nextId →
      let pz := st.cPar.getD z mCap
      pz < st.nextId ∧ orig pz = orig z ∧ (pz = (orig z).1 ∨ (K ≤ pz ∧ pz < z)) ∧
      (st.cLeft.getD pz mCap = z ∨ st.cRight.getD pz mCap = z)) ∧
    -- Every real node `v < K` with `R.tree.parent v = some u`:
    -- if `u.1 < t`, then `cPar[v] < nextId` with `orig (cPar[v]) = u` and `v` is a child of `cPar[v]`;
    -- if `t ≤ u.1`, then `cPar[v] = mCap`.
    (∀ v : Fin K, ∀ u : Fin K, R.tree.parent v = some u →
      if u.1 < t then
        let pv := st.cPar.getD v.1 mCap
        pv < st.nextId ∧ orig pv = u ∧ (st.cLeft.getD pv mCap = v.1 ∨ st.cRight.getD pv mCap = v.1)
      else st.cPar.getD v.1 mCap = mCap) ∧
    -- Conversely, every edge `cLeft[x] < mCap` / `cRight[x] < mCap` for `x < nextId` points into `< nextId`,
    -- is distinct (`cLeft ≠ cRight`), has `cPar` pointing back to `x`, and respects `orig`!
    (∀ x < st.nextId,
      (st.cLeft.getD x mCap < mCap →
        let l := st.cLeft.getD x mCap
        l < st.nextId ∧ st.cPar.getD l mCap = x ∧ l ≠ st.cRight.getD x mCap ∧
        ((∃ hlK : l < K, R.tree.parent ⟨l, hlK⟩ = some (orig x)) ∨ (K ≤ l ∧ orig l = orig x))) ∧
      (st.cRight.getD x mCap < mCap →
        let r := st.cRight.getD x mCap
        r < st.nextId ∧ st.cPar.getD r mCap = x ∧
        ((∃ hrK : r < K, R.tree.parent ⟨r, hrK⟩ = some (orig x)) ∨ (K ≤ r ∧ orig r = orig x))))

/-- Exact sum of child counts in any `RootedTree (Fin K)` equals `K - 1`. -/
lemma rootedTree_sum_children {K : ℕ} (T : RootedTree (Fin K)) :
    (Finset.range K).sum (fun u => if hu : u < K then (T.children ⟨u, hu⟩).card else 0) = K - 1 := by
  have hbij : (Finset.range K).sum (fun u => if hu : u < K then (T.children ⟨u, hu⟩).card else 0) =
      ∑ u : Fin K, (T.children u).card := by
    symm
    apply Finset.sum_bij (fun (u : Fin K) _ => u.1)
    · intro u _; exact Finset.mem_range.mpr u.2
    · intro a _ b _ h; exact Fin.ext h
    · intro u hu; exact ⟨⟨u, Finset.mem_range.mp hu⟩, Finset.mem_univ _, rfl⟩
    · intro u _; simp [u.2]
  rw [hbij]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)) : Set (Fin K)) (fun u => T.children u) := by
    intro u _ v _ huv; rw [Function.onFun, Finset.disjoint_left]
    intro w hwu hwv
    have h1 := (T.mem_children_iff).mp hwu; have h2 := (T.mem_children_iff).mp hwv
    rw [h1] at h2; exact huv (Option.some.inj h2)
  have hbi : (Finset.univ : Finset (Fin K)).biUnion (fun u => T.children u) = Finset.univ.erase T.root := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, RootedTree.mem_children_iff, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨u, hu⟩ rfl; rw [T.parent_root] at hu; cases hu
    · intro hne
      cases hp : T.parent w with
      | none => exact absurd (T.parent_eq_none_iff.mp hp) hne
      | some p => exact ⟨p, rfl⟩
  rw [← Finset.card_biUnion (by simpa using hdisj), hbi, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- Exact node bound `st'.nextId ≤ 2 * K - 1` (since `nextId` increases by at most `(treeChildren u).length`
at each `u`, and `∑ (treeChildren u).length = K - 1`)! -/
lemma treeChildren_length_eq_card {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {dist : List ℕ} (hbfs : BfsDist D.k (adjOf (dupPairs D.treeEdges)) 0 dist)
    (u : Fin D.k) :
    (treeChildren (adjOf (dupPairs D.treeEdges)) dist u.1).length =
      ((treeDecompToRootedTD hD).tree.children u).card := by
  have hspec := td_adjOf_dupPairs_spec hD
  have hnd : (treeChildren (adjOf (dupPairs D.treeEdges)) dist u.1).Nodup :=
    (hspec.2.2.1 u.1 u.2).filter _
  have hbfs_sp := bfs_eq_rootedTree_depth hD hbfs
  rw [← List.toFinset_card_of_nodup hnd]
  apply Finset.card_bij (fun (v : ℕ) hv =>
    ⟨v, hspec.1 u.1 u.2 v (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩)
  · intro v hv
    have hv_tc := List.mem_toFinset.mp hv
    exact ((treeDecompToRootedTD hD).tree.mem_children_iff).mpr ((hbfs_sp.2 u _).mp hv_tc)
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro v hv
    have hpar := ((treeDecompToRootedTD hD).tree.mem_children_iff).mp hv
    exact ⟨v.1, List.mem_toFinset.mpr ((hbfs_sp.2 u v).mpr hpar), rfl⟩

set_option maxHeartbeats 600000 in
/-- Outer induction on `binTreeModel` over `0 .. D.k - 1`. -/
theorem binTreeModel_outer_inv {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {mCap B0 : ℕ} (hcap : 2 * D.k ≤ mCap)
    {dist : List ℕ} (hbfs : BfsDist D.k (adjOf (dupPairs D.treeEdges)) 0 dist)
    {st0 : BinTreeState}
    (hnext0 : st0.nextId = D.k)
    (hbl0 : st0.topBL.length = mCap) (hbag0 : st0.topBag.length = mCap * B0)
    (hp0 : st0.cPar = List.replicate mCap mCap)
    (hl0 : st0.cLeft = List.replicate mCap mCap)
    (hr0 : st0.cRight = List.replicate mCap mCap)
    (hbag_init : ∀ u : Fin D.k,
      st0.topBL.getD u.1 0 = (D.bag u.1).card ∧
      flatRow st0.topBag B0 u.1 = encodeBagRow B0 (D.bag u.1)) :
    let Ga := adjOf (dupPairs D.treeEdges)
    let stF := binTreeModel Ga dist mCap B0 st0 D.k
    D.k ≤ stF.nextId ∧ stF.nextId ≤ 2 * D.k - 1 ∧
    BinTreeOuterInv hD mCap B0 D.k stF := by
  intro Ga stF
  wr_set R := treeDecompToRootedTD hD
  have hK_pos : 0 < D.k := by
    obtain ⟨t⟩ := hD.2.2.1.1.nonempty; exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
  have hspec := td_adjOf_dupPairs_spec hD
  have hbfs_sp := bfs_eq_rootedTree_depth hD hbfs
  -- Stronger bound `st.nextId ≤ D.k + ∑_{u < t} |(R.tree.children u)|`!
  have hloop : ∀ t ≤ D.k,
      let st := binTreeModel Ga dist mCap B0 st0 t
      st.nextId ≤ D.k + (Finset.range t).sum (fun u => if hu : u < D.k then (R.tree.children ⟨u, hu⟩).card else 0) ∧
      BinTreeOuterInv hD mCap B0 t st := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp [binTreeModel, hnext0], ?_⟩
      refine ⟨by simp [binTreeModel, hnext0], by simp [binTreeModel, hnext0],
        hbl0, hbag0, by simp [binTreeModel, hp0], by simp [binTreeModel, hl0], by simp [binTreeModel, hr0],
        fun x _ hx => by simp [binTreeModel, hp0, hl0, hr0, hx],
        fun u _ hu => by simp [binTreeModel, hl0, hr0, show u < mCap by wr_omega],
        by simp [binTreeModel, hp0, show 0 < mCap by wr_omega], ?_⟩
      refine ⟨fun x => if hx : x < D.k then ⟨x, hx⟩ else ⟨0, hK_pos⟩,
        fun u hu => by simp [hu],
        fun z h1 h2 => by simp [binTreeModel, hnext0] at h2; wr_omega,
        fun x hx => by
          have hxK : x < D.k := by simp [binTreeModel, hnext0] at hx; exact hx
          simp only [hxK, ↓reduceDIte]; exact hbag_init ⟨x, hxK⟩,
        fun z h1 h2 => by simp [binTreeModel, hnext0] at h2; wr_omega,
        fun v u _ => by simp [binTreeModel, hp0, show v.1 < mCap by wr_omega],
        fun x hx => by
          have hx_cap : x < mCap := by simp [binTreeModel, hnext0] at hx; wr_omega
          simp [binTreeModel, hl0, hr0, hx_cap]⟩
    | succ t ih =>
      intro ht
      have ht_lt : t < D.k := by wr_omega
      obtain ⟨hnxt_le, hInv⟩ := ih (by wr_omega)
      wr_set st := binTreeModel Ga dist mCap B0 st0 t
      rcases hInv with ⟨hK_le, _, hbl, hbag, hp, hl, hr, hfr, hunp, hpar0, orig,
        horig_real, horig_dum, hbag_ok, hdum_ok, hreal_par, hch_ok⟩
      have hsum_step : (Finset.range (t + 1)).sum (fun u => if hu : u < D.k then (R.tree.children ⟨u, hu⟩).card else 0) =
          (Finset.range t).sum (fun u => if hu : u < D.k then (R.tree.children ⟨u, hu⟩).card else 0) +
          (R.tree.children ⟨t, ht_lt⟩).card := by
        rw [Finset.sum_range_succ, dif_pos ht_lt]
      have hsum_le_K : (Finset.range (t + 1)).sum (fun u => if hu : u < D.k then (R.tree.children ⟨u, hu⟩).card else 0) ≤ D.k - 1 := by
        rw [← rootedTree_sum_children R.tree]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono ht)
      have hch_len_eq : (treeChildren Ga dist t).length = (R.tree.children ⟨t, ht_lt⟩).card :=
        treeChildren_length_eq_card hD hbfs ⟨t, ht_lt⟩
      have hcap_t : st.nextId + (treeChildren Ga dist t).length ≤ mCap := by wr_omega
      have hch_lt_t : ∀ v ∈ treeChildren Ga dist t, v < st.nextId ∧ v ≠ t := fun v hv => by
        have hvK : v < D.k := hspec.1 t ht_lt v (List.mem_filter.mp hv).1
        have hpar_v : R.tree.parent ⟨v, hvK⟩ = some ⟨t, ht_lt⟩ := (hbfs_sp.2 ⟨t, ht_lt⟩ ⟨v, hvK⟩).mp hv
        exact ⟨by wr_omega, fun h => R.tree.parent_ne_self ⟨t, ht_lt⟩ (by simpa [h] using hpar_v)⟩
      have hfold := binNodeFold_preserves (by wr_omega) hcap_t (hspec.2.2.1 t ht_lt) hch_lt_t
        hbl hbag hp hl hr (hunp t le_rfl ht_lt).1 (hunp t le_rfl ht_lt).2 hfr (Ga t).length le_rfl
      wr_set st' := binNodeModel Ga dist t mCap B0 st
      change st'.nextId ≤ D.k + (Finset.range (t + 1)).sum (fun u => if hu : u < D.k then (R.tree.children ⟨u, hu⟩).card else 0) ∧
        BinTreeOuterInv hD mCap B0 (t + 1) st'
      have hch_full : ((Ga t).take (Ga t).length).filter (fun v => decide (dist.getD t 0 < dist.getD v 0)) =
          treeChildren Ga dist t := by rw [List.take_length]; rfl
      change BinFoldInv Ga dist mCap B0 t st (Ga t).length _ _ st' at hfold
      rcases hfold with ⟨hbl', hbag', hp', hl', hr', hlo', hhi', _, _, _, _, _,
        hspine', hunt_bag', hunt_ch', hunt_par', hfr', hch_par', hpar_ch'⟩
      rw [hch_full] at hhi' hspine' hunt_par' hch_par' hpar_ch'
      have hnxt'_le : st'.nextId ≤ D.k + (Finset.range (t + 1)).sum
          (fun u => if hu : u < D.k then (R.tree.children ⟨u, hu⟩).card else 0) := by wr_omega
      have hroot_not_tc : 0 ∉ treeChildren Ga dist t := by
        intro hmem
        have hpar0_t := (hbfs_sp.2 ⟨t, ht_lt⟩ ⟨0, hK_pos⟩).mp hmem
        have h0r : (⟨0, hK_pos⟩ : Fin D.k) = R.tree.root := rfl
        rw [h0r, R.tree.parent_root] at hpar0_t; cases hpar0_t
      let orig' : ℕ → Fin D.k := fun x => if x < st.nextId then orig x else ⟨t, ht_lt⟩
      refine ⟨hnxt'_le, by wr_omega, le_trans hnxt'_le (Nat.add_le_add_right (Nat.le_add_right D.k (t + 1)) _), hbl', hbag', hp', hl', hr', hfr',
        fun u hu1 hu2 => by
          have hun := hunt_ch' u (by wr_omega) (by wr_omega)
          exact ⟨hun.1.trans (hunp u (by wr_omega) hu2).1, hun.2.trans (hunp u (by wr_omega) hu2).2⟩,
        (hunt_par' 0 (by wr_omega) hroot_not_tc).trans hpar0,
        orig', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u hu; simp only [orig', show u < st.nextId by wr_omega, ↓reduceIte]; exact horig_real u hu
      · intro z hz1 hz2
        dsimp only [orig']
        split_ifs with hlt_old
        · have := horig_dum z hz1 hlt_old; wr_omega
        · exact Nat.lt_succ_self t
      · intro x hx
        by_cases hlt_old : x < st.nextId
        · simp only [orig', hlt_old, ↓reduceIte]
          rw [(hunt_bag' x hlt_old).1, (hunt_bag' x hlt_old).2]; exact hbag_ok x hlt_old
        · simp only [orig', hlt_old, ↓reduceIte]
          obtain ⟨hs1, hs2, _, _, _, _, _⟩ := hspine' x (by wr_omega) hx
          rw [hs1, hs2]
          have ht_old : t < st.nextId := by wr_omega
          simpa [horig_real t ht_lt] using hbag_ok t ht_old
      · intro z hz1 hz2
        by_cases hlt_old : z < st.nextId
        · have hz_not_tc : z ∉ treeChildren Ga dist t := fun h => by
            have := hspec.1 t ht_lt z (List.mem_filter.mp h).1; wr_omega
          obtain ⟨hp_lt, hp_orig, hp_ord, hp_ch⟩ := hdum_ok z hz1 hlt_old
          have hp_ne_t : st.cPar.getD z mCap ≠ t := by
            intro h; rw [h, horig_real t ht_lt] at hp_orig
            have := horig_dum z hz1 hlt_old; rw [← hp_orig] at this; wr_omega
          have hpar_eq : st'.cPar.getD z mCap = st.cPar.getD z mCap := hunt_par' z hlt_old hz_not_tc
          have hch_eq := hunt_ch' (st.cPar.getD z mCap) hp_lt hp_ne_t
          refine ⟨by rw [hpar_eq]; wr_omega, ?_, ?_, ?_⟩
          · rw [hpar_eq]; simp only [orig', hp_lt, hlt_old, ↓reduceIte]; exact hp_orig
          · rw [hpar_eq]; simp only [orig', hlt_old, ↓reduceIte]; exact hp_ord
          · rw [hpar_eq, hch_eq.1, hch_eq.2]; exact hp_ch
        · obtain ⟨_, _, hsp_par, hsp_rpar, _, _, _⟩ := hspine' z (by wr_omega) hz2
          refine ⟨by rcases hsp_par with h | ⟨_, h⟩ <;> wr_omega, ?_, ?_, Or.inr hsp_rpar⟩
          · simp only [orig', hlt_old, ↓reduceIte]
            rcases hsp_par with h | ⟨h1, _⟩
            · rw [h, if_pos (by wr_omega)]; exact horig_real t ht_lt
            · rw [if_neg (by wr_omega)]
          · simp only [orig', hlt_old, ↓reduceIte]
            exact hsp_par.imp id fun h => ⟨by wr_omega, h.2⟩
      · intro v u hpar_vu
        by_cases hut : u.1 < t
        · rw [if_pos (by wr_omega)]
          have hold := hreal_par v u hpar_vu; rw [if_pos hut] at hold
          obtain ⟨hp_lt, hp_orig, hp_ch⟩ := hold
          have hv_not_tc : v.1 ∉ treeChildren Ga dist t := fun h => by
            have := (hbfs_sp.2 ⟨t, ht_lt⟩ v).mp h; rw [hpar_vu] at this
            have heq := congrArg Fin.val (Option.some.inj this); dsimp only at heq; wr_omega
          have hp_ne_t : st.cPar.getD v.1 mCap ≠ t := by
            intro h; rw [h, horig_real t ht_lt] at hp_orig; have heq := congrArg Fin.val hp_orig; dsimp only at heq; wr_omega
          have hpar_eq := hunt_par' v.1 (by wr_omega) hv_not_tc
          have hch_eq := hunt_ch' (st.cPar.getD v.1 mCap) hp_lt hp_ne_t
          refine ⟨by rw [hpar_eq]; wr_omega, ?_, ?_⟩
          · rw [hpar_eq]; simp only [orig', hp_lt, ↓reduceIte]; exact hp_orig
          · rw [hpar_eq, hch_eq.1, hch_eq.2]; exact hp_ch
        · by_cases hut_eq : u.1 = t
          · rw [if_pos (by wr_omega)]
            have hu_eq : u = ⟨t, ht_lt⟩ := Fin.ext hut_eq
            have hv_tc : v.1 ∈ treeChildren Ga dist t := (hbfs_sp.2 ⟨t, ht_lt⟩ v).mpr (hu_eq ▸ hpar_vu)
            obtain ⟨hpv_loc, hpv_ch⟩ := hch_par' v.1 hv_tc
            refine ⟨by rcases hpv_loc with h | ⟨_, h⟩ <;> wr_omega, ?_, hpv_ch⟩
            rw [hu_eq]
            rcases hpv_loc with h | ⟨h1, _⟩
            · simp only [orig', h, show t < st.nextId by wr_omega, ↓reduceIte]; exact horig_real t ht_lt
            · simp only [orig', show ¬ st'.cPar.getD v.1 mCap < st.nextId by wr_omega, ↓reduceIte]
          · rw [if_neg (by wr_omega)]
            have hold := hreal_par v u hpar_vu; rw [if_neg hut] at hold
            have hv_not_tc : v.1 ∉ treeChildren Ga dist t := fun h => by
              have := (hbfs_sp.2 ⟨t, ht_lt⟩ v).mp h; rw [hpar_vu] at this
              have heq := congrArg Fin.val (Option.some.inj this); dsimp only at heq; wr_omega
            exact (hunt_par' v.1 (by wr_omega) hv_not_tc).trans hold
      · intro x hx
        by_cases hxt_sp : x = t ∨ (st.nextId ≤ x ∧ x < st'.nextId)
        · obtain ⟨hxL, hxR⟩ := hpar_ch' x hxt_sp
          have horig_x : orig' x = ⟨t, ht_lt⟩ := by
            rcases hxt_sp with hxt | ⟨h1, _⟩
            · rw [hxt]; simp only [orig', show t < st.nextId by wr_omega, ↓reduceIte]; exact horig_real t ht_lt
            · simp only [orig', show ¬ x < st.nextId by wr_omega, ↓reduceIte]
          refine ⟨fun hlx => ?_, fun hrx => ?_⟩
          · obtain ⟨hl_tc, hl_par, hl_ne⟩ := hxL hlx
            have hlK : st'.cLeft.getD x mCap < D.k := hspec.1 t ht_lt _ (List.mem_filter.mp hl_tc).1
            exact ⟨by wr_omega, hl_par, hl_ne, Or.inl ⟨hlK, horig_x ▸ (hbfs_sp.2 ⟨t, ht_lt⟩ ⟨_, hlK⟩).mp hl_tc⟩⟩
          · obtain ⟨hr_tc, hr_par⟩ := hxR hrx
            rcases hr_tc with hr_ch | ⟨hr1, hr2⟩
            · have hrK : st'.cRight.getD x mCap < D.k := hspec.1 t ht_lt _ (List.mem_filter.mp hr_ch).1
              exact ⟨by wr_omega, hr_par, Or.inl ⟨hrK, horig_x ▸ (hbfs_sp.2 ⟨t, ht_lt⟩ ⟨_, hrK⟩).mp hr_ch⟩⟩
            · exact ⟨hr2, hr_par, Or.inr ⟨by wr_omega, by simp only [orig', show ¬ st'.cRight.getD x mCap < st.nextId by wr_omega, ↓reduceIte, horig_x]⟩⟩
        · have hx_old : x < st.nextId := by wr_omega
          have hx_ne_t : x ≠ t := fun h => hxt_sp (Or.inl h)
          have hch_eq := hunt_ch' x hx_old hx_ne_t
          obtain ⟨hxL, hxR⟩ := hch_ok x hx_old
          refine ⟨fun hlx => ?_, fun hrx => ?_⟩
          · rw [hch_eq.1] at hlx ⊢; rw [hch_eq.2]
            obtain ⟨hl_lt, hl_par, hl_ne, hl_or⟩ := hxL hlx
            have hl_not_tc : st.cLeft.getD x mCap ∉ treeChildren Ga dist t := by
              intro hmem
              rcases hl_or with ⟨hlK, hpar_l⟩ | ⟨hlK, _⟩
              · have := (hbfs_sp.2 ⟨t, ht_lt⟩ ⟨_, hlK⟩).mp hmem
                rw [hpar_l] at this
                have hox : orig x = ⟨t, ht_lt⟩ := Option.some.inj this
                by_cases hxK : x < D.k
                · rw [horig_real x hxK] at hox; exact hx_ne_t (congrArg Fin.val hox)
                · have hdm := horig_dum x (by wr_omega) hx_old; rw [hox] at hdm; dsimp only at hdm; wr_omega
              · have := hspec.1 t ht_lt _ (List.mem_filter.mp hmem).1; wr_omega
            dsimp only
            rw [hunt_par' _ hl_lt hl_not_tc]
            refine ⟨by wr_omega, hl_par, hl_ne, ?_⟩
            simp only [orig', hx_old, hl_lt, ↓reduceIte]; exact hl_or
          · rw [hch_eq.2] at hrx ⊢
            obtain ⟨hr_lt, hr_par, hr_or⟩ := hxR hrx
            have hr_not_tc : st.cRight.getD x mCap ∉ treeChildren Ga dist t := by
              intro hmem
              rcases hr_or with ⟨hrK, hpar_r⟩ | ⟨hrK, _⟩
              · have := (hbfs_sp.2 ⟨t, ht_lt⟩ ⟨_, hrK⟩).mp hmem
                rw [hpar_r] at this
                have hox : orig x = ⟨t, ht_lt⟩ := Option.some.inj this
                by_cases hxK : x < D.k
                · rw [horig_real x hxK] at hox; exact hx_ne_t (congrArg Fin.val hox)
                · have hdm := horig_dum x (by wr_omega) hx_old; rw [hox] at hdm; dsimp only at hdm; wr_omega
              · have := hspec.1 t ht_lt _ (List.mem_filter.mp hmem).1; wr_omega
            dsimp only
            rw [hunt_par' _ hr_lt hr_not_tc]
            refine ⟨by wr_omega, hr_par, ?_⟩
            simp only [orig', hx_old, hr_lt, ↓reduceIte]; exact hr_or
  obtain ⟨hnxt, hInv⟩ := hloop D.k le_rfl
  rw [rootedTree_sum_children R.tree] at hnxt
  change stF.nextId ≤ D.k + (D.k - 1) at hnxt
  exact ⟨hInv.1, by wr_omega, hInv⟩

private lemma encodeBagRow_widen {B0 : ℕ} {S : Finset ℕ} (hS : S.card ≤ B0) :
    encodeBagRow B0 S ++ List.replicate (2 * B0) 0 = encodeBagRow (3 * B0) S := by
  unfold encodeBagRow
  rw [List.append_assoc, ← List.replicate_add]
  congr 2; wr_omega

private lemma getD_set_le {l : List ℕ} {i v d B : ℕ}
    (hall : ∀ x, l.getD x d ≤ B) (hv : v ≤ B) : ∀ x, (l.set i v).getD x d ≤ B := by
  intro x
  by_cases hxi : i = x
  · subst hxi
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_set_self]; exact hv
    · rw [List.getD_eq_default _ _ (by simp; wr_omega)]
      have := hall i; rw [List.getD_eq_default _ _ (by wr_omega)] at this; exact this
  · by_cases hx : x < l.length
    · rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_set_ne hxi]
      have := hall x; rwa [List.getD_eq_getElem _ _ hx] at this
    · rw [List.getD_eq_default _ _ (by simp; wr_omega)]
      have := hall x; rwa [List.getD_eq_default _ _ (by wr_omega)] at this

/-- Every entry of `cLeft` and `cRight` produced by `binTreeModel` is `≤ mCap`. -/
private lemma binTreeModel_ch_le_mCap {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {mCap B0 : ℕ} (hcap : 2 * D.k ≤ mCap)
    {dist : List ℕ} (hbfs : BfsDist D.k (adjOf (dupPairs D.treeEdges)) 0 dist)
    {st0 : BinTreeState} (hnext0 : st0.nextId = D.k)
    (hbl0 : st0.topBL.length = mCap) (hbag0 : st0.topBag.length = mCap * B0)
    (hp0 : st0.cPar = List.replicate mCap mCap)
    (hl0 : st0.cLeft = List.replicate mCap mCap)
    (hr0 : st0.cRight = List.replicate mCap mCap)
    (hbag_init : ∀ u : Fin D.k,
      st0.topBL.getD u.1 0 = (D.bag u.1).card ∧
      flatRow st0.topBag B0 u.1 = encodeBagRow B0 (D.bag u.1)) :
    let Ga := adjOf (dupPairs D.treeEdges)
    let stF := binTreeModel Ga dist mCap B0 st0 D.k
    (∀ x, stF.cLeft.getD x mCap ≤ mCap) ∧ (∀ x, stF.cRight.getD x mCap ≤ mCap) := by
  intro Ga stF
  have hspec := td_adjOf_dupPairs_spec hD
  have hbound : ∀ t ≤ D.k,
      let st := binTreeModel Ga dist mCap B0 st0 t
      st.nextId ≤ 2 * D.k - 1 ∧
      (∀ x, st.cLeft.getD x mCap ≤ mCap) ∧ (∀ x, st.cRight.getD x mCap ≤ mCap) := by
    have houter := binTreeModel_outer_inv hD hcap hbfs hnext0 hbl0 hbag0 hp0 hl0 hr0 hbag_init
    have hnext_mono : ∀ t ≤ D.k, (binTreeModel Ga dist mCap B0 st0 t).nextId ≤ stF.nextId := by
      have hfold_mono : ∀ u k rem cur st, st.nextId ≤ (binNodeFold Ga dist u mCap B0 k rem cur st).2.2.nextId := by
        intro u k; induction k with
        | zero => intros; exact le_rfl
        | succ k ih =>
          intro rem cur st; dsimp only [binNodeFold]
          have h1 := ih rem cur st
          rcases hprev : binNodeFold Ga dist u mCap B0 k rem cur st with ⟨rem', cur', st'⟩
          rw [hprev] at h1
          dsimp only at h1 ⊢
          split_ifs
          · unfold binAttachOne; split_ifs <;> dsimp only <;> wr_omega
          · exact h1
      intro t ht
      have hstep : ∀ a b, a ≤ b → (binTreeModel Ga dist mCap B0 st0 a).nextId ≤
          (binTreeModel Ga dist mCap B0 st0 b).nextId := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact le_trans ih (hfold_mono _ _ _ _ _)
      exact hstep t D.k ht
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp [binTreeModel, hnext0]; wr_omega,
        fun x => by by_cases hx : x < mCap <;> simp [binTreeModel, hl0, hx],
        fun x => by by_cases hx : x < mCap <;> simp [binTreeModel, hr0, hx]⟩
    | succ t ih =>
      intro ht
      obtain ⟨_, hL, hR⟩ := ih (by wr_omega)
      have hnxt_le : (binTreeModel Ga dist mCap B0 st0 (t + 1)).nextId ≤ 2 * D.k - 1 :=
        le_trans (hnext_mono (t + 1) ht) houter.2.1
      have hfold_le : ∀ k ≤ (Ga t).length,
          let r := binNodeFold Ga dist t mCap B0 k (treeChildren Ga dist t).length t
            (binTreeModel Ga dist mCap B0 st0 t)
          r.2.2.nextId ≤ (binTreeModel Ga dist mCap B0 st0 (t + 1)).nextId ∧
          (∀ x, r.2.2.cLeft.getD x mCap ≤ mCap) ∧ (∀ x, r.2.2.cRight.getD x mCap ≤ mCap) := by
        have hstep_m : ∀ k1 k2, k1 ≤ k2 →
            (binNodeFold Ga dist t mCap B0 k1 (treeChildren Ga dist t).length t
              (binTreeModel Ga dist mCap B0 st0 t)).2.2.nextId ≤
            (binNodeFold Ga dist t mCap B0 k2 (treeChildren Ga dist t).length t
              (binTreeModel Ga dist mCap B0 st0 t)).2.2.nextId := by
          intro k1 k2 hk; induction hk with
          | refl => exact le_rfl
          | step _ ihk =>
            refine le_trans ihk ?_
            dsimp only [binNodeFold]
            rcases binNodeFold Ga dist t mCap B0 _ (treeChildren Ga dist t).length t
                (binTreeModel Ga dist mCap B0 st0 t) with ⟨rem', cur', st'⟩
            dsimp only
            split_ifs
            · unfold binAttachOne; split_ifs <;> dsimp only <;> wr_omega
            · exact le_rfl
        intro k; induction k with
        | zero => intro _; exact ⟨hstep_m 0 _ (Nat.zero_le _), hL, hR⟩
        | succ k ihk =>
          intro hk
          obtain ⟨hnk, hLk, hRk⟩ := ihk (by wr_omega)
          have hnxt_k1 := hstep_m (k + 1) (Ga t).length hk
          refine ⟨hnxt_k1, ?_, ?_⟩
          · dsimp only [binNodeFold]; split_ifs with hlt
            · have hv_lt : (Ga t).getD k 0 < D.k := by
                rw [List.getD_eq_getElem _ _ (by wr_omega)]
                exact hspec.1 t (by wr_omega) _ (List.getElem_mem _)
              unfold binAttachOne; split_ifs
              · exact getD_set_le hLk (by wr_omega)
              · exact hLk
              · exact getD_set_le hLk (by wr_omega)
            · exact hLk
          · dsimp only [binNodeFold]; split_ifs with hlt
            · have hv_lt : (Ga t).getD k 0 < D.k := by
                rw [List.getD_eq_getElem _ _ (by wr_omega)]
                exact hspec.1 t (by wr_omega) _ (List.getElem_mem _)
              unfold binAttachOne; split_ifs
              · exact hRk
              · exact getD_set_le hRk (by wr_omega)
              · exact getD_set_le hRk (le_trans hnk (le_trans hnxt_le (by wr_omega)))
            · exact hRk
      obtain ⟨_, hL', hR'⟩ := hfold_le (Ga t).length le_rfl
      exact ⟨hnxt_le, hL', hR'⟩
  exact ⟨(hbound D.k le_rfl).2.1, (hbound D.k le_rfl).2.2⟩

set_option maxHeartbeats 600000 in
/-- Full binarization-to-`rcLoopInv_init` bridge: from `binTreeModel` on a valid `TreeDecomp`
of `(G, Finset.range G.n)` with bag sizes `≤ B0`, remapping sentinel `mCap ↦ m := stF.nextId`
produces a binary `RootedTD (Fin m)` satisfying `RcLoopInv` at `alive = m`. -/
theorem binTreeModel_to_rootedTD {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G)
    {mCap capOut B0 : ℕ} (hW : ∀ t : Fin D.k, (D.bag t.1).card ≤ B0)
    (hcap : 2 * D.k ≤ mCap)
    {dist : List ℕ} (hbfs : BfsDist D.k (adjOf (dupPairs D.treeEdges)) 0 dist)
    {st0 : BinTreeState}
    (hnext0 : st0.nextId = D.k)
    (hbl0 : st0.topBL.length = mCap) (hbag0 : st0.topBag.length = mCap * B0)
    (hp0 : st0.cPar = List.replicate mCap mCap)
    (hl0 : st0.cLeft = List.replicate mCap mCap)
    (hr0 : st0.cRight = List.replicate mCap mCap)
    (hbag_init : ∀ u : Fin D.k,
      st0.topBL.getD u.1 0 = (D.bag u.1).card ∧
      flatRow st0.topBag B0 u.1 = encodeBagRow B0 (D.bag u.1))
    {out0 : RcOutTD}
    (hcapOut : 2 * (binTreeModel (adjOf (dupPairs D.treeEdges)) dist mCap B0 st0 D.k).nextId ≤ capOut)
    (hout_lens : out0.outPar.length = capOut ∧ out0.outLeft.length = capOut ∧
      out0.outRight.length = capOut ∧ out0.outBL.length = capOut ∧
      out0.outBag.length = capOut * (3 * B0))
    (hout_leaves : ∀ x < (binTreeModel (adjOf (dupPairs D.treeEdges)) dist mCap B0 st0 D.k).nextId,
      out0.outLeft.getD x capOut = capOut ∧
      out0.outRight.getD x capOut = capOut ∧
      out0.outBL.getD x 0 = (binTreeModel (adjOf (dupPairs D.treeEdges)) dist mCap B0 st0 D.k).topBL.getD x 0 ∧
      flatRow out0.outBag (3 * B0) x =
        flatRow (binTreeModel (adjOf (dupPairs D.treeEdges)) dist mCap B0 st0 D.k).topBag B0 x ++
        List.replicate (2 * B0) 0) :
    let Ga := adjOf (dupPairs D.treeEdges)
    let stF := binTreeModel Ga dist mCap B0 st0 D.k
    let m := stF.nextId
    let cPar' := remapSentinel mCap m stF.cPar
    let cLeft' := remapSentinel mCap m stF.cLeft
    let cRight' := remapSentinel mCap m stF.cRight
    let topBL' := stF.topBL.take m
    let topBag' := stF.topBag.take (m * B0)
    let stInitRc : RcPassState :=
      { cPar := cPar', cLeft := cLeft', cRight := cRight',
        outNode := List.range m, botBL := topBL', botBag := topBag',
        out := out0, nextOut := m }
    D.k ≤ m ∧ m ≤ 2 * D.k - 1 ∧
    ∃ Dbin : RootedTD (Fin m),
      Dbin.IsRootedTD G.adj (Finset.range G.n) ∧
      (∀ x : Fin m, (Dbin.bag x).card ≤ B0) ∧
      RcLoopInv G.adj (Finset.range G.n) Dbin capOut B0 topBL' topBag' m (List.range m) stInitRc := by
  intro Ga stF m cPar' cLeft' cRight' topBL' topBag' stInitRc
  obtain ⟨hK_le, hm_le, hInv⟩ := binTreeModel_outer_inv hD hcap hbfs hnext0 hbl0 hbag0 hp0 hl0 hr0 hbag_init
  obtain ⟨hL_le_cap, hR_le_cap⟩ := binTreeModel_ch_le_mCap hD hcap hbfs hnext0 hbl0 hbag0 hp0 hl0 hr0 hbag_init
  wr_set R := treeDecompToRootedTD hD
  have hK_pos : 0 < D.k := by
    obtain ⟨t⟩ := hD.2.2.1.1.nonempty; exact Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
  have hm_eq : m = stF.nextId := rfl
  change D.k ≤ m at hK_le
  change m ≤ 2 * D.k - 1 at hm_le
  have hm_pos : 1 ≤ m := by wr_omega
  have hm_cap : m ≤ mCap := by wr_omega
  change BinTreeOuterInv hD mCap B0 D.k stF at hInv
  rcases hInv with ⟨_, _, hbl, hbag, hp, hl, hr, _, _, hpar0, orig,
    horig_real, _, hbag_ok, hdum_ok, hreal_par, hch_ok⟩
  have hR_td : R.IsRootedTD G.adj (Finset.range G.n) := treeDecompToRootedTD_isRootedTD hD
  -- Exact behavior of `cPar'`, `cLeft'`, `cRight'` on `x < m`:
  have hpar_spec : ∀ x < m,
      (x = 0 → cPar'.getD x m = m) ∧
      (x ≠ 0 → cPar'.getD x m = stF.cPar.getD x mCap ∧ cPar'.getD x m < m ∧
        (cLeft'.getD (cPar'.getD x m) m = x ∨ cRight'.getD (cPar'.getD x m) m = x)) := by
    intro x hx
    rw [remapSentinel_getD (by wr_omega) hx]
    constructor
    · rintro rfl; rw [hpar0, if_pos rfl]
    · intro hne
      have hpx_lt : stF.cPar.getD x mCap < m ∧
          (stF.cLeft.getD (stF.cPar.getD x mCap) mCap = x ∨ stF.cRight.getD (stF.cPar.getD x mCap) mCap = x) := by
        by_cases hxK : x < D.k
        · have hx_ne_r : (⟨x, hxK⟩ : Fin D.k) ≠ R.tree.root := fun h => hne (congrArg Fin.val h)
          cases hpR : R.tree.parent ⟨x, hxK⟩ with
          | none => exact absurd (R.tree.parent_eq_none_iff.mp hpR) hx_ne_r
          | some u =>
            have hrp := hreal_par ⟨x, hxK⟩ u hpR
            rw [if_pos u.2] at hrp
            exact ⟨hrp.1, hrp.2.2⟩
        · obtain ⟨h1, _, _, h4⟩ := hdum_ok x (by wr_omega) hx
          exact ⟨h1, h4⟩
      have hne_cap : stF.cPar.getD x mCap ≠ mCap := by wr_omega
      rw [if_neg hne_cap]
      refine ⟨rfl, hpx_lt.1, ?_⟩
      rw [remapSentinel_getD (by wr_omega) hpx_lt.1, remapSentinel_getD (by wr_omega) hpx_lt.1]
      rcases hpx_lt.2 with hL | hR
      · left; rw [hL, if_neg (by wr_omega)]
      · right; rw [hR, if_neg (by wr_omega)]
  have hch_lt_iff : ∀ x < m,
      (cLeft'.getD x m ≤ m ∧ (cLeft'.getD x m < m ↔ stF.cLeft.getD x mCap < mCap) ∧
        (stF.cLeft.getD x mCap < mCap → cLeft'.getD x m = stF.cLeft.getD x mCap)) ∧
      (cRight'.getD x m ≤ m ∧ (cRight'.getD x m < m ↔ stF.cRight.getD x mCap < mCap) ∧
        (stF.cRight.getD x mCap < mCap → cRight'.getD x m = stF.cRight.getD x mCap)) := by
    intro x hx
    obtain ⟨hL_ok, hR_ok⟩ := hch_ok x hx
    constructor
    · rw [remapSentinel_getD (by wr_omega) hx]
      have hle : stF.cLeft.getD x mCap ≤ mCap := hL_le_cap x
      by_cases hlm : stF.cLeft.getD x mCap = mCap
      · rw [if_pos hlm]; exact ⟨le_rfl, by wr_omega, fun h => by wr_omega⟩
      · have hlt : stF.cLeft.getD x mCap < mCap := by wr_omega
        have h1 : stF.cLeft.getD x mCap < m := (hL_ok hlt).1
        rw [if_neg hlm]; exact ⟨by wr_omega, by wr_omega, fun _ => rfl⟩
    · rw [remapSentinel_getD (by wr_omega) hx]
      have hle : stF.cRight.getD x mCap ≤ mCap := hR_le_cap x
      by_cases hrm : stF.cRight.getD x mCap = mCap
      · rw [if_pos hrm]; exact ⟨le_rfl, by wr_omega, fun h => by wr_omega⟩
      · have hlt : stF.cRight.getD x mCap < mCap := by wr_omega
        have h1 : stF.cRight.getD x mCap < m := (hR_ok hlt).1
        rw [if_neg hrm]; exact ⟨by wr_omega, by wr_omega, fun _ => rfl⟩
  -- Every `x < m` reaches root `0` along `cPar'`, measured by `R.tree.depth (orig x) * m + x`:
  wr_set fNat : Option ℕ → Option ℕ :=
    fun o => o.bind fun y => if cPar'.getD y m < m then some (cPar'.getD y m) else none
  have hreach0 : ∀ N x, x < m → R.tree.depth (orig x) * m + x ≤ N →
      ∃ d : ℕ, fNat^[d] (some x) = some 0 := by
    intro N
    induction N with
    | zero =>
      intro x hx hμ
      have hx0 : x = 0 := by wr_omega
      subst hx0; exact ⟨0, rfl⟩
    | succ N ih =>
      intro x hx hμ
      by_cases hx0 : x = 0
      · subst hx0; exact ⟨0, rfl⟩
      · obtain ⟨hp_eq, hp_lt, _⟩ := (hpar_spec x hx).2 hx0
        have hμ_lt : R.tree.depth (orig (cPar'.getD x m)) * m + cPar'.getD x m <
            R.tree.depth (orig x) * m + x := by
          by_cases hxK : x < D.k
          · have hx_ne_r : (⟨x, hxK⟩ : Fin D.k) ≠ R.tree.root := fun h => hx0 (congrArg Fin.val h)
            cases hpR : R.tree.parent ⟨x, hxK⟩ with
            | none => exact absurd (R.tree.parent_eq_none_iff.mp hpR) hx_ne_r
            | some u =>
              have hrp := hreal_par ⟨x, hxK⟩ u hpR
              rw [if_pos u.2] at hrp
              have horig_p : orig (cPar'.getD x m) = u := by rw [hp_eq]; exact hrp.2.1
              have horig_x : orig x = ⟨x, hxK⟩ := horig_real x hxK
              have hd_succ : R.tree.depth ⟨x, hxK⟩ = R.tree.depth u + 1 := R.tree.depth_eq_succ_of_parent hpR
              rw [horig_p, horig_x, hd_succ, Nat.add_mul, Nat.one_mul]
              wr_omega
          · obtain ⟨_, hp_orig, hp_ord, _⟩ := hdum_ok x (by wr_omega) hx
            rw [hp_eq, hp_orig]
            have hp_lt_x : stF.cPar.getD x mCap < x := by
              rcases hp_ord with h | ⟨_, h⟩
              · have := (orig x).2; wr_omega
              · exact h
            wr_omega
        obtain ⟨d, hd⟩ := ih (cPar'.getD x m) hp_lt (by wr_omega)
        refine ⟨d + 1, ?_⟩
        rw [Function.iterate_succ_apply]
        change fNat^[d] (if cPar'.getD x m < m then some (cPar'.getD x m) else none) = some 0
        rw [if_pos hp_lt]; exact hd
  -- `RcActiveTree m (Finset.range m) cPar' cLeft' cRight'`:
  have hTree : RcActiveTree m (Finset.range m) cPar' cLeft' cRight' :=
    { lenP := remapSentinel_length (by wr_omega)
      lenL := remapSentinel_length (by wr_omega)
      lenR := remapSentinel_length (by wr_omega)
      sub_m := fun x hx => Finset.mem_range.mp hx
      nonempty := ⟨0, Finset.mem_range.mpr hm_pos⟩
      bounds := fun x hx => by
        have hp_le : cPar'.getD x m ≤ m := by
          by_cases hx0 : x = 0
          · rw [(hpar_spec x hx).1 hx0]
          · exact Nat.le_of_lt ((hpar_spec x hx).2 hx0).2.1
        exact ⟨hp_le, (hch_lt_iff x hx).1.1, (hch_lt_iff x hx).2.1⟩
      distinct_ch := fun x hx hlx => by
        have hx' := Finset.mem_range.mp hx
        have hL_lt := (hch_lt_iff x hx').1.2.1.mp hlx
        have hL_eq := (hch_lt_iff x hx').1.2.2 hL_lt
        by_cases hR_lt : cRight'.getD x m < m
        · have hR_lt' := (hch_lt_iff x hx').2.2.1.mp hR_lt
          rw [hL_eq, (hch_lt_iff x hx').2.2.2 hR_lt']
          exact ((hch_ok x hx').1 hL_lt).2.2.1
        · wr_omega
      par_mem := fun _ _ h => Finset.mem_range.mpr h
      left_mem := fun _ _ h => Finset.mem_range.mpr h
      right_mem := fun _ _ h => Finset.mem_range.mpr h
      par_iff_ch := fun u hu v hv => by
        have hu' := Finset.mem_range.mp hu
        have hv' := Finset.mem_range.mp hv
        constructor
        · intro hpv
          have hv0 : v ≠ 0 := fun h => by rw [(hpar_spec v hv').1 h] at hpv; wr_omega
          have hch := ((hpar_spec v hv').2 hv0).2.2
          rwa [hpv] at hch
        · intro hch
          have hv0 : v ≠ 0 := by
            intro hvz; subst hvz
            rcases hch with hL | hR
            · have hL_lt : stF.cLeft.getD u mCap < mCap := (hch_lt_iff u hu').1.2.1.mp (by wr_omega)
              have hpar_0 := ((hch_ok u hu').1 hL_lt).2.1
              have hL_eq := (hch_lt_iff u hu').1.2.2 hL_lt
              rw [← hL_eq, hL, hpar0] at hpar_0; wr_omega
            · have hR_lt : stF.cRight.getD u mCap < mCap := (hch_lt_iff u hu').2.2.1.mp (by wr_omega)
              have hpar_0 := ((hch_ok u hu').2 hR_lt).2.1
              have hR_eq := (hch_lt_iff u hu').2.2.2 hR_lt
              rw [← hR_eq, hR, hpar0] at hpar_0; wr_omega
          rw [((hpar_spec v hv').2 hv0).1]
          rcases hch with hL | hR
          · have hL_lt : stF.cLeft.getD u mCap < mCap := (hch_lt_iff u hu').1.2.1.mp (by wr_omega)
            have hL_eq := (hch_lt_iff u hu').1.2.2 hL_lt
            have := ((hch_ok u hu').1 hL_lt).2.1
            rwa [← hL_eq, hL] at this
          · have hR_lt : stF.cRight.getD u mCap < mCap := (hch_lt_iff u hu').2.2.1.mp (by wr_omega)
            have hR_eq := (hch_lt_iff u hu').2.2.2 hR_lt
            have := ((hch_ok u hu').2 hR_lt).2.1
            rwa [← hR_eq, hR] at this
      root_unique := ⟨0, Finset.mem_range.mpr hm_pos,
        fun x hx => by
          have hx' := Finset.mem_range.mp hx
          constructor
          · intro h; by_contra hne; have := ((hpar_spec x hx').2 hne).2.1; wr_omega
          · exact (hpar_spec x hx').1,
        fun x hx => hreach0 _ x (Finset.mem_range.mp hx) le_rfl⟩ }
  -- Construct `Dbin : RootedTD (Fin m)` from `cPar'` and `orig`:
  let Tbin : RootedTree (Fin m) :=
    { root := ⟨0, hm_pos⟩
      parent := fun x => if h : cPar'.getD x.1 m < m then some ⟨cPar'.getD x.1 m, h⟩ else none
      parent_root := by
        have hp0' : cPar'.getD 0 m = m := (hpar_spec 0 hm_pos).1 rfl
        simp only [hp0', lt_self_iff_false, ↓reduceDIte]
      reaches_root := fun x => by
        obtain ⟨d, hd⟩ := hreach0 _ x.1 x.2 le_rfl
        refine ⟨d, ?_⟩
        wr_set fSub : Option (Fin m) → Option (Fin m) :=
          parentStep (fun y : Fin m => if h : cPar'.getD y.1 m < m then some ⟨cPar'.getD y.1 m, h⟩ else none)
        have hmap : ∀ k (o : Option (Fin m)), (fSub^[k] o).map Fin.val = fNat^[k] (o.map Fin.val) := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro o
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
            congr 1
            cases o with
            | none => rfl
            | some y =>
              dsimp only [fSub, fNat, parentStep, Option.bind_some, Option.map_some]
              split_ifs <;> rfl
        have hval := hmap d (some x)
        rw [Option.map_some, hd] at hval
        cases hres : fSub^[d] (some x) with
        | none => rw [hres] at hval; cases hval
        | some r =>
          rw [hres, Option.map_some] at hval
          exact congrArg some (Fin.ext (Option.some.inj hval)) }
  let Dbin : RootedTD (Fin m) := { tree := Tbin, bag := fun x => R.bag (orig x.1) }
  -- Prove `Dbin.IsRootedTD G.adj (Finset.range G.n)`:
  let liftReal : Fin D.k → Fin m := fun u => ⟨u.1, lt_of_lt_of_le u.2 hK_le⟩
  have hbag_lift : ∀ (u : Fin D.k), Dbin.bag (liftReal u) = R.bag u := fun u => by
    change R.bag (orig u.1) = R.bag u; rw [horig_real u.1 u.2]
  have hDbin : Dbin.IsRootedTD G.adj (Finset.range G.n) := by
    refine ⟨fun x => hR_td.1 (orig x.1), ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, hu⟩ := hR_td.2.1 v hv
      exact ⟨liftReal u, (hbag_lift u).symm ▸ hu⟩
    · intro u hu v hv huv
      obtain ⟨t, htu, htv⟩ := hR_td.2.2.1 u hu v hv huv
      exact ⟨liftReal t, (hbag_lift t).symm ▸ htu, (hbag_lift t).symm ▸ htv⟩
    · intro v hv
      wr_set Gind := Dbin.tree.toSimpleGraph.induce {t : Fin m | v ∈ Dbin.bag t}
      have hmem_lift : ∀ {u : Fin D.k}, v ∈ R.bag u → liftReal u ∈ {t : Fin m | v ∈ Dbin.bag t} :=
        fun {u} hu => by change v ∈ Dbin.bag (liftReal u); rwa [hbag_lift u]
      have hne : Nonempty {t : Fin m | v ∈ Dbin.bag t} := by
        obtain ⟨u, hu⟩ := hR_td.2.1 v hv
        exact ⟨⟨liftReal u, hmem_lift hu⟩⟩
      have hreach_eq : ∀ {a b c : {t : Fin m // v ∈ Dbin.bag t}},
          Gind.Reachable a b → b.1 = c.1 → Gind.Reachable a c := by
        intro a b c h heq
        have hbc : b = c := Subtype.ext heq
        exact hbc ▸ h
      -- Climb any node `x : Fin m` with `v ∈ Dbin.bag x` along its `orig x` spine to real node `orig x`:
      have hspine_reach : ∀ k (x : Fin m) (hx : v ∈ Dbin.bag x), x.1 ≤ k →
          Gind.Reachable ⟨x, hx⟩ ⟨liftReal (orig x.1), hmem_lift hx⟩ := by
        intro k; induction k with
        | zero =>
          intro x hx hxk
          have hx0 : x.1 = 0 := by wr_omega
          exact hreach_eq (SimpleGraph.Reachable.refl (⟨x, hx⟩ : {t : Fin m // v ∈ Dbin.bag t})) (Fin.ext (by
            change x.1 = (orig x.1).1; rw [hx0, horig_real 0 hK_pos]))
        | succ k ih =>
          intro x hx hxk
          by_cases hxK : x.1 < D.k
          · exact hreach_eq (SimpleGraph.Reachable.refl (⟨x, hx⟩ : {t : Fin m // v ∈ Dbin.bag t})) (Fin.ext (by
              change x.1 = (orig x.1).1; rw [horig_real x.1 hxK]))
          · obtain ⟨hp_lt, hp_orig, hp_ord, _⟩ := hdum_ok x.1 (by wr_omega) x.2
            have hx0 : x.1 ≠ 0 := by wr_omega
            have hp_eq := ((hpar_spec x.1 x.2).2 hx0).1
            have hp_lt' : cPar'.getD x.1 m < m := ((hpar_spec x.1 x.2).2 hx0).2.1
            have hp_lt_x : cPar'.getD x.1 m < x.1 := by
              rw [hp_eq]; rcases hp_ord with h | ⟨_, h⟩
              · have := (orig x.1).2; wr_omega
              · exact h
            let pFin : Fin m := ⟨cPar'.getD x.1 m, hp_lt'⟩
            have hp_bag : v ∈ Dbin.bag pFin := by
              change v ∈ R.bag (orig (cPar'.getD x.1 m)); rw [hp_eq, hp_orig]; exact hx
            have hadj : Gind.Adj ⟨x, hx⟩ ⟨pFin, hp_bag⟩ := by
              left; change (if h : cPar'.getD x.1 m < m then some ⟨cPar'.getD x.1 m, h⟩ else none) = some pFin
              rw [dif_pos hp_lt']
            have hrec := ih pFin hp_bag (by change cPar'.getD x.1 m ≤ k; wr_omega)
            have horig_eq : (orig pFin.1).1 = (orig x.1).1 := by
              change (orig (cPar'.getD x.1 m)).1 = (orig x.1).1; rw [hp_eq, hp_orig]
            exact hadj.reachable.trans (hreach_eq hrec (Fin.ext horig_eq))
      -- Lift every edge `(a, b)` of `R.tree.toSimpleGraph` inside `{u : Fin D.k | v ∈ R.bag u}`:
      have hedge_reach : ∀ (a b : Fin D.k) (ha : v ∈ R.bag a) (hb : v ∈ R.bag b),
          R.tree.toSimpleGraph.Adj a b →
          Gind.Reachable ⟨liftReal a, hmem_lift ha⟩ ⟨liftReal b, hmem_lift hb⟩ := by
        have hdir : ∀ (a b : Fin D.k) (ha : v ∈ R.bag a) (hb : v ∈ R.bag b),
            R.tree.parent a = some b →
            Gind.Reachable ⟨liftReal a, hmem_lift ha⟩ ⟨liftReal b, hmem_lift hb⟩ := by
          intro a b ha hb hpar_ab
          have ha0 : a.1 ≠ 0 := by
            intro h0; have har : a = R.tree.root := Fin.ext h0
            rw [har, R.tree.parent_root] at hpar_ab; cases hpar_ab
          have hrp := hreal_par a b hpar_ab; rw [if_pos b.2] at hrp
          obtain ⟨hp_eq, hp_lt', _⟩ := (hpar_spec a.1 (lt_of_lt_of_le a.2 hK_le)).2 ha0
          let pFin : Fin m := ⟨cPar'.getD a.1 m, hp_lt'⟩
          have hp_orig : orig pFin.1 = b := by change orig (cPar'.getD a.1 m) = b; rw [hp_eq]; exact hrp.2.1
          have hp_bag : v ∈ Dbin.bag pFin := by change v ∈ R.bag (orig pFin.1); rw [hp_orig]; exact hb
          have hadj : Gind.Adj ⟨liftReal a, hmem_lift ha⟩ ⟨pFin, hp_bag⟩ := by
            left; change (if h : cPar'.getD a.1 m < m then some ⟨cPar'.getD a.1 m, h⟩ else none) = some pFin
            rw [dif_pos hp_lt']
          have hsp := hspine_reach pFin.1 pFin hp_bag le_rfl
          exact hadj.reachable.trans (hreach_eq hsp (Fin.ext (by change (orig pFin.1).1 = b.1; rw [hp_orig])))
        intro a b ha hb hadj
        rcases hadj with h1 | h2
        · exact hdir a b ha hb h1
        · exact (hdir b a hb ha h2).symm
      -- Connect any two `x, y : {t : Fin m | v ∈ Dbin.bag t}` via `hR_td.2.2.2 v hv`:
      have hwalk_lift : ∀ (a b : {u : Fin D.k // v ∈ R.bag u}),
          (R.tree.toSimpleGraph.induce {u : Fin D.k | v ∈ R.bag u}).Walk a b →
          Gind.Reachable ⟨liftReal a.1, hmem_lift a.2⟩ ⟨liftReal b.1, hmem_lift b.2⟩ := by
        intro a b w
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hpq _ ih =>
          exact (hedge_reach p.1 q.1 p.2 q.2 hpq).trans ih
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
      obtain ⟨w⟩ := (hR_td.2.2.2 v hv).preconnected ⟨orig x.1, hx⟩ ⟨orig y.1, hy⟩
      exact (hspine_reach x.1 x hx le_rfl).trans ((hwalk_lift _ _ w).trans (hspine_reach y.1 y hy le_rfl).symm)
  -- Verify `topBL'`/`topBag'` and `out0` leaves and invoke `rcLoopInv_init`:
  have htopBL_len : topBL'.length = m := by
    rw [List.length_take, Nat.min_eq_left]; rw [hbl]; exact hm_cap
  have htopBag_len : topBag'.length = m * B0 := by
    rw [List.length_take, Nat.min_eq_left]; rw [hbag]; exact Nat.mul_le_mul_right B0 hm_cap
  have htop_eq : ∀ x : Fin m,
      topBL'.getD x.1 0 = (Dbin.bag x).card ∧
      flatRow topBag' B0 x.1 = encodeBagRow B0 (Dbin.bag x) := by
    intro x
    have h1 := hbag_ok x.1 x.2
    constructor
    · rw [List.getD_eq_getElem _ _ (by rw [htopBL_len]; exact x.2)]
      simp only [topBL', List.getElem_take]
      rw [← List.getD_eq_getElem _ _ (by rw [hbl]; exact lt_of_lt_of_le x.2 hm_cap)]; exact h1.1
    · have hrow_eq : flatRow topBag' B0 x.1 = flatRow stF.topBag B0 x.1 := by
        unfold flatRow topBag'
        rw [List.drop_take, List.take_take, Nat.min_eq_left]
        have : x.1 * B0 + B0 = (x.1 + 1) * B0 := by ring
        have : (x.1 + 1) * B0 ≤ m * B0 := Nat.mul_le_mul_right B0 x.2
        wr_omega
      rw [hrow_eq]; exact h1.2
  have hW_bin : ∀ x : Fin m, (Dbin.bag x).card ≤ B0 := fun x => hW (orig x.1)
  have hloop_init := rcLoopInv_init hDbin hW_bin hm_pos hcapOut hTree
    ((hpar_spec 0 hm_pos).1 rfl)
    (fun x hx hlx => by
      have hp := (hTree.par_iff_ch x (Finset.mem_range.mpr hx) _ (Finset.mem_range.mpr hlx)).mpr (Or.inl rfl)
      change (if h : cPar'.getD (cLeft'.getD x m) m < m then
        some (⟨cPar'.getD (cLeft'.getD x m) m, h⟩ : Fin m) else none) = some (⟨x, hx⟩ : Fin m)
      rw [dif_pos (by wr_omega)]; exact congrArg some (Fin.ext hp))
    (fun x hx hrx => by
      have hp := (hTree.par_iff_ch x (Finset.mem_range.mpr hx) _ (Finset.mem_range.mpr hrx)).mpr (Or.inr rfl)
      change (if h : cPar'.getD (cRight'.getD x m) m < m then
        some (⟨cPar'.getD (cRight'.getD x m) m, h⟩ : Fin m) else none) = some (⟨x, hx⟩ : Fin m)
      rw [dif_pos (by wr_omega)]; exact congrArg some (Fin.ext hp))
    (fun x y hpar_yx => by
      change (if h : cPar'.getD y.1 m < m then some (⟨cPar'.getD y.1 m, h⟩ : Fin m) else none) = some x at hpar_yx
      split_ifs at hpar_yx with hlt
      have hpeq : cPar'.getD y.1 m = x.1 := congrArg Fin.val (Option.some.inj hpar_yx)
      exact (hTree.par_iff_ch x.1 (Finset.mem_range.mpr x.2) y.1 (Finset.mem_range.mpr y.2)).mp hpeq)
    htopBL_len htopBag_len htop_eq hout_lens
    (fun x => by
      obtain ⟨hL0, hR0, hBL0, hBg0⟩ := hout_leaves x.1 x.2
      obtain ⟨hbl_x, hbg_x⟩ := hbag_ok x.1 x.2
      exact ⟨hL0, hR0, hBL0.trans hbl_x, by rw [hBg0, hbg_x, encodeBagRow_widen (hW_bin x)]⟩)
  exact ⟨hK_le, hm_le, Dbin, hDbin, hW_bin, hloop_init⟩

end BinTreeOuter

end MinorDecomp.Dyn
