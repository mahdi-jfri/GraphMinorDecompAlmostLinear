module

public import MinorDecomp.Society.OrderedBagsStep
public import MinorDecomp.Wram.Module
import MinorDecomp.Wram.FastArithHook

/-!
# Recursive Word-RAM algorithm for Lemma 11.1 (Ordered bags under a depth bound)

This file implements and verifies the complete Word-RAM program for **Lemma 11.1 (Ordered bags
under a depth bound)** (Section 11) of M. Hajiaghayi and M. JafariRaviz,
*Graph Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

> Let `(F, Ω)` be a society whose graph `F` has `n` vertices and `m` edges. Let `d` be a
> nonnegative integer bounding its depth, and let `y_1, …, y_t` be its nonempty boundary order.
> One can construct a path decomposition `B_1, …, B_t` with `y_i ∈ B_i` at each index and
> `|B_i ∩ B_{i+1}| ≤ d`, because each consecutive intersection is a minimum cut between two
> boundary intervals and the depth bounds such cuts. The running time is
> `O((d + 1)(n + m + (d + 1)t) log(t + 1))` for a simple graph.
>
> The retained set `D` consists of the society vertices and all consecutive bag intersections. For
> each index `i`, let `D_i` be the retained vertices in `B_i`, and interpret an intersection beyond
> either end as empty. Then `D_i = D ∩ B_i = {y_i} ∪ (B_{i-1} ∩ B_i) ∪ (B_i ∩ B_{i+1})`. The first
> equality is the definition of the retained part of the bag. The second follows from connected
> occurrence: every other retained vertex occurs at another index and therefore crosses an adjacent
> bag intersection. Consequently `|D_i| ≤ 2d + 1`, by adding the one designated boundary vertex and
> the two intersections, each of size at most `d`. Let `P_i` be the vertices of `B_i` outside
> `D_i`. Every vertex of `P_i` occurs only at index `i`, and `N_F(P_i) ⊆ D_i`, because every edge at
> such a vertex must be covered by its unique bag.

## Main definitions
* `ordRec`, `ordRecSpec`: recursive bisection on a local subproblem `(H, origV, Y, L, R)`.
* `OrderedBagsInput`, `orderedBagsMain`, `orderedBagsSpec`: top-level procedure reading
  `F.graph.encode` and `F.sites`, outputting `(bagPtrs, retLens, bagLens)` with `D_i ++ P_i` stored
  at `bagPtrs[i]` (so `D_i` occupies the first `retLens[i] ≤ 2d + 1` cells and `P_i` occupies the
  remaining `bagLens[i] - retLens[i]` cells), together with the deduplicated retained list `D`
  (`retAll`) and its `0/1` mark array `retMark`.
* `orderedBagsMod`: linkable `Module String` bundling all procedures of Lemma 11.1.

## Main theorems
* `ordRec_meets`: recursive verification by `meets_of_below` on `Y.length` with potential
  `ordPot d n m t`.
* `orderedBagsMain_meets`: full functional
  correctness (every conclusion of `lemma_11_1_ordered_bags` plus the retained and private lists
  `D_i`, `P_i`, and `D`) in time `O((d + 1)(n + m + (d + 1)t) log(t + 1))`.
* `orderedBagsMod_noRand`: determinism.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram MinorDecomp.Flow

namespace MinorDecomp

/-! ## Recursive bisection procedure `ordRec` -/

wram_def ordRec (leafStepP splitStepP recP : ℕ)
    (g, ov, ys, t, lp, ll, rp, rl, d, bp, retL, bagL, h) {
  if t < 2 {
    h1 := leafStepP(g, ov, ys, lp, ll, rp, rl, bp, retL, bagL, h)
    return h1
  }
  k := t / 2
  h1 := splitStepP(g, ov, ys, t, lp, ll, rp, rl, d, h)
  gA := mem[h]
  ovA := mem[h + 1]
  ysA := mem[h + 2]
  lpA := mem[h + 3]
  spA := mem[h + 4]
  sLen := mem[h + 5]
  gB := mem[h + 6]
  ovB := mem[h + 7]
  ysB := mem[h + 8]
  spB := mem[h + 9]
  rpB := mem[h + 10]
  h2 := recP(gA, ovA, ysA, k, lpA, ll, spA, sLen, d, bp, retL, bagL, h1)
  h3 := recP(gB, ovB, ysB, t - k, spB, sLen, rpB, rl, d, bp + k, retL + k, bagL + k, h2)
  return h3
}

/-- Specification of the recursive bisection `ordRec`. -/
def ordRecSpec (w : ℕ) : Spec OrdRecInput where
  pre x args :=
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (bp : ℕ) (retL : ℕ) (bagL : ℕ) (h0 : ℕ)
      (bp0 : List ℕ) (rl0 : List ℕ) (bl0 : List ℕ),
      ⌜args = [g, ov, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, bp, retL, bagL, h0] ∧
        OrdRecValid x ∧
        bp0.length = x.Y.length ∧ rl0.length = x.Y.length ∧ bl0.length = x.Y.length ∧
        g + 1 + 1 < 2 ^ w ∧ x.d + 1 < 2 ^ w ∧
        h0 + ordRecSpace x.d x.H.n x.H.m x.Y.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.list bp bp0 * Assn.list retL rl0 * Assn.list bagL bl0 *
      Assn.tank h0 (ordRecSpace x.d x.H.n x.H.m x.Y.length + x.r)
  post x args v :=
    ⨆ (g : ℕ) (ov : ℕ) (ys : ℕ) (lp : ℕ) (rp : ℕ) (bp : ℕ) (retL : ℕ) (bagL : ℕ) (h0 : ℕ)
      (bagPtrs : List ℕ) (Ds : List (List ℕ)) (Ps : List (List ℕ)) (used : ℕ) (rem : Assn),
      ⌜args = [g, ov, ys, x.Y.length, lp, x.L.length, rp, x.R.length, x.d, bp, retL, bagL, h0] ∧
        v = h0 + used ∧ used ≤ ordRecSpace x.d x.H.n x.H.m x.Y.length ∧
        bagPtrs.length = x.Y.length ∧
        OrdResult x.d x.H x.origV x.Y x.L x.R Ds Ps ∧
        bagsAssn bagPtrs Ds Ps * rem ≤ Assn.block h0 used⌝ *
      Assn.list g x.H.encode * Assn.list ov x.origV * Assn.list ys x.Y *
      Assn.list lp x.L * Assn.list rp x.R *
      Assn.list bp bagPtrs *
      Assn.list retL (Ds.map List.length) *
      Assn.list bagL (List.zipWith (fun D P => D.length + P.length) Ds Ps) *
      bagsAssn bagPtrs Ds Ps *
      rem *
      Assn.tank (h0 + used) (ordRecSpace x.d x.H.n x.H.m x.Y.length - used + x.r)

private lemma list_singleton_eq (a : ℕ) {xs : List ℕ} (h : xs.length = 1) :
    ∃ x₀, xs = [x₀] ∧ Assn.list a xs = (a ↦ x₀) := by
  cases xs with
  | nil => simp at h
  | cons x₀ rest =>
    have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst hnil
    exact ⟨x₀, rfl, by simp [Assn.list_cons]⟩

private lemma singleton_list_of_pt (a x : ℕ) : (a ↦ x) = Assn.list a [x] := by
  simp [Assn.list_cons]

private lemma rep_split (a m k : ℕ) :
    Assn.list a (List.replicate (m + k) 0) =
      Assn.list a (List.replicate m 0) * Assn.list (a + m) (List.replicate k 0) := by
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private lemma list_getD_replicate_zero (n u : ℕ) : (List.replicate n 0).getD u 0 = 0 := by
  by_cases h : u < n
  · rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_replicate]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega)]

private lemma se_ret_reg {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {r v : ℕ} {Q : Outcome → Regs → Assn}
    (hv : argRegs l r = v)
    (hQ : $ (c - 2) * Hs.prod ≤ Q (.returned v) (argRegs l) * Assn.gc) :
    SE w p names l c Hs (.ret (.reg r)) Q :=
  SE.ret (hv ▸ EvalsTo.reg r) rfl rfl hQ

private lemma se_ret_seq_reg {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} {r v : ℕ} {t : Stmt} {Q : Outcome → Regs → Assn}
    (hv : argRegs l r = v)
    (hQ : $ (c - 3) * Hs.prod ≤ Q (.returned v) (argRegs l) * Assn.gc) :
    SE w p names l c Hs (.seq (.ret (.reg r)) t) Q :=
  SE.ret_seq (hv ▸ EvalsTo.reg r) rfl rfl hQ

private lemma add_empty_list (a : ℕ) (P : Assn) : P = P * Assn.list a [] := by
  simp [Assn.list_nil]

set_option maxHeartbeats 800000 in
theorem ordRec_meets {w : ℕ} {p : Program} {f leafStepP splitStepP Ksplit : ℕ}
    (hp : p.procs[f]? = some (ordRec leafStepP splitStepP f))
    (hleaf : Meets w p leafStepP ((ordLeafStepSpec w).withCost fun x _ => 220 * x.H.n + 260))
    (hsplit : Meets w p splitStepP ((ordSplitStepSpec w).withCost fun x _ =>
      Ksplit * ((x.d + 1) * (x.H.n + x.H.m + 1)))) :
    Meets w p f ((ordRecSpec w).withCost fun x _ =>
      (Ksplit + 500) * ((x.d + 1) * ordPot x.d x.H.n x.H.m x.Y.length)) := by
  refine meets_of_below (fun x _ => x.Y.length) hp fun N hN => ?_
  sep_enter x with hmeas hval hbp0 hrl0 hbl0 hgfit hd1fit hfit hw
  have hYpos : 0 < x.Y.length := List.length_pos_iff.mpr hval.2.2.2.1
  sep_step -- if t < 2
  · -- Base case: `x.Y.length = 1`
    have hY1 : x.Y.length = 1 := by wr_omega
    obtain ⟨p0, hp0_eq, hbp_pt⟩ := list_singleton_eq bp (by wr_omega : bp0.length = 1)
    obtain ⟨r0, hr0_eq, hrl_pt⟩ := list_singleton_eq retL (by wr_omega : rl0.length = 1)
    obtain ⟨b0, hb0_eq, hbl_pt⟩ := list_singleton_eq bagL (by wr_omega : bl0.length = 1)
    rw [hbp_pt, hrl_pt, hbl_pt]
    have hsp1 : ordRecSpace x.d x.H.n x.H.m x.Y.length = 40 * (x.H.n + x.H.m + 1) := by
      rw [hY1, ordRecSpace, ordPot_one]
    have h2n_le : x.H.n + x.H.n ≤ ordRecSpace x.d x.H.n x.H.m x.Y.length := by wr_omega
    have htank1 : ordRecSpace x.d x.H.n x.H.m x.Y.length + x.r =
        (x.H.n + x.H.n) + (ordRecSpace x.d x.H.n x.H.m x.Y.length - (x.H.n + x.H.n) + x.r) := by wr_omega
    rw [htank1]
    have h1w : 1 < 2 ^ w := by wr_omega
    sep_step -- seq_assoc
    sep_step from { x with r := ordRecSpace x.d x.H.n x.H.m x.Y.length - (x.H.n + x.H.n) + x.r }
      with hleafRes hDPlen
    sep_apply singleton_list_of_pt bp (h0 + x.H.n)
    sep_apply singleton_list_of_pt retL D₀.length
    sep_apply singleton_list_of_pt bagL x.H.n
    sep_apply (bagsAssn_singleton (h0 + x.H.n) D₀ P₀).symm
    have hDPlen_zip : [x.H.n] = List.zipWith (fun D P => D.length + P.length) [D₀] [P₀] := by
      simp [hDPlen]
    have hret_map : [D₀.length] = ([D₀] : List (List ℕ)).map List.length := rfl
    have hbp1_len : ([h0 + x.H.n] : List ℕ).length = x.Y.length := by simp [hY1]
    rw [hDPlen_zip, hret_map]
    have hrem1 : bagsAssn [h0 + x.H.n] [D₀] [P₀] * Assn.block h0 x.H.n ≤
        Assn.block h0 (x.H.n + x.H.n) := by
      rw [bagsAssn_singleton]
      calc Assn.list (h0 + x.H.n) (D₀ ++ P₀) * Assn.block h0 x.H.n
          = Assn.block h0 x.H.n * Assn.list (h0 + x.H.n) (D₀ ++ P₀) := mul_comm _ _
        _ ≤ Assn.block h0 x.H.n * Assn.block (h0 + x.H.n) x.H.n :=
            Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block (by simp [hDPlen]))
        _ = Assn.block h0 (x.H.n + x.H.n) := (Assn.block_add h0 x.H.n x.H.n).symm
    refine se_ret_seq_reg (v := h1) rfl ?_
    dsimp only [Spec.withCost, ordRecSpec]
    sep_exists g, ov, ys, lp, rp, bp, retL, bagL, h0, [h0 + x.H.n], [D₀], [P₀], (x.H.n + x.H.n),
      Assn.block h0 x.H.n
    have hpot1 : ordPot x.d x.H.n x.H.m x.Y.length = x.H.n + x.H.m + 1 := by
      rw [hY1, ordPot_one]
    rw [hpot1]
    have h1 : x.H.n + x.H.m + 1 ≤ (x.d + 1) * (x.H.n + x.H.m + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos x.d)
    have h2 : 500 * (x.H.n + x.H.m + 1) ≤ (Ksplit + 500) * ((x.d + 1) * (x.H.n + x.H.m + 1)) :=
      Nat.mul_le_mul (by wr_omega) h1
    wr_omega
  · -- Inductive case: `2 ≤ x.Y.length`
    have hY2 : 2 ≤ x.Y.length := by wr_omega
    wr_set t := x.Y.length
    wr_set k := t / 2
    have hk_pos : 0 < k := by wr_omega
    have hk_lt : k < t := by wr_omega
    have htk_lt : t - k < t := by wr_omega
    have hloc_le : 40 * (x.H.n + x.H.m + 1) ≤ ordRecSpace x.d x.H.n x.H.m t := by
      have h1 : x.H.n + x.H.m + 1 ≤ ordPot x.d x.H.n x.H.m t := by
        unfold ordPot
        have hcl : 1 ≤ Nat.clog 2 t + 1 := by wr_omega
        have hmul : (x.H.n + x.H.m + (x.d + 1) * (t - 1)) * 1 ≤
            (x.H.n + x.H.m + (x.d + 1) * (t - 1)) * (Nat.clog 2 t + 1) :=
          Nat.mul_le_mul_left _ hcl
        wr_omega
      unfold ordRecSpace; wr_omega
    have htank_sp : ordRecSpace x.d x.H.n x.H.m t + x.r =
        40 * (x.H.n + x.H.m + 1) + (ordRecSpace x.d x.H.n x.H.m t - 40 * (x.H.n + x.H.m + 1) + x.r) := by
      wr_omega
    rw [htank_sp]
    sep_step -- skip
    sep_step -- k := t / 2
    -- Call `ordSplitStep`
    sep_step from { x with r := ordRecSpace x.d x.H.n x.H.m t - 40 * (x.H.n + x.H.m + 1) + x.r }
      with hused_loc hxLd hxRd hxLY hxRY hxLL hxLR hxRR hvalL hvalR hn_sum hm_sum hgAfit hgBfit hcomb hremSplit
    sep_step -- gA := mem[h]
    sep_step -- ovA := mem[h + 1]
    sep_step -- ysA := mem[h + 2]
    sep_step -- lpA := mem[h + 3]
    sep_step -- spA := mem[h + 4]
    sep_step -- sLen := mem[h + 5]
    subst hsLen
    sep_step -- gB := mem[h + 6]
    sep_step -- ovB := mem[h + 7]
    sep_step -- ysB := mem[h + 8]
    sep_step -- spB := mem[h + 9]
    sep_step -- rpB := mem[h + 10]
    -- Split the output arrays `bp, retL, bagL` at `k`
    sep_words
    have hbp_k_lt : bp + t / 2 < 2 ^ w := by
      have := hwords (List.length_pos_iff.mp (by wr_omega)); wr_omega
    have hrl_k_lt : retL + t / 2 < 2 ^ w := by
      have := hwords_2 (List.length_pos_iff.mp (by wr_omega)); wr_omega
    have hbl_k_lt : bagL + t / 2 < 2 ^ w := by
      have := hwords_3 (List.length_pos_iff.mp (by wr_omega)); wr_omega
    sep_apply list_split bp (xs := bp0) (h := k) (by wr_omega)
    sep_apply list_split retL (xs := rl0) (h := k) (by wr_omega)
    sep_apply list_split bagL (xs := bl0) (h := k) (by wr_omega)
    -- Prepare space split for the two recursive calls
    have hsp_rec : ordRecSpace x.d xL.H.n xL.H.m k + ordRecSpace x.d xR.H.n xR.H.m (t - k) +
        40 * (x.H.n + x.H.m + 1) ≤ ordRecSpace x.d x.H.n x.H.m t :=
      ordRecSpace_split hY2 hn_sum hm_sum
    wr_set spL := ordRecSpace xL.d xL.H.n xL.H.m xL.Y.length
    wr_set spR := ordRecSpace xR.d xR.H.n xR.H.m xR.Y.length
    have hspL_eq : spL = ordRecSpace x.d xL.H.n xL.H.m k := by dsimp only [spL]; rw [hxLd, hxLY]
    have hspR_eq : spR = ordRecSpace x.d xR.H.n xR.H.m (t - k) := by dsimp only [spR]; rw [hxRd, hxRY]
    wr_set remAfter := ordRecSpace x.d x.H.n x.H.m t - (used + spL + spR)
    have htot_sp : used + spL + spR ≤ ordRecSpace x.d x.H.n x.H.m t := by wr_omega
    have htank_L : 40 * (x.H.n + x.H.m + 1) - used +
        (ordRecSpace x.d x.H.n x.H.m t - 40 * (x.H.n + x.H.m + 1) + x.r) =
        spL + (spR + remAfter + x.r) := by wr_omega
    rw [htank_L]
    have hbpL0 : (bp0.take k).length = xL.Y.length := by rw [List.length_take, Nat.min_eq_left (by wr_omega), hxLY]
    have hrlL0 : (rl0.take k).length = xL.Y.length := by rw [List.length_take, Nat.min_eq_left (by wr_omega), hxLY]
    have hblL0 : (bl0.take k).length = xL.Y.length := by rw [List.length_take, Nat.min_eq_left (by wr_omega), hxLY]
    have hbpR0 : (bp0.drop k).length = xR.Y.length := by rw [List.length_drop, hxRY]; wr_omega
    have hrlR0 : (rl0.drop k).length = xR.Y.length := by rw [List.length_drop, hxRY]; wr_omega
    have hblR0 : (bl0.drop k).length = xR.Y.length := by rw [List.length_drop, hxRY]; wr_omega
    -- First recursive call on `xL`
    have hxL_meas : xL.Y.length < N := by wr_omega
    have hfitL : h0 + used + spL < 2 ^ w := by wr_omega
    have hxL_r : OrdRecValid { xL with r := spR + remAfter + x.r } := hvalL
    sep_step from { xL with r := spR + remAfter + x.r }
      with _ _ _ husedL hbpL_len hResL hremL hh2
    -- Second recursive call on `xR`
    have htank_R : spL - used_1 + (spR + remAfter + x.r) =
        spR + ((spL - used_1) + remAfter + x.r) := by wr_omega
    rw [htank_R]
    have hxR_meas : xR.Y.length < N := by wr_omega
    have hfitR : h2 + spR < 2 ^ w := by wr_omega
    have htk_eq : t - t / 2 = xR.Y.length := hxRY.symm
    have hxR_r : OrdRecValid { xR with r := (spL - used_1) + remAfter + x.r } := hvalR
    sep_step from { xR with r := (spL - used_1) + remAfter + x.r }
      with _ _ _ _ husedR hbpR_len hResR hremR
    -- Rejoin output arrays and `bagsAssn`
    have hDL_len : Ds.length = k := by rw [hResL.1, hxLY]
    have hPL_len : Ps.length = k := by rw [hResL.2.1, hxLY]
    have hDR_len : Ds_1.length = t - k := by rw [hResR.1, hxRY]
    have hPR_len : Ps_1.length = t - k := by rw [hResR.2.1, hxRY]
    sep_apply list_join bp (xs := bagPtrs) (ys := bagPtrs_1) (h := k) (by wr_omega)
    sep_apply list_join retL (xs := Ds.map List.length) (ys := Ds_1.map List.length) (h := k)
      (by simp [hDL_len])
    sep_apply list_join bagL
      (xs := List.zipWith (fun D P => D.length + P.length) Ds Ps)
      (ys := List.zipWith (fun D P => D.length + P.length) Ds_1 Ps_1)
      (h := k) (by simp [hDL_len, hPL_len])
    sep_apply (bagsAssn_append (by wr_omega : bagPtrs.length = Ds.length) (by wr_omega : Ds.length = Ps.length)).symm
    have htot_used_le : used + used_1 + used_2 ≤ ordRecSpace x.d x.H.n x.H.m t := by wr_omega
    have htank_end : spR - used_2 + (spL - used_1 + remAfter + x.r) =
        ordRecSpace x.d x.H.n x.H.m t - (used + used_1 + used_2) + x.r := by wr_omega
    have hmap_app : Ds.map List.length ++ Ds_1.map List.length = (Ds ++ Ds_1).map List.length :=
      (List.map_append ..).symm
    have hzip_app : List.zipWith (fun D P => D.length + P.length) Ds Ps ++
        List.zipWith (fun D P => D.length + P.length) Ds_1 Ps_1 =
        List.zipWith (fun D P => D.length + P.length) (Ds ++ Ds_1) (Ps ++ Ps_1) :=
      (List.zipWith_append (by wr_omega : Ds.length = Ps.length)).symm
    have hbp_app_len : (bagPtrs ++ bagPtrs_1).length = x.Y.length := by simp; wr_omega
    have hRes_comb : OrdResult x.d x.H x.origV x.Y x.L x.R (Ds ++ Ds_1) (Ps ++ Ps_1) :=
      hcomb Ds Ps Ds_1 Ps_1 hResL hResR
    have htank_addr : h2 + used_2 = h0 + (used + used_1 + used_2) := by wr_omega
    rw [htank_end, hmap_app, hzip_app, htank_addr]
    wr_set remTot : Assn :=
      ((h0 ↦ gA) * (h0 + 1 ↦ ovAp) * (h0 + 2 ↦ ysAp) * (h0 + 3 ↦ lpAp) *
        (h0 + 4 ↦ spAp) * (h0 + 5 ↦ xL.R.length) *
        (h0 + 6 ↦ gB) * (h0 + 7 ↦ ovBp) * (h0 + 8 ↦ ysBp) * (h0 + 9 ↦ spBp) *
        (h0 + 10 ↦ rpBp) *
        Assn.list gA xL.H.encode * Assn.list ovAp xL.origV * Assn.list ysAp xL.Y *
        Assn.list lpAp xL.L * Assn.list spAp xL.R *
        Assn.list gB xR.H.encode * Assn.list ovBp xR.origV * Assn.list ysBp xR.Y *
        Assn.list spBp xR.L * Assn.list rpBp xR.R * rem) * rem_1 * rem_2
    have hremTot_le : bagsAssn (bagPtrs ++ bagPtrs_1) (Ds ++ Ds_1) (Ps ++ Ps_1) * remTot ≤
        Assn.block h0 (used + used_1 + used_2) := by
      rw [bagsAssn_append (by wr_omega : bagPtrs.length = Ds.length) (by wr_omega : Ds.length = Ps.length)]
      calc (bagsAssn bagPtrs Ds Ps * bagsAssn bagPtrs_1 Ds_1 Ps_1) * remTot
          = (((h0 ↦ gA) * (h0 + 1 ↦ ovAp) * (h0 + 2 ↦ ysAp) * (h0 + 3 ↦ lpAp) *
              (h0 + 4 ↦ spAp) * (h0 + 5 ↦ xL.R.length) *
              (h0 + 6 ↦ gB) * (h0 + 7 ↦ ovBp) * (h0 + 8 ↦ ysBp) * (h0 + 9 ↦ spBp) *
              (h0 + 10 ↦ rpBp) *
              Assn.list gA xL.H.encode * Assn.list ovAp xL.origV * Assn.list ysAp xL.Y *
              Assn.list lpAp xL.L * Assn.list spAp xL.R *
              Assn.list gB xR.H.encode * Assn.list ovBp xR.origV * Assn.list ysBp xR.Y *
              Assn.list spBp xR.L * Assn.list rpBp xR.R) * rem) *
            (bagsAssn bagPtrs Ds Ps * rem_1) *
            (bagsAssn bagPtrs_1 Ds_1 Ps_1 * rem_2) := by dsimp only [remTot]; ac_rfl
        _ ≤ Assn.block h0 used * Assn.block (h0 + used) used_1 * Assn.block h2 used_2 :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hremSplit hremL) hremR
        _ = Assn.block h0 (used + used_1 + used_2) := by
            rw [← Assn.block_add h0 used used_1,
              show h2 = h0 + (used + used_1) by wr_omega,
              ← Assn.block_add h0 (used + used_1) used_2]
    dsimp only [remTot] at hremTot_le
    refine se_ret_reg (v := h0 + (used + used_1 + used_2)) rfl ?_
    sep_exists g, ov, ys, lp, rp, bp, retL, bagL, h0,
      (bagPtrs ++ bagPtrs_1), (Ds ++ Ds_1), (Ps ++ Ps_1), (used + used_1 + used_2),
      (((h0 ↦ gA) * (h0 + 1 ↦ ovAp) * (h0 + 2 ↦ ysAp) * (h0 + 3 ↦ lpAp) *
        (h0 + 4 ↦ spAp) * (h0 + 5 ↦ xL.R.length) *
        (h0 + 6 ↦ gB) * (h0 + 7 ↦ ovBp) * (h0 + 8 ↦ ysBp) * (h0 + 9 ↦ spBp) *
        (h0 + 10 ↦ rpBp) *
        Assn.list gA xL.H.encode * Assn.list ovAp xL.origV * Assn.list ysAp xL.Y *
        Assn.list lpAp xL.L * Assn.list spAp xL.R *
        Assn.list gB xR.H.encode * Assn.list ovBp xR.origV * Assn.list ysBp xR.Y *
        Assn.list spBp xR.L * Assn.list rpBp xR.R * rem) * rem_1 * rem_2)
    -- Credit recurrence from `ordPot_split`:
    have hpot := ordPot_split (d := x.d) hY2 hn_sum hm_sum
    have hpot' : ordPot xL.d xL.H.n xL.H.m xL.Y.length +
        ordPot xR.d xR.H.n xR.H.m xR.Y.length + (x.H.n + x.H.m + 1) ≤
        ordPot x.d x.H.n x.H.m t := by
      rw [hxLd, hxLY, hxRd, hxRY]; exact hpot
    have hmul1 : (x.d + 1) * (ordPot xL.d xL.H.n xL.H.m xL.Y.length +
        ordPot xR.d xR.H.n xR.H.m xR.Y.length + (x.H.n + x.H.m + 1)) ≤
        (x.d + 1) * ordPot x.d x.H.n x.H.m t := Nat.mul_le_mul_left _ hpot'
    have hmul2 : (Ksplit + 500) * ((x.d + 1) * (ordPot xL.d xL.H.n xL.H.m xL.Y.length +
        ordPot xR.d xR.H.n xR.H.m xR.Y.length + (x.H.n + x.H.m + 1))) ≤
        (Ksplit + 500) * ((x.d + 1) * ordPot x.d x.H.n x.H.m t) := Nat.mul_le_mul_left _ hmul1
    have hdist : (Ksplit + 500) * ((x.d + 1) * (ordPot xL.d xL.H.n xL.H.m xL.Y.length +
        ordPot xR.d xR.H.n xR.H.m xR.Y.length + (x.H.n + x.H.m + 1))) =
        (Ksplit + 500) * ((xL.d + 1) * ordPot xL.d xL.H.n xL.H.m xL.Y.length) +
        (Ksplit + 500) * ((xR.d + 1) * ordPot xR.d xR.H.n xR.H.m xR.Y.length) +
        Ksplit * ((x.d + 1) * (x.H.n + x.H.m + 1)) +
        500 * ((x.d + 1) * (x.H.n + x.H.m + 1)) := by
      rw [hxLd, hxRd]; ring
    have h500 : 500 ≤ 500 * ((x.d + 1) * (x.H.n + x.H.m + 1)) :=
      Nat.le_mul_of_pos_right 500 (Nat.mul_pos (Nat.succ_pos x.d) (by wr_omega))
    wr_omega

/-! ## Top-level procedure `orderedBagsMain` and its specification -/

/-- Named mathematical input of `orderedBagsMain` (Lemma 11.1). -/
structure OrderedBagsInput where
  /-- The input society `(G, Ω)`. -/
  F : Society
  /-- Upper bound `d` on the depth of `F`. -/
  d : ℕ
  /-- Remaining unused words in the heap tank after `orderedBagsSpace`. -/
  r : ℕ

/-- Top-level procedure of **Lemma 11.1 (Ordered bags under a depth bound)**:
given `F.graph.encode` at `g`, `F.sites` of length `t` at `ys`, depth bound `d`, and heap pointer
`h`, computes the path decomposition `B_0, …, B_{t-1}`, retained bags `D_i`, private parts `P_i`,
and the deduplicated retained set `D` (with its `0/1` mark array). -/
wram_def orderedBagsMain (initRngP recP markAllP collectP : ℕ) (g, ys, t, d, h) {
  n := mem[g]
  bp := h + 1
  rl := bp + t
  bl := rl + t
  retOut := bl + t
  retMark := retOut + n
  ov := retMark + n
  recH := ov + n
  x := initRngP(ov, n)
  h1 := recP(g, ov, ys, t, h, 0, h, 0, d, bp, rl, bl, recH)
  x := markAllP(bp, rl, t, retMark)
  retLen := collectP(retMark, n, retOut)
  mem[h] := retLen
  return h1
}

/-- Specification of `orderedBagsMain` (**Lemma 11.1**, Section 11).

Input at `args = [g, ys, F.sites.length, d, h]`:
* `Assn.list g F.graph.encode * Assn.list ys F.sites` (preserved unchanged);
* `Assn.tank h (orderedBagsSpace d F.graph.n F.graph.m F.sites.length + r)`.

Output written starting at `h` (with `t = F.sites.length`, `n = F.graph.n`):
* `h ↦ retAll.length`: size of the retained set `D = retainedSet F.sites B`;
* `h + 1 .. h + 1 + t`: `bagPtrs` (`bagPtrs[i]` points to `D_i ++ P_i`);
* `h + 1 + t .. h + 1 + 2t`: `retLens` (`retLens[i] = |D_i| ≤ 2d + 1`);
* `h + 1 + 2t .. h + 1 + 3t`: `bagLens` (`bagLens[i] = |B_i| = |D_i| + |P_i|`);
* `h + 1 + 3t .. h + 1 + 3t + |D|`: `retAll` (duplicate-free sorted list of `D`, in `n` cells);
* `h + 1 + 3t + n .. h + 1 + 3t + 2n`: `retMark` (`0/1` mark array of `D`, length `n`);
* `bagsAssn bagPtrs Ds Ps`: for each `i < t`, `Assn.list bagPtrs[i] (Ds[i] ++ Ps[i])` where `Ds[i]`
  is a duplicate-free list of `D_i`, `Ps[i]` is a duplicate-free list of `P_i`, and `Ds[i] ++ Ps[i]`
  is a duplicate-free list of `B_i`;
* returns the new heap pointer `h + used` (`used ≤ orderedBagsSpace d n m t`) with remaining tank
  `Assn.tank (h + used) (orderedBagsSpace d n m t - used + r)`. -/
def orderedBagsSpec (w : ℕ) : Spec OrderedBagsInput where
  pre x args :=
    ⨆ (g : ℕ) (ys : ℕ) (h : ℕ),
      ⌜args = [g, ys, x.F.sites.length, x.d, h] ∧
        x.F.IsValid ∧ x.F.sites ≠ [] ∧ x.F.depth ≤ x.d ∧
        g + 1 + 1 < 2 ^ w ∧ x.d + 1 < 2 ^ w ∧
        h + orderedBagsSpace x.d x.F.graph.n x.F.graph.m x.F.sites.length < 2 ^ w ∧
        2 < 2 ^ w⌝ *
      Assn.list g x.F.graph.encode * Assn.list ys x.F.sites *
      Assn.tank h (orderedBagsSpace x.d x.F.graph.n x.F.graph.m x.F.sites.length + x.r)
  post x args v :=
    ⨆ (g : ℕ) (ys : ℕ) (h : ℕ) (bagPtrs : List ℕ) (Ds : List (List ℕ)) (Ps : List (List ℕ))
      (retAll : List ℕ) (retMark : List ℕ) (used : ℕ) (rem : Assn),
      let B := ordBagsOf Ds Ps
      let t := x.F.sites.length
      let n := x.F.graph.n
      ⌜args = [g, ys, t, x.d, h] ∧
        v = h + used ∧ used ≤ orderedBagsSpace x.d n x.F.graph.m t ∧
        bagPtrs.length = t ∧ Ds.length = t ∧ Ps.length = t ∧ B.length = t ∧
        x.F.graph.IsPathDecomposition B ∧
        (∀ i : Fin t, x.F.sites[i] ∈ B.getD i.1 ∅) ∧
        PathAdhesionAtMost B x.d ∧
        (∀ i : Fin t,
          (Ds.getD i.1 []).Nodup ∧
          (Ps.getD i.1 []).Nodup ∧
          (Ds.getD i.1 [] ++ Ps.getD i.1 []).Nodup ∧
          (Ds.getD i.1 []).toFinset = retainedBag x.F.sites B i.1 ∧
          (Ds.getD i.1 []).length ≤ 2 * x.d + 1 ∧
          (Ps.getD i.1 []).toFinset = privateBag x.F.sites B i.1 ∧
          (Ds.getD i.1 [] ++ Ps.getD i.1 []).toFinset = B.getD i.1 ∅) ∧
        (∀ i : Fin t,
          retainedBag x.F.sites B i.1 = retainedSet x.F.sites B ∩ B.getD i.1 ∅) ∧
        (∀ i : Fin t, (retainedBag x.F.sites B i.1).card ≤ 2 * x.d + 1) ∧
        (∀ i : Fin t, ∀ u ∈ privateBag x.F.sites B i.1,
          ∀ j : Fin B.length, u ∈ B[j] → j.1 = i.1) ∧
        (∀ i : Fin t,
          x.F.graph.openNbr (privateBag x.F.sites B i.1) ⊆ retainedBag x.F.sites B i.1) ∧
        retAll.Nodup ∧ retAll.length ≤ n ∧
        retAll.toFinset = retainedSet x.F.sites B ∧
        retMark.length = n ∧
        (∀ u < n, retMark.getD u 0 ≠ 0 ↔ u ∈ retainedSet x.F.sites B) ∧
        ((h ↦ retAll.length) *
          Assn.list (h + 1) bagPtrs *
          Assn.list (h + 1 + t) (Ds.map List.length) *
          Assn.list (h + 1 + t + t) (List.zipWith (fun D P => D.length + P.length) Ds Ps) *
          Assn.list (h + 1 + t + t + t) retAll *
          Assn.block (h + 1 + t + t + t + retAll.length) (n - retAll.length) *
          Assn.list (h + 1 + t + t + t + n) retMark *
          bagsAssn bagPtrs Ds Ps) * rem ≤ Assn.block h used⌝ *
      Assn.list g x.F.graph.encode * Assn.list ys x.F.sites *
      (h ↦ retAll.length) *
      Assn.list (h + 1) bagPtrs *
      Assn.list (h + 1 + t) (Ds.map List.length) *
      Assn.list (h + 1 + t + t) (List.zipWith (fun D P => D.length + P.length) Ds Ps) *
      Assn.list (h + 1 + t + t + t) retAll *
      Assn.block (h + 1 + t + t + t + retAll.length) (n - retAll.length) *
      Assn.list (h + 1 + t + t + t + n) retMark *
      bagsAssn bagPtrs Ds Ps *
      rem *
      Assn.tank (h + used) (orderedBagsSpace x.d n x.F.graph.m t - used + x.r)

private lemma sumLens_le_of_bound {Ds : List (List ℕ)} {b : ℕ}
    (hb : ∀ i : Fin Ds.length, (Ds.getD i.1 []).length ≤ b) :
    sumLens Ds ≤ b * Ds.length := by
  unfold sumLens
  have hall : ∀ l ∈ Ds.map List.length, l ≤ b := by
    intro l hl
    rcases List.mem_map.mp hl with ⟨D, hD, rfl⟩
    rcases List.mem_iff_getElem.mp hD with ⟨i, hi, rfl⟩
    have := hb ⟨i, hi⟩
    rwa [List.getD_eq_getElem _ _ hi] at this
  have hsum : ∀ xs : List ℕ, (∀ a ∈ xs, a ≤ b) → xs.sum ≤ b * xs.length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
      have ha := hxs a (List.mem_cons_self ..)
      have has := ih fun x hx => hxs x (List.mem_cons_of_mem a hx)
      wr_omega
  simpa [List.length_map] using hsum (Ds.map List.length) hall

private lemma rep_split_head (h r : ℕ) :
    Assn.list h (List.replicate (1 + r) 0) = (h ↦ 0) * Assn.list (h + 1) (List.replicate r 0) := by
  rw [Nat.add_comm, List.replicate_succ, Assn.list_cons]

theorem orderedBagsMain_meets {w : ℕ} {p : Program}
    {f initRngP recP markAllP collectP Krec : ℕ}
    (hp : p.procs[f]? = some (orderedBagsMain initRngP recP markAllP collectP))
    (hinit : Meets w p initRngP ((ordInitRangeSpec w).withCost fun xs _ => 25 * xs.length + 25))
    (hrec : Meets w p recP ((ordRecSpec w).withCost fun y _ =>
      Krec * ((y.d + 1) * ordPot y.d y.H.n y.H.m y.Y.length)))
    (hmarkAll : Meets w p markAllP ((ordMarkAllRetSpec w).withCost fun y _ =>
      35 * sumLens y.2.1 + 70 * y.1.length + 30))
    (hcoll : Meets w p collectP ((ordCollectMarkedSpec w).withCost fun ms _ => 45 * ms.length + 30)) :
    Meets w p f ((orderedBagsSpec w).withCost fun x _ =>
      Krec * ((x.d + 1) * ordPot x.d x.F.graph.n x.F.graph.m x.F.sites.length) +
        200 * (x.F.graph.n + (x.d + 1) * x.F.sites.length + 1)) := by
  sep_enter x with hF hne hdepth hgfit hd1fit hfit hw
  wr_set n := x.F.graph.n
  wr_set m := x.F.graph.m
  wr_set t := x.F.sites.length
  have h1w : 1 < 2 ^ w := by wr_omega
  have hsp_eq : orderedBagsSpace x.d n m t + x.r =
      (1 + t + t + t + n + n + n) + (ordRecSpace x.d n m t + (9 + x.r)) := by
    unfold orderedBagsSpace; wr_omega
  rw [hsp_eq]
  sep_apply Assn.tank_take h (1 + t + t + t + n + n + n) (ordRecSpace x.d n m t + (9 + x.r))
  have hrep_eq : 1 + t + t + t + n + n + n = 1 + (t + (t + (t + (n + (n + n))))) := by wr_omega
  rw [hrep_eq]
  sep_apply rep_split_head h (t + (t + (t + (n + (n + n)))))
  sep_apply rep_split (h + 1) t (t + (t + (n + (n + n))))
  sep_apply rep_split (h + 1 + t) t (t + (n + (n + n)))
  sep_apply rep_split (h + 1 + t + t) t (n + (n + n))
  sep_apply rep_split (h + 1 + t + t + t) n (n + n)
  sep_apply rep_split (h + 1 + t + t + t + n) n n
  sep_apply list_encode_eq g x.F.graph
  sep_step -- n := mem[g]
  subst hn_1
  sep_apply (list_encode_eq g x.F.graph).symm
  sep_step -- bp := h + 1
  sep_step -- rl := bp + t
  try subst hrl
  sep_step -- bl := rl + t
  try subst hbl
  sep_step -- retOut := bl + t
  try subst hretOut
  sep_step -- retMark := retOut + n
  try subst hretMark
  sep_step -- ov := retMark + n
  try subst hov
  sep_step -- recH := ov + n
  try subst hrecH
  sep_step from (List.replicate n 0) -- initRngP(ov, n)
  -- Prepare root `OrdRecInput` and empty end-set assertions `Assn.list h [] = 1`
  wr_set x0 : OrdRecInput := ⟨x.d, x.F.graph, List.range n, x.F.sites, [], [], 9 + x.r⟩
  have hx0_val : OrdRecValid x0 :=
    ⟨hF.1, List.length_range, List.nodup_range, hne, hF.2.1, hF.2.2,
      List.nodup_nil, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
      List.nodup_nil, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil,
      ordCutInv_of_society hF hdepth⟩
  have hfit_rec : h + 1 + t + t + t + n + n + n + ordRecSpace x.d n m t < 2 ^ w := by
    unfold orderedBagsSpace at hfit; wr_omega
  have hrange_eq : List.range (List.replicate n 0).length = x0.origV := by simp [x0]
  have hrep_t : (List.replicate t 0).length = x0.Y.length := List.length_replicate
  rw [hrange_eq]
  sep_apply add_empty_list h (Assn.list g x.F.graph.encode)
  sep_apply add_empty_list h (Assn.list ys x.F.sites)
  sep_step from x0 with _ _ hused_rec hbp_len hRes hremRec
  change used ≤ ordRecSpace x.d n m t at hused_rec
  -- Apply `ordResult_top_to_lemma_11_1` to extract all Lemma 11.1 properties!
  have hA1 := ordResult_top_to_lemma_11_1 hF hne hRes
  rcases hA1 with ⟨hB_len, hPD, hsites_mem, hadh, hlist_props, hret_inter, hret_card, hpriv_uniq,
    hopen_sub, hret_iff⟩
  have hD_len : Ds.length = t := hRes.1
  have hP_len : Ps.length = t := hRes.2.1
  have ht_bp : t = bagPtrs.length := hbp_len.symm
  have hbp_D : bagPtrs.length = Ds.length := by wr_omega
  have hD_elt_lt : ∀ D ∈ Ds, ∀ u ∈ D, u < (List.replicate n 0).length := by
    intro D hD u hu
    rw [List.length_replicate]
    rcases List.mem_iff_getElem.mp hD with ⟨i, hi, rfl⟩
    have hi' : i < t := hD_len ▸ hi
    have huD : u ∈ retainedBag x.F.sites (ordBagsOf Ds Ps) i := by
      rw [← (hlist_props ⟨i, hi'⟩).2.2.2.1, List.getD_eq_getElem Ds [] hi]
      exact List.mem_toFinset.mpr hu
    rw [hret_inter ⟨i, hi'⟩] at huD
    have huB : u ∈ (ordBagsOf Ds Ps)[i]'(by wr_omega) := by
      have h2 := (Finset.mem_inter.mp huD).2
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h2
    exact Finset.mem_range.mp (hPD.2.2.1 ⟨i, by wr_omega⟩ huB)
  -- Call `ordMarkAllRet` and `ordCollectMarked`
  sep_step from (bagPtrs, Ds, Ps, List.replicate n 0) -- markAllP(bp, rl, t, retMark)
  wr_set retMark := markAllRetRun (List.replicate n 0) Ds
  have hrm_len : retMark.length = n := by rw [length_markAllRetRun, List.length_replicate]
  sep_step from retMark -- retLen := collectP(retMark, n, retOut)
  sep_step -- mem[h] := retLen
  -- Verify `retMark` and `retAll = subOrigV n (markPred retMark)` equal `retainedSet`
  have hrm_iff : ∀ u < n, retMark.getD u 0 ≠ 0 ↔ u ∈ retainedSet x.F.sites (ordBagsOf Ds Ps) := by
    intro u hu
    rw [markAllRetRun_getD_ne_zero _ Ds (by simp [hu]), list_getD_replicate_zero]
    simp only [ne_eq, not_true_eq_false, false_or, hret_iff u]
    constructor
    · rintro ⟨D, hD, huD⟩
      rcases List.mem_iff_getElem.mp hD with ⟨i, hi, rfl⟩
      refine ⟨⟨i, by wr_omega⟩, ?_⟩
      rwa [List.getD_eq_getElem Ds [] hi]
    · rintro ⟨i, hi⟩
      refine ⟨Ds.getD i.1 [], ?_, hi⟩
      rw [List.getD_eq_getElem Ds [] (by wr_omega)]
      exact List.getElem_mem _
  wr_set retAll := subOrigV retMark.length (markPred retMark)
  have hretAll_nd : retAll.Nodup := subOrigV_nodup ..
  have hretAll_len : retAll.length ≤ n := by rw [← hrm_len]; exact subOrigV_length_le ..
  have hretAll_fin : retAll.toFinset = retainedSet x.F.sites (ordBagsOf Ds Ps) := by
    have hsubR : retainedSet x.F.sites (ordBagsOf Ds Ps) ⊆ Finset.range n := by
      intro u hu
      obtain ⟨i, hi⟩ := (hret_iff u).mp hu
      have hD_mem : Ds.getD i.1 [] ∈ Ds := by
        rw [List.getD_eq_getElem Ds [] (by wr_omega)]; exact List.getElem_mem _
      exact Finset.mem_range.mpr (by simpa [List.length_replicate] using hD_elt_lt _ hD_mem u hi)
    have hretAll_eq : retAll = subOrigV n (markPred retMark) := by
      dsimp only [retAll]; rw [hrm_len]
    rw [hretAll_eq]
    exact subOrigV_toFinset_eq hsubR hrm_iff
  have hsum_le : sumLens Ds ≤ (2 * x.d + 1) * t := by
    have h1 := sumLens_le_of_bound (Ds := Ds) (b := 2 * x.d + 1) fun i =>
      (hlist_props ⟨i.1, by wr_omega⟩).2.2.2.2.1
    rw [hD_len] at h1; exact h1
  wr_set totUsed := (1 + t + t + t + n + n + n) + used
  have htotUsed_le : totUsed ≤ orderedBagsSpace x.d n m t := by
    unfold orderedBagsSpace; dsimp only [totUsed]; wr_omega
  have htank_final : ordRecSpace x.d n m t - used + (9 + x.r) =
      orderedBagsSpace x.d n m t - totUsed + x.r := by
    unfold orderedBagsSpace; dsimp only [totUsed]; wr_omega
  have haddr_final : h + 1 + t + t + t + n + n + n + used = h + totUsed := by
    dsimp only [totUsed]; wr_omega
  rw [htank_final, haddr_final, hrm_len]
  wr_set remMain : Assn := Assn.list (h + 1 + t + t + t + n + n) x0.origV * rem
  have hremMain_le :
      ((h ↦ retAll.length) *
        Assn.list (h + 1) bagPtrs *
        Assn.list (h + 1 + t) (Ds.map List.length) *
        Assn.list (h + 1 + t + t) (List.zipWith (fun D P => D.length + P.length) Ds Ps) *
        Assn.list (h + 1 + t + t + t) retAll *
        Assn.block (h + 1 + t + t + t + retAll.length) (n - retAll.length) *
        Assn.list (h + 1 + t + t + t + n) retMark *
        bagsAssn bagPtrs Ds Ps) * remMain ≤ Assn.block h totUsed := by
    have b0 : (h ↦ retAll.length) ≤ Assn.block h 1 := by
      simpa [Assn.list_singleton] using Assn.list_le_block (a := h) (l := [retAll.length]) rfl
    have b1 := Assn.list_le_block (a := h + 1) hbp_len
    have b2 := Assn.list_le_block (a := h + 1 + t) (show (Ds.map List.length).length = t by simp [hD_len])
    have b3 := Assn.list_le_block (a := h + 1 + t + t)
      (show (List.zipWith (fun D P => D.length + P.length) Ds Ps).length = t by simp [hD_len, hP_len])
    have b4 := Assn.list_le_block (a := h + 1 + t + t + t) (l := retAll) rfl
    have b5 := Assn.list_le_block (a := h + 1 + t + t + t + n) hrm_len
    have b6 := Assn.list_le_block (a := h + 1 + t + t + t + n + n) (show x0.origV.length = n by simp [x0])
    calc _ = (h ↦ retAll.length) *
            Assn.list (h + 1) bagPtrs *
            Assn.list (h + 1 + t) (Ds.map List.length) *
            Assn.list (h + 1 + t + t) (List.zipWith (fun D P => D.length + P.length) Ds Ps) *
            Assn.list (h + 1 + t + t + t) retAll *
            Assn.block (h + 1 + t + t + t + retAll.length) (n - retAll.length) *
            Assn.list (h + 1 + t + t + t + n) retMark *
            Assn.list (h + 1 + t + t + t + n + n) x0.origV *
            (bagsAssn bagPtrs Ds Ps * rem) := by dsimp only [remMain]; ac_rfl
      _ ≤ Assn.block h 1 * Assn.block (h + 1) t * Assn.block (h + 1 + t) t *
          Assn.block (h + 1 + t + t) t * Assn.block (h + 1 + t + t + t) retAll.length *
          Assn.block (h + 1 + t + t + t + retAll.length) (n - retAll.length) *
          Assn.block (h + 1 + t + t + t + n) n *
          Assn.block (h + 1 + t + t + t + n + n) n *
          Assn.block (h + 1 + t + t + t + n + n + n) used := by
          repeat' apply Assn.mul_le_mul_of_le
          all_goals first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6 | exact hremRec | exact le_rfl
      _ = Assn.block h totUsed := by
          have hb_eq : ∀ {a b p q : ℕ}, b = a + p → Assn.block a p * Assn.block b q = Assn.block a (p + q) := by
            intro a b p q heq; subst heq; exact (Assn.block_add a p q).symm
          rw [hb_eq (by wr_omega), hb_eq (by wr_omega), hb_eq (by wr_omega), hb_eq (by wr_omega),
            hb_eq (by wr_omega), hb_eq (by wr_omega), hb_eq (by wr_omega), hb_eq (by wr_omega)]
          congr 1; dsimp only [totUsed]; wr_omega
  dsimp only [remMain] at hremMain_le
  refine se_ret_reg (v := h1) rfl ?_
  dsimp only [Spec.withCost, orderedBagsSpec]
  sep_exists g, ys, h, bagPtrs, Ds, Ps, retAll, retMark, totUsed,
    (Assn.list (h + 1 + t + t + t + n + n) x0.origV * rem)
  -- Credit inequality: `35 * sumLens Ds + 70 * t + 70 * n + 200 ≤ 200 * (n + (d + 1) * t + 1)`
  have h1 : 35 * sumLens Ds ≤ 35 * ((2 * x.d + 1) * t) := Nat.mul_le_mul_left 35 hsum_le
  have h2 : (2 * x.d + 1) * t ≤ 2 * ((x.d + 1) * t) := by
    have : 2 * x.d + 1 ≤ 2 * (x.d + 1) := by wr_omega
    calc (2 * x.d + 1) * t ≤ (2 * (x.d + 1)) * t := Nat.mul_le_mul_right t this
      _ = 2 * ((x.d + 1) * t) := by ring
  have h3 : t ≤ (x.d + 1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos x.d)
  dsimp only [x0, n, m, t] at *
  wr_omega

/-! ## Module, determinism, and linking -/

/-- The linkable Word-RAM module of **Lemma 11.1 (Ordered bags under a depth bound)**.
Link alongside `MinorDecomp.Flow.flowMod`, `MinorDecomp.Wram.incMod` (or `wramGraphMod`),
`WordRAM.Std.arrayMod`, and `WordRAM.Std.stackMod`. -/
def orderedBagsMod : Module String :=
  ⟨[("ordInitRange", fun _ => ordInitRange),
    ("ordMarkList", fun _ => ordMarkList),
    ("ordLeafWrite", fun _ => ordLeafWrite),
    ("ordBuildMarkB", fun _ => ordBuildMarkB),
    ("ordRenumber", fun _ => ordRenumber),
    ("ordMapList", fun _ => ordMapList),
    ("ordClassifyEdge", fun _ => ordClassifyEdge),
    ("ordSplitEdgesCount", fun idx => ordSplitEdgesCount (idx "ordClassifyEdge")),
    ("ordSplitEdgesWrite", fun idx => ordSplitEdgesWrite (idx "ordClassifyEdge")),
    ("ordMarkAllRet", fun idx => ordMarkAllRet (idx "ordMarkList")),
    ("ordCollectMarked", fun _ => ordCollectMarked),
    ("ordLeafStep", fun idx => ordLeafStep (idx "ordMarkList") (idx "ordLeafWrite")),
    ("ordRunCutFlow", fun idx => ordRunCutFlow (idx "incBuild") (idx "fill") (idx "ordMarkList")
      (idx "disjointPaths")),
    ("ordRunCutMark", fun idx => ordRunCutMark (idx "ordMarkList") (idx "ordBuildMarkB")),
    ("ordRunCut", fun idx => ordRunCut (idx "ordRunCutFlow") (idx "ordRunCutMark")),
    ("ordBuildRenum", fun idx => ordBuildRenum (idx "ordRenumber")),
    ("ordBuildGraphs", fun idx => ordBuildGraphs (idx "ordBuildRenum")
      (idx "ordSplitEdgesCount") (idx "ordSplitEdgesWrite")),
    ("ordBuildMapsSide", fun idx => ordBuildMapsSide (idx "ordMapList")),
    ("ordBuildMaps", fun idx => ordBuildMaps (idx "ordBuildMapsSide")),
    ("ordBuildChildren", fun idx => ordBuildChildren (idx "ordBuildGraphs") (idx "ordBuildMaps")),
    ("ordSplitStep", fun idx => ordSplitStep (idx "ordRunCut") (idx "ordBuildChildren")),
    ("ordRec", fun idx => ordRec (idx "ordLeafStep") (idx "ordSplitStep") (idx "ordRec")),
    ("orderedBagsMain", fun idx => orderedBagsMain (idx "ordInitRange") (idx "ordRec")
      (idx "ordMarkAllRet") (idx "ordCollectMarked"))]⟩

theorem orderedBagsMod_noRand : orderedBagsMod.NoRand := by
  unfold orderedBagsMod
  intro q hq idx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ordInitRange, ordMarkList, ordLeafWrite, ordBuildMarkB, ordRenumber,
    ordMapList, ordClassifyEdge, ordSplitEdgesCount, ordSplitEdgesWrite, ordMarkAllRet,
    ordCollectMarked, ordLeafStep, ordRunCutFlow, ordRunCutMark, ordRunCut,
    ordBuildRenum, ordBuildGraphs, ordBuildMapsSide, ordBuildMaps, ordBuildChildren, ordSplitStep, ordRec,
    orderedBagsMain, forRange, forUp, Stmt.NoRand]

end MinorDecomp
