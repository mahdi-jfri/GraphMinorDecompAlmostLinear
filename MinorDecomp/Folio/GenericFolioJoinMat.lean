module

public import MinorDecomp.Folio.GenericFolioForest
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2b of `[KPS, Lemma 8.1]`: joining-edge matrix and matched-branch assembly

This file builds on `MinorDecomp.Folio.GenericFolioForest` to implement and verify
`gfFillJoinMat` (populating the `K × K` joining-edge matrix) and `gfAssembleMatched`
(assembling the `k` matched singly-named branches from the witnessing paths and branch forest).
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 3: Filling `joinMat` and assembling `CliqueData` (`gfFillJoinMat`, `gfAssembleClique`) -/

/-- Fill the `K × K` joining-edge matrix `joinMat` from `M.edge` (`clEdges`) using the exact
`completeGraphEdgeIdx h u v` formula (`O(K² · h)` = `O(K² · G.n)`). -/
wram_def gfFillJoinMat (avail, wBuf, slotToT, clEdges, h, K, joinMat) {
  for a in 0 .. K {
    biA := mem[avail + mem[wBuf + mem[slotToT + a]]]
    for b in 0 .. K {
      if a == b {
        mem[joinMat + a * K + b] := 0
      } else {
        biB := mem[avail + mem[wBuf + mem[slotToT + b]]]
        if biA < biB {
          u := biA
          v := biB
        } else {
          u := biB
          v := biA
        }
        acc := 0
        for ii in 0 .. u {
          acc := acc + (h - 1 - ii)
        }
        eIdx := acc + (v - u - 1)
        mem[joinMat + a * K + b] := mem[clEdges + eIdx]
      }
    }
  }
  return 0
}

/-- Pure functional model of `joinMat`: entry `a * K + b` (`a ≠ b`) is
`M.edge.getD (completeGraphEdgeIdx h (min biA biB) (max biA biB)) 0`, and `0` on the diagonal. -/
def expectedJoinMat (M : MinorModel) (h : ℕ) (W slotToT : List ℕ) (K : ℕ) : List ℕ :=
  (List.range K).flatMap fun a =>
    (List.range K).map fun b =>
      if a = b then 0
      else
        let biA := W.getD (slotToT.getD a 0) 0
        let biB := W.getD (slotToT.getD b 0) 0
        M.edge.getD (completeGraphEdgeIdx h (min biA biB) (max biA biB)) 0

theorem length_expectedJoinMat (M : MinorModel) (h : ℕ) (W slotToT : List ℕ) (K : ℕ) :
    (expectedJoinMat M h W slotToT K).length = K * K := by
  unfold expectedJoinMat
  rw [List.length_flatMap]
  have hmap : ((List.range K).map fun a => ((List.range K).map fun b =>
      if a = b then 0 else M.edge.getD (completeGraphEdgeIdx h
        (min (W.getD (slotToT.getD a 0) 0) (W.getD (slotToT.getD b 0) 0))
        (max (W.getD (slotToT.getD a 0) 0) (W.getD (slotToT.getD b 0) 0))) 0).length) =
      List.replicate K K := by
    apply List.ext_getElem <;> simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem expectedJoinMat_getD {M : MinorModel} {h : ℕ} {W slotToT : List ℕ} {K a b : ℕ}
    (ha : a < K) (hb : b < K) :
    (expectedJoinMat M h W slotToT K).getD (a * K + b) 0 =
      if a = b then 0
      else
        let biA := W.getD (slotToT.getD a 0) 0
        let biB := W.getD (slotToT.getD b 0) 0
        M.edge.getD (completeGraphEdgeIdx h (min biA biB) (max biA biB)) 0 := by
  have hidx : a * K + b < K * K := by
    have h1 := Nat.mul_le_mul_right K (show a + 1 ≤ K by wr_omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
  rw [List.getD_eq_getElem _ _ (by rw [length_expectedJoinMat]; exact hidx)]
  unfold expectedJoinMat
  have hf : ∀ x ∈ List.range K,
      ((List.range K).map fun y =>
        if x = y then 0
        else M.edge.getD (completeGraphEdgeIdx h
          (min (W.getD (slotToT.getD x 0) 0) (W.getD (slotToT.getD y 0) 0))
          (max (W.getD (slotToT.getD x 0) 0) (W.getD (slotToT.getD y 0) 0))) 0).length = K :=
    fun _ _ => by simp
  have hflat : ∀ (L : List ℕ) (f : ℕ → List ℕ) (hK : ∀ x ∈ L, (f x).length = K),
      ∀ (i : ℕ) (hi : i < L.length),
      (L.flatMap f)[i * K + b]'(by
        have hlen : (L.flatMap f).length = L.length * K := by
          rw [List.length_flatMap]
          have hm : L.map (fun x => (f x).length) = List.replicate L.length K := by
            apply List.ext_getElem <;> simp; intro r hr; exact hK _ (List.getElem_mem hr)
          rw [hm, List.sum_replicate, smul_eq_mul]
        rw [hlen]
        have h1 := Nat.mul_le_mul_right K (show i + 1 ≤ L.length by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega) =
      (f (L[i]'hi))[b]'(by rw [hK _ (List.getElem_mem hi)]; exact hb) := by
    intro L f hK
    induction L with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi
      have hfx : (f x).length = K := hK x (List.mem_cons_self ..)
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.getElem_append_left (by wr_omega)]
      | succ i' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        have hidx' : (i' + 1) * K + b = K + (i' * K + b) := by rw [Nat.add_mul, Nat.one_mul]; wr_omega
        rw [List.getElem_append_right (by rw [hfx, hidx']; wr_omega)]
        have hsub : (i' + 1) * K + b - (f x).length = i' * K + b := by rw [hfx, hidx']; wr_omega
        simp only [hsub]
        exact ih (fun y hy => hK y (List.mem_cons_of_mem _ hy)) i' (by simp at hi; wr_omega)
  have hres := hflat (List.range K) _ hf a (by simp [ha])
  simpa [List.getElem_range] using hres

/-- Specification of `gfFillJoinMat`. -/
def gfFillJoinMatSpec (w : ℕ) : Spec (Graph × MinorModel × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (G, M, h, avail, S, slotToT, jm0) args =>
    ⨆ (availA : ℕ) (wBuf : ℕ) (slotA : ℕ) (clEdges : ℕ) (joinMat : ℕ),
    let K := S.length
    let W := S.map (avail.getD · 0)
    ⌜args = [availA, wBuf, slotA, clEdges, h, K, joinMat] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ idx ∈ S, idx < avail.length) ∧ (∀ bi ∈ avail, bi < h) ∧ W.Nodup ∧
      slotToT.length = K ∧ slotToT.Nodup ∧ (∀ t ∈ slotToT, t < K) ∧
      jm0.length = K * K ∧ joinMat + K * K < 2 ^ w ∧ M.edge.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list slotA slotToT *
      Assn.list clEdges M.edge *
      Assn.list joinMat jm0
  post := fun (_G, M, h, avail, S, slotToT, _) args r =>
    ⨆ (availA : ℕ) (wBuf : ℕ) (slotA : ℕ) (clEdges : ℕ) (joinMat : ℕ),
    let K := S.length
    let W := S.map (avail.getD · 0)
    ⌜args = [availA, wBuf, slotA, clEdges, h, K, joinMat] ∧ r = 0⌝ *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list slotA slotToT *
      Assn.list clEdges M.edge *
      Assn.list joinMat (expectedJoinMat M h W slotToT K)

/-- Step cost of `gfFillJoinMat`: `O(K² · (h + 1) + 1)`. -/
def gfFillJoinMatCost (h K : ℕ) : ℕ :=
  K * K * (35 * h + 80) + 50 * K + 40

theorem gfFillJoinMat_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some gfFillJoinMat) :
    Meets w p f ((gfFillJoinMatSpec w).withCost fun x _ =>
      gfFillJoinMatCost x.2.2.1 x.2.2.2.2.1.length) := by
  sep_enter ⟨G, M, h, avail, S, slotToT, jm0⟩
    with hG hMod hSlt havail hWnd hslot_len hslot_nd hslot_lt hjm0_len hjm_fit hMe_fit hw1
  wr_set K := S.length
  wr_set W := S.map (avail.getD · 0)
  wr_set exp := expectedJoinMat M h W slotToT K
  have hSlen : S.length = K := rfl
  have hexp_len : exp.length = K * K := length_expectedJoinMat M h W slotToT K
  have hMedge_len : M.edge.length = (completeGraph h).m := hMod.2.1
  have hWlen : W.length = K := List.length_map ..
  have hbi_of_slot : ∀ a (ha : a < K),
      ∃ (hst : slotToT[a]'(by wr_omega) < K)
        (hS : S[slotToT[a]'(by wr_omega)]'(by rw [hSlen]; exact hst) < avail.length),
      avail[S[slotToT[a]'(by wr_omega)]'(by rw [hSlen]; exact hst)]'hS =
        W.getD (slotToT.getD a 0) 0 ∧
      W.getD (slotToT.getD a 0) 0 < h := by
    intro a ha
    have hst : slotToT[a]'(by wr_omega) < K := hslot_lt _ (List.getElem_mem (by wr_omega))
    have hS : S[slotToT[a]'(by wr_omega)]'(by rw [hSlen]; exact hst) < avail.length := hSlt _ (List.getElem_mem _)
    have heq : avail[S[slotToT[a]'(by wr_omega)]'(by rw [hSlen]; exact hst)]'hS = W.getD (slotToT.getD a 0) 0 := by
      rw [List.getD_eq_getElem slotToT 0 (by wr_omega), List.getD_eq_getElem W 0 (by wr_omega)]
      simp only [W, List.getElem_map]
      rw [List.getD_eq_getElem avail 0 hS]
    exact ⟨hst, hS, heq, heq ▸ havail _ (List.getElem_mem hS)⟩
  have hjm_init : exp.take (0 * K) ++ jm0.drop (0 * K) = jm0 := by simp
  sep_apply (congrArg (Assn.list joinMat) hjm_init).symm
  sep_for (fun a (tmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[availA, wBuf, slotA, clEdges, h, K, joinMat, a,
      tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2.1, tmp.2.2.2.2.2.1,
      tmp.2.2.2.2.2.2.1, tmp.2.2.2.2.2.2.2],
     a ≤ K,
     (K - a) * (K * (35 * h + 80) + 40) + 15,
     [Assn.list availA avail, Assn.list wBuf S, Assn.list slotA slotToT,
      Assn.list clEdges M.edge, Assn.list joinMat (exp.take (a * K) ++ jm0.drop (a * K))]⟩)
    with ⟨t_biA, t_b, t_biB, t_u, t_v, t_acc, t_ii, t_eIdx⟩
  · obtain ⟨hstA, hSA, hbiA_eq, hbiA_lt⟩ := hbi_of_slot a hhi
    wr_set biA0 := W.getD (slotToT.getD a 0) 0
    sep_step -- biA
    have hbiA_r : biA = biA0 := by rwa [← hbiA_eq]
    subst hbiA_r
    have haK_le : a * K ≤ K * K := Nat.mul_le_mul_right K (by wr_omega)
    have hmul_step : (K - a) * (K * (35 * h + 80) + 40) =
        (K - (a + 1)) * (K * (35 * h + 80) + 40) + (K * (35 * h + 80) + 40) := by
      rw [show K - a = (K - (a + 1)) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
    sep_for (fun b (itmp : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      ⟨[availA, wBuf, slotA, clEdges, h, K, joinMat, a, biA0, b,
        itmp.1, itmp.2.1, itmp.2.2.1, itmp.2.2.2.1, itmp.2.2.2.2.1, itmp.2.2.2.2.2],
       b ≤ K,
       (K - b) * (35 * h + 70) + (K - (a + 1)) * (K * (35 * h + 80) + 40) + 25,
       [Assn.list availA avail, Assn.list wBuf S, Assn.list slotA slotToT,
        Assn.list clEdges M.edge,
        Assn.list joinMat (exp.take (a * K + b) ++ jm0.drop (a * K + b))]⟩)
      with ⟨i_biB, i_u, i_v, i_acc, i_ii, i_eIdx⟩
    · have hab_lt : a * K + b < K * K := by
        have h1 := Nat.mul_le_mul_right K (show a + 1 ≤ K by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
      have hcur_len : (exp.take (a * K + b) ++ jm0.drop (a * K + b)).length = K * K := by
        rw [List.length_append, List.length_take_of_le (by wr_omega), List.length_drop]; wr_omega
      have hset_next : ∀ val, val = exp[a * K + b]'(by wr_omega) →
          (exp.take (a * K + b) ++ jm0.drop (a * K + b)).set (a * K + b) val =
            exp.take (a * K + (b + 1)) ++ jm0.drop (a * K + (b + 1)) := by
        intro val rfl
        have hdrop : jm0.drop (a * K + b) = jm0[a * K + b]'(by wr_omega) :: jm0.drop (a * K + b + 1) :=
          List.drop_eq_getElem_cons (by wr_omega)
        rw [hdrop, List.set_append, List.length_take_of_le (by wr_omega)]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
        rw [show a * K + (b + 1) = a * K + b + 1 by wr_omega,
          List.take_succ_eq_append_getElem (by wr_omega : a * K + b < exp.length),
          List.append_assoc, List.singleton_append]
      have hexp_at : exp[a * K + b]'(by wr_omega) =
          if a = b then 0
          else M.edge.getD (completeGraphEdgeIdx h
            (min biA0 (W.getD (slotToT.getD b 0) 0)) (max biA0 (W.getD (slotToT.getD b 0) 0))) 0 := by
        rw [← List.getD_eq_getElem _ 0, expectedJoinMat_getD hhi hhi_1]
      have hcost_b : (K - b) * (35 * h + 70) = (K - (b + 1)) * (35 * h + 70) + (35 * h + 70) := by
        rw [show K - b = (K - (b + 1)) + 1 by wr_omega, Nat.add_mul, Nat.one_mul]
      sep_step -- if a == b
      · -- `a = b`
        have hval0 : 0 = exp[a * K + b]'(by wr_omega) := by rw [hexp_at]; simp [hcond]
        sep_step
        rw [hset_next 0 hval0]
      · -- `a ≠ b`
        obtain ⟨hstB, hSB, hbiB_eq, hbiB_lt⟩ := hbi_of_slot b hhi_1
        wr_set biB0 := W.getD (slotToT.getD b 0) 0
        have hbi_ne : biA0 ≠ biB0 := by
          intro heq
          have hst_ne : slotToT[a]'(by wr_omega) ≠ slotToT[b]'(by wr_omega) := fun h1 =>
            hcond ((List.Nodup.getElem_inj_iff hslot_nd).mp h1)
          have h1 : W[slotToT[a]'(by wr_omega)]'(by wr_omega) = W[slotToT[b]'(by wr_omega)]'(by wr_omega) := by
            dsimp only [biA0, biB0] at heq
            rw [List.getD_eq_getElem slotToT 0 (by wr_omega), List.getD_eq_getElem slotToT 0 (by wr_omega),
              List.getD_eq_getElem W 0 (by wr_omega), List.getD_eq_getElem W 0 (by wr_omega)] at heq
            exact heq
          exact hst_ne ((List.Nodup.getElem_inj_iff hWnd).mp h1)
        sep_step -- biB
        have hbiB_r : biB = biB0 := by rwa [← hbiB_eq]
        subst hbiB_r
        -- Helper for computing `completeGraphEdgeIdx h u v` after picking `(u, v) = (min, max)`
        have hrun_acc : ∀ (u0 v0 : ℕ), u0 = min biA0 biB0 → v0 = max biA0 biB0 →
            u0 < v0 ∧ v0 < h ∧ completeGraphEdgeIdx h u0 v0 < M.edge.length := by
          intro u0 v0 hu hv
          subst hu; subst hv
          refine ⟨by wr_omega, by wr_omega, ?_⟩
          rw [hMedge_len]; exact completeGraphEdgeIdx_lt (by wr_omega) (by wr_omega)
        sep_step -- if biA < biB
        · sep_step; sep_step; sep_step; sep_step -- u := biA; v := biB; acc := 0
          obtain ⟨huv, hvh, heIdx_lt⟩ := hrun_acc biA0 biB0 (min_eq_left (by wr_omega)).symm (max_eq_right (by wr_omega)).symm
          have hacc_le : ∀ ii ≤ biA0, ((List.range ii).map fun i => h - 1 - i).sum ≤
              completeGraphEdgeIdx h biA0 biB0 := by
            intro ii hii
            have hsub := list_range_sublist_of_le hii
            have hle := List.Sublist.sum_le_sum (hsub.map fun i => h - 1 - i) (fun _ _ => Nat.zero_le _)
            unfold completeGraphEdgeIdx; wr_omega
          sep_for fun ii =>
            ⟨[availA, wBuf, slotA, clEdges, h, K, joinMat, a, biA0, b,
              biB0, biA0, biB0, ((List.range ii).map fun i => h - 1 - i).sum, ii, i_eIdx],
             ii ≤ biA0,
             25 * (biA0 - ii) + (K - (b + 1)) * (35 * h + 70) + (K - (a + 1)) * (K * (35 * h + 80) + 40) + 55,
             [Assn.list availA avail, Assn.list wBuf S, Assn.list slotA slotToT,
              Assn.list clEdges M.edge,
              Assn.list joinMat (exp.take (a * K + b) ++ jm0.drop (a * K + b))]⟩
          · have hacc_fit : ((List.range ii).map fun i => h - 1 - i).sum + (h - 1 - ii) < 2 ^ w := by
              have hstep : ((List.range (ii + 1)).map fun i => h - 1 - i).sum =
                  ((List.range ii).map fun i => h - 1 - i).sum + (h - 1 - ii) := by
                rw [List.range_succ, List.map_append, List.sum_append]; simp
              have h1 := hacc_le (ii + 1) (by wr_omega)
              wr_omega
            sep_step
            rw [List.range_succ, List.map_append, List.sum_append]; simp
          · have heIdx_fit : ((List.range biA0).map fun i => h - 1 - i).sum + (biB0 - biA0 - 1) < 2 ^ w := by
              change completeGraphEdgeIdx h biA0 biB0 < 2 ^ w; wr_omega
            sep_step -- eIdx := acc + (v - u - 1)
            have heIdx_eq : eIdx = completeGraphEdgeIdx h biA0 biB0 := by
              unfold completeGraphEdgeIdx; exact heIdx
            subst heIdx_eq
            have hval_eq : M.edge[completeGraphEdgeIdx h biA0 biB0]'heIdx_lt = exp[a * K + b]'(by wr_omega) := by
              rw [hexp_at]; simp only [hcond, ↓reduceIte, min_eq_left (by wr_omega : biA0 ≤ biB0),
                max_eq_right (by wr_omega : biA0 ≤ biB0), List.getD_eq_getElem _ _ heIdx_lt]
            sep_step -- mem[joinMat + a * K + b] := mem[clEdges + eIdx]
            rw [hset_next _ hval_eq]
        · sep_step; sep_step; sep_step; sep_step -- u := biB; v := biA; acc := 0
          obtain ⟨huv, hvh, heIdx_lt⟩ := hrun_acc biB0 biA0 (min_eq_right (by wr_omega)).symm (max_eq_left (by wr_omega)).symm
          have hacc_le : ∀ ii ≤ biB0, ((List.range ii).map fun i => h - 1 - i).sum ≤
              completeGraphEdgeIdx h biB0 biA0 := by
            intro ii hii
            have hsub := list_range_sublist_of_le hii
            have hle := List.Sublist.sum_le_sum (hsub.map fun i => h - 1 - i) (fun _ _ => Nat.zero_le _)
            unfold completeGraphEdgeIdx; wr_omega
          sep_for fun ii =>
            ⟨[availA, wBuf, slotA, clEdges, h, K, joinMat, a, biA0, b,
              biB0, biB0, biA0, ((List.range ii).map fun i => h - 1 - i).sum, ii, i_eIdx],
             ii ≤ biB0,
             25 * (biB0 - ii) + (K - (b + 1)) * (35 * h + 70) + (K - (a + 1)) * (K * (35 * h + 80) + 40) + 55,
             [Assn.list availA avail, Assn.list wBuf S, Assn.list slotA slotToT,
              Assn.list clEdges M.edge,
              Assn.list joinMat (exp.take (a * K + b) ++ jm0.drop (a * K + b))]⟩
          · have hacc_fit : ((List.range ii).map fun i => h - 1 - i).sum + (h - 1 - ii) < 2 ^ w := by
              have hstep : ((List.range (ii + 1)).map fun i => h - 1 - i).sum =
                  ((List.range ii).map fun i => h - 1 - i).sum + (h - 1 - ii) := by
                rw [List.range_succ, List.map_append, List.sum_append]; simp
              have h1 := hacc_le (ii + 1) (by wr_omega)
              wr_omega
            sep_step
            rw [List.range_succ, List.map_append, List.sum_append]; simp
          · have heIdx_fit : ((List.range biB0).map fun i => h - 1 - i).sum + (biA0 - biB0 - 1) < 2 ^ w := by
              change completeGraphEdgeIdx h biB0 biA0 < 2 ^ w; wr_omega
            sep_step -- eIdx := acc + (v - u - 1)
            have heIdx_eq : eIdx = completeGraphEdgeIdx h biB0 biA0 := by
              unfold completeGraphEdgeIdx; exact heIdx
            subst heIdx_eq
            have hval_eq : M.edge[completeGraphEdgeIdx h biB0 biA0]'heIdx_lt = exp[a * K + b]'(by wr_omega) := by
              rw [hexp_at]; simp only [hcond, ↓reduceIte, min_eq_right (by wr_omega : biB0 ≤ biA0),
                max_eq_left (by wr_omega : biB0 ≤ biA0), List.getD_eq_getElem _ _ heIdx_lt]
            sep_step -- mem[joinMat + a * K + b] := mem[clEdges + eIdx]
            rw [hset_next _ hval_eq]
    · rw [show a * K + K = (a + 1) * K by rw [Nat.add_mul, Nat.one_mul]]
  · rw [show exp.take (K * K) = exp from List.take_of_length_le (by wr_omega),
      show jm0.drop (K * K) = [] from List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
    sep_run
  · unfold gfFillJoinMatCost
    have hmul : K * (K * (35 * h + 80) + 40) + K * 9 ≤ K * K * (35 * h + 80) + 50 * K := by
      rw [Nat.mul_add, ← Nat.mul_assoc]; wr_omega
    have hmulZ : ((K * (K * (35 * h + 80) + 40) + K * 9 : ℕ) : ℤ) ≤
        ((K * K * (35 * h + 80) + 50 * K : ℕ) : ℤ) := Nat.cast_le.mpr hmul
    simp only [Nat.sub_zero]
    push_cast at hmulZ ⊢; wr_linarith




/-! ## Section 4: Assembling `CliqueData` from witnessing paths and branch spanning forest -/

def pathEncOff (ps : List Path) (r : ℕ) : ℕ :=
  2 + ((ps.take r).flatMap Path.encode).length

lemma pathEncOff_zero (ps : List Path) : pathEncOff ps 0 = 2 := by
  simp [pathEncOff]

lemma pathEncOff_succ {ps : List Path} {r : ℕ} (hr : r < ps.length) :
    pathEncOff ps (r + 1) = pathEncOff ps r + (ps[r]'hr).verts.length + 1 + (ps[r]'hr).edges.length + 1 := by
  unfold pathEncOff
  rw [List.take_succ_eq_append_getElem hr, List.flatMap_append, List.flatMap_singleton,
    List.length_append]
  simp only [Path.encode, encList, List.length_append, List.length_cons]
  wr_omega

private lemma list_drop_add {α : Type*} (l : List α) (a b : ℕ) :
    l.drop (a + b) = (l.drop a).drop b := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    cases l with
    | nil => simp
    | cons x xs => rw [Nat.succ_add, List.drop_succ_cons, List.drop_succ_cons, ih]

private lemma winOut_drop_pathEncOff {ps : List Path} {r : ℕ} (hr : r < ps.length) :
    (0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r) =
      (ps[r]'hr).verts.length ::
        ((ps[r]'hr).verts ++
          ((ps[r]'hr).edges.length :: ((ps[r]'hr).edges ++ (ps.drop (r + 1)).flatMap Path.encode))) := by
  have hsplit : ps = ps.take r ++ (ps[r]'hr :: ps.drop (r + 1)) := by
    rw [← List.drop_eq_getElem_cons hr, List.take_append_drop]
  unfold pathEncOff
  rw [list_drop_add]
  change (ps.flatMap Path.encode).drop ((ps.take r).flatMap Path.encode).length = _
  conv_lhs => arg 2; rw [hsplit]
  rw [List.flatMap_append, List.flatMap_cons, List.drop_append_of_le_length (le_refl _),
    List.drop_length, List.nil_append]
  simp only [Path.encode, encList, List.append_assoc, List.cons_append]

lemma winOut_getElem_lv {ps : List Path} {r : ℕ} (hr : r < ps.length)
    (hlt : pathEncOff ps r < (0 :: ps.length :: ps.flatMap Path.encode).length) :
    (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r]'hlt = (ps[r]'hr).verts.length := by
  have hdrop := winOut_drop_pathEncOff hr
  have h0 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD 0 0 =
      (ps[r]'hr).verts.length := by rw [hdrop]; rfl
  have h1 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD 0 0 =
      (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r]'hlt := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; wr_omega), List.getElem_drop]
    simp
  exact h1.symm.trans h0

private lemma winOut_getElem_first {ps : List Path} {r : ℕ} (hr : r < ps.length)
    (hne : (ps[r]'hr).verts ≠ [])
    (hlt : pathEncOff ps r + 1 < (0 :: ps.length :: ps.flatMap Path.encode).length) :
    (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + 1]'hlt = (ps[r]'hr).first := by
  have hdrop := winOut_drop_pathEncOff hr
  have hlen : 0 < (ps[r]'hr).verts.length := List.length_pos_of_ne_nil hne
  have h0 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD 1 0 =
      (ps[r]'hr).verts.getD 0 0 := by
    rw [hdrop, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp),
      List.getElem_append_left hlen, ← List.getD_eq_getElem _ 0 hlen]
  have h1 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD 1 0 =
      (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + 1]'hlt := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; wr_omega), List.getElem_drop]
  rw [← h1, h0, Flow.path_first_eq_getElem hne, List.getD_eq_getElem _ _ hlen]

lemma winOut_getElem_last {ps : List Path} {r : ℕ} (hr : r < ps.length)
    (hne : (ps[r]'hr).verts ≠ [])
    (hlt : pathEncOff ps r + 1 + (ps[r]'hr).verts.length - 1 < (0 :: ps.length :: ps.flatMap Path.encode).length) :
    (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + 1 + (ps[r]'hr).verts.length - 1]'hlt =
      (ps[r]'hr).last := by
  have hdrop := winOut_drop_pathEncOff hr
  have hlen : 0 < (ps[r]'hr).verts.length := List.length_pos_of_ne_nil hne
  have hidx : pathEncOff ps r + 1 + (ps[r]'hr).verts.length - 1 = pathEncOff ps r + (ps[r]'hr).verts.length := by wr_omega
  have h0 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD (ps[r]'hr).verts.length 0 =
      (ps[r]'hr).verts.getD ((ps[r]'hr).verts.length - 1) 0 := by
    rw [hdrop]
    have hpos : (ps[r]'hr).verts.length = ((ps[r]'hr).verts.length - 1) + 1 := by wr_omega
    conv_lhs => rw [hpos]
    rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; wr_omega),
      List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)]
  have h1 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD (ps[r]'hr).verts.length 0 =
      (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + (ps[r]'hr).verts.length]'(by wr_omega) := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; wr_omega), List.getElem_drop]
  have h2 : (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + 1 + (ps[r]'hr).verts.length - 1]'hlt =
      (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + (ps[r]'hr).verts.length]'(by wr_omega) := by
    congr 1
  rw [h2, ← h1, h0, Flow.path_last_eq_getElem hne, List.getD_eq_getElem _ _ (by wr_omega)]

lemma winOut_getElem_le {ps : List Path} {r : ℕ} (hr : r < ps.length)
    (hlt : pathEncOff ps r + 1 + (ps[r]'hr).verts.length < (0 :: ps.length :: ps.flatMap Path.encode).length) :
    (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + 1 + (ps[r]'hr).verts.length]'hlt =
      (ps[r]'hr).edges.length := by
  have hdrop := winOut_drop_pathEncOff hr
  have h0 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD ((ps[r]'hr).verts.length + 1) 0 =
      (ps[r]'hr).edges.length := by
    rw [hdrop, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp),
      List.getElem_append_right (le_refl _)]
    simp
  have hidx : pathEncOff ps r + 1 + (ps[r]'hr).verts.length = pathEncOff ps r + ((ps[r]'hr).verts.length + 1) := by wr_omega
  have h1 : ((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r)).getD ((ps[r]'hr).verts.length + 1) 0 =
      (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + ((ps[r]'hr).verts.length + 1)]'(by wr_omega) := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_drop]; wr_omega), List.getElem_drop]
  have h2 : (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + 1 + (ps[r]'hr).verts.length]'hlt =
      (0 :: ps.length :: ps.flatMap Path.encode)[pathEncOff ps r + ((ps[r]'hr).verts.length + 1)]'(by wr_omega) := by
    congr 1
  rw [h2, ← h1, h0]

private lemma winOut_slice_dropLast {ps : List Path} {r : ℕ} (hr : r < ps.length) :
    (((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r + 1)).take ((ps[r]'hr).verts.length - 1)) =
      (ps[r]'hr).verts.dropLast := by
  have hdrop := winOut_drop_pathEncOff hr
  have h1 : (0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r + 1) =
      (ps[r]'hr).verts ++ ((ps[r]'hr).edges.length :: ((ps[r]'hr).edges ++ (ps.drop (r + 1)).flatMap Path.encode)) := by
    rw [list_drop_add, hdrop]; rfl
  rw [h1, List.take_append_of_le_length (by wr_omega : (ps[r]'hr).verts.length - 1 ≤ (ps[r]'hr).verts.length),
    List.dropLast_eq_take]

private lemma winOut_slice_edges {ps : List Path} {r : ℕ} (hr : r < ps.length) :
    (((0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r + 1 + (ps[r]'hr).verts.length + 1)).take
      (ps[r]'hr).edges.length) = (ps[r]'hr).edges := by
  have hdrop := winOut_drop_pathEncOff hr
  have h1 : (0 :: ps.length :: ps.flatMap Path.encode).drop (pathEncOff ps r + 1 + (ps[r]'hr).verts.length + 1) =
      (ps[r]'hr).edges ++ (ps.drop (r + 1)).flatMap Path.encode := by
    rw [show pathEncOff ps r + 1 + (ps[r]'hr).verts.length + 1 =
        pathEncOff ps r + (1 + ((ps[r]'hr).verts.length + 1)) by wr_omega,
      list_drop_add, hdrop, list_drop_add, List.drop_succ_cons, List.drop_zero,
      list_drop_add, List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]
    rfl
  rw [h1, List.take_append_of_le_length (le_refl _), List.take_length]

lemma winOut_off_le {ps : List Path} {r : ℕ} (_hr : r ≤ ps.length) :
    pathEncOff ps r ≤ (0 :: ps.length :: ps.flatMap Path.encode).length := by
  unfold pathEncOff
  have hsplit : ps = ps.take r ++ ps.drop r := (List.take_append_drop r ps).symm
  conv_rhs => rw [hsplit]
  simp only [List.length_cons, List.flatMap_append, List.length_append]
  wr_omega

/-- Pure helper: unique target branch index `t < W.length` whose representative equals `P.last`. -/
lemma exists_unique_target_idx {G : Graph} {h : ℕ} {M : MinorModel}
    (hMod : M.IsModel (completeGraph h) G) {W : List ℕ} (_hWnd : W.Nodup)
    (hWlt : ∀ bi ∈ W, bi < h) {X : Finset ℕ} {P : Path}
    (hP : Flow.IsABPath (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) P) :
    ∃ t < W.length, P.last = (M.branch.getD (W.getD t 0) []).headD 0 ∧
      P.last < G.n ∧ P.last ∈ (M.branch.getD (W.getD t 0) []).toFinset := by
  have hm := List.mem_toFinset.mp hP.2.2.1
  rcases List.mem_map.mp hm with ⟨bi, hbiW, hbeq⟩
  obtain ⟨t, ht, hWt⟩ := List.getElem_of_mem hbiW
  have hbi_lt : bi < h := hWlt bi hbiW
  have hBne : M.branch.getD bi [] ≠ [] := by
    intro hnil
    rcases (hMod.2.2.2.1 bi hbi_lt).nonempty with ⟨⟨v, hv⟩⟩
    change v ∈ M.branch.getD bi [] at hv; rw [hnil] at hv; exact List.not_mem_nil hv
  have hrep_in : (M.branch.getD bi []).headD 0 ∈ (M.branch.getD bi []).toFinset := by
    cases hl : M.branch.getD bi [] with
    | nil => exact absurd hl hBne
    | cons a rest => simp
  have hrep_lt : (M.branch.getD bi []).headD 0 < G.n :=
    hMod.2.2.1 bi hbi_lt _ (List.mem_toFinset.mp hrep_in)
  refine ⟨t, ht, ?_, hbeq ▸ hrep_lt, ?_⟩
  · rw [List.getD_eq_getElem W 0 ht, hWt]; exact hbeq.symm
  · rw [List.getD_eq_getElem W 0 ht, hWt, ← hbeq]; exact hrep_in

/-- Helper: copy slice into an array `prefix ++ base.drop prefix.length` at position `prefix.length`. -/
lemma copySlice_append_drop {A base pref : List ℕ} {i m : ℕ}
    (_hfit : pref.length + m ≤ base.length) :
    (pref ++ base.drop pref.length).take pref.length ++
      ((A.drop i).take m ++ (pref ++ base.drop pref.length).drop (pref.length + m)) =
    (pref ++ (A.drop i).take m) ++ base.drop (pref.length + m) := by
  rw [List.take_append_of_le_length (le_refl _), List.take_length,
    List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    Nat.add_sub_cancel_left, List.drop_drop, Nat.add_comm, List.append_assoc]

/-- Helper procedure: copies `s1[o1 .. o1 + l1)` followed by `s2[off2[t] .. off2[t+1])` into
`dst[pos ..)` and returns `pos + l1 + (off2[t+1] - off2[t])`. -/
wram_def gfCopyTwo (copySliceP : ℕ) (s1, o1, l1, off2, s2, t, dst, pos) {
  x := copySliceP(s1, o1, dst, pos, l1)
  pos := pos + l1
  lo2 := mem[off2 + t]
  l2 := mem[off2 + t + 1] - lo2
  x := copySliceP(s2, lo2, dst, pos, l2)
  pos := pos + l2
  return pos
}

/-- Specification of `gfCopyTwo`. -/
def gfCopyTwoSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (A1, o1, l1, off2L, A2, t, dstL, pos) args =>
    ⨆ (s1A : ℕ) (off2A : ℕ) (s2A : ℕ) (dstA : ℕ),
    ⌜args = [s1A, o1, l1, off2A, s2A, t, dstA, pos] ∧
      o1 + l1 ≤ A1.length ∧
      t + 1 < off2L.length ∧
      off2L.getD t 0 ≤ off2L.getD (t + 1) 0 ∧
      off2L.getD (t + 1) 0 ≤ A2.length ∧
      pos + l1 + (off2L.getD (t + 1) 0 - off2L.getD t 0) ≤ dstL.length ∧
      o1 + l1 < 2 ^ w ∧ off2L.getD (t + 1) 0 < 2 ^ w ∧ dstL.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list s1A A1 * Assn.list off2A off2L * Assn.list s2A A2 * Assn.list dstA dstL
  post := fun (A1, o1, l1, off2L, A2, t, dstL, pos) args r =>
    let lo2 := off2L.getD t 0
    let l2 := off2L.getD (t + 1) 0 - lo2
    let dst1 := dstL.take pos ++ ((A1.drop o1).take l1 ++ dstL.drop (pos + l1))
    let dst2 := dst1.take (pos + l1) ++ ((A2.drop lo2).take l2 ++ dst1.drop (pos + l1 + l2))
    ⨆ (s1A : ℕ) (off2A : ℕ) (s2A : ℕ) (dstA : ℕ),
    ⌜args = [s1A, o1, l1, off2A, s2A, t, dstA, pos] ∧ r = pos + l1 + l2⌝ *
      Assn.list s1A A1 * Assn.list off2A off2L * Assn.list s2A A2 * Assn.list dstA dst2

theorem gfCopyTwo_meets {w : ℕ} {p : Program} {f copySliceP : ℕ}
    (hp : p.procs[f]? = some (gfCopyTwo copySliceP))
    (hcopy : Meets w p copySliceP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((gfCopyTwoSpec w).withCost fun x _ =>
      21 * (x.2.2.1 + (x.2.2.2.1.getD (x.2.2.2.2.2.1 + 1) 0 - x.2.2.2.1.getD x.2.2.2.2.2.1 0)) + 80) := by
  sep_enter ⟨A1, o1, l1, off2L, A2, t, dstL, pos⟩ with ho1 ht hle hA2 hdst hA1w hA2w hdstW hw1
  have h0 : off2L[t]'(by wr_omega) = off2L.getD t 0 := (List.getD_eq_getElem off2L 0 (by wr_omega)).symm
  have h1 : off2L[t + 1]'ht = off2L.getD (t + 1) 0 := (List.getD_eq_getElem off2L 0 ht).symm
  wr_set lo2V := off2L.getD t 0
  wr_set l2V := off2L.getD (t + 1) 0 - lo2V
  sep_step from (A1, dstL, o1, pos, l1)
  obtain ⟨dst1, hdst1⟩ : ∃ b, dstL.take pos ++ ((A1.drop o1).take l1 ++ dstL.drop (pos + l1)) = b := ⟨_, rfl⟩
  sep_apply (congrArg (Assn.list dstA) hdst1)
  have hdst1_len : dst1.length = dstL.length := by
    rw [← hdst1]; simp only [List.length_append, List.length_take, List.length_drop]; wr_omega
  sep_step -- pos := pos + l1
  sep_step -- lo2 := mem[off2 + t]
  sep_step -- l2 := mem[off2 + t + 1] - lo2
  have hl2_r : l2 = l2V := by rw [h0, h1] at hl2; wr_omega
  subst hl2_r
  sep_step from (A2, dst1, off2L[t]'(by wr_omega), pos + l1, l2V)
  sep_step -- pos := pos + l2
  have hdst2_eq :
      dst1.take (pos + l1) ++ ((A2.drop (off2L[t]'(by wr_omega))).take l2V ++ dst1.drop (pos + l1 + l2V)) =
      let dst1' := dstL.take pos ++ ((A1.drop o1).take l1 ++ dstL.drop (pos + l1))
      dst1'.take (pos + l1) ++ ((A2.drop lo2V).take l2V ++ dst1'.drop (pos + l1 + l2V)) := by
    dsimp only; rw [← hdst1, h0]
  sep_apply (congrArg (Assn.list dstA) hdst2_eq)
  sep_step -- return pos

/-- Specification of `gfAssembleMatched`. -/
def gfAssembleMatchedSpec (w : ℕ) :
    Spec (Graph × MinorModel × ℕ × Finset ℕ × List ℕ × List Path × (ℕ → List ℕ) × (ℕ → List ℕ) ×
          List ℕ × List ℕ × List ℕ) where
  pre := fun (G, M, h, X, W, ps, vL, teL, vTail, teTail, om0) args =>
    ⨆ (brIdA : ℕ) (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ)
      (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ)
      (cTOffA : ℕ) (cTBufA : ℕ) (outMeta : ℕ)
      (matched0 : List ℕ) (slot0 : List ℕ) (names0 : List ℕ) (cVOff0 : List ℕ)
      (cVBuf0 : List ℕ) (cTOff0 : List ℕ) (cTBuf0 : List ℕ),
    ⌜args = [ps.length, W.length, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
             matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      W.Nodup ∧ (∀ bi ∈ W, bi < h) ∧
      (∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X) ∧
      Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
        (X : Set ℕ) (branchRepSet M W : Set ℕ) ps ∧
      (∀ t < W.length, (vL t).Nodup ∧ (vL t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset ∧
        IsBranchTree G (M.branch.getD (W.getD t 0) []).toFinset (teL t)) ∧
      ps.length ≤ W.length ∧
      matched0.length = W.length ∧ slot0.length = W.length ∧ names0.length = ps.length ∧
      cVOff0.length = W.length + 1 ∧ cVBuf0.length = G.n ∧
      cTOff0.length = W.length + 1 ∧ cTBuf0.length = G.n ∧
      om0.length = 2 ∧
      (0 :: ps.length :: ps.flatMap Path.encode).length < 2 ^ w ∧
      G.n < 2 ^ w ∧ W.length < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brIdA (brIdArray M W W.length G.n) *
      Assn.list vOffA (offsets W.length vL) *
      Assn.list vBufA (targets W.length vL ++ vTail) *
      Assn.list teOffA (offsets W.length teL) *
      Assn.list teBufA (targets W.length teL ++ teTail) *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Assn.list matchedA matched0 *
      Assn.list slotA slot0 *
      Assn.list namesA names0 *
      Assn.list cVOffA cVOff0 *
      Assn.list cVBufA cVBuf0 *
      Assn.list cTOffA cTOff0 *
      Assn.list cTBufA cTBuf0 *
      Assn.list outMeta om0
  post := fun (G, M, _h, _X, W, ps, vL, teL, vTail, teTail, _) args r =>
    ⨆ (brIdA : ℕ) (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (winFlow : ℕ)
      (matchedA : ℕ) (slotA : ℕ) (namesA : ℕ) (cVOffA : ℕ) (cVBufA : ℕ)
      (cTOffA : ℕ) (cTBufA : ℕ) (outMeta : ℕ)
      (matched1 : List ℕ) (slot1 : List ℕ) (cVLs : List (List ℕ)) (cTLs : List (List ℕ))
      (cVOffTail : List ℕ) (cVBufTail : List ℕ) (cTOffTail : List ℕ) (cTBufTail : List ℕ),
    ⌜args = [ps.length, W.length, brIdA, vOffA, vBufA, teOffA, teBufA, winFlow,
             matchedA, slotA, namesA, cVOffA, cVBufA, cTOffA, cTBufA, outMeta] ∧ r = 0 ∧
      matched1.length = W.length ∧ slot1.length = W.length ∧
      cVLs.length = ps.length ∧ cTLs.length = ps.length ∧
      cVOffTail.length = W.length + 1 - ps.length ∧
      cVBufTail.length = G.n - cVLs.flatten.length ∧
      cTOffTail.length = W.length + 1 - ps.length ∧
      cTBufTail.length = G.n - cTLs.flatten.length ∧
      cVLs.flatten.length ≤ G.n ∧ cTLs.flatten.length ≤ G.n ∧
      (∀ i < ps.length, slot1.getD i 0 < W.length ∧
        (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD (slot1.getD i 0) 0) []).headD 0 ∧
        cVLs.getD i [] = (ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot1.getD i 0) ∧
        cTLs.getD i [] = (ps.getD i ⟨[], []⟩).edges ++ teL (slot1.getD i 0)) ∧
      (slot1.take ps.length).Nodup ∧
      (∀ t < W.length, matched1.getD t 0 = 1 ↔ t ∈ slot1.take ps.length) ∧
      (∀ t < W.length, matched1.getD t 0 = 0 ↔ t ∉ slot1.take ps.length)⌝ *
      Assn.list brIdA (brIdArray M W W.length G.n) *
      Assn.list vOffA (offsets W.length vL) *
      Assn.list vBufA (targets W.length vL ++ vTail) *
      Assn.list teOffA (offsets W.length teL) *
      Assn.list teBufA (targets W.length teL ++ teTail) *
      Assn.list winFlow (0 :: ps.length :: ps.flatMap Path.encode) *
      Assn.list matchedA matched1 *
      Assn.list slotA slot1 *
      Assn.list namesA (ps.map Path.first) *
      Assn.list cVOffA (listOffsets cVLs ++ cVOffTail) *
      Assn.list cVBufA (cVLs.flatten ++ cVBufTail) *
      Assn.list cTOffA (listOffsets cTLs ++ cTOffTail) *
      Assn.list cTBufA (cTLs.flatten ++ cTBufTail) *
      Assn.list outMeta [cVLs.flatten.length, cTLs.flatten.length]

/-- Explicit linear step cost of `gfAssembleMatched`: `O(G.n + K + 1)`. -/
def gfAssembleMatchedCost (n K : ℕ) : ℕ :=
  120 * n + 400 * K + 200

/-- Helper: total vertex count of `(P.verts.dropLast ++ B_{t(P)})` over all `P ∈ ps` is `≤ G.n`. -/
lemma matched_total_verts_le {G : Graph} {h : ℕ} {M : MinorModel} {X : Finset ℕ}
    (_hG : G.IsValid) (hMod : M.IsModel (completeGraph h) G)
    {W : List ℕ} (hWnd : W.Nodup) (hWlt : ∀ bi ∈ W, bi < h)
    (hWdisjX : ∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X)
    {ps : List Path}
    (hps : Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) ps)
    {vL : ℕ → List ℕ}
    (hvL : ∀ t < W.length, (vL t).Nodup ∧ (vL t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset)
    {slot : List ℕ} {r : ℕ} (hr : r ≤ ps.length)
    (hslot : ∀ i < r, slot.getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD (slot.getD i 0) 0) []).headD 0) :
    ((List.range r).map fun i => ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot.getD i 0)).length).sum ≤ G.n ∧
    ∀ i < r, ∀ j < r, i ≠ j →
      Disjoint (((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot.getD i 0)).toFinset)
               (((ps.getD j ⟨[], []⟩).verts.dropLast ++ vL (slot.getD j 0)).toFinset) ∧
      slot.getD i 0 ≠ slot.getD j 0 := by
  have hWdisj : ∀ a < W.length, ∀ b < W.length, a ≠ b →
      Disjoint (M.branch.getD (W.getD a 0) []).toFinset (M.branch.getD (W.getD b 0) []).toFinset := by
    intro a ha b hb hne
    rw [List.getD_eq_getElem W 0 ha, List.getD_eq_getElem W 0 hb, Finset.disjoint_left]
    intro v h1 h2
    have hWne : W[a]'ha ≠ W[b]'hb := fun heq => hne ((List.Nodup.getElem_inj_iff hWnd).mp heq)
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 _ (hWlt _ (List.getElem_mem ha))
      _ (hWlt _ (List.getElem_mem hb)) hWne) (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hslot_inj : ∀ i < r, ∀ j < r, i ≠ j → slot.getD i 0 ≠ slot.getD j 0 := by
    intro i hi j hj hne heq
    have hi_lt : i < ps.length := by wr_omega
    have hj_lt : j < ps.length := by wr_omega
    have hPi := hps.1 _ (List.getElem_mem hi_lt)
    have hPj := hps.1 _ (List.getElem_mem hj_lt)
    have hlast_eq : (ps[i]'hi_lt).last = (ps[j]'hj_lt).last := by
      have h1 := (hslot i hi).2; have h2 := (hslot j hj).2
      rw [List.getD_eq_getElem ps _ hi_lt] at h1
      rw [List.getD_eq_getElem ps _ hj_lt] at h2
      rw [h1, h2, heq]
    exact hps.2 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ (fun h => hne (congrArg Fin.val h))
      (ps[i]'hi_lt).last (Flow.path_last_mem hPi.1.1) (hlast_eq ▸ Flow.path_last_mem hPj.1.1)
  have hdrop_notB : ∀ i < r, ∀ v ∈ (ps.getD i ⟨[], []⟩).verts.dropLast, ∀ t < W.length,
      v ∉ (M.branch.getD (W.getD t 0) []).toFinset := by
    intro i hi v hv t ht hvB
    have hi_lt : i < ps.length := by wr_omega
    have hPi := hps.1 _ (List.getElem_mem hi_lt)
    rw [List.getD_eq_getElem ps _ hi_lt] at hv
    -- Reuse `isBranchTree_of_path_append_branch`? Even simpler: any non-last vertex is not in `B_t`
    -- because contracting `W` maps all of `B_t` to `rep_t`, and `v` is not `rep_t` and not in `X`.
    have hv_mem : v ∈ (ps[i]'hi_lt).verts := List.mem_of_mem_dropLast hv
    have hv_nelast : v ≠ (ps[i]'hi_lt).last := by
      have hne := hPi.1.1; have hnd := hPi.1.2.1
      have hsplit := (List.dropLast_append_getLast hne).symm
      have hlast_eq : (ps[i]'hi_lt).last = (ps[i]'hi_lt).verts.getLast hne := by
        rw [Flow.path_last_eq_getElem hne, List.getLast_eq_getElem]
      rw [hlast_eq]; intro h; rw [hsplit] at hnd
      exact (List.nodup_append.mp hnd).2.2 v hv _ (List.mem_singleton_self _) h
    have hv_notZ : v ∉ branchRepSet M W := fun hZ => hv_nelast (hPi.2.2.2.2 v hv_mem hZ)
    have hWt_mem : W.getD t 0 ∈ W := by rw [List.getD_eq_getElem W 0 ht]; exact List.getElem_mem ht
    have hv_notX : v ∉ X := fun hX => Finset.disjoint_left.mp (hWdisjX _ hWt_mem) hvB hX
    have hv_nefirst : v ≠ (ps[i]'hi_lt).first := fun h => hv_notX (h ▸ hPi.2.1)
    obtain ⟨idx, hidx, hveq⟩ := List.getElem_of_mem hv_mem
    have hidx_pos : 0 < idx := by
      by_contra h0; have : idx = 0 := by wr_omega
      subst this; exact hv_nefirst (by rw [Flow.path_first_eq_getElem hPi.1.1, hveq])
    have he_lt : idx - 1 < (ps[i]'hi_lt).edges.length := by have := hPi.1.2.2.1; wr_omega
    obtain ⟨hm, _, hjoin⟩ := hPi.1.2.2.2.2 ⟨idx - 1, he_lt⟩
    have hmG : (ps[i]'hi_lt).edges[idx - 1]'he_lt < G.m := by
      simpa [contractOnBranches, redirectGraph, Graph.m] using hm
    have hedge_eq : (contractOnBranches G M W).edge ⟨(ps[i]'hi_lt).edges[idx - 1]'he_lt, hm⟩ =
        (branchContractMap M W (G.edge ⟨(ps[i]'hi_lt).edges[idx - 1]'he_lt, hmG⟩).1,
         branchContractMap M W (G.edge ⟨(ps[i]'hi_lt).edges[idx - 1]'he_lt, hmG⟩).2) := by
      simp [contractOnBranches, redirectGraph, Graph.edge]; exact ⟨rfl, rfl⟩
    change Joins ((contractOnBranches G M W).edge ⟨(ps[i]'hi_lt).edges[idx - 1]'he_lt, hm⟩)
      ((ps[i]'hi_lt).verts.getD (idx - 1) 0) ((ps[i]'hi_lt).verts.getD ((idx - 1) + 1) 0) at hjoin
    rw [hedge_eq, Nat.sub_add_cancel hidx_pos, List.getD_eq_getElem _ _ hidx, hveq] at hjoin
    have hφ_ne : ∀ u, branchContractMap M W u ≠ v := by
      intro u heq; unfold branchContractMap at heq
      cases hf : W.find? (fun j => decide (u ∈ M.branch.getD j [])) with
      | none =>
        rw [hf] at heq; subst heq
        exact absurd (decide_eq_true (List.mem_toFinset.mp hvB)) (List.find?_eq_none.mp hf _ hWt_mem)
      | some j =>
        rw [hf] at heq
        exact hv_notZ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨j, List.mem_of_find?_eq_some hf, heq⟩))
    rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hφ_ne _ h2
    · exact hφ_ne _ h1
  have hdisj : ∀ i < r, ∀ j < r, i ≠ j →
      Disjoint (((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot.getD i 0)).toFinset)
               (((ps.getD j ⟨[], []⟩).verts.dropLast ++ vL (slot.getD j 0)).toFinset) ∧
      slot.getD i 0 ≠ slot.getD j 0 := by
    intro i hi j hj hne
    have hsi := hslot_inj i hi j hj hne
    refine ⟨?_, hsi⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hv1 hv2
    rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
    · have hi_lt : i < ps.length := by wr_omega
      have hj_lt : j < ps.length := by wr_omega
      rw [List.getD_eq_getElem ps _ hi_lt] at h1
      rw [List.getD_eq_getElem ps _ hj_lt] at h2
      exact hps.2 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ (fun h => hne (congrArg Fin.val h)) v
        (List.mem_of_mem_dropLast h1) (List.mem_of_mem_dropLast h2)
    · have hvB : v ∈ (M.branch.getD (W.getD (slot.getD j 0) 0) []).toFinset := by
        rw [← (hvL _ (hslot j hj).1).2]; exact List.mem_toFinset.mpr h2
      exact hdrop_notB i hi v h1 _ (hslot j hj).1 hvB
    · have hvB : v ∈ (M.branch.getD (W.getD (slot.getD i 0) 0) []).toFinset := by
        rw [← (hvL _ (hslot i hi).1).2]; exact List.mem_toFinset.mpr h1
      exact hdrop_notB j hj v h2 _ (hslot i hi).1 hvB
    · have h1' : v ∈ (M.branch.getD (W.getD (slot.getD i 0) 0) []).toFinset := by
        rw [← (hvL _ (hslot i hi).1).2]; exact List.mem_toFinset.mpr h1
      have h2' : v ∈ (M.branch.getD (W.getD (slot.getD j 0) 0) []).toFinset := by
        rw [← (hvL _ (hslot j hj).1).2]; exact List.mem_toFinset.mpr h2
      exact Finset.disjoint_left.mp (hWdisj _ (hslot i hi).1 _ (hslot j hj).1 hsi) h1' h2'
  refine ⟨?_, hdisj⟩
  -- Every branch `i < r` is nodup and a subset of `Finset.range G.n`, and pairwise disjoint!
  have hnd_i : ∀ i < r, ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot.getD i 0)).Nodup := by
    intro i hi
    have hi_lt : i < ps.length := by wr_omega
    have hPi := hps.1 _ (List.getElem_mem hi_lt)
    rw [List.nodup_append]
    refine ⟨by rw [List.getD_eq_getElem ps _ hi_lt, List.dropLast_eq_take]; exact hPi.1.2.1.take,
      (hvL _ (hslot i hi).1).1, fun a ha b hb heq => ?_⟩
    subst heq
    have hvB : a ∈ (M.branch.getD (W.getD (slot.getD i 0) 0) []).toFinset := by
      rw [← (hvL _ (hslot i hi).1).2]; exact List.mem_toFinset.mpr hb
    exact hdrop_notB i hi a ha _ (hslot i hi).1 hvB
  have hsub_i : ∀ i < r, ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot.getD i 0)).toFinset ⊆
      Finset.range G.n := by
    intro i hi v hv
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset] at hv
    rcases hv with h1 | h1
    · have hi_lt : i < ps.length := by wr_omega
      rw [List.getD_eq_getElem ps _ hi_lt] at h1
      exact (hps.1 _ (List.getElem_mem hi_lt)).1.2.2.2.1 v (List.mem_of_mem_dropLast h1)
    · have hvB : v ∈ (M.branch.getD (W.getD (slot.getD i 0) 0) []).toFinset := by
        rw [← (hvL _ (hslot i hi).1).2]; exact List.mem_toFinset.mpr h1
      have ht := (hslot i hi).1
      rw [List.getD_eq_getElem W 0 ht] at hvB
      exact Finset.mem_range.mpr (hMod.2.2.1 _ (hWlt _ (List.getElem_mem ht)) v (List.mem_toFinset.mp hvB))
  have hgo : ∀ m ≤ r,
      ((List.range m).map fun i => ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot.getD i 0)).length).sum =
        ((List.range m).toFinset.biUnion fun i =>
          ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slot.getD i 0)).toFinset).card := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.sum_append, ih (by wr_omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.union_comm,
        Finset.union_biUnion, Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty,
        Finset.card_union_of_disjoint]
      · rw [List.toFinset_card_of_nodup (hnd_i m (by wr_omega)), Nat.add_comm]
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, hvj⟩
        have hjm : j < m := List.mem_range.mp (List.mem_toFinset.mp hj)
        exact Finset.disjoint_left.mp (hdisj m (by wr_omega) j (by wr_omega) (by wr_omega)).1 hv1 hvj
  rw [hgo r (le_refl r)]
  calc _ ≤ (Finset.range G.n).card := Finset.card_le_card (Finset.biUnion_subset.mpr fun i hi =>
        hsub_i i (List.mem_range.mp (List.mem_toFinset.mp hi)))
    _ = G.n := Finset.card_range G.n

def assmMatchInv (G : Graph) (M : MinorModel) (W : List ℕ) (ps : List Path)
    (vL teL : ℕ → List ℕ) (names0 cVOff0 cVBuf0 cTOff0 cTBuf0 : List ℕ) (r : ℕ)
    (matchedArr slotArr namesArr cVOffArr cVBufArr cTOffArr cTBufArr : List ℕ)
    (fOff cvPos ctPos : ℕ) : Prop :=
  ∃ (cVLs cTLs : List (List ℕ)),
    r ≤ ps.length ∧
    matchedArr.length = W.length ∧ slotArr.length = W.length ∧ namesArr.length = ps.length ∧
    cVLs.length = r ∧ cTLs.length = r ∧
    fOff = pathEncOff ps r ∧ cvPos = cVLs.flatten.length ∧ ctPos = cTLs.flatten.length ∧
    namesArr = (ps.take r).map Path.first ++ names0.drop r ∧
    cVOffArr = listOffsets cVLs ++ cVOff0.drop r ∧
    cVBufArr = cVLs.flatten ++ cVBuf0.drop cVLs.flatten.length ∧
    cTOffArr = listOffsets cTLs ++ cTOff0.drop r ∧
    cTBufArr = cTLs.flatten ++ cTBuf0.drop cTLs.flatten.length ∧
    cVLs.flatten.length ≤ G.n ∧ cTLs.flatten.length ≤ cVLs.flatten.length ∧
    (∀ i < r, slotArr.getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD (slotArr.getD i 0) 0) []).headD 0 ∧
      cVLs.getD i [] = (ps.getD i ⟨[], []⟩).verts.dropLast ++ vL (slotArr.getD i 0) ∧
      cTLs.getD i [] = (ps.getD i ⟨[], []⟩).edges ++ teL (slotArr.getD i 0)) ∧
    (slotArr.take r).Nodup ∧
    (∀ t < W.length, matchedArr.getD t 0 = 1 ↔ t ∈ slotArr.take r) ∧
    (∀ t < W.length, matchedArr.getD t 0 = 0 ↔ t ∉ slotArr.take r)

lemma assmMatchInv_step {G : Graph} {M : MinorModel} {h : ℕ} {X : Finset ℕ}
    {W : List ℕ} {ps : List Path} {vL teL : ℕ → List ℕ}
    {vTail teTail names0 cVOff0 cVBuf0 cTOff0 cTBuf0 : List ℕ}
    {r tr fOff cvPos ctPos : ℕ}
    {matchedArr slotArr namesArr cVOffArr cVBufArr cTOffArr cTBufArr cVBuf2 cTBuf2 : List ℕ}
    (hG : G.IsValid) (hMod : M.IsModel (completeGraph h) G) (hWnd : W.Nodup)
    (hWlt : ∀ bi ∈ W, bi < h)
    (hWdisjX : ∀ bi ∈ W, Disjoint (M.branch.getD bi []).toFinset X)
    (hps : Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) ps)
    (hvL_spec : ∀ t < W.length, (vL t).Nodup ∧ (vL t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset ∧
      IsBranchTree G (M.branch.getD (W.getD t 0) []).toFinset (teL t))
    (hk_le : ps.length ≤ W.length) (hnames0 : names0.length = ps.length)
    (hcVOff0 : cVOff0.length = W.length + 1) (hcVBuf0 : cVBuf0.length = G.n)
    (hcTOff0 : cTOff0.length = W.length + 1) (hcTBuf0 : cTBuf0.length = G.n)
    (hhi : r < ps.length) (htr_lt : tr < W.length)
    (htr_last : (ps[r]'hhi).last = (M.branch.getD (W.getD tr 0) []).headD 0)
    (hinv : assmMatchInv G M W ps vL teL names0 cVOff0 cVBuf0 cTOff0 cTBuf0 r
      matchedArr slotArr namesArr cVOffArr cVBufArr cTOffArr cTBufArr fOff cvPos ctPos)
    (hfirst_idx : fOff + 1 < (0 :: ps.length :: ps.flatMap Path.encode).length)
    (hcVBuf2_eq :
      let winOut := 0 :: ps.length :: ps.flatMap Path.encode
      let Pr := ps[r]'hhi
      let lo2 := (offsets W.length vL).getD tr 0
      let l2 := (offsets W.length vL).getD (tr + 1) 0 - lo2
      let dst1 := cVBufArr.take cvPos ++ ((winOut.drop (fOff + 1)).take (Pr.verts.length - 1) ++ cVBufArr.drop (cvPos + (Pr.verts.length - 1)))
      dst1.take (cvPos + (Pr.verts.length - 1)) ++ (((targets W.length vL ++ vTail).drop lo2).take l2 ++ dst1.drop (cvPos + (Pr.verts.length - 1) + l2)) = cVBuf2)
    (hcTBuf2_eq :
      let winOut := 0 :: ps.length :: ps.flatMap Path.encode
      let Pr := ps[r]'hhi
      let lo2 := (offsets W.length teL).getD tr 0
      let l2 := (offsets W.length teL).getD (tr + 1) 0 - lo2
      let dst1 := cTBufArr.take ctPos ++ ((winOut.drop (fOff + 1 + Pr.verts.length + 1)).take Pr.edges.length ++ cTBufArr.drop (ctPos + Pr.edges.length))
      dst1.take (ctPos + Pr.edges.length) ++ (((targets W.length teL ++ teTail).drop lo2).take l2 ++ dst1.drop (ctPos + Pr.edges.length + l2)) = cTBuf2) :
    let winOut := 0 :: ps.length :: ps.flatMap Path.encode
    let Pr := ps[r]'hhi
    assmMatchInv G M W ps vL teL names0 cVOff0 cVBuf0 cTOff0 cTBuf0 (r + 1)
      (matchedArr.set tr 1) (slotArr.set r tr) (namesArr.set r (winOut[fOff + 1]'hfirst_idx))
      (cVOffArr.set r cvPos) cVBuf2 (cTOffArr.set r ctPos) cTBuf2
      (fOff + 1 + Pr.verts.length + 1 + Pr.edges.length)
      (cvPos + (Pr.verts.length - 1) + (vL tr).length)
      (ctPos + Pr.edges.length + (teL tr).length) := by
  dsimp only at hcVBuf2_eq hcTBuf2_eq ⊢
  rcases hinv with ⟨cVLs, cTLs, _, hmatched_len, hslot_len, hnames_len, hcVLs_len, hcTLs_len,
    hfOff_eq, hcvPos_eq, hctPos_eq, hnames_eq, hcVOff_eq, hcVBuf_eq, hcTOff_eq, hcTBuf_eq,
    hcv_le, hct_le, hdone, hslot_nd, hmatched_1, hmatched_0⟩
  wr_set winOut := 0 :: ps.length :: ps.flatMap Path.encode
  wr_set Pr := ps[r]'hhi
  have hPr : Flow.IsABPath (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
      (X : Set ℕ) (branchRepSet M W : Set ℕ) Pr := hps.1 Pr (List.getElem_mem hhi)
  have hPr_ne : Pr.verts ≠ [] := hPr.1.1
  have hPr_lv_pos : 1 ≤ Pr.verts.length := List.length_pos_of_ne_nil hPr_ne
  have hPr_le_eq : Pr.edges.length + 1 = Pr.verts.length := hPr.1.2.2.1
  have hvBuf_len := length_targets W.length vL
  have hteBuf_len := length_targets W.length teL
  have hv_sm := start_mono vL (show tr + 1 ≤ W.length by wr_omega)
  have hv_ss := start_succ vL tr
  have hte_sm := start_mono teL (show tr + 1 ≤ W.length by wr_omega)
  have hte_ss := start_succ teL tr
  have hvOff_g0 : (offsets W.length vL).getD tr 0 = start vL tr := offsets_getD vL (by wr_omega)
  have hvOff_g1 : (offsets W.length vL).getD (tr + 1) 0 = start vL tr + (vL tr).length := by
    rw [offsets_getD vL (by wr_omega), start_succ]
  have hteOff_g0 : (offsets W.length teL).getD tr 0 = start teL tr := offsets_getD teL (by wr_omega)
  have hteOff_g1 : (offsets W.length teL).getD (tr + 1) 0 = start teL tr + (teL tr).length := by
    rw [offsets_getD teL (by wr_omega), start_succ]
  have hfOff_succ : pathEncOff ps (r + 1) = pathEncOff ps r + Pr.verts.length + 1 + Pr.edges.length + 1 :=
    pathEncOff_succ hhi
  have hfirst_eq : winOut[fOff + 1]'hfirst_idx = Pr.first := by
    subst hfOff_eq; exact winOut_getElem_first hhi hPr_ne hfirst_idx
  have hslot_next_spec : ∀ i < r + 1, (slotArr.set r tr).getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD ((slotArr.set r tr).getD i 0) 0) []).headD 0 := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_ne (by wr_omega),
        ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact ⟨(hdone i hlt).1, (hdone i hlt).2.1⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_self,
        List.getD_eq_getElem ps _ hhi]
      exact ⟨htr_lt, htr_last⟩
  have htot := matched_total_verts_le hG hMod hWnd hWlt hWdisjX hps
    (fun t ht => ⟨(hvL_spec t ht).1, (hvL_spec t ht).2.1⟩) (show r + 1 ≤ ps.length by wr_omega) hslot_next_spec
  have hsum_eq_cv :
      ((List.range (r + 1)).map fun i => ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL ((slotArr.set r tr).getD i 0)).length).sum =
        cvPos + (Pr.verts.length - 1) + (vL tr).length := by
    have hpre : ((List.range r).map fun i =>
        ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL ((slotArr.set r tr).getD i 0)).length).sum =
        cVLs.flatten.length := by
      have h1 : ∀ m ≤ r, ((List.range m).map fun i =>
          ((ps.getD i ⟨[], []⟩).verts.dropLast ++ vL ((slotArr.set r tr).getD i 0)).length).sum =
          (cVLs.take m).flatten.length := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          rw [List.range_succ, List.map_append, List.sum_append, ihm (by wr_omega),
            List.take_succ_eq_append_getElem (by wr_omega), List.flatten_append, List.flatten_singleton,
            List.length_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hset_m : (slotArr.set r tr).getD m 0 = slotArr.getD m 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_ne (by wr_omega),
              ← List.getD_eq_getElem _ 0 (by wr_omega)]
          rw [hset_m, ← List.getD_eq_getElem cVLs [] (by wr_omega), (hdone m (by wr_omega)).2.2.1]
      have h2 := h1 r (le_refl r)
      rw [List.take_of_length_le (by wr_omega)] at h2; exact h2
    rw [List.range_succ, List.map_append, List.sum_append, hpre]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [List.getD_eq_getElem (slotArr.set r tr) 0 (by simp only [List.length_set, hslot_len]; wr_omega),
      List.getElem_set_self, List.getD_eq_getElem ps _ hhi, List.length_append, List.length_dropLast,
      hcvPos_eq, Nat.add_assoc]
  have hcv_next_le : cvPos + (Pr.verts.length - 1) + (vL tr).length ≤ G.n := by have := htot.1; wr_omega
  have hte_len_le : (teL tr).length < (vL tr).length := by
    have htree := (hvL_spec tr htr_lt).2.2
    have hnd := (hvL_spec tr htr_lt).1
    have hcard := htree.2.2.2.1
    rw [← (hvL_spec tr htr_lt).2.1, List.toFinset_card_of_nodup hnd] at hcard; wr_omega
  have hslice_v1 : (winOut.drop (fOff + 1)).take (Pr.verts.length - 1) = Pr.verts.dropLast := by
    subst hfOff_eq; exact winOut_slice_dropLast hhi
  have hslice_v2 : ((targets W.length vL ++ vTail).drop (start vL tr)).take (vL tr).length = vL tr := by
    rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by
      rw [List.length_drop, hvBuf_len]; wr_omega)]
    exact List.ext_getElem (by rw [List.length_take, List.length_drop, hvBuf_len]; wr_omega) fun j hj1 hj2 => by
      rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
        targets_getD htr_lt hj2, List.getD_eq_getElem _ _ hj2]
  have hslice_e1 : (winOut.drop (fOff + 1 + Pr.verts.length + 1)).take Pr.edges.length = Pr.edges := by
    subst hfOff_eq; exact winOut_slice_edges hhi
  have hslice_e2 : ((targets W.length teL ++ teTail).drop (start teL tr)).take (teL tr).length = teL tr := by
    rw [List.drop_append_of_le_length (by wr_omega), List.take_append_of_le_length (by
      rw [List.length_drop, hteBuf_len]; wr_omega)]
    exact List.ext_getElem (by rw [List.length_take, List.length_drop, hteBuf_len]; wr_omega) fun j hj1 hj2 => by
      rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0,
        targets_getD htr_lt hj2, List.getD_eq_getElem _ _ hj2]
  wr_set newV := Pr.verts.dropLast ++ vL tr
  wr_set newT := Pr.edges ++ teL tr
  have hcVBuf1_val :
      cVBufArr.take cvPos ++ ((winOut.drop (fOff + 1)).take (Pr.verts.length - 1) ++
        cVBufArr.drop (cvPos + (Pr.verts.length - 1))) =
      (cVLs.flatten ++ Pr.verts.dropLast) ++ cVBuf0.drop (cVLs.flatten.length + (Pr.verts.length - 1)) := by
    rw [hslice_v1, hcVBuf_eq, hcvPos_eq]
    have h1 := copySlice_append_drop (A := winOut) (base := cVBuf0) (pref := cVLs.flatten)
      (i := fOff + 1) (m := Pr.verts.length - 1) (by wr_omega)
    rw [hslice_v1] at h1; exact h1
  have hcVBuf2_val : cVBuf2 = (cVLs ++ [newV]).flatten ++ cVBuf0.drop (cVLs ++ [newV]).flatten.length := by
    rw [← hcVBuf2_eq]
    rw [hvOff_g0, hvOff_g1, Nat.add_sub_cancel_left, hcVBuf1_val, hslice_v2]
    have hlen1 : (cVLs.flatten ++ Pr.verts.dropLast).length = cvPos + (Pr.verts.length - 1) := by
      simp [hcvPos_eq]
    have hlen1' : cVLs.flatten.length + (Pr.verts.length - 1) = (cVLs.flatten ++ Pr.verts.dropLast).length := by simp
    rw [← hlen1, hlen1']
    have h2 := copySlice_append_drop (A := targets W.length vL ++ vTail) (base := cVBuf0)
      (pref := cVLs.flatten ++ Pr.verts.dropLast) (i := start vL tr) (m := (vL tr).length) (by wr_omega)
    rw [hslice_v2] at h2; rw [h2]; simp [newV, hlen1, hcvPos_eq, Nat.add_assoc]
  have hcTBuf1_val :
      cTBufArr.take ctPos ++ ((winOut.drop (fOff + 1 + Pr.verts.length + 1)).take Pr.edges.length ++
        cTBufArr.drop (ctPos + Pr.edges.length)) =
      (cTLs.flatten ++ Pr.edges) ++ cTBuf0.drop (cTLs.flatten.length + Pr.edges.length) := by
    rw [hslice_e1, hcTBuf_eq, hctPos_eq]
    have h1 := copySlice_append_drop (A := winOut) (base := cTBuf0) (pref := cTLs.flatten)
      (i := fOff + 1 + Pr.verts.length + 1) (m := Pr.edges.length) (by wr_omega)
    rw [hslice_e1] at h1; exact h1
  have hcTBuf2_val : cTBuf2 = (cTLs ++ [newT]).flatten ++ cTBuf0.drop (cTLs ++ [newT]).flatten.length := by
    rw [← hcTBuf2_eq]
    rw [hteOff_g0, hteOff_g1, Nat.add_sub_cancel_left, hcTBuf1_val, hslice_e2]
    have hlen1 : (cTLs.flatten ++ Pr.edges).length = ctPos + Pr.edges.length := by simp [hctPos_eq]
    have hlen1' : cTLs.flatten.length + Pr.edges.length = (cTLs.flatten ++ Pr.edges).length := by simp
    rw [← hlen1, hlen1']
    have h2 := copySlice_append_drop (A := targets W.length teL ++ teTail) (base := cTBuf0)
      (pref := cTLs.flatten ++ Pr.edges) (i := start teL tr) (m := (teL tr).length) (by wr_omega)
    rw [hslice_e2] at h2; rw [h2]; simp [newT, hlen1, hctPos_eq, Nat.add_assoc]
  have hcVOff_next : cVOffArr.set r cvPos = listOffsets (cVLs ++ [newV]) ++ cVOff0.drop (r + 1) := by
    have hdrop : cVOff0.drop r = cVOff0[r]'(by wr_omega) :: cVOff0.drop (r + 1) := List.drop_eq_getElem_cons (by wr_omega)
    rw [hcVOff_eq, hdrop, List.set_append, length_listOffsets, hcVLs_len, hcvPos_eq, listOffsets_append_singleton]
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]
  have hcTOff_next : cTOffArr.set r ctPos = listOffsets (cTLs ++ [newT]) ++ cTOff0.drop (r + 1) := by
    have hdrop : cTOff0.drop r = cTOff0[r]'(by wr_omega) :: cTOff0.drop (r + 1) := List.drop_eq_getElem_cons (by wr_omega)
    rw [hcTOff_eq, hdrop, List.set_append, length_listOffsets, hcTLs_len, hctPos_eq, listOffsets_append_singleton]
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]
  have hnames_next : namesArr.set r (winOut[fOff + 1]'hfirst_idx) =
      (ps.take (r + 1)).map Path.first ++ names0.drop (r + 1) := by
    have hdrop : names0.drop r = names0[r]'(by wr_omega) :: names0.drop (r + 1) := List.drop_eq_getElem_cons (by wr_omega)
    rw [hnames_eq, hdrop, List.set_append, List.length_map, List.length_take_of_le (by wr_omega),
      hfirst_eq, List.take_succ_eq_append_getElem hhi, List.map_append]
    simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append, List.map_singleton]; rfl
  have hslot_take_next : (slotArr.set r tr).take (r + 1) = slotArr.take r ++ [tr] := by
    rw [List.take_succ_eq_append_getElem (by simp [hslot_len]; wr_omega), List.getElem_set_self, List.take_set_of_le (le_refl r)]
  have htr_not_prev : tr ∉ slotArr.take r := by
    intro hmem
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    have hj_r : j < r := by rw [List.length_take_of_le (by wr_omega)] at hj; exact hj
    rw [List.getElem_take] at hjeq
    have hneq := (htot.2 j (by wr_omega) r (by wr_omega) (by wr_omega)).2
    rw [List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_ne (by wr_omega),
      List.getD_eq_getElem _ _ (by simp [hslot_len]; wr_omega), List.getElem_set_self] at hneq
    exact hneq hjeq
  have hdone_next : ∀ i < r + 1, (slotArr.set r tr).getD i 0 < W.length ∧
      (ps.getD i ⟨[], []⟩).last = (M.branch.getD (W.getD ((slotArr.set r tr).getD i 0) 0) []).headD 0 ∧
      (cVLs ++ [newV]).getD i [] = (ps.getD i ⟨[], []⟩).verts.dropLast ++ vL ((slotArr.set r tr).getD i 0) ∧
      (cTLs ++ [newT]).getD i [] = (ps.getD i ⟨[], []⟩).edges ++ teL ((slotArr.set r tr).getD i 0) := by
    intro i hi
    refine ⟨(hslot_next_spec i hi).1, (hslot_next_spec i hi).2, ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [List.getD_eq_getElem (cVLs ++ [newV]) [] (by simp [hcVLs_len]; wr_omega), List.getElem_append_left (by wr_omega),
          ← List.getD_eq_getElem cVLs [] (by wr_omega),
          List.getD_eq_getElem (slotArr.set r tr) 0 (by simp [hslot_len]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem slotArr 0 (by wr_omega)]
        exact (hdone i hlt).2.2.1
      · rw [List.getD_eq_getElem (cVLs ++ [newV]) [] (by simp [hcVLs_len]), List.getElem_append_right (by wr_omega)]
        simp only [hcVLs_len, Nat.sub_self, List.getElem_singleton]
        rw [List.getD_eq_getElem (slotArr.set i tr) 0 (by simp [hslot_len]; wr_omega), List.getElem_set_self,
          List.getD_eq_getElem ps _ hhi]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · rw [List.getD_eq_getElem (cTLs ++ [newT]) [] (by simp [hcTLs_len]; wr_omega), List.getElem_append_left (by wr_omega),
          ← List.getD_eq_getElem cTLs [] (by wr_omega),
          List.getD_eq_getElem (slotArr.set r tr) 0 (by simp [hslot_len]; wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem slotArr 0 (by wr_omega)]
        exact (hdone i hlt).2.2.2
      · rw [List.getD_eq_getElem (cTLs ++ [newT]) [] (by simp [hcTLs_len]), List.getElem_append_right (by wr_omega)]
        simp only [hcTLs_len, Nat.sub_self, List.getElem_singleton]
        rw [List.getD_eq_getElem (slotArr.set i tr) 0 (by simp [hslot_len]; wr_omega), List.getElem_set_self,
          List.getD_eq_getElem ps _ hhi]
  refine ⟨cVLs ++ [newV], cTLs ++ [newT], by wr_omega, by simp [hmatched_len], by simp [hslot_len],
    by simp [hnames_len], by simp [hcVLs_len], by simp [hcTLs_len], by wr_omega,
    by rw [List.flatten_append, List.flatten_singleton, List.length_append, hcvPos_eq,
      show newV.length = (Pr.verts.length - 1) + (vL tr).length by simp [newV]]; wr_omega,
    by rw [List.flatten_append, List.flatten_singleton, List.length_append, hctPos_eq,
      show newT.length = Pr.edges.length + (teL tr).length by simp [newT]]; wr_omega,
    hnames_next, hcVOff_next, hcVBuf2_val, hcTOff_next, hcTBuf2_val,
    by rw [List.flatten_append, List.flatten_singleton, List.length_append,
      show newV.length = (Pr.verts.length - 1) + (vL tr).length by simp [newV]]; wr_omega,
    by simp only [List.flatten_append, List.flatten_singleton, List.length_append,
      show newV.length = (Pr.verts.length - 1) + (vL tr).length by simp [newV],
      show newT.length = Pr.edges.length + (teL tr).length by simp [newT]]; wr_omega,
    hdone_next,
    by rw [hslot_take_next, List.nodup_append]; exact ⟨hslot_nd, List.nodup_singleton _, fun a ha b hb heq => htr_not_prev (by simp at hb; exact hb ▸ heq ▸ ha)⟩,
    ?_, ?_⟩
  · intro t ht
    rw [hslot_take_next, List.mem_append, List.mem_singleton]
    by_cases hteq : t = tr
    · subst hteq; rw [List.getD_eq_getElem (matchedArr.set t 1) 0 (by simp [hmatched_len, ht]), List.getElem_set_self]; simp
    · rw [List.getD_eq_getElem (matchedArr.set tr 1) 0 (by simp [hmatched_len, ht]), List.getElem_set_ne (Ne.symm hteq),
        ← List.getD_eq_getElem matchedArr 0 (by wr_omega), hmatched_1 t ht]; simp [hteq]
  · intro t ht
    rw [hslot_take_next, List.mem_append, List.mem_singleton, not_or]
    by_cases hteq : t = tr
    · subst hteq; rw [List.getD_eq_getElem (matchedArr.set t 1) 0 (by simp [hmatched_len, ht]), List.getElem_set_self]; simp
    · rw [List.getD_eq_getElem (matchedArr.set tr 1) 0 (by simp [hmatched_len, ht]), List.getElem_set_ne (Ne.symm hteq),
        ← List.getD_eq_getElem matchedArr 0 (by wr_omega), hmatched_0 t ht]; simp [hteq]



end

end MinorDecomp
