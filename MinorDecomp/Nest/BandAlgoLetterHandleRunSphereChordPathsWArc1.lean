/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoGlueChordsArc
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Stage (d), Item 1f-a: Fast Avoiding Cycle Arc (`lhRunSphChordPathsWArc1`)

2-callee helper (`lcCopyModFwd`, `lcCopyModBwd`) computing `lcCycleArcAvoiding C u v av`
on a nodup cycle `C` in `160 * |C.verts| + 800` steps when the indices `iu, iv` of `u, v` and
the six indices `avIdx` of `av` on `C.verts` are already known. Because `C.verts.Nodup`,
avoidance on the forward arc is tested in `O(1)` by six modular distance comparisons, and only
the winning arc (forward or backward) is copied.
-/

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram

@[expose] public section

/-- Input index for `lhRunSphChordPathsWArc1`. -/
structure LhRunSphChordPathsWArc1Input where
  C : Cycle
  iu : ℕ
  iv : ℕ
  avIdx : List ℕ

/-- Fast cost bound for `lhRunSphChordPathsWArc1`: `160 * |C.verts| + 800`. -/
def lhRunSphChordPathsWArc1Cost (L : ℕ) : ℕ :=
  160 * L + 800

/-- Precondition bundle for `lhRunSphChordPathsWArc1`. -/
structure LhRunSphChordPathsWArc1Valid (w : ℕ) (x : LhRunSphChordPathsWArc1Input)
    (pCV pCE pAvIdx pOutV pOutE : ℕ) : Prop where
  hNodup : x.C.verts.Nodup
  hEL : x.C.edges.length = x.C.verts.length
  hPos : 0 < x.C.verts.length
  hiu : x.iu < x.C.verts.length
  hiv : x.iv < x.C.verts.length
  hAv6 : x.avIdx.length = 6
  hAvLt : ∀ k ∈ x.avIdx, k < x.C.verts.length
  hpCV : pCV + x.C.verts.length < 2 ^ w
  hpCE : pCE + x.C.verts.length < 2 ^ w
  hpAvIdx : pAvIdx + 6 < 2 ^ w
  hpOutV : pOutV + x.C.verts.length + 1 < 2 ^ w
  hpOutE : pOutE + x.C.verts.length < 2 ^ w
  hw2L : 2 * x.C.verts.length + 2 < 2 ^ w
  hw6 : 6 < 2 ^ w

/-- Extract `lcCycleArcAvoiding C (C.verts[iu]) (C.verts[iv]) (avIdx.map (C.verts.getD · 0))`
into `(pOutV, pOutE)` in `160 * L + 800` steps. -/
wram_def lhRunSphChordPathsWArc1 (copyFwd copyBwd : ℕ)
    (pCV, pCE, L, iu, iv, pAvIdx, pOutV, pOutE) {
  if iv < iu {
    fwd := iv + L - iu
  } else {
    fwd := iv - iu
  }
  bad := 0
  for t in 0 .. 6 {
    k := mem[pAvIdx + t]
    if k < iu {
      dk := k + L - iu
    } else {
      dk := k - iu
    }
    if dk < fwd + 1 {
      bad := 1
    }
  }
  if bad == 0 {
    r0 := copyFwd(pCV, L, iu, fwd + 1, pOutV)
    r1 := copyFwd(pCE, L, iu, fwd, pOutE)
    return fwd
  } else {
    bwd := L - fwd
    r2 := copyBwd(pCV, L, iu, bwd + 1, pOutV)
    if iu == 0 {
      r3 := copyBwd(pCE, L, L - 1, bwd, pOutE)
      return bwd
    } else {
      r3 := copyBwd(pCE, L, iu - 1, bwd, pOutE)
      return bwd
    }
  }
}

/-- Specification of `lhRunSphChordPathsWArc1`. -/
def lhRunSphChordPathsWArc1Spec (w : ℕ) : Spec LhRunSphChordPathsWArc1Input where
  pre := fun x args =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pAvIdx : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let L := x.C.verts.length
      ⌜args = [pCV, pCE, L, x.iu, x.iv, pAvIdx, pOutV, pOutE] ∧
        LhRunSphChordPathsWArc1Valid w x pCV pCE pAvIdx pOutV pOutE⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges * Assn.list pAvIdx x.avIdx *
      Assn.free pOutV (L + 1) * Assn.free pOutE L
  post := fun x args ret =>
    ⨆ (pCV : ℕ) (pCE : ℕ) (pAvIdx : ℕ) (pOutV : ℕ) (pOutE : ℕ),
      let L := x.C.verts.length
      let u := x.C.verts.getD x.iu 0
      let v := x.C.verts.getD x.iv 0
      let av := x.avIdx.map fun k => x.C.verts.getD k 0
      let arc := lcCycleArcAvoiding x.C u v av
      ⌜args = [pCV, pCE, L, x.iu, x.iv, pAvIdx, pOutV, pOutE] ∧
        ret = arc.edges.length ∧ arc.edges.length + 1 = arc.verts.length ∧
        arc.edges.length ≤ L⌝ *
      Assn.list pCV x.C.verts * Assn.list pCE x.C.edges * Assn.list pAvIdx x.avIdx *
      Assn.list pOutV arc.verts * Assn.block (pOutV + arc.verts.length) (L + 1 - arc.verts.length) *
      Assn.list pOutE arc.edges * Assn.block (pOutE + arc.edges.length) (L - arc.edges.length)

end

private lemma list_pad_block_a1 (p : ℕ) (xs rest : List ℕ) :
    Assn.list p (xs ++ rest) ≤ Assn.list p xs * Assn.block (p + xs.length) rest.length := by
  rw [Assn.list_append]
  exact mul_le_mul_right (Assn.list_le_block rfl) _

private lemma idxOf_getD_nodup_a1 (vs : List ℕ) (hnd : vs.Nodup) {i : ℕ} (hi : i < vs.length) :
    vs.idxOf (vs.getD i 0) = i := by
  rw [List.getD_eq_getElem vs 0 hi]
  exact hnd.idxOf_getElem i hi

private lemma mod_dist_eq_a1 {L iu k : ℕ} (hiu : iu < L) (hk : k < L) :
    (iu + (if k < iu then k + L - iu else k - iu)) % L = k := by
  split_ifs with h
  · have : iu + (k + L - iu) = k + L := by wr_omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have : iu + (k - iu) = k := by wr_omega
    rw [this, Nat.mod_eq_of_lt hk]

private lemma mod_add_inj_a1 {L iu d1 d2 : ℕ} (hiu : iu < L) (hd1 : d1 < L) (hd2 : d2 < L)
    (heq : (iu + d1) % L = (iu + d2) % L) : d1 = d2 := by
  have h1 : (iu + d1) % L = if iu + d1 < L then iu + d1 else iu + d1 - L := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : iu + d1 = (iu + d1 - L) + L := by wr_omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
  have h2 : (iu + d2) % L = if iu + d2 < L then iu + d2 else iu + d2 - L := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : iu + d2 = (iu + d2 - L) + L := by wr_omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
  rw [h1, h2] at heq
  split_ifs at heq <;> wr_omega

private lemma any_fwd_iff_dist_a1 (vs : List ℕ) (hnd : vs.Nodup) (iu fwd : ℕ)
    (hiu : iu < vs.length) (hfwd : fwd < vs.length) (avIdx : List ℕ)
    (hAvLt : ∀ k ∈ avIdx, k < vs.length) :
    let L := vs.length
    let pFwdV := (List.range (fwd + 1)).map fun d => vs.getD ((iu + d) % L) 0
    let av := avIdx.map fun k => vs.getD k 0
    pFwdV.any (fun x => decide (x ∈ av)) =
      avIdx.any (fun k => decide ((if k < iu then k + L - iu else k - iu) ≤ fwd)) := by
  dsimp only
  wr_set L := vs.length
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, ⟨d, hd, rfl⟩, ⟨k, hkMem, hkx⟩⟩
    have hkLt : k < L := hAvLt k hkMem
    have hmodLt : (iu + d) % L < L := Nat.mod_lt _ (by wr_omega)
    rw [List.getD_eq_getElem _ 0 hkLt, List.getD_eq_getElem _ 0 hmodLt] at hkx
    have hidxEq : k = (iu + d) % L := (List.Nodup.getElem_inj_iff hnd).mp hkx
    have hdistEq : (if k < iu then k + L - iu else k - iu) = d := by
      apply mod_add_inj_a1 (L := L) (iu := iu) hiu (by split_ifs <;> wr_omega) (by wr_omega)
      rw [mod_dist_eq_a1 hiu hkLt, hidxEq]
    exact ⟨k, hkMem, by wr_omega⟩
  · rintro ⟨k, hkMem, hdistLe⟩
    have hkLt : k < L := hAvLt k hkMem
    wr_set d := if k < iu then k + L - iu else k - iu
    refine ⟨vs.getD k 0, ⟨d, by wr_omega, ?_⟩, ⟨k, hkMem, rfl⟩⟩
    rw [mod_dist_eq_a1 hiu hkLt]

private lemma bwd_verts_eq_a1 (vs : List ℕ) {iu iv : ℕ}
    (hiu : iu < vs.length) (hiv : iv < vs.length) :
    let L := vs.length
    let fwd := if iu ≤ iv then iv - iu else iv + L - iu
    let bwd := L - fwd
    ((List.range (bwd + 1)).map fun d => vs.getD ((iv + d) % L) 0).reverse =
      (List.range (bwd + 1)).map fun d => vs.getD ((iu + L - d) % L) 0 := by
  dsimp only
  wr_set L := vs.length
  wr_set fwd := if iu ≤ iv then iv - iu else iv + L - iu
  wr_set bwd := L - fwd
  apply List.ext_getElem
  · simp
  · intro d h1 h2
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range] at h1 h2 ⊢
    congr 1
    have hbd : bwd + 1 - 1 - d = bwd - d := by wr_omega
    rw [hbd]
    by_cases hle : iu ≤ iv
    · have hf : fwd = iv - iu := by simp [fwd, hle]
      have : iv + (bwd - d) = iu + L - d := by wr_omega
      rw [this]
    · have hf : fwd = iv + L - iu := by simp [fwd, hle]
      have : iv + (bwd - d) + L = iu + L - d := by wr_omega
      rw [← Nat.add_mod_right _ L, this]

private lemma bwd_edges_eq_a1 (es : List ℕ) {L iu iv : ℕ} (hEL : es.length = L)
    (hiu : iu < L) (hiv : iv < L) :
    let fwd := if iu ≤ iv then iv - iu else iv + L - iu
    let bwd := L - fwd
    let stE := if iu = 0 then L - 1 else iu - 1
    ((List.range bwd).map fun d => es.getD ((iv + d) % L) 0).reverse =
      (List.range bwd).map fun d => es.getD ((stE + L - d) % L) 0 := by
  dsimp only
  wr_set fwd := if iu ≤ iv then iv - iu else iv + L - iu
  wr_set bwd := L - fwd
  wr_set stE := if iu = 0 then L - 1 else iu - 1
  apply List.ext_getElem
  · simp
  · intro d h1 h2
    simp only [List.getElem_reverse, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range] at h1 h2 ⊢
    congr 1
    have h1' : (iv + (bwd - 1 - d)) % L = (stE + L - d) % L := by
      by_cases h0 : iu = 0
      · have hst : stE = L - 1 := by simp [stE, h0]
        have hf : fwd = iv := by simp [fwd, h0]
        have : iv + (bwd - 1 - d) + L = stE + L - d := by wr_omega
        rw [← Nat.add_mod_right _ L, this]
      · have hst : stE = iu - 1 := by simp [stE, h0]
        by_cases hle : iu ≤ iv
        · have hf : fwd = iv - iu := by simp [fwd, hle]
          have : iv + (bwd - 1 - d) = stE + L - d := by wr_omega
          rw [this]
        · have hf : fwd = iv + L - iu := by simp [fwd, hle]
          have : iv + (bwd - 1 - d) + L = stE + L - d := by wr_omega
          rw [← Nat.add_mod_right _ L, this]
    rw [h1']

public section

set_option maxHeartbeats 1200000 in
/-- Correctness and fast linear cost (`160 * L + 800`) of `lhRunSphChordPathsWArc1`. -/
theorem lhRunSphChordPathsWArc1_meets {w : ℕ} {p : Program} {fn copyFwd copyBwd : ℕ}
    (hfn : p.procs[fn]? = some (lhRunSphChordPathsWArc1 copyFwd copyBwd))
    (hfwd : Meets w p copyFwd ((lcCopyModFwdSpec w).withCost fun x _ => lcCopyModFwdCost x.2.2.1))
    (hbwd : Meets w p copyBwd ((lcCopyModBwdSpec w).withCost fun x _ => lcCopyModBwdCost x.2.2.1)) :
    Meets w p fn ((lhRunSphChordPathsWArc1Spec w).withCost fun x _ =>
      lhRunSphChordPathsWArc1Cost x.C.verts.length) := by
  sep_enter x with hV
  rcases x with ⟨C, iu, iv, avIdx⟩
  rcases hV with ⟨hNodup, hEL, hPos, hiu, hiv, hAv6, hAvLt, hpCV, hpCE, hpAv, hpOV, hpOE, hw2L, hw6⟩
  dsimp only [lhRunSphChordPathsWArc1Cost] at *
  wr_set L := C.verts.length with hL
  wr_set u := C.verts.getD iu 0
  wr_set v := C.verts.getD iv 0
  wr_set av := avIdx.map fun k => C.verts.getD k 0
  wr_set fwd0 := if iu ≤ iv then iv - iu else iv + L - iu
  wr_set bwd0 := L - fwd0
  have hiuIdx : C.verts.idxOf u = iu := idxOf_getD_nodup_a1 C.verts hNodup hiu
  have hivIdx : C.verts.idxOf v = iv := idxOf_getD_nodup_a1 C.verts hNodup hiv
  have hfwdLt : fwd0 < L := by dsimp only [fwd0]; split_ifs <;> wr_omega
  have hbwdLe : bwd0 ≤ L := by wr_omega
  -- Step 1: compute fwd
  have hfwdAlt : (if iv < iu then iv + L - iu else iv - iu) = fwd0 := by
    dsimp only [fwd0]; split_ifs <;> wr_omega
  -- Handle `if iv < iu` by splitting into the two branches or unifying via `SE.if`
  sep_step
  all_goals
    · sep_step
      first
        | (have hfwdEq : fwd = fwd0 := by dsimp only [fwd0]; split_ifs at * <;> wr_omega
           rw [hfwdEq])
        | (have hfwdEq : iv - iu = fwd0 := by dsimp only [fwd0]; split_ifs at * <;> wr_omega
           rw [hfwdEq])
      sep_step -- bad := 0
      -- For loop over t in 0..6
      let pred (k : ℕ) : Bool := decide ((if k < iu then k + L - iu else k - iu) ≤ fwd0)
      sep_for (fun t (st : ℕ × ℕ) =>
        ⟨[pCV, pCE, L, iu, iv, pAvIdx, pOutV, pOutE, fwd0,
          if (avIdx.take t).any pred then 1 else 0, t, st.1, st.2, 0, 0, 0, 0, 0],
         t ≤ 6, 60 * (6 - t) + 160 * L + 340,
         [Assn.list pCV C.verts, Assn.list pCE C.edges, Assn.list pAvIdx avIdx,
          Assn.free pOutV (L + 1), Assn.free pOutE L]⟩) with ⟨k0, dk0⟩
      · have ht : t < 6 := by wr_omega
        have hkLt : avIdx[t]'(by wr_omega) < L := hAvLt _ (List.getElem_mem (by wr_omega))
        have htakeS : (avIdx.take (t + 1)).any pred =
            ((avIdx.take t).any pred || pred (avIdx[t]'(by wr_omega))) := by
          rw [List.take_succ_eq_append_getElem (by wr_omega), List.any_append]; simp
        sep_step -- k := mem[pAvIdx + t]
        sep_step -- if k < iu
        all_goals
          · sep_step -- dk := ...
            sep_step -- if dk < fwd + 1
            all_goals
              first
                | (have hpred : pred (avIdx[t]'(by wr_omega)) = true := by
                     simp only [pred, decide_eq_true_eq]; split_ifs <;> wr_omega
                   rw [htakeS, hpred, Bool.or_true]
                   sep_step)
                | (have hpred : pred (avIdx[t]'(by wr_omega)) = false := by
                     simp only [pred, decide_eq_false_iff_not]; split_ifs <;> wr_omega
                   rw [htakeS, hpred, Bool.or_false]
                   sep_step)
      · -- After loop: avIdx.take 6 = avIdx
        rw [List.take_of_length_le (by wr_omega : avIdx.length ≤ 6)]
        have hanyEq := any_fwd_iff_dist_a1 C.verts hNodup iu fwd0 hiu hfwdLt avIdx hAvLt
        have hArcDef : lcCycleArcAvoiding C (C.verts.getD iu 0) (C.verts.getD iv 0)
            (avIdx.map fun k => C.verts.getD k 0) =
            if avIdx.any pred then
              ⟨((List.range (bwd0 + 1)).map fun d => C.verts.getD ((iv + d) % L) 0).reverse,
               ((List.range bwd0).map fun d => C.edges.getD ((iv + d) % L) 0).reverse⟩
            else
              ⟨(List.range (fwd0 + 1)).map fun d => C.verts.getD ((iu + d) % L) 0,
               (List.range fwd0).map fun d => C.edges.getD ((iu + d) % L) 0⟩ := by
          unfold lcCycleArcAvoiding
          dsimp only [L, u, v, av, fwd0, bwd0, pred] at hiuIdx hivIdx hanyEq ⊢
          rw [hiuIdx, hivIdx, hanyEq]
        sep_apply (show Assn.free pOutV (L + 1) = Assn.list pOutV (List.replicate (L + 1) 0) from rfl)
        sep_apply (show Assn.free pOutE L = Assn.list pOutE (List.replicate L 0) from rfl)
        sep_step -- if bad == 0
        · -- Forward branch (avIdx.any pred = false)
          have hF : avIdx.any pred = false := by
            cases hb : avIdx.any pred <;> simp_all
          have hArc : lcCycleArcAvoiding C (C.verts.getD iu 0) (C.verts.getD iv 0)
              (avIdx.map fun k => C.verts.getD k 0) =
              ⟨(List.range (fwd0 + 1)).map fun d => C.verts.getD ((iu + d) % L) 0,
               (List.range fwd0).map fun d => C.edges.getD ((iu + d) % L) 0⟩ := by
            rw [hArcDef, hF]; rfl
          sep_step from (C.verts, iu, fwd0 + 1, List.replicate (L + 1) 0)
          sep_step from (C.edges, iu, fwd0, List.replicate L 0)
          sep_apply (list_pad_block_a1 pOutV _ (List.drop (fwd0 + 1) (List.replicate (L + 1) 0)))
          sep_apply (list_pad_block_a1 pOutE _ (List.drop fwd0 (List.replicate L 0)))
          dsimp only [lcCopyModFwdCost] at *
          sep_step
          all_goals try rw [hArc]
          all_goals try simp only [List.length_drop, List.length_replicate, List.length_map,
            List.length_range, hEL, ← hL]
          all_goals try sep_entail
          all_goals try wr_omega
        · -- Backward branch (avIdx.any pred = true)
          have hT : avIdx.any pred = true := by
            cases hb : avIdx.any pred <;> simp_all
          have hArc : lcCycleArcAvoiding C (C.verts.getD iu 0) (C.verts.getD iv 0)
              (avIdx.map fun k => C.verts.getD k 0) =
              ⟨((List.range (bwd0 + 1)).map fun d => C.verts.getD ((iv + d) % L) 0).reverse,
               ((List.range bwd0).map fun d => C.edges.getD ((iv + d) % L) 0).reverse⟩ := by
            rw [hArcDef, hT]; rfl
          have hBV := bwd_verts_eq_a1 C.verts hiu hiv
          have hBE := bwd_edges_eq_a1 C.edges hEL hiu hiv
          sep_step -- bwd := L - fwd
          sep_step from (C.verts, iu, bwd0 + 1, List.replicate (L + 1) 0)
          sep_step -- if iu == 0
          all_goals
            first
              | (have hst0 : (if iu = 0 then L - 1 else iu - 1) = L - 1 := by simp [show iu = 0 by wr_omega]
                 have hBV' : (List.range (bwd0 + 1)).map (fun d => C.verts.getD ((iu + L - d) % L) 0) =
                     ((List.range (bwd0 + 1)).map fun d => C.verts.getD ((iv + d) % L) 0).reverse := hBV.symm
                 have hBE0 : (List.range bwd0).map (fun d => C.edges.getD ((L - 1 + L - d) % L) 0) =
                     ((List.range bwd0).map fun d => C.edges.getD ((iv + d) % L) 0).reverse := by
                   rw [← hst0]; exact hBE.symm
                 sep_step from (C.edges, L - 1, bwd0, List.replicate L 0)
                 sep_apply (list_pad_block_a1 pOutV _ (List.drop (bwd0 + 1) (List.replicate (L + 1) 0)))
                 sep_apply (list_pad_block_a1 pOutE _ (List.drop bwd0 (List.replicate L 0)))
                 dsimp only [lcCopyModBwdCost] at *
                 sep_step
                 all_goals try rw [hArc]
                 all_goals try simp only [hEL, ← hL]
                 all_goals try exact hBV'
                 all_goals try exact hBE0
                 all_goals try simp only [List.length_reverse, List.length_drop, List.length_replicate,
                   List.length_map, List.length_range]
                 all_goals try sep_entail
                 all_goals try wr_omega)
              | (have hst1 : (if iu = 0 then L - 1 else iu - 1) = iu - 1 := by simp [show iu ≠ 0 by wr_omega]
                 have hBV' : (List.range (bwd0 + 1)).map (fun d => C.verts.getD ((iu + L - d) % L) 0) =
                     ((List.range (bwd0 + 1)).map fun d => C.verts.getD ((iv + d) % L) 0).reverse := hBV.symm
                 have hBE1 : (List.range bwd0).map (fun d => C.edges.getD ((iu - 1 + L - d) % L) 0) =
                     ((List.range bwd0).map fun d => C.edges.getD ((iv + d) % L) 0).reverse := by
                   rw [← hst1]; exact hBE.symm
                 sep_step from (C.edges, iu - 1, bwd0, List.replicate L 0)
                 sep_apply (list_pad_block_a1 pOutV _ (List.drop (bwd0 + 1) (List.replicate (L + 1) 0)))
                 sep_apply (list_pad_block_a1 pOutE _ (List.drop bwd0 (List.replicate L 0)))
                 dsimp only [lcCopyModBwdCost] at *
                 sep_step
                 all_goals try rw [hArc]
                 all_goals try simp only [hEL, ← hL]
                 all_goals try exact hBV'
                 all_goals try exact hBE1
                 all_goals try simp only [List.length_reverse, List.length_drop, List.length_replicate,
                   List.length_map, List.length_range]
                 all_goals try sep_entail
                 all_goals try wr_omega)

end

end MinorDecomp
