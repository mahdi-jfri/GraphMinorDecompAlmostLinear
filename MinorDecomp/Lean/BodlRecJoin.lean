module

public import MinorDecomp.Lean.BodlRecSpec
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1, Case 2: one round once `I'` is chosen

`brJ` builds `G * I'` and its two maps (`elBuild`), computes a `k`-sparsifier `G''` of `G * I'`
(`niSparsifier`), calls `bodlRec` on `G''`, and ends with `bjt` (`BodlRecIndep.lean`): Lemma 5.4
or 5.5, `𝒜` and Lemma 5.11. By Lemma 5.2 the decomposition of `G''` is also one of `G * I'`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

set_option maxHeartbeats 8000000 in
/-- Case 2 of one round of Main Lemma 4.1 once `I'` is chosen, for the calls of `bodlRec` on
graphs with fewer than `N` vertices. -/
theorem brJ_meets {w : ℕ} {RT : ℕ → ℕ} {N : ℕ} {p : Program} {f elb spar rec bt : ℕ}
    (hp : p.procs[f]? = some (brJ elb spar rec bt))
    (helb : Meets w p elb ((elBuildSpec w).withCost fun x _ => elBuildCost x.1 x.2.1 x.2.2))
    (hspar : Meets w p spar ((niSparsifierSpec w).withCost fun x _ =>
      niSparsifierCost x.1.n x.1.m))
    (hrec : Meets w p rec ((brSpecC w RT).below brMeasure N))
    (hbt : Meets w p bt ((bjtSpec w RT).withCost fun x _ =>
      bjtCost (RT x.k) x.k x.G.n x.G.m x.I.length)) :
    Meets w p f ((bjSpec w RT N).withCost fun x _ => bjCost (RT x.k) x.k x.G x.I) := by
  sep_enter x with hG hk hm hL hnd hind hsimp hsm hbg hK1 hN hgew hkw hWw hobw
  have hIn := lt_of_indep hind
  have hdeg : ∀ v ∈ x.I, (incNbrList x.G v).length ≤ 4 * x.k := fun v hv => by
    rw [← card_nbrFinset_eq hG (hIn v hv)]; exact (hsimp v hv).2
  have hlen := length_elPhi hnd hIn
  have hKn : x.I.length ≤ x.G.n := length_le_of_nodup hnd hIn
  have hcov := el_hcov hG hind
  have hGsv := gsGraph_valid (k := x.k) hcov
  have hGsn : (gsGraph x.G (elPhi x.G.n x.I) x.k).n = (x.G.n - x.I.length) := by rw [← hlen]; rfl
  have hmsle := gsGraph_m_le hG.1 (elPhi x.G.n x.I) x.k
  clear hcov
  have hk4 : x.k + 4 ≤ (x.k + 4) * (x.G.n - x.I.length + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  have h24 : 24 * x.k * x.G.m = 3 * (8 * x.k * x.G.m) := by ring
  have hA : bjZ (RT x.k) x.k x.G x.I = elZ x.G.n x.G.m x.k +
      ((13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8) + ((x.k + 4) * (x.G.n - x.I.length + 1) + (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length +
        brZ (RT x.k) x.k (x.G.n - x.I.length)))) := by
    unfold bjZ bjA bjL3 bjLift bjL1 bjtZ niSparsifierTank; wr_omega
  have hW0 : W + (x.G.n + x.G.n + x.G.n + x.G.n +
      (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m) + 2) + 8 * x.k * x.G.m +
      ((13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8) + ((x.k + 4) * (x.G.n - x.I.length + 1) +
        (((x.G.n + 6 * x.G.m + 21 * ((x.k + 4) * (x.G.n - x.I.length + 1)) + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15) +
          ((x.k + 4) * (x.G.n - x.I.length + 1) + 2 * x.G.m + 4 * x.I.length) +
          (22 * RT x.k * (x.G.n + x.G.m + ((x.k + 4) * (x.G.n - x.I.length + 1) + 2 * x.G.m + 4 * x.I.length)) + 2 * x.G.n + 10)) +
        brZ (RT x.k) x.k (x.G.n - x.I.length))))) < 2 ^ w := by
    have := hWw; rw [hA] at this; unfold elZ bjtZ at this; wr_omega
  sep_apply rb_rep W hA
  sep_apply rb_split W (elZ x.G.n x.G.m x.k) ((13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8) +
    ((x.k + 4) * (x.G.n - x.I.length + 1) + (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length + brZ (RT x.k) x.k (x.G.n - x.I.length))))
  sep_apply list_encode_two ge x.G
  sep_step
  try subst n
  sep_step
  try subst m
  sep_apply (list_encode_two ge x.G).symm
  -- `G * I'`
  sep_step from ((x.G, x.I, x.k) : Graph × List ℕ × ℕ)
  rb_side (unfold elZ at hW0 ⊢; wr_omega)
  rb_side (exact hG)
  rb_side (exact hIn)
  rb_side (exact hind)
  rb_side (exact hdeg)
  clear helb
  have hn2e : n2 = elCnt x.I x.G.n := by with_reducible assumption
  have hn2' : n2 = (x.G.n - x.I.length) := hn2e.trans hlen
  clear hn2e
  subst hn2'
  sep_apply list_encode_two (W + x.G.n + x.G.n + x.G.n + x.G.n) (gsGraph x.G (elPhi x.G.n x.I) x.k)
  sep_step
  rb_side wr_omega
  try subst ms
  sep_apply (list_encode_two (W + x.G.n + x.G.n + x.G.n + x.G.n) (gsGraph x.G (elPhi x.G.n x.I) x.k)).symm
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  have h22 : 22 * RT x.k ≤ 22 * RT x.k * (x.G.n + x.G.m + L3) :=
    Nat.le_mul_of_pos_right _ (by wr_omega)
  have hW1 : W + (x.G.n + x.G.n + x.G.n + x.G.n +
      (8 * x.k * x.G.m + 8 * x.k * x.G.m + (x.G.m + x.G.m) + 2) + 8 * x.k * x.G.m +
      ((13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8) + (L1 +
        (((x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15) + L3 +
          (22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n + 10)) +
        brZ (RT x.k) x.k (x.G.n - x.I.length))))) < 2 ^ w := by
    rw [hL3, hL1]; wr_omega
  clear hW0 hWw hA
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  sep_step
  rb_side wr_omega
  try subst u
  have hB : bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length =
      (x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15) + L3 +
      (22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n + 10) := by
    rw [hL3, hL1]; rfl
  -- the side facts of the next step, which the discharger finds too slowly
  have hb0 : 6 * x.G.m < 2 ^ w := by wr_omega
  have hb1 : 21 * L1 < 2 ^ w := by wr_omega
  have hb2 : 2 * (x.G.n - x.I.length) < 2 ^ w := by wr_omega
  have hb3 : 7 * x.I.length < 2 ^ w := by wr_omega
  have hb4 : 22 * RT x.k < 2 ^ w := by wr_omega
  have hb5 : x.G.n + x.G.m < 2 ^ w := by wr_omega
  have hb6 : x.G.n + x.G.m + L3 < 2 ^ w := by wr_omega
  have hb7 : 22 * RT x.k * (x.G.n + x.G.m + L3) < 2 ^ w := by wr_omega
  have hb8 : 2 * x.G.n < 2 ^ w := by wr_omega
  have hb9 : d + L1 + x.G.n < 2 ^ w := by wr_omega
  have hb10 : d + L1 + x.G.n + 6 * x.G.m < 2 ^ w := by wr_omega
  have hb11 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 < 2 ^ w := by wr_omega
  have hb12 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) < 2 ^ w := by wr_omega
  have hb13 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length < 2 ^ w := by wr_omega
  have hb14 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15 < 2 ^ w := by wr_omega
  have hb15 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15 + L3 < 2 ^ w := by wr_omega
  have hb16 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15 + L3 + 22 * RT x.k * (x.G.n + x.G.m + L3) < 2 ^ w := by wr_omega
  have hb17 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15 + L3 + 22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n < 2 ^ w := by wr_omega
  have hb18 : d + L1 + x.G.n + 6 * x.G.m + 21 * L1 + 2 * (x.G.n - x.I.length) + 7 * x.I.length + 15 + L3 + 22 * RT x.k * (x.G.n + x.G.m + L3) + 2 * x.G.n + 10 < 2 ^ w := by wr_omega
  sep_step
  rb_side wr_omega
  clear hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18
  -- the area of the rest of the round
  sep_apply rb_at (show W + elZ x.G.n x.G.m x.k = sp by unfold elZ; wr_omega)
    (List.replicate ((13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8) +
      ((x.k + 4) * (x.G.n - x.I.length + 1) + (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length + brZ (RT x.k) x.k (x.G.n - x.I.length)))) 0)
  sep_apply rb_split sp (13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8)
    ((x.k + 4) * (x.G.n - x.I.length + 1) + (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length + brZ (RT x.k) x.k (x.G.n - x.I.length)))
  sep_apply rb_at (show sp + (13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8) = d by wr_omega)
    (List.replicate ((x.k + 4) * (x.G.n - x.I.length + 1) + (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length + brZ (RT x.k) x.k (x.G.n - x.I.length))) 0)
  sep_apply rb_split d ((x.k + 4) * (x.G.n - x.I.length + 1)) (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length + brZ (RT x.k) x.k (x.G.n - x.I.length))
  sep_apply rb_at (show d + (x.k + 4) * (x.G.n - x.I.length + 1) = d + L1 by wr_omega)
    (List.replicate (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length + brZ (RT x.k) x.k (x.G.n - x.I.length)) 0)
  sep_apply rb_split (d + L1) (bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length) (brZ (RT x.k) x.k (x.G.n - x.I.length))
  sep_apply rb_at (show d + L1 + bjtZ (RT x.k) x.k x.G.n x.G.m x.I.length = b by wr_omega)
    (List.replicate (brZ (RT x.k) x.k (x.G.n - x.I.length)) 0)
  -- the sparsifier
  rb_tank sp (13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8)
  sep_apply (show Assn.tank sp (13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8) =
      Assn.tank sp (niSparsifierTank (gsGraph x.G (elPhi x.G.n x.I) x.k).n (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 0) by
    congr 1; rw [hGsn]; unfold niSparsifierTank; wr_omega)
  sep_step from (((gsGraph x.G (elPhi x.G.n x.I) x.k), x.k, 0) : Graph × ℕ × ℕ)
  rb_side wr_omega
  rb_side (exact hGsv)
  rb_side (rw [hGsn]; unfold niSparsifierTank; wr_omega)
  clear hspar
  sep_apply tl_tank_zero (sp + niSparsifierTank (gsGraph x.G (elPhi x.G.n x.I) x.k).n (gsGraph x.G (elPhi x.G.n x.I) x.k).m)
  simp only [niSparsifierAssn]
  sep_norm
  have hG''s := h
  have hG''p := h_1
  have hG''m := h_2
  clear h h_1 h_2 h_3
  have hG''n : G'.n = (x.G.n - x.I.length) := by rw [hG''p.1.1, hGsn]
  -- the recursive call
  sep_apply rb_rep b (show brZ (RT x.k) x.k (x.G.n - x.I.length) = brZ (RT x.k) x.k G'.n by rw [hG''n])
  have hLe : (x.k + 4) * (G'.n + 1) ≤ (x.k + 4) * (x.G.n - x.I.length + 1) := by rw [hG''n]
  have hGm : G'.m ≤ x.k * G'.n := by
    have := hG''m; rw [hGsn] at this; rw [hG''n]; exact this
  sep_step from (⟨G', x.k, (x.k + 4) * (x.G.n - x.I.length + 1)⟩ : BrArg)
  rb_side (show G'.n < N; wr_omega)
  rb_side (exact hG''s)
  rb_side (exact hLe)
  rb_side (exact hGm)
  rb_side (rw [hG''n]; wr_omega)
  rb_side wr_omega
  clear hrec
  have hDl : D.IsLean (gsGraph x.G (elPhi x.G.n x.I) x.k) x.k :=
    TreeDecomp.IsLean.of_isSparsifier hGsv hG''p (by with_reducible assumption)
  have hDL : D.encode.length ≤ (x.k + 4) * (x.G.n - x.I.length + 1) := by
    have : D.encode.length ≤ (x.k + 4) * (G'.n + 1) := by with_reducible assumption
    rw [← hG''n]; exact this
  -- the end of Case 2
  sep_step from (⟨x.G, x.k, x.I, x.fl, D, x.L⟩ : BjtArg)
  rb_side (exact hG)
  rb_side (exact hnd)
  rb_side (exact hind)
  rb_side (exact hsimp)
  rb_side (exact hsm)
  rb_side (exact hbg)
  rb_side (exact hDl)
  rb_side wr_omega
  clear hbt
  have hc : elBuildCost x.G x.I x.k + niSparsifierTank (gsGraph x.G (elPhi x.G.n x.I) x.k).n (gsGraph x.G (elPhi x.G.n x.I) x.k).m + niSparsifierCost (gsGraph x.G (elPhi x.G.n x.I) x.k).n (gsGraph x.G (elPhi x.G.n x.I) x.k).m +
      brCost (RT x.k) x.k G'.n + bjtCost (RT x.k) x.k x.G.n x.G.m x.I.length + 900 ≤
      bjCost (RT x.k) x.k x.G x.I := by
    rw [hG''n, hGsn]
    unfold bjCost bjC bjtCost bjL3 bjL1
    wr_omega
  have hT : niSparsifierTank (gsGraph x.G (elPhi x.G.n x.I) x.k).n (gsGraph x.G (elPhi x.G.n x.I) x.k).m =
      13 * (gsGraph x.G (elPhi x.G.n x.I) x.k).m + 8 * (x.G.n - x.I.length) + 8 := by
    rw [hGsn]; unfold niSparsifierTank; wr_omega
  sep_run
  all_goals try sep_entail
  all_goals try (refine ms_le_gc ?_)
  all_goals wr_omega

end MinorDecomp
