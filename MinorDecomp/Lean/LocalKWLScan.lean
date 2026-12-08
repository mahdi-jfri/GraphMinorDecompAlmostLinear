module

public import MinorDecomp.Lean.LocalKWLOne
import MinorDecomp.Wram.FastArithHook

/-!
# The scan of the listed sets (for Korhonen's Lemma 7.4)

Lemma 7.3 writes its list `As` as `lcEnc As`: each set `B` as `|B|` followed by `B`. The program
`kwScan` walks this list and runs `kwOne` on each set. Afterwards, the best value `bv` is at most
`kwSum(B) + 1` for every candidate `B` of the list, it has not grown, and `KwBest` still holds.
Each set has at most `T` hyperedges, so one set costs at most `kwOneBound |A| T r`
(`kwOneCost_le`), which is `O((|A| + T) · rank(G))`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

private lemma lcEnc_take_succ {As : List (List ℕ)} {j : ℕ} (hj : j < As.length) :
    lcEnc (As.take (j + 1)) = lcEnc (As.take j) ++ (As[j].length :: As[j]) := by
  rw [List.take_succ_eq_append_getElem hj, lcEnc_append, lcEnc_single]

private lemma lcEnc_split {As : List (List ℕ)} {j : ℕ} (hj : j < As.length) :
    lcEnc As = lcEnc (As.take j) ++ ((As[j].length :: As[j]) ++ lcEnc (As.drop (j + 1))) := by
  conv_lhs => rw [← List.take_append_drop (j + 1) As]
  rw [lcEnc_append, lcEnc_take_succ hj, List.append_assoc]

private lemma length_lcEnc_take_lt {As : List (List ℕ)} {j : ℕ} (hj : j < As.length) :
    (lcEnc (As.take j)).length < (lcEnc As).length := by
  rw [lcEnc_split hj]; simp

/-- A bound on the cost of `kwOne` for a set of at most `T` hyperedges of rank at most `r`. -/
@[expose] def kwOneBound (a T r : ℕ) : ℕ := 500 * ((a + T + 1) * (r + 1)) + 1200

private lemma kwOneCost_le {G : HGraph ℕ ℕ} {A B : List ℕ} {T r : ℕ}
    (hA : ∀ e ∈ A, (G.inc e).card ≤ r) (hB : ∀ e ∈ B, (G.inc e).card ≤ r) (hBT : B.length ≤ T) :
    kwOneCost G A B + 50 ≤ kwOneBound A.length T r := by
  have hAB : ∀ e ∈ A ++ B, (G.inc e).card ≤ r := fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact hA e h
    · exact hB e h
  have h1 := edgeSetWork_le_of_rank hB
  have h2 := edgeSetWork_le_of_rank hAB
  rw [List.length_append] at h2
  have h3 : B.length * (r + 1) ≤ (A.length + T + 1) * (r + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  have h4 : (A.length + B.length) * (r + 1) ≤ (A.length + T + 1) * (r + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have h5 : B.length ≤ (A.length + T + 1) * (r + 1) :=
    le_trans (by wr_omega) (Nat.le_mul_of_pos_right _ (by wr_omega))
  unfold kwOneCost kwCheckCost kwOneBound
  wr_omega

/-- The input of `kwScan`. -/
structure KwScanIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  arest : List ℕ
  As : List (List ℕ)
  orest : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  best : List ℕ
  bv : ℕ
  bl : ℕ
  s : ℕ
  k : ℕ
  T : ℕ
  r : ℕ

/-- The facts that `kwScan` needs. -/
structure KwScanIn.Ok (w : ℕ) (x : KwScanIn) : Prop where
  hV : x.S.Valid
  hAn : x.A.Nodup
  hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges
  hAs : ∀ B ∈ x.As, B.Nodup ∧ (∀ e ∈ B, e ∈ x.S.toHGraph.edges) ∧ B.length ≤ x.T
  hrk : x.S.toHGraph.rank ≤ x.r
  hTa : x.T ≤ x.arest.length
  hTb : x.T ≤ x.best.length
  hvO : x.r * (x.A.length + x.T) ≤ x.vOut.length
  hbO : x.r * (x.A.length + x.T) ≤ x.bdOut.length
  hwA : x.A.length + x.arest.length + 2 < 2 ^ w
  hwE : (lcEnc x.As).length + x.orest.length + 2 < 2 ^ w
  hws : x.s + 1 < 2 ^ w
  hwv : x.vOut.length + 1 < 2 ^ w
  hwb : 2 * x.bdOut.length + 2 < 2 ^ w
  hbest : KwBest x.S.toHGraph x.s x.k x.A x.bv x.bl x.best
  hA : LcAddrs w x.L x.S

wram_def kwScan (oneP : ℕ)
    (descP, aP, aLen, emP, outP, E, bestP, resP, vOutP, bdOutP, hdrP, s, k, lamA) {
  q := 0
  while q < E {
    d := oneP(descP, aP, aLen, emP, outP + q, bestP, resP, vOutP, bdOutP, hdrP, s, k, lamA)
    q := q + d
  }
  return 0
}

/-- **The scan of the listed sets.** -/
@[expose] def kwScanSpec (w : ℕ) : Spec KwScanIn where
  pre := fun x args => ⨆ (aP : ℕ) (emP : ℕ) (outP : ℕ) (bestP : ℕ) (resP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, emP, outP, (lcEnc x.As).length, bestP, resP, vOutP,
        bdOutP, hdrP, x.s, x.k, x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧
      outP + ((lcEnc x.As).length + x.orest.length) < 2 ^ w ∧
      bestP + x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list aP (x.A ++ x.arest) * Assn.list outP (lcEnc x.As ++ x.orest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list bestP x.best * (resP ↦ x.bv) * (resP + 1 ↦ x.bl)
  post := fun x args _ => ⨆ (aP : ℕ) (emP : ℕ) (outP : ℕ) (bestP : ℕ) (resP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (a0 : ℕ) (a1 : ℕ) (arest' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, emP, outP, (lcEnc x.As).length, bestP, resP, vOutP,
        bdOutP, hdrP, x.s, x.k, x.S.toHGraph.lam x.A.toFinset] ∧
      arest'.length = x.arest.length ∧ vOut'.length = x.vOut.length ∧
      bdOut'.length = x.bdOut.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph x.s x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      (∀ B ∈ x.As, KwCand x.S.toHGraph x.s x.k x.A.toFinset B.toFinset →
        bv' ≤ kwSum x.S.toHGraph x.A.toFinset B.toFinset + 1)⌝ *
    hgAssn x.L x.S * Assn.list emP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list aP (x.A ++ arest') * Assn.list outP (lcEnc x.As ++ x.orest) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list bestP best' * (resP ↦ bv') * (resP + 1 ↦ bl')

/-- The fact kept by the loop of `kwScan` after the first `j` sets. -/
structure KwScanInv (G : HGraph ℕ ℕ) (s k : ℕ) (A : List ℕ) (As : List (List ℕ)) (bv₀ : ℕ)
    (j bv bl : ℕ) (best : List ℕ) : Prop where
  jle : j ≤ As.length
  best : KwBest G s k A bv bl best
  le : bv ≤ bv₀
  cov : ∀ B ∈ As.take j, KwCand G s k A.toFinset B.toFinset → bv ≤ kwSum G A.toFinset B.toFinset + 1

set_option maxHeartbeats 1000000 in
theorem kwScan_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hp : p.procs[f]? = some (kwScan oneP))
    (hone : Meets w p oneP ((kwOneSpec w).withCost fun x _ => kwOneCost x.S.toHGraph x.A x.B)) :
    Meets w p f ((kwScanSpec w).withCost fun x _ =>
      x.As.length * kwOneBound x.A.length x.T x.r + 50) := by
  sep_enter ⟨L, S, A, arest, As, orest, vOut, bdOut, best, bv, bl, s, k, T, r⟩
    with hOk haP houtP hbestP hresP hvOutP hbdOutP hhdrP
  obtain ⟨hV, hAn, hAE, hAs, hrk, hTa, hTb, hvO, hbO, hwA, hwE, hws, hwv, hwb, hbest, hA⟩ := hOk
  simp only at *
  sep_step
  obtain ⟨K, hK⟩ : ∃ K, K = kwOneBound A.length T r := ⟨_, rfl⟩
  have e00 : ((As.length : ℤ) - ((0 : ℕ) : ℤ)) * (K : ℤ) =
      ((As.length * kwOneBound A.length T r : ℕ) : ℤ) := by rw [hK]; push_cast; ring
  have hinit : KwScanInv S.toHGraph s k A As bv 0 bv bl best :=
    ⟨Nat.zero_le _, hbest, le_rfl, by simp⟩
  have hrA : ∀ e ∈ A, (S.toHGraph.inc e).card ≤ r := fun e he => card_inc_le_of_rank hrk (hAE e he)
  -- Registers: [descP, aP, aLen, emP, outP, E, bestP, resP, vOutP, bdOutP, hdrP, s, k, lamA, q, d]
  sep_while (fun (st : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, aP, A.length, emP, outP, (lcEnc As).length, bestP, resP, vOutP, bdOutP, hdrP, s,
        k, S.toHGraph.lam A.toFinset, (lcEnc (As.take st.1)).length, st.2.2.2.2.2.2.2.1],
      KwScanInv S.toHGraph s k A As bv st.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 st.2.2.2.2.1 ∧
        st.2.1.length = arest.length ∧ st.2.2.1.length = vOut.length ∧
        st.2.2.2.1.length = bdOut.length ∧ st.2.2.2.2.1.length = best.length,
      (As.length - st.1) * K + 20,
      [hgAssn L S, Assn.list emP (lcMarks (List.replicate S.capE 0) A 1),
        Assn.list aP (A ++ st.2.1), Assn.list outP (lcEnc As ++ orest),
        Assn.list vOutP st.2.2.1, Assn.list bdOutP st.2.2.2.1,
        hdrP ↦ st.2.2.2.2.2.2.2.2.1, hdrP + 1 ↦ st.2.2.2.2.2.2.2.2.2,
        Assn.list bestP st.2.2.2.2.1, resP ↦ st.2.2.2.2.2.1,
        resP + 1 ↦ st.2.2.2.2.2.2.1]⟩ : SInv))
    (fun st => (lcEnc As).length - (lcEnc (As.take st.1)).length)
    from (0, arest, vOut, bdOut, best, bv, bl, 0, a0, a1)
    with ⟨j, ar, vo, bo, be, bvc, blc, d₀, h0, h1⟩
  · obtain ⟨hjle, hbe, hle, hcov⟩ := hinv
    have har := hinv_1
    have hvo := hinv_2
    have hbo := hinv_3
    have hbel := hinv_4
    have hj : j < As.length := by
      by_contra hc
      have : j = As.length := by wr_omega
      subst this
      rw [List.take_length] at hcond
      wr_omega
    obtain ⟨hBn, hBE, hBT⟩ := hAs As[j] (List.getElem_mem hj)
    have hrB : ∀ e ∈ As[j], (S.toHGraph.inc e).card ≤ r := fun e he =>
      card_inc_le_of_rank hrk (hBE e he)
    have hsumAB : ((A ++ As[j]).map fun e => (S.toHGraph.inc e).card).sum ≤ r * (A.length + T) := by
      have hAB : ∀ e ∈ A ++ As[j], (S.toHGraph.inc e).card ≤ r := fun e he => by
        rcases List.mem_append.mp he with h | h
        · exact hrA e h
        · exact hrB e h
      refine (sum_card_le_of_rank hAB).trans ?_
      rw [List.length_append, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by wr_omega)
    have hsplit := lcEnc_split hj
    sep_apply (show Assn.list outP (lcEnc As ++ orest) =
        Assn.list outP (lcEnc (As.take j)) *
        Assn.list (outP + (lcEnc (As.take j)).length) (As[j].length :: As[j]) *
        Assn.list (outP + (lcEnc (As.take j)).length + (As[j].length + 1))
          (lcEnc (As.drop (j + 1)) ++ orest) by
      rw [hsplit, List.append_assoc, List.append_assoc, ← kw_join3, List.length_cons])
    have hOne : (KwOneIn.mk L S A ar As[j] vo bo be bvc blc s k).Ok w :=
      ⟨hV, hAn, hBn, hAE, hBE, by dsimp only; wr_omega, by dsimp only; wr_omega,
        by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega, hws,
        by dsimp only; wr_omega, by dsimp only; wr_omega, hbe, hA⟩
    have hEl : (lcEnc As).length = (lcEnc (As.take j)).length + (As[j].length + 1) +
        (lcEnc (As.drop (j + 1))).length := by rw [hsplit]; simp; wr_omega
    sep_step from (KwOneIn.mk L S A ar As[j] vo bo be bvc blc s k)
    have hOut : KwBest S.toHGraph s k A bv' bl' best' := by assumption
    have hle' : bv' ≤ bvc := by assumption
    have hcv : KwCand S.toHGraph s k A.toFinset As[j].toFinset →
        bv' ≤ kwSum S.toHGraph A.toFinset As[j].toFinset + 1 := by assumption
    sep_apply (show Assn.list outP (lcEnc (As.take j)) *
        Assn.list (outP + (lcEnc (As.take j)).length) (As[j].length :: As[j]) *
        Assn.list (outP + (lcEnc (As.take j)).length + (As[j].length + 1))
          (lcEnc (As.drop (j + 1)) ++ orest) = Assn.list outP (lcEnc As ++ orest) by
      rw [hsplit, List.append_assoc, List.append_assoc, ← kw_join3, List.length_cons])
    have hinv' : KwScanInv S.toHGraph s k A As bv (j + 1) bv' bl' best' := by
      refine ⟨hj, hOut, hle'.trans hle, fun B hB hc => ?_⟩
      rw [List.take_succ_eq_append_getElem hj, List.mem_append] at hB
      rcases hB with hB | hB
      · exact hle'.trans (hcov B hB hc)
      · rw [List.mem_singleton] at hB; subst hB; exact hcv hc
    have hq : (lcEnc (As.take (j + 1))).length =
        (lcEnc (As.take j)).length + (As[j].length + 1) := by
      rw [lcEnc_take_succ hj]; simp
    have e1 : ((As.length : ℤ) - (j : ℤ)) * (K : ℤ) =
        (K : ℤ) + ((As.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * (K : ℤ) := by push_cast; ring
    have hcost := kwOneCost_le (T := T) hrA hrB hBT
    sep_step
    sep_exists (j + 1, arest', vOut', bdOut', best', bv', bl', As[j].length + 1, a0_1, a1_1)
  · obtain ⟨hjle, hbe, hle, hcov⟩ := hinv
    have har := hinv_1
    have hvo := hinv_2
    have hbo := hinv_3
    have hbel := hinv_4
    have hjA : j = As.length := by
      by_contra hc
      have := length_lcEnc_take_lt (As := As) (j := j) (by wr_omega)
      wr_omega
    subst hjA
    rw [List.take_length] at hcov
    have e0 : ((As.length : ℤ) - (As.length : ℤ)) * (K : ℤ) = 0 := by ring
    sep_run

end MinorDecomp
