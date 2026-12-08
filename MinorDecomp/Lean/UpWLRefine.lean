module

public import MinorDecomp.Lean.UpWLRefOne
import MinorDecomp.Lean.DownWLSplitMath
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of Korhonen's Lemma 10.1, as a loop

The program `kpRefine` runs `kpRefOne` on the classes `C₁, …, C_h` of Case 1 one after the
other. The classes sit after `A` in the array at `aP`, and the array at `enP` lists the ends of
their segments (`pwEnds |A|`). The parts of each class replace it (`KpInv.refine`), so at the end
all parts are `k`-well-linked and the invariant `KpInv` still holds. The ends of the parts are
written to the array at `foP`. Each class takes a fresh tank of `NB` work areas.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph DownWL

lemma two_pow_le_pwWeight {G : HGraph ℕ ℕ} {Q : List (List ℕ)} {C : List ℕ} (hC : C ∈ Q) :
    2 ^ G.lam C.toFinset ≤ pwWeight G Q := by
  unfold pwWeight
  exact List.le_sum_of_mem (List.mem_map_of_mem hC)

/-- Each class of the invariant has order at most `λ(A)`. -/
lemma KpInv.lam_le {G : HGraph ℕ ℕ} {R : Set ℕ} {s k M : ℕ} {A : List ℕ} {Cs : List (List ℕ)}
    (hI : KpInv G R s k M A Cs) {C : List ℕ} (hC : C ∈ Cs) :
    G.lam C.toFinset ≤ G.lam A.toFinset := by
  have h1 := two_pow_le_pwWeight (G := G) hC
  have h2 := hI.weight
  have h3 : 2 ^ G.lam C.toFinset ≤ 2 ^ G.lam A.toFinset :=
    h1.trans ((Nat.le_add_right _ _).trans h2)
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3

lemma kpRefOneCost_mono {β β' r n n' : ℕ} (hb : β ≤ β') (hn : n ≤ n') :
    kpRefOneCost β r n ≤ kpRefOneCost β' r n' := by
  unfold kpRefOneCost
  have := pwPartCost_mono (r := r) hb hn
  wr_omega

/-- The input of `kpRefine`: the store, the closed set `R` and the numbers of the invariant, the
set `A`, the classes `Cs`, the words after them, the arrays of the ends, the work arrays, the
bound `r` on the ranks and the number `NB` of work areas per class. -/
structure KpRefIn where
  L : HGLayout
  S : HGState
  R : Set ℕ
  s : ℕ
  k : ℕ
  M : ℕ
  A : List ℕ
  Cs : List (List ℕ)
  rest : List ℕ
  en : List ℕ
  fo : List ℕ
  F : List ℕ
  T : List ℕ
  stk : List ℕ
  r : ℕ
  NB : ℕ

wram_def kpRefine (oneP : ℕ)
    (descP, aP, aLen, h, enP, foP, k, fP, tP, stP, hP, sI, sQ, blkP, bsz) {
  g := 0
  st := aLen
  b := blkP
  for i in 0 .. h {
    e := mem[enP + i]
    n := e - st
    cnt := oneP(descP, aP, st, n, k, fP, tP, stP, foP, g, hP, sI, sQ, b)
    g := g + cnt
    st := e
    b := b + bsz
  }
  return g
}

/-- The spec of `kpRefine`. The pre asks for the invariant of Lemma 10.1 for the classes `Cs`,
the ends of the classes, work arrays of `M` words, the sums `r M ≤ sI` and `r² M ≤ sQ`, and a
tank of `NB ≥ 2^{λ(A)+1}` work areas for each class. The post gives the parts `Es`: they satisfy
the invariant, they are `k`-well-linked, and they list the hyperedges of the classes. The array at
`foP` lists the ends of their segments, and the result is their number. -/
@[expose] def kpRefineSpec (w : ℕ) : Spec KpRefIn where
  pre := fun x args => ⨆ (aP : ℕ) (enP : ℕ) (foP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (hP : ℕ)
      (sI : ℕ) (sQ : ℕ) (blkP : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, x.Cs.length, enP, foP, x.k, fP, tP, stP, hP, sI, sQ,
        blkP, x.NB * pwBlk sI sQ] ∧ x.S.Valid ∧ KpInv x.S.toHGraph x.R x.s x.k x.M x.A x.Cs ∧
      (∀ e ∈ x.S.toHGraph.edges, (x.S.toHGraph.inc e).card ≤ x.r) ∧
      x.en.take x.Cs.length = pwEnds x.A.length x.Cs ∧ x.Cs.length ≤ x.en.length ∧
      x.M ≤ x.F.length ∧ x.M ≤ x.T.length ∧ x.M ≤ x.stk.length ∧
      x.Cs.flatten.length ≤ x.fo.length ∧ x.r * x.M ≤ sI ∧ x.r * x.r * x.M ≤ sQ ∧
      x.M + sI + 2 < 2 ^ w ∧ 23 < 2 ^ w ∧ LcAddrs w x.L x.S ∧
      2 * 2 ^ x.S.toHGraph.lam x.A.toFinset ≤ x.NB ∧
      aP + (x.A.length + (x.Cs.flatten.length + x.rest.length)) < 2 ^ w ∧
      enP + x.en.length < 2 ^ w ∧ foP + x.fo.length < 2 ^ w ∧ fP + x.F.length < 2 ^ w ∧
      tP + x.T.length < 2 ^ w ∧ stP + x.stk.length < 2 ^ w ∧ hP + 3 < 2 ^ w ∧
      blkP + x.Cs.length * (x.NB * pwBlk sI sQ) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ (x.Cs.flatten ++ x.rest)) * Assn.list enP x.en *
    Assn.list foP x.fo * Assn.list fP x.F * Assn.list tP x.T * Assn.list stP x.stk *
    (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3) *
    Assn.tank blkP (x.Cs.length * (x.NB * pwBlk sI sQ))
  post := fun x args v => ⨆ (aP : ℕ) (enP : ℕ) (foP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (hP : ℕ)
      (sI : ℕ) (sQ : ℕ) (blkP : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (Es : List (List ℕ))
      (fo' : List ℕ) (F' : List ℕ) (T' : List ℕ) (stk' : List ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, x.Cs.length, enP, foP, x.k, fP, tP, stP, hP, sI, sQ,
        blkP, x.NB * pwBlk sI sQ] ∧ v = Es.length ∧
      KpInv x.S.toHGraph x.R x.s x.k x.M x.A Es ∧
      (∀ E ∈ Es, x.S.toHGraph.IsKWellLinked x.k E.toFinset) ∧ Es.flatten.Perm x.Cs.flatten ∧
      fo'.take Es.length = pwEnds x.A.length Es ∧ fo'.length = x.fo.length ∧
      F'.length = x.F.length ∧ T'.length = x.T.length ∧ stk'.length = x.stk.length⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ (Es.flatten ++ x.rest)) * Assn.list enP x.en *
    Assn.list foP fo' * Assn.list fP F' * Assn.list tP T' * Assn.list stP stk' *
    (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3)

/-- The cost of one turn of `kpRefine`. -/
@[expose] def kpRefTurn (β r M : ℕ) : ℕ := kpRefOneCost β r M + 60

/-- The cost of `kpRefine`: one turn for each class. -/
@[expose] def kpRefineCost (h β r M : ℕ) : ℕ := h * (kpRefTurn β r M + 10) + 30

set_option maxHeartbeats 8000000 in
theorem kpRefine_meets {w : ℕ} {p : Program} {f oneP : ℕ}
    (hp : p.procs[f]? = some (kpRefine oneP))
    (hone : Meets w p oneP ((kpRefOneSpec w).withCost fun x _ =>
      kpRefOneCost (x.S.toHGraph.lam x.C.toFinset) x.r x.C.length)) :
    Meets w p f ((kpRefineSpec w).withCost fun x _ =>
      kpRefineCost x.Cs.length (x.S.toHGraph.lam x.A.toFinset) x.r x.M) := by
  sep_enter ⟨L, S, R, s, k, M, A, Cs, rest, en, fo, F, T, stk, r, NB⟩
    with hV hI0 hrk hen hCe hF hT hstk hfo hsI hsQ hw1 hw2 hA hNB haP henP hfoP hfP htP hstP hhP
      hb
  obtain ⟨hdesc, hvD, -, hvM, heH, hiV, -, -, heiN⟩ := id hA
  sep_step
  sep_step
  sep_step
  sep_apply (show Assn.list aP (A ++ (Cs.flatten ++ rest)) =
      Assn.list aP (A ++ (([] : List (List ℕ)).flatten ++ ((Cs.drop 0).flatten ++ rest))) by
    simp)
  sep_apply (show Assn.list foP fo =
      Assn.list foP (pwEnds A.length ([] : List (List ℕ)) ++ fo) by simp)
  sep_apply (show Assn.tank blkP (Cs.length * (NB * pwBlk sI sQ)) =
      Assn.tank (blkP + 0 * (NB * pwBlk sI sQ)) ((Cs.length - 0) * (NB * pwBlk sI sQ)) by simp)
  sep_for (fun i (t : List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ ×
      ℕ × ℕ × ℕ) => ⟨[L.descP, aP, A.length, Cs.length, enP, foP, k, fP, tP, stP, hP, sI, sQ,
        blkP, NB * pwBlk sI sQ, t.1.length, A.length + t.1.flatten.length,
        blkP + i * (NB * pwBlk sI sQ), i, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1,
        t.2.2.2.2.2.2.2.2.2.2.2],
      i ≤ Cs.length ∧ KpInv S.toHGraph R s k M A (t.1 ++ Cs.drop i) ∧
        (∀ E ∈ t.1, S.toHGraph.IsKWellLinked k E.toFinset) ∧
        t.1.flatten.Perm (Cs.take i).flatten ∧ t.1.length + t.2.2.2.2.1.length = fo.length ∧
        t.2.1.length = F.length ∧ t.2.2.1.length = T.length ∧ t.2.2.2.1.length = stk.length,
      (Cs.length - i) * kpRefTurn (S.toHGraph.lam A.toFinset) r M + 10,
      [hgAssn L S, Assn.list aP (A ++ (t.1.flatten ++ ((Cs.drop i).flatten ++ rest))),
        Assn.list enP en, Assn.list foP (pwEnds A.length t.1 ++ t.2.2.2.2.1),
        Assn.list fP t.2.1, Assn.list tP t.2.2.1, Assn.list stP t.2.2.2.1,
        hP ↦ t.2.2.2.2.2.1, hP + 1 ↦ t.2.2.2.2.2.2.1, hP + 2 ↦ t.2.2.2.2.2.2.2.1,
        hP + 3 ↦ t.2.2.2.2.2.2.2.2.1,
        Assn.tank (blkP + i * (NB * pwBlk sI sQ)) ((Cs.length - i) * (NB * pwBlk sI sQ))]⟩)
    with ⟨Es, F1, T1, stk1, Z1, w0, w1, w2', w3, e0, n0, c0⟩
  · -- one class
    have hI : KpInv S.toHGraph R s k M A (Es ++ Cs.drop i) := hinv_1
    have hdrop : Cs.drop i = Cs[i] :: Cs.drop (i + 1) := List.drop_eq_getElem_cons hhi
    have htake : Cs.take (i + 1) = Cs.take i ++ [Cs[i]] := List.take_succ_eq_append_getElem hhi
    generalize hCdef : Cs[i] = C at hdrop htake
    have hI2 : KpInv S.toHGraph R s k M A (Es ++ C :: Cs.drop (i + 1)) := by
      rw [← hdrop]; exact hI
    have hCmem : C ∈ Es ++ C :: Cs.drop (i + 1) := by simp
    have hEsl : Es.flatten.length = (Cs.take i).flatten.length := hinv_3.length_eq
    have htakel : (Cs.take (i + 1)).flatten.length = (Cs.take i).flatten.length + C.length := by
      rw [htake, List.flatten_append, List.length_append, List.flatten_singleton]
    have hsplit : Cs.flatten.length =
        (Cs.take i).flatten.length + (C.length + (Cs.drop (i + 1)).flatten.length) := by
      conv_lhs => rw [← List.take_append_drop i Cs, hdrop]
      simp only [List.flatten_append, List.flatten_cons, List.length_append]
    have hCM : C.length ≤ M := hI2.len C hCmem
    have hCne : C ≠ [] := hI2.ne C hCmem
    have hEsle : Es.length ≤ Es.flatten.length := kp_length_le_flatten fun E hE =>
      hI.ne E (List.mem_append_left _ hE)
    have hCs1 : i + 1 ≤ Cs.length := hhi
    have hei : en[i]'(by wr_omega) = A.length + (Cs.take (i + 1)).flatten.length := by
      have h1 := pwEnds_getD A.length Cs hhi
      rw [← hen, List.getD_eq_getElem _ _ (by rw [List.length_take]; wr_omega),
        List.getElem_take] at h1
      exact h1
    -- the context of Lemma 9.6 on `C`
    have hCnd : C.Nodup := by
      have h := hI2.nodup
      simp only [List.flatten_append, List.flatten_cons] at h
      exact ((h.sublist (List.sublist_append_right A _)).sublist
        (List.sublist_append_right _ _)).sublist (List.sublist_append_left _ _)
    have hCsub : ∀ e ∈ C, e ∈ S.toHGraph.edges := fun e he =>
      (S.toHGraph.edgesIn_subset R) (hI2.sub e (List.mem_flatten.mpr ⟨C, hCmem, he⟩))
    have hCrk : ∀ e ∈ C, (S.toHGraph.inc e).card ≤ r := fun e he => hrk e (hCsub e he)
    have hsI' := lsSumInc_le_mul S.toHGraph hCrk
    have hsQ' := lsSumSq_le_mul S.toHGraph hCrk
    have hrM : r * C.length ≤ r * M := Nat.mul_le_mul_left r hCM
    have hrrM : r * r * C.length ≤ r * r * M := Nat.mul_le_mul_left (r * r) hCM
    have hctx : PwCtx w L S C r sI sQ :=
      ⟨hV, hCnd, hCsub, hCrk, by wr_omega, by wr_omega, by wr_omega, hw2, hdesc, hvD, hvM, heH, hiV,
        heiN⟩
    have hlamC : S.toHGraph.lam C.toFinset ≤ S.toHGraph.lam A.toFinset := hI2.lam_le hCmem
    have hNBC : 2 * 2 ^ S.toHGraph.lam C.toFinset ≤ NB :=
      le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hlamC)) hNB
    have hcost : kpRefOneCost (S.toHGraph.lam C.toFinset) r C.length ≤
        kpRefOneCost (S.toHGraph.lam A.toFinset) r M := kpRefOneCost_mono hlamC hCM
    have hbi : (i + 1) * (NB * pwBlk sI sQ) ≤ Cs.length * (NB * pwBlk sI sQ) :=
      Nat.mul_le_mul_right _ hCs1
    have hbs : (i + 1) * (NB * pwBlk sI sQ) = i * (NB * pwBlk sI sQ) + NB * pwBlk sI sQ :=
      Nat.succ_mul _ _
    have hcr : (Cs.length - i) * kpRefTurn (S.toHGraph.lam A.toFinset) r M =
        (Cs.length - (i + 1)) * kpRefTurn (S.toHGraph.lam A.toFinset) r M +
          kpRefTurn (S.toHGraph.lam A.toFinset) r M := by
      rw [show Cs.length - i = Cs.length - (i + 1) + 1 by wr_omega, Nat.succ_mul]
    have htk : (Cs.length - i) * (NB * pwBlk sI sQ) =
        NB * pwBlk sI sQ + (Cs.length - (i + 1)) * (NB * pwBlk sI sQ) := by
      rw [show Cs.length - i = Cs.length - (i + 1) + 1 by wr_omega, Nat.succ_mul, Nat.add_comm]
    have hAl : (A ++ Es.flatten).length = A.length + Es.flatten.length := List.length_append ..
    have hYl : ((Cs.drop (i + 1)).flatten ++ rest).length =
        (Cs.drop (i + 1)).flatten.length + rest.length := List.length_append ..
    sep_step
    sep_step
    sep_apply (show Assn.list aP (A ++ (Es.flatten ++ ((Cs.drop i).flatten ++ rest))) =
        Assn.list aP ((A ++ Es.flatten) ++ (C ++ ((Cs.drop (i + 1)).flatten ++ rest))) by
      rw [hdrop]; simp only [List.flatten_cons, List.append_assoc])
    sep_apply (show Assn.tank (blkP + i * (NB * pwBlk sI sQ))
        ((Cs.length - i) * (NB * pwBlk sI sQ)) =
        Assn.tank (blkP + i * (NB * pwBlk sI sQ)) (NB * pwBlk sI sQ) *
          Assn.tank (blkP + i * (NB * pwBlk sI sQ) + NB * pwBlk sI sQ)
            ((Cs.length - (i + 1)) * (NB * pwBlk sI sQ)) by rw [htk, tank_add])
    have hnC : n = C.length := by rw [hn, hei]; wr_omega
    subst hnC
    rw [← hAl, show Es.length = (pwEnds A.length Es).length by simp]
    have hZC : C.length ≤ Z1.length := by wr_omega
    have haP' : aP + ((A ++ Es.flatten).length + C.length +
        ((Cs.drop (i + 1)).flatten ++ rest).length) < 2 ^ w := by wr_omega
    have hfoP' : foP + ((pwEnds A.length Es).length + Z1.length) < 2 ^ w := by simp; wr_omega
    have hb' : blkP + i * (NB * pwBlk sI sQ) + NB * pwBlk sI sQ < 2 ^ w := by wr_omega
    sep_step from (⟨L, S, A ++ Es.flatten, C, (Cs.drop (i + 1)).flatten ++ rest,
      pwEnds A.length Es, Z1, F1, T1, stk1, r, NB⟩ : KpOneIn)
    sep_apply (show Assn.list aP (A ++ Es.flatten ++ (D.flatten ++ ((Cs.drop (i + 1)).flatten ++
        rest))) = Assn.list aP (A ++ ((Es ++ D).flatten ++ ((Cs.drop (i + 1)).flatten ++ rest))) by
      simp only [List.flatten_append, List.append_assoc])
    sep_apply (show Assn.list foP (pwEnds A.length Es ++ (pwEnds (A ++ Es.flatten).length D ++ Z'))
        = Assn.list foP (pwEnds A.length (Es ++ D) ++ Z') by
      rw [pwEnds_append, hAl, List.append_assoc])
    sep_apply (show Assn.tank (blkP + i * (NB * pwBlk sI sQ) + NB * pwBlk sI sQ)
        ((Cs.length - (i + 1)) * (NB * pwBlk sI sQ)) =
        Assn.tank (blkP + (i + 1) * (NB * pwBlk sI sQ))
        ((Cs.length - (i + 1)) * (NB * pwBlk sI sQ)) by rw [hbs, Nat.add_assoc])
    sep_step
    sep_step
    sep_step
    · have hkey : ((Cs.length : ℤ) - (i : ℤ)) *
          ((kpRefTurn (S.toHGraph.lam A.toFinset) r M : ℕ) : ℤ) =
          ((Cs.length : ℤ) - ((i + 1 : ℕ) : ℤ)) *
            ((kpRefTurn (S.toHGraph.lam A.toFinset) r M : ℕ) : ℤ) +
          ((kpRefTurn (S.toHGraph.lam A.toFinset) r M : ℕ) : ℤ) := by push_cast; ring
      have hT : kpRefTurn (S.toHGraph.lam A.toFinset) r M =
          kpRefOneCost (S.toHGraph.lam A.toFinset) r M + 60 := rfl
      wr_omega
    · rw [List.flatten_append, List.length_append, h_1.length_eq, hEsl, ← htakel]
      exact hei
    · exact hI2.refine h_1 h_2 h_4 h_5 h_6 h_7
    · intro E hE
      rcases List.mem_append.mp hE with hE | hE
      · exact hinv_2 E hE
      · exact h_3 E hE
    · rw [htake, List.flatten_append, List.flatten_append, List.flatten_singleton]
      exact hinv_3.append h_1
  · -- after the loop
    have hI : KpInv S.toHGraph R s k M A Es := by
      have h := hinv_1
      rw [List.drop_length, List.append_nil] at h
      exact h
    have hP : Es.flatten.Perm Cs.flatten := by
      have h := hinv_3
      rw [List.take_length] at h
      exact h
    sep_apply (show Assn.list aP (A ++ (Es.flatten ++ ((Cs.drop Cs.length).flatten ++ rest))) =
        Assn.list aP (A ++ (Es.flatten ++ rest)) by simp)
    have hfo' : (pwEnds A.length Es ++ Z1).take Es.length = pwEnds A.length Es :=
      List.take_left' (by simp)
    have hfol : (pwEnds A.length Es ++ Z1).length = fo.length := by simp; wr_omega
    sep_run
  · have h1 : ((kpRefineCost Cs.length (S.toHGraph.lam A.toFinset) r M : ℕ) : ℤ) =
        (Cs.length : ℤ) * ((kpRefTurn (S.toHGraph.lam A.toFinset) r M : ℕ) : ℤ) +
          10 * Cs.length + 30 := by
      unfold kpRefineCost; push_cast; ring
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
    rw [h1]
    push_cast
    wr_omega
  · simp

end MinorDecomp
