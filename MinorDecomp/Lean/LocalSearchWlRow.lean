module

public import MinorDecomp.Lean.LocalSearchBip
import MinorDecomp.Wram.FastArithHook

/-!
# One row of the search of Korhonen's Lemma 7.2

Lemma 7.2 (`lem:algffwl`) runs the search of Lemma 7.1 for all
`b₁ < min(λ(A), k)` and `b₂ < λ(A)`, and keeps a bipartition with the least `b₁ + b₂`. To find
the least sum, the program tries the sums `s = 0, 1, 2, …` in order. For one sum `s`, the program
`lsWlRow` tries the pairs `(b₁, s - b₁)` for `b₁ = 0, 1, …, k₁ - 1`, where `k₁ = min(λ(A), k)`,
and stops at the first pair that has a bipartition.

The search areas are those of `lsBipCore`. The structure `LsWlIn` holds the setting and the old
contents of the areas.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The input of the search of Lemma 7.2: the setting of `lsBipCore` without the bounds. -/
structure LsWlIn where
  L : HGLayout
  S : HGState
  vMark : List ℕ
  A : List ℕ
  H : Graph
  I : List ℕ
  D₀ : List ℕ
  mA : List ℕ
  mB : List ℕ
  mV : List ℕ
  cM : List ℕ
  F : List ℕ
  R : ℕ

/-- The pairs `(b₁, b₂)` with `b₁ < k₁`, `b₂ < β`, and `b₁ + b₂ < s` have no bipartition. -/
def LsBelow (G : HGraph ℕ ℕ) (A : List ℕ) (k₁ β s : ℕ) : Prop :=
  ∀ b₁ < k₁, ∀ b₂ < β, b₁ + b₂ < s → ¬ LsHasBip G A.toFinset b₁ b₂

/-- The facts at the top of the loop of `lsWlRow`, after the values `b₁ < j` have been tried. -/
structure LsRowInv (x : LsWlIn) (k₁ s found j : ℕ) (D cA cB cV cM F : List ℕ) : Prop where
  le : j ≤ k₁
  lenD : D.length = x.I.length
  lenA : cA.length = x.H.n
  lenB : cB.length = x.H.n
  lenV : cV.length = x.H.n
  lenM : cM.length = x.H.n
  lenF : F.length = x.A.length
  flag : found = 0 ∨ found = 1
  hit : found = 1 → ∃ b₁ < k₁, b₁ ≤ s ∧ s - b₁ < x.I.length ∧
    LsBipOk x.S.toHGraph x.A F b₁ (s - b₁)
  miss : found = 0 → ∀ b₁ < j, ∀ b₂ < x.I.length, b₁ + b₂ = s →
    ¬ LsHasBip x.S.toHGraph x.A.toFinset b₁ b₂

/-- Try the pairs `(b₁, s - b₁)` for `b₁ < k₁` with `b₁ ≤ s` and `s - b₁ < β`, and stop at the
first one with a bipartition. Return `1` when one is found. -/
wram_def lsWlRow (coreP : ℕ)
    (idxP, digP, beta, mA, mB, mV, o, b, e, n, s, k1, h, descP, aPtr, aLen, cP, fP) {
  found := 0
  b1 := 0
  while b1 < k1 {
    if found == 0 {
      b2 := s - b1
      if b1 + b2 == s {
        if b2 < beta {
          t := coreP(idxP, digP, beta, mA, mB, mV, o, b, e, n, b1, b2, h, descP, aPtr, aLen,
            cP, fP)
          if t == 1 { found := 1 }
        }
      }
    }
    b1 := b1 + 1
  }
  return found
}

/-- The cost of one turn of the loop of `lsWlRow`. -/
def lsRowStep (S : HGState) (A : List ℕ) (H : Graph) (β : ℕ) : ℕ :=
  lsCoreCost S A H β + 60

/-- The cost of `lsWlRow`. -/
def lsRowCost (S : HGState) (A : List ℕ) (H : Graph) (β k₁ : ℕ) : ℕ :=
  k₁ * lsRowStep S A H β + 30

/-- The spec of `lsWlRow`. The input is `(x, s, k₁)`. -/
def lsWlRowSpec (w : ℕ) : Spec (LsWlIn × ℕ × ℕ) where
  pre := fun (x, s, k₁) args =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (aPtr : ℕ) (cP : ℕ) (fP : ℕ),
      ⌜args = [idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, s, k₁, h, x.L.descP,
          aPtr, x.A.length, cP, fP] ∧
        LsSetting x.S x.vMark x.A x.H x.I ∧ x.D₀.length = x.I.length ∧
        x.mA.length = x.H.n ∧ x.mB.length = x.H.n ∧ x.mV.length = x.H.n ∧
        x.cM.length = x.H.n ∧ x.F.length = x.A.length ∧ k₁ ≤ x.I.length ∧
        x.I.length + 1 < 2 ^ w ∧
        h + Flow.flowSpace x.H.n < 2 ^ w ∧ 15 < 2 ^ w ∧
        x.L.descP + 13 < 2 ^ w ∧ x.L.vMarkP + x.S.capV < 2 ^ w ∧
        x.L.eIncHeadP + x.S.capE < 2 ^ w ∧ x.L.incVP + x.S.capI < 2 ^ w ∧
        x.L.eiNextP + x.S.capI < 2 ^ w⌝ *
      hgAssn x.L { x.S with vMark := x.vMark } * Wram.incAssn o b e x.H *
      Assn.list idxP x.I * Assn.list digP x.D₀ *
      Assn.list mAP x.mA * Assn.list mBP x.mB * Assn.list mVP x.mV *
      Assn.list aPtr x.A * Assn.list cP x.cM * Assn.list fP x.F *
      Assn.list h (List.replicate (Flow.flowSpace x.H.n) 0) *
      Assn.tank (h + Flow.flowSpace x.H.n) x.R
  post := fun (x, s, k₁) args v =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (aPtr : ℕ) (cP : ℕ) (fP : ℕ) (D : List ℕ) (cA : List ℕ) (cB : List ℕ) (cV : List ℕ)
      (cM' : List ℕ) (F' : List ℕ),
      ⌜args = [idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, s, k₁, h, x.L.descP,
          aPtr, x.A.length, cP, fP] ∧
        D.length = x.I.length ∧ cA.length = x.H.n ∧ cB.length = x.H.n ∧ cV.length = x.H.n ∧
        cM'.length = x.H.n ∧ F'.length = x.A.length ∧
        (v = 1 → ∃ b₁ < k₁, b₁ ≤ s ∧ s - b₁ < x.I.length ∧
          LsBipOk x.S.toHGraph x.A F' b₁ (s - b₁)) ∧
        (v ≠ 1 → v = 0 ∧ ∀ b₁ < k₁, ∀ b₂ < x.I.length, b₁ + b₂ = s →
          ¬ LsHasBip x.S.toHGraph x.A.toFinset b₁ b₂)⌝ *
      hgAssn x.L { x.S with vMark := x.vMark } * Wram.incAssn o b e x.H *
      Assn.list idxP x.I * Assn.list digP D *
      Assn.list mAP cA * Assn.list mBP cB * Assn.list mVP cV *
      Assn.list aPtr x.A * Assn.list cP cM' * Assn.list fP F' *
      Assn.list h (List.replicate (Flow.flowSpace x.H.n) 0) *
      Assn.tank (h + Flow.flowSpace x.H.n) x.R

theorem lsWlRow_meets {w : ℕ} {p : Program} {f coreP : ℕ}
    (hp : p.procs[f]? = some (lsWlRow coreP))
    (hcore : Meets w p coreP ((lsBipCoreSpec w).withCost fun x _ =>
      lsCoreCost x.S x.A x.H x.I.length)) :
    Meets w p f ((lsWlRowSpec w).withCost fun x _ =>
      lsRowCost x.1.S x.1.A x.1.H x.1.I.length x.2.2) := by
  sep_enter ⟨x, s, k₁⟩ with hset hD₀ hlA hlB hlV hlM hlF hk₁ hI1 hhw hw15 hdesc hvM heH hiV heiN
  sep_step
  sep_step
  wr_set C := lsRowStep x.S x.A x.H x.I.length
  -- Registers: [idxP, digP, beta, mA, mB, mV, o, b, e, n, s, k1, h, descP, aPtr, aLen, cP, fP,
  --   found, b1, b2, t]
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
    (⟨[idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, s, k₁, h, x.L.descP, aPtr,
        x.A.length, cP, fP, q.1, q.2.1, q.2.2.1, q.2.2.2.1],
      LsRowInv x k₁ s q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2,
      (k₁ - q.2.1) * C + 20,
      [hgAssn x.L { x.S with vMark := x.vMark }, Wram.incAssn o b e x.H, Assn.list idxP x.I,
       Assn.list digP q.2.2.2.2.1, Assn.list mAP q.2.2.2.2.2.1, Assn.list mBP q.2.2.2.2.2.2.1,
       Assn.list mVP q.2.2.2.2.2.2.2.1, Assn.list aPtr x.A,
       Assn.list cP q.2.2.2.2.2.2.2.2.1, Assn.list fP q.2.2.2.2.2.2.2.2.2,
       Assn.list h (List.replicate (Flow.flowSpace x.H.n) 0),
       Assn.tank (h + Flow.flowSpace x.H.n) x.R]⟩ : SInv))
    (fun q => k₁ - q.2.1)
    from (0, 0, 0, 0, x.D₀, x.mA, x.mB, x.mV, x.cM, x.F)
    with ⟨found, j, b2, t, D, cA, cB, cV, cM, F⟩
  · have hj : j < k₁ := by assumption
    have hle := hinv.le
    have hkey : ((k₁ : ℤ) - (j : ℤ)) * (C : ℤ) = ((k₁ : ℤ) - ((j + 1 : ℕ) : ℤ)) * C + C := by
      push_cast; ring
    have hnn : 0 ≤ ((k₁ : ℤ) - ((j + 1 : ℕ) : ℤ)) * C :=
      mul_nonneg (by push_cast; wr_omega) (by positivity)
    have hCdef : C = lsCoreCost x.S x.A x.H x.I.length + 60 := rfl
    sep_step
    · have hf : found = 0 := by assumption
      sep_step
      sep_step
      sep_step
      · have hjs : j ≤ s := by wr_omega
        have hlenD := hinv.lenD
        have hlenA := hinv.lenA
        have hlenB := hinv.lenB
        have hlenV := hinv.lenV
        have hlenM := hinv.lenM
        have hlenF := hinv.lenF
        sep_step
        · have hb2 : s - j < x.I.length := by assumption
          sep_step
          sep_step from (⟨x.L, x.S, x.vMark, x.A, x.H, x.I, D, cA, cB, cV, cM, F, j, s - j, x.R⟩ :
            LsCoreIn)
          have hv1 : t_1 = 1 → LsBipOk x.S.toHGraph x.A F' j (s - j) := by assumption
          have hv0 : t_1 ≠ 1 → t_1 = 0 ∧ ¬ LsHasBip x.S.toHGraph x.A.toFinset j (s - j) := by
            assumption
          have hl1 : D_1.length = x.I.length := by assumption
          have hl2 : cA_1.length = x.H.n := by assumption
          have hl3 : cB_1.length = x.H.n := by assumption
          have hl4 : cV_1.length = x.H.n := by assumption
          have hl5 : cM'.length = x.H.n := by assumption
          have hl6 : F'.length = x.A.length := by assumption
          sep_step
          · have ht : t_1 = 1 := by assumption
            sep_step
            sep_step
            all_goals first
              | wr_omega
              | exact ⟨by wr_omega, hl1, hl2, hl3, hl4, hl5, hl6, Or.inr rfl,
                  fun _ => ⟨j, hj, hjs, hb2, hv1 ht⟩, fun h => absurd h (by norm_num)⟩
          · have ht : t_1 ≠ 1 := by assumption
            sep_step
            sep_step
            all_goals first
              | wr_omega
              | exact ⟨by wr_omega, hl1, hl2, hl3, hl4, hl5, hl6, hinv.flag,
                  fun h => absurd (hf.symm.trans h) (by norm_num),
                  fun _ b₁ hb₁ b₂ hb₂ hsum => by
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hb₁ with hlt | rfl
                    · exact hinv.miss hf b₁ hlt b₂ hb₂ hsum
                    · have hb : b₂ = s - b₁ := by wr_omega
                      subst hb
                      exact (hv0 ht).2⟩
        · have hb2 : x.I.length ≤ s - j := by wr_omega
          sep_step
          sep_step
          all_goals first
            | wr_omega
            | exact ⟨by wr_omega, hlenD, hlenA, hlenB, hlenV, hlenM, hlenF, hinv.flag,
                fun h => absurd (hf.symm.trans h) (by norm_num),
                fun _ b₁ hb₁ b₂ hb₂ hsum => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hb₁ with hlt | rfl
                  · exact hinv.miss hf b₁ hlt b₂ hb₂ hsum
                  · wr_omega⟩
      · have hjs : s < j := by wr_omega
        sep_step
        sep_step
        all_goals first
          | wr_omega
          | exact ⟨by wr_omega, hinv.lenD, hinv.lenA, hinv.lenB, hinv.lenV, hinv.lenM, hinv.lenF,
              hinv.flag, fun h => absurd (hf.symm.trans h) (by norm_num),
              fun _ b₁ hb₁ b₂ hb₂ hsum => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hb₁ with hlt | rfl
                · exact hinv.miss hf b₁ hlt b₂ hb₂ hsum
                · wr_omega⟩
    · have hf : found ≠ 0 := by assumption
      have hf1 : found = 1 := hinv.flag.resolve_left hf
      sep_step
      sep_step
      all_goals first
        | wr_omega
        | exact ⟨by wr_omega, hinv.lenD, hinv.lenA, hinv.lenB, hinv.lenV, hinv.lenM, hinv.lenF,
            hinv.flag, hinv.hit, fun h => absurd h hf⟩
  · have hj : j = k₁ := by have := hinv.le; wr_omega
    subst hj
    have hflag := hinv.flag
    have hhit := hinv.hit
    have hmiss := hinv.miss
    sep_run
    all_goals first
      | exact hinv.lenD
      | exact hinv.lenA
      | exact hinv.lenB
      | exact hinv.lenV
      | exact hinv.lenM
      | exact hinv.lenF
      | exact fun h => ⟨hflag.resolve_right h, hmiss (hflag.resolve_right h)⟩
  · have hCC : (C : ℤ) = (lsRowStep x.S x.A x.H x.I.length : ℤ) := rfl
    unfold lsRowCost
    push_cast
    simp only [sub_zero]
    rw [hCC]
    wr_omega
  · exact ⟨Nat.zero_le _, hD₀, hlA, hlB, hlV, hlM, hlF, Or.inl rfl,
      fun h => absurd h (by norm_num), fun _ b₁ hb => absurd hb (Nat.not_lt_zero _)⟩

end MinorDecomp
