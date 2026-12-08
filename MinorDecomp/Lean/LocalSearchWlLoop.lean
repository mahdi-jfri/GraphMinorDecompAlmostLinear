module

public import MinorDecomp.Lean.LocalSearchWlRow
import MinorDecomp.Wram.FastArithHook

/-!
# The search of Korhonen's Lemma 7.2

Lemma 7.2 (`lem:algffwl`): given `A ⊆ E(G)` and `k`, either conclude
that `A` is `k`-well-linked, or return a bipartition `(B₁, B₂)` of `A` with
`λ(B₁) < min(λ(A), k)` and `λ(B₂) < λ(A)` such that `B̄₁` and `B̄₂` are linked into `Ā`.

Korhonen runs Lemma 7.1 for all `b₁ < min(λ(A), k)` and `b₂ < λ(A)` and keeps a bipartition with
the least `b₁ + b₂`. The program `lsWlLoop` does this with the sums `s = 0, 1, …` in order: for
each `s` it runs `lsWlRow`, and it stops trying at the first row with a bipartition. The
bipartition found then has the least sum, so it is linked by Lemma 6.6
(`nonKWLWitness_minSum_linked`). When no row has a bipartition, `A` is `k`-well-linked by
`isKWellLinked_iff_no_nonKWLWitness`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The two outcomes -/

/-- The flags `F` give the output of Lemma 7.2: `B₁` (the flagged hyperedges) and `B₂ = A \ B₁`
form a non-`k`-well-linkedness witness, and `B̄₁` and `B̄₂` are linked into `Ā`. -/
def LsWlOut (G : HGraph ℕ ℕ) (A F : List ℕ) (k : ℕ) : Prop :=
  G.IsNonKWLWitness k A.toFinset (lsFlagged A F) (A.toFinset \ lsFlagged A F) ∧
    G.IsLinkedInto (G.compl (lsFlagged A F)) (G.compl A.toFinset) ∧
    G.IsLinkedInto (G.compl (A.toFinset \ lsFlagged A F)) (G.compl A.toFinset)

/-- A bipartition found at the sum `s`, when all smaller sums have none, is the output of
Lemma 7.2. -/
lemma ls_wlOut_of_hit {G : HGraph ℕ ℕ} {A F : List ℕ} {k β s b₁ : ℕ}
    (hA : A.toFinset ⊆ G.edges) (hβ : β = G.lam A.toFinset) (hb : b₁ < min β k)
    (hbs : b₁ ≤ s) (hs : s - b₁ < β) (hok : LsBipOk G A F b₁ (s - b₁))
    (hbel : LsBelow G A (min β k) β s) : LsWlOut G A F k := by
  subst hβ
  have hsub := lsFlagged_subset A F
  have h1 := hok.1
  have h2 := hok.2
  have hw : G.IsNonKWLWitness k A.toFinset (lsFlagged A F) (A.toFinset \ lsFlagged A F) :=
    ⟨Finset.union_sdiff_of_subset hsub, Finset.disjoint_sdiff, by wr_omega, by wr_omega⟩
  refine ⟨hw, HGraph.nonKWLWitness_minSum_linked hA hw ?_⟩
  intro b₁' hb₁' b₂' hb₂' hex
  by_contra hlt
  exact hbel b₁' hb₁' b₂' hb₂' (by wr_omega) hex

/-- When no pair with `b₁ < min(λ(A), k)` and `b₂ < λ(A)` has a bipartition, `A` is
`k`-well-linked. -/
lemma ls_kwl_of_below {G : HGraph ℕ ℕ} {A : List ℕ} {k β : ℕ} (hβ : β = G.lam A.toFinset)
    (hbel : LsBelow G A (min β k) β (min β k + β)) : G.IsKWellLinked k A.toFinset := by
  rw [HGraph.isKWellLinked_iff_no_nonKWLWitness]
  rintro ⟨B₁, B₂, hu, hd, h1, h2⟩
  subst hβ
  exact hbel _ h1 _ h2 (by wr_omega) ⟨B₁, B₂, hu, hd, le_rfl, le_rfl⟩

/-! ## The loop over the sums -/

/-- The facts at the top of the loop of `lsWlLoop`, after the sums below `s` have been tried. -/
structure LsLoopInv (x : LsWlIn) (k₁ found s : ℕ) (D cA cB cV cM F : List ℕ) : Prop where
  le : s ≤ k₁ + x.I.length
  lenD : D.length = x.I.length
  lenA : cA.length = x.H.n
  lenB : cB.length = x.H.n
  lenV : cV.length = x.H.n
  lenM : cM.length = x.H.n
  lenF : F.length = x.A.length
  flag : found = 0 ∨ found = 1
  hit : found = 1 → ∃ s' b₁, b₁ < k₁ ∧ b₁ ≤ s' ∧ s' - b₁ < x.I.length ∧
    LsBipOk x.S.toHGraph x.A F b₁ (s' - b₁) ∧ LsBelow x.S.toHGraph x.A k₁ x.I.length s'
  miss : found = 0 → LsBelow x.S.toHGraph x.A k₁ x.I.length s

/-- Lemma 7.2 on the search areas: try the sums `s < k₁ + β` in order, where `k₁ = min(β, k)`,
and stop trying at the first one with a bipartition. Return `1` when one is found. -/
wram_def lsWlLoop (rowP : ℕ)
    (idxP, digP, beta, mA, mB, mV, o, b, e, n, kk, h, descP, aPtr, aLen, cP, fP) {
  k1 := beta - (beta - kk)
  smax := k1 + beta
  found := 0
  s := 0
  while s < smax {
    if found == 0 {
      found := rowP(idxP, digP, beta, mA, mB, mV, o, b, e, n, s, k1, h, descP, aPtr, aLen, cP, fP)
    }
    s := s + 1
  }
  return found
}

/-- The cost of one turn of the loop of `lsWlLoop`. -/
def lsLoopStep (S : HGState) (A : List ℕ) (H : Graph) (β k : ℕ) : ℕ :=
  lsRowCost S A H β (min β k) + 40

/-- The cost of `lsWlLoop`: `min(β, k) + β` rows. -/
def lsLoopCost (S : HGState) (A : List ℕ) (H : Graph) (β k : ℕ) : ℕ :=
  (min β k + β) * lsLoopStep S A H β k + 40

/-- The spec of `lsWlLoop`. The input is `(x, k)`. -/
def lsWlLoopSpec (w : ℕ) : Spec (LsWlIn × ℕ) where
  pre := fun (x, k) args =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (aPtr : ℕ) (cP : ℕ) (fP : ℕ),
      ⌜args = [idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, k, h, x.L.descP,
          aPtr, x.A.length, cP, fP] ∧
        LsSetting x.S x.vMark x.A x.H x.I ∧ x.I.length = x.S.toHGraph.lam x.A.toFinset ∧
        x.D₀.length = x.I.length ∧
        x.mA.length = x.H.n ∧ x.mB.length = x.H.n ∧ x.mV.length = x.H.n ∧
        x.cM.length = x.H.n ∧ x.F.length = x.A.length ∧
        x.I.length + x.I.length + 1 < 2 ^ w ∧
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
  post := fun (x, k) args v =>
    ⨆ (idxP : ℕ) (digP : ℕ) (mAP : ℕ) (mBP : ℕ) (mVP : ℕ) (o : ℕ) (b : ℕ) (e : ℕ) (h : ℕ)
      (aPtr : ℕ) (cP : ℕ) (fP : ℕ) (D : List ℕ) (cA : List ℕ) (cB : List ℕ) (cV : List ℕ)
      (cM' : List ℕ) (F' : List ℕ),
      ⌜args = [idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, k, h, x.L.descP,
          aPtr, x.A.length, cP, fP] ∧
        D.length = x.I.length ∧ cA.length = x.H.n ∧ cB.length = x.H.n ∧ cV.length = x.H.n ∧
        cM'.length = x.H.n ∧ F'.length = x.A.length ∧
        (v = 1 → LsWlOut x.S.toHGraph x.A F' k) ∧
        (v ≠ 1 → v = 0 ∧ x.S.toHGraph.IsKWellLinked k x.A.toFinset)⌝ *
      hgAssn x.L { x.S with vMark := x.vMark } * Wram.incAssn o b e x.H *
      Assn.list idxP x.I * Assn.list digP D *
      Assn.list mAP cA * Assn.list mBP cB * Assn.list mVP cV *
      Assn.list aPtr x.A * Assn.list cP cM' * Assn.list fP F' *
      Assn.list h (List.replicate (Flow.flowSpace x.H.n) 0) *
      Assn.tank (h + Flow.flowSpace x.H.n) x.R

theorem lsWlLoop_meets {w : ℕ} {p : Program} {f rowP : ℕ}
    (hp : p.procs[f]? = some (lsWlLoop rowP))
    (hrow : Meets w p rowP ((lsWlRowSpec w).withCost fun x _ =>
      lsRowCost x.1.S x.1.A x.1.H x.1.I.length x.2.2)) :
    Meets w p f ((lsWlLoopSpec w).withCost fun x _ =>
      lsLoopCost x.1.S x.1.A x.1.H x.1.I.length x.2) := by
  sep_enter ⟨x, k⟩ with hset hβ hD₀ hlA hlB hlV hlM hlF hI2 hhw hw15 hdesc hvM heH hiV heiN
  sep_step
  sep_step
  sep_step
  sep_step
  have hk1' : k1 = min x.I.length k := by wr_omega
  subst hk1' hsmax
  wr_set k₁ := min x.I.length k
  have hk₁ : k₁ ≤ x.I.length := min_le_left _ _
  have hI1 : x.I.length + 1 < 2 ^ w := by wr_omega
  wr_set C := lsLoopStep x.S x.A x.H x.I.length k
  -- Registers: [idxP, digP, beta, mA, mB, mV, o, b, e, n, kk, h, descP, aPtr, aLen, cP, fP,
  --   k1, smax, found, s]
  sep_while (fun (q : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) =>
    (⟨[idxP, digP, x.I.length, mAP, mBP, mVP, o, b, e, x.H.n, k, h, x.L.descP, aPtr,
        x.A.length, cP, fP, k₁, k₁ + x.I.length, q.1, q.2.1],
      LsLoopInv x k₁ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1
        q.2.2.2.2.2.2.2,
      (k₁ + x.I.length - q.2.1) * C + 20,
      [hgAssn x.L { x.S with vMark := x.vMark }, Wram.incAssn o b e x.H, Assn.list idxP x.I,
       Assn.list digP q.2.2.1, Assn.list mAP q.2.2.2.1, Assn.list mBP q.2.2.2.2.1,
       Assn.list mVP q.2.2.2.2.2.1, Assn.list aPtr x.A,
       Assn.list cP q.2.2.2.2.2.2.1, Assn.list fP q.2.2.2.2.2.2.2,
       Assn.list h (List.replicate (Flow.flowSpace x.H.n) 0),
       Assn.tank (h + Flow.flowSpace x.H.n) x.R]⟩ : SInv))
    (fun q => k₁ + x.I.length - q.2.1)
    from (0, 0, x.D₀, x.mA, x.mB, x.mV, x.cM, x.F)
    with ⟨found, j, D, cA, cB, cV, cM, F⟩
  · have hj : j < k₁ + x.I.length := by assumption
    have hle := hinv.le
    have hkey : ((k₁ : ℤ) + (x.I.length : ℤ) - (j : ℤ)) * (C : ℤ) =
        ((k₁ : ℤ) + (x.I.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * C + C := by
      push_cast; ring
    have hnn : 0 ≤ ((k₁ : ℤ) + (x.I.length : ℤ) - ((j + 1 : ℕ) : ℤ)) * C :=
      mul_nonneg (by push_cast; wr_omega) (by positivity)
    have hCdef : C = lsRowCost x.S x.A x.H x.I.length k₁ + 40 := rfl
    have hlenD := hinv.lenD
    have hlenA := hinv.lenA
    have hlenB := hinv.lenB
    have hlenV := hinv.lenV
    have hlenM := hinv.lenM
    have hlenF := hinv.lenF
    sep_step
    · have hf : found = 0 := by assumption
      sep_step from ((⟨x.L, x.S, x.vMark, x.A, x.H, x.I, D, cA, cB, cV, cM, F, x.R⟩ : LsWlIn),
        j, k₁)
      have hv1 : found_1 = 1 → ∃ b₁ < k₁, b₁ ≤ j ∧ j - b₁ < x.I.length ∧
          LsBipOk x.S.toHGraph x.A F' b₁ (j - b₁) := by assumption
      have hv0 : found_1 ≠ 1 → found_1 = 0 ∧ ∀ b₁ < k₁, ∀ b₂ < x.I.length, b₁ + b₂ = j →
          ¬ LsHasBip x.S.toHGraph x.A.toFinset b₁ b₂ := by assumption
      have hl1 : D_1.length = x.I.length := by assumption
      have hl2 : cA_1.length = x.H.n := by assumption
      have hl3 : cB_1.length = x.H.n := by assumption
      have hl4 : cV_1.length = x.H.n := by assumption
      have hl5 : cM'.length = x.H.n := by assumption
      have hl6 : F'.length = x.A.length := by assumption
      have hflag : found_1 = 0 ∨ found_1 = 1 := by
        by_cases h1 : found_1 = 1
        · exact Or.inr h1
        · exact Or.inl (hv0 h1).1
      sep_step
      all_goals first
        | wr_omega
        | exact ⟨by wr_omega, hl1, hl2, hl3, hl4, hl5, hl6, hflag,
            fun h1 => by
              obtain ⟨b₁, hb, hbs, hs, hok⟩ := hv1 h1
              exact ⟨j, b₁, hb, hbs, hs, hok, hinv.miss hf⟩,
            fun h0 b₁ hb₁ b₂ hb₂ hsum => by
              have hn1 : found_1 ≠ 1 := by wr_omega
              rcases Nat.lt_succ_iff_lt_or_eq.mp hsum with hlt | heq
              · exact hinv.miss hf b₁ hb₁ b₂ hb₂ hlt
              · exact (hv0 hn1).2 b₁ hb₁ b₂ hb₂ heq⟩
    · have hf : found ≠ 0 := by assumption
      sep_step
      sep_step
      all_goals first
        | wr_omega
        | exact ⟨by wr_omega, hlenD, hlenA, hlenB, hlenV, hlenM, hlenF, hinv.flag, hinv.hit,
            fun h => absurd h hf⟩
  · have hj : j = k₁ + x.I.length := by have := hinv.le; wr_omega
    subst hj
    have hflag := hinv.flag
    have hhit := hinv.hit
    have hmiss := hinv.miss
    have hA : x.A.toFinset ⊆ x.S.toHGraph.edges := fun e he => hset.memA e (List.mem_toFinset.mp he)
    sep_run
    all_goals first
      | exact hinv.lenD
      | exact hinv.lenA
      | exact hinv.lenB
      | exact hinv.lenV
      | exact hinv.lenM
      | exact hinv.lenF
      | exact fun h1 => by
          obtain ⟨s', b₁, hb, hbs, hs, hok, hbel⟩ := hhit h1
          exact ls_wlOut_of_hit hA hβ hb hbs hs hok hbel
      | exact fun h => ⟨hflag.resolve_right h, ls_kwl_of_below hβ (hmiss (hflag.resolve_right h))⟩
  · rw [show lsLoopCost x.S x.A x.H x.I.length k = (k₁ + x.I.length) * C + 40 from rfl]
    push_cast
    simp only [sub_zero]
    wr_omega
  · exact ⟨Nat.zero_le _, hD₀, hlA, hlB, hlV, hlM, hlF, Or.inl rfl,
      fun h => absurd h (by norm_num),
      fun _ b₁ _ b₂ _ hs => absurd hs (Nat.not_lt_zero _)⟩

end MinorDecomp
