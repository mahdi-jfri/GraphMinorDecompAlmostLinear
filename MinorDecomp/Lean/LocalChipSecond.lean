module

public import MinorDecomp.Lean.LocalChipLeaf
public import MinorDecomp.Lean.LocalChipAppend
import MinorDecomp.Wram.FastArithHook

/-!
# The set of the second recursive call of Korhonen's Lemma 7.3

The second recursive call of the call on `I` and `X` is on `I ∪ inc(v)` and `X`. When
`|inc(v)| > T ≥ p (s + 1)^r`, the first `T + 1` hyperedges at `v` already give an answer: either
they span more than `s` vertices, and then no set of the second call fits, or they contain a
multiplicity-`p`-violator (`lcViol`). Otherwise the program `lcSecond` appends the hyperedges at `v`
that are not in `I` to the list of `I` (`lcAppendInc`). It returns `0` or `1` in the first case, and
`2 + |I ∪ inc(v)|` in the second. It takes `lcViolBound + O(T)` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

lemma HGState.Valid.lt_capE {S : HGState} (hV : S.Valid) {e : ℕ} (he : e ∈ S.toHGraph.edges) :
    e < S.capE :=
  lt_of_lt_of_le (hV.mem_edges_iff.mp he).1 hV.edgeNext_le

lemma HGState.Valid.vEdges_mem {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) {e : ℕ}
    (he : e ∈ S.vEdges v) : e ∈ S.toHGraph.incEdges v := by
  rw [← (hV.vEdges_spec hv).2]; exact List.mem_toFinset.mpr he

lemma toFinset_lcNew {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) (I : List ℕ) :
    (I ++ lcNew S v I).toFinset = I.toFinset ∪ S.toHGraph.incEdges v := by
  ext e
  simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, lcNew, List.mem_filter,
    decide_eq_true_eq]
  rw [← (hV.vEdges_spec hv).2, List.mem_toFinset]
  tauto

lemma nodup_lcNew {S : HGState} (hV : S.Valid) {v : ℕ} (hv : v < S.capV) {I : List ℕ}
    (hI : I.Nodup) : (I ++ lcNew S v I).Nodup := by
  refine List.nodup_append.mpr ⟨hI, ((hV.vEdges_spec hv).1.filter _), fun a ha b hb hab => ?_⟩
  subst hab
  simp only [lcNew, List.mem_filter, decide_eq_true_eq] at hb
  exact hb.2 ha

/-- The input of `lcSecond`. -/
structure LcSecondIn where
  L : HGLayout
  S : HGState
  v : ℕ
  I : List ℕ
  irest : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  s : ℕ
  r : ℕ
  p : ℕ
  T : ℕ

/-- The facts that `lcSecond` needs. -/
structure LcSecondIn.Ok (w : ℕ) (x : LcSecondIn) : Prop where
  hV : x.S.Valid
  hv : x.v < x.S.capV
  hIE : ∀ e ∈ x.I, e ∈ x.S.toHGraph.edges
  hrk : x.S.toHGraph.rank ≤ x.r
  hT : x.p * (x.s + 1) ^ x.r ≤ x.T
  hIT : x.I.length ≤ x.T
  hn : 2 * x.T + 1 ≤ x.I.length + x.irest.length
  hvO : x.r * (x.T + 1) ≤ x.vOut.length
  hbO : x.r * (x.T + 1) ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hwI : x.I.length + x.irest.length + 2 < 2 ^ w
  hws : x.s + 2 < 2 ^ w
  hwT : x.T + 2 < 2 ^ w
  hA : LcAddrs w x.L x.S

/-- The three ways `lcSecond` ends, with the new list `iarr'` of `I`. -/
@[expose] def LcSecondOut (x : LcSecondIn) (c : ℕ) (mb' iarr' : List ℕ) : Prop :=
  (c = 0 ∧ iarr' = x.I ++ x.irest ∧ ∃ Q : Finset ℕ, Q ⊆ x.S.toHGraph.incEdges x.v ∧
      x.s < (x.S.toHGraph.edgeVerts Q).card) ∨
    (c = 1 ∧ iarr' = x.I ++ x.irest ∧ mb'.Nodup ∧ x.S.toHGraph.IsMultViolator x.p mb'.toFinset) ∨
    (c = (x.I ++ lcNew x.S x.v x.I).length + 2 ∧ (x.I ++ lcNew x.S x.v x.I).length ≤ 2 * x.T ∧
      iarr' = x.I ++ lcNew x.S x.v x.I ++ x.irest.drop (lcNew x.S x.v x.I).length)

/-- The cost of `lcSecond`. -/
@[expose] def lcSecondCost (T s r p : ℕ) : ℕ := lcViolBound T s r p + 150 * T + 300

wram_def lcSecond (degP prefP violP appP : ℕ)
    (descP, v, iP, iLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, s, r, p, T) {
  d := degP(descP, v)
  if T < d {
    t1 := T + 1
    x := prefP(descP, v, t1, qP)
    y := violP(descP, qP, t1, vOutP, bdOutP, hdrP, cP, cntP, s, r, p, mP)
    return y
  }
  len := appP(descP, v, emP, iP, iLen)
  return len + 2
}

/-- **The set of the second recursive call.** -/
@[expose] def lcSecondSpec (w : ℕ) : Spec LcSecondIn where
  pre := fun x args => ⨆ (iP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, x.v, iP, x.I.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, x.s,
        x.r, x.p, x.T] ∧ x.Ok w ∧
      qP + (x.T + 1) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s + 1 + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ x.irest) * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb
  post := fun x args c => ⨆ (iP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (a0 : ℕ) (a1 : ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (iarr' : List ℕ),
    ⌜args = [x.L.descP, x.v, iP, x.I.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, x.s,
        x.r, x.p, x.T] ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      LcSecondOut x c mb' iarr'⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP iarr' * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' * Assn.list qP qb'

/-- **The set of the second recursive call, with the place of a violator.** For a set `R` of
hyperedges that contains every hyperedge at `v`, a violator that `lcSecond` finds lies in `R`.
For `R` the set of all hyperedges this is `lcSecondSpec` (`lcSecondSpecOn_univ`). -/
@[expose] def lcSecondSpecOn (w : ℕ) (R : Set ℕ) : Spec LcSecondIn where
  pre := fun x args => ⨆ (iP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (a0 : ℕ) (a1 : ℕ),
    ⌜args = [x.L.descP, x.v, iP, x.I.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, x.s,
        x.r, x.p, x.T] ∧ x.Ok w ∧ (∀ e ∈ x.S.toHGraph.incEdges x.v, e ∈ R) ∧
      qP + (x.T + 1) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s + 1 + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ x.irest) * Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb
  post := fun x args c => ⨆ (iP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ)
      (mP : ℕ) (qP : ℕ) (emP : ℕ) (a0 : ℕ) (a1 : ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (iarr' : List ℕ),
    ⌜args = [x.L.descP, x.v, iP, x.I.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, x.s,
        x.r, x.p, x.T] ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      LcSecondOut x c mb' iarr' ∧ (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP iarr' * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
    (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' * Assn.list qP qb'

lemma lcSecondSpecOn_univ (w : ℕ) : lcSecondSpecOn w Set.univ = lcSecondSpec w := by
  simp only [lcSecondSpecOn, lcSecondSpec, Set.mem_univ, implies_true, true_and, and_true]

theorem lcSecond_meetsOn {w : ℕ} {p : Program} {f degP prefP violP appP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (lcSecond degP prefP violP appP))
    (hdeg : Meets w p degP ((lcDegSpec w).withCost fun _ _ => 20))
    (hpref : Meets w p prefP ((lcIncPrefixSpec w).withCost fun x _ =>
      30 * x.2.2.2.length + 40))
    (hviol : Meets w p violP ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2))
    (happ : Meets w p appP ((lcAppendIncSpec w).withCost fun x _ =>
      50 * x.2.2.2.1.length + 70 * (x.2.1.vEdges x.2.2.1).length + 100)) :
    Meets w p f ((lcSecondSpecOn w R).withCost fun x _ => lcSecondCost x.T x.s x.r x.p) := by
  sep_enter ⟨L, S, v, I, irest, vOut, bdOut, cb, mb, qb, s, r, p, T⟩
    with hOk hvR hqP hvOutP hbdOutP hhdrP hcntP
  obtain ⟨hV, hv, hIE, hrk, hT, hIT, hn, hvO, hbO, hcb, hmb, hqb, hwI, hws, hwT, hA⟩ := hOk
  obtain ⟨hdesc, hvD, hvH, hvM, heH, hiV, hiE, hviN, heiN⟩ := hA
  simp only at *
  have ⟨hvnd, hvset⟩ := hV.vEdges_spec hv
  sep_step from (L, S, v)
  sep_step
  · -- `|inc(v)| > T`
    have hd : T + 1 ≤ (S.vEdges v).length := by wr_omega
    sep_step
    sep_step
    sep_step
    rw [← hqb]
    sep_step from (L, S, v, qb)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (S.vEdges v).take qb.length := ⟨_, rfl⟩
    rw [← hQ]
    have hQl : Q.length = T + 1 := by rw [hQ]; simp; wr_omega
    have hQsub : Q.Sublist (S.vEdges v) := hQ ▸ List.take_sublist _ _
    have hQnd : Q.Nodup := hQsub.nodup hvnd
    have hQinc : ∀ e ∈ Q, e ∈ S.toHGraph.incEdges v := fun e he =>
      hV.vEdges_mem hv (hQsub.subset he)
    have hQE : ∀ e ∈ Q, e ∈ S.toHGraph.edges := fun e he =>
      (Finset.mem_filter.mp (hQinc e he)).1
    have hQr : ∀ e ∈ Q, (S.toHGraph.inc e).card ≤ r := fun e he =>
      card_inc_le_of_rank hrk (hQE e he)
    have hQbig : p * (s + 1) ^ r < Q.length := by wr_omega
    have hQsum : (Q.map fun e => (S.toHGraph.inc e).card).sum ≤ r * (T + 1) := by
      refine (sum_card_le_of_rank hQr).trans ?_
      rw [hQl, Nat.mul_comm]
    have hQq : Q.length = qb.length := by wr_omega
    rw [← hQq]
    sep_step
    sep_step from (L, S, Q, vOut, bdOut, cb, mb, s, r, p)
    have hout' : LcViolOut S.toHGraph Q s p y mb' := by assumption
    have hcost := lcViolCost_le (s := s) (p := p) hQr hQl
    sep_run
    · unfold lcSecondCost; wr_omega
    · rcases hout' with ⟨hy, hbig⟩ | ⟨hy, hM, -, hMv⟩
      · refine Or.inl ⟨hy, rfl, Q.toFinset, fun e he => hQinc e (List.mem_toFinset.mp he), hbig⟩
      · exact Or.inr (Or.inl ⟨hy, rfl, hM, hMv⟩)
    · intro hy e he
      rcases hout' with ⟨hy0, -⟩ | ⟨-, -, hMQ, -⟩
      · wr_omega
      · exact hvR e (hQinc e (hMQ e he))
  · -- `|inc(v)| ≤ T`: append the new hyperedges at `v`
    have hd : (S.vEdges v).length ≤ T := by wr_omega
    have hIc : ∀ e ∈ I, e < S.capE := fun e he => hV.lt_capE (hIE e he)
    have hNl : (lcNew S v I).length ≤ (S.vEdges v).length := List.length_filter_le _ _
    sep_step
    sep_step from (L, S, v, I, irest)
    sep_run
    · unfold lcSecondCost; wr_omega
    · refine Or.inr (Or.inr ⟨by simp_all, ?_, rfl⟩)
      simp only [List.length_append]; wr_omega

theorem lcSecond_meets {w : ℕ} {p : Program} {f degP prefP violP appP : ℕ}
    (hp : p.procs[f]? = some (lcSecond degP prefP violP appP))
    (hdeg : Meets w p degP ((lcDegSpec w).withCost fun _ _ => 20))
    (hpref : Meets w p prefP ((lcIncPrefixSpec w).withCost fun x _ =>
      30 * x.2.2.2.length + 40))
    (hviol : Meets w p violP ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2))
    (happ : Meets w p appP ((lcAppendIncSpec w).withCost fun x _ =>
      50 * x.2.2.2.1.length + 70 * (x.2.1.vEdges x.2.2.1).length + 100)) :
    Meets w p f ((lcSecondSpec w).withCost fun x _ => lcSecondCost x.T x.s x.r x.p) := by
  rw [← lcSecondSpecOn_univ]; exact lcSecond_meetsOn _ hp hdeg hpref hviol happ

end MinorDecomp
