module

public import MinorDecomp.Lean.LocalKWLGuess
public import MinorDecomp.Lean.LocalSearchLoop
import MinorDecomp.Wram.FastArithHook

/-!
# The loop over all guesses of Korhonen's Lemma 7.4

The program `kwLoop` runs `kwGuess` on every list of `β = |bd(A)|` digits in `{0, 1, 2}`, in
the order of their values in base `3`, with the odometer `lsOdoNext` of the local search. It
stops at the first violator. Otherwise, after the last list, the best value is at most
`kwSum(B) + 1` for every key `B` of every guess (`KwLoopOut`), since the best value never grows.
There are `3^β` guesses, so the cost is `3^β` times the cost of one guess (`kwLoopCost`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The best value `bv` is at most `kwSum(B) + 1` for every key `B` of the guess `E`. -/
@[expose] def KwAll (G : HGraph ℕ ℕ) (s k : ℕ) (A bdl E : List ℕ) (bv : ℕ) : Prop :=
  ∀ B, KwKey G s k A.toFinset (kwSelL bdl E 2).toFinset (kwSelL bdl E 1).toFinset B →
    bv ≤ kwSum G A.toFinset B + 1

lemma KwAll.mono {G : HGraph ℕ ℕ} {s k : ℕ} {A bdl E : List ℕ} {bv bv' : ℕ}
    (h : KwAll G s k A bdl E bv) (hle : bv' ≤ bv) : KwAll G s k A bdl E bv' :=
  fun B hB => hle.trans (h B hB)

/-- The two ends of the loop: `0`, with `KwAll` for every guess, or `1`, with a
multiplicity-`p`-violator. -/
@[expose] def KwLoopOut (G : HGraph ℕ ℕ) (s k p : ℕ) (A bdl : List ℕ) (c : ℕ) (mb : List ℕ) (bv : ℕ) :
    Prop :=
  (c = 0 ∧ ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) → KwAll G s k A bdl E bv) ∨
    (c = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset)

private lemma kw_all_upto {G : HGraph ℕ ℕ} {s k : ℕ} {A bdl D : List ℕ} {bv : ℕ}
    (hlen : D.length = bdl.length) (hdig : ∀ x ∈ D, x < 3)
    (hrun : ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) →
      Nat.ofDigits 3 E < Nat.ofDigits 3 D → KwAll G s k A bdl E bv)
    (hD : KwAll G s k A bdl D bv) :
    ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) →
      Nat.ofDigits 3 E ≤ Nat.ofDigits 3 D → KwAll G s k A bdl E bv := by
  intro E hE hEd hle
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hrun E hE hEd hlt
  · rw [Nat.ofDigits_inj_of_len_eq (by norm_num) (hE.trans hlen.symm) hEd hdig heq]
    exact hD

private lemma kw_all_last {G : HGraph ℕ ℕ} {s k : ℕ} {A bdl D : List ℕ} {bv : ℕ}
    (hlen : D.length = bdl.length) (hdig : ∀ x ∈ D, x < 3)
    (hrun : ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) →
      Nat.ofDigits 3 E < Nat.ofDigits 3 D → KwAll G s k A bdl E bv)
    (hD : KwAll G s k A bdl D bv) (hlast : D = List.replicate D.length 2) :
    ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) → KwAll G s k A bdl E bv := by
  intro E hE hEd
  refine kw_all_upto hlen hdig hrun hD E hE hEd ?_
  have h1 := Nat.ofDigits_lt_base_pow_length (b := 3) (by norm_num) hEd
  have h2 := ofDigits_replicate_two D.length
  rw [← hlast] at h2
  rw [hE, ← hlen] at h1
  wr_omega

/-- The state of the loop of `kwLoop` before trying the guess `D`, when `go = 1`, and at the
end, when `go ≠ 1`. -/
structure KwLoopInv (G : HGraph ℕ ℕ) (s k p : ℕ) (A bdl : List ℕ) (bv₀ : ℕ) (D : List ℕ)
    (bv bl : ℕ) (best mb : List ℕ) (go found : ℕ) : Prop where
  lenD : D.length = bdl.length
  dig : ∀ x ∈ D, x < 3
  best : KwBest G s k A bv bl best
  le : bv ≤ bv₀
  run : go = 1 → found = 0 ∧ ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) →
    Nat.ofDigits 3 E < Nat.ofDigits 3 D → KwAll G s k A bdl E bv
  fin : go ≠ 1 → KwLoopOut G s k p A bdl found mb bv

/-- The facts of `kwGuess` stay true when the buffers keep their lengths. -/
lemma KwGuessIn.Ok.update {w : ℕ} {x : KwGuessIn} (h : x.Ok w)
    {D xb zb ib ar vo bo cb mb qb out best : List ℕ} {bv bl : ℕ}
    (hD : D.length = x.D.length) (hxb : xb.length = x.xbuf.length)
    (hzb : zb.length = x.zbuf.length) (hib : ib.length = x.ibuf.length)
    (har : ar.length = x.arest.length) (hvo : vo.length = x.vOut.length)
    (hbo : bo.length = x.bdOut.length) (hcb : cb.length = x.cb.length)
    (hmb : mb.length = x.mb.length) (hqb : qb.length = x.qb.length)
    (hout : out.length = x.out.length) (hbe : best.length = x.best.length)
    (hbest : KwBest x.S.toHGraph (x.s1 + 1) x.k x.A bv bl best) :
    (KwGuessIn.mk x.L x.S x.A ar x.bdl D xb zb ib vo bo cb mb qb out best bv bl x.s1 x.k x.r x.p
      x.T).Ok w := by
  obtain ⟨hV, hAn, hAE, hbn, hbv, hDl, hrk, hk, hT, hxb', hzb', hib', hTa, hTb, hvO, hbO, hcb',
    hmb', hqb', hout', hwD, hwI, hwA, hws, hwO, hwv, hwb, -, hA⟩ := h
  refine ⟨hV, hAn, hAE, hbn, hbv, ?_, hrk, hk, hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hwD, ?_, ?_, hws, ?_, ?_, ?_, hbest, hA⟩ <;> dsimp only <;>
    first
      | wr_omega
      | (rw [hvo, hib]; exact hvO)
      | (rw [hbo, hib]; exact hbO)

/-- The cost bound of `kwLoop`: `3^β` guesses. -/
@[expose] def kwLoopCost (a β s1 k r p T : ℕ) : ℕ :=
  3 ^ β * (kwGuessCost a β s1 k r p T + 30 * β + 80) + 14 * β + 60

wram_def kwLoop (fillP guessP odoP : ℕ)
    (descP, bdP, dP, beta, xsP, zP, emAP, iP, aP, aLen, emP, vOutP, bdOutP, hdrP, cP, cntP, mP,
      qP, outP, posP, bestP, resP, s1, k, r, p, T, lamA) {
  x := fillP(dP, beta, 0)
  go := 1
  found := 0
  while go == 1 {
    t := guessP(descP, bdP, dP, beta, xsP, zP, emAP, iP, aP, aLen, emP, vOutP, bdOutP, hdrP, cP,
      cntP, mP, qP, outP, posP, bestP, resP, s1, k, r, p, T, lamA)
    if t == 1 {
      go := 0
      found := 1
    } else {
      go := odoP(dP, beta)
    }
  }
  return found
}

/-- **The loop over all guesses.** The digit array starts with any content of length `β`. -/
@[expose] def kwLoopSpec (w : ℕ) : Spec KwGuessIn where
  pre := fun x args => ⨆ (bdP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ) (aP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧
      xsP + x.xbuf.length < 2 ^ w ∧ zP + x.zbuf.length < 2 ^ w ∧ iP + x.ibuf.length < 2 ^ w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s1 + 1 + 1) < 2 ^ w ∧
      qP + (x.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧ bestP + x.best.length < 2 ^ w ∧
      resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list bdP x.bdl * Assn.list dP x.D * Assn.list xsP x.xbuf *
    Assn.list zP x.zbuf * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP x.ibuf * Assn.list aP (x.A ++ x.arest) *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb *
    Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best * (resP ↦ x.bv) *
    (resP + 1 ↦ x.bl)
  post := fun x args c => ⨆ (bdP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ) (aP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (D' : List ℕ)
      (xbuf' : List ℕ) (zbuf' : List ℕ) (ibuf' : List ℕ) (arest' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ)
      (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧ D'.length = x.D.length ∧
      xbuf'.length = x.xbuf.length ∧ zbuf'.length = x.zbuf.length ∧
      ibuf'.length = x.ibuf.length ∧ arest'.length = x.arest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph (x.s1 + 1) x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      KwLoopOut x.S.toHGraph (x.s1 + 1) x.k x.p x.A x.bdl c mb' bv'⌝ *
    hgAssn x.L x.S * Assn.list bdP x.bdl * Assn.list dP D' * Assn.list xsP xbuf' *
    Assn.list zP zbuf' * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP ibuf' * Assn.list aP (x.A ++ arest') *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' * (resP ↦ bv') *
    (resP + 1 ↦ bl')

/-- **The loop over all guesses, with the place of a violator.** For a closed set `R` of
hyperedges that contains every hyperedge at a vertex of `bdl`, a violator that `kwLoop` finds lies
in `R`. For `R` the set of all hyperedges this is `kwLoopSpec` (`kwLoopSpecOn_univ`). -/
@[expose] def kwLoopSpecOn (w : ℕ) (R : Set ℕ) : Spec KwGuessIn where
  pre := fun x args => ⨆ (bdP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ) (aP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧
      (∀ v ∈ x.bdl, ∀ e ∈ x.S.toHGraph.incEdges v, e ∈ R) ∧ x.S.toHGraph.IsClosedSet R ∧
      xsP + x.xbuf.length < 2 ^ w ∧ zP + x.zbuf.length < 2 ^ w ∧ iP + x.ibuf.length < 2 ^ w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s1 + 1 + 1) < 2 ^ w ∧
      qP + (x.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧ bestP + x.best.length < 2 ^ w ∧
      resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list bdP x.bdl * Assn.list dP x.D * Assn.list xsP x.xbuf *
    Assn.list zP x.zbuf * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP x.ibuf * Assn.list aP (x.A ++ x.arest) *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb *
    Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best * (resP ↦ x.bv) *
    (resP + 1 ↦ x.bl)
  post := fun x args c => ⨆ (bdP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ) (aP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (D' : List ℕ)
      (xbuf' : List ℕ) (zbuf' : List ℕ) (ibuf' : List ℕ) (arest' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ)
      (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧ D'.length = x.D.length ∧
      xbuf'.length = x.xbuf.length ∧ zbuf'.length = x.zbuf.length ∧
      ibuf'.length = x.ibuf.length ∧ arest'.length = x.arest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph (x.s1 + 1) x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      KwLoopOut x.S.toHGraph (x.s1 + 1) x.k x.p x.A x.bdl c mb' bv' ∧
      (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list bdP x.bdl * Assn.list dP D' * Assn.list xsP xbuf' *
    Assn.list zP zbuf' * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP ibuf' * Assn.list aP (x.A ++ arest') *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' * (resP ↦ bv') *
    (resP + 1 ↦ bl')

lemma kwLoopSpecOn_univ (w : ℕ) : kwLoopSpecOn w Set.univ = kwLoopSpec w := by
  simp only [kwLoopSpecOn, kwLoopSpec, Set.mem_univ, implies_true, true_and, and_true,
    HGraph.isClosedSet_univ]

set_option maxHeartbeats 2000000 in
theorem kwLoop_meetsOn {w : ℕ} {p : Program} {f fillP guessP odoP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (kwLoop fillP guessP odoP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hguess : Meets w p guessP ((kwGuessSpecOn w R).withCost fun x _ =>
      kwGuessCost x.A.length x.D.length x.s1 x.k x.r x.p x.T))
    (hodo : Meets w p odoP ((lsOdoNextSpec w).withCost fun D _ => 30 * D.length + 25)) :
    Meets w p f ((kwLoopSpecOn w R).withCost fun x _ =>
      kwLoopCost x.A.length x.D.length x.s1 x.k x.r x.p x.T) := by
  sep_enter ⟨L, S, A, arest, bdl, D₀, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out, best, bv,
      bl, s1, k, r, p, T⟩
    with hOk hbR hRc hxsP hzP hiP haP hvOutP hbdOutP hhdrP hcntP hqP houtP hbestP hresP
  have hDl : D₀.length = bdl.length := hOk.hDl
  have hbest : KwBest S.toHGraph (s1 + 1) k A bv bl best := hOk.hbest
  have hw1 : 1 < 2 ^ w := by have := hOk.hwD; wr_omega
  have hwD : D₀.length + 1 < 2 ^ w := by have h := hOk.hwD; dsimp only at h; wr_omega
  sep_step from (D₀, 0)
  sep_step
  sep_step
  obtain ⟨C, hC⟩ : ∃ C, C = kwGuessCost A.length D₀.length s1 k r p T + 30 * D₀.length + 80 :=
    ⟨_, rfl⟩
  have hcost0 : kwLoopCost A.length D₀.length s1 k r p T =
      3 ^ D₀.length * C + 14 * D₀.length + 60 := by rw [hC]; rfl
  have hinitc : lsSearchLeft D₀.length (List.replicate D₀.length 0) 1 * C =
      3 ^ D₀.length * C := by simp [lsSearchLeft]
  have hinit : KwLoopInv S.toHGraph (s1 + 1) k p A bdl bv (List.replicate D₀.length 0) bv bl best
      mb 1 0 :=
    ⟨by simp [hDl], fun x hx => by rw [List.eq_of_mem_replicate hx]; wr_omega, hbest, le_rfl,
      fun _ => ⟨rfl, fun E _ _ hE => by rw [ls_ofDigits_replicate_zero] at hE; wr_omega⟩,
      fun h => absurd rfl h⟩
  have hinitR : (0 : ℕ) = 1 → ∀ e ∈ mb, e ∈ R := fun h => absurd h (by norm_num)
  -- The parts of the state `q`: the digits `D`, the buffers of `X`, `Z` and `I`, the rest of
  -- the array of `A`, `vOut`, `bdOut`, `cb`, `mb`, `qb`, the output array, the cell `posP`,
  -- the best list, `bv`, `bl`, the two header cells, and the registers `go`, `found`, `t`.
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, bdP, dP, D₀.length, xsP, zP, emAP, iP, aP, A.length, emP, vOutP, bdOutP, hdrP, cP,
        cntP, mP, qP, outP, posP, bestP, resP, s1, k, r, p, T, S.toHGraph.lam A.toFinset, 0,
        q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2],
      KwLoopInv S.toHGraph (s1 + 1) k p A bdl bv q.1
          q.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.2.1
          q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
        q.2.1.length = xbuf.length ∧
        q.2.2.1.length = zbuf.length ∧
        q.2.2.2.1.length = ibuf.length ∧
        q.2.2.2.2.1.length = arest.length ∧
        q.2.2.2.2.2.1.length = vOut.length ∧
        q.2.2.2.2.2.2.1.length = bdOut.length ∧
        q.2.2.2.2.2.2.2.1.length = cb.length ∧
        q.2.2.2.2.2.2.2.2.1.length = mb.length ∧
        q.2.2.2.2.2.2.2.2.2.1.length = qb.length ∧
        q.2.2.2.2.2.2.2.2.2.2.1.length = out.length ∧
        q.2.2.2.2.2.2.2.2.2.2.2.2.1.length = best.length ∧
        (q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1 → ∀ e ∈ q.2.2.2.2.2.2.2.2.1, e ∈ R),
      lsSearchLeft D₀.length q.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 * C + 20,
      [hgAssn L S, Assn.list bdP bdl, Assn.list dP q.1, Assn.list xsP q.2.1, Assn.list zP q.2.2.1,
        Assn.list emAP (lcMarks (List.replicate S.capE 0) A 1), Assn.list iP q.2.2.2.1,
        Assn.list aP (A ++ q.2.2.2.2.1), Assn.list emP (List.replicate S.capE 0),
        Assn.list vOutP q.2.2.2.2.2.1, Assn.list bdOutP q.2.2.2.2.2.2.1,
        hdrP ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdrP + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Assn.list cP q.2.2.2.2.2.2.2.1, Assn.list cntP (List.replicate (s1 + 1 + 1) 0),
        Assn.list mP q.2.2.2.2.2.2.2.2.1, Assn.list qP q.2.2.2.2.2.2.2.2.2.1,
        Assn.list outP q.2.2.2.2.2.2.2.2.2.2.1, posP ↦ q.2.2.2.2.2.2.2.2.2.2.2.1,
        Assn.list bestP q.2.2.2.2.2.2.2.2.2.2.2.2.1, resP ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        resP + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩ : SInv))
    (fun q => lsSearchLeft D₀.length q.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    from (List.replicate D₀.length 0, xbuf, zbuf, ibuf, arest, vOut, bdOut, cb, mb, qb, out, z,
      best, bv, bl, a0, a1, 1, 0, 0)
    with ⟨D, xb, zb, ib, ar, vo, bo, cbb, mbb, qbb, ob, zc, be, bvc, blc, h0, h1, go, found, t⟩
  · have hgo : go = 1 := by assumption
    obtain ⟨hf0, hrun⟩ := hinv.run hgo
    have hlenD := hinv.lenD
    have hdig := hinv.dig
    have hbe := hinv.best
    have hle := hinv.le
    subst hf0 hgo
    have hDD : D.length = D₀.length := by wr_omega
    have hlt : Nat.ofDigits 3 D < 3 ^ D₀.length :=
      hDD ▸ Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
    have hleft : lsSearchLeft D₀.length D 1 = 3 ^ D₀.length - Nat.ofDigits 3 D := by
      simp [lsSearchLeft]
    have hpos : 1 ≤ lsSearchLeft D₀.length D 1 := by rw [hleft]; wr_omega
    have hkey : ((lsSearchLeft D₀.length D 1 : ℕ) : ℤ) * (C : ℤ) =
        ((lsSearchLeft D₀.length D 1 - 1 : ℕ) : ℤ) * C + C := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    have hz0 : ∀ E, lsSearchLeft D₀.length E 0 = 0 := fun E => by simp [lsSearchLeft]
    have hnn : 0 ≤ ((lsSearchLeft D₀.length D 1 - 1 : ℕ) : ℤ) * C := by positivity
    have hgc : kwGuessCost A.length D.length s1 k r p T =
        kwGuessCost A.length D₀.length s1 k r p T := by rw [hDD]
    have hOkG : (KwGuessIn.mk L S A ar bdl D xb zb ib vo bo cbb mbb qbb ob be bvc blc s1 k r p
        T).Ok w :=
      KwGuessIn.Ok.update (x := KwGuessIn.mk L S A arest bdl D₀ xbuf zbuf ibuf vOut bdOut cb mb qb
        out best bv bl s1 k r p T) hOk hDD hinv_1 hinv_2 hinv_3 hinv_4 hinv_5 hinv_6 hinv_7 hinv_8
        hinv_9 hinv_10 hinv_11 hbe
    have hxsP' : xsP + xb.length < 2 ^ w := by wr_omega
    have hzP' : zP + zb.length < 2 ^ w := by wr_omega
    have hiP' : iP + ib.length < 2 ^ w := by wr_omega
    have haP' : aP + (A.length + ar.length) < 2 ^ w := by wr_omega
    have hvOutP' : vOutP + vo.length < 2 ^ w := by wr_omega
    have hbdOutP' : bdOutP + bo.length < 2 ^ w := by wr_omega
    have houtP' : outP + ob.length < 2 ^ w := by wr_omega
    have hbestP' : bestP + be.length < 2 ^ w := by wr_omega
    sep_step from (KwGuessIn.mk L S A ar bdl D xb zb ib vo bo cbb mbb qbb ob be bvc blc s1 k r p T)
    have hgout : KwGuessOut S.toHGraph (s1 + 1) k p A bdl D t_1 mb' bv' := by assumption
    have hbe' : KwBest S.toHGraph (s1 + 1) k A bv' bl' best' := by assumption
    have hle' : bv' ≤ bvc := by assumption
    have hl1 : xbuf'.length = xb.length := by assumption
    have hl2 : zbuf'.length = zb.length := by assumption
    have hl3 : ibuf'.length = ib.length := by assumption
    have hl4 : arest'.length = ar.length := by assumption
    have hl5 : vOut'.length = vo.length := by assumption
    have hl6 : bdOut'.length = bo.length := by assumption
    have hl7 : cb'.length = cbb.length := by assumption
    have hl8 : mb'.length = mbb.length := by assumption
    have hl9 : qb'.length = qbb.length := by assumption
    have hl10 : out'.length = ob.length := by assumption
    have hl11 : best'.length = be.length := by assumption
    have hgR : t_1 = 1 → ∀ e ∈ mb', e ∈ R := by assumption
    sep_step
    · have ht1 : t_1 = 1 := by assumption
      have hM : mb'.Nodup ∧ S.toHGraph.IsMultViolator p mb'.toFinset := by
        rcases hgout with ⟨h, -⟩ | ⟨-, h⟩
        · wr_omega
        · exact h
      have hinv' : KwLoopInv S.toHGraph (s1 + 1) k p A bdl bv D bv' bl' best' mb' 0 1 :=
        ⟨hlenD, hdig, hbe', hle'.trans hle, fun h => absurd h (by norm_num),
          fun _ => Or.inr ⟨rfl, hM⟩⟩
      have hR1 : (1 : ℕ) = 1 → ∀ e ∈ mb', e ∈ R := fun _ => hgR ht1
      sep_step
      sep_step
      all_goals simp only [hz0, Nat.cast_zero, zero_mul]; wr_omega
    · have ht1 : t_1 ≠ 1 := by assumption
      have hall : KwAll S.toHGraph (s1 + 1) k A bdl D bv' := by
        rcases hgout with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h ht1
      have hrun' : ∀ E : List ℕ, E.length = bdl.length → (∀ x ∈ E, x < 3) →
          Nat.ofDigits 3 E < Nat.ofDigits 3 D → KwAll S.toHGraph (s1 + 1) k A bdl E bv' :=
        fun E hE hEd hlt => (hrun E hE hEd hlt).mono hle'
      have hDw : D.length + 1 < 2 ^ w := by wr_omega
      have hR0 : (0 : ℕ) = 1 → ∀ e ∈ mb', e ∈ R := fun h => absurd h (by norm_num)
      sep_step from D
      all_goals
        have hD'len : D'.length = D.length := by assumption
        have hD'dig : ∀ x ∈ D', x < 3 := by assumption
        have hr : (go = 1 ∧ Nat.ofDigits 3 D' = Nat.ofDigits 3 D + 1) ∨
            (go = 0 ∧ D = List.replicate D.length 2) := by assumption
        rcases hr with ⟨rfl, hsucc⟩ | ⟨rfl, hlast⟩
        · have hleft' : lsSearchLeft D₀.length D' 1 = lsSearchLeft D₀.length D 1 - 1 := by
            simp only [lsSearchLeft, ite_true]; wr_omega
          have hinv' : KwLoopInv S.toHGraph (s1 + 1) k p A bdl bv D' bv' bl' best' mb' 1 0 :=
            ⟨by wr_omega, hD'dig, hbe', hle'.trans hle, fun _ => ⟨rfl, fun E hE hEd hEl =>
              kw_all_upto hlenD hdig hrun' hall E hE hEd (by wr_omega)⟩, fun h => absurd rfl h⟩
          first
            | (rw [hleft']; wr_omega)
            | exact hinv'
        · have hinv' : KwLoopInv S.toHGraph (s1 + 1) k p A bdl bv D' bv' bl' best' mb' 0 0 :=
            ⟨by wr_omega, hD'dig, hbe', hle'.trans hle, fun h => absurd h (by norm_num),
              fun _ => Or.inl ⟨rfl, kw_all_last hlenD hdig hrun' hall hlast⟩⟩
          first
            | (simp only [hz0, Nat.cast_zero, zero_mul]; wr_omega)
            | exact hinv'
  · have hgo : go ≠ 1 := by assumption
    have hfin := hinv.fin hgo
    have hlenD := hinv.lenD
    have hbe := hinv.best
    have hle := hinv.le
    have hz : lsSearchLeft D₀.length D go = 0 := by simp [lsSearchLeft, hgo]
    sep_run

theorem kwLoop_meets {w : ℕ} {p : Program} {f fillP guessP odoP : ℕ}
    (hp : p.procs[f]? = some (kwLoop fillP guessP odoP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hguess : Meets w p guessP ((kwGuessSpec w).withCost fun x _ =>
      kwGuessCost x.A.length x.D.length x.s1 x.k x.r x.p x.T))
    (hodo : Meets w p odoP ((lsOdoNextSpec w).withCost fun D _ => 30 * D.length + 25)) :
    Meets w p f ((kwLoopSpec w).withCost fun x _ =>
      kwLoopCost x.A.length x.D.length x.s1 x.k x.r x.p x.T) := by
  rw [← kwLoopSpecOn_univ]
  rw [← kwGuessSpecOn_univ] at hguess
  exact kwLoop_meetsOn _ hp hfill hguess hodo

end MinorDecomp
