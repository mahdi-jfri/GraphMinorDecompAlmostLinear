module

public import MinorDecomp.Lean.LocalKWLRun
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# One guess of Korhonen's Lemma 7.4

For one list `D` of digits, the program `kwGuess` takes the guess `X ⊆ Z ⊆ bd(A)` of `D`
(`kwSel`), collects `I = inc(X) \ A` (`kwCollect`), and runs the recursion of Lemma 7.3 on `I`
with the seed `Z`, the bound `s - 1` on the number of vertices and the bound `|Z| + k - 1` on the
order, followed by the tests of the listed sets (`kwRun`).

The collection stops once `I` has more than `T = p s^r` hyperedges. Then every set `B ⊇ I` with
`|V(B)| < s` would hold more than `p s^r` hyperedges on at most `s - 1` vertices. So the test of
Lemma 7.3 (`lcViol`) on the first `T + 1` hyperedges of `I` finds a violator, or shows that no
such `B` exists (`kwKey_verts`).

When the program returns `0`, the best value is at most `kwSum(B) + 1` for every key `B` of the
guess (`KwGuessOut`), because a key satisfies the condition of the recursion (`KwKey.lcCond`).
Otherwise it returns `1` with a multiplicity-`p`-violator. Here `s = s1 + 1`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

private lemma kwSelL_mem {B D : List ℕ} {t v : ℕ} (hD : D.length ≤ B.length) (hv : v ∈ kwSelL B D t) :
    v ∈ B := by
  obtain ⟨i, hi, -, rfl⟩ := mem_kwSelN.mp hv
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  exact List.getElem_mem _

/-- A key `B` contains `inc(X) \ A`, so a part `Q` of it has at most `s - 1` vertices. -/
private lemma kwKey_verts {G : HGraph ℕ ℕ} {s k : ℕ} {A X Z B : Finset ℕ} (h : KwKey G s k A X Z B)
    {Q : List ℕ} (hQ : Q.toFinset ⊆ kwInc G X A) : (G.edgeVerts Q.toFinset).card ≤ s - 1 := by
  have h1 := Finset.card_le_card (G.edgeVerts_mono (hQ.trans h.inc))
  have h2 := h.cand.2
  wr_omega

/-- The two ends of one guess: `0`, with the best value at most `kwSum(B) + 1` for every key `B`
of the guess, or `1`, with a multiplicity-`p`-violator. -/
@[expose] def KwGuessOut (G : HGraph ℕ ℕ) (s k p : ℕ) (A bdl D : List ℕ) (c : ℕ) (mb : List ℕ) (bv : ℕ) :
    Prop :=
  (c = 0 ∧ ∀ B, KwKey G s k A.toFinset (kwSelL bdl D 2).toFinset (kwSelL bdl D 1).toFinset B →
      bv ≤ kwSum G A.toFinset B + 1) ∨
    (c = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset)

/-- From the end of `kwRun` to the end of one guess, by `KwKey.lcCond`. -/
private lemma kwGuessOut_of_run {G : HGraph ℕ ℕ} {s1 k p c bv : ℕ} {A bdl D I mb : List ℕ}
    (hZ : (kwSelL bdl D 1).Nodup)
    (hI : I.toFinset = kwInc G (kwSelL bdl D 2).toFinset A.toFinset)
    (h : KwRunOut G s1 k p A I (kwSelL bdl D 1) c mb bv) :
    KwGuessOut G (s1 + 1) k p A bdl D c mb bv := by
  rcases h with ⟨hc, hrun⟩ | hv
  · refine Or.inl ⟨hc, fun B hB => ?_⟩
    have hcB := hB.lcCond
    rw [List.toFinset_card_of_nodup hZ, ← hI, Nat.add_sub_cancel] at hcB
    exact hrun B hcB hB.cand
  · exact Or.inr hv

/-- The input of `kwGuess`. -/
structure KwGuessIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  arest : List ℕ
  bdl : List ℕ
  D : List ℕ
  xbuf : List ℕ
  zbuf : List ℕ
  ibuf : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  out : List ℕ
  best : List ℕ
  bv : ℕ
  bl : ℕ
  s1 : ℕ
  k : ℕ
  r : ℕ
  p : ℕ
  T : ℕ

/-- The facts that `kwGuess` needs. Here `s = s1 + 1` is the bound of Lemma 7.4 on `|V(B₁)|`. -/
structure KwGuessIn.Ok (w : ℕ) (x : KwGuessIn) : Prop where
  hV : x.S.Valid
  hAn : x.A.Nodup
  hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges
  hbn : x.bdl.Nodup
  hbv : ∀ v ∈ x.bdl, v < x.S.capV
  hDl : x.D.length = x.bdl.length
  hrk : x.S.toHGraph.rank ≤ x.r
  hk : 1 ≤ x.k
  hT : x.T = x.p * (x.s1 + 1) ^ x.r
  hxb : x.bdl.length ≤ x.xbuf.length
  hzb : x.bdl.length + x.k ≤ x.zbuf.length
  hib : x.A.length + 2 * x.T + 1 ≤ x.ibuf.length
  hTa : x.T ≤ x.arest.length
  hTb : x.T ≤ x.best.length
  hvO : x.r * x.ibuf.length ≤ x.vOut.length
  hbO : x.r * x.ibuf.length ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hout : chipTreeMaxNodes (x.s1 + 1) x.k * (x.T + 1) ≤ x.out.length
  hwD : x.bdl.length + x.k + 4 < 2 ^ w
  hwI : x.ibuf.length + 2 < 2 ^ w
  hwA : x.A.length + x.arest.length + 2 < 2 ^ w
  hws : x.s1 + 3 < 2 ^ w
  hwO : x.out.length + 2 < 2 ^ w
  hwv : x.vOut.length + 1 < 2 ^ w
  hwb : 2 * x.bdOut.length + 2 < 2 ^ w
  hbest : KwBest x.S.toHGraph (x.s1 + 1) x.k x.A x.bv x.bl x.best
  hA : LcAddrs w x.L x.S

wram_def kwGuess (selP collectP violP runP : ℕ)
    (descP, bdP, dP, beta, xsP, zP, emAP, iP, aP, aLen, emP, vOutP, bdOutP, hdrP, cP, cntP, mP,
      qP, outP, posP, bestP, resP, s1, k, r, p, T, lamA) {
  xLen := selP(bdP, dP, beta, xsP, 2)
  zLen := selP(bdP, dP, beta, zP, 1)
  iLen := collectP(descP, xsP, xLen, emAP, iP, aLen, T)
  if T < iLen {
    t1 := T + 1
    v := violP(descP, iP, t1, vOutP, bdOutP, hdrP, cP, cntP, s1, r, p, mP)
    return v
  }
  c := runP(descP, iP, iLen, zP, zLen, emAP, aP, aLen, emP, vOutP, bdOutP, hdrP, cP, cntP, mP,
    qP, outP, posP, bestP, resP, s1, k, r, p, lamA)
  return c
}

/-- **One guess.** -/
@[expose] def kwGuessSpec (w : ℕ) : Spec KwGuessIn where
  pre := fun x args => ⨆ (bdP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ) (aP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧ (∀ d ∈ x.D, d < 3) ∧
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
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ)
      (xbuf' : List ℕ) (zbuf' : List ℕ) (ibuf' : List ℕ) (arest' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ)
      (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧
      xbuf'.length = x.xbuf.length ∧ zbuf'.length = x.zbuf.length ∧
      ibuf'.length = x.ibuf.length ∧ arest'.length = x.arest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph (x.s1 + 1) x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      KwGuessOut x.S.toHGraph (x.s1 + 1) x.k x.p x.A x.bdl x.D c mb' bv'⌝ *
    hgAssn x.L x.S * Assn.list bdP x.bdl * Assn.list dP x.D * Assn.list xsP xbuf' *
    Assn.list zP zbuf' * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP ibuf' * Assn.list aP (x.A ++ arest') *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' * (resP ↦ bv') *
    (resP + 1 ↦ bl')

/-- **One guess, with the place of a violator.** For a closed set `R` of hyperedges that contains
every hyperedge at a vertex of `bdl`, a violator that `kwGuess` finds lies in `R`. For `R` the
set of all hyperedges this is `kwGuessSpec` (`kwGuessSpecOn_univ`). -/
@[expose] def kwGuessSpecOn (w : ℕ) (R : Set ℕ) : Spec KwGuessIn where
  pre := fun x args => ⨆ (bdP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ) (aP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧ (∀ d ∈ x.D, d < 3) ∧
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
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ)
      (xbuf' : List ℕ) (zbuf' : List ℕ) (ibuf' : List ℕ) (arest' : List ℕ) (vOut' : List ℕ)
      (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ)
      (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, bdP, dP, x.D.length, xsP, zP, emAP, iP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p, x.T,
        x.S.toHGraph.lam x.A.toFinset] ∧
      xbuf'.length = x.xbuf.length ∧ zbuf'.length = x.zbuf.length ∧
      ibuf'.length = x.ibuf.length ∧ arest'.length = x.arest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph (x.s1 + 1) x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      KwGuessOut x.S.toHGraph (x.s1 + 1) x.k x.p x.A x.bdl x.D c mb' bv' ∧
      (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list bdP x.bdl * Assn.list dP x.D * Assn.list xsP xbuf' *
    Assn.list zP zbuf' * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP ibuf' * Assn.list aP (x.A ++ arest') *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' * (resP ↦ bv') *
    (resP + 1 ↦ bl')

lemma kwGuessSpecOn_univ (w : ℕ) : kwGuessSpecOn w Set.univ = kwGuessSpec w := by
  simp only [kwGuessSpecOn, kwGuessSpec, Set.mem_univ, implies_true, true_and, and_true,
    HGraph.isClosedSet_univ]

/-- The cost bound of `kwGuess`, for `|A| = a`, `|bd(A)| = β` and `s = s1 + 1`. -/
@[expose] def kwGuessCost (a β s1 k r p T : ℕ) : ℕ :=
  β * (90 * (a + T + 1) + 150) + 22 * (a + 2 * T + 1) + 80 * β + lcViolBound T s1 r p +
    kwRunCost a β s1 k r p T + 300

set_option maxHeartbeats 2000000 in
theorem kwGuess_meetsOn {w : ℕ} {p : Program} {f selP collectP violP runP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (kwGuess selP collectP violP runP))
    (hsel : Meets w p selP ((kwSelSpec w).withCost fun x _ => 40 * x.2.1.length + 20))
    (hcol : Meets w p collectP ((kwCollectSpec w).withCost fun x _ =>
      kwCollectCost x.2.2.1.length x.2.2.2.1.length x.2.2.2.2.2))
    (hviol : Meets w p violP ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2))
    (hrun : Meets w p runP ((kwRunSpecOn w R).withCost fun x _ =>
      kwRunCost x.A.length x.Z.length x.s1 x.k x.r x.p x.T)) :
    Meets w p f ((kwGuessSpecOn w R).withCost fun x _ =>
      kwGuessCost x.A.length x.D.length x.s1 x.k x.r x.p x.T) := by
  sep_enter ⟨L, S, A, arest, bdl, D, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out, best, bv, bl,
      s1, k, r, p, T⟩
    with hOk hD3 hbR hRc hxsP hzP hiP haP hvOutP hbdOutP hhdrP hcntP hqP houtP hbestP hresP
  obtain ⟨hV, hAn, hAE, hbn, hbv, hDl, hrk, hk, hT, hxb, hzb, hib, hTa, hTb, hvO, hbO,
    hcb, hmb, hqb, hout, hwD, hwI, hwA, hws, hwO, hwv, hwb, hbest, hA⟩ := hOk
  simp only at *
  have hA' := hA
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9⟩ := hA'
  have hDb : D.length ≤ bdl.length := by wr_omega
  have hDx : D.length ≤ xbuf.length := by wr_omega
  have hDz : D.length ≤ zbuf.length := by wr_omega
  have hDw : D.length + 4 < 2 ^ w := by wr_omega
  have hAc : ∀ e ∈ A, e < S.capE := fun e he => hV.lt_capE (hAE e he)
  -- the guess `X`
  sep_step from (bdl, D, xbuf, 2)
  have hXl : (kwSelL bdl D 2).length ≤ D.length := length_kwSelN_le _ _ _ _
  have hXv : ∀ v ∈ kwSelL bdl D 2, v < S.capV := fun v hv => hbv v (kwSelL_mem hDb hv)
  -- the seed `Z`
  sep_step from (bdl, D, zbuf, 1)
  have hZl : (kwSelL bdl D 1).length ≤ D.length := length_kwSelN_le _ _ _ _
  have hZn : (kwSelL bdl D 1).Nodup := kwSelN_nodup hbn hDb
  -- `I = inc(X) \ A`
  sep_apply (Assn.list_append xsP (kwSelL bdl D 2) (xbuf.drop (kwSelL bdl D 2).length))
  have hXw : (kwSelL bdl D 2).length + 1 < 2 ^ w := by wr_omega
  have hXp : xsP + (kwSelL bdl D 2).length < 2 ^ w := by wr_omega
  have hAT : A.length + T + 2 < 2 ^ w := by wr_omega
  have hIw : ibuf.length + 1 < 2 ^ w := by wr_omega
  sep_step from (L, S, A, kwSelL bdl D 2, ibuf, T)
  have hcoll : KwColl S.toHGraph A (kwSelL bdl D 2) T I := by assumption
  sep_apply (Assn.list_append xsP (kwSelL bdl D 2) (xbuf.drop (kwSelL bdl D 2).length)).symm
  have hIl : I.length ≤ ibuf.length := by have := hcoll.len; wr_omega
  have hIinc : I.toFinset ⊆ kwInc S.toHGraph (kwSelL bdl D 2).toFinset A.toFinset := hcoll.sub
  have hIE : ∀ e ∈ I, e ∈ S.toHGraph.edges := fun e he =>
    kwInc_subset_edges _ _ _ (hIinc (List.mem_toFinset.mpr he))
  have hrI : ∀ e ∈ I, (S.toHGraph.inc e).card ≤ r := fun e he => card_inc_le_of_rank hrk (hIE e he)
  have hIR : ∀ e ∈ I, e ∈ R := by
    intro e he
    have h := hIinc (List.mem_toFinset.mpr he)
    unfold kwInc at h
    obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h).1
    exact hbR v (kwSelL_mem hDb (List.mem_toFinset.mp hv)) e hev
  have hcolC : kwCollectCost A.length (kwSelL bdl D 2).length T ≤
      D.length * (90 * (A.length + T + 1) + 150) + 22 * (A.length + 2 * T + 1) + 100 := by
    unfold kwCollectCost
    have := Nat.mul_le_mul_right (90 * (A.length + T + 1) + 150) hXl
    exact Nat.add_le_add_right (Nat.add_le_add_right this _) _
  have hxl : (kwSelL bdl D 2 ++ xbuf.drop (kwSelL bdl D 2).length).length = xbuf.length := by
    simp; wr_omega
  have hzl : (kwSelL bdl D 1 ++ zbuf.drop (kwSelL bdl D 1).length).length = zbuf.length := by
    simp; wr_omega
  have hil : (I ++ ibuf.drop I.length).length = ibuf.length := by simp; wr_omega
  sep_step
  · -- `|I| > T`: a violator in the first `T + 1` hyperedges of `I`, or no key.
    have hTI : T < I.length := by assumption
    sep_step
    sep_step
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = I.take (T + 1) := ⟨_, rfl⟩
    have hQl : Q.length = T + 1 := by rw [hQ]; simp; wr_omega
    have hQsub : Q.Sublist I := hQ ▸ List.take_sublist _ _
    have hQnd : Q.Nodup := hQsub.nodup hcoll.nodup
    have hQE : ∀ e ∈ Q, e ∈ S.toHGraph.edges := fun e he => hIE e (hQsub.subset he)
    have hQr : ∀ e ∈ Q, (S.toHGraph.inc e).card ≤ r := fun e he => hrI e (hQsub.subset he)
    have hQbig : p * (s1 + 1) ^ r < Q.length := by rw [← hT, hQl]; wr_omega
    have hQsum : (Q.map fun e => (S.toHGraph.inc e).card).sum ≤ r * ibuf.length := by
      refine (sum_card_le_of_rank hQr).trans ?_
      rw [hQl, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by wr_omega)
    have hQinc : Q.toFinset ⊆ kwInc S.toHGraph (kwSelL bdl D 2).toFinset A.toFinset :=
      fun e he => hIinc (List.mem_toFinset.mpr (hQsub.subset (List.mem_toFinset.mp he)))
    have hQeq : (I ++ ibuf.drop I.length).take (T + 1) = I.take (T + 1) :=
      List.take_append_of_le_length (by wr_omega)
    have hsplitI : Assn.list iP (I ++ ibuf.drop I.length) = Assn.list iP Q *
        Assn.list (iP + Q.length) ((I ++ ibuf.drop I.length).drop Q.length) := by
      rw [hQl, hQ, ← hQeq]; exact list_split iP (by simp; wr_omega)
    sep_apply hsplitI
    have hQp : iP + Q.length < 2 ^ w := by rw [hQl]; wr_omega
    have hQw : Q.length + 1 < 2 ^ w := by rw [hQl]; wr_omega
    have hQcb : Q.length ≤ cb.length := by rw [hQl]; wr_omega
    have hs2 : s1 + 2 < 2 ^ w := by wr_omega
    rw [← hQl]
    sep_step
    sep_step from (L, S, Q, vOut, bdOut, cb, mb, s1, r, p)
    have hvout : LcViolOut S.toHGraph Q s1 p v mb' := by assumption
    sep_apply hsplitI.symm
    have hfin : KwGuessOut S.toHGraph (s1 + 1) k p A bdl D v mb' bv := by
      rcases hvout with ⟨hv0, hbig⟩ | ⟨hv1, hnd, -, hM⟩
      · exact Or.inl ⟨hv0, fun B hB => absurd (kwKey_verts hB hQinc) (by wr_omega)⟩
      · exact Or.inr ⟨hv1, hnd, hM⟩
    have hvc := lcViolCost_le (s := s1) (p := p) hQr hQl
    have hvR : v = 1 → ∀ e ∈ mb', e ∈ R := by
      intro _ e he
      rcases hvout with ⟨hv0, -⟩ | ⟨-, -, hMQ, -⟩
      · wr_omega
      · exact hIR e (hQsub.subset (hMQ e he))
    sep_run
    all_goals unfold kwGuessCost; wr_omega
  · -- `|I| ≤ T`: the recursion of Lemma 7.3 on `I` and the seed `Z`, and the tests.
    have hIT : I.length ≤ T := by wr_omega
    have hIf : I.toFinset = kwInc S.toHGraph (kwSelL bdl D 2).toFinset A.toFinset := hcoll.full hIT
    sep_step
    have hrOk : (KwRunIn.mk L S A arest I (ibuf.drop I.length) (kwSelL bdl D 1)
        (zbuf.drop (kwSelL bdl D 1).length) vOut bdOut cb mb qb out best bv bl s1 k r p).Ok w := by
      refine ⟨hV, hAn, hAE, hcoll.nodup, hIE, hZn, hrk, hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hmb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbest, hA⟩ <;> dsimp only [KwRunIn.T] <;>
        (try rw [← hT]) <;> try (first | wr_omega | (simp; wr_omega))
      · rw [List.length_drop, Nat.add_sub_cancel' hIl]; exact hvO
      · rw [List.length_drop, Nat.add_sub_cancel' hIl]; exact hbO
    have hqP' : qP + (p * (s1 + 1) ^ r + 1) < 2 ^ w := by rw [← hT]; wr_omega
    have hIp : iP + (I.length + (ibuf.drop I.length).length) < 2 ^ w := by simp; wr_omega
    have hZp : zP + ((kwSelL bdl D 1).length + (zbuf.drop (kwSelL bdl D 1).length).length) <
        2 ^ w := by simp; wr_omega
    have hAp : aP + (A.length + arest.length) < 2 ^ w := haP
    sep_step from (KwRunIn.mk L S A arest I (ibuf.drop I.length) (kwSelL bdl D 1)
        (zbuf.drop (kwSelL bdl D 1).length) vOut bdOut cb mb qb out best bv bl s1 k r p)
    have hro : KwRunOut S.toHGraph s1 k p A I (kwSelL bdl D 1) c mb' bv' := by assumption
    have hir : irest'.length = (ibuf.drop I.length).length := by assumption
    have hzr : zrest'.length = (zbuf.drop (kwSelL bdl D 1).length).length := by assumption
    rw [List.length_drop] at hir hzr
    have hil' : (I ++ irest').length = ibuf.length := by simp; wr_omega
    have hzl' : (kwSelL bdl D 1 ++ zrest').length = zbuf.length := by simp; wr_omega
    have hfin := kwGuessOut_of_run hZn hIf hro
    have hrc : kwRunCost A.length (kwSelL bdl D 1).length s1 k r p (p * (s1 + 1) ^ r) ≤
        kwRunCost A.length D.length s1 k r p T := by rw [← hT]; exact kwRunCost_mono hZl
    sep_run
    dsimp only [KwRunIn.T] at *
    unfold kwGuessCost
    wr_omega

theorem kwGuess_meets {w : ℕ} {p : Program} {f selP collectP violP runP : ℕ}
    (hp : p.procs[f]? = some (kwGuess selP collectP violP runP))
    (hsel : Meets w p selP ((kwSelSpec w).withCost fun x _ => 40 * x.2.1.length + 20))
    (hcol : Meets w p collectP ((kwCollectSpec w).withCost fun x _ =>
      kwCollectCost x.2.2.1.length x.2.2.2.1.length x.2.2.2.2.2))
    (hviol : Meets w p violP ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2))
    (hrun : Meets w p runP ((kwRunSpec w).withCost fun x _ =>
      kwRunCost x.A.length x.Z.length x.s1 x.k x.r x.p x.T)) :
    Meets w p f ((kwGuessSpec w).withCost fun x _ =>
      kwGuessCost x.A.length x.D.length x.s1 x.k x.r x.p x.T) := by
  rw [← kwGuessSpecOn_univ]
  rw [← kwRunSpecOn_univ] at hrun
  exact kwGuess_meetsOn _ hp hsel hcol hviol hrun

end MinorDecomp
