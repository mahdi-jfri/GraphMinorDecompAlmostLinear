module

public import MinorDecomp.Lean.UpWLFilter
import WordRAM.Std.Sort
import MinorDecomp.Wram.FastArithHook

/-!
# One step of Korhonen's Lemma 10.1

The program `kpStep` runs Case 1 of the proof of Lemma 10.1 once. The set
`R` of hyperedges of one torso is given by the test `kpIn eh hn nd` (`kpR`). On the list `A'`
of `A ∪ C₁ ∪ … ∪ C_h`, which is the start of the array at `aP`, it runs Lemma 7.4 (`kwMain`):

* `1`: a multiplicity-`p`-violator in `R`;
* `0`: the complement of `A'` is `k`-well-linked;
* otherwise a set `B` (`KwSplit`). Then `kpFilter` writes `B' = B ∩ R` right after `A'`. If `B'`
  has more than `T = p s^r` hyperedges, the test of Lemma 7.3 (`lcViol`) finds a
  multiplicity-`p`-violator in its first `T + 1` hyperedges, since they lie on fewer than `s`
  vertices, and the result is `1`. Otherwise the result is `|B'| + 2`.

The step takes `kwMainCost + 50 |best| + lcViolBound + O(1)` steps (`kpStepCost`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

/-- The hyperedges that pass the test of `kpFilter`. -/
@[expose] def kpR (eh hn : List ℕ) (nd : ℕ) : Set ℕ := {e | kpIn eh hn nd e}

lemma kpSel_toFinset {G : HGraph ℕ ℕ} {eh hn : List ℕ} {nd : ℕ} {B : List ℕ}
    (hB : B.toFinset ⊆ G.edges) :
    (kpSel eh hn nd B).toFinset = B.toFinset ∩ G.edgesIn (kpR eh hn nd) := by
  ext e
  simp only [List.mem_toFinset, mem_kpSel, Finset.mem_inter, mem_edgesIn]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, hB (List.mem_toFinset.mpr h1), h2⟩
  · rintro ⟨h1, -, h2⟩
    exact ⟨h1, h2⟩

/-- The three ends of `kpStep` for the result `c`: `1` with a multiplicity-`p`-violator in `R`
at `mb`, `0` when the complement of `A` is `k`-well-linked, and `c ≥ 2` with the first `c - 2`
entries of `arest` listing `B ∩ R` for a set `B` of Lemma 7.4, with at most `T` of them. -/
@[expose] def KpStepOut (G : HGraph ℕ ℕ) (R : Set ℕ) (s k p T : ℕ) (A : List ℕ) (c : ℕ)
    (mb arest : List ℕ) : Prop :=
  (c = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset ∧ ∀ e ∈ mb, e ∈ R) ∨
    (c = 0 ∧ G.IsKWellLinked k (G.compl A.toFinset)) ∨
    (2 ≤ c ∧ c - 2 ≤ T ∧ c - 2 ≤ arest.length ∧ (arest.take (c - 2)).Nodup ∧
      ∃ B, KwSplit G s k A.toFinset B ∧ (arest.take (c - 2)).toFinset = B ∩ G.edgesIn R)

/-- The input of `kpStep`: the input of Lemma 7.4 and the arrays of the test. -/
structure KpStepIn where
  x : KwMainIn
  eh : List ℕ
  hn : List ℕ
  nd : ℕ

wram_def kpStep (kwP filtP violP : ℕ)
    (descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
      outP, posP, bestP, resP, s, k, r, p, ehP, hnP, nd, tt) {
  c := kwP(descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP, mP,
    qP, outP, posP, bestP, resP, s, k, r, p)
  if c < 2 { return c }
  bl := c - 2
  dPos := aP + aLen
  m := filtP(ehP, hnP, nd, bestP, bl, dPos)
  if tt < m {
    s1 := s - 1
    tt1 := tt + 1
    v := violP(descP, dPos, tt1, vOutP, bdOutP, hdrP, cP, cntP, s1, r, p, mP)
    return 1
  }
  c2 := m + 2
  return c2
}

/-- The spec of `kpStep`: the pre of Lemma 7.4 for `R = kpR eh hn nd`, the arrays `eh` and `hn`
of the test, which give a valid test for every hyperedge, and room for `best` after `A`. -/
@[expose] def kpStepSpec (w : ℕ) : Spec KpStepIn where
  pre := fun y args => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ) (b1 : ℕ)
      (ehP : ℕ) (hnP : ℕ),
    ⌜args = [y.x.L.descP, aP, y.x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP,
        hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, y.x.s, y.x.k, y.x.r, y.x.p, ehP, hnP,
        y.nd, y.x.T] ∧ y.x.OkOn w (kpR y.eh y.hn y.nd) ∧
      (∀ e ∈ y.x.S.toHGraph.edges, e < y.eh.length ∧ y.eh.getD e 0 < y.hn.length) ∧
      y.x.best.length ≤ y.x.arest.length ∧
      aP + (y.x.A.length + y.x.arest.length) < 2 ^ w ∧ bdAP + y.x.bdA.length < 2 ^ w ∧
      xsP + y.x.xbuf.length < 2 ^ w ∧ zP + y.x.zbuf.length < 2 ^ w ∧
      iP + y.x.ibuf.length < 2 ^ w ∧ vOutP + y.x.vOut.length < 2 ^ w ∧
      bdOutP + y.x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (y.x.s + 1) < 2 ^ w ∧
      qP + (y.x.T + 1) < 2 ^ w ∧ outP + y.x.out.length < 2 ^ w ∧
      bestP + y.x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w⌝ *
    hgAssn y.x.L y.x.S * Assn.list aP (y.x.A ++ y.x.arest) * Assn.list bdAP y.x.bdA *
    Assn.list dP y.x.dbuf * Assn.list xsP y.x.xbuf * Assn.list zP y.x.zbuf *
    Assn.list emAP (List.replicate y.x.S.capE 0) * Assn.list iP y.x.ibuf *
    Assn.list emP (List.replicate y.x.S.capE 0) * Assn.list vOutP y.x.vOut *
    Assn.list bdOutP y.x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP y.x.cb *
    Assn.list cntP (List.replicate (y.x.s + 1) 0) * Assn.list mP y.x.mb * Assn.list qP y.x.qb *
    Assn.list outP y.x.out * (posP ↦ z) * Assn.list bestP y.x.best * (resP ↦ b0) *
    (resP + 1 ↦ b1) * Assn.list ehP y.eh * Assn.list hnP y.hn
  post := fun y args c => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ)
      (iP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ)
      (qP : ℕ) (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ)
      (b1 : ℕ) (ehP : ℕ) (hnP : ℕ) (arest' : List ℕ) (bdA' : List ℕ) (dbuf' : List ℕ)
      (xbuf' : List ℕ) (zbuf' : List ℕ) (ibuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ)
      (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (best' : List ℕ),
    ⌜args = [y.x.L.descP, aP, y.x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP,
        hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, y.x.s, y.x.k, y.x.r, y.x.p, ehP, hnP,
        y.nd, y.x.T] ∧
      arest'.length = y.x.arest.length ∧ bdA'.length = y.x.bdA.length ∧
      dbuf'.length = y.x.dbuf.length ∧ xbuf'.length = y.x.xbuf.length ∧
      zbuf'.length = y.x.zbuf.length ∧ ibuf'.length = y.x.ibuf.length ∧
      vOut'.length = y.x.vOut.length ∧ bdOut'.length = y.x.bdOut.length ∧
      cb'.length = y.x.cb.length ∧ mb'.length = y.x.mb.length ∧ qb'.length = y.x.qb.length ∧
      out'.length = y.x.out.length ∧ best'.length = y.x.best.length ∧
      KpStepOut y.x.S.toHGraph (kpR y.eh y.hn y.nd) y.x.s y.x.k y.x.p y.x.T y.x.A c mb'
        arest'⌝ *
    hgAssn y.x.L y.x.S * Assn.list aP (y.x.A ++ arest') * Assn.list bdAP bdA' *
    Assn.list dP dbuf' * Assn.list xsP xbuf' * Assn.list zP zbuf' *
    Assn.list emAP (List.replicate y.x.S.capE 0) * Assn.list iP ibuf' *
    Assn.list emP (List.replicate y.x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (y.x.s + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' * (resP ↦ b0) * (resP + 1 ↦ b1) *
    Assn.list ehP y.eh * Assn.list hnP y.hn

/-- The cost of `kpStep`: Lemma 7.4, the filter on at most `|best|` hyperedges, and the test of
Lemma 7.3 on `T + 1` hyperedges. -/
@[expose] def kpStepCost (a β s k r p bl : ℕ) : ℕ :=
  kwMainCost a β s k r p + 50 * bl + lcViolBound (p * s ^ r) (s - 1) r p + 200

set_option maxHeartbeats 4000000 in
theorem kpStep_meets {w : ℕ} {p : Program} {f kwP filtP violP : ℕ}
    (hp : p.procs[f]? = some (kpStep kwP filtP violP))
    (hkw : ∀ R, Meets w p kwP ((kwMainSpecOn w R).withCost fun x _ =>
      kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p))
    (hfilt : Meets w p filtP ((kpFilterSpec w).withCost fun x _ => 50 * x.2.2.2.2.1 + 30))
    (hviol : Meets w p violP ((lcViolSpec w).withCost fun x _ =>
      lcViolCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
        x.2.2.2.2.2.2.2.2.2)) :
    Meets w p f ((kpStepSpec w).withCost fun y _ =>
      kpStepCost y.x.A.length (y.x.S.toHGraph.lam y.x.A.toFinset) y.x.s y.x.k y.x.r y.x.p
        y.x.best.length) := by
  sep_enter ⟨⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out, best, s,
      k, r, p⟩, eh, hn, nd⟩
    with hOk hEH hbest haP hbAP hxsP hzP hiP hvOutP hbdOutP hhdrP hcntP hqP houtP hbestP hresP
  have hOk' := hOk
  obtain ⟨hV, hAn, hAE, hrk, hs, hk, hR, hAR, hun, hbA, hdb, hxb, hzb, hib, hTa, hTb, hvO, hbO,
    hcb, hmb, hqb, hout, hwD, hwI, hwA, hws, hwO, hwv, hwb, hwB, hA⟩ := hOk
  dsimp only [KwMainIn.T] at *
  have hkwR := hkw (kpR eh hn nd)
  sep_step from (⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩ : KwMainIn)
  have hout' : KwMainOut S.toHGraph s k p A c mb' best' := by assumption
  have hR1 : c = 1 → ∀ e ∈ mb', e ∈ kpR eh hn nd := by assumption
  have hal : arest'.length = arest.length := by assumption
  have hbl : best'.length = best.length := by assumption
  have hvl : vOut'.length = vOut.length := by assumption
  have hbol : bdOut'.length = bdOut.length := by assumption
  have hcbl : cb'.length = cb.length := by assumption
  have hmbl : mb'.length = mb.length := by assumption
  have hibl : ibuf'.length = ibuf.length := by assumption
  sep_step
  · -- `c < 2`: a violator or `Ā` is `k`-well-linked
    have hc2 : c < 2 := by assumption
    have hfin : KpStepOut S.toHGraph (kpR eh hn nd) s k p (p * s ^ r) A c mb' arest' := by
      rcases hout' with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
      · exact Or.inl ⟨h1, h2, h3, hR1 h1⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · wr_omega
    sep_run
    all_goals unfold kpStepCost; wr_omega
  · have hc2 : 2 ≤ c := by assumption
    obtain ⟨-, hblen, hbnd, hsplit⟩ : 2 ≤ c ∧ c - 2 ≤ best'.length ∧
        (best'.take (c - 2)).Nodup ∧ KwSplit S.toHGraph s k A.toFinset (best'.take (c - 2)).toFinset := by
      rcases hout' with ⟨h1, -⟩ | ⟨h1, -⟩ | h
      · wr_omega
      · wr_omega
      · exact h
    have hBsub : (best'.take (c - 2)).toFinset ⊆ S.toHGraph.edges :=
      hsplit.1.trans (S.toHGraph.compl_subset _)
    sep_step
    sep_step
    sep_step
    sep_apply (Assn.list_append aP A arest')
    have hin : ∀ e ∈ best'.take (c - 2), e < eh.length ∧ eh.getD e 0 < hn.length :=
      fun e he => hEH e (hBsub (List.mem_toFinset.mpr he))
    have hwb2 : c - 2 + 1 < 2 ^ w := by wr_omega
    have hbY : c - 2 ≤ arest'.length := by wr_omega
    sep_step from (eh, hn, nd, best', c - 2, arest')
    have hm : m = (kpSel eh hn nd (best'.take (c - 2))).length := by assumption
    obtain ⟨B', hB'⟩ : ∃ B', B' = kpSel eh hn nd (best'.take (c - 2)) := ⟨_, rfl⟩
    rw [← hB'] at hm ⊢
    have hB'l : B'.length ≤ c - 2 := by
      rw [hB']; exact (kpSel_length_le _ _ _ _).trans (by simp)
    have hB'nd : B'.Nodup := by rw [hB']; exact hbnd.filter _
    have hB'R : ∀ e ∈ B', e ∈ kpR eh hn nd := fun e he => by
      rw [hB'] at he; exact (mem_kpSel.mp he).2
    have hB'B : ∀ e ∈ B', e ∈ best'.take (c - 2) := fun e he => by
      rw [hB'] at he; exact (mem_kpSel.mp he).1
    have hB'set : B'.toFinset = (best'.take (c - 2)).toFinset ∩
        S.toHGraph.edgesIn (kpR eh hn nd) := by
      rw [hB']; exact kpSel_toFinset hBsub
    have hrl : (B' ++ arest'.drop m).length = arest'.length := by simp; wr_omega
    sep_step
    · -- more than `T` hyperedges: a violator in the first `T + 1`
      have hTm : p * s ^ r < m := by assumption
      sep_step
      sep_step
      sep_step
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = B'.take (p * s ^ r + 1) := ⟨_, rfl⟩
      have hQl : Q.length = p * s ^ r + 1 := by rw [hQ]; simp; wr_omega
      have hQsub : Q.Sublist B' := hQ ▸ List.take_sublist _ _
      have hQnd : Q.Nodup := hQsub.nodup hB'nd
      have hQE : ∀ e ∈ Q, e ∈ S.toHGraph.edges := fun e he =>
        hBsub (List.mem_toFinset.mpr (hB'B e (hQsub.subset he)))
      have hQr : ∀ e ∈ Q, (S.toHGraph.inc e).card ≤ r := fun e he =>
        card_inc_le_of_rank hrk (hQE e he)
      have hQbig : p * (s - 1 + 1) ^ r < Q.length := by
        rw [Nat.sub_add_cancel hs, hQl]; wr_omega
      have hQsum : (Q.map fun e => (S.toHGraph.inc e).card).sum ≤ r * ibuf.length := by
        refine (sum_card_le_of_rank hQr).trans ?_
        rw [hQl, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by wr_omega)
      have hQeq : (B' ++ arest'.drop m).take (p * s ^ r + 1) = B'.take (p * s ^ r + 1) :=
        List.take_append_of_le_length (by wr_omega)
      have hsplitQ : Assn.list (aP + A.length) (B' ++ arest'.drop m) =
          Assn.list (aP + A.length) Q * Assn.list (aP + A.length + Q.length)
            ((B' ++ arest'.drop m).drop Q.length) := by
        rw [hQl, hQ, ← hQeq]; exact list_split _ (by simp; wr_omega)
      sep_apply hsplitQ
      obtain ⟨hdesc, hvD, -, hvM, heH, hiV, -, -, heiN⟩ := id hA
      have hQp : aP + A.length + Q.length < 2 ^ w := by rw [hQl]; wr_omega
      have hQw : Q.length + 1 < 2 ^ w := by rw [hQl]; wr_omega
      have hQcb : Q.length ≤ cb'.length := by rw [hQl]; wr_omega
      have hQv : (Q.map fun e => (S.toHGraph.inc e).card).sum ≤ vOut'.length := by wr_omega
      have hQb : (Q.map fun e => (S.toHGraph.inc e).card).sum ≤ bdOut'.length := by wr_omega
      have hs2 : s - 1 + 2 < 2 ^ w := by wr_omega
      have hcnt' : cntP + (s - 1 + 1 + 1) < 2 ^ w := by wr_omega
      have hvP' : vOutP + vOut'.length < 2 ^ w := by wr_omega
      have hbP' : bdOutP + bdOut'.length < 2 ^ w := by wr_omega
      have hmb' : mb'.length = p + 1 := by wr_omega
      sep_apply (show Assn.list cntP (List.replicate (s + 1) 0) =
          Assn.list cntP (List.replicate (s - 1 + 1 + 1) 0) by
        rw [show s - 1 + 1 + 1 = s + 1 by wr_omega])
      sep_step
      rw [show tt1 = Q.length by rw [hQl]; wr_omega]
      sep_step
      sep_step from (L, S, Q, vOut', bdOut', cb', mb', s - 1, r, p)
      have hvout : LcViolOut S.toHGraph Q (s - 1) p v mb'_1 := by assumption
      sep_apply hsplitQ.symm
      sep_apply (Assn.list_append aP A (B' ++ arest'.drop m)).symm
      sep_apply (show Assn.list cntP (List.replicate (s - 1 + 1 + 1) 0) =
          Assn.list cntP (List.replicate (s + 1) 0) by
        rw [show s - 1 + 1 + 1 = s + 1 by wr_omega])
      have hVQ : (S.toHGraph.edgeVerts Q.toFinset).card ≤ s - 1 := by
        have h1 : Q.toFinset ⊆ (best'.take (c - 2)).toFinset := fun e he =>
          List.mem_toFinset.mpr (hB'B e (hQsub.subset (List.mem_toFinset.mp he)))
        have := Finset.card_le_card (S.toHGraph.edgeVerts_mono h1)
        have := hsplit.2.1
        wr_omega
      have hfin : KpStepOut S.toHGraph (kpR eh hn nd) s k p (p * s ^ r) A 1 mb'_1
          (B' ++ arest'.drop m) := by
        rcases hvout with ⟨-, hbig⟩ | ⟨-, hnd, hMQ, hM⟩
        · wr_omega
        · exact Or.inl ⟨rfl, hnd, hM, fun e he => hB'R e (hQsub.subset (hMQ e he))⟩
      have hvc := lcViolCost_le (s := s - 1) (p := p) hQr hQl
      sep_run
      all_goals unfold kpStepCost; wr_omega
    · -- `B' = B ∩ R` is the next class
      have hTm : m ≤ p * s ^ r := by assumption
      sep_step
      sep_apply (Assn.list_append aP A (B' ++ arest'.drop m)).symm
      have htk : (B' ++ arest'.drop m).take (m + 2 - 2) = B' := by
        rw [show m + 2 - 2 = m by wr_omega, hm, List.take_left' rfl]
      have hfin : KpStepOut S.toHGraph (kpR eh hn nd) s k p (p * s ^ r) A (m + 2) mb'
          (B' ++ arest'.drop m) := by
        refine Or.inr (Or.inr ⟨by wr_omega, by wr_omega, by simp; wr_omega, ?_, _, hsplit, ?_⟩)
        · rw [htk]; exact hB'nd
        · rw [htk]; exact hB'set
      sep_run
      all_goals unfold kpStepCost; wr_omega

end MinorDecomp
