module

public import MinorDecomp.Lean.TangleUnbrAlgoTest
import MinorDecomp.Wram.FastArithHook

/-!
# The linkedness tests of Korhonen's Lemma 11.2

After the geometric checks in Section 11 of arXiv:2411.02658v1, the algorithm
uses Lemma 7.4 for the complement, then Lemma 7.2 for the candidate itself.
Both tests decide ordinary well-linkedness because the boundary order is less
than `k`. A multiplicity-3 violator is returned without running the second test.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The two possible decisions of Lemma 11.2, or its multiplicity-3 violator. -/
def ConnChipTestOut (G : HGraph ℕ ℕ) (s k : ℕ) (A : Finset ℕ) (r : ℕ) (mb : List ℕ) : Prop :=
  (r = 0 ∧ ¬ G.IsConnChip s k A) ∨ (r = 1 ∧ G.IsConnChip s k A) ∨
    (r = 2 ∧ mb.Nodup ∧ G.IsMultViolator 3 mb.toFinset)

/-- Workspace for Lemma 7.4 and a separate primal-graph area for Lemma 7.2. -/
structure ConnChipLinkedIn extends KwMainIn where
  gEs : List ℕ
  flags : List ℕ

/-- The last two tests of Lemma 11.2. -/
wram_def connChipLinked (kwP wlP : ℕ)
    (descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP,
      mP, qP, outP, posP, bestP, resP, s, k, r, p, gBufP, lsTankP, fP) {
  c := kwP(descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP,
    cntP, mP, qP, outP, posP, bestP, resP, s, k, r, p)
  if c == 1 { return 2 }
  if c == 0 { skip } else { return 0 }
  hit := wlP(descP, aP, aLen, vOutP, bdOutP, hdrP, gBufP, lsTankP, k, fP)
  if hit == 1 { return 0 }
  return 1
}

/-- Lemma 11.2 after the geometric checks. The pre includes the workspace of
`kwMain` and `lsWl`. The post preserves the stored graph, the candidate list,
and the array containing a violator if one is returned. -/
def connChipLinkedSpec (w : ℕ) : Spec ConnChipLinkedIn where
  pre := fun x args => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (b0 : ℕ) (b1 : ℕ) (gBufP : ℕ) (lsTankP : ℕ) (fP : ℕ) (g0 : ℕ) (g1 : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP,
        cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p, gBufP, lsTankP, fP] ∧ x.toKwMainIn.Ok w ∧ x.p = 3 ∧
      x.S.toHGraph.lam x.A.toFinset < x.k ∧ 2 ≤ x.A.length ∧
      2 ≤ (x.S.toHGraph.compl x.A.toFinset).card ∧
      (x.S.toHGraph.edgeVerts x.A.toFinset).card ≤ x.s ∧
      x.S.toHGraph.IsInternallyConnected x.A.toFinset ∧
      lsSumInc x.S.toHGraph x.A ≤ x.vOut.length ∧
      lsSumInc x.S.toHGraph x.A ≤ x.bdOut.length ∧
      2 * lsSumSq x.S.toHGraph x.A ≤ x.gEs.length ∧ x.flags.length = x.A.length ∧
      x.A.length + lsSumInc x.S.toHGraph x.A + 2 < 2 ^ w ∧ 15 < 2 ^ w ∧
      gBufP + 2 + x.gEs.length < 2 ^ w ∧
      lsTankP + (lsSumInc x.S.toHGraph x.A + 1 + 4 * lsSumSq x.S.toHGraph x.A +
        (20 * lsSumInc x.S.toHGraph x.A + 5)) < 2 ^ w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ bdAP + x.bdA.length < 2 ^ w ∧
      xsP + x.xbuf.length < 2 ^ w ∧ zP + x.zbuf.length < 2 ^ w ∧ iP + x.ibuf.length < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1) < 2 ^ w ∧ qP + (x.toKwMainIn.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧
      bestP + x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list aP (x.A ++ x.arest) * Assn.list bdAP x.bdA *
    Assn.list dP x.dbuf * Assn.list xsP x.xbuf * Assn.list zP x.zbuf *
    Assn.list emAP (List.replicate x.S.capE 0) * Assn.list iP x.ibuf *
    Assn.list emP (List.replicate x.S.capE 0) * Assn.list vOutP x.vOut *
    Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP x.cb *
    Assn.list cntP (List.replicate (x.s + 1) 0) * Assn.list mP x.mb * Assn.list qP x.qb *
    Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best * (resP ↦ b0) * (resP + 1 ↦ b1) *
    (gBufP ↦ g0) * (gBufP + 1 ↦ g1) * Assn.list (gBufP + 2) x.gEs *
    Assn.tank lsTankP (lsSumInc x.S.toHGraph x.A + 1 + 4 * lsSumSq x.S.toHGraph x.A +
      (20 * lsSumInc x.S.toHGraph x.A + 5)) * Assn.list fP x.flags
  post := fun x args r => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ)
      (iP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ)
      (qP : ℕ) (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (gBufP : ℕ) (lsTankP : ℕ)
      (fP : ℕ) (mb' : List ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP,
        hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s, x.k, x.r, x.p,
        gBufP, lsTankP, fP] ∧ mb'.length = x.mb.length ∧
      ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset r mb'⌝ *
    hgAssn x.L x.S * Assn.list aP x.A * Assn.list mP mb' *
    Assn.list emAP (List.replicate x.S.capE 0) *
    Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list cntP (List.replicate (x.s + 1) 0)

/-- Cost of the two local-search procedures and their fixed control overhead. -/
def connChipLinkedCost (x : ConnChipLinkedIn) : ℕ :=
  kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p +
    lsWlCost x.S.toHGraph x.A x.k + 150

set_option maxHeartbeats 1200000 in
/-- Lemma 11.2, the linkedness tests, with the costs of Lemmas 7.4 and 7.2. -/
theorem connChipLinked_meets {w : ℕ} {prog : Program} {f kwP wlP : ℕ}
    (hp : prog.procs[f]? = some (connChipLinked kwP wlP))
    (hkw : Meets w prog kwP ((kwMainSpec w).withCost fun x _ =>
      kwMainCost x.A.length (x.S.toHGraph.lam x.A.toFinset) x.s x.k x.r x.p))
    (hwl : Meets w prog wlP ((lsWlSpec w).withCost fun x _ =>
      lsWlCost x.2.1.toHGraph x.2.2.1 x.2.2.2.2.2.2.2)) :
    Meets w prog f ((connChipLinkedSpec w).withCost fun x _ => connChipLinkedCost x) := by
  sep_enter x with hOk hp3 hboundary hleft hright hvertices hconnected hv hb hsq hf hfit hw
    hgP htP haP hbdAP hxsP hzP hiP hvOutP hbdOutP hhdrP hcntP hqP houtP hbestP hresP
  have hV := hOk.hV
  have hnd := hOk.hAn
  have hAE := hOk.hAE
  have hA : x.A.toFinset ⊆ x.S.toHGraph.edges := fun e he => hAE e (List.mem_toFinset.mp he)
  have hCcard : x.A.toFinset.card = x.A.length := List.toFinset_card_of_nodup hnd
  have hLS := hOk.hA
  obtain ⟨hdesc, hdeg, _, hmark, hhead, hinc, _, _, hnext⟩ := hLS
  unfold connChipLinkedCost
  sep_step from x.toKwMainIn
  have hout : KwMainOut x.S.toHGraph x.s x.k 3 x.A c mb' best' := by
    rwa [← hp3]
  have htest := hout.connChip_test hboundary
  have hmblen : mb'.length = x.mb.length := by assumption
  sep_apply (Assn.list_append aP x.A arest')
  sep_step
  · have hgood : ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset 2 mb' := by
      rcases htest with h | h | h
      · exact Or.inr (Or.inr ⟨rfl, h.2⟩)
      · wr_omega
      · wr_omega
    sep_run
  · sep_step
    sep_step
    · have hcomp : x.S.toHGraph.IsWellLinked (x.S.toHGraph.compl x.A.toFinset) := by
        rcases htest with h | h | h
        · wr_omega
        · exact h.2
        · wr_omega
      sep_step
      sep_step from (x.L, x.S, x.A, vOut', bdOut', x.gEs, x.flags, x.k)
      sep_step
      · have hgood : ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset 0 mb' :=
          Or.inl ⟨rfl, (h_15 hcond_2).not_connChip⟩
        sep_run
      · have hkwl := (h_16 hcond_2).2
        have hchip : x.S.toHGraph.IsConnChip x.s x.k x.A.toFinset :=
          ⟨hA, hboundary, hCcard.symm ▸ hleft, hright, hvertices, hconnected,
            hkwl.isWellLinked_of_lam_le hboundary.le, hcomp⟩
        have hgood : ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset 1 mb' :=
          Or.inr (Or.inl ⟨rfl, hchip⟩)
        sep_run
    · have hgood : ConnChipTestOut x.S.toHGraph x.s x.k x.A.toFinset 0 mb' := by
        rcases htest with h | h | h
        · wr_omega
        · wr_omega
        · exact Or.inl ⟨rfl, h.2⟩
      sep_run

end MinorDecomp
