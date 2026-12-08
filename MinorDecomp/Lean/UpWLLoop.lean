module

public import MinorDecomp.Lean.UpWLStep
public import MinorDecomp.Lean.DownWLPartState
import MinorDecomp.Wram.FastArithHook

/-!
# Case 1 of Korhonen's Lemma 10.1, as a loop

The program `kpLoop` runs `kpStep` again and again. It keeps the classes `C₁, …, C_h` right
after `A` in the array at `aP` and the ends of their segments in the array at `enP`
(`pwEnds |A|`). Each step either stops the loop (a violator, or the last class is
`k`-well-linked) or adds the class `B ∩ R` (`KpInv.split`). Since
`h + 1 ≤ ∑ 2^{λ(C_i)} + 2^{λ(C_{h+1})} ≤ 2^{λ(A)}`, at most `2^{λ(A)}` steps run, and
`A ∪ C₁ ∪ … ∪ C_h` has at most `|A| + 2^{λ(A)} T` hyperedges (`kpAMax`), where `T = p s^r`.

The result is `1` with a multiplicity-`p`-violator in `R`, or `h + 2` with the classes, which
satisfy the invariant `KpInv` and whose last class is `k`-well-linked (`KpLoopOut`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph DownWL

/-- The bound `|A| + 2^{λ(A)} T` on the number of hyperedges of `A ∪ C₁ ∪ … ∪ C_h`. -/
@[expose] def kpAMax (x : KwMainIn) : ℕ :=
  x.A.length + 2 ^ x.S.toHGraph.lam x.A.toFinset * x.T

/-- How the loop stops: a violator in `R`, or the complement of `A ∪ C₁ ∪ … ∪ C_h` is
`k`-well-linked. -/
@[expose] def KpExit (G : HGraph ℕ ℕ) (R : Set ℕ) (k p : ℕ) (A : List ℕ) (Cs : List (List ℕ))
    (c : ℕ) (mb : List ℕ) : Prop :=
  (c = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset ∧ ∀ e ∈ mb, e ∈ R) ∨
    (c = 0 ∧ G.IsKWellLinked k (G.compl (A ++ Cs.flatten).toFinset))

/-- The ends of `kpLoop`: `1` with a violator in `R`, or `h + 2` with `h` classes that satisfy
the invariant of Lemma 10.1 and whose last class is `k`-well-linked. -/
@[expose] def KpLoopOut (G : HGraph ℕ ℕ) (R : Set ℕ) (s k p M : ℕ) (A : List ℕ)
    (v : ℕ) (Cs : List (List ℕ)) (mb : List ℕ) : Prop :=
  (v = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset ∧ ∀ e ∈ mb, e ∈ R) ∨
    (v = Cs.length + 2 ∧ KpInv G R s k M A Cs ∧ G.IsKWellLinked k (kpLast G R A Cs))

/-- The input of `kpLoop`: that of `kpStep` and the array of the ends. -/
structure KpLoopIn where
  y : KpStepIn
  en : List ℕ

wram_def kpLoop (stepP : ℕ)
    (descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
      outP, posP, bestP, resP, s, k, r, p, ehP, hnP, nd, tt, enP) {
  n := aLen
  h := 0
  go := 1
  while go == 1 {
    c := stepP(descP, aP, n, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP,
      mP, qP, outP, posP, bestP, resP, s, k, r, p, ehP, hnP, nd, tt)
    if c < 2 {
      go := 0
    } else {
      m := c - 2
      n := n + m
      mem[enP + h] := n
      h := h + 1
    }
  }
  if c == 1 { return 1 }
  h2 := h + 2
  return h2
}

/-- The spec of `kpLoop`. The pre is that of `kpStep` for `A`, with room for `kpAMax`
hyperedges in the arrays of Lemma 7.4 and for `2^{λ(A)} T + |best|` hyperedges after `A`, a
non-empty `R \ A`, and an array of at least `2^{λ(A)}` words for the ends. -/
@[expose] def kpLoopSpec (w : ℕ) : Spec KpLoopIn where
  pre := fun z args => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z0 : ℕ) (b0 : ℕ) (b1 : ℕ)
      (ehP : ℕ) (hnP : ℕ) (enP : ℕ),
    ⌜args = [z.y.x.L.descP, aP, z.y.x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, z.y.x.s, z.y.x.k, z.y.x.r,
        z.y.x.p, ehP, hnP, z.y.nd, z.y.x.T, enP] ∧ z.y.x.OkOn w (kpR z.y.eh z.y.hn z.y.nd) ∧
      (∀ e ∈ z.y.x.S.toHGraph.edges, e < z.y.eh.length ∧ z.y.eh.getD e 0 < z.y.hn.length) ∧
      (z.y.x.S.toHGraph.edgesIn (kpR z.y.eh z.y.hn z.y.nd) \ z.y.x.A.toFinset).Nonempty ∧
      kpAMax z.y.x * z.y.x.r ≤ z.y.x.bdA.length ∧ kpAMax z.y.x * z.y.x.r ≤ z.y.x.dbuf.length ∧
      kpAMax z.y.x * z.y.x.r ≤ z.y.x.xbuf.length ∧
      kpAMax z.y.x * z.y.x.r + z.y.x.k ≤ z.y.x.zbuf.length ∧
      kpAMax z.y.x + 2 * z.y.x.T + 1 ≤ z.y.x.ibuf.length ∧
      kpAMax z.y.x * z.y.x.r + z.y.x.k + 4 < 2 ^ w ∧
      2 ^ z.y.x.S.toHGraph.lam z.y.x.A.toFinset * z.y.x.T + z.y.x.best.length ≤
        z.y.x.arest.length ∧
      2 ^ z.y.x.S.toHGraph.lam z.y.x.A.toFinset ≤ z.en.length ∧ enP + z.en.length < 2 ^ w ∧
      aP + (z.y.x.A.length + z.y.x.arest.length) < 2 ^ w ∧ bdAP + z.y.x.bdA.length < 2 ^ w ∧
      xsP + z.y.x.xbuf.length < 2 ^ w ∧ zP + z.y.x.zbuf.length < 2 ^ w ∧
      iP + z.y.x.ibuf.length < 2 ^ w ∧ vOutP + z.y.x.vOut.length < 2 ^ w ∧
      bdOutP + z.y.x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (z.y.x.s + 1) < 2 ^ w ∧
      qP + (z.y.x.T + 1) < 2 ^ w ∧ outP + z.y.x.out.length < 2 ^ w ∧
      bestP + z.y.x.best.length < 2 ^ w ∧ resP + 2 < 2 ^ w⌝ *
    hgAssn z.y.x.L z.y.x.S * Assn.list aP (z.y.x.A ++ z.y.x.arest) *
    Assn.list bdAP z.y.x.bdA * Assn.list dP z.y.x.dbuf * Assn.list xsP z.y.x.xbuf *
    Assn.list zP z.y.x.zbuf * Assn.list emAP (List.replicate z.y.x.S.capE 0) *
    Assn.list iP z.y.x.ibuf * Assn.list emP (List.replicate z.y.x.S.capE 0) *
    Assn.list vOutP z.y.x.vOut * Assn.list bdOutP z.y.x.bdOut * (hdrP ↦ a0) *
    (hdrP + 1 ↦ a1) * Assn.list cP z.y.x.cb *
    Assn.list cntP (List.replicate (z.y.x.s + 1) 0) * Assn.list mP z.y.x.mb *
    Assn.list qP z.y.x.qb * Assn.list outP z.y.x.out * (posP ↦ z0) *
    Assn.list bestP z.y.x.best * (resP ↦ b0) * (resP + 1 ↦ b1) * Assn.list ehP z.y.eh *
    Assn.list hnP z.y.hn * Assn.list enP z.en
  post := fun z args v => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ)
      (iP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ)
      (qP : ℕ) (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z0 : ℕ) (b0 : ℕ)
      (b1 : ℕ) (ehP : ℕ) (hnP : ℕ) (enP : ℕ) (Cs : List (List ℕ)) (ar : List ℕ)
      (bdA' : List ℕ) (dbuf' : List ℕ) (xbuf' : List ℕ) (zbuf' : List ℕ) (ibuf' : List ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ) (qb' : List ℕ)
      (out' : List ℕ) (best' : List ℕ),
    ⌜args = [z.y.x.L.descP, aP, z.y.x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, z.y.x.s, z.y.x.k, z.y.x.r,
        z.y.x.p, ehP, hnP, z.y.nd, z.y.x.T, enP] ∧
      ar.length + Cs.flatten.length = z.y.x.arest.length ∧ bdA'.length = z.y.x.bdA.length ∧
      dbuf'.length = z.y.x.dbuf.length ∧ xbuf'.length = z.y.x.xbuf.length ∧
      zbuf'.length = z.y.x.zbuf.length ∧ ibuf'.length = z.y.x.ibuf.length ∧
      vOut'.length = z.y.x.vOut.length ∧ bdOut'.length = z.y.x.bdOut.length ∧
      cb'.length = z.y.x.cb.length ∧ mb'.length = z.y.x.mb.length ∧
      qb'.length = z.y.x.qb.length ∧ out'.length = z.y.x.out.length ∧
      best'.length = z.y.x.best.length ∧ Cs.length ≤ z.en.length ∧
      KpLoopOut z.y.x.S.toHGraph (kpR z.y.eh z.y.hn z.y.nd) z.y.x.s z.y.x.k z.y.x.p z.y.x.T
        z.y.x.A v Cs mb'⌝ *
    hgAssn z.y.x.L z.y.x.S * Assn.list aP ((z.y.x.A ++ Cs.flatten) ++ ar) *
    Assn.list bdAP bdA' * Assn.list dP dbuf' * Assn.list xsP xbuf' * Assn.list zP zbuf' *
    Assn.list emAP (List.replicate z.y.x.S.capE 0) * Assn.list iP ibuf' *
    Assn.list emP (List.replicate z.y.x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (z.y.x.s + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z0) * Assn.list bestP best' * (resP ↦ b0) *
    (resP + 1 ↦ b1) * Assn.list ehP z.y.eh * Assn.list hnP z.y.hn *
    Assn.list enP (pwEnds z.y.x.A.length Cs ++ z.en.drop Cs.length)

/-- The cost of one turn of `kpLoop`: a step on at most `a` hyperedges of order at most `β`. -/
@[expose] def kpIterCost (a β s k r p bl : ℕ) : ℕ :=
  300000 * kwMainBound a β s k r p + 50 * bl + lcViolBound (p * s ^ r) (s - 1) r p + 300

/-- The cost of `kpLoop`: at most `2^{λ(A)}` turns. -/
@[expose] def kpLoopCost (a β s k r p bl : ℕ) : ℕ :=
  2 ^ β * kpIterCost (a + 2 ^ β * (p * s ^ r)) β s k r p bl + 50

lemma kwMainBound_mono {a a' β β' s k r p : ℕ} (ha : a ≤ a') (hb : β ≤ β') :
    kwMainBound a β s k r p ≤ kwMainBound a' β' s k r p := by
  unfold kwMainBound
  have h3 : 3 ^ β ≤ 3 ^ β' := Nat.pow_le_pow_right (by norm_num) hb
  have h1 : (β + 1) * (a + 1) ≤ (β' + 1) * (a' + 1) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h2 : (β + 1) * (a + 1) * (p + 1) * (s + 2) ^ (k + r + 3) * (r + 1) ^ 2 * (k + 1) ≤
      (β' + 1) * (a' + 1) * (p + 1) * (s + 2) ^ (k + r + 3) * (r + 1) ^ 2 * (k + 1) := by
    gcongr
  exact Nat.mul_le_mul h3 h2

/-- Writing the end of a new class after the ends of the classes `Cs`. -/
lemma kp_ends_set (d : ℕ) (Cs : List (List ℕ)) (en B : List ℕ) (h : Cs.length < en.length)
    {v : ℕ} (hv : v = d + Cs.flatten.length + B.length) :
    (pwEnds d Cs ++ en.drop Cs.length).set Cs.length v =
      pwEnds d (Cs ++ [B]) ++ en.drop (Cs ++ [B]).length := by
  have h1 := kp_set_after (P := pwEnds d Cs) (Y := en) (by simpa using h) v
  rw [length_pwEnds] at h1
  rw [h1, pwEnds_append, hv]
  simp

/-- The turns left: `2^{λ(A)} - h` while the loop runs. -/
@[expose] def kpLeft (β h go : ℕ) : ℕ := if go = 1 then 2 ^ β - h else 0

set_option maxHeartbeats 8000000 in
theorem kpLoop_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (kpLoop stepP))
    (hstep : Meets w p stepP ((kpStepSpec w).withCost fun y _ =>
      kpStepCost y.x.A.length (y.x.S.toHGraph.lam y.x.A.toFinset) y.x.s y.x.k y.x.r y.x.p
        y.x.best.length)) :
    Meets w p f ((kpLoopSpec w).withCost fun z _ =>
      kpLoopCost z.y.x.A.length (z.y.x.S.toHGraph.lam z.y.x.A.toFinset) z.y.x.s z.y.x.k
        z.y.x.r z.y.x.p z.y.x.best.length) := by
  sep_enter ⟨⟨⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out, best,
      s, k, r, p⟩, eh, hn, nd⟩, en⟩
    with hOk hEH hne hbA' hdb' hxb' hzb' hib' hwD' hroom hen henP haP hbAP hxsP hzP hiP hvOutP
      hbdOutP hhdrP hcntP hqP houtP hbestP hresP
  obtain ⟨hV, hAn, hAE, hrk, hs, hk, hR, hAR, hun, hbA, hdb, hxb, hzb, hib, hTa, hTb, hvO, hbO,
    hcb, hmb, hqb, hout, hwD, hwI, hwA, hws, hwO, hwv, hwb, hwB, hA⟩ := hOk
  dsimp only [KwMainIn.T, kpAMax] at *
  wr_set β := S.toHGraph.lam A.toFinset with hβ
  wr_set T := p * s ^ r with hT
  have hAs : A.toFinset ⊆ S.toHGraph.edgesIn (kpR eh hn nd) := fun e he =>
    mem_edgesIn.mpr ⟨hAE e (List.mem_toFinset.mp he), hAR e (List.mem_toFinset.mp he)⟩
  have hinit : KpInv S.toHGraph (kpR eh hn nd) s k T A [] := KpInv.init hR hAn hAs hne
  wr_set CI := kpIterCost (A.length + 2 ^ β * T) β s k r p best.length with hCI
  have h0l : (A ++ ([] : List (List ℕ)).flatten).length = A.length := by simp
  have h0r : arest.length + ([] : List (List ℕ)).flatten.length = arest.length := by simp
  have h0g : (1 : ℕ) = 1 ∨ (1 : ℕ) = 0 := Or.inl rfl
  have h0e : (1 : ℕ) = 0 → KpExit S.toHGraph (kpR eh hn nd) k p A [] 0 mb := fun h => absurd h (by norm_num)
  have hk0 : kpLeft β ([] : List (List ℕ)).length 1 = 2 ^ β := by simp [kpLeft]
  have hLC : kpLoopCost A.length β s k r p best.length = 2 ^ β * CI + 50 := by rw [hCI]; rfl
  sep_apply (show Assn.list aP (A ++ arest) =
      Assn.list aP ((A ++ ([] : List (List ℕ)).flatten) ++ arest) by simp)
  sep_apply (show Assn.list enP en =
      Assn.list enP (pwEnds A.length ([] : List (List ℕ)) ++ en.drop ([] : List (List ℕ)).length)
      by simp)
  sep_step
  sep_step
  sep_step
  sep_while (fun (q : List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, aP, A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP,
        mP, qP, outP, posP, bestP, resP, s, k, r, p, ehP, hnP, nd, T, enP,
        (A ++ q.1.flatten).length, q.1.length, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 0],
      KpInv S.toHGraph (kpR eh hn nd) s k T A q.1 ∧ (q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 1 ∨ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0) ∧ (q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = 0 → KpExit S.toHGraph (kpR eh hn nd) k p A q.1 q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.2.1) ∧
        q.2.1.length + q.1.flatten.length = arest.length ∧ q.2.2.1.length = bdA.length ∧
        q.2.2.2.1.length = dbuf.length ∧ q.2.2.2.2.1.length = xbuf.length ∧
        q.2.2.2.2.2.1.length = zbuf.length ∧ q.2.2.2.2.2.2.1.length = ibuf.length ∧
        q.2.2.2.2.2.2.2.1.length = vOut.length ∧ q.2.2.2.2.2.2.2.2.1.length = bdOut.length ∧
        q.2.2.2.2.2.2.2.2.2.1.length = cb.length ∧ q.2.2.2.2.2.2.2.2.2.2.1.length = mb.length ∧ q.2.2.2.2.2.2.2.2.2.2.2.1.length = qb.length ∧
        q.2.2.2.2.2.2.2.2.2.2.2.2.1.length = out.length ∧ q.2.2.2.2.2.2.2.2.2.2.2.2.2.1.length = best.length,
      kpLeft β q.1.length q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 * CI + 20,
      [hgAssn L S, Assn.list aP ((A ++ q.1.flatten) ++ q.2.1), Assn.list bdAP q.2.2.1,
        Assn.list dP q.2.2.2.1, Assn.list xsP q.2.2.2.2.1, Assn.list zP q.2.2.2.2.2.1,
        Assn.list emAP (List.replicate S.capE 0), Assn.list iP q.2.2.2.2.2.2.1,
        Assn.list emP (List.replicate S.capE 0), Assn.list vOutP q.2.2.2.2.2.2.2.1,
        Assn.list bdOutP q.2.2.2.2.2.2.2.2.1, hdrP ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hdrP + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Assn.list cP q.2.2.2.2.2.2.2.2.2.1,
        Assn.list cntP (List.replicate (s + 1) 0), Assn.list mP q.2.2.2.2.2.2.2.2.2.2.1, Assn.list qP q.2.2.2.2.2.2.2.2.2.2.2.1,
        Assn.list outP q.2.2.2.2.2.2.2.2.2.2.2.2.1, posP ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Assn.list bestP q.2.2.2.2.2.2.2.2.2.2.2.2.2.1, resP ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        resP + 1 ↦ q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, Assn.list ehP eh, Assn.list hnP hn,
        Assn.list enP (pwEnds A.length q.1 ++ en.drop q.1.length)]⟩ : SInv))
    (fun q => kpLeft β q.1.length q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    from ([], arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out, best, z0, a0,
      a1, b0, b1, 1, 0, 0)
    with ⟨Cs, ar, bdA1, dbuf1, xbuf1, zbuf1, ibuf1, vOut1, bdOut1, cb1, mb1, qb1, out1, best1,
      zc, h0, h1, r0, r1, go, c0, m0⟩
  · -- one turn
    have hgo : go = 1 := by assumption
    subst hgo
    have hI : KpInv S.toHGraph (kpR eh hn nd) s k T A Cs := hinv
    have hlenC : Cs.length + 1 ≤ 2 ^ β := by
      have h1 := (length_le_pwWeight (G := S.toHGraph) Cs)
      have h2 := hI.weight
      rw [← hβ] at h2
      have h3 : 1 ≤ 2 ^ S.toHGraph.lam (kpLast S.toHGraph (kpR eh hn nd) A Cs) := Nat.one_le_two_pow
      wr_omega
    have hflatC : Cs.flatten.length ≤ Cs.length * T := by
      rw [List.length_flatten]
      have := List.sum_le_length_nsmul (Cs.map List.length) T (fun x hx => by
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hx; exact hI.len C hC)
      simpa using this
    have hCT : Cs.length * T ≤ 2 ^ β * T := Nat.mul_le_mul_right T (by wr_omega : Cs.length ≤ 2 ^ β)
    have hA'len : (A ++ Cs.flatten).length = A.length + Cs.flatten.length := List.length_append ..
    have hA'l : (A ++ Cs.flatten).length ≤ A.length + 2 ^ β * T := by wr_omega
    have hAr : (A ++ Cs.flatten).length * r ≤ (A.length + 2 ^ β * T) * r :=
      Nat.mul_le_mul_right _ hA'l
    have hsubC := hI.sub
    have hA'R : (A ++ Cs.flatten).toFinset ⊆ S.toHGraph.edgesIn (kpR eh hn nd) := kp_sub hAs hsubC
    have hlam' : S.toHGraph.lam (A ++ Cs.flatten).toFinset ≤ β := by
      rw [← kpLast_lam hR hAs hsubC]
      have h2 := hI.weight
      rw [← hβ] at h2
      have : 2 ^ S.toHGraph.lam (kpLast S.toHGraph (kpR eh hn nd) A Cs) ≤ 2 ^ β := by wr_omega
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
    have hl3 : ar.length + Cs.flatten.length = arest.length := by assumption
    have hl4 : bdA1.length = bdA.length := by assumption
    have hl5 : dbuf1.length = dbuf.length := by assumption
    have hl6 : xbuf1.length = xbuf.length := by assumption
    have hl7 : zbuf1.length = zbuf.length := by assumption
    have hl8 : ibuf1.length = ibuf.length := by assumption
    have hl9 : vOut1.length = vOut.length := by assumption
    have hl10 : bdOut1.length = bdOut.length := by assumption
    have hl11 : cb1.length = cb.length := by assumption
    have hl12 : mb1.length = mb.length := by assumption
    have hl13 : qb1.length = qb.length := by assumption
    have hl14 : out1.length = out.length := by assumption
    have hl15 : best1.length = best.length := by assumption
    have hvO1 : r * ibuf1.length ≤ vOut1.length := by rw [hl8, hl9]; exact hvO
    have hbO1 : r * ibuf1.length ≤ bdOut1.length := by rw [hl8, hl10]; exact hbO
    have hout1 : chipTreeMaxNodes s k * (T + 1) ≤ out1.length := by rw [hl14]; exact hout
    have hwb1 : 2 * bdOut1.length + 2 < 2 ^ w := by wr_omega
    have hAm : ∀ e ∈ A ++ Cs.flatten, e ∈ S.toHGraph.edgesIn (kpR eh hn nd) := fun e he =>
      hA'R (List.mem_toFinset.mpr he)
    have hOk' : (KwMainIn.mk L S (A ++ Cs.flatten) ar bdA1 dbuf1 xbuf1 zbuf1 ibuf1 vOut1 bdOut1
        cb1 mb1 qb1 out1 best1 s k r p).OkOn w (kpR eh hn nd) := by
      refine ⟨hV, hI.nodup, fun e he => edgesIn_subset _ _ (hAm e he), hrk, hs, hk, hR,
        fun e he => (mem_edgesIn.mp (hAm e he)).2, hun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hvO1,
        hbO1, ?_, ?_, ?_, hout1, ?_, ?_, ?_, ?_, ?_, ?_, hwb1, ?_, hA⟩ <;>
        dsimp only [KwMainIn.T] <;> wr_omega
    have hstepc : kpStepCost (A ++ Cs.flatten).length (S.toHGraph.lam (A ++ Cs.flatten).toFinset) s k r p
        best1.length + 100 ≤ CI := by
      have h1 := kwMainCost_le (A ++ Cs.flatten).length (S.toHGraph.lam (A ++ Cs.flatten).toFinset) s k r p
      have h2 := kwMainBound_mono (s := s) (k := k) (r := r) (p := p) hA'l hlam'
      rw [hCI, hl15]
      unfold kpStepCost kpIterCost
      wr_omega
    have hpos : 1 ≤ kpLeft β Cs.length 1 := by unfold kpLeft; simp; wr_omega
    have haP1 : aP + ((A ++ Cs.flatten).length + ar.length) < 2 ^ w := by wr_omega
    have hbAP1 : bdAP + bdA1.length < 2 ^ w := by wr_omega
    have hxsP1 : xsP + xbuf1.length < 2 ^ w := by wr_omega
    have hzP1 : zP + zbuf1.length < 2 ^ w := by wr_omega
    have hiP1 : iP + ibuf1.length < 2 ^ w := by wr_omega
    have hvOutP1 : vOutP + vOut1.length < 2 ^ w := by wr_omega
    have hbdOutP1 : bdOutP + bdOut1.length < 2 ^ w := by wr_omega
    have houtP1 : outP + out1.length < 2 ^ w := by wr_omega
    have hbestP1 : bestP + best1.length < 2 ^ w := by wr_omega
    have hbr : best1.length ≤ ar.length := by wr_omega
    sep_step from (⟨⟨L, S, A ++ Cs.flatten, ar, bdA1, dbuf1, xbuf1, zbuf1, ibuf1, vOut1, bdOut1,
      cb1, mb1, qb1, out1, best1, s, k, r, p⟩, eh, hn, nd⟩ : KpStepIn)
    have hso : KpStepOut S.toHGraph (kpR eh hn nd) s k p T (A ++ Cs.flatten) c mb' arest' := by assumption
    have hm1 : arest'.length = ar.length := by assumption
    have hm2 : bdA'.length = bdA1.length := by assumption
    have hm3 : dbuf'.length = dbuf1.length := by assumption
    have hm4 : xbuf'.length = xbuf1.length := by assumption
    have hm5 : zbuf'.length = zbuf1.length := by assumption
    have hm6 : ibuf'.length = ibuf1.length := by assumption
    have hm7 : vOut'.length = vOut1.length := by assumption
    have hm8 : bdOut'.length = bdOut1.length := by assumption
    have hm9 : cb'.length = cb1.length := by assumption
    have hm10 : mb'.length = mb1.length := by assumption
    have hm11 : qb'.length = qb1.length := by assumption
    have hm12 : out'.length = out1.length := by assumption
    have hm13 : best'.length = best1.length := by assumption
    have hn2 : bdA'.length = bdA.length := by wr_omega
    have hn3 : dbuf'.length = dbuf.length := by wr_omega
    have hn4 : xbuf'.length = xbuf.length := by wr_omega
    have hn5 : zbuf'.length = zbuf.length := by wr_omega
    have hn6 : ibuf'.length = ibuf.length := by wr_omega
    have hn7 : vOut'.length = vOut.length := by wr_omega
    have hn8 : bdOut'.length = bdOut.length := by wr_omega
    have hn9 : cb'.length = cb.length := by wr_omega
    have hn10 : mb'.length = mb.length := by wr_omega
    have hn11 : qb'.length = qb.length := by wr_omega
    have hn12 : out'.length = out.length := by wr_omega
    have hn13 : best'.length = best.length := by wr_omega
    sep_step
    · -- the loop stops
      have hc2 : c < 2 := by assumption
      have hex : (0 : ℕ) = 0 → KpExit S.toHGraph (kpR eh hn nd) k p A Cs c mb' := fun _ => by
        rcases hso with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr ⟨h1, h2⟩
        · wr_omega
      have hgo' : (0 : ℕ) = 1 ∨ (0 : ℕ) = 0 := Or.inr rfl
      have hn1 : arest'.length + Cs.flatten.length = arest.length := by wr_omega
      have hz : kpLeft β Cs.length 0 = 0 := by simp [kpLeft]
      have hCI1 : CI ≤ kpLeft β Cs.length 1 * CI := Nat.le_mul_of_pos_left CI hpos
      sep_step
      simp only [hz, Nat.cast_zero, zero_mul]
      push_cast at hCI1 ⊢
      wr_omega
    · -- a new class
      have hc2 : 2 ≤ c := by assumption
      obtain ⟨-, hcT, hcl, hnd, B, hB, hB'⟩ : 2 ≤ c ∧ c - 2 ≤ T ∧ c - 2 ≤ arest'.length ∧
          (arest'.take (c - 2)).Nodup ∧ ∃ B, KwSplit S.toHGraph s k (A ++ Cs.flatten).toFinset B ∧
            (arest'.take (c - 2)).toFinset = B ∩ S.toHGraph.edgesIn (kpR eh hn nd) := by
        rcases hso with ⟨h1, -⟩ | ⟨h1, -⟩ | h
        · wr_omega
        · wr_omega
        · exact h
      obtain ⟨B', hB'def⟩ : ∃ B', B' = arest'.take (c - 2) := ⟨_, rfl⟩
      rw [← hB'def] at hnd hB'
      have hB'l : B'.length = c - 2 := by rw [hB'def]; simp; wr_omega
      have hI' : KpInv S.toHGraph (kpR eh hn nd) s k T A (Cs ++ [B']) := hI.split hR hAs hB hnd hB' (by wr_omega)
      have hbuf : (A ++ Cs.flatten) ++ arest' =
          (A ++ (Cs ++ [B']).flatten) ++ arest'.drop (c - 2) := by
        rw [hB'def]
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.append_assoc, List.take_append_drop]
      have hens : Cs.length < en.length := by wr_omega
      have hens2 : Cs.length < (pwEnds A.length Cs ++ en.drop Cs.length).length := by
        simp; wr_omega
      sep_step
      sep_step
      have hv : (A ++ Cs.flatten).length + (c - 2) = A.length + Cs.flatten.length + B'.length := by
        simp; wr_omega
      sep_step
      have hv' : n = A.length + Cs.flatten.length + B'.length := by wr_omega
      rw [kp_ends_set A.length Cs en B' hens hv']
      sep_apply (show Assn.list aP ((A ++ Cs.flatten) ++ arest') =
          Assn.list aP ((A ++ (Cs ++ [B']).flatten) ++ arest'.drop (c - 2)) by rw [hbuf])
      have hgo' : (1 : ℕ) = 1 ∨ (1 : ℕ) = 0 := Or.inl rfl
      have hex : (1 : ℕ) = 0 → KpExit S.toHGraph (kpR eh hn nd) k p A (Cs ++ [B']) c mb' :=
        fun h => absurd h (by norm_num)
      have hn1 : (arest'.drop (c - 2)).length + (Cs ++ [B']).flatten.length = arest.length := by
        simp only [List.length_drop, List.flatten_append, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.length_append]
        wr_omega
      have hnl : (A ++ (Cs ++ [B']).flatten).length = (A ++ Cs.flatten).length + (c - 2) := by
        simp; wr_omega
      have hhl : (Cs ++ [B']).length = Cs.length + 1 := by simp
      have hleft : kpLeft β (Cs ++ [B']).length 1 + 1 = kpLeft β Cs.length 1 := by
        unfold kpLeft; simp; wr_omega
      have hkey : ((kpLeft β Cs.length 1 : ℕ) : ℤ) * (CI : ℤ) =
          ((kpLeft β (Cs ++ [B']).length 1 : ℕ) : ℤ) * CI + CI := by
        rw [← hleft]; push_cast; ring
      sep_step
  · -- after the loop
    have hgo : go ≠ 1 := by assumption
    have hI : KpInv S.toHGraph (kpR eh hn nd) s k T A Cs := hinv
    have hg0 : go = 0 := by rcases hinv_1 with h | h <;> wr_omega
    have hex := hinv_2 hg0
    have hlenC : Cs.length + 1 ≤ 2 ^ β := by
      have h1 := (length_le_pwWeight (G := S.toHGraph) Cs)
      have h2 := hI.weight
      rw [← hβ] at h2
      have h3 : 1 ≤ 2 ^ S.toHGraph.lam (kpLast S.toHGraph (kpR eh hn nd) A Cs) := Nat.one_le_two_pow
      wr_omega
    have hCe : Cs.length ≤ en.length := by wr_omega
    have hz : kpLeft β Cs.length go = 0 := by simp [kpLeft, hgo]
    sep_step
    · have hc1 : c0 = 1 := by assumption
      have hfin : KpLoopOut S.toHGraph (kpR eh hn nd) s k p T A 1 Cs mb1 := by
        rcases hex with ⟨-, h2, h3, h4⟩ | ⟨h1, -⟩
        · exact Or.inl ⟨rfl, h2, h3, h4⟩
        · wr_omega
      sep_run
    · have hc1 : c0 ≠ 1 := by assumption
      have hfin : KpLoopOut S.toHGraph (kpR eh hn nd) s k p T A (Cs.length + 2) Cs mb1 := by
        rcases hex with ⟨h1, -⟩ | ⟨-, h2⟩
        · wr_omega
        · exact Or.inr ⟨rfl, hI, kpLast_kwl hR hAs hI.sub h2⟩
      have hCf := kp_length_le_flatten hI.ne
      have hl3 : ar.length + Cs.flatten.length = arest.length := by assumption
      sep_step
      sep_run
  · rw [hk0, hLC]
    push_cast
    wr_omega

end MinorDecomp
