module

public import MinorDecomp.Lean.UpWLLoop
public import MinorDecomp.Lean.UpWLRefine
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 10.1 as a program

Lemma 10.1 (`lem:kwlpartition`) takes a set `A` of hyperedges of a closed set `R`
(here the hyperedges of one torso, `kpR`) and splits the rest of `R` into at most `2^{λ(A)}`
`k`-well-linked sets, at most one of them with border at least `k`, or finds a
multiplicity-`p`-violator in `R`. The program `kpLemma101` runs Case 1 (`kpLoop`) and then Case 2
(`kpRefine`) on the classes of Case 1.

The result is `1` with a violator, or `|Es| + 2` with the parts `Es` and the last class
`kpLast G R A Es`. The parts are listed after `A` in the array at `aP` and the ends of their
segments are in the array at `foP`. The last class is the rest of `R`.

* `KpInv.length_add_one_le`: there are at most `2^{λ(A)}` sets.
* `kpLemma101_meets`: the program meets its spec in
  `kpLoopCost + kpRefineCost (2^{λ(A)}) + 100` steps.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph DownWL

/-- The last class does not change when the classes are replaced by parts with the same
hyperedges. -/
lemma kpLast_perm {G : HGraph ℕ ℕ} {R : Set ℕ} {A : List ℕ} {Cs Es : List (List ℕ)}
    (h : Es.flatten.Perm Cs.flatten) : kpLast G R A Es = kpLast G R A Cs := by
  unfold kpLast
  congr 1
  ext e
  simp only [List.mem_toFinset, List.mem_append]
  rw [h.mem_iff]

/-- The parts and the last class are at most `2^{λ(A)}` sets. -/
lemma KpInv.length_add_one_le {G : HGraph ℕ ℕ} {R : Set ℕ} {s k M : ℕ} {A : List ℕ}
    {Cs : List (List ℕ)} (hI : KpInv G R s k M A Cs) :
    Cs.length + 1 ≤ 2 ^ G.lam A.toFinset := by
  have h1 := length_le_pwWeight (G := G) Cs
  have h2 := hI.weight
  have h3 : 1 ≤ 2 ^ G.lam (kpLast G R A Cs) := Nat.one_le_two_pow
  wr_omega

/-- The classes have at most `|Cs| M` hyperedges in all. -/
lemma KpInv.flatten_length_le {G : HGraph ℕ ℕ} {R : Set ℕ} {s k M : ℕ} {A : List ℕ}
    {Cs : List (List ℕ)} (hI : KpInv G R s k M A Cs) : Cs.flatten.length ≤ Cs.length * M := by
  have key : ∀ Ds : List (List ℕ), (∀ D ∈ Ds, D.length ≤ M) →
      Ds.flatten.length ≤ Ds.length * M := by
    intro Ds
    induction Ds with
    | nil => simp
    | cons D Ds ih =>
      intro hD
      have h1 := hD D (List.mem_cons_self ..)
      have h2 := ih fun D' hD' => hD D' (List.mem_cons_of_mem _ hD')
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      wr_omega
  exact key Cs hI.len

/-- The input of `kpLemma101`: that of `kpLoop`, the array of the ends of the parts, the work
arrays of Lemma 9.6 and the number `NB` of work areas per class. -/
structure Kp101In where
  z : KpLoopIn
  fo : List ℕ
  F : List ℕ
  Tw : List ℕ
  stk : List ℕ
  NB : ℕ

wram_def kpLemma101 (loopP refP : ℕ)
    (descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
      outP, posP, bestP, resP, s, k, r, p, ehP, hnP, nd, tt, enP, foP, fP, tP, stP, hP, sI, sQ,
      blkP, bsz) {
  v := loopP(descP, aP, aLen, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP, bdOutP, hdrP, cP, cntP,
    mP, qP, outP, posP, bestP, resP, s, k, r, p, ehP, hnP, nd, tt, enP)
  if v == 1 { return 1 }
  nc := v - 2
  g := refP(descP, aP, aLen, nc, enP, foP, k, fP, tP, stP, hP, sI, sQ, blkP, bsz)
  g2 := g + 2
  return g2
}

/-- How Lemma 10.1 ends: `1` with a multiplicity-`p`-violator in `R`, or `|Es| + 2` with parts
`Es` that satisfy the invariant of Lemma 10.1 and are `k`-well-linked, and a `k`-well-linked last
class. -/
@[expose] def Kp101Out (G : HGraph ℕ ℕ) (R : Set ℕ) (s k p M : ℕ) (A : List ℕ)
    (v : ℕ) (Es : List (List ℕ)) (mb : List ℕ) : Prop :=
  (v = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset ∧ ∀ e ∈ mb, e ∈ R) ∨
    (v = Es.length + 2 ∧ KpInv G R s k M A Es ∧ (∀ E ∈ Es, G.IsKWellLinked k E.toFinset) ∧
      G.IsKWellLinked k (kpLast G R A Es))

/-- The spec of `kpLemma101`. The pre is that of `kpLoop`, with work arrays of `T = p s^r`
words for Lemma 9.6, the sums `r T ≤ sI` and `r² T ≤ sQ`, an array of `2^{λ(A)} T` words for the
ends of the parts, and a tank of `NB ≥ 2^{λ(A)+1}` work areas for each of `2^{λ(A)}` classes.
The post gives the list `Es` of parts after `A` in the array at `aP` (in the case of a violator,
the classes of Case 1), and `Kp101Out`. In the second case the array at `foP` starts with the
ends of the parts. -/
@[expose] def kpLemma101Spec (w : ℕ) : Spec Kp101In where
  pre := fun x args => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ) (iP : ℕ)
      (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ)
      (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z0 : ℕ) (b0 : ℕ) (b1 : ℕ)
      (ehP : ℕ) (hnP : ℕ) (enP : ℕ) (foP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (hP : ℕ) (sI : ℕ)
      (sQ : ℕ) (blkP : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ),
    ⌜args = [x.z.y.x.L.descP, aP, x.z.y.x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.z.y.x.s, x.z.y.x.k, x.z.y.x.r,
        x.z.y.x.p, ehP, hnP, x.z.y.nd, x.z.y.x.T, enP, foP, fP, tP, stP, hP, sI, sQ, blkP,
        x.NB * pwBlk sI sQ] ∧ x.z.y.x.OkOn w (kpR x.z.y.eh x.z.y.hn x.z.y.nd) ∧
      (∀ e ∈ x.z.y.x.S.toHGraph.edges, e < x.z.y.eh.length ∧
        x.z.y.eh.getD e 0 < x.z.y.hn.length) ∧
      (x.z.y.x.S.toHGraph.edgesIn (kpR x.z.y.eh x.z.y.hn x.z.y.nd) \
        x.z.y.x.A.toFinset).Nonempty ∧
      kpAMax x.z.y.x * x.z.y.x.r ≤ x.z.y.x.bdA.length ∧
      kpAMax x.z.y.x * x.z.y.x.r ≤ x.z.y.x.dbuf.length ∧
      kpAMax x.z.y.x * x.z.y.x.r ≤ x.z.y.x.xbuf.length ∧
      kpAMax x.z.y.x * x.z.y.x.r + x.z.y.x.k ≤ x.z.y.x.zbuf.length ∧
      kpAMax x.z.y.x + 2 * x.z.y.x.T + 1 ≤ x.z.y.x.ibuf.length ∧
      kpAMax x.z.y.x * x.z.y.x.r + x.z.y.x.k + 4 < 2 ^ w ∧
      2 ^ x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset * x.z.y.x.T + x.z.y.x.best.length ≤
        x.z.y.x.arest.length ∧
      2 ^ x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset ≤ x.z.en.length ∧
      x.z.y.x.T ≤ x.F.length ∧ x.z.y.x.T ≤ x.Tw.length ∧ x.z.y.x.T ≤ x.stk.length ∧
      2 ^ x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset * x.z.y.x.T ≤ x.fo.length ∧
      x.z.y.x.r * x.z.y.x.T ≤ sI ∧ x.z.y.x.r * x.z.y.x.r * x.z.y.x.T ≤ sQ ∧
      x.z.y.x.T + sI + 2 < 2 ^ w ∧ 23 < 2 ^ w ∧
      2 * 2 ^ x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset ≤ x.NB ∧
      enP + x.z.en.length < 2 ^ w ∧
      aP + (x.z.y.x.A.length + x.z.y.x.arest.length) < 2 ^ w ∧
      bdAP + x.z.y.x.bdA.length < 2 ^ w ∧
      xsP + x.z.y.x.xbuf.length < 2 ^ w ∧ zP + x.z.y.x.zbuf.length < 2 ^ w ∧
      iP + x.z.y.x.ibuf.length < 2 ^ w ∧ vOutP + x.z.y.x.vOut.length < 2 ^ w ∧
      bdOutP + x.z.y.x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.z.y.x.s + 1) < 2 ^ w ∧ qP + (x.z.y.x.T + 1) < 2 ^ w ∧
      outP + x.z.y.x.out.length < 2 ^ w ∧ bestP + x.z.y.x.best.length < 2 ^ w ∧
      resP + 2 < 2 ^ w ∧ foP + x.fo.length < 2 ^ w ∧ fP + x.F.length < 2 ^ w ∧
      tP + x.Tw.length < 2 ^ w ∧ stP + x.stk.length < 2 ^ w ∧ hP + 3 < 2 ^ w ∧
      blkP + 2 ^ x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset * (x.NB * pwBlk sI sQ) < 2 ^ w⌝ *
    hgAssn x.z.y.x.L x.z.y.x.S * Assn.list aP (x.z.y.x.A ++ x.z.y.x.arest) *
    Assn.list bdAP x.z.y.x.bdA * Assn.list dP x.z.y.x.dbuf * Assn.list xsP x.z.y.x.xbuf *
    Assn.list zP x.z.y.x.zbuf * Assn.list emAP (List.replicate x.z.y.x.S.capE 0) *
    Assn.list iP x.z.y.x.ibuf * Assn.list emP (List.replicate x.z.y.x.S.capE 0) *
    Assn.list vOutP x.z.y.x.vOut * Assn.list bdOutP x.z.y.x.bdOut * (hdrP ↦ a0) *
    (hdrP + 1 ↦ a1) * Assn.list cP x.z.y.x.cb *
    Assn.list cntP (List.replicate (x.z.y.x.s + 1) 0) * Assn.list mP x.z.y.x.mb *
    Assn.list qP x.z.y.x.qb * Assn.list outP x.z.y.x.out * (posP ↦ z0) *
    Assn.list bestP x.z.y.x.best * (resP ↦ b0) * (resP + 1 ↦ b1) * Assn.list ehP x.z.y.eh *
    Assn.list hnP x.z.y.hn * Assn.list enP x.z.en * Assn.list foP x.fo * Assn.list fP x.F *
    Assn.list tP x.Tw * Assn.list stP x.stk * (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) *
    (hP + 3 ↦ s3) *
    Assn.tank blkP (2 ^ x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset * (x.NB * pwBlk sI sQ))
  post := fun x args v => ⨆ (aP : ℕ) (bdAP : ℕ) (dP : ℕ) (xsP : ℕ) (zP : ℕ) (emAP : ℕ)
      (iP : ℕ) (emP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ)
      (qP : ℕ) (outP : ℕ) (posP : ℕ) (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z0 : ℕ) (b0 : ℕ)
      (b1 : ℕ) (ehP : ℕ) (hnP : ℕ) (enP : ℕ) (foP : ℕ) (fP : ℕ) (tP : ℕ) (stP : ℕ) (hP : ℕ)
      (sI : ℕ) (sQ : ℕ) (blkP : ℕ) (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (Es : List (List ℕ))
      (ar : List ℕ) (bdA' : List ℕ) (dbuf' : List ℕ) (xbuf' : List ℕ) (zbuf' : List ℕ)
      (ibuf' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ)
      (qb' : List ℕ) (out' : List ℕ) (best' : List ℕ) (en' : List ℕ) (fo' : List ℕ)
      (F' : List ℕ) (Tw' : List ℕ) (stk' : List ℕ),
    ⌜args = [x.z.y.x.L.descP, aP, x.z.y.x.A.length, bdAP, dP, xsP, zP, emAP, iP, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.z.y.x.s, x.z.y.x.k, x.z.y.x.r,
        x.z.y.x.p, ehP, hnP, x.z.y.nd, x.z.y.x.T, enP, foP, fP, tP, stP, hP, sI, sQ, blkP,
        x.NB * pwBlk sI sQ] ∧
      ar.length + Es.flatten.length = x.z.y.x.arest.length ∧
      bdA'.length = x.z.y.x.bdA.length ∧ dbuf'.length = x.z.y.x.dbuf.length ∧
      xbuf'.length = x.z.y.x.xbuf.length ∧ zbuf'.length = x.z.y.x.zbuf.length ∧
      ibuf'.length = x.z.y.x.ibuf.length ∧ vOut'.length = x.z.y.x.vOut.length ∧
      bdOut'.length = x.z.y.x.bdOut.length ∧ cb'.length = x.z.y.x.cb.length ∧
      mb'.length = x.z.y.x.mb.length ∧ qb'.length = x.z.y.x.qb.length ∧
      out'.length = x.z.y.x.out.length ∧ best'.length = x.z.y.x.best.length ∧
      en'.length = x.z.en.length ∧ fo'.length = x.fo.length ∧ F'.length = x.F.length ∧
      Tw'.length = x.Tw.length ∧ stk'.length = x.stk.length ∧
      (v ≠ 1 → fo'.take Es.length = pwEnds x.z.y.x.A.length Es) ∧
      Kp101Out x.z.y.x.S.toHGraph (kpR x.z.y.eh x.z.y.hn x.z.y.nd) x.z.y.x.s x.z.y.x.k
        x.z.y.x.p x.z.y.x.T x.z.y.x.A v Es mb'⌝ *
    hgAssn x.z.y.x.L x.z.y.x.S * Assn.list aP (x.z.y.x.A ++ (Es.flatten ++ ar)) *
    Assn.list bdAP bdA' * Assn.list dP dbuf' * Assn.list xsP xbuf' * Assn.list zP zbuf' *
    Assn.list emAP (List.replicate x.z.y.x.S.capE 0) * Assn.list iP ibuf' *
    Assn.list emP (List.replicate x.z.y.x.S.capE 0) * Assn.list vOutP vOut' *
    Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) * Assn.list cP cb' *
    Assn.list cntP (List.replicate (x.z.y.x.s + 1) 0) * Assn.list mP mb' * Assn.list qP qb' *
    Assn.list outP out' * (posP ↦ z0) * Assn.list bestP best' * (resP ↦ b0) *
    (resP + 1 ↦ b1) * Assn.list ehP x.z.y.eh * Assn.list hnP x.z.y.hn * Assn.list enP en' *
    Assn.list foP fo' * Assn.list fP F' * Assn.list tP Tw' * Assn.list stP stk' *
    (hP ↦ s0) * (hP + 1 ↦ s1) * (hP + 2 ↦ s2) * (hP + 3 ↦ s3)

/-- The cost of `kpLemma101`: Case 1, and Case 2 on at most `2^{λ(A)}` classes of at most
`p s^r` hyperedges. -/
@[expose] def kpLemma101Cost (a β s k r p bl : ℕ) : ℕ :=
  kpLoopCost a β s k r p bl + kpRefineCost (2 ^ β) β r (p * s ^ r) + 100

set_option maxHeartbeats 8000000 in
theorem kpLemma101_meets {w : ℕ} {pr : Program} {f loopP refP : ℕ}
    (hp : pr.procs[f]? = some (kpLemma101 loopP refP))
    (hloop : Meets w pr loopP ((kpLoopSpec w).withCost fun z _ =>
      kpLoopCost z.y.x.A.length (z.y.x.S.toHGraph.lam z.y.x.A.toFinset) z.y.x.s z.y.x.k
        z.y.x.r z.y.x.p z.y.x.best.length))
    (href : Meets w pr refP ((kpRefineSpec w).withCost fun x _ =>
      kpRefineCost x.Cs.length (x.S.toHGraph.lam x.A.toFinset) x.r x.M)) :
    Meets w pr f ((kpLemma101Spec w).withCost fun x _ =>
      kpLemma101Cost x.z.y.x.A.length (x.z.y.x.S.toHGraph.lam x.z.y.x.A.toFinset) x.z.y.x.s
        x.z.y.x.k x.z.y.x.r x.z.y.x.p x.z.y.x.best.length) := by
  sep_enter ⟨⟨⟨⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out, best,
      s, k, r, p⟩, eh, hn, nd⟩, en⟩, fo, F, Tw, stk, NB⟩
    with hOk hEH hne hbA' hdb' hxb' hzb' hib' hwD' hroom hen hF hTw hstk hfo hsI hsQ hw1 hw2
      hNB henP haP hbAP hxsP hzP hiP hvOutP hbdOutP hhdrP hcntP hqP houtP hbestP hresP hfoP hfP
      htP hstP hhP hb
  have hOk' := hOk
  obtain ⟨hV, hAn, hAE, hrk, hs, hk, hR, hAR, hun, hbA, hdb, hxb, hzb, hib, hTa, hTb, hvO, hbO,
    hcb, hmb, hqb, hout, hwD, hwI, hwA, hws, hwO, hwv, hwb, hwB, hA⟩ := hOk
  dsimp only [KwMainIn.T, kpAMax] at *
  have hbA0 : kpAMax ⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩ * r ≤ bdA.length := hbA'
  have hdb0 : kpAMax ⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩ * r ≤ dbuf.length := hdb'
  have hxb0 : kpAMax ⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩ * r ≤ xbuf.length := hxb'
  have hzb0 : kpAMax ⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩ * r + k ≤ zbuf.length := hzb'
  have hib0 : kpAMax ⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩ + 2 * (⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb,
    qb, out, best, s, k, r, p⟩ : KwMainIn).T + 1 ≤ ibuf.length := hib'
  have hwD0 : kpAMax ⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩ * r + k + 4 < 2 ^ w := hwD'
  sep_step from (⟨⟨⟨L, S, A, arest, bdA, dbuf, xbuf, zbuf, ibuf, vOut, bdOut, cb, mb, qb, out,
    best, s, k, r, p⟩, eh, hn, nd⟩, en⟩ : KpLoopIn)
  have hlo : KpLoopOut S.toHGraph (kpR eh hn nd) s k p (p * s ^ r) A v Cs mb' := by assumption
  have hal : ar.length + Cs.flatten.length = arest.length := by assumption
  have hCe : Cs.length ≤ en.length := by assumption
  have henl : (pwEnds A.length Cs ++ en.drop Cs.length).length = en.length := by simp; wr_omega
  sep_step
  · -- a violator
    have hv : v = 1 := by assumption
    have hout : Kp101Out S.toHGraph (kpR eh hn nd) s k p (p * s ^ r) A 1 Cs mb' := by
      rcases hlo with h1 | ⟨h1, -⟩
      · exact Or.inl ⟨rfl, h1.2⟩
      · wr_omega
    have hne1 : ¬ ((1 : ℕ) ≠ 1) := fun h => h rfl
    sep_apply (show Assn.list aP ((A ++ Cs.flatten) ++ ar) =
        Assn.list aP (A ++ (Cs.flatten ++ ar)) by rw [List.append_assoc])
    sep_run
    unfold kpLemma101Cost
    wr_omega
  · -- the classes of Case 1
    have hv : v ≠ 1 := by assumption
    obtain ⟨hv2, hI, hlast⟩ : v = Cs.length + 2 ∧ KpInv S.toHGraph (kpR eh hn nd) s k (p * s ^ r)
        A Cs ∧ S.toHGraph.IsKWellLinked k (kpLast S.toHGraph (kpR eh hn nd) A Cs) := by
      rcases hlo with h1 | h1
      · wr_omega
      · exact h1
    have hCl := hI.length_add_one_le
    have hCf := hI.flatten_length_le
    have hCT : Cs.length * (p * s ^ r) ≤ 2 ^ S.toHGraph.lam A.toFinset * (p * s ^ r) :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have hCb : Cs.length * (NB * pwBlk sI sQ) ≤
        2 ^ S.toHGraph.lam A.toFinset * (NB * pwBlk sI sQ) := Nat.mul_le_mul_right _ (by wr_omega)
    have hrk' : ∀ e ∈ S.toHGraph.edges, (S.toHGraph.inc e).card ≤ r := fun e he =>
      card_inc_le_of_rank hrk he
    have hent : (pwEnds A.length Cs ++ en.drop Cs.length).take Cs.length = pwEnds A.length Cs :=
      List.take_left' (by simp)
    have hCe' : Cs.length ≤ (pwEnds A.length Cs ++ en.drop Cs.length).length := by wr_omega
    sep_step
    have hvc : v - 2 = Cs.length := by wr_omega
    sep_step
    sep_apply (show Assn.list aP ((A ++ Cs.flatten) ++ ar) =
        Assn.list aP (A ++ (Cs.flatten ++ ar)) by rw [List.append_assoc])
    sep_apply (show Assn.tank blkP (2 ^ S.toHGraph.lam A.toFinset * (NB * pwBlk sI sQ)) =
        Assn.tank blkP (Cs.length * (NB * pwBlk sI sQ)) *
          Assn.tank (blkP + Cs.length * (NB * pwBlk sI sQ))
            ((2 ^ S.toHGraph.lam A.toFinset - Cs.length) * (NB * pwBlk sI sQ)) by
      rw [← tank_add, ← Nat.add_mul, Nat.add_sub_cancel' (by wr_omega)])
    sep_step from (⟨L, S, kpR eh hn nd, s, k, p * s ^ r, A, Cs, ar,
      pwEnds A.length Cs ++ en.drop Cs.length, fo, F, Tw, stk, r, NB⟩ : KpRefIn)
    have hIE : KpInv S.toHGraph (kpR eh hn nd) s k (p * s ^ r) A Es := by assumption
    have hwE : ∀ E ∈ Es, S.toHGraph.IsKWellLinked k E.toFinset := by assumption
    have hPE : Es.flatten.Perm Cs.flatten := by assumption
    have hfoE : fo'.take Es.length = pwEnds A.length Es := by assumption
    have hout : Kp101Out S.toHGraph (kpR eh hn nd) s k p (p * s ^ r) A (Es.length + 2) Es mb' :=
      Or.inr ⟨rfl, hIE, hwE, (kpLast_perm hPE).symm ▸ hlast⟩
    have hfo2 : Es.length + 2 ≠ 1 → fo'.take Es.length = pwEnds A.length Es := fun _ => hfoE
    have hal' : ar.length + Es.flatten.length = arest.length := by
      rw [hPE.length_eq]; exact hal
    have hrc : kpRefineCost Cs.length (S.toHGraph.lam A.toFinset) r (p * s ^ r) ≤
        kpRefineCost (2 ^ S.toHGraph.lam A.toFinset) (S.toHGraph.lam A.toFinset) r (p * s ^ r) := by
      unfold kpRefineCost
      have := Nat.mul_le_mul_right
        (kpRefTurn (S.toHGraph.lam A.toFinset) r (p * s ^ r) + 10) (by wr_omega : Cs.length ≤
          2 ^ S.toHGraph.lam A.toFinset)
      wr_omega
    have hEl := hIE.length_add_one_le
    have hb1 : NB ≤ NB * pwBlk sI sQ := Nat.le_mul_of_pos_right _ (by unfold pwBlk; wr_omega)
    have hb2 : NB * pwBlk sI sQ ≤ 2 ^ S.toHGraph.lam A.toFinset * (NB * pwBlk sI sQ) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hEw : Es.length + 2 < 2 ^ w := by wr_omega
    sep_step
    sep_run
    unfold kpLemma101Cost
    wr_omega

end MinorDecomp
