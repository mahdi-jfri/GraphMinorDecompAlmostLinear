module

public import MinorDecomp.Lean.LocalKWLScan
public import MinorDecomp.Lean.LocalKWLMath
import MinorDecomp.Wram.FastArithHook

/-!
# The call of Lemma 7.3 in Korhonen's Lemma 7.4

For one guess, the proof of Lemma 7.4 runs the recursion of
Lemma 7.3 and tests the listed sets. The program `kwRun` runs `lcChip` on a set `I` of
hyperedges and a seed list `Z`, with the bound `s1` on the number of vertices and the bound
`|Z| + k - 1` on the order, and then tests each listed set (`kwScan`).

It returns `1` with a multiplicity-`p`-violator, or `0`. In the second case the best value is at
most `kwSum(B) + 1` for every candidate `B` (with `|V(B)| < s1 + 1`) that satisfies the
condition `LcCond` of the recursion (`KwRunOut`), because the recursion lists every such set.
The cost is that of Lemma 7.3 plus `s^{O(k)}` tests of `O((|A| + T) rank(G))` steps each
(`kwRunCost`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

private lemma kwChip_cost_le {n x s1 k r p T : ℕ} (hk : 1 ≤ k) (hn : n ≤ T) :
    lcChipBound n x s1 (x + k - 1) r p ≤
      (T + 1) * (r + 1) + (p + 1) * (s1 + 2) ^ (k + r + 2) * (r + 1) ^ 2 * (x + k) := by
  unfold lcChipBound
  rw [show x + k - 1 + 1 - x = k by wr_omega, show x + k - 1 + 1 = x + k by wr_omega]
  have h1 : (n + 1) * (r + 1) ≤ (T + 1) * (r + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  wr_omega

private lemma kwCount_le (G : HGraph ℕ ℕ) {s1 k : ℕ} (I Z : List ℕ) (hk : 1 ≤ k) :
    lcBound G s1 (Z.length + k - 1) I Z ≤ 2 * (s1 + 2) ^ (k + 1) := by
  have h := lcBound_le_pow G s1 (Z.length + k - 1) I Z
  rwa [show Z.length + k - 1 + 1 - Z.length = k by wr_omega] at h

private lemma kwBound_le_tree (G : HGraph ℕ ℕ) {s1 k : ℕ} (I Z : List ℕ) (hk : 1 ≤ k) :
    lcBound G s1 (Z.length + k - 1) I Z ≤ chipTreeMaxNodes (s1 + 1) k := by
  unfold lcBound
  exact chipTreeMaxNodes_mono (by wr_omega) (by wr_omega)

/-- The cost of the call of Lemma 7.3, for `|Z| = z`. -/
@[expose] def kwChipTerm (z s1 k r p T : ℕ) : ℕ :=
  (T + 1) * (r + 1) + (p + 1) * (s1 + 2) ^ (k + r + 2) * (r + 1) ^ 2 * (z + k)

/-- The cost of the tests: at most `2 (s1 + 2)^{k + 1}` sets, each at `kwOneBound`. -/
@[expose] def kwScanTerm (a s1 k r T : ℕ) : ℕ := (s1 + 2) ^ (k + 1) * kwOneBound a T r

/-- The cost bound of `kwRun`. -/
@[expose] def kwRunCost (a z s1 k r p T : ℕ) : ℕ :=
  30000 * kwChipTerm z s1 k r p T + 2 * kwScanTerm a s1 k r T + 200

lemma kwRunCost_mono {a z z' s1 k r p T : ℕ} (h : z ≤ z') :
    kwRunCost a z s1 k r p T ≤ kwRunCost a z' s1 k r p T := by
  unfold kwRunCost kwChipTerm
  have := Nat.mul_le_mul_left ((p + 1) * (s1 + 2) ^ (k + r + 2) * (r + 1) ^ 2)
    (Nat.add_le_add_right h k)
  wr_omega

/-- The two ends of `kwRun`: `0`, with the best value at most `kwSum(B) + 1` for every
candidate `B` with `LcCond`, or `1`, with a multiplicity-`p`-violator. -/
@[expose] def KwRunOut (G : HGraph ℕ ℕ) (s1 k p : ℕ) (A I Z : List ℕ) (c : ℕ) (mb : List ℕ) (bv : ℕ) :
    Prop :=
  (c = 0 ∧ ∀ B, LcCond G s1 (Z.length + k - 1) I.toFinset Z.toFinset B →
      KwCand G (s1 + 1) k A.toFinset B → bv ≤ kwSum G A.toFinset B + 1) ∨
    (c = 1 ∧ mb.Nodup ∧ G.IsMultViolator p mb.toFinset)

/-- The input of `kwRun`. -/
structure KwRunIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  arest : List ℕ
  I : List ℕ
  irest : List ℕ
  Z : List ℕ
  zrest : List ℕ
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

/-- The number `p (s1 + 1)^r` of Lemma 7.3. -/
@[expose] abbrev KwRunIn.T (x : KwRunIn) : ℕ := x.p * (x.s1 + 1) ^ x.r

/-- The facts that `kwRun` needs. -/
structure KwRunIn.Ok (w : ℕ) (x : KwRunIn) : Prop where
  hV : x.S.Valid
  hAn : x.A.Nodup
  hAE : ∀ e ∈ x.A, e ∈ x.S.toHGraph.edges
  hIn : x.I.Nodup
  hIE : ∀ e ∈ x.I, e ∈ x.S.toHGraph.edges
  hZn : x.Z.Nodup
  hrk : x.S.toHGraph.rank ≤ x.r
  hk : 1 ≤ x.k
  hIT : x.I.length ≤ x.T
  hn : 2 * x.T + 1 ≤ x.I.length + x.irest.length
  hAI : x.A.length + x.T ≤ x.I.length + x.irest.length
  hxn : x.k ≤ x.zrest.length
  hTa : x.T ≤ x.arest.length
  hTb : x.T ≤ x.best.length
  hvO : x.r * (x.I.length + x.irest.length) ≤ x.vOut.length
  hbO : x.r * (x.I.length + x.irest.length) ≤ x.bdOut.length
  hcb : x.T + 1 ≤ x.cb.length
  hmb : x.mb.length = x.p + 1
  hqb : x.qb.length = x.T + 1
  hout : chipTreeMaxNodes (x.s1 + 1) x.k * (x.T + 1) ≤ x.out.length
  hwI : x.I.length + x.irest.length + 2 < 2 ^ w
  hwk : x.Z.length + x.k + 2 < 2 ^ w
  hws : x.s1 + 3 < 2 ^ w
  hwO : x.out.length + 2 < 2 ^ w
  hwA : x.A.length + x.arest.length + 2 < 2 ^ w
  hwv : x.vOut.length + 1 < 2 ^ w
  hwb : 2 * x.bdOut.length + 2 < 2 ^ w
  hbest : KwBest x.S.toHGraph (x.s1 + 1) x.k x.A x.bv x.bl x.best
  hA : LcAddrs w x.L x.S

wram_def kwRun (chipP scanP : ℕ)
    (descP, iP, iLen, zP, zLen, emAP, aP, aLen, emP, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
      outP, posP, bestP, resP, s1, k, r, p, lamA) {
  kB := zLen + k - 1
  c := chipP(descP, iP, iLen, zP, zLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP,
    s1, kB, r, p)
  if c == 1 {
    return 1
  }
  E := mem[posP]
  s := s1 + 1
  y := scanP(descP, aP, aLen, emAP, outP, E, bestP, resP, vOutP, bdOutP, hdrP, s, k, lamA)
  return 0
}

/-- **The call of Lemma 7.3 and the tests.** -/
@[expose] def kwRunSpec (w : ℕ) : Spec KwRunIn where
  pre := fun x args => ⨆ (iP : ℕ) (zP : ℕ) (emAP : ℕ) (aP : ℕ) (emP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ) (outP : ℕ) (posP : ℕ)
      (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, zP, x.Z.length, emAP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p,
        x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ zP + (x.Z.length + x.zrest.length) < 2 ^ w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s1 + 1 + 1) < 2 ^ w ∧
      qP + (x.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧ bestP + x.best.length < 2 ^ w ∧
      resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP (x.I ++ x.irest) * Assn.list zP (x.Z ++ x.zrest) *
    Assn.list aP (x.A ++ x.arest) * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list qP x.qb * Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best *
    (resP ↦ x.bv) * (resP + 1 ↦ x.bl)
  post := fun x args c => ⨆ (iP : ℕ) (zP : ℕ) (emAP : ℕ) (aP : ℕ) (emP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ) (outP : ℕ) (posP : ℕ)
      (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (irest' : List ℕ) (zrest' : List ℕ)
      (arest' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ)
      (qb' : List ℕ) (out' : List ℕ) (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, zP, x.Z.length, emAP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p,
        x.S.toHGraph.lam x.A.toFinset] ∧
      irest'.length = x.irest.length ∧ zrest'.length = x.zrest.length ∧
      arest'.length = x.arest.length ∧ vOut'.length = x.vOut.length ∧
      bdOut'.length = x.bdOut.length ∧ cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧
      qb'.length = x.qb.length ∧ out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph (x.s1 + 1) x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      KwRunOut x.S.toHGraph x.s1 x.k x.p x.A x.I x.Z c mb' bv'⌝ *
    hgAssn x.L x.S * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP (x.I ++ irest') * Assn.list zP (x.Z ++ zrest') *
    Assn.list aP (x.A ++ arest') * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list qP qb' * Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' *
    (resP ↦ bv') * (resP + 1 ↦ bl')

/-- **The call of Lemma 7.3 and the tests, with the place of a violator.** For a closed set `R`
of hyperedges that contains `I`, a violator that `kwRun` finds lies in `R`. For `R` the set of
all hyperedges this is `kwRunSpec` (`kwRunSpecOn_univ`). -/
@[expose] def kwRunSpecOn (w : ℕ) (R : Set ℕ) : Spec KwRunIn where
  pre := fun x args => ⨆ (iP : ℕ) (zP : ℕ) (emAP : ℕ) (aP : ℕ) (emP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ) (outP : ℕ) (posP : ℕ)
      (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, zP, x.Z.length, emAP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p,
        x.S.toHGraph.lam x.A.toFinset] ∧ x.Ok w ∧
      (∀ e ∈ x.I, e ∈ R) ∧ x.S.toHGraph.IsClosedSet R ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ zP + (x.Z.length + x.zrest.length) < 2 ^ w ∧
      aP + (x.A.length + x.arest.length) < 2 ^ w ∧ vOutP + x.vOut.length < 2 ^ w ∧
      bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧ cntP + (x.s1 + 1 + 1) < 2 ^ w ∧
      qP + (x.T + 1) < 2 ^ w ∧ outP + x.out.length < 2 ^ w ∧ bestP + x.best.length < 2 ^ w ∧
      resP + 2 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP (x.I ++ x.irest) * Assn.list zP (x.Z ++ x.zrest) *
    Assn.list aP (x.A ++ x.arest) * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list qP x.qb * Assn.list outP x.out * (posP ↦ z) * Assn.list bestP x.best *
    (resP ↦ x.bv) * (resP + 1 ↦ x.bl)
  post := fun x args c => ⨆ (iP : ℕ) (zP : ℕ) (emAP : ℕ) (aP : ℕ) (emP : ℕ) (vOutP : ℕ)
      (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ) (cntP : ℕ) (mP : ℕ) (qP : ℕ) (outP : ℕ) (posP : ℕ)
      (bestP : ℕ) (resP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ) (irest' : List ℕ) (zrest' : List ℕ)
      (arest' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ) (mb' : List ℕ)
      (qb' : List ℕ) (out' : List ℕ) (best' : List ℕ) (bv' : ℕ) (bl' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, zP, x.Z.length, emAP, aP, x.A.length, emP, vOutP,
        bdOutP, hdrP, cP, cntP, mP, qP, outP, posP, bestP, resP, x.s1, x.k, x.r, x.p,
        x.S.toHGraph.lam x.A.toFinset] ∧
      irest'.length = x.irest.length ∧ zrest'.length = x.zrest.length ∧
      arest'.length = x.arest.length ∧ vOut'.length = x.vOut.length ∧
      bdOut'.length = x.bdOut.length ∧ cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧
      qb'.length = x.qb.length ∧ out'.length = x.out.length ∧ best'.length = x.best.length ∧
      KwBest x.S.toHGraph (x.s1 + 1) x.k x.A bv' bl' best' ∧ bv' ≤ x.bv ∧
      KwRunOut x.S.toHGraph x.s1 x.k x.p x.A x.I x.Z c mb' bv' ∧ (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list emAP (lcMarks (List.replicate x.S.capE 0) x.A 1) *
    Assn.list iP (x.I ++ irest') * Assn.list zP (x.Z ++ zrest') *
    Assn.list aP (x.A ++ arest') * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s1 + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list qP qb' * Assn.list outP out' * (posP ↦ z) * Assn.list bestP best' *
    (resP ↦ bv') * (resP + 1 ↦ bl')

lemma kwRunSpecOn_univ (w : ℕ) : kwRunSpecOn w Set.univ = kwRunSpec w := by
  simp only [kwRunSpecOn, kwRunSpec, Set.mem_univ, implies_true, true_and, and_true,
    HGraph.isClosedSet_univ]

set_option maxHeartbeats 1000000 in
theorem kwRun_meetsOn {w : ℕ} {p : Program} {f chipP scanP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (kwRun chipP scanP))
    (hchip : Meets w p chipP ((lcChipSpecOn w R).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p))
    (hscan : Meets w p scanP ((kwScanSpec w).withCost fun x _ =>
      x.As.length * kwOneBound x.A.length x.T x.r + 50)) :
    Meets w p f ((kwRunSpecOn w R).withCost fun x _ =>
      kwRunCost x.A.length x.Z.length x.s1 x.k x.r x.p x.T) := by
  sep_enter ⟨L, S, A, arest, I, irest, Z, zrest, vOut, bdOut, cb, mb, qb, out, best, bv, bl, s1, k,
      r, p⟩
    with hOk hIR hRc hiP hzP haP hvOutP hbdOutP hhdrP hcntP hqP houtP hbestP hresP
  obtain ⟨hV, hAn, hAE, hIn, hIE, hZn, hrk, hk, hIT, hn, hAI, hxn, hTa, hTb, hvO, hbO, hcb, hmb,
    hqb, hout, hwI, hwk, hws, hwO, hwA, hwv, hwb, hbest, hA⟩ := hOk
  simp only [KwRunIn.T] at *
  obtain ⟨T, hT⟩ : ∃ T, T = p * (s1 + 1) ^ r := ⟨_, rfl⟩
  rw [← hT] at hIT hn hAI hTa hTb hcb hqb hout hqP
  rw [← hT]
  sep_step
  have hrOk : (LcRecIn.mk L S I irest Z zrest vOut bdOut cb mb qb [] out s1 (Z.length + k - 1) r p
      (p * (s1 + 1) ^ r)).Ok w := by
    rw [← hT]
    refine ⟨hV, hIn, hIE, hZn, hrk, by rw [hT], hn, by dsimp only; wr_omega, hvO, hbO, hcb, hmb, hqb,
      (Nat.mul_le_mul_right _ (kwBound_le_tree S.toHGraph I _ hk)).trans hout, hwI,
      by dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega, by simp; wr_omega, hA⟩
  have hrOk' : (LcChipIn.mk L S I irest Z zrest vOut bdOut cb mb qb out s1 (Z.length + k - 1) r
      p).toRec.Ok w := hrOk
  have hqP' : qP + (p * (s1 + 1) ^ r + 1) < 2 ^ w := by rw [← hT]; exact hqP
  sep_step from (LcChipIn.mk L S I irest Z zrest vOut bdOut cb mb qb out s1 (Z.length + k - 1) r p)
  have hlo : LcRecOut S.toHGraph s1 (Z.length + k - 1) (p * (s1 + 1) ^ r) p I Z [] out c mb' out'
      pos' := by assumption
  have hloR : c = 1 → ∀ e ∈ mb', e ∈ R := by assumption
  rw [← hT] at hlo
  have hcc := kwChip_cost_le (x := Z.length) (s1 := s1) (r := r) (p := p) hk hIT
  rw [← kwChipTerm] at hcc
  sep_step
  · -- a violator
    have hc1 : c = 1 := by assumption
    have hfin : KwRunOut S.toHGraph s1 k p A I Z 1 mb' bv := by
      rcases hlo with ⟨hc0, -⟩ | ⟨-, hnd, hM⟩
      · wr_omega
      · exact Or.inr ⟨rfl, hnd, hM⟩
    sep_run
    all_goals unfold kwRunCost; wr_omega
  · -- the list `As`: test each set
    have hc1 : c ≠ 1 := by assumption
    obtain ⟨-, As, hok, hout', hpos'⟩ := hlo.resolve_right fun h => hc1 h.1
    rw [List.nil_append] at hout'
    rw [List.length_nil, Nat.zero_add] at hpos'
    subst hout' hpos'
    have hEl : (lcEnc As).length ≤ out.length := by
      have := length_lcEnc_of_ok hok
      have := (Nat.mul_le_mul_right (T + 1) (kwBound_le_tree S.toHGraph I Z hk)).trans hout
      wr_omega
    have hcnt' : As.length ≤ 2 * (s1 + 2) ^ (k + 1) :=
      hok.count.trans (kwCount_le S.toHGraph I Z hk)
    have hsc : As.length * kwOneBound A.length T r ≤ 2 * kwScanTerm A.length s1 k r T := by
      unfold kwScanTerm
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hcnt'
    have hAs : ∀ B ∈ As, B.Nodup ∧ (∀ e ∈ B, e ∈ S.toHGraph.edges) ∧ B.length ≤ T :=
      fun B hB => by
        obtain ⟨h1, h2, -, h4, -⟩ := hok.sound B hB
        exact ⟨h1, fun e he => h4 (List.mem_toFinset.mpr he), h2⟩
    sep_step
    sep_step
    sep_step
    have hvO' : vOut'.length = vOut.length := by assumption
    have hbO' : bdOut'.length = bdOut.length := by assumption
    have hsOk : (KwScanIn.mk L S A arest As (out.drop (lcEnc As).length) vOut' bdOut' best bv bl
        (s1 + 1) k T r).Ok w := by
      refine ⟨hV, hAn, hAE, hAs, hrk, hTa, hTb, ?_, ?_, by dsimp only; wr_omega, ?_, by
        dsimp only; wr_omega, by dsimp only; wr_omega, by dsimp only; wr_omega, hbest, hA⟩ <;> dsimp only
      · rw [hvO']; exact le_trans (Nat.mul_le_mul_left _ hAI) hvO
      · rw [hbO']; exact le_trans (Nat.mul_le_mul_left _ hAI) hbO
      · simp; wr_omega
    have hoP : outP + ((lcEnc As).length + (out.drop (lcEnc As).length).length) < 2 ^ w := by
      simp; wr_omega
    sep_step from (KwScanIn.mk L S A arest As (out.drop (lcEnc As).length) vOut' bdOut' best bv
      bl (s1 + 1) k T r)
    have hsc' : ∀ B ∈ As, KwCand S.toHGraph (s1 + 1) k A.toFinset B.toFinset →
        bv' ≤ kwSum S.toHGraph A.toFinset B.toFinset + 1 := by assumption
    have hfin : KwRunOut S.toHGraph s1 k p A I Z 0 mb' bv' := by
      refine Or.inl ⟨rfl, fun B hB hc => ?_⟩
      obtain ⟨B', hB', rfl⟩ := hok.complete B hB
      exact hsc' B' hB' hc
    sep_run
    all_goals unfold kwRunCost; wr_omega

theorem kwRun_meets {w : ℕ} {p : Program} {f chipP scanP : ℕ}
    (hp : p.procs[f]? = some (kwRun chipP scanP))
    (hchip : Meets w p chipP ((lcChipSpec w).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p))
    (hscan : Meets w p scanP ((kwScanSpec w).withCost fun x _ =>
      x.As.length * kwOneBound x.A.length x.T x.r + 50)) :
    Meets w p f ((kwRunSpec w).withCost fun x _ =>
      kwRunCost x.A.length x.Z.length x.s1 x.k x.r x.p x.T) := by
  rw [← kwRunSpecOn_univ]
  rw [← lcChipSpecOn_univ] at hchip
  exact kwRun_meetsOn _ hp hchip hscan

end MinorDecomp
