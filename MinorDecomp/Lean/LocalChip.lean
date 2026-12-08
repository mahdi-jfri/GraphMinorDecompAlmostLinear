module

public import MinorDecomp.Lean.LocalChipRec
import MinorDecomp.Wram.FastArithHook

/-!
# Korhonen's Lemma 7.3 as a program

Lemma 7.3 lists, for a set `I` of hyperedges and numbers `p`, `s`
and `k`, all sets `A ⊇ I` of hyperedges with `|V(A)| ≤ s` and `λ(A) ≤ k` such that every
internal component of `A` meets `I`, or it returns a multiplicity-`p`-violator. It takes
`O(|I| rank(G)) + p s^{O(k + rank(G))}` steps, and it lists at most `s^{O(k)}` sets.

The program `lcChip` computes `T = p (s + 1)^r` (`lcPow`) and runs the recursion `lcRec` on
`I` and a list `X`. With `X = []` this is the lemma: `LcCond G s k I ∅ A` says exactly that `A`
is one of the sets above. A list `X ≠ []` asks in addition that `X ⊆ bd(A)`, as in the proof
of the lemma; Lemma 7.4 uses this.

The rank bound `r ≥ rank(G)` is an input, so the cost is in terms of `r`. The output is written
from the start of the output array, each set `A` as `|A|` followed by its hyperedges. The cost
bound of `lcChip_meets` is a constant times
`(|I| + 1)(r + 1) + (p + 1)(s + 2)^{(k + 1 - |X|) + r + 2}(r + 1)^2 (k + 1)` (`lcChipBound`). For
`X = []` this is `O(|I| rank(G)) + p s^{O(k + rank(G))}` when `s ≥ 2` and `p ≥ 1`. The number of
listed sets is at most `lcBound ≤ 2 (s + 2)^{k + 2 - |X|}` (`lcBound_le_pow`). The exponent
`k + 1 - |X|` matters for Lemma 7.4, which calls the recursion with a large `X` and `k`.
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open HGraph

wram_def lcPow (p, s1, r) {
  t := p
  for i in 0 .. r {
    t := t * s1
  }
  return t
}

/-- `lcPow` computes `p s1^r`. -/
@[expose] def lcPowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (p, s1, r) args => ⌜args = [p, s1, r] ∧ 1 ≤ s1 ∧ p * s1 ^ r < 2 ^ w⌝
  post := fun (p, s1, r) args t => ⌜args = [p, s1, r] ∧ t = p * s1 ^ r⌝

theorem lcPow_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lcPow) :
    Meets w p f ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20) := by
  sep_enter ⟨p, s1, r⟩ with hs1 hw
  sep_step
  sep_for (fun i (t : ℕ) => ⟨[p, s1, r, t, i], i ≤ r ∧ t = p * s1 ^ i, (r - i) * 10 + 5, []⟩)
    with t
  · have hle : p * s1 ^ (i + 1) ≤ p * s1 ^ r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs1 (by wr_omega))
    have hts : t * s1 = p * s1 ^ (i + 1) := by rw [hinv_1, pow_succ, Nat.mul_assoc]
    sep_step
  · sep_run

/-! ## The cost -/

/-- The bound of `lcChip_meets`, for `|I| = n` and `|X| = x`. -/
@[expose] def lcChipBound (n x s kB r p : ℕ) : ℕ :=
  (n + 1) * (r + 1) + (p + 1) * (s + 2) ^ ((kB + 1 - x) + r + 2) * (r + 1) ^ 2 * (kB + 1)

/-- The number of listed sets is `s^{O(kB + 1 - |X|)}`. -/
lemma lcBound_le_pow (G : HGraph ℕ ℕ) (s kB : ℕ) (I X : List ℕ) :
    lcBound G s kB I X ≤ 2 * (s + 2) ^ ((kB + 1 - X.length) + 1) :=
  (chipTreeMaxNodes_mono (by wr_omega) le_rfl).trans
    (chipTreeMaxNodes_le_pow (s + 1) (kB + 1 - X.length))

private lemma lcNodeCost_le (s kB r p : ℕ) :
    lcNodeCost s kB r p (p * (s + 1) ^ r) ≤
      7000 * ((p + 1) * (s + 2) ^ (r + 1) * (r + 1) ^ 2 * (kB + 1)) := by
  obtain ⟨T, hT⟩ : ∃ T, T = p * (s + 1) ^ r := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨M, hM⟩ : ∃ M, M = (p + 1) * (s + 2) ^ (r + 1) * (r + 1) ^ 2 * (kB + 1) := ⟨_, rfl⟩
  rw [← hM]
  have hp1 : 1 ≤ (s + 2) ^ r := Nat.one_le_pow _ _ (by wr_omega)
  have hT1 : T + 1 ≤ (p + 1) * (s + 2) ^ r := by
    have : p * (s + 1) ^ r ≤ p * (s + 2) ^ r :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by wr_omega) _)
    rw [Nat.add_mul, Nat.one_mul]; wr_omega
  have hR : 1 ≤ (r + 1) ^ 2 := Nat.one_le_pow _ _ (by wr_omega)
  have hsr : (s + 2) ^ r ≤ (s + 2) ^ (r + 1) := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
  have hs2 : s + 2 ≤ (s + 2) ^ (r + 1) := Nat.le_self_pow (by wr_omega) _
  have hA : (T + 1) * (r + 1) ^ 2 ≤ M := by
    rw [hM]
    calc (T + 1) * (r + 1) ^ 2 ≤ ((p + 1) * (s + 2) ^ (r + 1)) * (r + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (hT1.trans (Nat.mul_le_mul_left _ hsr))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hB : (s + 2) * (r + 1) ^ 2 ≤ M := by
    rw [hM]
    calc (s + 2) * (r + 1) ^ 2 ≤ ((p + 1) * (s + 2) ^ (r + 1)) * (r + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (hs2.trans (Nat.le_mul_of_pos_left _ (by wr_omega)))
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hC : (s + 2) * (kB + 1) ≤ M := by
    rw [hM]
    have h1 : s + 2 ≤ (p + 1) * (s + 2) ^ (r + 1) * (r + 1) ^ 2 :=
      (hs2.trans (Nat.le_mul_of_pos_left _ (by wr_omega))).trans (Nat.le_mul_of_pos_right _ hR)
    exact Nat.mul_le_mul_right _ h1
  have hpM : p + 1 ≤ M := by
    rw [hM]
    have h1 : 1 ≤ (s + 2) ^ (r + 1) * (r + 1) ^ 2 * (kB + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by wr_omega)) hR) (by wr_omega)
    calc p + 1 = (p + 1) * 1 := by ring
      _ ≤ (p + 1) * ((s + 2) ^ (r + 1) * (r + 1) ^ 2 * (kB + 1)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h1 : (T + 1) * (r + 1) ≤ (T + 1) * (r + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by wr_omega) _)
  have h2 : T * (r + 1) ≤ (T + 1) * (r + 1) ^ 2 :=
    (Nat.mul_le_mul_right _ (by wr_omega)).trans h1
  have h3 : r * (2 * ((T + 1) * (60 * r + 120)) + 40 * (s + 1) + 150) ≤
      240 * ((T + 1) * (r + 1) ^ 2) + 190 * ((s + 2) * (r + 1) ^ 2) := by
    have e : r * (2 * ((T + 1) * (60 * r + 120)) + 40 * (s + 1) + 150) =
        2 * ((T + 1) * (r * (60 * r + 120))) + r * (40 * (s + 1) + 150) := by ring
    have h4 : r * (60 * r + 120) ≤ 120 * (r + 1) ^ 2 := by
      calc r * (60 * r + 120) ≤ (r + 1) * (120 * (r + 1)) := Nat.mul_le_mul (by wr_omega) (by wr_omega)
        _ = 120 * (r + 1) ^ 2 := by ring
    have h5 : (T + 1) * (r * (60 * r + 120)) ≤ 120 * ((T + 1) * (r + 1) ^ 2) := by
      calc (T + 1) * (r * (60 * r + 120)) ≤ (T + 1) * (120 * (r + 1) ^ 2) :=
            Nat.mul_le_mul_left _ h4
        _ = _ := by ring
    have h6 : r * (40 * (s + 1) + 150) ≤ 190 * ((s + 2) * (r + 1) ^ 2) := by
      calc r * (40 * (s + 1) + 150) ≤ (r + 1) ^ 2 * (190 * (s + 2)) :=
            Nat.mul_le_mul ((Nat.le_succ r).trans (Nat.le_self_pow (by wr_omega) _)) (by wr_omega)
        _ = _ := by ring
    wr_omega
  have h7 : s * (30 * kB + 80) + kB * (30 * s + 80) ≤ 80 * ((s + 2) * (kB + 1)) := by
    have e : s * (30 * kB + 80) + kB * (30 * s + 80) = 60 * (s * kB) + 80 * s + 80 * kB := by
      ring
    have e2 : (s + 2) * (kB + 1) = s * kB + s + 2 * kB + 2 := by ring
    wr_omega
  have hsM : s + 2 ≤ M := (Nat.le_mul_of_pos_right _ (by wr_omega)).trans hC
  have hTA : T + 1 ≤ (T + 1) * (r + 1) ^ 2 := Nat.le_mul_of_pos_right _ hR
  unfold lcNodeCost lcViolBound
  wr_omega

/-- **The cost of Lemma 7.3** is `O(|I| r) + p s^{O(k + r)}`. -/
lemma lcRecCost_le_chip {G : HGraph ℕ ℕ} {I X : List ℕ} {s kB r p : ℕ}
    (hr : ∀ e ∈ I, (G.inc e).card ≤ r) :
    lcRecCost G I X s kB r p (p * (s + 1) ^ r) + 20 * r + 100 ≤
      30000 * lcChipBound I.length X.length s kB r p := by
  have h1 := edgeSetWork_le_of_rank hr
  have h2 := lcBound_le_pow G s kB I X
  have h3 := lcNodeCost_le s kB r p
  have h4 := Nat.mul_le_mul h2 h3
  have e : 2 * (s + 2) ^ ((kB + 1 - X.length) + 1) * (7000 * ((p + 1) * (s + 2) ^ (r + 1) *
      (r + 1) ^ 2 * (kB + 1))) = 14000 * ((p + 1) * (s + 2) ^ ((kB + 1 - X.length) + r + 2) *
      (r + 1) ^ 2 * (kB + 1)) := by
    ring
  have e2 : (I.length + 1) * (r + 1) = I.length * (r + 1) + (r + 1) := by ring
  unfold lcRecCost lcChipBound
  wr_omega

/-! ## The program -/

/-- The input of `lcChip`: the input of `lcRec` without `T` and with no words written yet. -/
structure LcChipIn where
  L : HGLayout
  S : HGState
  I : List ℕ
  irest : List ℕ
  X : List ℕ
  xrest : List ℕ
  vOut : List ℕ
  bdOut : List ℕ
  cb : List ℕ
  mb : List ℕ
  qb : List ℕ
  orest : List ℕ
  s : ℕ
  kB : ℕ
  r : ℕ
  p : ℕ

/-- The input of `lcRec` that `lcChip` makes, with `T = p (s + 1)^r`. -/
@[expose] def LcChipIn.toRec (x : LcChipIn) : LcRecIn :=
  ⟨x.L, x.S, x.I, x.irest, x.X, x.xrest, x.vOut, x.bdOut, x.cb, x.mb, x.qb, [], x.orest, x.s,
    x.kB, x.r, x.p, x.p * (x.s + 1) ^ x.r⟩

wram_def lcChip (powP recP : ℕ)
    (descP, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP, s, kB,
      r, p) {
  s1 := s + 1
  T := powP(p, s1, r)
  mem[posP] := 0
  c := recP(descP, iP, iLen, xP, xLen, vOutP, bdOutP, hdrP, cP, cntP, mP, qP, emP, outP, posP,
    s, kB, r, p, T)
  return c
}

/-- **Korhonen's Lemma 7.3.** On `I` and `X`, the program returns `0` with the list `As` of all
sets `A` with `LcCond` for `I` and `X` (`LcOutOk`), written at the start of the output array,
or `1` with a multiplicity-`p`-violator in the array of `mb`. -/
@[expose] def lcChipSpec (w : ℕ) : Spec LcChipIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p] ∧ x.toRec.Ok w ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ xP + (x.X.length + x.xrest.length) < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1 + 1) < 2 ^ w ∧ qP + (x.p * (x.s + 1) ^ x.r + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list qP x.qb * Assn.list outP x.orest * (posP ↦ z)
  post := fun x args c => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ)
      (irest' : List ℕ) (xrest' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ)
      (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p] ∧
      irest'.length = x.irest.length ∧ xrest'.length = x.xrest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.orest.length ∧
      LcRecOut x.S.toHGraph x.s x.kB (x.p * (x.s + 1) ^ x.r) x.p x.I x.X [] x.orest c mb' out'
        pos'⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ irest') * Assn.list xP (x.X ++ xrest') *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list qP qb' * Assn.list outP out' * (posP ↦ pos')

/-- **Korhonen's Lemma 7.3, with the place of a violator.** For a closed set `R` of hyperedges
that contains `I`, a violator that `lcChip` finds lies in `R`. For `R` the set of all hyperedges
this is `lcChipSpec` (`lcChipSpecOn_univ`). -/
@[expose] def lcChipSpecOn (w : ℕ) (R : Set ℕ) : Spec LcChipIn where
  pre := fun x args => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ) (z : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p] ∧ x.toRec.Ok w ∧
      (∀ e ∈ x.I, e ∈ R) ∧ x.S.toHGraph.IsClosedSet R ∧
      iP + (x.I.length + x.irest.length) < 2 ^ w ∧ xP + (x.X.length + x.xrest.length) < 2 ^ w ∧
      vOutP + x.vOut.length < 2 ^ w ∧ bdOutP + x.bdOut.length < 2 ^ w ∧ hdrP + 2 < 2 ^ w ∧
      cntP + (x.s + 1 + 1) < 2 ^ w ∧ qP + (x.p * (x.s + 1) ^ x.r + 1) < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ x.irest) * Assn.list xP (x.X ++ x.xrest) *
    Assn.list vOutP x.vOut * Assn.list bdOutP x.bdOut * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP x.cb * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP x.mb *
    Assn.list qP x.qb * Assn.list outP x.orest * (posP ↦ z)
  post := fun x args c => ⨆ (iP : ℕ) (xP : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (hdrP : ℕ) (cP : ℕ)
      (cntP : ℕ) (mP : ℕ) (qP : ℕ) (emP : ℕ) (outP : ℕ) (posP : ℕ) (a0 : ℕ) (a1 : ℕ)
      (irest' : List ℕ) (xrest' : List ℕ) (vOut' : List ℕ) (bdOut' : List ℕ) (cb' : List ℕ)
      (mb' : List ℕ) (qb' : List ℕ) (out' : List ℕ) (pos' : ℕ),
    ⌜args = [x.L.descP, iP, x.I.length, xP, x.X.length, vOutP, bdOutP, hdrP, cP, cntP, mP, qP,
        emP, outP, posP, x.s, x.kB, x.r, x.p] ∧
      irest'.length = x.irest.length ∧ xrest'.length = x.xrest.length ∧
      vOut'.length = x.vOut.length ∧ bdOut'.length = x.bdOut.length ∧
      cb'.length = x.cb.length ∧ mb'.length = x.mb.length ∧ qb'.length = x.qb.length ∧
      out'.length = x.orest.length ∧
      LcRecOut x.S.toHGraph x.s x.kB (x.p * (x.s + 1) ^ x.r) x.p x.I x.X [] x.orest c mb' out'
        pos' ∧ (c = 1 → ∀ e ∈ mb', e ∈ R)⌝ *
    hgAssn x.L x.S * Assn.list emP (List.replicate x.S.capE 0) *
    Assn.list iP (x.I ++ irest') * Assn.list xP (x.X ++ xrest') *
    Assn.list vOutP vOut' * Assn.list bdOutP bdOut' * (hdrP ↦ a0) * (hdrP + 1 ↦ a1) *
    Assn.list cP cb' * Assn.list cntP (List.replicate (x.s + 1 + 1) 0) * Assn.list mP mb' *
    Assn.list qP qb' * Assn.list outP out' * (posP ↦ pos')

lemma lcChipSpecOn_univ (w : ℕ) : lcChipSpecOn w Set.univ = lcChipSpec w := by
  simp only [lcChipSpecOn, lcChipSpec, Set.mem_univ, implies_true, true_and, and_true,
    HGraph.isClosedSet_univ]

theorem lcChip_meetsOn {w : ℕ} {p : Program} {f powP recP : ℕ} (R : Set ℕ)
    (hp : p.procs[f]? = some (lcChip powP recP))
    (hpow : Meets w p powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20))
    (hrec : Meets w p recP ((lcRecSpecOn w R).withCost fun x _ =>
      lcRecCost x.S.toHGraph x.I x.X x.s x.kB x.r x.p x.T)) :
    Meets w p f ((lcChipSpecOn w R).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p) := by
  sep_enter ⟨L, S, I, irest, X, xrest, vOut, bdOut, cb, mb, qb, orest, s, kB, r, p⟩
    with hOk hIR hRc hiP hxP hvOutP hbdOutP hhdrP hcntP hqP
  have hOk' := hOk
  obtain ⟨hV, -, hIE, -, hrk, -, -, -, -, -, -, -, -, -, -, -, -, hwT, -, -⟩ := hOk'
  simp only [LcChipIn.toRec] at hOk hIE hrk hwT
  have hr : ∀ e ∈ I, (S.toHGraph.inc e).card ≤ r := fun e he =>
    card_inc_le_of_rank hrk (hIE e he)
  have hcost := lcRecCost_le_chip (X := X) (s := s) (kB := kB) (p := p) hr
  sep_step
  sep_step from (p, s + 1, r)
  sep_step
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : List ℕ, W₀ = [] := ⟨_, rfl⟩
  sep_apply (show Assn.list outP orest = Assn.list outP (W₀ ++ orest) by rw [hW₀]; rfl)
  sep_apply (show (posP ↦ 0) = (posP ↦ W₀.length) by rw [hW₀]; rfl)
  have hrOk : (LcRecIn.mk L S I irest X xrest vOut bdOut cb mb qb W₀ orest s kB r p
      (p * (s + 1) ^ r)).Ok w := by rw [hW₀]; exact hOk
  sep_step from (LcRecIn.mk L S I irest X xrest vOut bdOut cb mb qb W₀ orest s kB r p
    (p * (s + 1) ^ r))
  subst hW₀
  sep_run

theorem lcChip_meets {w : ℕ} {p : Program} {f powP recP : ℕ}
    (hp : p.procs[f]? = some (lcChip powP recP))
    (hpow : Meets w p powP ((lcPowSpec w).withCost fun x _ => 20 * x.2.2 + 20))
    (hrec : Meets w p recP ((lcRecSpec w).withCost fun x _ =>
      lcRecCost x.S.toHGraph x.I x.X x.s x.kB x.r x.p x.T)) :
    Meets w p f ((lcChipSpec w).withCost fun x _ =>
      30000 * lcChipBound x.I.length x.X.length x.s x.kB x.r x.p) := by
  rw [← lcChipSpecOn_univ]
  rw [← lcRecSpecOn_univ] at hrec
  exact lcChip_meetsOn _ hp hpow hrec

end MinorDecomp
