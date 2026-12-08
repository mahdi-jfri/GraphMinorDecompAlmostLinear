module

public import MinorDecomp.Lean.SmallLeanLeaf
import MinorDecomp.Wram.FastArithHook

/-!
# All tests of the small bags (Lemma 15.22)

For two nodes `t₁, t₂` whose bags have fewer than `2s` vertices, Korhonen's Lemma 15.22
(`lem:smallleanfindminiwitness`) runs the test of `slLeaf` for all
`X₁ ⊆ bag(t₁)` and `X₂ ⊆ bag(t₂)` of size at most `k`. The procedure `slRec` runs it for all
digit vectors: at position `i` it tries each digit `d ≤ |L₁|` (for `i < k`) or `d ≤ |L₂|` (for
`i ≥ k`) and calls itself at `i + 1`; at position `2k` it runs one test. It stops at the first
test that finds a small separator.

So there are `(|L₁| + 1)^k (|L₂| + 1)^k ≤ (2s)^{2k}` tests, as in the paper. Their count is not a
word in general, so the enumeration is a recursion of depth `2k` and not a counter.

* `slRec_meets`: if `slRec` returns `1`, some digit vector that extends the first `i` digits
  gives a separator of fewer than `min(α, |X₁|, |X₂|)` vertices, and its sets are marked. If it
  returns `0`, every digit vector within the bounds that extends the first `i` digits gives
  sets whose separators all have at least `min(α, |X₁|, |X₂|)` vertices.
-/

@[expose] public section

open Finset WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Digit vectors -/

/-- The bound of digit `j`: `b₁` for the first `kk` digits and `b₂` for the others. -/
def slBnd (b₁ b₂ kk j : ℕ) : ℕ := if j < kk then b₁ else b₂

/-- `ds'` extends the first `i` digits of `ds`, has the same length, and its later digits are
within the bounds. -/
def SlExt (b₁ b₂ kk : ℕ) (ds : List ℕ) (i : ℕ) (ds' : List ℕ) : Prop :=
  ds'.length = ds.length ∧ ds'.take i = ds.take i ∧
    ∀ j (hj : j < ds'.length), i ≤ j → ds'[j] ≤ slBnd b₁ b₂ kk j

lemma take_succ_eq {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

/-- A digit vector that extends the first `i` digits of `ds` and has the digit `d` at `i`
extends the first `i + 1` digits of `q.set i d`, for any `q` that agrees with `ds` before `i`. -/
lemma slExt_set {b₁ b₂ kk : ℕ} {ds q ds' : List ℕ} {i d : ℕ} (hi : i < ds.length)
    (hq : q.length = ds.length) (hqt : q.take i = ds.take i) (h : SlExt b₁ b₂ kk ds i ds')
    (hd : ds'[i]'(by rw [h.1]; exact hi) = d) : SlExt b₁ b₂ kk (q.set i d) (i + 1) ds' := by
  obtain ⟨hl, ht, hb⟩ := h
  refine ⟨by rw [List.length_set, hq, hl], ?_, fun j hj hij => hb j hj (by wr_omega)⟩
  rw [take_succ_eq (by rw [hl]; exact hi), take_succ_eq (by rw [List.length_set, hq]; exact hi), ht,
    List.getElem_set_self, hd]
  congr 1
  rw [List.take_set_of_le (le_refl i), hqt]

/-- The first `i` digits of `q.set i d` are those of `q`. -/
lemma take_set_self (q : List ℕ) (i d : ℕ) : (q.set i d).take i = q.take i :=
  List.take_set_of_le (le_refl i)

/-! ## The bound of a digit -/

/-- `slSel` returns the bound `slBnd b1 b2 kk i` of digit `i`. -/
wram_def slSel (i, kk, b1, b2) {
  if i < kk {
    return b1
  }
  return b2
}

def slSelSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (i, kk, b1, b2) args => ⌜args = [i, kk, b1, b2] ∧ 1 < 2 ^ w⌝
  post := fun (i, kk, b1, b2) args r => ⌜args = [i, kk, b1, b2] ∧ r = slBnd b1 b2 kk i⌝

theorem slSel_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some slSel) :
    Meets w p f ((slSelSpec w).withCost fun _ _ => 10) := by
  sep_enter ⟨i, kk, b1, b2⟩ with hw
  sep_step
  · sep_run
    simp [slBnd, hcond]
  · sep_run
    simp [slBnd, hcond]

/-! ## The recursion -/

/-- All tests below position `i`. -/
wram_def slRec (self lf sel : ℕ)
    (dg, kk, l1, b1, l2, b2, mA, mB, mV, mR, mS, io, ib, ie, n, al, h, i) {
  if i == kk + kk {
    r := lf(dg, kk, l1, b1, l2, b2, mA, mB, mV, mR, mS, io, ib, ie, n, al, h)
    return r
  }
  B := sel(i, kk, b1, b2)
  r := 0
  for d in 0 .. B + 1 {
    mem[dg + i] := d
    r := self(dg, kk, l1, b1, l2, b2, mA, mB, mV, mR, mS, io, ib, ie, n, al, h, i + 1)
    if r == 1 {
      return 1
    }
  }
  return 0
}

/-- The argument of `slRec`: that of a test, and the position `i`. -/
structure SlRecArg where
  G : Graph
  L₁ : List ℕ
  L₂ : List ℕ
  ds : List ℕ
  kk : ℕ
  al : ℕ
  i : ℕ

/-- The test with the digits `ds'`. -/
def SlRecArg.leaf (x : SlRecArg) (ds' : List ℕ) : SlLeafArg := ⟨x.G, x.L₁, x.L₂, ds', x.kk, x.al⟩

/-- No test below position `i` finds a small separator. -/
def SlRecArg.None (x : SlRecArg) : Prop :=
  ∀ ds', SlExt x.L₁.length x.L₂.length x.kk x.ds x.i ds' →
    ∀ S, x.G.IsSeparator (x.leaf ds').X₁ (x.leaf ds').X₂ S → (x.leaf ds').c ≤ S.card

/-- At position `2kk` the only extension is `ds` itself. -/
lemma SlRecArg.none_base {x : SlRecArg} (hi : x.i = x.kk + x.kk) (hds : x.ds.length = x.kk + x.kk)
    (h : ∀ S, x.G.IsSeparator (x.leaf x.ds).X₁ (x.leaf x.ds).X₂ S → (x.leaf x.ds).c ≤ S.card) :
    x.None := by
  intro ds' hext
  obtain ⟨hl, ht, -⟩ := hext
  have e : ds' = x.ds := by
    rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega)] at ht
    exact ht
  subst e
  exact h

/-- No test below position `i` whose digit at `i` is less than `d` finds a small separator. -/
def SlRecArg.NoneBelow (x : SlRecArg) (d : ℕ) : Prop :=
  ∀ ds', SlExt x.L₁.length x.L₂.length x.kk x.ds x.i ds' → ds'.getD x.i 0 < d →
    ∀ S, x.G.IsSeparator (x.leaf ds').X₁ (x.leaf ds').X₂ S → (x.leaf ds').c ≤ S.card

/-- One more digit: if no test with the digit `d` at `i` finds a small separator (the tests below
position `i + 1` from `q.set i d`), then `NoneBelow` goes from `d` to `d + 1`, by `slExt_set`. -/
lemma SlRecArg.noneBelow_succ {x : SlRecArg} {q : List ℕ} {d : ℕ} (hi : x.i < x.ds.length)
    (hq : q.length = x.ds.length) (hqt : q.take x.i = x.ds.take x.i) (h : x.NoneBelow d)
    (h' : SlRecArg.None ⟨x.G, x.L₁, x.L₂, q.set x.i d, x.kk, x.al, x.i + 1⟩) :
    x.NoneBelow (d + 1) := by
  intro ds' hext hd
  have hil : x.i < ds'.length := by rw [hext.1]; exact hi
  rw [List.getD_eq_getElem _ _ hil] at hd
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
  · exact h ds' hext (by rw [List.getD_eq_getElem _ _ hil]; exact hlt)
  · exact h' ds' (slExt_set hi hq hqt hext heq)

/-- When every digit at `i` up to its bound is done, no test below position `i` finds a small
separator: the digit at `i` of an extension is at most its bound. -/
lemma SlRecArg.none_of_noneBelow {x : SlRecArg} (hi : x.i < x.ds.length)
    (h : x.NoneBelow (slBnd x.L₁.length x.L₂.length x.kk x.i + 1)) : x.None := by
  intro ds' hext
  have hil : x.i < ds'.length := by rw [hext.1]; exact hi
  refine h ds' hext ?_
  rw [List.getD_eq_getElem _ _ hil]
  exact Nat.lt_succ_of_le (hext.2.2 x.i hil le_rfl)

/-- `slRec` runs the tests below position `i`. -/
def slRecSpec (w : ℕ) : Spec SlRecArg where
  pre x args := ⨆ (dg : ℕ) (l1 : ℕ) (l2 : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ),
    ⌜args = [dg, x.kk, l1, x.L₁.length, l2, x.L₂.length, mA, mB, mV, mR, mS, io, ib, ie, x.G.n,
        x.al, h, x.i] ∧
      x.G.IsValid ∧ x.ds.length = x.kk + x.kk ∧ x.i ≤ x.kk + x.kk ∧ (∀ u ∈ x.L₁, u < x.G.n) ∧
      (∀ u ∈ x.L₂, u < x.G.n) ∧ h + Flow.flowSpace x.G.n < 2 ^ w ∧ x.kk + x.kk < 2 ^ w ∧
      x.L₁.length + 1 < 2 ^ w ∧ x.L₂.length + 1 < 2 ^ w ∧ 15 < 2 ^ w⌝ *
    Assn.list dg x.ds * Assn.list l1 x.L₁ * Assn.list l2 x.L₂ *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n ∅) *
      Assn.list mS (wsMarks x.G.n ∅) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n)
  post x args r := ⨆ (dg : ℕ) (l1 : ℕ) (l2 : ℕ) (mA : ℕ) (mB : ℕ) (mV : ℕ) (mR : ℕ) (mS : ℕ)
      (io : ℕ) (ib : ℕ) (ie : ℕ) (h : ℕ) (ds' : List ℕ) (R : Finset ℕ) (S : Finset ℕ),
    ⌜args = [dg, x.kk, l1, x.L₁.length, l2, x.L₂.length, mA, mB, mV, mR, mS, io, ib, ie, x.G.n,
        x.al, h, x.i] ∧
      ds'.length = x.ds.length ∧ ds'.take x.i = x.ds.take x.i ∧
      ((r = 1 ∧ SlHit x.G (x.leaf ds').X₁ (x.leaf ds').X₂ (x.leaf ds').c R S) ∨
        (r = 0 ∧ R = ∅ ∧ S = ∅ ∧ x.None))⌝ *
    Assn.list dg ds' * Assn.list l1 x.L₁ * Assn.list l2 x.L₂ *
      Assn.list mA (wsMarks x.G.n ∅) * Assn.list mB (wsMarks x.G.n ∅) *
      Assn.list mV (List.replicate x.G.n 1) * Assn.list mR (wsMarks x.G.n R) *
      Assn.list mS (wsMarks x.G.n S) * Wram.incAssn io ib ie x.G *
      Assn.tank h (Flow.flowSpace x.G.n)

/-- The cost below position `i`, with `r = 2kk - i` positions left and `C` the cost of a test. -/
def slRecCostAux (C b₁ b₂ kk : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => C + 40
  | r + 1, i => (slBnd b₁ b₂ kk i + 1) * (slRecCostAux C b₁ b₂ kk r (i + 1) + 80) + 80

/-- The cost of `slRec` at position `i`. -/
def slRecCost (x : SlRecArg) : ℕ :=
  slRecCostAux (slLeafCost x.G.n x.G.m x.kk) x.L₁.length x.L₂.length x.kk (x.kk + x.kk - x.i) x.i

lemma slRecCost_eq (G : Graph) (L₁ L₂ ds : List ℕ) (kk al i : ℕ) :
    slRecCost ⟨G, L₁, L₂, ds, kk, al, i⟩ =
      slRecCostAux (slLeafCost G.n G.m kk) L₁.length L₂.length kk (kk + kk - i) i := rfl

/-- The measure of the recursion: the number of positions left. -/
def slRecMeasure (x : SlRecArg) (_ : List ℕ) : ℕ := x.kk + x.kk - x.i

set_option maxHeartbeats 800000 in
theorem slRec_meets {w : ℕ} {p : Program} {f lf sel : ℕ}
    (hp : p.procs[f]? = some (slRec f lf sel))
    (hlf : Meets w p lf ((slLeafSpec w).withCost fun x _ => slLeafCost x.G.n x.G.m x.kk))
    (hsel : Meets w p sel ((slSelSpec w).withCost fun _ _ => 10)) :
    Meets w p f ((slRecSpec w).withCost fun x _ => slRecCost x) := by
  refine meets_of_below slRecMeasure hp fun M hM => ?_
  sep_enter ⟨G, L₁, L₂, ds, kk, al, i⟩ with hμ hG hds hi hL₁ hL₂ hh hkw hb₁ hb₂ hw
  simp only [slRecMeasure] at hμ
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step
  · -- position `2kk`: one test
    have hcost : slRecCost ⟨G, L₁, L₂, ds, kk, al, i⟩ = slLeafCost G.n G.m kk + 40 := by
      simp only [slRecCost, show kk + kk - i = 0 by wr_omega]; rfl
    sep_step
    sep_step from (⟨G, L₁, L₂, ds, kk, al⟩ : SlLeafArg)
    sep_run
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, hR, hS, h0⟩
    · exact Or.inl ⟨rfl, h1⟩
    · exact Or.inr ⟨rfl, hR, hS,
        SlRecArg.none_base (x := ⟨G, L₁, L₂, ds, kk, al, i⟩) hcond hds h0⟩
  · -- position `i < 2kk`: try each digit
    have hik : i < kk + kk := by wr_omega
    have hμ' : kk + kk - (i + 1) < M := by wr_omega
    have hil : i < ds.length := by wr_omega
    sep_step
    sep_step from (i, kk, L₁.length, L₂.length)
    have hB1 : B + 1 < 2 ^ w := by
      rw [hB]; unfold slBnd; split_ifs <;> wr_omega
    obtain ⟨Cn, hCn⟩ : ∃ Cn, slRecCostAux (slLeafCost G.n G.m kk) L₁.length L₂.length kk
        (kk + kk - (i + 1)) (i + 1) = Cn := ⟨_, rfl⟩
    have hcost : slRecCost ⟨G, L₁, L₂, ds, kk, al, i⟩ = (B + 1) * (Cn + 80) + 80 := by
      rw [slRecCost_eq, show kk + kk - i = (kk + kk - (i + 1)) + 1 by wr_omega, ← hCn, hB]
      rfl
    rw [hcost]
    sep_step
    sep_for (fun d (q : List ℕ) => ⟨[dg, kk, l1, L₁.length, l2, L₂.length, mA, mB, mV, mR, mS,
        io, ib, ie, G.n, al, h_1, i, 0, B, d],
        d ≤ B + 1 ∧ q.length = ds.length ∧ q.take i = ds.take i ∧
          SlRecArg.NoneBelow ⟨G, L₁, L₂, ds, kk, al, i⟩ d,
        (B + 1 - d) * (Cn + 60) + 30,
      [Assn.list dg q, Assn.list l1 L₁, Assn.list l2 L₂, Assn.list mA (wsMarks G.n ∅),
        Assn.list mB (wsMarks G.n ∅), Assn.list mV (List.replicate G.n 1),
        Assn.list mR (wsMarks G.n ∅), Assn.list mS (wsMarks G.n ∅),
        Wram.incAssn io ib ie G, Assn.tank h_1 (Flow.flowSpace G.n)]⟩) with q
    · have hiq : i < q.length := by wr_omega
      sep_step
      sep_step from (⟨G, L₁, L₂, q.set i d, kk, al, i + 1⟩ : SlRecArg)
      rw [slRecCost_eq, hCn]
      have htk : ds'.take i = ds.take i := by
        have e := congrArg (List.take i) h_2
        rw [List.take_take, List.take_take, min_eq_left (Nat.le_succ i), take_set_self,
          hinv_2] at e
        exact e
      have hlen : ds'.length = ds.length := by rw [h, List.length_set, hinv_1]
      sep_step
      · subst hcond_1
        sep_run
        · have hd1 : (1 : ℤ) ≤ ↑B + 1 - ↑d := by wr_omega
          wr_nlinarith
        · rcases h_3 with ⟨-, hS⟩ | ⟨h0, -⟩
          · exact Or.inl ⟨rfl, hS⟩
          · exact absurd h0 one_ne_zero
      · rcases h_3 with ⟨h1, -⟩ | ⟨h0, hR, hS, hn⟩
        · exact absurd h1 hcond_1
        subst h0 hR hS
        sep_run
        exact SlRecArg.noneBelow_succ (x := ⟨G, L₁, L₂, ds, kk, al, i⟩) hil hinv_1 hinv_2 hinv_3 hn
    · sep_run
      subst hB
      exact Or.inr ⟨rfl, rfl, rfl,
        SlRecArg.none_of_noneBelow (x := ⟨G, L₁, L₂, ds, kk, al, i⟩) hil hinv_3⟩

end MinorDecomp
