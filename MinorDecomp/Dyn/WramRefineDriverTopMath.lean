module

public import MinorDecomp.Dyn.WramRefineDriverFront
public import MinorDecomp.Dyn.WramRefineDriverMid
public import MinorDecomp.Dyn.WramRefineDriverBack
import MinorDecomp.Wram.FastArithHook

/-!
# The layout of the scratch of `refRefine`

`refRefine` gets a zero prefix of `2 (n + cap)` words and then `refRefineScrWords M k n` words
of scratch. This file cuts the scratch into the places that the stages use and shows that they
fit.

* The zero prefix holds four zero arrays: the marks of the front (later the marks `inF` of the
  graft), the marks of `X`, the marks `inBlk` and the map `mapV` of the graft.
* The fixed zone holds the arrays of a known size, in three parts by the last stage that uses
  them: the front (`refZone1`), the middle (`refZone2`) and the back (`refZone3`). So after each
  stage its part is free again as one block.
* The rest of the scratch starts with the variable zone of the front (`refFrontVWords`); the
  expansion `D_X` and the scratch of the rebuilds come after the arrays of `D_s`.

`refRefineNeed_le` bounds the sum of all these sizes, and of the sizes that the bounds on the
word size of the stages add, by `refRefineScrWords M k n`. Each size is linear in `cap + n + 1`
with a coefficient below `refRefineScrFactor M k`, and the closure states fit since
`dynScl k` is at most the size of a table of the closure DP (`dynScl_le_tab`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

section RefLayout

/-- The first part of the fixed zone: the arrays that only the front uses. These are the marks
of the appendices, the lengths of the tables, the two traceback arrays, the map `vToX`, the bags
of the prefix phase, the configuration of the DP and the two results. -/
def refZone1 (cap n bB : ℕ) : ℕ :=
  cap + cap + cap + cap + n + cap * bB + 22 + 2

/-- The second part of the fixed zone: the arrays that the middle uses last. These are the order
`App(W) ++ W` (room for `3 cap` nodes), the header of `D_s`, the configuration of the search, its
stack, its three results and its scratch. -/
def refZone2 (cap bB : ℕ) : ℕ :=
  3 * cap + 9 + 16 + cap + 3 + 2 * bB

/-- The third part of the fixed zone: the arrays that the back reads or uses. These are the map
`xToV`, the profiles, the header of `D_X`, the explored nodes, the blockages, the configuration of
the graft, the buffer of the components, the order of the new nodes, and the scratch of the
graft (`refBackGraftScr`). -/
def refZone3 (cap n bB : ℕ) : ℕ :=
  n + cap * (bB * bB) + 9 + cap + cap + 6 + cap + cap + 256 * (cap + 1) * (bB * bB + 1)

/-- The words of the fixed zone. -/
def refFixedWords (cap n bB : ℕ) : ℕ :=
  refZone1 cap n bB + refZone2 cap bB + refZone3 cap n bB

/-- The sum inside `refRefineScrFactor M k`. -/
def refScrInner (k : ℕ) : ℕ :=
  zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
      zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) +
    bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) *
      bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
    zetaEvalScrWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
    zetaInsScrWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
    clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + witEvalScrWords (dynEllAut k) +
    (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) ^ 6

lemma refRefineScrFactor_eq (M k : ℕ) :
    refRefineScrFactor M k = (M + 1) * 2 ^ (dynBagCap k + 4) * refScrInner k := rfl

/-- `2 t ≤ 2 ^ t`. -/
lemma two_mul_le_two_pow (t : ℕ) : 2 * t ≤ 2 ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h1 : t - 1 < 2 ^ (t - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
      rw [← pow_succ']
      congr 1
      wr_omega
    wr_omega

/-- **The row of a closure state is at most the size of a table of the closure DP.** The row
has `1 + (c + 1) 2 ^ (Mv²) (2 + Mv + Mv²)` words with `Mv = c + ℓ + 1`, while the table has
`bkMaxStates ≥ (M' + 1) (2 ^ Mv) ^ M'` entries with `M' = bkMaxNodes (c + ℓ) ≥ 2 Mv²`. -/
lemma dynScl_le_tab (k : ℕ) :
    dynScl k ≤ zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
      zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) := by
  unfold dynScl clStateRowWords clMaxStates clEntryWords zetaMaxEntries zetaEntryWords
    bkMaxStates
  dsimp only
  have hell1 : 1 ≤ dynEllAut k := by unfold dynEllAut leanDynWidth; wr_omega
  generalize leanSmallClosureC k = c
  generalize dynEllAut k = ell at hell1
  generalize 2 * k + 1 = tw
  unfold clMaxVerts
  wr_set Mv := c + ell + 1 with hMv
  wr_set M' := bkMaxNodes (c + ell) with hM'
  have hM'ge : 2 * (Mv * Mv) ≤ M' := by
    rw [hM', bkMaxNodes, show c + ell + 1 = Mv from rfl]
    wr_nlinarith
  have hcM : c + 1 ≤ M' + 1 := by wr_nlinarith
  -- the base of the power is at least `2 ^ Mv`
  wr_set Y := (M' + 1) * 2 ^ (c + ell + 1) * 2 ^ (2 * tw + 4) with hY
  have hY1 : 2 ^ Mv ≤ Y := by
    rw [hY]
    have h1 : 1 ≤ (M' + 1) := by wr_omega
    have h2 : 1 ≤ 2 ^ (2 * tw + 4) := Nat.one_le_two_pow
    calc 2 ^ Mv = 1 * 2 ^ (c + ell + 1) * 1 := by rw [hMv]; ring
      _ ≤ (M' + 1) * 2 ^ (c + ell + 1) * 2 ^ (2 * tw + 4) := by gcongr
  have hYpow : 2 ^ (Mv * M') ≤ Y ^ M' := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hY1 M'
  -- `2 ^ (Mv²) (2 + Mv + Mv²) ≤ 2 ^ (2 Mv²) ≤ 2 ^ (Mv M')`
  have hMv2 : 2 ≤ Mv := by wr_omega
  have hsq : 2 + Mv + Mv * Mv ≤ 2 ^ (Mv * Mv) := by
    have := two_mul_le_two_pow (Mv * Mv)
    wr_nlinarith
  have hexp : Mv * Mv + Mv * Mv ≤ Mv * M' := by wr_nlinarith
  have hpow : 2 ^ (Mv ^ 2) * (2 + Mv + Mv * Mv) ≤ Y ^ M' := by
    calc 2 ^ (Mv ^ 2) * (2 + Mv + Mv * Mv) ≤ 2 ^ (Mv * Mv) * 2 ^ (Mv * Mv) := by
          rw [sq]; exact Nat.mul_le_mul_left _ hsq
      _ = 2 ^ (Mv * Mv + Mv * Mv) := by rw [pow_add]
      _ ≤ 2 ^ (Mv * M') := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ Y ^ M' := hYpow
  have h1 : (c + 1) * 2 ^ (Mv ^ 2) * (2 + Mv + Mv * Mv) ≤ (M' + 1) * Y ^ M' := by
    rw [mul_assoc]
    exact Nat.mul_le_mul hcM hpow
  have h2 : 1 ≤ 2 ^ ((ell + 1) * (ell + 1)) := Nat.one_le_two_pow
  have h3 : 1 ≤ (M' + 1) * Y ^ M' := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc 1 + (c + 1) * 2 ^ (Mv ^ 2) * (2 + Mv + Mv * Mv)
      ≤ (M' + 1) * Y ^ M' * 3 := by
        generalize (c + 1) * 2 ^ (Mv ^ 2) * (2 + Mv + Mv * Mv) = A at h1 ⊢
        generalize (M' + 1) * Y ^ M' = A' at h1 h3 ⊢
        wr_omega
    _ ≤ 2 ^ ((ell + 1) * (ell + 1)) * ((M' + 1) * Y ^ M') *
        (3 + (ell + 1) * (ell + 1) + bkStateWords tw (c + ell)) := by
      rw [show (M' + 1) * Y ^ M' * 3 = 1 * ((M' + 1) * Y ^ M') * 3 by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) (by wr_omega)

/-- A size `a cap + b n + e` with all three coefficients at most `K` is at most
`K (cap + n + 1)`. -/
lemma refLin_le {a b e K cap n : ℕ} (ha : a ≤ K) (hb : b ≤ K) (he : e ≤ K) :
    a * cap + b * n + e ≤ K * (cap + n + 1) := by
  have h1 := Nat.mul_le_mul_right cap ha
  have h2 := Nat.mul_le_mul_right n hb
  rw [show K * (cap + n + 1) = K * cap + K * n + K by ring]
  wr_omega

/-- The sizes of `k`: `ℓ = dynEllAut k = 9 (2k + 1) + 9 ≥ 18`, `B = ℓ + 1`, and the number
`P = c + ℓ + B + 8` of `refScrInner` is at least `45`, with `P² ≤ P ^ 6 / 1000` and
`P ^ 4 ≤ P ^ 6 / 1000`. -/
lemma refK_facts (k : ℕ) :
    18 ≤ dynEllAut k ∧ dynBagCap k = dynEllAut k + 1 ∧
      9 * (2 * k + 1) + 9 = dynEllAut k ∧ 8 ≤ leanSmallClosureC k ∧
      45 ≤ leanSmallClosureC k + dynEllAut k + dynBagCap k + 8 ∧
      1000 * ((leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) *
        (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) *
        (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) *
        (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8)) ≤
        (leanSmallClosureC k + dynEllAut k + dynBagCap k + 8) ^ 6 := by
  have h1 : 18 ≤ dynEllAut k := by unfold dynEllAut leanDynWidth; wr_omega
  have h2 : 8 ≤ leanSmallClosureC k := by
    unfold leanSmallClosureC
    have : 1 ≤ (leanDynWidth k + 2) ^ 4 := Nat.one_le_pow _ _ (by wr_omega)
    wr_omega
  have h3 : 9 * (2 * k + 1) + 9 = dynEllAut k := by unfold dynEllAut leanDynWidth; ring
  have hP : 45 ≤ leanSmallClosureC k + dynEllAut k + dynBagCap k + 8 := by
    unfold dynBagCap; wr_omega
  refine ⟨h1, rfl, h3, h2, hP, ?_⟩
  generalize leanSmallClosureC k + dynEllAut k + dynBagCap k + 8 = P at hP ⊢
  have hPP : 1000 ≤ P * P := by wr_nlinarith
  calc 1000 * (P * P * P * P) ≤ (P * P) * (P * P * P * P) := Nat.mul_le_mul_right _ hPP
    _ = P ^ 6 := by ring

/-- The number `P = c + ℓ + B + 8` of `refScrInner`. -/
def refP (k : ℕ) : ℕ :=
  leanSmallClosureC k + dynEllAut k + dynBagCap k + 8

/-- `P ^ 6` and the scratch of the two evaluators are parts of `refScrInner k`. -/
lemma refScrInner_ge (k : ℕ) :
    zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) *
        zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) +
      bkMaxStates (2 * k + 1) (leanSmallClosureC k + dynEllAut k) *
        bkStateWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
      zetaEvalScrWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
      zetaInsScrWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) +
      clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k) + witEvalScrWords (dynEllAut k) +
      refP k ^ 6 = refScrInner k := rfl

/-- The fixed zone is at most `P ^ 6 (cap + n + 1)` words. -/
lemma refFixedWords_le (k cap n : ℕ) :
    refFixedWords cap n (dynEllAut k + 1) ≤ refP k ^ 6 * (cap + n + 1) := by
  obtain ⟨-, hB, -, -, hP, hP4⟩ := refK_facts k
  have hBP : dynBagCap k ≤ refP k := by unfold refP; wr_omega
  unfold refP at hBP
  rw [← hB]
  unfold refFixedWords refZone1 refZone2 refZone3 refP
  generalize leanSmallClosureC k + dynEllAut k + dynBagCap k + 8 = P at hP hP4 hBP ⊢
  generalize dynBagCap k = B at hBP ⊢
  have e1 : B * B ≤ P * P := Nat.mul_le_mul hBP hBP
  have e2 : P ≤ P * P := Nat.le_mul_self P
  have e3 : P * P ≤ P * P * P * P := by wr_nlinarith
  rw [show cap + cap + cap + cap + n + cap * B + 22 + 2 + (3 * cap + 9 + 16 + cap + 3 + 2 * B) +
      (n + cap * (B * B) + 9 + cap + cap + 6 + cap + cap + 256 * (cap + 1) * (B * B + 1)) =
      (12 + B + B * B + 256 * (B * B + 1)) * cap + 2 * n + (67 + 2 * B + 256 * (B * B + 1)) by
    ring]
  exact refLin_le (by wr_omega) (by wr_omega) (by wr_omega)

/-- The tables of the closure DP and its scratch fit in `(cap + 1) I` words, with
`I = refScrInner k`. -/
lemma refZetaTabWords_le (k : ℕ) (h : DynHdr) :
    refZetaTabWords k h ≤ h.cap * refScrInner k + refScrInner k := by
  have hI := refScrInner_ge k
  obtain ⟨-, -, -, -, hP, hP4⟩ := refK_facts k
  have hme : 1 ≤ zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) := by
    unfold zetaMaxEntries
    exact Nat.mul_pos Nat.one_le_two_pow (bkMaxStates_pos _ _)
  have hell : 3 * (dynEllAut k + 1) + (dynEllAut k + 1) * (dynEllAut k + 1) ≤ refP k ^ 6 := by
    have hlP : dynEllAut k + 1 ≤ refP k := by unfold refP dynBagCap; wr_omega
    have e1 := Nat.mul_le_mul hlP hlP
    unfold refP at e1 hlP ⊢
    generalize leanSmallClosureC k + dynEllAut k + dynBagCap k + 8 = P at hP hP4 e1 hlP ⊢
    have e2 : P ≤ P * P := Nat.le_mul_self P
    have e3 : P * P ≤ P * P * P * P := by wr_nlinarith
    wr_omega
  unfold refZetaTabWords zetaCfgScrWords RefZetaCfgIn.cfg refZetaCfgIn
  dsimp only
  generalize zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) = E
    at hme hI ⊢
  generalize zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) = Z
    at hI ⊢
  generalize refScrInner k = I at hI ⊢
  have hZ : Z ≤ E * Z := Nat.le_mul_of_pos_left Z hme
  have hc : h.cap * (E * Z) ≤ h.cap * I := Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

/-- The scratch of the torso phase, in the number `nX` of vertices and `capRaw` of raw edges:
the coefficients are at most `8 (M + 1) ℓ²` with `ℓ = 9 w + 9`. -/
lemma refTorsoPhaseWords_le {M w nX capRaw ell : ℕ} (hw : 9 * w + 9 = ell) :
    refTorsoPhaseWords M w nX capRaw ≤ (M + 1) * (8 * (ell * ell)) * (capRaw + nX + 2) := by
  unfold refTorsoPhaseWords refTorsoScrWords refShallowWordsB refTorsoLookupWords refTorsoBud
  rw [hw]
  have hwl : w ≤ ell := by wr_omega
  have h9 : 9 ≤ ell := by wr_omega
  generalize hbud : M * (nX + 1) + M * (capRaw + 1) = bud
  have hbud' : bud = M * (capRaw + nX + 2) := by rw [← hbud]; ring
  rw [show (2 + 2 * capRaw) + (3 * capRaw + 3 * nX + 1) +
      (8 + (8 + (bud + 3 * bud * (3 * w + 3 + 4) + 8) + (12 * bud + 16)) +
        (2 * bud * (14 + 7 * (3 * w + 3)) + 6 * (3 * w + 3) + 32)) +
      (3 * (4 * bud) + nX + 4 * bud * (ell * ell)) =
      (5 * capRaw + 4 * nX + 93 + 18 * w) + bud * (51 * w + 116 + 4 * (ell * ell)) by ring]
  have hq : 51 * w + 116 + 4 * (ell * ell) ≤ 7 * (ell * ell) := by wr_nlinarith
  have hb : bud * (51 * w + 116 + 4 * (ell * ell)) ≤ M * (capRaw + nX + 2) * (7 * (ell * ell)) :=
    by rw [hbud']; exact Nat.mul_le_mul_left _ hq
  have hs : 5 * capRaw + 4 * nX + 93 + 18 * w ≤ 8 * (ell * ell) * (capRaw + nX + 2) := by
    wr_nlinarith
  have hR : (M + 1) * (8 * (ell * ell)) * (capRaw + nX + 2) =
      M * (capRaw + nX + 2) * (8 * (ell * ell)) + 8 * (ell * ell) * (capRaw + nX + 2) := by ring
  have hM : M * (capRaw + nX + 2) * (7 * (ell * ell)) ≤
      M * (capRaw + nX + 2) * (8 * (ell * ell)) := Nat.mul_le_mul_left _ (by wr_omega)
  wr_omega

/-- The torso phase of the front fits in `(M + 1) P ^ 6 (cap + n + 1)` words. -/
lemma refFrontTorsoMax_le (M k : ℕ) (h : DynHdr) (n : ℕ) :
    refFrontTorsoMax M k h n ≤ (M + 1) * refP k ^ 6 * (h.cap + n + 1) := by
  obtain ⟨-, -, hw, -, hP, hP4⟩ := refK_facts k
  have hT := refTorsoPhaseWords_le (M := M) (nX := n)
    (capRaw := 3 * h.cap * (refFrontMv k * refFrontMv k)) hw
  unfold refFrontTorsoMax
  refine le_trans hT ?_
  have hlP : dynEllAut k ≤ refP k := by unfold refP; wr_omega
  have hvP : refFrontMv k ≤ refP k := by
    unfold refFrontMv clMaxVerts refP dynBagCap; wr_omega
  unfold refP at hlP hvP ⊢
  generalize leanSmallClosureC k + dynEllAut k + dynBagCap k + 8 = P at hP hP4 hlP hvP ⊢
  generalize refFrontMv k = v at hvP ⊢
  generalize dynEllAut k = ell at hlP ⊢
  have e1 : ell * ell ≤ P * P := Nat.mul_le_mul hlP hlP
  have e2 : v * v ≤ P * P := Nat.mul_le_mul hvP hvP
  -- `3 cap v² + n + 2 ≤ 3 P² (cap + n + 1)`
  have h3 : 3 * h.cap * (v * v) + n + 2 ≤ 3 * (P * P) * (h.cap + n + 1) := by
    have hPP : 1 ≤ P * P := Nat.mul_pos (by wr_omega) (by wr_omega)
    have a1 : 3 * h.cap * (v * v) ≤ 3 * h.cap * (P * P) := Nat.mul_le_mul_left _ e2
    have a2 : n ≤ P * P * n := Nat.le_mul_of_pos_left n hPP
    have a3 : 3 * (P * P) * (h.cap + n + 1) = 3 * h.cap * (P * P) + 3 * (P * P * n) + 3 * (P * P) :=
      by ring
    wr_omega
  have h4 : 8 * (ell * ell) * (3 * (P * P)) ≤ P ^ 6 :=
    calc 8 * (ell * ell) * (3 * (P * P)) ≤ 8 * (P * P) * (3 * (P * P)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e1)
      _ = 24 * (P * P * P * P) := by ring
      _ ≤ P ^ 6 := le_trans (Nat.mul_le_mul_right _ (by norm_num)) hP4
  calc (M + 1) * (8 * (ell * ell)) * (3 * h.cap * (v * v) + n + 2)
      ≤ (M + 1) * (8 * (ell * ell)) * (3 * (P * P) * (h.cap + n + 1)) :=
        Nat.mul_le_mul_left _ h3
    _ = (M + 1) * (8 * (ell * ell) * (3 * (P * P))) * (h.cap + n + 1) := by ring
    _ ≤ (M + 1) * P ^ 6 * (h.cap + n + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)

/-- The small facts on `P = refP k` that the bounds below use: `P ^ 6` covers `2 ^ 20 P²`, and
`P` covers `c + ℓ + 1` and `B`. -/
lemma refP_facts (k : ℕ) :
    45 ≤ refP k ∧ 1048576 * (refP k * refP k) ≤ refP k ^ 6 ∧
      leanSmallClosureC k + dynEllAut k + 1 ≤ refP k ∧ dynBagCap k + 8 ≤ refP k ∧
      dynBagCap k = dynEllAut k + 1 ∧ refP k ^ 6 ≤ refScrInner k := by
  obtain ⟨-, hB, -, -, hP, hP4⟩ := refK_facts k
  have hI : refP k ^ 6 ≤ refScrInner k := by rw [← refScrInner_ge k]; wr_omega
  unfold refP at hI ⊢
  refine ⟨hP, ?_, by unfold dynBagCap; wr_omega, by wr_omega, hB, hI⟩
  generalize leanSmallClosureC k + dynEllAut k + dynBagCap k + 8 = P at hP hP4 ⊢
  have h2 : 45 * 45 ≤ P * P := Nat.mul_le_mul hP hP
  have h4 : 45 * 45 * (45 * 45) ≤ P * P * (P * P) := Nat.mul_le_mul h2 h2
  calc 1048576 * (P * P) ≤ (P * P * (P * P)) * (P * P) :=
        Nat.mul_le_mul_right _ (le_trans (by norm_num) h4)
    _ = P ^ 6 := by ring

/-- The closure phase needs at most `8 I (cap + n + 1)` words, for `I = refScrInner k`. -/
lemma refClosureWords_le (k : ℕ) (h : DynHdr) (n m kW : ℕ) (hm : m ≤ h.cap)
    (hkW : kW ≤ h.cap) :
    refClosureWords k h n m kW ≤ 8 * (refScrInner k * (h.cap + n + 1)) := by
  have hz := refZetaTabWords_le k h
  have hI := refScrInner_ge k
  have hS := dynScl_le_tab k
  obtain ⟨hP, hPP, hvP, hBP, hB, hPI⟩ := refP_facts k
  have hZ : 1 ≤ zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) := by
    unfold zetaEntryWords; wr_omega
  have hcP : leanSmallClosureC k ≤ refP k := by wr_omega
  have hlP : dynEllAut k + 1 ≤ refP k := by wr_omega
  have e1 := Nat.mul_le_mul hvP hvP
  have e2 := Nat.mul_le_mul hlP hlP
  have e3 : leanSmallClosureC k * m ≤ refP k * h.cap := Nat.mul_le_mul hcP hm
  have e4 : bkMaxNodes (leanSmallClosureC k + dynEllAut k) ≤ 9 * (refP k * refP k) := by
    unfold bkMaxNodes
    have : leanSmallClosureC k + dynEllAut k + 1 ≤ (leanSmallClosureC k + dynEllAut k + 1) *
        (leanSmallClosureC k + dynEllAut k + 1) := Nat.le_mul_self _
    rw [sq]
    wr_omega
  unfold refClosureWords
  dsimp only [RefZetaCfgIn.cfg, refZetaCfgIn]
  generalize zetaMaxEntries (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) = E
    at hI hS hz ⊢
  generalize zetaEntryWords (2 * k + 1) (leanSmallClosureC k + dynEllAut k) (dynEllAut k) = Z
    at hI hS hZ hz ⊢
  generalize refScrInner k = I at hI hz hPI ⊢
  generalize refP k = P at hP hPP hPI e1 e2 e3 e4 hcP
  have hEZ : E ≤ E * Z := Nat.le_mul_of_pos_right E hZ
  have hPI' : 1024 * (P * P) ≤ I := le_trans (by wr_omega) hPI
  have hP1 : P ≤ P * P := Nat.le_mul_self P
  have f1 : h.cap * dynScl k ≤ h.cap * I := Nat.mul_le_mul_left _ (by wr_omega)
  have f2 : h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) ≤ h.cap * I :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have f3 : P * h.cap ≤ h.cap * I := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by wr_omega)
  have f4 : n ≤ n * I := Nat.le_mul_of_pos_right n (by wr_omega)
  have f5 : h.cap ≤ h.cap * I := Nat.le_mul_of_pos_right _ (by wr_omega)
  have hR : I * (h.cap + n + 1) = h.cap * I + n * I + I := by ring
  rw [hR]
  wr_omega

/-- The variable zone of the front is at most `2 (M + 1) I (cap + n + 1)` words. -/
lemma refFrontVWords_le (M k : ℕ) (h : DynHdr) (n : ℕ) :
    refFrontVWords M k h n ≤ 2 * ((M + 1) * refScrInner k * (h.cap + n + 1)) := by
  have hz := refZetaTabWords_le k h
  have ht := refFrontTorsoMax_le M k h n
  obtain ⟨-, -, -, -, -, hPI⟩ := refP_facts k
  unfold refFrontVWords
  have f1 : (M + 1) * refP k ^ 6 * (h.cap + n + 1) ≤
      (M + 1) * refScrInner k * (h.cap + n + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPI)
  have f2 : h.cap * refScrInner k + refScrInner k ≤
      (M + 1) * refScrInner k * (h.cap + n + 1) := by
    have : refScrInner k * (h.cap + 1) ≤ refScrInner k * (h.cap + n + 1) :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have h1 : refScrInner k * (h.cap + n + 1) ≤ (M + 1) * refScrInner k * (h.cap + n + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
    have h2 : h.cap * refScrInner k + refScrInner k = refScrInner k * (h.cap + 1) := by ring
    wr_omega
  wr_omega

/-- The nodes of `D_X`: at most `2 · 2 ^ (ℓ + 1)` for each node of the shallow decomposition. -/
lemma refExpandCap_le (ms ell : ℕ) : refExpandCap ms ell ≤ 2 * 2 ^ (ell + 1) * ms := by
  unfold refExpandCap
  have h2 : 2 ≤ 2 ^ (ell + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (ell + 1) := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  have a1 : ms * (2 ^ (ell + 1) - 1) ≤ ms * 2 ^ (ell + 1) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have a2 : 2 * ms ≤ 2 ^ (ell + 1) * ms := Nat.mul_le_mul_right _ h2
  have a3 : 2 * 2 ^ (ell + 1) * ms = 2 ^ (ell + 1) * ms + ms * 2 ^ (ell + 1) := by ring
  wr_omega

/-- The expansion needs at most `2 ^ (B + 1) (M + 1) I (cap + n + 1)` words, when the shallow
decomposition has at most `14 M (n + 1)` nodes (`refMs_le`). -/
lemma refExpandSpace_le (M k n cap ms : ℕ) (hms : ms ≤ 14 * M * (n + 1)) :
    refExpandSpace ms (dynEllAut k) ≤
      2 ^ (dynBagCap k + 1) * ((M + 1) * refScrInner k * (cap + n + 1)) := by
  obtain ⟨hP, hPP, hvP, hBP, hB, hPI⟩ := refP_facts k
  have hE := refExpandCap_le ms (dynEllAut k)
  unfold refExpandSpace
  rw [show 2 ^ (dynBagCap k + 1) = 2 ^ (dynEllAut k + 1) * 2 by rw [hB, pow_succ]]
  generalize hT0 : 2 ^ (dynEllAut k + 1) = T at hE ⊢
  generalize refExpandCap ms (dynEllAut k) = E at hE ⊢
  have hlP : dynEllAut k + 4 ≤ refP k := by wr_omega
  generalize dynEllAut k = ell at hlP ⊢
  have hI : 28 * refP k + 16 ≤ 2 * refScrInner k := by
    have : refP k ≤ refP k * refP k := Nat.le_mul_self _
    wr_omega
  generalize refScrInner k = I at hI ⊢
  generalize refP k = P at hI hlP
  have hT : 1 ≤ T := by rw [← hT0]; exact Nat.one_le_two_pow
  have hmsY : ms ≤ 14 * ((M + 1) * (cap + n + 1)) := by
    have := Nat.mul_le_mul (show M ≤ M + 1 by wr_omega) (show n + 1 ≤ cap + n + 1 by wr_omega)
    rw [Nat.mul_assoc] at hms
    wr_omega
  have hY : 1 ≤ (M + 1) * (cap + n + 1) := Nat.mul_pos (by wr_omega) (by wr_omega)
  have hR : T * 2 * ((M + 1) * I * (cap + n + 1)) = 2 * (I * (T * ((M + 1) * (cap + n + 1)))) :=
    by ring
  rw [hR]
  generalize (M + 1) * (cap + n + 1) = Y at hmsY hY ⊢
  have k1 : P * (2 * T * ms) ≤ 28 * (P * (T * Y)) :=
    calc P * (2 * T * ms) ≤ P * (2 * T * (14 * Y)) := Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hmsY)
      _ = 28 * (P * (T * Y)) := by ring
  have k2 : Y ≤ T * Y := Nat.le_mul_of_pos_left Y hT
  have k3 : T ≤ T * Y := Nat.le_mul_of_pos_right T hY
  have k4 : 28 * (P * (T * Y)) + 16 * (T * Y) ≤ 2 * (I * (T * Y)) :=
    calc 28 * (P * (T * Y)) + 16 * (T * Y) = (28 * P + 16) * (T * Y) := by ring
      _ ≤ (2 * I) * (T * Y) := Nat.mul_le_mul_right _ hI
      _ = 2 * (I * (T * Y)) := by ring
  have k5 : (ell + 4) * E ≤ P * (2 * T * ms) := Nat.mul_le_mul hlP hE
  have k6 : (ell + 4) * E = 4 * E + E * ell := by ring
  wr_omega

/-- The rebuild after the graft needs at most `2 I (cap + n + 1)` words. -/
lemma refBackScrNeed_le (k n cap : ℕ) :
    refBackScrNeed k n cap ≤ 2 * (refScrInner k * (cap + n + 1)) := by
  have hI := refScrInner_ge k
  obtain ⟨hP, hPP, hvP, -, -, -⟩ := refP_facts k
  have hcP : 2 * leanSmallClosureC k + 4 ≤ refP k ^ 6 := by
    have : refP k ≤ refP k * refP k := Nat.le_mul_self _
    wr_omega
  have hlP : 3 * (dynEllAut k + 1) + 128 ≤ refP k ^ 6 := by
    have : refP k ≤ refP k * refP k := Nat.le_mul_self _
    wr_omega
  unfold refBackScrNeed
  generalize refScrInner k = I at hI ⊢
  generalize refP k ^ 6 = Q at hI hcP hlP
  have f1 : (2 * leanSmallClosureC k + 4) * (cap + 1) ≤ I * (cap + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have f2 : n ≤ I * n := Nat.le_mul_of_pos_left n (by wr_omega)
  have e1 : 2 * leanSmallClosureC k * (cap + 1) + 4 * cap ≤
      (2 * leanSmallClosureC k + 4) * (cap + 1) := by
    rw [show (2 * leanSmallClosureC k + 4) * (cap + 1) =
      2 * leanSmallClosureC k * (cap + 1) + 4 * cap + 4 by ring]
    wr_omega
  have f3 : I ≤ I * (cap + 1) := Nat.le_mul_of_pos_right I (by wr_omega)
  have e2 : I * (cap + n + 1) = I * (cap + 1) + I * n := by ring
  wr_omega

/-- The rows of the states and of the edge sets, and the matrix of the closure, fit in
`2 I (cap + n + 1)` words. -/
lemma refRowWords_le (k cap n : ℕ) :
    cap * dynScl k + cap * (dynBagCap k * dynBagCap k) +
        clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
          clMaxVerts (leanSmallClosureC k) (dynEllAut k) ≤
      2 * (refScrInner k * (cap + n + 1)) := by
  have hI := refScrInner_ge k
  have hS := dynScl_le_tab k
  obtain ⟨hP, hPP, hvP, hBP, -, hPI⟩ := refP_facts k
  have e1 := Nat.mul_le_mul hvP hvP
  have e2 := Nat.mul_le_mul (show dynBagCap k ≤ refP k by wr_omega)
    (show dynBagCap k ≤ refP k by wr_omega)
  have hSI : dynScl k ≤ refScrInner k := by wr_omega
  have hBI : dynBagCap k * dynBagCap k ≤ refScrInner k := by wr_omega
  have hMI : clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
      clMaxVerts (leanSmallClosureC k) (dynEllAut k) ≤ refScrInner k := by
    unfold clMaxVerts; wr_omega
  have f1 : cap * dynScl k ≤ cap * refScrInner k := Nat.mul_le_mul_left _ hSI
  have f2 : cap * (dynBagCap k * dynBagCap k) ≤ cap * refScrInner k := Nat.mul_le_mul_left _ hBI
  have f3 : refScrInner k * (cap + n + 1) = cap * refScrInner k + n * refScrInner k +
      refScrInner k := by ring
  wr_omega

/-- The word size that the graft needs, past its scratch, with `|W|, |EV| ≤ cap` and the nodes of
`D_X` at most `refExpandCap ms ℓ`: at most `I (cap + n + 1) + 2 ^ (B + 1) (M + 1) I (cap + n + 1)`
words. -/
lemma refGraftTerm_le (M k n cap ms : ℕ) (hms : ms ≤ 14 * M * (n + 1)) :
    320 * (2 * cap + n + refExpandCap ms (dynEllAut k) + 1) * (dynBagCap k * dynBagCap k + 1) ≤
      refScrInner k * (cap + n + 1) +
        2 ^ (dynBagCap k + 1) * ((M + 1) * refScrInner k * (cap + n + 1)) := by
  obtain ⟨hP, hPP, hvP, hBP, hB, hPI⟩ := refP_facts k
  have hE := refExpandCap_le ms (dynEllAut k)
  have e2 := Nat.mul_le_mul (show dynBagCap k ≤ refP k by wr_omega)
    (show dynBagCap k ≤ refP k by wr_omega)
  have e3 : refP k ≤ refP k * refP k := Nat.le_mul_self _
  have hG : 14 * (320 * (dynBagCap k * dynBagCap k + 1)) ≤ refScrInner k := by wr_omega
  have hmsY : ms ≤ 14 * ((M + 1) * (cap + n + 1)) := by
    have := Nat.mul_le_mul (show M ≤ M + 1 by wr_omega) (show n + 1 ≤ cap + n + 1 by wr_omega)
    rw [Nat.mul_assoc] at hms
    wr_omega
  rw [show 2 ^ (dynBagCap k + 1) = 2 * 2 ^ (dynEllAut k + 1) by rw [hB, pow_succ, Nat.mul_comm]]
  generalize 2 ^ (dynEllAut k + 1) = T at hE ⊢
  generalize refExpandCap ms (dynEllAut k) = E at hE ⊢
  generalize dynBagCap k * dynBagCap k + 1 = Bq at hG ⊢
  generalize refScrInner k = I at hG ⊢
  have a1 : 320 * Bq * (2 * cap + n + 1) ≤ I * (cap + n + 1) :=
    calc 320 * Bq * (2 * cap + n + 1) ≤ 320 * Bq * (2 * (cap + n + 1)) :=
          Nat.mul_le_mul_left _ (by wr_omega)
      _ = (2 * (320 * Bq)) * (cap + n + 1) := by ring
      _ ≤ I * (cap + n + 1) := Nat.mul_le_mul_right _ (by wr_omega)
  have a2 : 320 * Bq * E ≤ 2 * T * ((M + 1) * I * (cap + n + 1)) :=
    calc 320 * Bq * E ≤ 320 * Bq * (2 * T * (14 * ((M + 1) * (cap + n + 1)))) :=
          Nat.mul_le_mul_left _ (le_trans hE (Nat.mul_le_mul_left _ hmsY))
      _ = (14 * (320 * Bq)) * (2 * T * ((M + 1) * (cap + n + 1))) := by ring
      _ ≤ I * (2 * T * ((M + 1) * (cap + n + 1))) := Nat.mul_le_mul_right _ hG
      _ = 2 * T * ((M + 1) * I * (cap + n + 1)) := by ring
  calc 320 * (2 * cap + n + E + 1) * Bq = 320 * Bq * (2 * cap + n + 1) + 320 * Bq * E := by ring
    _ ≤ _ := Nat.add_le_add a1 a2

/-- The words that `refRefine` needs after the zero prefix, for the header `h`, `n` vertices,
`m` nodes, `kW = |W|` and a shallow decomposition of `ms` nodes: the fixed zone, the word bound
of the front, the variable zone (the front, then the expansion and the rebuild), the word bounds
of the middle and of the graft, and `1024` more words. -/
def refRefineNeed (M k : ℕ) (h : DynHdr) (n m kW ms : ℕ) : ℕ :=
  refFixedWords h.cap n (dynEllAut k + 1) + refClosureWords k h n m kW +
    2 * refFrontVWords M k h n + 2 * (h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1))) +
    refExpandSpace ms (dynEllAut k) + refBackScrNeed k n h.cap +
    (h.cap * dynScl k + h.cap * (dynBagCap k * dynBagCap k) +
      clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
        clMaxVerts (leanSmallClosureC k) (dynEllAut k)) +
    320 * (2 * h.cap + n + refExpandCap ms (dynEllAut k) + 1) *
      (dynBagCap k * dynBagCap k + 1) + 1024

/-- **The scratch of `refRefine` covers what its stages need.** Each part of `refRefineNeed` is at
most a small multiple of `U = (M + 1) I (cap + n + 1)` or of `V = 2 ^ (B + 1) U`, and the scratch
has `8 V` words. -/
theorem refRefineNeed_le {M k n m kW ms : ℕ} {h : DynHdr} (hcap : h.cap = dynCap M k n)
    (hm : m ≤ h.cap) (hkW : kW ≤ h.cap) (hms : ms ≤ 14 * M * (n + 1)) :
    refRefineNeed M k h n m kW ms ≤ refRefineScrWords M k n := by
  obtain ⟨hP, hPP, -, hBP, -, hPI⟩ := refP_facts k
  have hQ : 2 * (h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1))) + 1024 ≤
      3 * (refScrInner k * (h.cap + n + 1)) := by
    have e1 := Nat.mul_le_mul (show dynEllAut k + 1 ≤ refP k by unfold dynBagCap at hBP; wr_omega)
      (show dynEllAut k + 1 ≤ refP k by unfold dynBagCap at hBP; wr_omega)
    have f1 : h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1)) ≤ h.cap * refScrInner k :=
      Nat.mul_le_mul_left _ (by wr_omega)
    have f2 : refScrInner k * (h.cap + n + 1) = h.cap * refScrInner k + n * refScrInner k +
        refScrInner k := by ring
    have e3 : refP k ≤ refP k * refP k := Nat.le_mul_self _
    clear hBP
    wr_omega
  have hFI : refP k ^ 6 * (h.cap + n + 1) ≤ refScrInner k * (h.cap + n + 1) :=
    Nat.mul_le_mul_right _ hPI
  have hIU : refScrInner k * (h.cap + n + 1) ≤ (M + 1) * refScrInner k * (h.cap + n + 1) := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by wr_omega)
  have h4 : 4 ≤ 2 ^ (dynBagCap k + 1) :=
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (dynBagCap k + 1) := Nat.pow_le_pow_right (by norm_num) (by unfold dynBagCap; wr_omega)
  have hUV : 4 * ((M + 1) * refScrInner k * (h.cap + n + 1)) ≤
      2 ^ (dynBagCap k + 1) * ((M + 1) * refScrInner k * (h.cap + n + 1)) :=
    Nat.mul_le_mul_right _ h4
  have hS : refRefineScrWords M k n =
      8 * (2 ^ (dynBagCap k + 1) * ((M + 1) * refScrInner k * (h.cap + n + 1))) := by
    unfold refRefineScrWords
    rw [refRefineScrFactor_eq, ← hcap]
    ring
  have hF := refFixedWords_le k h.cap n
  have hC := refClosureWords_le k h n m kW hm hkW
  have hV := refFrontVWords_le M k h n
  have hE := refExpandSpace_le M k n h.cap ms hms
  have hBk := refBackScrNeed_le k n h.cap
  have hR := refRowWords_le k h.cap n
  have hG := refGraftTerm_le M k n h.cap ms hms
  rw [hS]
  unfold refRefineNeed
  clear hP hPP hBP hPI h4 hS hcap hm hkW hms
  generalize 2 ^ (dynBagCap k + 1) * ((M + 1) * refScrInner k * (h.cap + n + 1)) = V
    at hE hG hUV ⊢
  generalize (M + 1) * refScrInner k * (h.cap + n + 1) = U at hV hIU hUV
  generalize refScrInner k * (h.cap + n + 1) = IX at hFI hQ hC hBk hR hG hIU
  generalize refFixedWords h.cap n (dynEllAut k + 1) = x1 at hF ⊢
  generalize refClosureWords k h n m kW = x2 at hC ⊢
  generalize refFrontVWords M k h n = x3 at hV ⊢
  generalize refExpandSpace ms (dynEllAut k) = x4 at hE ⊢
  generalize refBackScrNeed k n h.cap = x5 at hBk ⊢
  generalize 320 * (2 * h.cap + n + refExpandCap ms (dynEllAut k) + 1) *
    (dynBagCap k * dynBagCap k + 1) = x6 at hG ⊢
  generalize h.cap * dynScl k + h.cap * (dynBagCap k * dynBagCap k) +
    clMaxVerts (leanSmallClosureC k) (dynEllAut k) *
      clMaxVerts (leanSmallClosureC k) (dynEllAut k) = x7 at hR ⊢
  generalize 2 * (h.cap * ((dynEllAut k + 1) * (dynEllAut k + 1))) = x8 at hQ ⊢
  generalize refP k ^ 6 * (h.cap + n + 1) = x9 at hF hFI
  wr_omega

end RefLayout

end MinorDecomp.Dyn
