module

public import MinorDecomp.Drivers.DecomposeMain
public import MinorDecomp.Drivers.SmallDecompMinorSearch
import Mathlib.Computability.Primrec.List
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Small-input driver `decomposeSmall` for Theorem 2.1

When `decomposeMain` (`DecomposeMain.lean`) returns `0` because the runtime threshold tests fail,
the top-level procedure `decomposeTop` (`DecomposeTop.lean`) delegates directly to
`decomposeSmall`. This procedure calls `smallMinorFallback` (`SmallDecompMinorSearch.lean`) on
`H.encode ++ G.encode` at address `0` using scratch memory starting at `len`, copies the resulting
tagged answer to address `0` with `WordRAM.Std.copy`, and returns its word length.

Because `smallMinorFallback` reaches only bounded exhaustive search and trivial-decomposition
procedures (no recursive procedures), this separates the small-input fallback cleanly from the
recursive above-threshold pipeline.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Leftward copy specification for `WordRAM.Std.copy` -/

/-- Leftward (possibly overlapping) copy of `n` words from `src` to address `0` inside an owned
list `zs` at address `0` with `src + n ≤ zs.length`. -/
def copyLeftSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (zs, src, n) args =>
    ⌜args = [src, 0, n] ∧ src + n ≤ zs.length ∧ 1 < 2 ^ w⌝ *
    Assn.list 0 zs
  post := fun (zs, src, n) args v =>
    ⌜args = [src, 0, n] ∧ v = 0⌝ *
    Assn.list 0 ((zs.drop src).take n) * Assn.list n (zs.drop n)

/-- `WordRAM.Std.copy` copies `n` words leftwards from `src` to `0` even when `[0, n)` and
`[src, src + n)` overlap. -/
theorem copyLeft_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some WordRAM.Std.copy) :
    Meets w p f ((copyLeftSpec w).withCost fun (_, _, n) _ => 17 * n + 10) := by
  sep_enter ⟨zs, src, n⟩ with hle hw
  let xs := (zs.drop src).take n
  have hxs_len : xs.length = n := by
    simp only [xs, List.length_take, List.length_drop]; wr_omega
  sep_for fun i =>
    ⟨[src, 0, n, i], i ≤ n, 8 * (n - i) + 2,
      [Assn.list 0 (xs.take i ++ zs.drop i)]⟩
  · have hL_len : (xs.take i ++ zs.drop i).length = zs.length := by
      simp only [List.length_append, List.length_take, List.length_drop, hxs_len]
      wr_omega
    have hsrc_lt : src + i < (xs.take i ++ zs.drop i).length := by wr_omega
    have hi_lt : i < (xs.take i ++ zs.drop i).length := by wr_omega
    have hget : (xs.take i ++ zs.drop i)[src + i]'hsrc_lt = xs[i]'(by rw [hxs_len]; wr_omega) := by
      rw [List.getElem_append_right (by simp only [List.length_take, hxs_len]; wr_omega)]
      simp only [List.length_take, hxs_len, Nat.min_eq_left (Nat.le_of_lt hhi), Nat.add_sub_cancel]
      rw [List.getElem_drop]
      simp only [xs, List.getElem_take, List.getElem_drop]
      congr 1; wr_omega
    sep_run
    rw [hget]
    exact set_take_append_drop (by rw [hxs_len]; exact hhi) (by wr_omega) rfl
  · have hdone : xs.take n ++ zs.drop n = xs ++ zs.drop n := by
      rw [List.take_of_length_le (by rw [hxs_len])]
    rw [hdone]
    sep_apply Assn.list_append 0 xs (zs.drop n)
    rw [Nat.zero_add, hxs_len]
    sep_run

/-! ## The small-input fallback procedure `decomposeSmall` -/

/-- Small-input driver calling `smallMinorFallback` directly on `H.encode ++ G.encode` at address
`0` with scratch starting at `len`, copying its tagged answer to address `0`, and returning the
answer's word length. -/
wram_def decomposeSmall (fallbackP copyP : ℕ) (len) {
  hm := mem[1]
  v := fallbackP(0, 2 + hm + hm, len)
  outPtr := mem[len]
  outLen := mem[len + 1]
  tmp := copyP(outPtr, 0, outLen)
  return outLen
}

/-- Step budget for `decomposeSmall` on `(H, G)`. -/
def decomposeSmallTime (hs gs : ℕ) : ℕ :=
  smallMinorFallbackTime hs gs + 17 * smallMinorFallbackSpace hs gs + 100

/-- Specification of `decomposeSmall`: given `H.encode ++ G.encode` at address `0` and the
remaining memory `[len, 2 ^ w)` as an arbitrary `Assn.block`, computes an `H`-minor model or the
trivial one-bag decomposition (valid whenever `G.n ≤ β`), copies it to address `0`, and returns its
word length. -/
def decomposeSmallSpec (w : ℕ) : Spec (Graph × Graph × ℕ) where
  pre := fun (H, G, β) args =>
    let inp := H.encode ++ G.encode
    ⌜args = [inp.length] ∧ H.IsSimple ∧ G.IsSimple ∧ G.n ≤ β ∧ 6 < 2 ^ w ∧
      inp.length + smallMinorFallbackSpace H.size G.size + 1 < 2 ^ w⌝ *
    $ (decomposeSmallTime H.size G.size : ℤ) *
    (Assn.list 0 inp * Assn.block inp.length (2 ^ w - inp.length))
  post := fun (H, G, β) _ v =>
    ⨆ out : List ℕ,
      ⌜v = out.length ∧ out.length ≤ smallMinorFallbackSpace H.size G.size ∧
        IsDecompositionAnswer H G β out⌝ *
      Assn.list 0 out

/-- Verification of `decomposeSmall`. -/
theorem decomposeSmall_meets {w : ℕ} {p : Program} {f fallbackP copyP : ℕ}
    (hp : p.procs[f]? = some (decomposeSmall fallbackP copyP))
    (hfb : Meets w p fallbackP (smallMinorFallbackSpec w))
    (hcopy : Meets w p copyP ((copyLeftSpec w).withCost fun (_, _, n) _ => 17 * n + 10)) :
    Meets w p f (decomposeSmallSpec w) := by
  sep_enter ⟨H, G, β⟩ with hH hG hβ hw6 hspFit
  let inp := H.encode ++ G.encode
  let sp := smallMinorFallbackSpace H.size G.size
  have hHenc : H.encode.length = 2 + H.m + H.m := by rw [graph_encode_length]; wr_omega
  have hinp_len : inp.length = H.encode.length + G.encode.length := List.length_append
  have hHlen_ge2 : 2 ≤ H.encode.length := by wr_omega
  have hH1 : H.encode[1]'(by wr_omega) = H.m := rfl
  -- Split `Assn.list 0 inp` into `H.encode` and `G.encode`, and split off `sp` words of scratch.
  sep_apply Assn.list_append 0 H.encode G.encode
  rw [Nat.zero_add]
  have hblk_split : 2 ^ w - inp.length = sp + (2 ^ w - inp.length - sp) := by
    dsimp only [inp, sp] at hspFit ⊢; wr_omega
  sep_apply (congrArg (Assn.block inp.length) hblk_split)
  sep_apply Assn.block_add inp.length sp (2 ^ w - inp.length - sp)
  -- Read `hm := mem[1]`.
  sep_step
  rw [hH1] at hhm
  subst hhm
  -- Call `fallbackP(0, 2 + H.m + H.m, inp.length)`.
  have hHptr_fit : 0 + H.encode.length < 2 ^ w := by rw [List.length_append] at hspFit; wr_omega
  have hGptr_fit : H.encode.length + G.encode.length < 2 ^ w := by rw [List.length_append] at hspFit; wr_omega
  have h2hm_eq : 2 + H.m + H.m = H.encode.length := hHenc.symm
  have h2hm_fit : 2 + H.m + H.m < 2 ^ w := by wr_omega
  sep_step from (H, G, β) with hp_lo hv_eq hv_le hans
  -- Read `outPtr := mem[len]` and `outLen := mem[len + 1]`.
  sep_step
  sep_step
  -- Assemble `[0, p + out.length)` into a single `Assn.list 0 zs` for `copyLeft_meets`.
  sep_apply (Assn.list_append 0 H.encode G.encode).symm
  sep_apply (show Assn.block (inp.length + 2) (p_1 - (inp.length + 2)) =
      ⨆ mid : List ℕ, ⌜mid.length = p_1 - (inp.length + 2)⌝ *
        Assn.list (inp.length + 2) mid from rfl)
  have hmid_len : mid.length = p_1 - (inp.length + 2) := by assumption
  let zs : List ℕ := inp ++ [p_1, out.length] ++ mid ++ out
  have hpre_len : (inp ++ [p_1, out.length] ++ mid).length = p_1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hmid_len]
    dsimp only [inp] at hp_lo ⊢; wr_omega
  have hzs_len : zs.length = p_1 + out.length := by
    simp only [zs, List.length_append, hpre_len]
  have hzs_assn : Assn.list 0 inp * (inp.length ↦ p_1) * (inp.length + 1 ↦ out.length) *
      Assn.list (inp.length + 2) mid * Assn.list p_1 out = Assn.list 0 zs := by
    symm
    dsimp only [zs]
    rw [Assn.list_append 0 (inp ++ [p_1, out.length] ++ mid) out, Nat.zero_add, hpre_len]
    rw [Assn.list_append 0 (inp ++ [p_1, out.length]) mid, Nat.zero_add]
    rw [Assn.list_append 0 inp [p_1, out.length], Nat.zero_add]
    simp only [Assn.list_cons, List.length_append, List.length_cons, List.length_nil]
    rw [show inp.length + (0 + 1 + 1) = inp.length + 2 by wr_omega]
    ac_rfl
  sep_apply hzs_assn
  -- Call `copyP(p_1, 0, out.length)` via `copyLeft_meets`.
  have hcopy_le : p_1 + out.length ≤ zs.length := by wr_omega
  have hout_le_sp : out.length ≤ sp := by dsimp only [inp, sp] at hp_lo hv_eq hv_le ⊢; wr_omega
  have hzs_drop : (zs.drop p_1).take out.length = out := by
    dsimp only [zs]
    rw [List.drop_append, List.drop_of_length_le hpre_len.le, List.nil_append, hpre_len,
      Nat.sub_self, List.drop_zero, List.take_of_length_le le_rfl]
  sep_step from (zs, p_1, out.length)
  rw [hzs_drop]
  -- Return `out.length` and discharge credits and leftover atoms.
  sep_run
  refine ((Assn.noDebt_credits ?_).mul ?_).le_gc
  · have htime : smallMinorFallbackTime H.size G.size + (17 * out.length + 10) + 60 ≤
        decomposeSmallTime H.size G.size := by
      unfold decomposeSmallTime
      dsimp only [sp] at hout_le_sp
      wr_omega
    have hcast := Int.ofNat_le.mpr htime
    push_cast at hcast ⊢
    wr_omega
  · exact (Assn.noDebt_block _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_list _ _))

/-! ## Computability and linear output bound for `decomposeSmall` -/

/-- `smallMinorFallbackSpace H.size G.size` satisfies the linear output-length bound
`(2 * H.size + 15) * (G.size + 1)`. -/
theorem smallMinorFallbackSpace_le_linear (hs gs : ℕ) :
    smallMinorFallbackSpace hs gs ≤ (2 * hs + 15) * (gs + 1) := by
  unfold smallMinorFallbackSpace hasMinorSearchSpace
  have h1 : 2 * hs + 5 * gs + 15 ≤ (2 * hs + 15) * (gs + 1) := by
    have : (2 * hs + 15) * (gs + 1) = 2 * hs * gs + 2 * hs + 15 * gs + 15 := by ring
    wr_omega
  wr_omega

private theorem computable₂_checkMinorCandCost_dec :
    Computable₂ (fun hs gs => checkMinorCandCost hs gs) := by
  unfold checkMinorCandCost checkTaggedMinorCost parseMinorBranchesCost
    checkMinorConnectivityCost minorWordBound
  have h1 : Computable₂ (fun (hs _ : ℕ) => hs) := Computable.fst
  have h2 : Computable₂ (fun (_ gs : ℕ) => gs) := Computable.snd
  have hconst : ∀ c : ℕ, Computable₂ (fun (_ _ : ℕ) => c) := fun c => Computable.const c
  have hadd : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b + g a b) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b * g a b) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hlim : Computable₂ (fun hs gs => 2 * (hs + gs) + 3) :=
    hadd (hmul (hconst 2) (hadd h1 h2)) (hconst 3)
  have h14g20 : Computable₂ (fun hs gs => 14 * gs + 20) :=
    hadd (hmul (hconst 14) h2) (hconst 20)
  have hparse : Computable₂ (fun hs gs => 80 * (hs + (2 * (hs + gs) + 3)) + 180) :=
    hadd (hmul (hconst 80) (hadd h1 hlim)) (hconst 180)
  have hconn : Computable₂ (fun hs gs =>
      (hs + 1) * (14 * gs + 180) + (110 * gs + 220) * gs + 200) :=
    hadd (hadd
      (hmul (hadd h1 (hconst 1)) (hadd (hmul (hconst 14) h2) (hconst 180)))
      (hmul (hadd (hmul (hconst 110) h2) (hconst 220)) h2))
      (hconst 200)
  have hedge : Computable₂ (fun hs gs => 150 * hs + 80) :=
    hadd (hmul (hconst 150) h1) (hconst 80)
  exact hadd (hadd (hadd (hadd (hadd h14g20 hparse) hconn) hedge) (hconst 120)) (hconst 120)

private theorem computable₂_hasMinorSearchTime_dec :
    Computable₂ (fun hs gs => hasMinorSearchTime hs gs) := by
  unfold hasMinorSearchTime scanFirstAnswerCost scanDepthRoundCost minorWordBound minorDigitBase
  have h1 : Computable₂ (fun (hs _ : ℕ) => hs) := Computable.fst
  have h2 : Computable₂ (fun (_ gs : ℕ) => gs) := Computable.snd
  have hconst : ∀ c : ℕ, Computable₂ (fun (_ _ : ℕ) => c) := fun c => Computable.const c
  have hadd : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b + g a b) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b * g a b) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hpow : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b ^ g a b) :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hlim : Computable₂ (fun hs gs => 2 * (hs + gs) + 3) :=
    hadd (hmul (hconst 2) (hadd h1 h2)) (hconst 3)
  have hbase : Computable₂ (fun hs gs => hs + gs + 2) :=
    hadd (hadd h1 h2) (hconst 2)
  have hstep : Computable₂ (fun hs gs =>
      checkMinorCandCost hs gs + 70 * (2 * (hs + gs) + 3) + 160) :=
    hadd (hadd computable₂_checkMinorCandCost_dec (hmul (hconst 70) hlim)) (hconst 160)
  have hround : Computable₂ (fun hs gs =>
      (checkMinorCandCost hs gs + 70 * (2 * (hs + gs) + 3) + 160) *
        (hs + gs + 2) ^ (2 * (hs + gs) + 3) +
        14 * (2 * (hs + gs) + 3) + 200) :=
    hadd (hadd (hmul hstep (hpow hbase hlim)) (hmul (hconst 14) hlim)) (hconst 200)
  have hfirst : Computable₂ (fun hs gs =>
      (((checkMinorCandCost hs gs + 70 * (2 * (hs + gs) + 3) + 160) *
        (hs + gs + 2) ^ (2 * (hs + gs) + 3) +
        14 * (2 * (hs + gs) + 3) + 200) + 15) *
        ((2 * (hs + gs) + 3) + 1) + 60) :=
    hadd (hmul (hadd hround (hconst 15)) (hadd hlim (hconst 1))) (hconst 60)
  exact hadd hfirst (hconst 250)

theorem computable₂_decomposeSmallTime : Computable₂ decomposeSmallTime := by
  unfold decomposeSmallTime smallMinorFallbackTime smallMinorFallbackSpace hasMinorSearchSpace
  have h1 : Computable₂ (fun (hs _ : ℕ) => hs) := Computable.fst
  have h2 : Computable₂ (fun (_ gs : ℕ) => gs) := Computable.snd
  have hconst : ∀ c : ℕ, Computable₂ (fun (_ _ : ℕ) => c) := fun c => Computable.const c
  have hadd : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b + g a b) :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ → ℕ}, Computable₂ f → Computable₂ g →
      Computable₂ (fun a b => f a b * g a b) :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hfb : Computable₂ (fun hs gs => hasMinorSearchTime hs gs + 25 * gs + 200) :=
    hadd (hadd computable₂_hasMinorSearchTime_dec (hmul (hconst 25) h2)) (hconst 200)
  have hsp : Computable₂ (fun hs gs => 2 + (2 * hs + 4 * gs + 7) + gs + 6) :=
    hadd (hadd (hadd (hconst 2) (hadd (hadd (hmul (hconst 2) h1) (hmul (hconst 4) h2)) (hconst 7))) h2) (hconst 6)
  exact hadd (hadd hfb (hmul (hconst 17) hsp)) (hconst 100)

/-- Computable target-only upper bound on `decomposeSmallTime H.size G.size` for all graphs `G`
below the threshold `θ H.encode`. -/
def smallFallbackTimeCap (θ : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  maxPrefix (fun t n => decomposeSmallTime (encodedTargetSize t) n) target (θ target)

theorem computable_smallFallbackTimeCap {θ : List ℕ → ℕ} (hθ : Computable θ) :
    Computable (smallFallbackTimeCap θ) := by
  unfold smallFallbackTimeCap
  have hcost : Computable₂ (fun (t : List ℕ) (n : ℕ) => decomposeSmallTime (encodedTargetSize t) n) :=
    computable₂_decomposeSmallTime.comp (computable_encodedTargetSize.comp Computable.fst) Computable.snd
  exact (computable₂_maxPrefix hcost).comp Computable.id hθ

theorem decomposeSmallTime_le_cap {θ : List ℕ → ℕ} {H G : Graph} (hG : G.size < θ H.encode) :
    decomposeSmallTime H.size G.size ≤ smallFallbackTimeCap θ H.encode := by
  unfold smallFallbackTimeCap
  rw [← encodedTargetSize_encode H]
  exact le_maxPrefix (f := fun t n => decomposeSmallTime (encodedTargetSize t) n) hG

end MinorDecomp
