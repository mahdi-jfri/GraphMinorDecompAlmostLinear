module

public import MinorDecomp.Drivers.Contracts
public import WordRAM.Sep.CostSpec
import MinorDecomp.Drivers.SmallSocietyModule
import WordRAM.Sep.Tactic
import WordRAM.Sep.Entry
import WordRAM.Std.ListFacts
import WordRAM.Syntax

/-!
# The driver `Society` and Theorem 2.2 from module contracts

This file implements the single deterministic driver `Society(G, Ω, q)` of Algorithm 3 (Section 8)
and the proof of Theorem 2.2 (Section 12), reading `q :: S.encode` at run time on words of
`wordSize c` bits for one fixed constant `c` independent of `q`, linking the two module contracts:
* `CrookedPathsContract` (Lemma 12.1), and
* `CylinderContract` (Lemma 8.1),

together with the exhaustive-search fallback `SmallSocietyContract` derived from them via
`smallSocietyContract_of_contracts`.

> **Algorithm 3 (Society decomposition and cylinder construction).**
> **Input:** a society `(G, Ω)` and an integer `q` of at least four.
> 1. Apply Lemma 12.1. Return a crooked transaction of order `q` if one is found.
> 2. Otherwise set `u = 2q - 2`, the order whose exclusion is certified by Lemma 12.1, also for
>    paths with internal vertices in `Ω`, and call `Cylinder(G, Ω, u)`.

> **Proof of Theorem 2.2.** Search for paths in the original society before constructing a cylinder.
> Set `u = 2q - 2`, the exclusion order in Lemma 12.1. That lemma returns the requested paths or
> certifies the exclusion at `u`. On a negative outcome apply Lemma 8.1. Its depth bound is
> `18(2q - 2) + 4 = 36q - 32`, by distributing the factor eighteen and combining the constant terms.
> Both calls take deterministic almost-linear time with parameter `q`.

On inputs below the threshold of `CrookedPaths` or `Cylinder` (detected at run time via their
capped-evaluation `fitsEntry` testers), the driver
dispatches to `SmallSociety`, which runs in fixed polynomial space and computable time bounded by
a computable function of `q` alone on the finitely many sizes below the threshold.

Main results:
* `copyUp`: copies `n` words from `src` down to `dst` (`dst ≤ src`, allowing overlap).
* `societyMain`, `societyMod`, `societyMods`, `societyProg`: the single deterministic linked
  word-RAM program `Society(G, Ω, q)` for all `q ≥ 4`.
* `theorem_2_2_of_contracts`: `CrookedPathsContract → CylinderContract → SocietyStatement`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Filter Topology

/-! ## Copying a list down to a lower address (allowing overlap) -/

/-- Copy `n` words from `src` down to `dst`, safe whenever `dst ≤ src` (the ranges may overlap). -/
wram_def copyUp (src, dst, n) {
  for i in 0 .. n {
    mem[dst + i] := mem[src + i]
  }
  return 0
}

/-- Specification of `copyUp` on a contiguous list `pref ++ xs` at `d`: copies `xs` (at
`d + pref.length`) down to `d`. -/
def copyUpSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (pref, xs) args => ⨆ d : ℕ,
    ⌜args = [d + pref.length, d, xs.length] ∧ 1 < 2 ^ w⌝ *
    Assn.list d (pref ++ xs)
  post := fun (pref, xs) args v => ⨆ d : ℕ,
    ⌜args = [d + pref.length, d, xs.length] ∧ v = 0⌝ *
    Assn.list d xs * Assn.list (d + xs.length) ((pref ++ xs).drop xs.length)

private theorem copyUp_getElem {pref xs : List ℕ} {i : ℕ} (hi : i < xs.length)
    (hlt : pref.length + i < (xs.take i ++ (pref ++ xs).drop i).length) :
    (xs.take i ++ (pref ++ xs).drop i)[pref.length + i]'hlt = xs[i] := by
  have ht : (xs.take i).length = i := by rw [List.length_take, Nat.min_eq_left hi.le]
  rw [List.getElem_append_right (by wr_omega), List.getElem_drop]
  have hidx : i + (pref.length + i - (xs.take i).length) = pref.length + i := by wr_omega
  simp only [hidx]
  rw [List.getElem_append_right (by wr_omega)]
  simp

theorem copyUp_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copyUp) :
    Meets w p f ((copyUpSpec w).withCost fun x _ => 17 * x.2.length + 10) := by
  sep_enter ⟨pref, xs⟩ with hw
  sep_for fun i => ⟨[d + pref.length, d, xs.length, i], i ≤ xs.length, 8 * (xs.length - i) + 2,
    [Assn.list d (xs.take i ++ (pref ++ xs).drop i)]⟩
  · have hlen : (xs.take i ++ (pref ++ xs).drop i).length = pref.length + xs.length := by
      simp only [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hhi.le]
      wr_omega
    sep_run
    rw [copyUp_getElem hhi]
    exact set_take_append_drop hhi (by simp) rfl
  · rw [List.take_of_length_le le_rfl]
    sep_apply Assn.list_append d xs ((pref ++ xs).drop xs.length)
    sep_run

/-- Block-prefix specification of `copyUp`: owns `Assn.block d k` followed by `Assn.list (d + k) xs`,
and leaves `Assn.list d xs` (discarding the remaining `k` cells into `gc`). -/
def copyUpBlockSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, k) args => ⨆ d : ℕ,
    ⌜args = [d + k, d, xs.length] ∧ 1 < 2 ^ w⌝ *
    Assn.block d k * Assn.list (d + k) xs
  post := fun (xs, k) args v => ⨆ d : ℕ,
    ⌜args = [d + k, d, xs.length] ∧ v = 0⌝ *
    Assn.list d xs

theorem copyUpBlock_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copyUp) :
    Meets w p f ((copyUpBlockSpec w).withCost fun x _ => 17 * x.1.length + 10) := by
  have hm := copyUp_meets (w := w) hp
  refine ⟨copyUp, hp, fun ⟨xs, k⟩ args => ?_⟩
  refine Tri.mono_pre ?_ (fun ρ => le_rfl)
  intro st ω h hf cr hpre hd hin hok hwok
  obtain ⟨hρ, hpre'⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hsp, hc2⟩ := hpre'
  obtain ⟨d, hd_app⟩ := (Assn.iSup_apply _ _ _).mp hsp
  obtain ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hblk_p, hxs⟩ := hd_app
  obtain ⟨⟨hargs, hw2⟩, hblk⟩ := Assn.pure_mul_apply.mp hblk_p
  obtain ⟨pref, hpref_app⟩ := (Assn.iSup_apply _ _ _).mp hblk
  obtain ⟨hlen, hpref⟩ := Assn.pure_mul_apply.mp hpref_app
  have hlist_app : Assn.list d (pref ++ xs) (h1a.union h1b) (c1a + c1b) := by
    rw [Assn.list_append, hlen]
    exact ⟨h1a, h1b, c1a, c1b, hd1ab, rfl, rfl, hpref, hxs⟩
  have hpre_cu : (fun ρ => ⌜ρ = argRegs args⌝ *
      ((copyUpSpec w).withCost fun x _ => 17 * x.2.length + 10).pre (pref, xs) args) st.regs
      ((h1a.union h1b).union h2) ((c1a + c1b) + c2) := by
    refine Assn.pure_mul_apply.mpr ⟨hρ, ?_⟩
    refine ⟨h1a.union h1b, h2, c1a + c1b, c2, hd12, rfl, rfl, ?_, hc2⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨d, Assn.pure_mul_apply.mpr ⟨⟨?_, hw2⟩, hlist_app⟩⟩
    rw [hlen]; exact hargs
  obtain ⟨o, st', cost, h', c', hrun, hpost, hd', hin', hok', hcost⟩ :=
    (hm.tri hp (pref, xs) args) st ω ((h1a.union h1b).union h2) hf ((c1a + c1b) + c2)
      hpre_cu hd hin hok hwok
  refine ⟨o, st', cost, h', c', hrun, ?_, hd', hin', hok', hcost⟩
  obtain ⟨ha, hb, ca, cb, hdab, rfl, rfl, hp', hgc⟩ := hpost
  obtain ⟨d', hd'app⟩ := (Assn.iSup_apply _ _ _).mp hp'
  obtain ⟨ha1, ha2, ca1, ca2, hda12, rfl, rfl, hpxs, htail⟩ := hd'app
  obtain ⟨⟨hargs', hv⟩, hxs'⟩ := Assn.pure_mul_apply.mp hpxs
  have hgc' : Assn.gc (ha2.union hb) (ca2 + cb) := by
    have hnd := Assn.noDebt_list (d' + xs.length) ((pref ++ xs).drop xs.length) ha2 ca2 htail
    rw [← Assn.gc_mul_gc]
    exact ⟨ha2, hb, ca2, cb, (Heap.disjoint_union_left.mp hdab).2, rfl, rfl, hnd, hgc⟩
  rw [Heap.union_assoc, add_assoc]
  refine ⟨ha1, ha2.union hb, ca1, ca2 + cb,
    Heap.disjoint_union_right.mpr ⟨hda12, (Heap.disjoint_union_left.mp hdab).1⟩, rfl, rfl, ?_, hgc'⟩
  refine (Assn.iSup_apply _ _ _).mpr ⟨d', Assn.pure_mul_apply.mpr ⟨⟨?_, hv⟩, hxs'⟩⟩
  rw [← hlen]; exact hargs'

/-! ## Entry specification on `q :: S.encode` -/

/-- Entry specification for procedure `0` of the single society algorithm on input `q :: S.encode`
(`4 ≤ q`, `S.IsValid`) at word size `w`, with step budget `T q S` and a word-size side condition
`Fit q S`. -/
def societyEntrySpec (w : ℕ) (Fit : ℕ → Society → Prop) (T : ℕ → Society → ℕ) :
    Spec (ℕ × Society) where
  pre := fun (q, S) args =>
    ⌜args = [(q :: S.encode).length] ∧ 4 ≤ q ∧ S.IsValid ∧ Fit q S⌝ * $ (T q S : ℤ) *
    (Assn.list 0 (q :: S.encode) * Assn.free (q :: S.encode).length (2 ^ w - (q :: S.encode).length))
  post := fun (q, S) _ v =>
    ⨆ out : List ℕ, ⌜v = out.length ∧ IsSocietyAnswer q S out⌝ * Assn.list 0 out

/-- From `Meets w p 0 (societyEntrySpec w Fit T)` to `RunsTo` on any `q ≥ 4` and valid society `S`
satisfying `Fit q S` whose input `q :: S.encode` fits in words of size `w`. -/
theorem runsTo_of_meets_societyEntry {w : ℕ} {p : Program} {Fit : ℕ → Society → Prop}
    {T : ℕ → Society → ℕ} (hp : Meets w p 0 (societyEntrySpec w Fit T))
    {q : ℕ} {S : Society} (hq : 4 ≤ q) (hS : S.IsValid) (hFit : Fit q S)
    (hlen : (q :: S.encode).length < 2 ^ w) (hwords : ∀ x ∈ q :: S.encode, x < 2 ^ w)
    (ω : ℕ → Bool) :
    ∃ out cost, RunsTo w p (q :: S.encode) ω out cost ∧ IsSocietyAnswer q S out ∧
      cost ≤ T q S + 2 := by
  obtain ⟨body, hproc, ht⟩ := hp
  have hlen' : S.encode.length + 1 < 2 ^ w := hlen
  have hlist : ListAt (initMem (q :: S.encode)) 0
      ((q :: S.encode) ++ List.replicate (2 ^ w - (q :: S.encode).length) 0) :=
    listAt_append.mpr ⟨listAt_initMem (q :: S.encode),
      (zeroFrom_initMem (q :: S.encode)).listAt_replicate (by wr_omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; wr_omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem (q :: S.encode) a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a (q :: S.encode).length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [(q :: S.encode).length] = argRegs [(q :: S.encode).length]⌝ *
      (societyEntrySpec w Fit T).pre (q, S) [(q :: S.encode).length]) h (T q S) :=
    Assn.pure_mul_apply.mpr
      ⟨rfl, Assn.pure_credits_apply.mpr ⟨⟨rfl, hq, hS, hFit⟩, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq'⟩, hin', -, -, -, hk⟩ :=
    (ht (q, S) [(q :: S.encode).length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [(q :: S.encode).length] (initMem (q :: S.encode)) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq'
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const (q :: S.encode).length] + k + 1, ?_, hgood, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[(q :: S.encode).length], body, o, st', k,
        by simp [evalArgs, Expr.eval, hlen'], hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; wr_omega)
  · simp only [argsSize, Expr.size]
    wr_omega

/-! ## The driver procedure `Society(G, Ω, q)` -/

/-- Branch-dependent heap space after the two threshold tests: `T₁ q N + T₂ (2q - 2) N` when both
thresholds are met, and `smallSocietySpace d_sm q N` otherwise. -/
def societyBranchSpace (θ₁ θ₂ : ℕ → ℕ) (T₁ T₂ : ℕ → ℕ → ℕ) (d_sm q N : ℕ) : ℕ :=
  if θ₁ q ≤ N ∧ θ₂ (2 * q - 2) ≤ N then
    T₁ q N + T₂ (2 * q - 2) N
  else
    smallSocietySpace d_sm q N

/-- Branch-dependent step cost after the two threshold tests. -/
def societyBranchTime (θ₁ θ₂ : ℕ → ℕ) (T₁ T₂ T_sm : ℕ → ℕ → ℕ) (d_sm q N : ℕ) : ℕ :=
  if θ₁ q ≤ N ∧ θ₂ (2 * q - 2) ≤ N then
    18 * T₁ q N + 18 * T₂ (2 * q - 2) N
  else
    T_sm q N + 18 * smallSocietySpace d_sm q N

/-- The single entry procedure `Society(G, Ω, q)` (Section 2), reading `q :: S.encode`
from memory at address `0`:
1. Reads `q := mem[0]`, `n := mem[1]`, `m := mem[2]`, sets `sz := n + m`, `sLen := len - 1`,
   `u := q + q - 2`.
2. Runs the capped-evaluation threshold testers `cpFitsP(q, sz, len)` and `cylFitsP(u, sz, h1)`.
3. If both thresholds hold (`ok = ok1 * ok2 ≠ 0`), calls `CrookedPaths(q, 1, sLen, h2)`; on a hit
   (`outLen > 0`) writes tag `0` at address `0` and copies the transaction to address `1`; on a miss
   calls `Cylinder(u, 1, sLen, h3)`, writes tag `1` at address `0` and copies the rendition to
   address `1`. Returns `outLen + 1`.
4. Otherwise (`ok = 0`, input below threshold), calls `SmallSociety(q, 1, sLen, h2)`, copies its
   tagged answer directly to address `0`, and returns `outLen`. -/
wram_def societyMain (cpFitsP cylFitsP cpP cylP smallP copyUpP : ℕ) (len) {
  q := mem[0]
  n := mem[1]
  m := mem[2]
  sz := n + m
  sLen := len - 1
  u := q + q - 2
  h1 := cpFitsP(q, sz, len)
  ok1 := mem[len]
  h2 := cylFitsP(u, sz, h1)
  ok2 := mem[h1]
  ok := ok1 * ok2
  if ok {
    h3 := cpP(q, 1, sLen, h2)
    outLen := mem[h2 + 1]
    if outLen {
      outPtr := mem[h2]
      mem[0] := 0
      x := copyUpP(outPtr, 1, outLen)
      return outLen + 1
    } else {
      h4 := cylP(u, 1, sLen, h3)
      outPtr := mem[h3]
      outLen := mem[h3 + 1]
      mem[0] := 1
      x := copyUpP(outPtr, 1, outLen)
      return outLen + 1
    }
  } else {
    h3 := smallP(q, 1, sLen, h2)
    outPtr := mem[h2]
    outLen := mem[h2 + 1]
    x := copyUpP(outPtr, 0, outLen)
    return outLen
  }
}

private theorem society_encode_cons2 (S : Society) :
    ∃ tail, S.encode = S.graph.n :: S.graph.m :: tail :=
  ⟨S.graph.edges.flatMap (fun e => [e.1, e.2]) ++ encList S.sites, rfl⟩

private theorem block_merge {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h
  exact (Assn.block_add a n m).symm

/-- Merge the two threshold-tester scratch intervals `[len, h1)` and `[h1, h2)` into
`Assn.block len (h2 - len)`. -/
private theorem fits_to_block {len h1 h2 ok1 ok2 : ℕ}
    (h1_ge : len + 1 ≤ h1) (h2_ge : h1 + 1 ≤ h2) :
    (len ↦ ok1) * Assn.block (len + 1) (h1 - (len + 1)) *
      (h1 ↦ ok2) * Assn.block (h1 + 1) (h2 - (h1 + 1)) ≤
      Assn.block len (h2 - len) := by
  have ha : (len ↦ ok1) ≤ Assn.block len 1 := by
    simpa using (Assn.list_le_block (a := len) (l := [ok1]) rfl)
  have hb : (h1 ↦ ok2) ≤ Assn.block h1 1 := by
    simpa using (Assn.list_le_block (a := h1) (l := [ok2]) rfl)
  calc (len ↦ ok1) * Assn.block (len + 1) (h1 - (len + 1)) *
        (h1 ↦ ok2) * Assn.block (h1 + 1) (h2 - (h1 + 1))
      ≤ Assn.block len 1 * Assn.block (len + 1) (h1 - (len + 1)) *
        Assn.block h1 1 * Assn.block (h1 + 1) (h2 - (h1 + 1)) := by
        apply Assn.mul_le_mul_of_le _ le_rfl
        apply Assn.mul_le_mul_of_le _ hb
        exact Assn.mul_le_mul_of_le ha le_rfl
    _ = Assn.block len (1 + (h1 - (len + 1))) *
        Assn.block h1 1 * Assn.block (h1 + 1) (h2 - (h1 + 1)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block len (1 + (h1 - (len + 1)) + 1) *
        Assn.block (h1 + 1) (h2 - (h1 + 1)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block len (h2 - len) := by
        rw [block_merge (by wr_omega)]; congr 1; wr_omega

/-- Helper: merge `[1, len)`, `[len, h2)`, `(h2 ↦ outPtr)`, `(h2 + 1 ↦ outLen)`, and
`[h2 + 2, outPtr)` into `Assn.block 1 (outPtr - 1)`. -/
private theorem hit_prefix_to_block {xs : List ℕ} {len h2 outPtr outLen : ℕ}
    (hlen : len = xs.length + 1) (hh2 : len ≤ h2) (hout : h2 + 2 ≤ outPtr) :
    Assn.list 1 xs * Assn.block len (h2 - len) *
      (h2 ↦ outPtr) * (h2 + 1 ↦ outLen) * Assn.block (h2 + 2) (outPtr - (h2 + 2)) ≤
      Assn.block 1 (outPtr - 1) := by
  have h1 : Assn.list 1 xs ≤ Assn.block 1 xs.length := Assn.list_le_block rfl
  have h2a : (h2 ↦ outPtr) ≤ Assn.block h2 1 := by
    simpa using (Assn.list_le_block (a := h2) (l := [outPtr]) rfl)
  have h3 : (h2 + 1 ↦ outLen) ≤ Assn.block (h2 + 1) 1 := by
    simpa using (Assn.list_le_block (a := h2 + 1) (l := [outLen]) rfl)
  calc Assn.list 1 xs * Assn.block len (h2 - len) *
        (h2 ↦ outPtr) * (h2 + 1 ↦ outLen) * Assn.block (h2 + 2) (outPtr - (h2 + 2))
      ≤ Assn.block 1 xs.length * Assn.block len (h2 - len) *
        Assn.block h2 1 * Assn.block (h2 + 1) 1 * Assn.block (h2 + 2) (outPtr - (h2 + 2)) := by
        apply Assn.mul_le_mul_of_le _ le_rfl
        apply Assn.mul_le_mul_of_le _ h3
        apply Assn.mul_le_mul_of_le _ h2a
        exact Assn.mul_le_mul_of_le h1 le_rfl
    _ = Assn.block 1 (xs.length + (h2 - len)) *
        Assn.block h2 1 * Assn.block (h2 + 1) 1 * Assn.block (h2 + 2) (outPtr - (h2 + 2)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block 1 (xs.length + (h2 - len) + 1) *
        Assn.block (h2 + 1) 1 * Assn.block (h2 + 2) (outPtr - (h2 + 2)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block 1 (xs.length + (h2 - len) + 1 + 1) *
        Assn.block (h2 + 2) (outPtr - (h2 + 2)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block 1 (outPtr - 1) := by
        rw [block_merge (by wr_omega)]; congr 1; wr_omega

/-- Helper: merge `[1, h2)`, `[h2, h3)`, `(h3 ↦ outPtr)`, `(h3 + 1 ↦ outLen)`, and
`[h3 + 2, outPtr)` into `Assn.block 1 (outPtr - 1)`. -/
private theorem miss_prefix_to_block {xs : List ℕ} {len h2 cpPtr h3 outPtr outLen : ℕ}
    (hlen : len = xs.length + 1) (hh2 : len ≤ h2) (hcp : h2 + 2 ≤ cpPtr) (hh3 : cpPtr ≤ h3)
    (hout : h3 + 2 ≤ outPtr) :
    Assn.list 1 xs * Assn.block len (h2 - len) *
      (h2 ↦ cpPtr) * (h2 + 1 ↦ 0) *
      Assn.block (h2 + 2) (cpPtr - (h2 + 2)) *
      Assn.block cpPtr (h3 - cpPtr) *
      (h3 ↦ outPtr) * (h3 + 1 ↦ outLen) *
      Assn.block (h3 + 2) (outPtr - (h3 + 2)) ≤
      Assn.block 1 (outPtr - 1) := by
  have hA := hit_prefix_to_block (xs := xs) (len := len) (h2 := h2)
    (outPtr := cpPtr) (outLen := 0) hlen hh2 hcp
  have h2a : (h3 ↦ outPtr) ≤ Assn.block h3 1 := by
    simpa using (Assn.list_le_block (a := h3) (l := [outPtr]) rfl)
  have h3a : (h3 + 1 ↦ outLen) ≤ Assn.block (h3 + 1) 1 := by
    simpa using (Assn.list_le_block (a := h3 + 1) (l := [outLen]) rfl)
  calc Assn.list 1 xs * Assn.block len (h2 - len) *
        (h2 ↦ cpPtr) * (h2 + 1 ↦ 0) *
        Assn.block (h2 + 2) (cpPtr - (h2 + 2)) *
        Assn.block cpPtr (h3 - cpPtr) *
        (h3 ↦ outPtr) * (h3 + 1 ↦ outLen) *
        Assn.block (h3 + 2) (outPtr - (h3 + 2))
      ≤ Assn.block 1 (cpPtr - 1) * Assn.block cpPtr (h3 - cpPtr) *
        Assn.block h3 1 * Assn.block (h3 + 1) 1 *
        Assn.block (h3 + 2) (outPtr - (h3 + 2)) := by
        apply Assn.mul_le_mul_of_le _ le_rfl
        apply Assn.mul_le_mul_of_le _ h3a
        apply Assn.mul_le_mul_of_le _ h2a
        exact Assn.mul_le_mul_of_le hA le_rfl
    _ = Assn.block 1 (cpPtr - 1 + (h3 - cpPtr)) * Assn.block h3 1 * Assn.block (h3 + 1) 1 *
        Assn.block (h3 + 2) (outPtr - (h3 + 2)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block 1 (cpPtr - 1 + (h3 - cpPtr) + 1) * Assn.block (h3 + 1) 1 *
        Assn.block (h3 + 2) (outPtr - (h3 + 2)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block 1 (cpPtr - 1 + (h3 - cpPtr) + 1 + 1) *
        Assn.block (h3 + 2) (outPtr - (h3 + 2)) := by
        rw [block_merge (by wr_omega)]
    _ = Assn.block 1 (outPtr - 1) := by
        rw [block_merge (by wr_omega)]; congr 1; wr_omega

/-- Helper for the small-society branch: merge `(0 ↦ q)`, `[1, len)`, `[len, h2)`, `(h2 ↦ outPtr)`,
`(h2 + 1 ↦ outLen)`, and `[h2 + 2, outPtr)` into `Assn.block 0 outPtr`. -/
private theorem small_prefix_to_block {xs : List ℕ} {q len h2 outPtr outLen : ℕ}
    (hlen : len = xs.length + 1) (hh2 : len ≤ h2) (hout : h2 + 2 ≤ outPtr) :
    (0 ↦ q) * (Assn.list 1 xs * Assn.block len (h2 - len) *
      (h2 ↦ outPtr) * (h2 + 1 ↦ outLen) * Assn.block (h2 + 2) (outPtr - (h2 + 2))) ≤
      Assn.block 0 outPtr := by
  have h0 : (0 ↦ q) ≤ Assn.block 0 1 := by
    simpa using (Assn.list_le_block (a := 0) (l := [q]) rfl)
  have h1 := hit_prefix_to_block (xs := xs) (len := len) (h2 := h2)
    (outPtr := outPtr) (outLen := outLen) hlen hh2 hout
  calc (0 ↦ q) * (Assn.list 1 xs * Assn.block len (h2 - len) *
        (h2 ↦ outPtr) * (h2 + 1 ↦ outLen) * Assn.block (h2 + 2) (outPtr - (h2 + 2)))
      ≤ Assn.block 0 1 * Assn.block 1 (outPtr - 1) := Assn.mul_le_mul_of_le h0 h1
    _ = Assn.block 0 outPtr := by
        rw [block_merge (by wr_omega)]; congr 1; wr_omega

/-- Verification of `societyMain` as procedure `0` meeting `societyEntrySpec` for all `q ≥ 4` and
all valid societies `S` at every word size `w` large enough for the active branch. -/
theorem societyMain_meets {w dF₁ dF₂ d_sm : ℕ} {θ₁ θ₂ : ℕ → ℕ}
    {T_f1 T_f2 T₁ T₂ T_sm : ℕ → ℕ → ℕ} {p : Program}
    {cpFitsP cylFitsP cpP cylP smallP copyUpP : ℕ}
    (hp : p.procs[0]? = some (societyMain cpFitsP cylFitsP cpP cylP smallP copyUpP))
    (hcpFits : Meets w p cpFitsP (thresholdFitsSpec w θ₁ dF₁ T_f1))
    (hcylFits : Meets w p cylFitsP (thresholdFitsSpec w θ₂ dF₂ T_f2))
    (hcp : Meets w p cpP (crookedPathsSpec w T₁))
    (hcyl : Meets w p cylP (cylinderSpec w T₂))
    (hsmall : Meets w p smallP (smallSocietySpec w d_sm T_sm))
    (hcopy : Meets w p copyUpP ((copyUpBlockSpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p 0 (societyEntrySpec w
      (fun q S =>
        (q :: S.encode).length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
          societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size + 2 < 2 ^ w)
      (fun q S =>
        T_f1 q S.size + T_f2 (2 * q - 2) S.size +
          societyBranchTime θ₁ θ₂ T₁ T₂ T_sm d_sm q S.size + 200)) := by
  sep_enter ⟨q, S⟩ with hq hvalid hfit
  have hlen_def : (q :: S.encode).length = S.encode.length + 1 := rfl
  have h1w : 1 < 2 ^ w := by wr_omega
  have hfs1_ge : q + S.size + 2 ≤ fitsSpace dF₁ q S.size := by
    unfold fitsSpace
    exact le_trans (by simp) (Nat.pow_le_pow_right (by wr_omega) (Nat.succ_pos dF₁))
  have hfs2_ge : (2 * q - 2) + S.size + 2 ≤ fitsSpace dF₂ (2 * q - 2) S.size := by
    unfold fitsSpace
    exact le_trans (by simp) (Nat.pow_le_pow_right (by wr_omega) (Nat.succ_pos dF₂))
  have hqq_fit : q + q < 2 ^ w := by wr_omega
  have hsz_fit : S.graph.n + S.graph.m < 2 ^ w := by
    have : S.size = S.graph.n + S.graph.m := rfl
    wr_omega
  -- Read `q := mem[0]`, `n := mem[1]`, `m := mem[2]`
  obtain ⟨tail, htail⟩ := society_encode_cons2 S
  sep_apply (Assn.list_cons 0 q S.encode)
  sep_apply (congrArg (Assn.list 1) htail)
  sep_apply (Assn.list_cons 1 S.graph.n (S.graph.m :: tail))
  sep_apply (Assn.list_cons 2 S.graph.m tail)
  sep_step -- q := mem[0]
  sep_step -- n := mem[1]
  sep_step -- m := mem[2]
  -- Reassemble `Assn.list 1 S.encode`
  sep_apply (Assn.list_cons 2 S.graph.m tail).symm
  sep_apply (Assn.list_cons 1 S.graph.n (S.graph.m :: tail)).symm
  sep_apply (congrArg (Assn.list 1) htail.symm)
  sep_step -- sz := n + m
  sep_step -- sLen := len - 1
  sep_step -- u := q + q - 2
  subst hn hm hsLen hu
  have hsz_eq : S.graph.n + S.graph.m = S.size := rfl
  have hsLen_eq : (q :: S.encode).length - 1 = S.encode.length := by simp
  have hu_eq : q + q - 2 = 2 * q - 2 := by wr_omega
  -- Split free memory into `fitsSpace₁ + (fitsSpace₂ + branchSpace)` and remainder
  wr_set bSp := societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size
  have hsplit : 2 ^ w - (S.encode.length + 1) =
      (fitsSpace dF₁ q S.size + (fitsSpace dF₂ (2 * q - 2) S.size + bSp)) +
        (2 ^ w - (S.encode.length + 1) -
          (fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size + bSp)) := by wr_omega
  rw [hsplit, Assn.free_add']
  -- Call `cpFitsP(q, sz, len)`
  sep_step from (q, S.size, fitsSpace dF₂ (2 * q - 2) S.size + bSp) with _ hh1_lo hh1_hi
  sep_step -- ok1 := mem[len]
  subst hok1
  -- Call `cylFitsP(u, sz, h1)`
  sep_step from (2 * q - 2, S.size, bSp) with _ _ hh2_lo hh2_hi
  sep_step -- ok2 := mem[h1]
  subst hok2
  -- Bound `ok1 * ok2 < 2 ^ w`
  have hok_lt : (if θ₁ q ≤ S.size then 1 else 0) * (if θ₂ (2 * q - 2) ≤ S.size then 1 else 0) < 2 ^ w := by
    split_ifs <;> wr_omega
  sep_step -- ok := ok1 * ok2
  -- Merge `[len, h2)` into `Assn.block len (h2 - len)`
  have hfits_blk := fits_to_block (len := S.encode.length + 1) (h1 := h1) (h2 := h2)
    (ok1 := if θ₁ q ≤ S.size then 1 else 0)
    (ok2 := if θ₂ (2 * q - 2) ≤ S.size then 1 else 0) hh1_lo hh2_lo
  sep_apply hfits_blk
  -- Branch on `ok`
  sep_step
  · -- Large-input branch (`ok ≠ 0`): both thresholds hold
    have hthr : θ₁ q ≤ S.size ∧ θ₂ (2 * q - 2) ≤ S.size := by
      by_contra h
      have : (if θ₁ q ≤ S.size then 1 else 0) * (if θ₂ (2 * q - 2) ≤ S.size then 1 else 0) = 0 := by
        split_ifs with h1t h2t
        · exact absurd ⟨h1t, h2t⟩ h
        · simp
        · simp
        · simp
      wr_omega
    have hbSp_eq : bSp = T₁ q S.size + T₂ (2 * q - 2) S.size := by
      simp [bSp, societyBranchSpace, hthr]
    have hbTm_eq : societyBranchTime θ₁ θ₂ T₁ T₂ T_sm d_sm q S.size =
        18 * T₁ q S.size + 18 * T₂ (2 * q - 2) S.size := by
      simp [societyBranchTime, hthr]
    sep_apply (congrArg (Assn.free h2) hbSp_eq)
    -- Call `CrookedPaths(q, 1, sLen, h2)` with `r := T₂ (2 * q - 2) S.size`
    sep_step from (q, S, T₂ (2 * q - 2) S.size) with hlo_cp hhi_cp hv_cp hres_cp
    sep_step -- outLen := mem[h2 + 1]
    sep_step -- if outLen
    · -- Hit branch (`outLen ≠ 0`)
      cases res with
      | none =>
        simp only [crookedPathsWords, List.length_nil] at houtLen
        exact absurd houtLen hcond_1
      | some T =>
        simp only [crookedPathsWords, CrookedPathsResult] at *
        sep_step -- outPtr := mem[h2]
        sep_step -- mem[0] := 0
        have hmerge := hit_prefix_to_block (xs := S.encode) (len := S.encode.length + 1)
          (h2 := h2) (outPtr := outPtr) (outLen := T.encode.length) rfl (by wr_omega) hlo_cp
        sep_apply hmerge
        have hout_eq : outPtr = 1 + (outPtr - 1) := by wr_omega
        rw [hout_eq]
        sep_step from (T.encode, outPtr - 1)
        sep_run
        sep_exists (0 :: T.encode)
        rw [Assn.list_cons]
        sep_entail
        · exact (Assn.noDebt_credits (by wr_omega)).mul
            ((Assn.noDebt_free _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))
        · exact Or.inl ⟨T, hres_cp.1, hres_cp.2.1, hres_cp.2.2, rfl⟩
    · -- Miss branch (`outLen = 0`)
      cases res with
      | some T =>
        have hpos := crookedPathsWords_length_pos_of_some T
        wr_omega
      | none =>
        simp only [crookedPathsWords, CrookedPathsResult, List.length_nil, Assn.list_nil, add_zero] at *
        have hfree_cyl : Assn.free h3 (T₂ (2 * q - 2) S.size) =
            Assn.free h3 (T₂ (2 * q - 2) S.size + 0) := by simp
        sep_apply hfree_cyl
        -- Call `Cylinder(u, 1, sLen, h3)` with `r := 0`
        sep_step from (2 * q - 2, S, 0) with _ hlo_cyl hhi_cyl hv_cyl hR1 hR2 hR3
        sep_step -- outPtr := mem[h3]
        sep_step -- outLen := mem[h3 + 1]
        sep_step -- mem[0] := 1
        have hmerge := miss_prefix_to_block (xs := S.encode) (len := S.encode.length + 1)
          (h2 := h2) (cpPtr := outPtr) (h3 := h3) (outPtr := outPtr_1) (outLen := R.encode.length)
          rfl (by wr_omega) hlo_cp hhi_cp hlo_cyl
        sep_apply hmerge
        have hout_eq : outPtr_1 = 1 + (outPtr_1 - 1) := by wr_omega
        rw [hout_eq]
        sep_step from (R.encode, outPtr_1 - 1)
        sep_run
        sep_exists (1 :: R.encode)
        rw [Assn.list_cons]
        sep_entail
        · exact (Assn.noDebt_credits (by wr_omega)).mul
            ((Assn.noDebt_free _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))
        · refine Or.inr ⟨R, hR1, hR2, ?_, rfl⟩
          rwa [show 18 * (2 * q - 2) + 4 = 36 * q - 32 by wr_omega] at hR3
  · -- Small-input branch (`ok = 0`): at least one threshold fails
    have hnot_thr : ¬ (θ₁ q ≤ S.size ∧ θ₂ (2 * q - 2) ≤ S.size) := by
      intro ⟨h1t, h2t⟩
      simp only [h1t, h2t, ↓reduceIte, mul_one] at hok
      wr_omega
    have hbSp_eq : bSp = smallSocietySpace d_sm q S.size + 0 := by
      simp [bSp, societyBranchSpace, hnot_thr]
    have hbTm_eq : societyBranchTime θ₁ θ₂ T₁ T₂ T_sm d_sm q S.size =
        T_sm q S.size + 18 * smallSocietySpace d_sm q S.size := by
      simp [societyBranchTime, hnot_thr]
    sep_apply (congrArg (Assn.free h2) hbSp_eq)
    -- Call `SmallSociety(q, 1, sLen, h2)` with `r := 0`
    sep_step from (q, S, 0) with hlo_sm hhi_sm hv_sm hans_sm
    sep_step -- outPtr := mem[h2]
    sep_step -- outLen := mem[h2 + 1]
    have hmerge := small_prefix_to_block (xs := S.encode) (q := q) (len := S.encode.length + 1)
      (h2 := h2) (outPtr := outPtr) (outLen := out.length) rfl (by wr_omega) hlo_sm
    sep_apply hmerge
    have hout_eq : outPtr = 0 + outPtr := (Nat.zero_add outPtr).symm
    rw [hout_eq]
    sep_step from (out, outPtr)
    sep_run
    exact (Assn.noDebt_credits (by wr_omega)).mul
      ((Assn.noDebt_free _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))

/-! ## Linking `Society` with the three contract modules -/

/-- The driver module containing `"society"` (entry point, procedure `0`) and `"copyUp"`. -/
def societyMod (entryCP fitsCP entryCyl fitsCyl entrySmall : String) : Module String :=
  ⟨[("society", fun idx =>
      societyMain (idx ("cp:" ++ fitsCP)) (idx ("cyl:" ++ fitsCyl))
        (idx ("cp:" ++ entryCP)) (idx ("cyl:" ++ entryCyl))
        (idx ("sm:" ++ entrySmall)) (idx "copyUp")),
    ("copyUp", fun _ => copyUp)]⟩

theorem societyMod_noRand (entryCP fitsCP entryCyl fitsCyl entrySmall : String) :
    (societyMod entryCP fitsCP entryCyl fitsCyl entrySmall).NoRand := by
  unfold societyMod; wram_no_rand

private lemma prefix_injective (p : String) : Function.Injective (p ++ ·) := by
  intro a b h
  have hl : (p ++ a).toList = (p ++ b).toList := congrArg String.toList h
  rw [String.toList_append, String.toList_append] at hl
  exact String.toList_inj.mp (List.append_cancel_left hl)

private lemma cp_ne_cyl (a b : String) : "cp:" ++ a ≠ "cyl:" ++ b := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma cp_ne_sm (a b : String) : "cp:" ++ a ≠ "sm:" ++ b := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma cyl_ne_sm (a b : String) : "cyl:" ++ a ≠ "sm:" ++ b := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma society_ne_cp (a : String) : "society" ≠ "cp:" ++ a := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma society_ne_cyl (a : String) : "society" ≠ "cyl:" ++ a := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma society_ne_sm (a : String) : "society" ≠ "sm:" ++ a := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma copyUp_ne_cp (a : String) : "copyUp" ≠ "cp:" ++ a := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma copyUp_ne_cyl (a : String) : "copyUp" ≠ "cyl:" ++ a := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

private lemma copyUp_ne_sm (a : String) : "copyUp" ≠ "sm:" ++ a := by
  intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl

/-- The linked module list of `Society(G, Ω, q)`: `"society"` is procedure `0`. -/
def societyMods (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    (mCP mCyl mSmall : Module String) : List (Module String) :=
  [societyMod entryCP fitsCP entryCyl fitsCyl entrySmall,
    renameModule ("cp:" ++ ·) mCP,
    renameModule ("cyl:" ++ ·) mCyl,
    renameModule ("sm:" ++ ·) mSmall]

/-- The single linked program `Society(G, Ω, q)`. -/
def societyProg (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    (mCP mCyl mSmall : Module String) : Program :=
  link (societyMods entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall)

theorem societyMods_names_nodup (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    {mCP mCyl mSmall : Module String}
    (h1 : mCP.names.Nodup) (h2 : mCyl.names.Nodup) (h3 : mSmall.names.Nodup) :
    (linkNames (societyMods entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall)).Nodup := by
  have hln : linkNames (societyMods entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall) =
      (["society", "copyUp"] ++ mCP.names.map ("cp:" ++ ·)) ++
      (mCyl.names.map ("cyl:" ++ ·) ++ mSmall.names.map ("sm:" ++ ·)) := by
    simp [linkNames, linkProcs, societyMods, societyMod, renameModule, Module.names, List.map_map]
    rfl
  rw [hln]
  have hnd0 : (["society", "copyUp"] : List String).Nodup := by decide
  have hnd1 : (mCP.names.map ("cp:" ++ ·)).Nodup := h1.map (prefix_injective "cp:")
  have hnd2 : (mCyl.names.map ("cyl:" ++ ·)).Nodup := h2.map (prefix_injective "cyl:")
  have hnd3 : (mSmall.names.map ("sm:" ++ ·)).Nodup := h3.map (prefix_injective "sm:")
  have hnd01 : (["society", "copyUp"] ++ mCP.names.map ("cp:" ++ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨hnd0, hnd1, fun x hx y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    rcases hx with rfl | rfl
    · exact society_ne_cp a
    · exact copyUp_ne_cp a
  have hnd23 : (mCyl.names.map ("cyl:" ++ ·) ++ mSmall.names.map ("sm:" ++ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨hnd2, hnd3, fun x hx y hy => ?_⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact cyl_ne_sm a b
  refine List.nodup_append.mpr ⟨hnd01, hnd23, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      rcases hx with rfl | rfl
      · exact society_ne_cyl b
      · exact copyUp_ne_cyl b
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      rcases hx with rfl | rfl
      · exact society_ne_sm b
      · exact copyUp_ne_sm b
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact cp_ne_cyl a b
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact cp_ne_sm a b

theorem societyProg_isDeterministic (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    {mCP mCyl mSmall : Module String}
    (h1 : mCP.NoRand) (h2 : mCyl.NoRand) (h3 : mSmall.NoRand) :
    (societyProg entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall).IsDeterministic := by
  refine link_isDeterministic fun m hm => ?_
  simp only [societyMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact societyMod_noRand entryCP fitsCP entryCyl fitsCyl entrySmall
  · exact renameModule_noRand ("cp:" ++ ·) h1
  · exact renameModule_noRand ("cyl:" ++ ·) h2
  · exact renameModule_noRand ("sm:" ++ ·) h3

/-! ## Proof of Theorem 2.2 from the three module contracts -/

private theorem le_foldr_max_cons_head (q : ℕ) (l : List ℕ) :
    q ≤ (q :: l).foldr max 0 :=
  le_max_left _ _

private theorem foldr_max_le_cons (q : ℕ) (l : List ℕ) :
    l.foldr max 0 ≤ (q :: l).foldr max 0 :=
  le_max_right _ _

private theorem le_foldr_max_of_mem' {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

/-- **Theorem 2.2 from module contracts** (Section 2):
given `CrookedPathsContract` and `CylinderContract`, the single linked program `Society` (using
the exhaustive-search fallback `smallSocietyContract_of_contracts` below the thresholds) proves
`SocietyStatement` with one fixed word-size constant `c` independent of `q`. -/
theorem theorem_2_2_of_contracts
    (hCP : CrookedPathsContract)
    (hCyl : CylinderContract) :
    SocietyStatement := by
  have hSmall : SmallSocietyContract := smallSocietyContract_of_contracts hCP hCyl
  obtain ⟨T₁, θ₁, d₁, dF₁, T_f1, hT₁_al, hθ₁_comp, hTf1_al, hT₁_poly,
    mCP, entryCP, fitsCP, hCP_nr, hCP_nd, hCP_e, hCP_f, hCP_meets⟩ := hCP
  obtain ⟨T₂, θ₂, d₂, dF₂, T_f2, hT₂_al, hθ₂_comp, hTf2_al, hT₂_poly,
    mCyl, entryCyl, fitsCyl, hCyl_nr, hCyl_nd, hCyl_e, hCyl_f, hCyl_meets⟩ := hCyl
  obtain ⟨d_sm, T_sm, hTsm_comp, mSmall, entrySmall, hSm_nr, hSm_nd, hSm_e, hSm_meets⟩ := hSmall
  -- Fixed word-size constant `c` independent of `q`.
  let D : ℕ := max (2 * (dF₁ + 1)) (max (2 * (dF₂ + 1)) (max (2 * (d_sm + 1)) (max d₁ d₂)))
  let c : ℕ := D + 1
  -- Computable cap for the small-society branch (depends only on `q`).
  let fSm : ℕ → ℕ → ℕ := fun q n => T_sm q n + 18 * smallSocietySpace d_sm q n
  have hfSm_comp : Computable₂ fSm := by
    have hsp : Computable₂ (smallSocietySpace d_sm) := by
      unfold smallSocietySpace
      have harg : Computable₂ (fun q n : ℕ => q + n + 2) :=
        Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd)
          (Computable.const 2)
      exact (computable_pow_const (d_sm + 1)).comp harg
    exact Primrec.nat_add.to_comp.comp hTsm_comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 18) hsp)
  let uOfQ : ℕ → ℕ := fun q => 2 * q - 2
  have huOfQ_comp : Computable uOfQ :=
    Primrec.nat_sub.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
      (Computable.const 2)
  let limOfQ : ℕ → ℕ := fun q => max (θ₁ q) (θ₂ (uOfQ q))
  have hlim_comp : Computable limOfQ :=
    Primrec.nat_max.to_comp.comp hθ₁_comp (hθ₂_comp.comp huOfQ_comp)
  let smallCap : ℕ → ℕ := fun q => maxPrefix fSm q (limOfQ q)
  have hsmallCap_comp : Computable smallCap :=
    (computable₂_maxPrefix hfSm_comp).comp Computable.id hlim_comp
  -- Overall almost-linear time bound covering all branches + 202 overhead.
  let T_tot : ℕ → ℕ → ℕ := fun q N =>
    T_f1 q N + T_f2 (uOfQ q) N + 18 * T₁ q N + 18 * T₂ (uOfQ q) N + smallCap q + 202
  have hT_tot_al : AlmostLinear T_tot := by
    have h1 : AlmostLinear T_f1 := hTf1_al
    have h2 : AlmostLinear (fun q N => T_f2 (uOfQ q) N) := hTf2_al.comp_param huOfQ_comp
    have h3 : AlmostLinear (fun q N => 18 * T₁ q N) := hT₁_al.const_mul 18
    have h4 : AlmostLinear (fun q N => 18 * T₂ (uOfQ q) N) :=
      (hT₂_al.comp_param huOfQ_comp).const_mul 18
    have h5 : AlmostLinear (fun q _ => smallCap q) := AlmostLinear.of_computable_const hsmallCap_comp
    have h6 : AlmostLinear (fun (_ : ℕ) (_ : ℕ) => 202) := AlmostLinear.const 202
    exact ((((h1.add h2).add h3).add h4).add h5).add h6
  have ⟨C, hC_comp, hC_bound⟩ := hT_tot_al
  -- The single linked deterministic program `P`.
  let mods := societyMods entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall
  let P := societyProg entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall
  have hP_det : P.IsDeterministic :=
    societyProg_isDeterministic entryCP fitsCP entryCyl fitsCyl entrySmall hCP_nr hCyl_nr hSm_nr
  have hnd : (linkNames mods).Nodup :=
    societyMods_names_nodup entryCP fitsCP entryCyl fitsCyl entrySmall hCP_nd hCyl_nd hSm_nd
  have hpl_soc : (societyMod entryCP fitsCP entryCyl fitsCyl entrySmall).Placed P (linkIndex mods) :=
    link_placed hnd (by simp [mods, societyMods])
  have hpl_cp : mCP.Placed P (linkIndex mods ∘ ("cp:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by simp [mods, societyMods]))
  have hpl_cyl : mCyl.Placed P (linkIndex mods ∘ ("cyl:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by simp [mods, societyMods]))
  have hpl_sm : mSmall.Placed P (linkIndex mods ∘ ("sm:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by simp [mods, societyMods]))
  have hproc0 : P.procs[0]? = some (societyMain
      (linkIndex mods ("cp:" ++ fitsCP)) (linkIndex mods ("cyl:" ++ fitsCyl))
      (linkIndex mods ("cp:" ++ entryCP)) (linkIndex mods ("cyl:" ++ entryCyl))
      (linkIndex mods ("sm:" ++ entrySmall)) (linkIndex mods "copyUp")) := by
    have hidx0 : linkIndex mods "society" = 0 := rfl
    rw [← hidx0]
    exact hpl_soc.get (n := "society")
      (b := fun idx => societyMain (idx ("cp:" ++ fitsCP)) (idx ("cyl:" ++ fitsCyl))
        (idx ("cp:" ++ entryCP)) (idx ("cyl:" ++ entryCyl))
        (idx ("sm:" ++ entrySmall)) (idx "copyUp"))
      (by simp [societyMod])
  have hcopy_proc : P.procs[linkIndex mods "copyUp"]? = some copyUp :=
    hpl_soc.get (n := "copyUp") (b := fun _ => copyUp) (by simp [societyMod])
  refine ⟨c, C, hC_comp, P, hP_det, fun q hq => ?_⟩
  obtain ⟨K, ε, hε_tendsto, hK_bound⟩ := hT_tot_al.exists_tendsto q
  refine ⟨K, ε, hε_tendsto, fun S hS ω => ?_⟩
  let inp : List ℕ := q :: S.encode
  let w : ℕ := wordSize c inp
  have hc_pos : 1 ≤ c := by wr_omega
  have hD_ge : 2 ≤ D := by wr_omega
  -- Bound the active-branch space below `2 ^ w`.
  let M : ℕ := inp.length + inp.foldr max 0 + 2
  have hM_ge6 : 6 ≤ M := by
    have hlenS := society_encode_length S
    have hlen_inp : inp.length = S.encode.length + 1 := rfl
    wr_omega
  have hM_pow_lt : M ^ c < 2 ^ w := pow_lt_two_pow_wordSize hc_pos inp
  have hq_le : q ≤ inp.foldr max 0 := le_foldr_max_cons_head q S.encode
  have hS_le : S.size + 2 ≤ M := by
    have h1 := society_size_add_two_le S
    have h2 : S.encode.foldr max 0 ≤ inp.foldr max 0 := foldr_max_le_cons q S.encode
    have h3 : S.encode.length ≤ inp.length := by simp [inp]
    wr_omega
  have hqS_le : q + S.size + 2 ≤ M ^ 2 := by
    have : q + S.size + 2 ≤ 2 * M := by wr_omega
    have : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by wr_omega)
    simpa [sq] using le_trans ‹q + S.size + 2 ≤ 2 * M› this
  have huS_le : (2 * q - 2) + S.size + 2 ≤ M ^ 2 := by
    have : (2 * q - 2) + S.size + 2 ≤ 3 * M := by wr_omega
    have : 3 * M ≤ M * M := Nat.mul_le_mul_right M (by wr_omega)
    simpa [sq] using le_trans ‹(2 * q - 2) + S.size + 2 ≤ 3 * M› this
  have hfs1_le : fitsSpace dF₁ q S.size ≤ M ^ D := by
    have h1 : fitsSpace dF₁ q S.size ≤ (M ^ 2) ^ (dF₁ + 1) :=
      Nat.pow_le_pow_left hqS_le (dF₁ + 1)
    rw [← pow_mul] at h1
    exact le_trans h1 (Nat.pow_le_pow_right (by wr_omega) (le_max_left _ _))
  have hfs2_le : fitsSpace dF₂ (2 * q - 2) S.size ≤ M ^ D := by
    have h1 : fitsSpace dF₂ (2 * q - 2) S.size ≤ (M ^ 2) ^ (dF₂ + 1) :=
      Nat.pow_le_pow_left huS_le (dF₂ + 1)
    rw [← pow_mul] at h1
    exact le_trans h1 (Nat.pow_le_pow_right (by wr_omega)
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hbranch_le : societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size ≤ 2 * M ^ D := by
    unfold societyBranchSpace
    split_ifs with hthr
    · have h1 : T₁ q S.size ≤ M ^ D :=
        le_trans (hT₁_poly q S.size hq hthr.1)
          (le_trans (Nat.pow_le_pow_left hS_le d₁)
            (Nat.pow_le_pow_right (by wr_omega)
              (le_trans (le_max_left _ _)
                (le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _) (le_max_right _ _))))))
      have h2 : T₂ (2 * q - 2) S.size ≤ M ^ D :=
        le_trans (hT₂_poly (2 * q - 2) S.size (by wr_omega) hthr.2)
          (le_trans (Nat.pow_le_pow_left hS_le d₂)
            (Nat.pow_le_pow_right (by wr_omega)
              (le_trans (le_max_right _ _)
                (le_trans (le_max_right _ _)
                  (le_trans (le_max_right _ _) (le_max_right _ _))))))
      wr_omega
    · have h1 : smallSocietySpace d_sm q S.size ≤ (M ^ 2) ^ (d_sm + 1) :=
        Nat.pow_le_pow_left hqS_le (d_sm + 1)
      rw [← pow_mul] at h1
      have h2 : smallSocietySpace d_sm q S.size ≤ M ^ D :=
        le_trans h1 (Nat.pow_le_pow_right (by wr_omega)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      wr_omega
  have hlen_le_MD : inp.length ≤ M ^ D :=
    le_trans (by wr_omega) (le_trans (by simp : M ≤ M ^ 1) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))
  have h2_le_MD : 2 ≤ M ^ D :=
    le_trans (by wr_omega : 2 ≤ M) (le_trans (by simp : M ≤ M ^ 1) (Nat.pow_le_pow_right (by wr_omega) (by wr_omega)))
  have hFit : inp.length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
      societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size + 2 < 2 ^ w := by
    have hsum : inp.length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
        societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size + 2 ≤ 6 * M ^ D := by wr_omega
    have h6 : 6 * M ^ D ≤ M ^ c := by
      calc 6 * M ^ D ≤ M * M ^ D := Nat.mul_le_mul_right _ hM_ge6
        _ = M ^ (D + 1) := by rw [pow_succ']
    exact lt_of_le_of_lt (le_trans hsum h6) hM_pow_lt
  have hlen_lt : inp.length < 2 ^ w := by wr_omega
  have hwords : ∀ x ∈ inp, x < 2 ^ w := fun x hx => by
    have hxm : x ≤ M := le_trans (le_foldr_max_of_mem' hx) (by wr_omega)
    have hMc : M ≤ M ^ c := le_trans (by simp : M ≤ M ^ 1) (Nat.pow_le_pow_right (by wr_omega) hc_pos)
    exact lt_of_le_of_lt (le_trans hxm hMc) hM_pow_lt
  -- Instantiate `societyMain_meets` at `w` and extract the run.
  have hcp_w := hCP_meets w P (linkIndex mods ∘ ("cp:" ++ ·)) hpl_cp
  have hcyl_w := hCyl_meets w P (linkIndex mods ∘ ("cyl:" ++ ·)) hpl_cyl
  have hsm_w := hSm_meets w P (linkIndex mods ∘ ("sm:" ++ ·)) hpl_sm
  have hmeets := societyMain_meets (w := w) hproc0 hcp_w.2 hcyl_w.2 hcp_w.1 hcyl_w.1 hsm_w
    (copyUpBlock_meets hcopy_proc)
  obtain ⟨out, cost, hrun, hans, hcost⟩ :=
    runsTo_of_meets_societyEntry hmeets hq hS hFit hlen_lt hwords ω
  -- Bound `cost ≤ T_tot q S.size`.
  have hcost_le : cost ≤ T_tot q S.size := by
    have hbt : societyBranchTime θ₁ θ₂ T₁ T₂ T_sm d_sm q S.size ≤
        18 * T₁ q S.size + 18 * T₂ (uOfQ q) S.size + smallCap q := by
      unfold societyBranchTime
      split_ifs with hthr
      · simp only [uOfQ]; wr_omega
      · have hlt : S.size < limOfQ q := by
          simp only [limOfQ, uOfQ]
          wr_omega
        have hle := le_maxPrefix (f := fSm) (q := q) hlt
        dsimp only [smallCap, fSm] at hle ⊢
        wr_omega
    dsimp only [T_tot, uOfQ] at hbt ⊢
    wr_omega
  refine ⟨out, cost, hrun, hans, ?_, fun k => ?_⟩
  · exact le_trans (Nat.cast_le.mpr hcost_le) (hK_bound S.size)
  · exact le_trans (Nat.cast_le.mpr hcost_le) (hC_bound q S.size k)

end MinorDecomp
