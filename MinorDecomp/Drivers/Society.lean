module

public import MinorDecomp.Drivers.Contracts
public import MinorDecomp.Drivers.SocietySmall
public import WordRAM.Sep.CostSpec
import WordRAM.Sep.Tactic
import WordRAM.Sep.Entry
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# The driver `Society` for Theorem 2.2

This file implements the single deterministic driver `Society(G, Ω, q)` of Algorithm 3 (Section 8)
and the proof of Theorem 2.2 (Section 12), reading `q :: S.encode` at run time on words of at
least `wordSize c` bits for one fixed constant `c` independent of `q`, linking the module contracts
`CrookedPathsContract` (Lemma 12.1), `CylinderContract` (Lemma 8.1), and the exhaustive-search
fallback `SmallSocietyContract`. `MinorDecomp/Drivers/SocietyNonRec.lean` compiles this program
without recursion to prove `theorem_2_2_of_contracts`.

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

Procedure `0` (`societyTop`) dispatches between the two branches:
1. It calls `"soc:main"` (`societyMain`), which runs the two capped-evaluation threshold testers
   and, when both pass, runs `CrookedPaths` and (on a miss) `Cylinder`, returning `out.length ≥ 1`.
   If either threshold test fails, `"soc:main"` returns `0` with the input `q :: S.encode` intact.
2. When `"soc:main"` returns `0`, procedure `0` calls `"soc:small"` (`societySmall`,
   `MinorDecomp/Drivers/SocietySmall.lean`), which zeroes its polynomial scratch region and calls
   `SmallSociety`.

Main results:
* `societyEntrySpec`, `runsTo_of_meets_societyEntry`: entry specification and run extraction for
  procedure `0`, including the output-length bound `out.length ≤ T q S`.
* `societyMain`, `societyMainSpec`, `societyMain_meets`, `runs_of_meets_societyMain`: the
  large-input driver returning `0` below threshold.
* `societyTop`, `societyTop_meets`: procedure `0` dispatching between `societyMain` and
  `societySmall`.
* `societyMod`, `societyMods`, `societyProg`: the single deterministic linked word-RAM program
  `Society(G, Ω, q)` for all `q ≥ 4`.
* `societyTop_runsToD`, `society_run_of_parts`: halting run, output-length bound, and call-stack
  depth bound at every word size `w ≥ wordSize c (q :: S.encode)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Entry specification on `q :: S.encode` -/

/-- Entry specification for procedure `0` of the single society algorithm on input `q :: S.encode`
(`4 ≤ q`, `S.IsValid`) at word size `w`, with step budget `T q S`, word-size side condition
`Fit q S`, and output-length bound `out.length ≤ T q S`. -/
def societyEntrySpec (w : ℕ) (Fit : ℕ → Society → Prop) (T : ℕ → Society → ℕ) :
    Spec (ℕ × Society) where
  pre := fun (q, S) args =>
    ⌜args = [(q :: S.encode).length] ∧ 4 ≤ q ∧ S.IsValid ∧ Fit q S⌝ * $ (T q S : ℤ) *
    (Assn.list 0 (q :: S.encode) * Assn.free (q :: S.encode).length (2 ^ w - (q :: S.encode).length))
  post := fun (q, S) _ v =>
    ⨆ out : List ℕ, ⌜v = out.length ∧ out.length ≤ T q S ∧ IsSocietyAnswer q S out⌝ *
      Assn.list 0 out

/-- From `Meets w p 0 (societyEntrySpec w Fit T)` to `RunsTo` on any `q ≥ 4` and valid society `S`
satisfying `Fit q S` whose input `q :: S.encode` fits in words of size `w`. -/
theorem runsTo_of_meets_societyEntry {w : ℕ} {p : Program} {Fit : ℕ → Society → Prop}
    {T : ℕ → Society → ℕ} (hp : Meets w p 0 (societyEntrySpec w Fit T))
    {q : ℕ} {S : Society} (hq : 4 ≤ q) (hS : S.IsValid) (hFit : Fit q S)
    (hlen : (q :: S.encode).length < 2 ^ w) (hwords : ∀ x ∈ q :: S.encode, x < 2 ^ w)
    (ω : ℕ → Bool) :
    ∃ out cost, RunsTo w p (q :: S.encode) ω out cost ∧ IsSocietyAnswer q S out ∧
      cost ≤ T q S + 2 ∧ out.length ≤ T q S := by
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
  obtain ⟨⟨hv, hout_le, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const (q :: S.encode).length] + k + 1, ?_, hgood, ?_, hout_le⟩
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

/-! ## Specification and run extraction for `societyMain` -/

/-- Postcondition branches of `societyMain`:
* `some out` (large input, both threshold tests passed): returns `v = out.length ≥ 1` with
  `out.length ≤ T q S`, `IsSocietyAnswer q S out`, `¬ Small q S`, and `Assn.list 0 out`.
* `none` (small input, a threshold test failed): returns `v = 0` with `Small q S`, keeping
  `q :: S.encode` at address `0` and owning dirty scratch `Assn.block len (2 ^ w - len)`. -/
def societyMainPost (w : ℕ) (T : ℕ → Society → ℕ) (Small : ℕ → Society → Prop)
    (q : ℕ) (S : Society) (v : ℕ) : Option (List ℕ) → Assn
  | some out =>
      ⌜v = out.length ∧ 1 ≤ v ∧ out.length ≤ T q S ∧ IsSocietyAnswer q S out ∧ ¬ Small q S⌝ *
      Assn.list 0 out
  | none =>
      ⌜v = 0 ∧ Small q S⌝ *
      (Assn.list 0 (q :: S.encode) *
        Assn.block (q :: S.encode).length (2 ^ w - (q :: S.encode).length))

/-- Specification of `societyMain`: same precondition as `societyEntrySpec` (with the large-branch
time `T q S`), returning either the length `≥ 1` of a society answer written at address `0`, or `0`
when a threshold test fails (`Small q S`) with `q :: S.encode` intact and scratch owned as a dirty
block. -/
def societyMainSpec (w : ℕ) (Fit : ℕ → Society → Prop) (T : ℕ → Society → ℕ)
    (Small : ℕ → Society → Prop) : Spec (ℕ × Society) where
  pre := fun (q, S) args =>
    ⌜args = [(q :: S.encode).length] ∧ 4 ≤ q ∧ S.IsValid ∧ Fit q S⌝ * $ (T q S : ℤ) *
    (Assn.list 0 (q :: S.encode) * Assn.free (q :: S.encode).length (2 ^ w - (q :: S.encode).length))
  post := fun (q, S) _ v =>
    ⨆ res : Option (List ℕ), societyMainPost w T Small q S v res

private theorem noDebt_societyMainPost (w : ℕ) (T : ℕ → Society → ℕ)
    (Small : ℕ → Society → Prop) (q : ℕ) (S : Society) (v : ℕ) (res : Option (List ℕ)) :
    Assn.NoDebt (societyMainPost w T Small q S v res) := by
  cases res with
  | some out => exact (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)
  | none => exact (Assn.noDebt_pure _).mul ((Assn.noDebt_list _ _).mul (Assn.noDebt_block _ _))

/-- Run of `"soc:main"` from the initial state on input `q :: S.encode`: given
`Meets w p f (societyMainSpec w Fit T Small)`, the body of procedure `f` runs from
`startState [(q :: S.encode).length] (initMem (q :: S.encode)) 0`, returns `0` exactly when
`Small q S` holds, and costs at most `T q S + 2`. -/
theorem runs_of_meets_societyMain {w : ℕ} {p : Program} {f : ℕ}
    {Fit : ℕ → Society → Prop} {T : ℕ → Society → ℕ} {Small : ℕ → Society → Prop}
    (hp : Meets w p f (societyMainSpec w Fit T Small))
    {q : ℕ} {S : Society} (hq : 4 ≤ q) (hS : S.IsValid) (hFit : Fit q S)
    (hlen : (q :: S.encode).length < 2 ^ w) (hwords : ∀ x ∈ q :: S.encode, x < 2 ^ w)
    (ω : ℕ → Bool) :
    ∃ body o st' cost,
      p.procs[f]? = some body ∧
      Runs w p ω body (startState [(q :: S.encode).length] (initMem (q :: S.encode)) 0) o st' cost ∧
      (o.value = 0 ↔ Small q S) ∧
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
      (societyMainSpec w Fit T Small).pre (q, S) [(q :: S.encode).length]) h (T q S) :=
    Assn.pure_mul_apply.mpr
      ⟨rfl, Assn.pure_credits_apply.mpr ⟨⟨rfl, hq, hS, hFit⟩, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq'⟩, -, -, -, -, hk⟩ :=
    (ht (q, S) [(q :: S.encode).length]).runs
      (fun _ _ => Assn.noDebt_iSup (noDebt_societyMainPost w T Small q S _))
      (st := startState [(q :: S.encode).length] (initMem (q :: S.encode)) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, -, hpost, -⟩ := hq'
  obtain ⟨res, hres⟩ := (Assn.iSup_apply _ _ _).mp hpost
  refine ⟨body, o, st', k, hproc, hrun, ?_, by wr_omega⟩
  cases res with
  | some out =>
    obtain ⟨⟨-, hge1, -, -, hnsm⟩, -⟩ := Assn.pure_mul_apply.mp hres
    exact ⟨fun h0 => absurd h0 (by wr_omega), fun hsm => absurd hsm hnsm⟩
  | none =>
    obtain ⟨⟨h0, hsm⟩, -⟩ := Assn.pure_mul_apply.mp hres
    exact ⟨fun _ => hsm, fun _ => h0⟩

/-! ## The large-input driver `societyMain` -/

/-- Heap space needed by `societyMain` after the two threshold tests: `T₁ q N + T₂ (2q - 2) N`
when both thresholds are met, and `0` otherwise. -/
def societyMainSpace (θ₁ θ₂ : ℕ → ℕ) (T₁ T₂ : ℕ → ℕ → ℕ) (q N : ℕ) : ℕ :=
  if θ₁ q ≤ N ∧ θ₂ (2 * q - 2) ≤ N then
    T₁ q N + T₂ (2 * q - 2) N
  else
    0

/-- Step cost of `societyMain` after the two threshold tests. -/
def societyMainTime (θ₁ θ₂ : ℕ → ℕ) (T₁ T₂ : ℕ → ℕ → ℕ) (q N : ℕ) : ℕ :=
  if θ₁ q ≤ N ∧ θ₂ (2 * q - 2) ≤ N then
    18 * T₁ q N + 18 * T₂ (2 * q - 2) N
  else
    0

/-- Total step budget of `societyMain` as used in `societyMain_meets`. -/
def societyMainBudget (θ₁ θ₂ : ℕ → ℕ) (T_f1 T_f2 T₁ T₂ : ℕ → ℕ → ℕ) (q N : ℕ) : ℕ :=
  T_f1 q N + T_f2 (2 * q - 2) N + societyMainTime θ₁ θ₂ T₁ T₂ q N + 200

/-- Branch-dependent heap space across `societyMain` and `societySmall`. -/
def societyBranchSpace (θ₁ θ₂ : ℕ → ℕ) (T₁ T₂ : ℕ → ℕ → ℕ) (d_sm q N : ℕ) : ℕ :=
  if θ₁ q ≤ N ∧ θ₂ (2 * q - 2) ≤ N then
    T₁ q N + T₂ (2 * q - 2) N
  else
    smallSocietySpace d_sm q N

/-- The large-input driver `societyMain`, reading `q :: S.encode` from memory at address `0`:
1. Reads `q := mem[0]`, `n := mem[1]`, `m := mem[2]`, sets `sz := n + m`, `sLen := len - 1`,
   `u := q + q - 2`.
2. Runs the capped-evaluation threshold testers `cpFitsP(q, sz, len)` and `cylFitsP(u, sz, h1)`.
3. If both thresholds hold (`ok = ok1 * ok2 ≠ 0`), calls `CrookedPaths(q, 1, sLen, h2)`; on a hit
   (`outLen > 0`) writes tag `0` at address `0` and copies the transaction to address `1`; on a miss
   calls `Cylinder(u, 1, sLen, h3)`, writes tag `1` at address `0` and copies the rendition to
   address `1`. Returns `outLen + 1`.
4. Otherwise (`ok = 0`, input below threshold), returns `0` without calling `SmallSociety`. -/
wram_def societyMain (cpFitsP cylFitsP cpP cylP copyUpP : ℕ) (len) {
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
    return 0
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

/-! ### Restoring full-memory block ownership on the `v = 0` return path -/

private theorem list_mem_dom {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ}
    (hl : Assn.list a l h c) {b : ℕ} (hlo : a ≤ b) (hhi : b < a + l.length) : h b ≠ none := by
  induction l generalizing a h c with
  | nil => simp at hhi; wr_omega
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, -, rfl, -, ⟨rfl, -⟩, h₂'⟩ := hl
    by_cases hba : b = a
    · subst hba; simp [Heap.union_apply, Heap.single]
    · rw [Heap.union_apply_of_none (Heap.single_apply_of_ne hba)]
      exact ih h₂' (by wr_omega) (by simp only [List.length_cons] at hhi; wr_omega)

/-- Raw postcondition of `societyMain` before restoring `Assn.block len (2 ^ w - len)` in the
`none` branch. -/
private def societyMainRawPost (T : ℕ → Society → ℕ) (Small : ℕ → Society → Prop)
    (q : ℕ) (S : Society) (v : ℕ) : Option (List ℕ) → Assn
  | some out =>
      ⌜v = out.length ∧ 1 ≤ v ∧ out.length ≤ T q S ∧ IsSocietyAnswer q S out ∧ ¬ Small q S⌝ *
      Assn.list 0 out
  | none =>
      ⌜v = 0 ∧ Small q S⌝ * Assn.list 0 (q :: S.encode)

private def societyMainRawSpec (w : ℕ) (Fit : ℕ → Society → Prop) (T : ℕ → Society → ℕ)
    (Small : ℕ → Society → Prop) : Spec (ℕ × Society) where
  pre := (societyMainSpec w Fit T Small).pre
  post := fun (q, S) _ v => ⨆ res : Option (List ℕ), societyMainRawPost T Small q S v res

/-- When a procedure's precondition owns the entire addressable memory `[0, 2 ^ w)` as
`Assn.list 0 (q :: S.encode) * Assn.free len (2 ^ w - len)`, no address `< 2 ^ w` can belong to the
frame heap, so any postcondition branch that preserves `Assn.list 0 (q :: S.encode)` also owns
`Assn.block len (2 ^ w - len)`. -/
private theorem societyMain_restore_block {w : ℕ} {p : Program} {f : ℕ}
    {Fit : ℕ → Society → Prop} {T : ℕ → Society → ℕ} {Small : ℕ → Society → Prop}
    (hFit_len : ∀ q S, Fit q S → (q :: S.encode).length ≤ 2 ^ w)
    (hm : Meets w p f (societyMainRawSpec w Fit T Small)) :
    Meets w p f (societyMainSpec w Fit T Small) := by
  obtain ⟨body, hproc, ht⟩ := hm
  refine ⟨body, hproc, fun ⟨q, S⟩ args => ?_⟩
  intro st ω h hf cr hpre hd hin hok hwok
  -- Extract that `h` covers every address `< 2 ^ w`, so `hf` is empty below `2 ^ w`.
  have hhf_none : ∀ a < 2 ^ w, hf a = none := by
    obtain ⟨-, hpre1⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨⟨-, -, -, hFit⟩, hmem_all⟩ := Assn.pure_credits_apply.mp hpre1
    have hlen_le : (q :: S.encode).length ≤ 2 ^ w := hFit_len q S hFit
    obtain ⟨ha, hb, ca, cb, -, rfl, -, hlist, hfree⟩ := hmem_all
    intro a ha_lt
    have hmem_dom : (ha.union hb) a ≠ none := by
      rcases Nat.lt_or_ge a (q :: S.encode).length with hlt | hge
      · have h1 : ha a ≠ none := list_mem_dom hlist (Nat.zero_le a) (by simpa using hlt)
        intro hnone
        exact h1 (Heap.union_eq_none.mp hnone).1
      · have h2 : hb a ≠ none :=
          list_mem_dom hfree hge (by rw [List.length_replicate]; wr_omega)
        intro hnone
        exact h2 (Heap.union_eq_none.mp hnone).2
    rcases hd a with hnone | hnone
    · exact absurd hnone hmem_dom
    · exact hnone
  obtain ⟨-, hpre1⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨-, -, -, hFit⟩, -⟩ := Assn.pure_credits_apply.mp hpre1
  have hlen_le : (q :: S.encode).length ≤ 2 ^ w := hFit_len q S hFit
  obtain ⟨o, st', k, h', c', hrun, hpost, hd', hin', hok', hk⟩ :=
    (ht (q, S) args) st ω h hf cr hpre hd hin hok hwok
  obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hp', hgc⟩ := hpost
  obtain ⟨res, hres⟩ := (Assn.iSup_apply _ _ _).mp hp'
  cases res with
  | some out =>
    refine ⟨o, st', k, h₁.union h₂, c₁ + c₂, hrun, ?_, hd', hin', hok', hk⟩
    refine ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, ?_, hgc⟩
    exact (Assn.iSup_apply _ _ _).mpr ⟨some out, hres⟩
  | none =>
    obtain ⟨⟨hv0, hsm⟩, hlist0⟩ := Assn.pure_mul_apply.mp hres
    have hc1 : c₁ = 0 := Assn.list_credits hlist0
    have hin1 : h₁.In st'.mem := ((Heap.in_union hd12).mp ((Heap.in_union hd').mp hin').1).1
    have hinf : hf.In st'.mem := ((Heap.in_union hd').mp hin').2
    have hok1 : h₁.AddrOk w := (Heap.addrOk_union.mp hok').1
    -- Construct the owned block over `[len, 2 ^ w)` from `st'.mem`.
    let rest : List ℕ :=
      (List.range (2 ^ w - (q :: S.encode).length)).map fun i =>
        st'.mem ((q :: S.encode).length + i)
    have hrest_len : rest.length = 2 ^ w - (q :: S.encode).length := by simp [rest]
    have hrest_at : ListAt st'.mem (q :: S.encode).length rest := by
      intro i hi
      simp only [rest, List.getElem_map, List.getElem_range]
    obtain ⟨hblk, hblk_list, hblk_in, hblk_ok⟩ :=
      Assn.exists_list_of_listAt (w := w) hrest_at (by rw [hrest_len]; wr_omega)
    have hblk_assn : Assn.block (q :: S.encode).length (2 ^ w - (q :: S.encode).length) hblk 0 :=
      Assn.list_le_block hrest_len hblk 0 hblk_list
    have hd1b : h₁.Disjoint hblk := by
      intro a
      by_cases ha : h₁ a = none
      · exact Or.inl ha
      · right
        by_contra hb
        have h1d := Assn.list_dom hlist0 ha
        have hbd := Assn.list_dom hblk_list hb
        wr_omega
    have hd1b_f : (h₁.union hblk).Disjoint hf := by
      intro a
      by_cases ha : (h₁.union hblk) a = none
      · exact Or.inl ha
      · right
        have hlt : a < 2 ^ w := by
          rcases Option.ne_none_iff_exists'.mp ha with ⟨v, hv⟩
          exact (Heap.addrOk_union.mpr ⟨hok1, hblk_ok⟩) a v hv
        exact hhf_none a hlt
    have hin1b_f : ((h₁.union hblk).union hf).In st'.mem :=
      (Heap.in_union hd1b_f).mpr ⟨(Heap.in_union hd1b).mpr ⟨hin1, hblk_in⟩, hinf⟩
    have hok1b : (h₁.union hblk).AddrOk w := Heap.addrOk_union.mpr ⟨hok1, hblk_ok⟩
    refine ⟨o, st', k, h₁.union hblk, c₁ + c₂, hrun, ?_, hd1b_f, hin1b_f, hok1b, hk⟩
    refine ⟨h₁.union hblk, Heap.empty, 0, c₁ + c₂, Heap.disjoint_empty_right _,
      by simp, by simp, ?_, ?_⟩
    · refine (Assn.iSup_apply _ _ _).mpr ⟨none, Assn.pure_mul_apply.mpr ⟨⟨hv0, hsm⟩, ?_⟩⟩
      exact ⟨h₁, hblk, 0, 0, hd1b, rfl, rfl, hc1 ▸ hlist0, hblk_assn⟩
    · have : 0 ≤ c₂ := hgc
      change 0 ≤ c₁ + c₂
      wr_omega

private theorem societyMain_meets_raw {w dF₁ dF₂ : ℕ} {θ₁ θ₂ : ℕ → ℕ}
    {T_f1 T_f2 T₁ T₂ : ℕ → ℕ → ℕ} {p : Program}
    {f cpFitsP cylFitsP cpP cylP copyUpP : ℕ}
    (hp : p.procs[f]? = some (societyMain cpFitsP cylFitsP cpP cylP copyUpP))
    (hcpFits : Meets w p cpFitsP (thresholdFitsSpec w θ₁ dF₁ T_f1))
    (hcylFits : Meets w p cylFitsP (thresholdFitsSpec w θ₂ dF₂ T_f2))
    (hcp : Meets w p cpP (crookedPathsSpec w T₁))
    (hcyl : Meets w p cylP (cylinderSpec w T₂))
    (hcopy : Meets w p copyUpP ((copyUpBlockSpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (societyMainRawSpec w
      (fun q S =>
        (q :: S.encode).length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
          societyMainSpace θ₁ θ₂ T₁ T₂ q S.size + 2 < 2 ^ w)
      (fun q S =>
        T_f1 q S.size + T_f2 (2 * q - 2) S.size +
          societyMainTime θ₁ θ₂ T₁ T₂ q S.size + 200)
      (fun q S => S.size < max (θ₁ q) (θ₂ (2 * q - 2)))) := by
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
  -- Split free memory into `fitsSpace₁ + (fitsSpace₂ + mainSpace)` and remainder
  wr_set bSp := societyMainSpace θ₁ θ₂ T₁ T₂ q S.size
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
    have hnsm : ¬ S.size < max (θ₁ q) (θ₂ (2 * q - 2)) := by wr_omega
    have hbSp_eq : bSp = T₁ q S.size + T₂ (2 * q - 2) S.size := by
      simp [bSp, societyMainSpace, hthr]
    have hbTm_eq : societyMainTime θ₁ θ₂ T₁ T₂ q S.size =
        18 * T₁ q S.size + 18 * T₂ (2 * q - 2) S.size := by
      simp [societyMainTime, hthr]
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
        sep_exists (some (0 :: T.encode))
        dsimp only [societyMainRawPost]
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
        sep_exists (some (1 :: R.encode))
        dsimp only [societyMainRawPost]
        rw [Assn.list_cons]
        sep_entail
        · exact (Assn.noDebt_credits (by wr_omega)).mul
            ((Assn.noDebt_free _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))
        · refine Or.inr ⟨R, hR1, hR2, ?_, rfl⟩
          rwa [show 18 * (2 * q - 2) + 4 = 36 * q - 32 by wr_omega] at hR3
  · -- Small-input branch (`ok = 0`): at least one threshold fails; return `0`
    have hsm : S.size < max (θ₁ q) (θ₂ (2 * q - 2)) := by
      by_contra h
      have h1t : θ₁ q ≤ S.size := by wr_omega
      have h2t : θ₂ (2 * q - 2) ≤ S.size := by wr_omega
      simp only [h1t, h2t, ↓reduceIte, mul_one] at hok
      wr_omega
    sep_run
    sep_exists (none : Option (List ℕ))
    dsimp only [societyMainRawPost]
    rw [Assn.list_cons]
    sep_entail
    exact (Assn.noDebt_credits (by wr_omega)).mul
      ((Assn.noDebt_free _ _).mul ((Assn.noDebt_block _ _).mul (Assn.noDebt_free _ _)))

/-- Verification of `societyMain` meeting `societyMainSpec` at any procedure index `f`, returning
either a society answer of length `≥ 1` at address `0` or `0` when
`S.size < max (θ₁ q) (θ₂ (2 * q - 2))` with `q :: S.encode` intact and full dirty scratch owned. -/
theorem societyMain_meets {w dF₁ dF₂ : ℕ} {θ₁ θ₂ : ℕ → ℕ}
    {T_f1 T_f2 T₁ T₂ : ℕ → ℕ → ℕ} {p : Program}
    {f cpFitsP cylFitsP cpP cylP copyUpP : ℕ}
    (hp : p.procs[f]? = some (societyMain cpFitsP cylFitsP cpP cylP copyUpP))
    (hcpFits : Meets w p cpFitsP (thresholdFitsSpec w θ₁ dF₁ T_f1))
    (hcylFits : Meets w p cylFitsP (thresholdFitsSpec w θ₂ dF₂ T_f2))
    (hcp : Meets w p cpP (crookedPathsSpec w T₁))
    (hcyl : Meets w p cylP (cylinderSpec w T₂))
    (hcopy : Meets w p copyUpP ((copyUpBlockSpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (societyMainSpec w
      (fun q S =>
        (q :: S.encode).length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
          societyMainSpace θ₁ θ₂ T₁ T₂ q S.size + 2 < 2 ^ w)
      (fun q S =>
        T_f1 q S.size + T_f2 (2 * q - 2) S.size +
          societyMainTime θ₁ θ₂ T₁ T₂ q S.size + 200)
      (fun q S => S.size < max (θ₁ q) (θ₂ (2 * q - 2)))) :=
  societyMain_restore_block (fun _ _ h => by wr_omega)
    (societyMain_meets_raw hp hcpFits hcylFits hcp hcyl hcopy)

/-! ## Procedure `0`: `societyTop` -/

/-- Top entry procedure `0`: calls `mainP(len)`; returns its result if nonzero (large input),
and otherwise calls `smallP(len)` (small input) and returns its result. -/
wram_def societyTop (mainP smallP : ℕ) (len) {
  x := mainP(len)
  if x {
    return x
  } else {
    y := smallP(len)
    return y
  }
}

/-- Verification of `societyTop` meeting `societyEntrySpec` with combined time
`TM q S + (if Small q S then TS q S else 0) + 20`. -/
theorem societyTop_meets {w : ℕ} {p : Program} {f mainP smallP : ℕ}
    {FitM FitS : ℕ → Society → Prop} {TM TS : ℕ → Society → ℕ}
    {Small : ℕ → Society → Prop} [∀ q S, Decidable (Small q S)]
    (hp : p.procs[f]? = some (societyTop mainP smallP))
    (hmain : Meets w p mainP (societyMainSpec w FitM TM Small))
    (hsmall : Meets w p smallP (societySmallSpec w FitS TS)) :
    Meets w p f (societyEntrySpec w
      (fun q S => FitM q S ∧ (Small q S → FitS q S))
      (fun q S => TM q S + (if Small q S then TS q S else 0) + 20)) := by
  sep_enter ⟨q, S⟩ with hq hvalid hfitM hfitS_imp
  sep_step from (q, S)
  cases res with
  | some out =>
    dsimp only [societyMainPost]
    sep_norm
    sep_step -- if x (else branch closed automatically since 1 ≤ x)
    sep_run
  | none =>
    dsimp only [societyMainPost]
    sep_norm
    sep_step -- if x (then branch closed automatically since x = 0)
    have hfitS : FitS q S := hfitS_imp (by assumption)
    have hite : (if Small q S then TS q S else 0) = TS q S := by
      simp only [show Small q S by assumption, ↓reduceIte]
    sep_step from (q, S) with hlen_sm hans_sm
    sep_run

/-! ## Linking `Society` with the three contract modules -/

/-- The driver module containing `"society"` (entry point, procedure `0`), `"soc:main"`,
`"soc:small"`, `"fill"`, and `"copyUp"`. -/
def societyMod (d_sm : ℕ) (entryCP fitsCP entryCyl fitsCyl entrySmall : String) : Module String :=
  ⟨[("society", fun idx => societyTop (idx "soc:main") (idx "soc:small")),
    ("soc:main", fun idx =>
      societyMain (idx ("cp:" ++ fitsCP)) (idx ("cyl:" ++ fitsCyl))
        (idx ("cp:" ++ entryCP)) (idx ("cyl:" ++ entryCyl))
        (idx "copyUp")),
    ("soc:small", fun idx =>
      societySmall d_sm (idx ("sm:" ++ entrySmall)) (idx "fill") (idx "copyUp")),
    ("fill", fun _ => WordRAM.Std.fill),
    ("copyUp", fun _ => copyUp)]⟩

theorem societyMod_noRand (d_sm : ℕ) (entryCP fitsCP entryCyl fitsCyl entrySmall : String) :
    (societyMod d_sm entryCP fitsCP entryCyl fitsCyl entrySmall).NoRand := by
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

private lemma local_ne_cp {s : String} (hs : s ∈ ["society", "soc:main", "soc:small", "fill", "copyUp"])
    (a : String) : s ≠ "cp:" ++ a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    (intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl)

private lemma local_ne_cyl {s : String} (hs : s ∈ ["society", "soc:main", "soc:small", "fill", "copyUp"])
    (a : String) : s ≠ "cyl:" ++ a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    (intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl)

private lemma local_ne_sm {s : String} (hs : s ∈ ["society", "soc:main", "soc:small", "fill", "copyUp"])
    (a : String) : s ≠ "sm:" ++ a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    (intro h; have hl := congrArg String.toList h; simp [String.toList_append] at hl)

/-- The linked module list of `Society(G, Ω, q)`: `"society"` is procedure `0`. -/
def societyMods (d_sm : ℕ) (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    (mCP mCyl mSmall : Module String) : List (Module String) :=
  [societyMod d_sm entryCP fitsCP entryCyl fitsCyl entrySmall,
    renameModule ("cp:" ++ ·) mCP,
    renameModule ("cyl:" ++ ·) mCyl,
    renameModule ("sm:" ++ ·) mSmall]

/-- The single linked program `Society(G, Ω, q)`. -/
def societyProg (d_sm : ℕ) (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    (mCP mCyl mSmall : Module String) : Program :=
  link (societyMods d_sm entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall)

theorem societyMods_names_nodup (d_sm : ℕ) (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    {mCP mCyl mSmall : Module String}
    (h1 : mCP.names.Nodup) (h2 : mCyl.names.Nodup) (h3 : mSmall.names.Nodup) :
    (linkNames (societyMods d_sm entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall)).Nodup := by
  have hln : linkNames (societyMods d_sm entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall) =
      (["society", "soc:main", "soc:small", "fill", "copyUp"] ++ mCP.names.map ("cp:" ++ ·)) ++
      (mCyl.names.map ("cyl:" ++ ·) ++ mSmall.names.map ("sm:" ++ ·)) := by
    simp [linkNames, linkProcs, societyMods, societyMod, renameModule, Module.names, List.map_map]
    rfl
  rw [hln]
  have hnd0 : (["society", "soc:main", "soc:small", "fill", "copyUp"] : List String).Nodup := by
    decide
  have hnd1 : (mCP.names.map ("cp:" ++ ·)).Nodup := h1.map (prefix_injective "cp:")
  have hnd2 : (mCyl.names.map ("cyl:" ++ ·)).Nodup := h2.map (prefix_injective "cyl:")
  have hnd3 : (mSmall.names.map ("sm:" ++ ·)).Nodup := h3.map (prefix_injective "sm:")
  have hnd01 :
      (["society", "soc:main", "soc:small", "fill", "copyUp"] ++ mCP.names.map ("cp:" ++ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨hnd0, hnd1, fun x hx y hy => ?_⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact local_ne_cp hx a
  have hnd23 : (mCyl.names.map ("cyl:" ++ ·) ++ mSmall.names.map ("sm:" ++ ·)).Nodup := by
    refine List.nodup_append.mpr ⟨hnd2, hnd3, fun x hx y hy => ?_⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact cyl_ne_sm a b
  refine List.nodup_append.mpr ⟨hnd01, hnd23, fun x hx y hy => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact local_ne_cyl hx b
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact local_ne_sm hx b
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact cp_ne_cyl a b
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact cp_ne_sm a b

theorem societyProg_isDeterministic (d_sm : ℕ) (entryCP fitsCP entryCyl fitsCyl entrySmall : String)
    {mCP mCyl mSmall : Module String}
    (h1 : mCP.NoRand) (h2 : mCyl.NoRand) (h3 : mSmall.NoRand) :
    (societyProg d_sm entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall).IsDeterministic := by
  refine link_isDeterministic fun m hm => ?_
  simp only [societyMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact societyMod_noRand d_sm entryCP fitsCP entryCyl fitsCyl entrySmall
  · exact renameModule_noRand ("cp:" ++ ·) h1
  · exact renameModule_noRand ("cyl:" ++ ·) h2
  · exact renameModule_noRand ("sm:" ++ ·) h3

/-! ## Call-stack depth bound for `societyTop` -/

private theorem fill_noCalls : ∀ f, ¬ WordRAM.Std.fill.Calls f := by
  intro f hf
  simp [WordRAM.Std.fill, Stmt.Calls, Wram.calls_forRange] at hf

private theorem copyUp_noCalls : ∀ f, ¬ copyUp.Calls f := by
  intro f hf
  simp [copyUp, Stmt.Calls, Wram.calls_forRange] at hf

private theorem societySmall_depthOk {w d_sm D_sm : ℕ} {p : Program} {ω : ℕ → Bool}
    {smallP smP fillP copyUpP : ℕ}
    (hsmall_proc : p.procs[smallP]? = some (societySmall d_sm smP fillP copyUpP))
    (hfill_proc : p.procs[fillP]? = some WordRAM.Std.fill)
    (hcopy_proc : p.procs[copyUpP]? = some copyUp)
    (hsm_depth : ∀ r args st, Wram.DepthOk w p ω D_sm (.call r smP args) st) :
    ∀ r args st, Wram.DepthOk w p ω (D_sm + 2) (.call r smallP args) st := by
  intro r args st
  refine Wram.DepthOk.call fun _ body _ hproc => ?_
  rw [hsmall_proc, Option.some.injEq] at hproc
  subst hproc
  refine Wram.DepthOk.of_calls fun f hf r' args' st' => ?_
  simp only [societySmall, Stmt.Calls, Wram.calls_forRange, false_or, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · refine (Wram.DepthOk.call (d := 0) fun _ b _ hb => ?_).mono (by omega)
    rw [hfill_proc, Option.some.injEq] at hb
    subst hb
    exact Wram.DepthOk.of_noCalls fill_noCalls
  · exact (hsm_depth r' args' st').mono (by omega)
  · refine (Wram.DepthOk.call (d := 0) fun _ b _ hb => ?_).mono (by omega)
    rw [hcopy_proc, Option.some.injEq] at hb
    subst hb
    exact Wram.DepthOk.of_noCalls copyUp_noCalls

/-- Call-stack depth bound for `societyTop`: a halting run of procedure `0` on `q :: S.encode`
uses at most `TM q S + (D_sm + 4)` stack frames, combining the step-count depth bound for
`societyMain` (`runs_of_meets_societyMain`, `DepthOk.of_runs`) with the constant depth bound
`D_sm` for the acyclic small-input search (`societySmall_depthOk`). -/
theorem societyTop_runsToD {w d_sm D_sm : ℕ} {p : Program}
    {mainP smallP smP fillP copyUpP : ℕ}
    {FitM : ℕ → Society → Prop} {TM : ℕ → Society → ℕ} {Small : ℕ → Society → Prop}
    (hproc0 : p.procs[0]? = some (societyTop mainP smallP))
    (hsmall_proc : p.procs[smallP]? = some (societySmall d_sm smP fillP copyUpP))
    (hfill_proc : p.procs[fillP]? = some WordRAM.Std.fill)
    (hcopy_proc : p.procs[copyUpP]? = some copyUp)
    (hmain : Meets w p mainP (societyMainSpec w FitM TM Small))
    (hsm_depth : ∀ (ω : ℕ → Bool) r args st, Wram.DepthOk w p ω D_sm (.call r smP args) st)
    {q : ℕ} {S : Society} (hq : 4 ≤ q) (hS : S.IsValid) (hFitM : FitM q S)
    (hlen : (q :: S.encode).length < 2 ^ w) (hwords : ∀ x ∈ q :: S.encode, x < 2 ^ w)
    {ω : ℕ → Bool} {out : List ℕ} {cost : ℕ}
    (hrun : RunsTo w p (q :: S.encode) ω out cost) :
    RunsToD w p (TM q S + (D_sm + 4)) (q :: S.encode) ω out cost := by
  obtain ⟨mainBody, o, st', k, hmain_p, hmain_run, -, hk⟩ :=
    runs_of_meets_societyMain hmain hq hS hFitM hlen hwords ω
  rw [show TM q S + (D_sm + 4) = (TM q S + (D_sm + 3)) + 1 by omega]
  refine Wram.runsToD_of_depthOk hproc0 ?_ hrun
  unfold societyTop
  refine Wram.DepthOk.seq ?_ fun _ _ _ => ?_
  · refine (Wram.DepthOk.call fun vs body hargs hproc => ?_).mono
      (by omega : (TM q S + 2) + 1 ≤ TM q S + (D_sm + 3))
    simp only [evalArgs, Expr.eval, Option.some.injEq] at hargs
    subst hargs
    rw [hmain_p, Option.some.injEq] at hproc
    subst hproc
    have hst : { startState [(q :: S.encode).length] (initMem (q :: S.encode)) 0 with
        regs := fun i =>
          [(startState [(q :: S.encode).length] (initMem (q :: S.encode)) 0).regs 0].getD i 0 } =
        startState [(q :: S.encode).length] (initMem (q :: S.encode)) 0 := by
      simp [startState]
    rw [hst]
    exact Wram.DepthOk.of_runs hmain_run hk
  · refine Wram.DepthOk.cond fun v _ => ?_
    split_ifs
    · refine Wram.DepthOk.seq ?_ fun _ _ _ => Wram.DepthOk.of_noCalls (by simp [Stmt.Calls])
      exact (societySmall_depthOk hsmall_proc hfill_proc hcopy_proc (hsm_depth ω) _ _ _).mono
        (by omega)
    · exact Wram.DepthOk.of_noCalls (by simp [Stmt.Calls])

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

/-- Shared run, output-length, and call-stack depth lemma for `societyProg` at every word size
`w ≥ wordSize c (q :: S.encode)`, taking the unpacked components of `CrookedPathsContract` and
`CylinderContract` together with `SmallSocietyContract`. -/
theorem society_run_of_parts
    {T₁ : ℕ → ℕ → ℕ} {θ₁ : ℕ → ℕ} {d₁ dF₁ : ℕ} {T_f1 : ℕ → ℕ → ℕ}
    (hT₁_al : AlmostLinear T₁) (hθ₁_comp : Computable θ₁) (hTf1_al : AlmostLinear T_f1)
    (hT₁_poly : ∀ q N, 4 ≤ q → θ₁ q ≤ N → T₁ q N ≤ (N + 2) ^ d₁)
    {mCP : Module String} {entryCP fitsCP : String}
    (hCP_nr : mCP.NoRand) (hCP_nd : mCP.names.Nodup)
    (hCP_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mCP.Placed p idx →
      Meets w p (idx entryCP) (crookedPathsSpec w T₁) ∧
      Meets w p (idx fitsCP) (thresholdFitsSpec w θ₁ dF₁ T_f1))
    {T₂ : ℕ → ℕ → ℕ} {θ₂ : ℕ → ℕ} {d₂ dF₂ : ℕ} {T_f2 : ℕ → ℕ → ℕ}
    (hT₂_al : AlmostLinear T₂) (hθ₂_comp : Computable θ₂) (hTf2_al : AlmostLinear T_f2)
    (hT₂_poly : ∀ u N, 4 ≤ u → θ₂ u ≤ N → T₂ u N ≤ (N + 2) ^ d₂)
    {mCyl : Module String} {entryCyl fitsCyl : String}
    (hCyl_nr : mCyl.NoRand) (hCyl_nd : mCyl.names.Nodup)
    (hCyl_meets : ∀ (w : ℕ) (p : Program) (idx : String → ℕ), mCyl.Placed p idx →
      Meets w p (idx entryCyl) (cylinderSpec w T₂) ∧
      Meets w p (idx fitsCyl) (thresholdFitsSpec w θ₂ dF₂ T_f2))
    (hSmall : SmallSocietyContract) :
    ∃ (c E : ℕ) (T_tot : ℕ → ℕ → ℕ) (P : Program),
      AlmostLinear T_tot ∧ P.IsDeterministic ∧
      ∀ (q : ℕ), 4 ≤ q → ∀ (S : Society), S.IsValid → ∀ (ω : ℕ → Bool) (w : ℕ),
        wordSize c (q :: S.encode) ≤ w →
        ∃ out cost,
          RunsTo w P (q :: S.encode) ω out cost ∧
          RunsToD w P (societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + E)
            (q :: S.encode) ω out cost ∧
          IsSocietyAnswer q S out ∧
          cost ≤ T_tot q S.size ∧
          out.length ≤ T_tot q S.size := by
  obtain ⟨d_sm, T_sm, hTsm_comp, mSmall, entrySmall, hSm_nr, hSm_nd, hSm_e, hSm_meets,
    D_sm, hSm_depth⟩ := hSmall
  -- Fixed word-size constant `c` independent of `q`.
  let D : ℕ := max (2 * (dF₁ + 1)) (max (2 * (dF₂ + 1)) (max (2 * (d_sm + 1)) (max d₁ d₂)))
  let c : ℕ := D + 1
  -- Computable cap for the small-society branch (depends only on `q`).
  let fSm : ℕ → ℕ → ℕ := societySmallTime d_sm T_sm
  have hfSm_comp : Computable₂ fSm := by
    have hsp : Computable₂ (smallSocietySpace d_sm) := by
      unfold smallSocietySpace
      have harg : Computable₂ (fun q n : ℕ => q + n + 2) :=
        Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp Computable.fst Computable.snd)
          (Computable.const 2)
      exact (computable_pow_const (d_sm + 1)).comp harg
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hTsm_comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 56) hsp))
      (Computable.const 200)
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
  -- Overall almost-linear time bound covering all branches + 222 overhead.
  let T_tot : ℕ → ℕ → ℕ := fun q N =>
    T_f1 q N + T_f2 (uOfQ q) N + 18 * T₁ q N + 18 * T₂ (uOfQ q) N + smallCap q + 222
  have hT_tot_al : AlmostLinear T_tot := by
    have h1 : AlmostLinear T_f1 := hTf1_al
    have h2 : AlmostLinear (fun q N => T_f2 (uOfQ q) N) := hTf2_al.comp_param huOfQ_comp
    have h3 : AlmostLinear (fun q N => 18 * T₁ q N) := hT₁_al.const_mul 18
    have h4 : AlmostLinear (fun q N => 18 * T₂ (uOfQ q) N) :=
      (hT₂_al.comp_param huOfQ_comp).const_mul 18
    have h5 : AlmostLinear (fun q _ => smallCap q) := AlmostLinear.of_computable_const hsmallCap_comp
    have h6 : AlmostLinear (fun (_ : ℕ) (_ : ℕ) => 222) := AlmostLinear.const 222
    exact ((((h1.add h2).add h3).add h4).add h5).add h6
  -- The single linked deterministic program `P`.
  let mods := societyMods d_sm entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall
  let P := societyProg d_sm entryCP fitsCP entryCyl fitsCyl entrySmall mCP mCyl mSmall
  have hP_det : P.IsDeterministic :=
    societyProg_isDeterministic d_sm entryCP fitsCP entryCyl fitsCyl entrySmall hCP_nr hCyl_nr hSm_nr
  have hnd : (linkNames mods).Nodup :=
    societyMods_names_nodup d_sm entryCP fitsCP entryCyl fitsCyl entrySmall hCP_nd hCyl_nd hSm_nd
  have hpl_soc : (societyMod d_sm entryCP fitsCP entryCyl fitsCyl entrySmall).Placed P (linkIndex mods) :=
    link_placed hnd (by first | mem_step | simp [mods, societyMods])
  have hpl_cp : mCP.Placed P (linkIndex mods ∘ ("cp:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by first | mem_step | simp [mods, societyMods]))
  have hpl_cyl : mCyl.Placed P (linkIndex mods ∘ ("cyl:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by first | mem_step | simp [mods, societyMods]))
  have hpl_sm : mSmall.Placed P (linkIndex mods ∘ ("sm:" ++ ·)) :=
    placed_of_renameModule (link_placed hnd (by first | mem_step | simp [mods, societyMods]))
  have hproc0 : P.procs[0]? = some (societyTop (linkIndex mods "soc:main")
      (linkIndex mods "soc:small")) := by
    have hidx0 : linkIndex mods "society" = 0 := rfl
    rw [← hidx0]
    exact hpl_soc.get (n := "society")
      (b := fun idx => societyTop (idx "soc:main") (idx "soc:small"))
      (by first | mem_step | simp [societyMod])
  have hmain_proc : P.procs[linkIndex mods "soc:main"]? = some (societyMain
      (linkIndex mods ("cp:" ++ fitsCP)) (linkIndex mods ("cyl:" ++ fitsCyl))
      (linkIndex mods ("cp:" ++ entryCP)) (linkIndex mods ("cyl:" ++ entryCyl))
      (linkIndex mods "copyUp")) :=
    hpl_soc.get (n := "soc:main")
      (b := fun idx => societyMain (idx ("cp:" ++ fitsCP)) (idx ("cyl:" ++ fitsCyl))
        (idx ("cp:" ++ entryCP)) (idx ("cyl:" ++ entryCyl)) (idx "copyUp"))
      (by first | mem_step | simp [societyMod])
  have hsmall_proc : P.procs[linkIndex mods "soc:small"]? = some (societySmall d_sm
      (linkIndex mods ("sm:" ++ entrySmall)) (linkIndex mods "fill")
      (linkIndex mods "copyUp")) :=
    hpl_soc.get (n := "soc:small")
      (b := fun idx => societySmall d_sm (idx ("sm:" ++ entrySmall)) (idx "fill") (idx "copyUp"))
      (by first | mem_step | simp [societyMod])
  have hfill_proc : P.procs[linkIndex mods "fill"]? = some WordRAM.Std.fill :=
    hpl_soc.get (n := "fill") (b := fun _ => WordRAM.Std.fill) (by first | mem_step | simp [societyMod])
  have hcopy_proc : P.procs[linkIndex mods "copyUp"]? = some copyUp :=
    hpl_soc.get (n := "copyUp") (b := fun _ => copyUp) (by first | mem_step | simp [societyMod])
  refine ⟨c, D_sm + 4, T_tot, P, hT_tot_al, hP_det, fun q hq S hS ω w hw => ?_⟩
  let inp : List ℕ := q :: S.encode
  have hc_pos : 1 ≤ c := by wr_omega
  have hD_ge : 2 ≤ D := by wr_omega
  -- Bound the active-branch space below `2 ^ w`.
  let M : ℕ := inp.length + inp.foldr max 0 + 2
  have hM_ge6 : 6 ≤ M := by
    have hlenS := society_encode_length S
    have hlen_inp : inp.length = S.encode.length + 1 := rfl
    wr_omega
  have hM_pow_lt : M ^ c < 2 ^ w :=
    lt_of_lt_of_le (pow_lt_two_pow_wordSize hc_pos inp)
      (Nat.pow_le_pow_right (by wr_omega) hw)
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
  have hFitAll : inp.length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
      societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size + 2 < 2 ^ w := by
    have hsum : inp.length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
        societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size + 2 ≤ 6 * M ^ D := by wr_omega
    have h6 : 6 * M ^ D ≤ M ^ c := by
      calc 6 * M ^ D ≤ M * M ^ D := Nat.mul_le_mul_right _ hM_ge6
        _ = M ^ (D + 1) := by rw [pow_succ']
    exact lt_of_le_of_lt (le_trans hsum h6) hM_pow_lt
  have hFitTop :
      (inp.length + fitsSpace dF₁ q S.size + fitsSpace dF₂ (2 * q - 2) S.size +
        societyMainSpace θ₁ θ₂ T₁ T₂ q S.size + 2 < 2 ^ w) ∧
      (S.size < max (θ₁ q) (θ₂ (2 * q - 2)) →
        inp.length + smallSocietySpace d_sm q S.size + 2 < 2 ^ w) := by
    constructor
    · have hle : societyMainSpace θ₁ θ₂ T₁ T₂ q S.size ≤
          societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size := by
        unfold societyMainSpace societyBranchSpace
        split_ifs <;> wr_omega
      wr_omega
    · intro hsm
      have hnot : ¬ (θ₁ q ≤ S.size ∧ θ₂ (2 * q - 2) ≤ S.size) := by wr_omega
      have heq : societyBranchSpace θ₁ θ₂ T₁ T₂ d_sm q S.size =
          smallSocietySpace d_sm q S.size := by
        simp [societyBranchSpace, hnot]
      wr_omega
  have hlen_lt : inp.length < 2 ^ w := by wr_omega
  have hwords : ∀ x ∈ inp, x < 2 ^ w := fun x hx => by
    have hxm : x ≤ M := le_trans (le_foldr_max_of_mem' hx) (by wr_omega)
    have hMc : M ≤ M ^ c := le_trans (by simp : M ≤ M ^ 1) (Nat.pow_le_pow_right (by wr_omega) hc_pos)
    exact lt_of_le_of_lt (le_trans hxm hMc) hM_pow_lt
  -- Instantiate `societyTop_meets` at `w` and extract the run and call-stack depth bound.
  have hcp_w := hCP_meets w P (linkIndex mods ∘ ("cp:" ++ ·)) hpl_cp
  have hcyl_w := hCyl_meets w P (linkIndex mods ∘ ("cyl:" ++ ·)) hpl_cyl
  have hsm_w := hSm_meets w P (linkIndex mods ∘ ("sm:" ++ ·)) hpl_sm
  have hcopy_w := copyUpBlock_meets (w := w) hcopy_proc
  have hmain_w := societyMain_meets (w := w) hmain_proc hcp_w.2 hcyl_w.2 hcp_w.1 hcyl_w.1 hcopy_w
  have hsmall_w := societySmall_meets (w := w) hsmall_proc hsm_w
    (fillBlock_meets (w := w) hfill_proc) hcopy_w
  have hmeets := societyTop_meets (w := w) hproc0 hmain_w hsmall_w
  obtain ⟨out, cost, hrun, hans, hcost, hout_le⟩ :=
    runsTo_of_meets_societyEntry hmeets hq hS hFitTop hlen_lt hwords ω
  have hrunD : RunsToD w P (societyMainBudget θ₁ θ₂ T_f1 T_f2 T₁ T₂ q S.size + (D_sm + 4))
      inp ω out cost :=
    societyTop_runsToD hproc0 hsmall_proc hfill_proc hcopy_proc hmain_w
      (fun ω' r args st => hSm_depth w P (linkIndex mods ∘ ("sm:" ++ ·)) ω' r args st hpl_sm)
      hq hS hFitTop.1 hlen_lt hwords hrun
  -- Bound `cost ≤ T_tot q S.size` and `out.length ≤ T_tot q S.size`.
  have hmt : societyMainTime θ₁ θ₂ T₁ T₂ q S.size ≤
      18 * T₁ q S.size + 18 * T₂ (uOfQ q) S.size := by
    unfold societyMainTime
    split_ifs <;> simp only [uOfQ] <;> wr_omega
  have hst : (if S.size < max (θ₁ q) (θ₂ (2 * q - 2)) then
      societySmallTime d_sm T_sm q S.size else 0) ≤ smallCap q := by
    split_ifs with hsm
    · have hlt : S.size < limOfQ q := by
        simp only [limOfQ, uOfQ]
        wr_omega
      exact le_maxPrefix (f := fSm) (q := q) hlt
    · exact Nat.zero_le _
  have hcost_le : cost ≤ T_tot q S.size := by
    dsimp only [T_tot, uOfQ] at hmt hst ⊢
    wr_omega
  have hout_tot : out.length ≤ T_tot q S.size := by
    dsimp only [T_tot, uOfQ] at hmt hst ⊢
    wr_omega
  exact ⟨out, cost, hrun, hrunD, hans, hcost_le, hout_tot⟩

end MinorDecomp
