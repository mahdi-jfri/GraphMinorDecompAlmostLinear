module

public import MinorDecomp.Lean.Contract
public import MinorDecomp.Society.LinkedBag
public import MinorDecomp.Wram.ComponentsOff
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 8.2(a) — Linear-time word-RAM algorithm from `LeanContract`

This file implements and verifies the linear-time word-RAM algorithm for **Lemma 8.2(a)**
(Section 8, "Shortcuts at small boundaries") assuming
`LeanContract` (`MinorDecomp/Lean/Contract.lean`):

> Given a graph `K`, a vertex set `Ω` and a positive integer `k`, find a vertex set `R` containing
> `Ω` such that every component off `R` has fewer than `k` neighbours. Any at most `k` vertices of
> `R` have disjoint paths to distinct vertices of `Ω`, allowing length zero. The time is linear for
> fixed `k`.

Following the proof step by step:
1. `emitCliqueInner`, `emitCliqueEdges`, `emitJoinInner`, `emitJoinEdges`, `emitAugGraph`: write
   `(augCliqueGraph K Ω k).encode` at the heap pointer `hp` in `O(K.m + k² + k · |Ω| + 1)` steps.
2. Call the `k`-lean tree decomposition module from `LeanContract` on `augCliqueGraph K Ω k`,
   obtaining `D.encode` for a `k`-lean decomposition `D` in
   `C(k) · (K.n + k + 1) + C' · (K.m + k(k-1)/2 + k · |Ω| + 1)` steps.
3. `scanOneBag`, `findCliqueBag`: scan the bags of `D.encode` in `O(D.encode.length + 1)` steps
   using a `k`-word timestamp array (never cleared between bags) to locate the unique bag `t*`
   containing all `k` fresh vertices `{K.n, …, K.n + k - 1}`.
4. `extractBagMarks`: scan `D.bags[t*]` once to write the `K.n`-word mark array `M_R` with
   `Wram.markSet M_R = (R : Set ℕ)` where `R = D.bag t* \ freshClique K.n k` satisfies
   `IsLinkedBag K Ω.toFinset R k` by `linkedBag_of_isLean`.

The main theorem `lemma_8_2_a_algo` packages the whole routine as one deterministic linkable
`Module String` for all `k ≥ 1` (with `k` read at run time) whose running time is
`tLb k * (K.size + 1)` with computable `tLb`. -/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Pure flat-encoding helpers for `augCliqueGraph` -/

/-- Flatten a list of pairs `(u, v)` into `[u₁, v₁, u₂, v₂, …]`. -/
def flatPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun p => [p.1, p.2]

theorem length_flatPairs (ps : List (ℕ × ℕ)) : (flatPairs ps).length = ps.length + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [flatPairs, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    wr_omega

theorem flatPairs_append (ps qs : List (ℕ × ℕ)) :
    flatPairs (ps ++ qs) = flatPairs ps ++ flatPairs qs := by
  simp [flatPairs, List.flatMap_append]

theorem graph_encode_eq_flatPairs (G : Graph) :
    G.encode = [G.n, G.m] ++ flatPairs G.edges := by
  rfl

/-- Flat edges from vertex `n + i` to `n + i + 1, …, n + i + t`. -/
def cliqueRowFlat (n i t : ℕ) : List ℕ :=
  (List.range t).flatMap fun s => [n + i, n + i + 1 + s]

theorem length_cliqueRowFlat (n i t : ℕ) : (cliqueRowFlat n i t).length = t + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [cliqueRowFlat, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    wr_omega

theorem cliqueRowFlat_succ (n i t : ℕ) :
    cliqueRowFlat n i (t + 1) = cliqueRowFlat n i t ++ [n + i, n + i + 1 + t] := by
  simp [cliqueRowFlat, List.range_succ, List.flatMap_append]

theorem cliqueRowFlat_eq_flatPairs (n i k : ℕ) :
    cliqueRowFlat n i (k - (i + 1)) =
      flatPairs (((List.range k).drop (i + 1)).map fun j => (n + i, n + j)) := by
  have hdrop : (List.range k).drop (i + 1) = (List.range (k - (i + 1))).map (fun s => i + 1 + s) := by
    refine List.ext_getElem (by simp) fun s hs _ => ?_
    simp only [List.getElem_drop, List.getElem_range, List.getElem_map]
  rw [hdrop, List.map_map]
  simp only [cliqueRowFlat, flatPairs, List.flatMap_map, Function.comp_def]
  congr 1; funext s; simp only [Nat.add_assoc]

/-- Prefix of `cliqueEdges` for rows `0, …, r - 1`. -/
def cliquePrefix (n k r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i =>
    ((List.range k).drop (i + 1)).map fun j => (n + i, n + j)

theorem cliquePrefix_zero (n k : ℕ) : cliquePrefix n k 0 = [] := rfl

theorem cliquePrefix_succ (n k r : ℕ) :
    cliquePrefix n k (r + 1) =
      cliquePrefix n k r ++ (((List.range k).drop (r + 1)).map fun j => (n + r, n + j)) := by
  simp [cliquePrefix, List.range_succ, List.flatMap_append]

theorem cliquePrefix_full (n k : ℕ) : cliquePrefix n k k = cliqueEdges n k := rfl

/-- Flat join edges from `v` to the first `p` elements of `Ω`. -/
def joinRowFlat (v : ℕ) (Ω : List ℕ) : List ℕ :=
  Ω.flatMap fun u => [v, u]

theorem length_joinRowFlat (v : ℕ) (Ω : List ℕ) :
    (joinRowFlat v Ω).length = Ω.length + Ω.length := by
  induction Ω with
  | nil => rfl
  | cons u us ih =>
    simp only [joinRowFlat, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    wr_omega

theorem joinRowFlat_take_succ (v : ℕ) {Ω : List ℕ} {p : ℕ} (hp : p < Ω.length) :
    joinRowFlat v (Ω.take (p + 1)) = joinRowFlat v (Ω.take p) ++ [v, Ω[p]] := by
  rw [joinRowFlat, joinRowFlat, List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some,
    List.flatMap_append]
  simp

theorem joinRowFlat_eq_flatPairs (v : ℕ) (Ω : List ℕ) :
    joinRowFlat v Ω = flatPairs (Ω.map fun u => (v, u)) := by
  simp [joinRowFlat, flatPairs, List.flatMap_map]

/-- Prefix of `joinEdges` for fresh vertices `0, …, r - 1`. -/
def joinPrefix (n : ℕ) (Ω : List ℕ) (r : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i => Ω.map fun u => (n + i, u)

theorem joinPrefix_zero (n : ℕ) (Ω : List ℕ) : joinPrefix n Ω 0 = [] := rfl

theorem joinPrefix_succ (n : ℕ) (Ω : List ℕ) (r : ℕ) :
    joinPrefix n Ω (r + 1) = joinPrefix n Ω r ++ Ω.map fun u => (n + r, u) := by
  simp [joinPrefix, List.range_succ, List.flatMap_append]

theorem joinPrefix_full (n k : ℕ) (Ω : List ℕ) : joinPrefix n Ω k = joinEdges n k Ω := rfl

private lemma list_set_two {xs ys : List ℕ} {a b : ℕ} {k : ℕ}
    (hk : k + 2 ≤ ys.length) (hxs : xs.length = k) :
    ((xs ++ ys.drop k).set k a).set (k + 1) b = (xs ++ [a, b]) ++ ys.drop (k + 2) := by
  refine List.ext_getElem (by simp [hxs]; wr_omega) fun i hi _ => ?_
  simp only [List.length_set, List.length_append, List.length_drop, hxs] at hi
  by_cases hi1 : i = k + 1
  · subst hi1
    rw [List.getElem_set_self, List.getElem_append_left (by simp [hxs]),
      List.getElem_append_right (by wr_omega)]
    simp [hxs]
  · rw [List.getElem_set_ne (by wr_omega)]
    by_cases hi0 : i = k
    · subst hi0
      rw [List.getElem_set_self, List.getElem_append_left (by simp [hxs]),
        List.getElem_append_right (by wr_omega)]
      simp [hxs]
    · rw [List.getElem_set_ne (by wr_omega)]
      by_cases hilt : i < k
      · rw [List.getElem_append_left (by wr_omega),
          List.getElem_append_left (by simp [hxs]; wr_omega),
          List.getElem_append_left (by wr_omega)]
      · rw [List.getElem_append_right (by wr_omega), List.getElem_drop,
          List.getElem_append_right (by simp [hxs]; wr_omega), List.getElem_drop]
        congr 1; simp [hxs]; wr_omega

/-! ## Step 1: Emitting `(augCliqueGraph K Ω k).encode` -/

/-- Emit edges `(n + i, n + j)` for `j = i + 1, …, k - 1` into `dst`. Returns new cursor. -/
wram_def emitCliqueInner (n, i, k, dst) {
  len := k - (i + 1)
  for t in 0 .. len {
    mem[dst + t + t] := n + i
    mem[dst + t + t + 1] := n + i + 1 + t
  }
  return dst + len + len
}

def emitCliqueInnerSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (n, i, k, ys) args => ⨆ dst : ℕ,
    ⌜args = [n, i, k, dst] ∧ i < k ∧ ys.length = (k - (i + 1)) + (k - (i + 1)) ∧
      n + k < 2 ^ w ∧ dst + ys.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dst ys
  post := fun (n, i, k, _) args v => ⨆ dst : ℕ,
    ⌜args = [n, i, k, dst] ∧ v = dst + (k - (i + 1)) + (k - (i + 1))⌝ *
    Assn.list dst (cliqueRowFlat n i (k - (i + 1)))

theorem emitCliqueInner_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some emitCliqueInner) :
    Meets w p f ((emitCliqueInnerSpec w).withCost fun x _ => 45 * (x.2.2.1 - (x.2.1 + 1)) + 25) := by
  sep_enter ⟨n, i, k, ys⟩ with hik hys hnk hdst hw1
  sep_step -- len := k - (i + 1)
  subst hlen
  sep_for fun t => ⟨[n, i, k, dst, k - (i + 1), t], t ≤ k - (i + 1),
      35 * (k - (i + 1) - t) + 10,
      [Assn.list dst (cliqueRowFlat n i t ++ ys.drop (t + t))]⟩
  · have hcl : (cliqueRowFlat n i t).length = t + t := length_cliqueRowFlat n i t
    have hlen : (cliqueRowFlat n i t ++ ys.drop (t + t)).length = ys.length := by
      rw [List.length_append, hcl, List.length_drop]; wr_omega
    sep_run
    rw [cliqueRowFlat_succ, list_set_two (by wr_omega) hcl, show t + t + 2 = t + 1 + (t + 1) by wr_omega]
  · rw [show k - (i + 1) + (k - (i + 1)) = ys.length from hys.symm, List.drop_length, List.append_nil]
    sep_run

/-- Emit all `k * (k - 1) / 2` edges of `cliqueEdges n k` into `dst`. Returns new cursor. -/
wram_def emitCliqueEdges (innerP : ℕ) (n, k, dst) {
  pos := dst
  i := 0
  while i < k {
    pos := innerP(n, i, k, pos)
    i := i + 1
  }
  return pos
}

def emitCliqueEdgesSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (n, k, ys) args => ⨆ dst : ℕ,
    ⌜args = [n, k, dst] ∧ ys.length = (flatPairs (cliqueEdges n k)).length ∧
      n + k < 2 ^ w ∧ dst + ys.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dst ys
  post := fun (n, k, _) args v => ⨆ dst : ℕ,
    ⌜args = [n, k, dst] ∧ v = dst + (flatPairs (cliqueEdges n k)).length⌝ *
    Assn.list dst (flatPairs (cliqueEdges n k))

private lemma cliquePrefix_length_le {n k r : ℕ} (hr : r ≤ k) :
    (cliquePrefix n k r).length ≤ (cliqueEdges n k).length := by
  have hrange : List.range k = List.range r ++ (List.range k).drop r := by
    conv_lhs => rw [← List.take_append_drop r (List.range k)]
    rw [List.take_range, Nat.min_eq_left hr]
  have h : cliqueEdges n k = cliquePrefix n k r ++
      ((List.range k).drop r).flatMap (fun i => ((List.range k).drop (i + 1)).map fun j => (n + i, n + j)) := by
    unfold cliqueEdges cliquePrefix
    rw [← List.flatMap_append, ← hrange]
  rw [h, List.length_append]; wr_omega

private lemma list_prepend_nil_top (a : ℕ) (xs : List ℕ) :
    Assn.list a xs = Assn.list a [] * Assn.list a xs := by
  simp [Assn.list_nil]

theorem emitCliqueEdges_meets {w : ℕ} {p : Program} {f innerP : ℕ}
    (hp : p.procs[f]? = some (emitCliqueEdges innerP))
    (hinner : Meets w p innerP
      ((emitCliqueInnerSpec w).withCost fun x _ => 45 * (x.2.2.1 - (x.2.1 + 1)) + 25)) :
    Meets w p f ((emitCliqueEdgesSpec w).withCost fun x _ => (45 * x.2.1 + 55) * x.2.1 + 30) := by
  sep_enter ⟨n, k, ys⟩ with hys hnk hdst hw1
  sep_apply list_prepend_nil_top dst ys
  sep_run -- pos := dst; i := 0
  sep_while (fun (i : ℕ) => (⟨[n, k, dst, dst + (flatPairs (cliquePrefix n k i)).length, i],
      i ≤ k, (45 * k + 55) * (k - i) + 10,
      [Assn.list dst (flatPairs (cliquePrefix n k i)),
       Assn.list (dst + (flatPairs (cliquePrefix n k i)).length)
         (ys.drop (flatPairs (cliquePrefix n k i)).length)]⟩ : SInv))
    (fun i => k - i) from 0 with i
  · have hik : i < k := hcond
    have hpre_le : (flatPairs (cliquePrefix n k i)).length ≤ ys.length := by
      rw [hys, length_flatPairs, length_flatPairs]
      have := cliquePrefix_length_le (n := n) (k := k) hik.le; wr_omega
    have hsucc_le : (flatPairs (cliquePrefix n k (i + 1))).length ≤ ys.length := by
      rw [hys, length_flatPairs, length_flatPairs]
      have := cliquePrefix_length_le (n := n) (k := k) (by wr_omega : i + 1 ≤ k); wr_omega
    have hstep_len : (flatPairs (cliquePrefix n k (i + 1))).length =
        (flatPairs (cliquePrefix n k i)).length + ((k - (i + 1)) + (k - (i + 1))) := by
      simp only [cliquePrefix_succ, flatPairs_append, List.length_append, length_flatPairs,
        List.length_map, List.length_drop, List.length_range]
    let dlen := (flatPairs (cliquePrefix n k i)).length
    let slen := (k - (i + 1)) + (k - (i + 1))
    have hsplit : ys.drop dlen = (ys.drop dlen).take slen ++ ys.drop (dlen + slen) := by
      rw [← List.drop_drop, List.take_append_drop]
    have htake_len : ((ys.drop dlen).take slen).length = slen := by
      rw [List.length_take, List.length_drop]; wr_omega
    sep_apply (congrArg (Assn.list (dst + dlen)) hsplit)
    sep_apply Assn.list_append (dst + dlen) ((ys.drop dlen).take slen) (ys.drop (dlen + slen))
    sep_step -- pos := innerP(n, i, k, pos)
    rw [cliqueRowFlat_eq_flatPairs]
    sep_apply (Assn.list_append dst (flatPairs (cliquePrefix n k i))
      (flatPairs (((List.range k).drop (i + 1)).map fun j => (n + i, n + j)))).symm
    rw [← flatPairs_append, ← cliquePrefix_succ]
    sep_step -- i := i + 1
  · have hik : i = k := by wr_omega
    subst hik
    rw [cliquePrefix_full, ← hys, List.drop_length]
    sep_run
  · simp only [cliquePrefix_zero, flatPairs, List.flatMap_nil, List.length_nil, Nat.add_zero,
      List.drop_zero]
    sep_entail

/-- Emit join edges `(v, u)` for `u ∈ Ω` into `dst`. Returns `dst + 2 * omLen`. -/
wram_def emitJoinInner (v, om, omLen, dst) {
  for p in 0 .. omLen {
    mem[dst + p + p] := v
    mem[dst + p + p + 1] := mem[om + p]
  }
  return dst + omLen + omLen
}

def emitJoinInnerSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (v, Ω, ys) args => ⨆ (om : ℕ) (dst : ℕ),
    ⌜args = [v, om, Ω.length, dst] ∧ ys.length = Ω.length + Ω.length ∧
      v < 2 ^ w ∧ dst + ys.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list om Ω * Assn.list dst ys
  post := fun (v, Ω, _) args ret => ⨆ (om : ℕ) (dst : ℕ),
    ⌜args = [v, om, Ω.length, dst] ∧ ret = dst + Ω.length + Ω.length⌝ *
    Assn.list om Ω * Assn.list dst (joinRowFlat v Ω)

theorem emitJoinInner_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some emitJoinInner) :
    Meets w prog f ((emitJoinInnerSpec w).withCost fun x _ => 45 * x.2.1.length + 25) := by
  sep_enter ⟨v, Ω, ys⟩ with hys hv hdst hw1
  sep_for fun p => ⟨[v, om, Ω.length, dst, p], p ≤ Ω.length, 35 * (Ω.length - p) + 10,
      [Assn.list om Ω, Assn.list dst (joinRowFlat v (Ω.take p) ++ ys.drop (p + p))]⟩
  · have hjl : (joinRowFlat v (Ω.take p)).length = p + p := by
      rw [length_joinRowFlat, List.length_take, Nat.min_eq_left hhi.le]
    have hlen : (joinRowFlat v (Ω.take p) ++ ys.drop (p + p)).length = ys.length := by
      rw [List.length_append, hjl, List.length_drop]; wr_omega
    sep_run
    rw [joinRowFlat_take_succ v hhi, list_set_two (by wr_omega) hjl,
      show p + p + 2 = p + 1 + (p + 1) by wr_omega]
  · rw [List.take_length, show Ω.length + Ω.length = ys.length from hys.symm,
      List.drop_length, List.append_nil]
    sep_run

/-- Emit all `k * Ω.length` edges of `joinEdges n k Ω` into `dst`. Returns new cursor. -/
wram_def emitJoinEdges (innerP : ℕ) (n, k, om, omLen, dst) {
  pos := dst
  i := 0
  while i < k {
    pos := innerP(n + i, om, omLen, pos)
    i := i + 1
  }
  return pos
}

def emitJoinEdgesSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (n, k, Ω, ys) args => ⨆ (om : ℕ) (dst : ℕ),
    ⌜args = [n, k, om, Ω.length, dst] ∧ ys.length = (flatPairs (joinEdges n k Ω)).length ∧
      n + k < 2 ^ w ∧ dst + ys.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list om Ω * Assn.list dst ys
  post := fun (n, k, Ω, _) args ret => ⨆ (om : ℕ) (dst : ℕ),
    ⌜args = [n, k, om, Ω.length, dst] ∧ ret = dst + (flatPairs (joinEdges n k Ω)).length⌝ *
    Assn.list om Ω * Assn.list dst (flatPairs (joinEdges n k Ω))

private lemma length_joinPrefix (n : ℕ) (Ω : List ℕ) (r : ℕ) :
    (joinPrefix n Ω r).length = r * Ω.length := by
  induction r with
  | zero => simp [joinPrefix]
  | succ r ih => rw [joinPrefix_succ, List.length_append, ih, List.length_map]; ring

theorem emitJoinEdges_meets {w : ℕ} {p : Program} {f innerP : ℕ}
    (hp : p.procs[f]? = some (emitJoinEdges innerP))
    (hinner : Meets w p innerP ((emitJoinInnerSpec w).withCost fun x _ => 45 * x.2.1.length + 25)) :
    Meets w p f ((emitJoinEdgesSpec w).withCost fun x _ =>
      (45 * x.2.2.1.length + 55) * x.2.1 + 30) := by
  sep_enter ⟨n, k, Ω, ys⟩ with hys hnk hdst hw1
  sep_apply list_prepend_nil_top dst ys
  sep_run
  sep_while (fun (i : ℕ) => (⟨[n, k, om, Ω.length, dst,
      dst + (flatPairs (joinPrefix n Ω i)).length, i],
      i ≤ k, (45 * Ω.length + 55) * (k - i) + 10,
      [Assn.list om Ω,
       Assn.list dst (flatPairs (joinPrefix n Ω i)),
       Assn.list (dst + (flatPairs (joinPrefix n Ω i)).length)
         (ys.drop (flatPairs (joinPrefix n Ω i)).length)]⟩ : SInv))
    (fun i => k - i) from 0 with i
  · have hik : i < k := hcond
    have hpre_le : (flatPairs (joinPrefix n Ω i)).length ≤ ys.length := by
      rw [hys, length_flatPairs, length_flatPairs, length_joinPrefix, length_joinEdges]
      have : i * Ω.length ≤ k * Ω.length := Nat.mul_le_mul_right _ hik.le
      wr_omega
    have hsucc_le : (flatPairs (joinPrefix n Ω (i + 1))).length ≤ ys.length := by
      rw [hys, length_flatPairs, length_flatPairs, length_joinPrefix, length_joinEdges]
      have : (i + 1) * Ω.length ≤ k * Ω.length := Nat.mul_le_mul_right _ hik
      wr_omega
    have hstep_len : (flatPairs (joinPrefix n Ω (i + 1))).length =
        (flatPairs (joinPrefix n Ω i)).length + (Ω.length + Ω.length) := by
      simp only [joinPrefix_succ, flatPairs_append, List.length_append, length_flatPairs,
        List.length_map]
    let dlen := (flatPairs (joinPrefix n Ω i)).length
    let slen := Ω.length + Ω.length
    have hsplit : ys.drop dlen = (ys.drop dlen).take slen ++ ys.drop (dlen + slen) := by
      rw [← List.drop_drop, List.take_append_drop]
    have htake_len : ((ys.drop dlen).take slen).length = slen := by
      rw [List.length_take, List.length_drop]; wr_omega
    sep_apply (congrArg (Assn.list (dst + dlen)) hsplit)
    sep_apply Assn.list_append (dst + dlen) ((ys.drop dlen).take slen) (ys.drop (dlen + slen))
    sep_step -- pos := innerP(n + i, om, omLen, pos)
    rw [joinRowFlat_eq_flatPairs]
    sep_apply (Assn.list_append dst (flatPairs (joinPrefix n Ω i))
      (flatPairs (Ω.map fun u => (n + i, u)))).symm
    rw [← flatPairs_append, ← joinPrefix_succ]
    sep_step -- i := i + 1
  · have hik : i = k := by wr_omega
    subst hik
    rw [joinPrefix_full, ← hys, List.drop_length]
    sep_run
  · simp only [joinPrefix_zero, flatPairs, List.flatMap_nil, List.length_nil, Nat.add_zero,
      List.drop_zero]
    sep_entail

/-- Build `(augCliqueGraph K Ω k).encode` at `dst` and return its length. -/
wram_def emitAugGraph (copyP clqP joinP : ℕ) (g, om, omLen, k, dst) {
  n := mem[g]
  m := mem[g + 1]
  x := copyP(g + 2, dst + 2, m + m)
  p1 := clqP(n, k, dst + 2 + m + m)
  p2 := joinP(n, k, om, omLen, p1)
  mem[dst] := n + k
  mem[dst + 1] := m + (k * (k - 1)) / 2 + k * omLen
  return p2 - dst
}

def emitAugGraphSpec (w : ℕ) : Spec (Graph × List ℕ × ℕ × List ℕ) where
  pre := fun (K, Ω, k, ys) args => ⨆ (g : ℕ) (om : ℕ) (dst : ℕ),
    ⌜args = [g, om, Ω.length, k, dst] ∧ 1 ≤ k ∧
      ys.length = (augCliqueGraph K Ω k).encode.length ∧
      K.n + k < 2 ^ w ∧ k * k < 2 ^ w ∧
      (augCliqueGraph K Ω k).m < 2 ^ w ∧
      g + 2 < 2 ^ w ∧ dst + ys.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list g K.encode * Assn.list om Ω * Assn.list dst ys
  post := fun (K, Ω, k, _) args ret => ⨆ (g : ℕ) (om : ℕ) (dst : ℕ),
    ⌜args = [g, om, Ω.length, k, dst] ∧ ret = (augCliqueGraph K Ω k).encode.length⌝ *
    Assn.list g K.encode * Assn.list om Ω * Assn.list dst (augCliqueGraph K Ω k).encode

def emitAugGraphCost (m omLen k : ℕ) : ℕ :=
  34 * m + (45 * k + 55) * k + (45 * omLen + 55) * k + 140

theorem emitAugGraph_meets {w : ℕ} {p : Program} {f copyP clqP joinP : ℕ}
    (hp : p.procs[f]? = some (emitAugGraph copyP clqP joinP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hclq : Meets w p clqP
      ((emitCliqueEdgesSpec w).withCost fun x _ => (45 * x.2.1 + 55) * x.2.1 + 30))
    (hjoin : Meets w p joinP
      ((emitJoinEdgesSpec w).withCost fun x _ => (45 * x.2.2.1.length + 55) * x.2.1 + 30)) :
    Meets w p f ((emitAugGraphSpec w).withCost fun x _ =>
      emitAugGraphCost x.1.m x.2.1.length x.2.2.1) := by
  sep_enter ⟨K, Ω, k, ys⟩ with hk hys hnk hkk hm' hg2 hdst hw2
  have hKenc : K.encode = [K.n, K.m] ++ flatPairs K.edges := graph_encode_eq_flatPairs K
  have hK'enc : (augCliqueGraph K Ω k).encode =
      [K.n + k, (augCliqueGraph K Ω k).m] ++
      (flatPairs K.edges ++ flatPairs (cliqueEdges K.n k) ++ flatPairs (joinEdges K.n k Ω)) := by
    rw [graph_encode_eq_flatPairs]
    simp only [augCliqueGraph, flatPairs_append]
  have hlen_K' : (augCliqueGraph K Ω k).encode.length =
      2 + (flatPairs K.edges).length + (flatPairs (cliqueEdges K.n k)).length +
      (flatPairs (joinEdges K.n k Ω)).length := by
    rw [hK'enc]; simp [List.length_append]; wr_omega
  have hlenE : (flatPairs K.edges).length = K.m + K.m := length_flatPairs K.edges
  have hlenC : (flatPairs (cliqueEdges K.n k)).length =
      k * (k - 1) / 2 + k * (k - 1) / 2 := by
    rw [length_flatPairs, length_cliqueEdges]
  have hlenJ : (flatPairs (joinEdges K.n k Ω)).length = k * Ω.length + k * Ω.length := by
    rw [length_flatPairs, length_joinEdges]
  -- Split `K.encode` into header `[K.n, K.m]` and `flatPairs K.edges`.
  have hg_split : Assn.list g K.encode = Assn.list g [K.n, K.m] * Assn.list (g + 2) (flatPairs K.edges) := by
    rw [hKenc, Assn.list_append]; rfl
  sep_apply hg_split
  -- Split `ys` into header (2), K edges, clique edges, join edges.
  let l0 := 2
  let l1 := (flatPairs K.edges).length
  let l2 := (flatPairs (cliqueEdges K.n k)).length
  let l3 := (flatPairs (joinEdges K.n k Ω)).length
  have hys_split : Assn.list dst ys =
      Assn.list dst (ys.take 2) *
      Assn.list (dst + 2) ((ys.drop 2).take l1) *
      Assn.list (dst + 2 + l1) ((ys.drop (2 + l1)).take l2) *
      Assn.list (dst + 2 + l1 + l2) (ys.drop (2 + l1 + l2)) := by
    have ht0 : (ys.take 2).length = 2 := by rw [List.length_take]; wr_omega
    have ht1 : ((ys.drop 2).take l1).length = l1 := by rw [List.length_take, List.length_drop]; wr_omega
    have ht2 : ((ys.drop (2 + l1)).take l2).length = l2 := by
      rw [List.length_take, List.length_drop]; wr_omega
    have heq : ys = ys.take 2 ++ (ys.drop 2).take l1 ++ (ys.drop (2 + l1)).take l2 ++
        ys.drop (2 + l1 + l2) := by
      rw [List.append_assoc, List.append_assoc, ← List.drop_drop (i := l2) (j := 2 + l1),
        List.take_append_drop, ← List.drop_drop (i := l1) (j := 2), List.take_append_drop,
        List.take_append_drop]
    conv_lhs => rw [heq]
    rw [Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, ht0, ht1, ht2, Nat.add_assoc]
  have ht0 : (ys.take 2).length = 2 := by rw [List.length_take]; wr_omega
  have ht1 : ((ys.drop 2).take l1).length = l1 := by rw [List.length_take, List.length_drop]; wr_omega
  have ht2 : ((ys.drop (2 + l1)).take l2).length = l2 := by
    rw [List.length_take, List.length_drop]; wr_omega
  have ht3 : (ys.drop (2 + l1 + l2)).length = l3 := by rw [List.length_drop]; wr_omega
  sep_apply hys_split
  have hm'_eq : (augCliqueGraph K Ω k).m = K.m + k * (k - 1) / 2 + k * Ω.length :=
    augCliqueGraph_m K Ω k
  have hk_mul : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
  have hkmul_lt : k * (k - 1) < 2 ^ w := lt_of_le_of_lt hk_mul hkk
  have hkom_lt : k * Ω.length < 2 ^ w := by wr_omega
  sep_step -- n := mem[g]
  have hn_eq : n = K.n := by simpa using hn
  subst hn_eq
  sep_step -- m := mem[g + 1]
  have hm_eq : m = K.m := by simpa using hm
  subst hm_eq
  sep_step from (flatPairs K.edges, (ys.drop 2).take l1) -- copyP
  sep_step from (K.n, k, (ys.drop (2 + l1)).take l2) -- clqP
  sep_step from (K.n, k, Ω, ys.drop (2 + l1 + l2)) -- joinP
  sep_step -- mem[dst] := n + k
  sep_step -- mem[dst + 1] := ...
  have hhdr : ((ys.take 2).set 0 (K.n + k)).set 1 (K.m + k * (k - 1) / 2 + k * Ω.length) =
      [K.n + k, (augCliqueGraph K Ω k).m] := by
    cases h : ys.take 2 with
    | nil => simp [h] at ht0
    | cons a rest =>
      cases rest with
      | nil => simp [h] at ht0
      | cons b rest' =>
        cases rest' with
        | nil => simp [hm'_eq]
        | cons c rest'' => simp [h] at ht0
  rw [hhdr]
  sep_apply hg_split.symm
  have hK'reasm :
      Assn.list dst [K.n + k, (augCliqueGraph K Ω k).m] *
      Assn.list (dst + 2) (flatPairs K.edges) *
      Assn.list (dst + 2 + l1) (flatPairs (cliqueEdges K.n k)) *
      Assn.list (dst + 2 + l1 + l2) (flatPairs (joinEdges K.n k Ω)) =
      Assn.list dst (augCliqueGraph K Ω k).encode := by
    rw [hK'enc, ← List.append_assoc, ← List.append_assoc,
      Assn.list_append, Assn.list_append, Assn.list_append]
    have h2l : ([K.n + k, (augCliqueGraph K Ω k).m] : List ℕ).length = 2 := rfl
    simp only [List.length_append, h2l, l1, l2, ← Nat.add_assoc]
  sep_apply hK'reasm
  sep_run
  simp only [emitAugGraphCost, hlenE]; push_cast; wr_omega

/-! ## Step 2: Scanning `D.encode` to locate the unique bag containing `freshClique n k` -/

/-- Pure state of the timestamp array and count after processing prefix `b.take j`. -/
def scanBagState (n t1 : ℕ) (st0 : List ℕ) (b : List ℕ) : List ℕ × ℕ :=
  b.foldl (fun (st, cnt) u =>
    if n ≤ u then
      if st.getD (u - n) 0 == t1 then (st, cnt)
      else (st.set (u - n) t1, cnt + 1)
    else (st, cnt)) (st0, 0)

theorem scanBagState_take_succ (n t1 : ℕ) (st0 : List ℕ) {b : List ℕ} {j : ℕ} (hj : j < b.length) :
    scanBagState n t1 st0 (b.take (j + 1)) =
      let (st, cnt) := scanBagState n t1 st0 (b.take j)
      let u := b[j]
      if n ≤ u then
        if st.getD (u - n) 0 == t1 then (st, cnt)
        else (st.set (u - n) t1, cnt + 1)
      else (st, cnt) := by
  rw [scanBagState, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.foldl_append]
  rfl

private lemma mem_set_imp {xs : List ℕ} {i v x : ℕ} (hx : x ∈ xs.set i v) : x ∈ xs ∨ x = v := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  rw [List.length_set] at hj
  by_cases hji : j = i
  · subst hji; right; exact List.getElem_set_self hj
  · left; rw [List.getElem_set_ne (Ne.symm hji)]; exact List.getElem_mem hj

/-- Pure correctness of `scanBagState`: given `st0.length = k`, every entry of `st0` strictly below
`t1`, and every `u ∈ b` below `n + k`, `scanBagState` leaves `st'.length = k`, every entry `≤ t1`,
and returns `cnt = (b.toFinset ∩ freshClique n k).card`. -/
theorem scanBagState_spec {n k t1 : ℕ} {st0 b : List ℕ}
    (hst_len : st0.length = k)
    (hst_lt : ∀ x ∈ st0, x < t1)
    (hb_lt : ∀ u ∈ b, u < n + k) :
    let res := scanBagState n t1 st0 b
    res.1.length = k ∧
    (∀ x ∈ res.1, x ≤ t1) ∧
    (∀ idx < k, res.1.getD idx 0 = t1 ↔ n + idx ∈ b) ∧
    res.2 = (b.toFinset ∩ freshClique n k).card := by
  induction b using List.reverseRecOn with
  | nil =>
    refine ⟨hst_len, fun x hx => Nat.le_of_lt (hst_lt x hx), fun idx hidx => ?_, by simp [scanBagState]⟩
    simp only [List.not_mem_nil, iff_false]
    have hmem : st0.getD idx 0 ∈ st0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact List.getElem_mem (by wr_omega)
    exact Nat.ne_of_lt (hst_lt _ hmem)
  | append_singleton bs u ih =>
    have hbs_lt : ∀ v ∈ bs, v < n + k := fun v hv => hb_lt v (by simp [hv])
    have hu_lt : u < n + k := hb_lt u (by simp)
    have hstep : scanBagState n t1 st0 (bs ++ [u]) =
        let res := scanBagState n t1 st0 bs
        if n ≤ u then
          if res.1.getD (u - n) 0 == t1 then (res.1, res.2)
          else (res.1.set (u - n) t1, res.2 + 1)
        else (res.1, res.2) := by
      rw [scanBagState, List.foldl_append]; rfl
    rw [hstep]
    wr_set res := scanBagState n t1 st0 bs
    have hih := ih hbs_lt
    have hlen : res.1.length = k := hih.1
    have hle : ∀ x ∈ res.1, x ≤ t1 := hih.2.1
    have hiff : ∀ idx < k, res.1.getD idx 0 = t1 ↔ n + idx ∈ bs := hih.2.2.1
    have hcard : res.2 = (bs.toFinset ∩ freshClique n k).card := hih.2.2.2
    dsimp only
    by_cases hnu : n ≤ u
    · simp only [hnu, ↓reduceIte]
      have hidx : u - n < k := by wr_omega
      have hadd : n + (u - n) = u := by wr_omega
      by_cases hseen : res.1.getD (u - n) 0 = t1
      · simp only [beq_iff_eq, hseen, ↓reduceIte]
        have hu_bs : u ∈ bs := by rw [← hadd]; exact (hiff (u - n) hidx).mp hseen
        refine ⟨hlen, hle, fun idx hi => ?_, ?_⟩
        · rw [hiff idx hi, List.mem_append, List.mem_singleton]
          exact ⟨Or.inl, fun h => h.elim id (fun heq => heq ▸ hu_bs)⟩
        · rw [hcard]
          congr 1; ext x
          simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_singleton]
          exact ⟨fun ⟨hx, hq⟩ => ⟨Or.inl hx, hq⟩,
            fun ⟨hx, hq⟩ => ⟨hx.elim id (fun heq => heq ▸ hu_bs), hq⟩⟩
      · simp only [beq_iff_eq, hseen, ↓reduceIte]
        have hu_not_bs : u ∉ bs := fun hm => hseen ((hiff (u - n) hidx).mpr (hadd.symm ▸ hm))
        have hlen_set : (res.1.set (u - n) t1).length = k := by rw [List.length_set, hlen]
        refine ⟨hlen_set, ?_, ?_, ?_⟩
        · intro x hx
          rcases mem_set_imp hx with hx' | rfl
          · exact hle x hx'
          · exact le_rfl
        · intro idx hi
          rw [List.mem_append, List.mem_singleton]
          by_cases hiu : idx = u - n
          · subst hiu
            rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_self (by wr_omega)]
            simp [hadd]
          · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (by wr_omega),
              ← List.getD_eq_getElem _ 0 (by wr_omega), hiff idx hi]
            constructor
            · exact Or.inl
            · rintro (hm | heq)
              · exact hm
              · wr_omega
        · have hu_fresh : u ∈ freshClique n k := mem_freshClique_iff.mpr ⟨hnu, hu_lt⟩
          have hnot_mem : u ∉ bs.toFinset ∩ freshClique n k := by
            simp [hu_not_bs]
          have heq_set : (bs ++ [u]).toFinset ∩ freshClique n k =
              insert u (bs.toFinset ∩ freshClique n k) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, List.mem_toFinset, List.mem_append,
              List.mem_singleton]
            constructor
            · rintro ⟨hx | rfl, hq⟩
              · exact Or.inr ⟨hx, hq⟩
              · exact Or.inl rfl
            · rintro (rfl | ⟨hx, hq⟩)
              · exact ⟨Or.inr rfl, hu_fresh⟩
              · exact ⟨Or.inl hx, hq⟩
          rw [heq_set, Finset.card_insert_of_notMem hnot_mem, hcard]
    · simp only [hnu, ↓reduceIte]
      have hu_not_fresh : u ∉ freshClique n k := fun hq => hnu (mem_freshClique_iff.mp hq).1
      refine ⟨hlen, hle, fun idx hi => ?_, ?_⟩
      · rw [hiff idx hi, List.mem_append, List.mem_singleton]
        exact ⟨Or.inl, fun h => h.elim id (fun heq => by wr_omega)⟩
      · rw [hcard]
        congr 1; ext x
        simp only [Finset.mem_inter, List.mem_toFinset, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hx, hq⟩; exact ⟨Or.inl hx, hq⟩
        · rintro ⟨hx | rfl, hq⟩
          · exact ⟨hx, hq⟩
          · exact absurd hq hu_not_fresh

/-- Scan one encoded bag `b.length :: b` at `bagPtr`, counting distinct fresh vertices `≥ n`
using the `k`-word timestamp array `stamp` stamped with `t1`. -/
wram_def scanOneBag (bagPtr, n, t1, stamp) {
  blen := mem[bagPtr]
  cnt := 0
  j := 0
  while j < blen {
    u := mem[bagPtr + 1 + j]
    if u < n {
      skip
    } else {
      idx := u - n
      s := mem[stamp + idx]
      if s == t1 {
        skip
      } else {
        mem[stamp + idx] := t1
        cnt := cnt + 1
      }
    }
    j := j + 1
  }
  return cnt
}

def scanOneBagSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (b, n, k, t1, st0) args => ⨆ (bagPtr : ℕ) (stamp : ℕ),
    ⌜args = [bagPtr, n, t1, stamp] ∧ st0.length = k ∧
      (∀ x ∈ st0, x < t1) ∧ (∀ u ∈ b, u < n + k) ∧
      t1 < 2 ^ w ∧ k < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bagPtr (b.length :: b) * Assn.list stamp st0
  post := fun (b, n, k, t1, st0) args ret => ⨆ (bagPtr : ℕ) (stamp : ℕ),
    ⌜args = [bagPtr, n, t1, stamp] ∧ ret = (b.toFinset ∩ freshClique n k).card⌝ *
    Assn.list bagPtr (b.length :: b) * Assn.list stamp (scanBagState n t1 st0 b).1

theorem scanOneBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanOneBag) :
    Meets w p f ((scanOneBagSpec w).withCost fun x _ => 65 * x.1.length + 30) := by
  sep_enter ⟨b, n, k, t1, st0⟩ with hst_len hst_lt hb_lt ht1 hk hw1
  sep_run -- blen, cnt, j
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ) =>
    let res := scanBagState n t1 st0 (b.take st.1)
    (⟨[bagPtr, n, t1, stamp, b.length, res.2, st.1, st.2.1, st.2.2.1, st.2.2.2],
      st.1 ≤ b.length, 65 * (b.length - st.1) + 10,
      [Assn.list bagPtr (b.length :: b), Assn.list stamp res.1]⟩ : SInv))
    (fun st => b.length - st.1) from (0, 0, 0, 0) with ⟨j, u_old, idx_old, s_old⟩
  · have hj : j < b.length := hcond
    have hbt_lt : ∀ v ∈ b.take j, v < n + k := fun v hv => hb_lt v (List.mem_of_mem_take hv)
    obtain ⟨hres_len, _, _, hres_card⟩ := scanBagState_spec hst_len hst_lt hbt_lt
    have hcnt_le : (scanBagState n t1 st0 (b.take j)).2 ≤ k := by
      rw [hres_card]
      exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_freshClique n k)
    have hbj_lt : b[j] < n + k := hb_lt _ (List.getElem_mem hj)
    have htake_succ := scanBagState_take_succ n t1 st0 hj
    sep_words
    sep_step -- u := mem[bagPtr + 1 + j]
    have hub : u = b[j] := by simpa using hu
    subst hub
    sep_step -- if u < n
    · -- branch `u < n`
      have hnot : ¬ n ≤ b[j] := by wr_omega
      sep_run
      all_goals (rw [htake_succ]; simp [hnot])
    · -- branch `n ≤ u`
      have hge : n ≤ b[j] := by wr_omega
      have hidx_lt : b[j] - n < k := by wr_omega
      by_cases hseen : (scanBagState n t1 st0 (b.take j)).1.getD (b[j] - n) 0 = t1
      · have hget_eq : (scanBagState n t1 st0 (b.take j)).1[b[j] - n]'(by wr_omega) = t1 := by
          rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hseen
        sep_run
        all_goals (rw [htake_succ]; simp only [hge, ↓reduceIte, beq_iff_eq, hseen])
      · have hget_ne : (scanBagState n t1 st0 (b.take j)).1[b[j] - n]'(by wr_omega) ≠ t1 := by
          rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hseen
        have hcnt_lt : (scanBagState n t1 st0 (b.take j)).2 < k := by
          have hbt1_lt : ∀ v ∈ b.take (j + 1), v < n + k :=
            fun v hv => hb_lt v (List.mem_of_mem_take hv)
          obtain ⟨_, _, _, hcard1⟩ := scanBagState_spec hst_len hst_lt hbt1_lt
          have hstep_cnt : (scanBagState n t1 st0 (b.take (j + 1))).2 =
              (scanBagState n t1 st0 (b.take j)).2 + 1 := by
            rw [htake_succ]; simp only [hge, ↓reduceIte, beq_iff_eq, hseen]
          have hle1 : (scanBagState n t1 st0 (b.take (j + 1))).2 ≤ k := by
            rw [hcard1]
            exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_freshClique n k)
          wr_omega
        sep_run
        · rw [htake_succ]; simp only [hge, ↓reduceIte, beq_iff_eq, hseen]; rw [hidx]
        · rw [htake_succ]; simp only [hge, ↓reduceIte, beq_iff_eq, hseen]; exact hcnt
  · have hjeq : j = b.length := by wr_omega
    subst hjeq
    rw [List.take_length]
    obtain ⟨_, _, _, hcard⟩ := scanBagState_spec hst_len hst_lt hb_lt
    sep_run

/-- Offset of bag `t` inside `D.bags.flatMap encList`: `((D.bags.take t).flatMap encList).length`. -/
def bagOffset (bags : List (List ℕ)) (t : ℕ) : ℕ :=
  ((bags.take t).flatMap encList).length

theorem bagOffset_zero (bags : List (List ℕ)) : bagOffset bags 0 = 0 := rfl

theorem bagOffset_succ {bags : List (List ℕ)} {t : ℕ} (ht : t < bags.length) :
    bagOffset bags (t + 1) = bagOffset bags t + (1 + bags[t].length) := by
  simp only [bagOffset, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    encList, List.length_cons]
  wr_omega

theorem bags_flatMap_split {bags : List (List ℕ)} {t : ℕ} (ht : t < bags.length) :
    (bags.drop t).flatMap encList =
      (bags[t].length :: bags[t]) ++ (bags.drop (t + 1)).flatMap encList := by
  rw [List.drop_eq_getElem_cons ht, List.flatMap_cons]; rfl

theorem bagOffset_le_encLists {bags : List (List ℕ)} {t : ℕ} (_ht : t ≤ bags.length) :
    bagOffset bags t ≤ (bags.flatMap encList).length := by
  have h : bags.flatMap encList = (bags.take t).flatMap encList ++ (bags.drop t).flatMap encList := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [h, List.length_append]; unfold bagOffset; wr_omega

/-- Pure cost budget left for bags `t, …, bags.length - 1`: `((bags.drop t).flatMap encList).length`. -/
def bagsRemLen (bags : List (List ℕ)) (t : ℕ) : ℕ :=
  ((bags.drop t).flatMap encList).length

theorem bagsRemLen_succ {bags : List (List ℕ)} {t : ℕ} (ht : t < bags.length) :
    bagsRemLen bags t = (1 + bags[t].length) + bagsRemLen bags (t + 1) := by
  simp only [bagsRemLen, bags_flatMap_split ht, List.length_append, List.length_cons]; wr_omega

/-- Scan all bags in `D.encode` at `outPtr` to locate the address of the unique bag `tStar`
containing `freshClique n k`. Returns `outPtr + 1 + bagOffset D.bags tStar`. -/
wram_def findCliqueBag (scanP : ℕ) (outPtr, n, k, stamp) {
  numBags := mem[outPtr]
  pos := outPtr + 1
  found := 0
  t := 0
  while t < numBags {
    cnt := scanP(pos, n, t + 1, stamp)
    if cnt == k {
      found := pos
    }
    blen := mem[pos]
    pos := pos + 1 + blen
    t := t + 1
  }
  return found
}

def findCliqueBagSpec (w : ℕ) : Spec (TreeDecomp × ℕ × ℕ × ℕ) where
  pre := fun (D, n, k, tStar) args => ⨆ (outPtr : ℕ) (stamp : ℕ),
    ⌜args = [outPtr, n, k, stamp] ∧ 1 ≤ k ∧ tStar < D.k ∧
      (∀ t : Fin D.k, ∀ u ∈ D.bags[t.1], u < n + k) ∧
      (freshClique n k ⊆ D.bag tStar) ∧
      (∀ t : Fin D.k, freshClique n k ⊆ D.bag t.1 → t.1 = tStar) ∧
      D.k < 2 ^ w ∧ k < 2 ^ w ∧ outPtr + D.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list outPtr D.encode * Assn.list stamp (List.replicate k 0)
  post := fun (D, n, k, tStar) args ret => ⨆ (outPtr : ℕ) (stamp : ℕ),
    ⌜args = [outPtr, n, k, stamp] ∧ ret = outPtr + 1 + bagOffset D.bags tStar⌝ *
    Assn.list outPtr D.encode * Assn.block stamp k

private lemma bag_inter_fresh_card_eq_iff {n k : ℕ} {b : List ℕ} :
    (b.toFinset ∩ freshClique n k).card = k ↔ freshClique n k ⊆ b.toFinset := by
  constructor
  · intro hcard
    have hsub : b.toFinset ∩ freshClique n k ⊆ freshClique n k := Finset.inter_subset_right
    have heq : b.toFinset ∩ freshClique n k = freshClique n k :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_freshClique, hcard])
    rw [← heq]
    exact Finset.inter_subset_left
  · intro hsub
    rw [Finset.inter_eq_right.mpr hsub, card_freshClique]

private lemma treeDecomp_encode_split (D : TreeDecomp) :
    D.encode = [D.k] ++ D.bags.flatMap encList ++ encPairs D.treeEdges := by
  simp [TreeDecomp.encode, encLists, TreeDecomp.k]

private lemma list_split_td_encode (outPtr : ℕ) (D : TreeDecomp) :
    Assn.list outPtr D.encode =
      Assn.list outPtr [D.k] *
      Assn.list (outPtr + 1) (D.bags.flatMap encList) *
      Assn.list (outPtr + 1 + (D.bags.flatMap encList).length) (encPairs D.treeEdges) := by
  rw [treeDecomp_encode_split D, Assn.list_append, Assn.list_append]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc]

private lemma list_prepend_nil (a : ℕ) (xs : List ℕ) :
    Assn.list a xs = Assn.list a [] * Assn.list a xs := by
  simp [Assn.list_nil]

private lemma bag_take_append (outPtr : ℕ) (bags : List (List ℕ)) {t : ℕ} (ht : t < bags.length) :
    Assn.list (outPtr + 1) ((bags.take t).flatMap encList) *
      Assn.list (outPtr + 1 + bagOffset bags t) (bags[t].length :: bags[t]) =
    Assn.list (outPtr + 1) ((bags.take (t + 1)).flatMap encList) := by
  rw [bagOffset, ← Assn.list_append]
  congr 1
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.flatMap_append]
  simp [encList]

theorem findCliqueBag_meets {w : ℕ} {p : Program} {f scanP : ℕ}
    (hp : p.procs[f]? = some (findCliqueBag scanP))
    (hscan : Meets w p scanP ((scanOneBagSpec w).withCost fun x _ => 65 * x.1.length + 30)) :
    Meets w p f ((findCliqueBagSpec w).withCost fun x _ => 110 * x.1.encode.length + 50) := by
  sep_enter ⟨D, n, k, tStar⟩ with hk htStar hall_lt hsubStar huniq hDk hk_lt hout_lt hw1
  have henc_eq := treeDecomp_encode_split D
  have hlen_enc : D.encode.length = 1 + (D.bags.flatMap encList).length + (encPairs D.treeEdges).length := by
    rw [henc_eq]; simp [List.length_append]; wr_omega
  sep_apply list_split_td_encode outPtr D
  sep_apply list_prepend_nil (outPtr + 1) (D.bags.flatMap encList)
  sep_run -- numBags, pos, found, t
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × List ℕ) =>
    (⟨[outPtr, n, k, stamp, D.k, outPtr + 1 + bagOffset D.bags st.1, st.2.1, st.1,
        st.2.2.1, st.2.2.2.1],
      st.1 ≤ D.k ∧ st.2.2.2.2.length = k ∧ (∀ x ∈ st.2.2.2.2, x ≤ st.1) ∧
        (tStar < st.1 → st.2.1 = outPtr + 1 + bagOffset D.bags tStar) ∧ st.2.1 < 2 ^ w,
      110 * bagsRemLen D.bags st.1 + 15,
      [Assn.list outPtr [D.k],
       Assn.list (outPtr + 1) ((D.bags.take st.1).flatMap encList),
       Assn.list (outPtr + 1 + bagOffset D.bags st.1) ((D.bags.drop st.1).flatMap encList),
       Assn.list (outPtr + 1 + (D.bags.flatMap encList).length) (encPairs D.treeEdges),
       Assn.list stamp st.2.2.2.2]⟩ : SInv))
    (fun st => D.k - st.1) from (0, 0, 0, 0, List.replicate k 0) with ⟨t, found, cnt_old, blen_old, st⟩
  · have ht : t < D.k := hcond
    have ht_bags : t < D.bags.length := ht
    have hsplit_t := bags_flatMap_split ht_bags
    have hrem := bagsRemLen_succ ht_bags
    have hoff_succ := bagOffset_succ ht_bags
    have hoff_le : bagOffset D.bags (t + 1) ≤ (D.bags.flatMap encList).length :=
      bagOffset_le_encLists (by wr_omega)
    have hst_lt_succ : ∀ x ∈ st, x < t + 1 := fun x hx => Nat.lt_succ_of_le (hinv_2 x hx)
    have hbag_lt : ∀ u ∈ D.bags[t], u < n + k := hall_lt ⟨t, ht⟩
    have hbag_eq : D.bag t = D.bags[t].toFinset := by
      simp [TreeDecomp.bag, List.getElem?_eq_getElem ht_bags]
    have hcard_iff : (D.bags[t].toFinset ∩ freshClique n k).card = k ↔ t = tStar := by
      rw [bag_inter_fresh_card_eq_iff, ← hbag_eq]
      exact ⟨fun h => huniq ⟨t, ht⟩ h, fun h => h ▸ hsubStar⟩
    sep_apply (congrArg (Assn.list (outPtr + 1 + bagOffset D.bags t)) hsplit_t)
    sep_apply Assn.list_append (outPtr + 1 + bagOffset D.bags t)
      (D.bags[t].length :: D.bags[t]) ((D.bags.drop (t + 1)).flatMap encList)
    obtain ⟨hst'_len, hst'_le, _, _⟩ := scanBagState_spec hinv_1 hst_lt_succ hbag_lt
    sep_words
    sep_step from (D.bags[t], n, k, t + 1, st) -- cnt := scanP(pos, n, t + 1, stamp)
    sep_step -- if cnt == k
    · -- cnt = k, so t = tStar
      have ht_eq : t = tStar := hcard_iff.mp (hcnt ▸ hcond_1)
      sep_step -- found := pos
      sep_step -- blen := mem[pos]
      have hblen_eq : blen = D.bags[t].length := by simpa using hblen
      subst hblen_eq
      sep_step -- pos := pos + 1 + blen
      sep_apply bag_take_append outPtr D.bags ht_bags
      sep_step -- t := t + 1 (end of while body)
    · -- cnt ≠ k, so t ≠ tStar
      have ht_ne : t ≠ tStar := fun heq => hcond_1 (hcnt.trans (hcard_iff.mpr heq))
      sep_step -- skip
      sep_step -- blen := mem[pos]
      have hblen_eq : blen = D.bags[t].length := by simpa using hblen
      subst hblen_eq
      sep_step -- pos := pos + 1 + blen
      sep_apply bag_take_append outPtr D.bags ht_bags
      sep_step -- t := t + 1 (end of while body)
  · have ht_eq : t = D.k := by wr_omega
    subst ht_eq
    have hfound : found = outPtr + 1 + bagOffset D.bags tStar := hinv_3 htStar
    have hdrop_nil : (D.bags.drop D.k).flatMap encList = [] := by
      simp [TreeDecomp.k]
    have htake_all : (D.bags.take D.k).flatMap encList = D.bags.flatMap encList := by
      simp [TreeDecomp.k]
    rw [hdrop_nil, htake_all]
    sep_apply Assn.list_le_block (a := stamp) (l := st) hinv_1
    sep_apply (list_split_td_encode outPtr D).symm
    sep_run
  · simp only [bagOffset_zero, Nat.add_zero, List.drop_zero, bagsRemLen]
    sep_entail
  · intro x hx; simp only [List.mem_replicate] at hx; wr_omega

/-! ## Step 3: Extracting the mark array `M_R` of `R = D.bag tStar \ freshClique n k` -/

/-- Pure specification of marking all vertices `< n` from a bag list `b` into mark array `M0`. -/
def markBagPrefix (n : ℕ) (M0 b : List ℕ) : List ℕ :=
  b.foldl (fun M u => if u < n then M.set u 1 else M) M0

theorem markBagPrefix_nil (n : ℕ) (M0 : List ℕ) : markBagPrefix n M0 [] = M0 := rfl

theorem markBagPrefix_take_succ (n : ℕ) (M0 : List ℕ) {b : List ℕ} {j : ℕ} (hj : j < b.length) :
    markBagPrefix n M0 (b.take (j + 1)) =
      if b[j] < n then (markBagPrefix n M0 (b.take j)).set b[j] 1
      else markBagPrefix n M0 (b.take j) := by
  simp only [markBagPrefix, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem markBagPrefix_spec (n : ℕ) (b : List ℕ) :
    let M := markBagPrefix n (List.replicate n 0) b
    M.length = n ∧ ∀ u < n, M.getD u 0 ≠ 0 ↔ u ∈ b := by
  induction b using List.reverseRecOn with
  | nil =>
    refine ⟨List.length_replicate, fun u hu => ?_⟩
    rw [markBagPrefix_nil, List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate]
    simp
  | append_singleton bs x ih =>
    have hstep : markBagPrefix n (List.replicate n 0) (bs ++ [x]) =
        if x < n then (markBagPrefix n (List.replicate n 0) bs).set x 1
        else markBagPrefix n (List.replicate n 0) bs := by
      simp [markBagPrefix, List.foldl_append]
    rw [hstep]
    wr_set M := markBagPrefix n (List.replicate n 0) bs
    have hlen : M.length = n := ih.1
    have hiff : ∀ u < n, M.getD u 0 ≠ 0 ↔ u ∈ bs := ih.2
    by_cases hxn : x < n
    · simp only [hxn, ↓reduceIte]
      have hlen_set : (M.set x 1).length = n := by rw [List.length_set, hlen]
      refine ⟨hlen_set, fun u hu => ?_⟩
      rw [List.mem_append, List.mem_singleton]
      by_cases hux : u = x
      · subst hux
        rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_self (by wr_omega)]
        simp
      · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega), hiff u hu]
        simp [hux]
    · simp only [hxn, ↓reduceIte]
      refine ⟨hlen, fun u hu => ?_⟩
      rw [hiff u hu, List.mem_append, List.mem_singleton]
      constructor
      · exact Or.inl
      · rintro (hm | rfl)
        · exact hm
        · wr_omega

/-- Mark every vertex `u < n` occurring in the encoded bag `b.length :: b` at `bagPtr` by setting
`mem[marks + u] := 1`. -/
wram_def extractBagMarks (bagPtr, n, marks) {
  blen := mem[bagPtr]
  j := 0
  while j < blen {
    u := mem[bagPtr + 1 + j]
    if u < n {
      mem[marks + u] := 1
    }
    j := j + 1
  }
  return 0
}

def extractBagMarksSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (b, n) args => ⨆ (bagPtr : ℕ) (marks : ℕ),
    ⌜args = [bagPtr, n, marks] ∧ 1 < 2 ^ w⌝ *
    Assn.list bagPtr (b.length :: b) * Assn.list marks (List.replicate n 0)
  post := fun (b, n) args ret => ⨆ (bagPtr : ℕ) (marks : ℕ),
    ⌜args = [bagPtr, n, marks] ∧ ret = 0⌝ *
    Assn.list bagPtr (b.length :: b) * Assn.list marks (markBagPrefix n (List.replicate n 0) b)

theorem extractBagMarks_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some extractBagMarks) :
    Meets w p f ((extractBagMarksSpec w).withCost fun x _ => 45 * x.1.length + 25) := by
  sep_enter ⟨b, n⟩ with hw1
  sep_run
  sep_while (fun (st : ℕ × ℕ) =>
    (⟨[bagPtr, n, marks, b.length, st.1, st.2],
      st.1 ≤ b.length, 45 * (b.length - st.1) + 10,
      [Assn.list bagPtr (b.length :: b),
       Assn.list marks (markBagPrefix n (List.replicate n 0) (b.take st.1))]⟩ : SInv))
    (fun st => b.length - st.1) from (0, 0) with ⟨j, u_old⟩
  · have hj : j < b.length := hcond
    have hmlen : (markBagPrefix n (List.replicate n 0) (b.take j)).length = n :=
      (markBagPrefix_spec n (b.take j)).1
    have hsucc := markBagPrefix_take_succ n (List.replicate n 0) hj
    sep_words
    sep_step -- u := mem[bagPtr + 1 + j]
    have hub : u = b[j] := by simpa using hu
    sep_step -- if u < n
    · sep_run
      rw [hsucc, ← hub]; simp [hcond_1]
    · sep_run
      rw [hsucc, ← hub]; simp [show ¬ u < n by wr_omega]
  · have hjeq : j = b.length := by wr_omega
    subst hjeq
    rw [List.take_length]
    sep_run

/-! ## Step 4: Putting Lemma 8.2(a) together from `LeanContract` -/

/-- Main procedure for Lemma 8.2(a): given `(k, g, om, omLen, hp)` with `k ≥ 1` read at run time,
constructs `augCliqueGraph K Ω k`, calls the `k`-lean decomposition procedure `leanP`, locates the
unique bag containing the fresh `k`-clique, and writes the `K.n`-word mark array `M_R` of `R` at
`v1 + k` with header `(v1 + k, n)` at `hp, hp + 1`. Returns the new heap pointer `v1 + k + n`. -/
wram_def linkedBagMain (emitP leanP findP extP : ℕ) (k, g, om, omLen, hp) {
  n := mem[g]
  len := emitP(g, om, omLen, k, hp + 2)
  h1 := hp + 2 + len
  v1 := leanP(k, hp + 2, len, h1)
  outPtr := mem[h1]
  found := findP(outPtr, n, k, v1)
  marks := v1 + k
  x := extP(found, n, marks)
  mem[hp] := marks
  mem[hp + 1] := n
  return marks + n
}

/-- Computable linear time/space constant `C_lb(k)` for Lemma 8.2(a). -/
def linkedBagTimeConst (C : ℕ → ℕ) (C' k : ℕ) : ℕ :=
  200 * (C k * (k + 1) + C' * (k * k + k + 1) + k * k + 3 * k + 4) + 300

theorem computable_linkedBagTimeConst {C : ℕ → ℕ} (hC : Computable C) (C' : ℕ) :
    Computable (linkedBagTimeConst C C') := by
  unfold linkedBagTimeConst
  have hid : Computable (fun k : ℕ => k) := Computable.id
  have hc1 : Computable (fun _ : ℕ => 1) := Computable.const 1
  have hc3 : Computable (fun _ : ℕ => 3) := Computable.const 3
  have hc4 : Computable (fun _ : ℕ => 4) := Computable.const 4
  have hc200 : Computable (fun _ : ℕ => 200) := Computable.const 200
  have hc300 : Computable (fun _ : ℕ => 300) := Computable.const 300
  have hcC' : Computable (fun _ : ℕ => C') := Computable.const C'
  have hk1 := Primrec.nat_add.to_comp.comp hid hc1
  have hkk := Primrec.nat_mul.to_comp.comp hid hid
  have hkkk1 := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hkk hid) hc1
  have h3k := Primrec.nat_mul.to_comp.comp hc3 hid
  have ht1 := Primrec.nat_mul.to_comp.comp hC hk1
  have ht2 := Primrec.nat_mul.to_comp.comp hcC' hkkk1
  have hs1 := Primrec.nat_add.to_comp.comp ht1 ht2
  have hs2 := Primrec.nat_add.to_comp.comp hs1 hkk
  have hs3 := Primrec.nat_add.to_comp.comp hs2 h3k
  have hs4 := Primrec.nat_add.to_comp.comp hs3 hc4
  have hm := Primrec.nat_mul.to_comp.comp hc200 hs4
  exact Primrec.nat_add.to_comp.comp hm hc300

/-- Word-RAM specification of Lemma 8.2(a) at word size `w` with linear time/space constant
`tLb : ℕ → ℕ` (total budget `tLb k * (K.size + 1)`). The parameter `k ≥ 1` is passed at run time.

* **Arguments:** `[k, g, om, Ω.length, hp]`, where `k ≥ 1`, `g` holds `K.encode` (read-only),
  `om` holds `Ω` (read-only, nodup, vertices `< K.n`), and `hp` is the heap pointer.
* **Postcondition:** returns `v ≤ hp + tLb k * (K.size + 1)`, preserves `K.encode`, `Ω`, and
  `Assn.free v r`, writes header `(mPtr, K.n)` at `hp, hp + 1`, and writes at `mPtr ∈ [hp + 2, v)`
  a `K.n`-word mark array `M_R` whose marked set is a linked bag `R` (`IsLinkedBag K Ω.toFinset R k`). -/
def linkedBagSpec (w : ℕ) (tLb : ℕ → ℕ) : Spec (ℕ × Graph × List ℕ × ℕ) where
  pre := fun (k, K, Ω, r) args => ⨆ (g : ℕ) (om : ℕ) (hp : ℕ),
    ⌜args = [k, g, om, Ω.length, hp] ∧ 1 ≤ k ∧ K.IsValid ∧ Ω.Nodup ∧ (∀ v ∈ Ω, v < K.n) ∧
      g + K.encode.length < 2 ^ w ∧ om + Ω.length < 2 ^ w ∧
      hp + tLb k * (K.size + 1) + r < 2 ^ w⌝ *
    Assn.list g K.encode * Assn.list om Ω *
    Assn.free hp (tLb k * (K.size + 1) + r) * $ ((tLb k * (K.size + 1) : ℕ) : ℤ)
  post := fun (k, K, Ω, r) args v => ⨆ (g : ℕ) (om : ℕ) (hp : ℕ) (mPtr : ℕ) (M : List ℕ) (R : Finset ℕ),
    ⌜args = [k, g, om, Ω.length, hp] ∧
      hp + 2 ≤ mPtr ∧ mPtr + K.n ≤ v ∧ v ≤ hp + tLb k * (K.size + 1) ∧
      M.length = K.n ∧ Wram.markSet M = (R : Set ℕ) ∧ IsLinkedBag K Ω.toFinset R k⌝ *
    Assn.list g K.encode * Assn.list om Ω *
    (hp ↦ mPtr) * (hp + 1 ↦ K.n) *
    Assn.block (hp + 2) (mPtr - (hp + 2)) *
    Assn.list mPtr M *
    Assn.block (mPtr + K.n) (v - (mPtr + K.n)) *
    Assn.free v r

private lemma nodup_lt_length_le {Ω : List ℕ} {n : ℕ} (hnd : Ω.Nodup) (hlt : ∀ v ∈ Ω, v < n) :
    Ω.length ≤ n := by
  have hsub : Ω.toFinset ⊆ Finset.range n := fun v hv =>
    Finset.mem_range.mpr (hlt v (List.mem_toFinset.mp hv))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
  exact hcard

private lemma linkedBag_fit_bounds {C : ℕ → ℕ} {C' k hp r w : ℕ} {K : Graph}
    (hhpfit : hp + linkedBagTimeConst C C' k * (K.size + 1) + r < 2 ^ w) :
    2 < 2 ^ w ∧ k * k < 2 ^ w ∧ k < 2 ^ w ∧ K.n + k < 2 ^ w := by
  have h1 : k * k + 3 * k + 4 ≤ linkedBagTimeConst C C' k := by
    unfold linkedBagTimeConst; wr_omega
  have h2 : (k * k + 3 * k + 4) * (K.n + K.m + 1) ≤ linkedBagTimeConst C C' k * (K.size + 1) :=
    Nat.mul_le_mul_right _ h1
  have h3 : K.n + k * k + 3 * k + 4 ≤ (k * k + 3 * k + 4) * (K.n + K.m + 1) := by wr_nlinarith
  wr_omega

private lemma free_eq_list (a n : ℕ) : Assn.free a n = Assn.list a (List.replicate n 0) := rfl

private lemma block_of_pt {a v : ℕ} : (a ↦ v) ≤ Assn.block a 1 := by
  simpa using (Assn.list_le_block (a := a) (l := [v]) rfl)

private lemma block_merge_eq {a b n m : ℕ} (h : a + n = b) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; exact (Assn.block_add a n m).symm

private lemma free_split (a m n : ℕ) :
    Assn.free a (m + n) = Assn.free a m * Assn.free (a + m) n := by
  simp only [Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma free_two (a : ℕ) : Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, List.replicate_succ]

private lemma encode_split_bag (D : TreeDecomp) {t : ℕ} (ht : t < D.k) :
    D.encode = ([D.k] ++ (D.bags.take t).flatMap encList) ++
      (D.bags[t].length :: D.bags[t]) ++
      ((D.bags.drop (t + 1)).flatMap encList ++ encPairs D.treeEdges) := by
  have ht' : t < D.bags.length := ht
  rw [treeDecomp_encode_split D]
  have hfm : D.bags.flatMap encList =
      (D.bags.take t).flatMap encList ++
      ((D.bags[t].length :: D.bags[t]) ++ (D.bags.drop (t + 1)).flatMap encList) := by
    rw [← bags_flatMap_split ht', ← List.flatMap_append, List.take_append_drop]
  rw [hfm]
  simp only [List.append_assoc]
  rfl

private lemma linkedBag_budget_bounds {K : Graph} {Ω : List ℕ} {k C_k C' : ℕ}
    (hΩlen : Ω.length ≤ K.n) :
    (augCliqueGraph K Ω k).m ≤ K.m + k * k + k * K.n ∧
    (augCliqueGraph K Ω k).encode.length ≤ (2 * k * k + 2 * k + 2) * (K.size + 1) ∧
    leanBudget C_k C' (augCliqueGraph K Ω k) ≤
      (C_k * (k + 1) + C' * (k * k + k + 1)) * (K.size + 1) ∧
    emitAugGraphCost K.m Ω.length k ≤ (45 * k * k + 155 * k + 174) * (K.size + 1) ∧
    2 + (augCliqueGraph K Ω k).encode.length + leanBudget C_k C' (augCliqueGraph K Ω k) + k + K.n ≤
      linkedBagTimeConst (fun _ => C_k) C' k * (K.size + 1) ∧
    emitAugGraphCost K.m Ω.length k + leanBudget C_k C' (augCliqueGraph K Ω k) +
      (110 * leanBudget C_k C' (augCliqueGraph K Ω k) + 50) +
      (45 * leanBudget C_k C' (augCliqueGraph K Ω k) + 25) + 120 ≤
      linkedBagTimeConst (fun _ => C_k) C' k * (K.size + 1) := by
  have hK'm : (augCliqueGraph K Ω k).m ≤ K.m + k * k + k * K.n := by
    rw [augCliqueGraph_m]
    have h1 : k * (k - 1) / 2 ≤ k * k := by
      have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
      wr_omega
    have h2 : k * Ω.length ≤ k * K.n := Nat.mul_le_mul_left k hΩlen
    wr_omega
  have hK'len : (augCliqueGraph K Ω k).encode.length = 2 + 2 * (augCliqueGraph K Ω k).m :=
    graph_encode_length (augCliqueGraph K Ω k)
  have hsz : K.size = K.n + K.m := rfl
  have hlen'_le : (augCliqueGraph K Ω k).encode.length ≤ (2 * k * k + 2 * k + 2) * (K.size + 1) := by
    rw [hK'len, hsz]; wr_nlinarith
  have hbud_le : leanBudget C_k C' (augCliqueGraph K Ω k) ≤
      (C_k * (k + 1) + C' * (k * k + k + 1)) * (K.size + 1) := by
    unfold leanBudget
    have hK'n : (augCliqueGraph K Ω k).n = K.n + k := rfl
    have h1 : C_k * (K.n + k + 1) ≤ C_k * (k + 1) * (K.n + K.m + 1) := by
      have : K.n + k + 1 ≤ (k + 1) * (K.n + K.m + 1) := by wr_nlinarith
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C_k this
    have h2 : C' * ((augCliqueGraph K Ω k).m + 1) ≤ C' * (k * k + k + 1) * (K.n + K.m + 1) := by
      have : (augCliqueGraph K Ω k).m + 1 ≤ (k * k + k + 1) * (K.n + K.m + 1) := by wr_nlinarith
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C' this
    rw [hK'n, hsz, Nat.add_mul]; wr_omega
  have hemit_le : emitAugGraphCost K.m Ω.length k ≤ (45 * k * k + 155 * k + 174) * (K.size + 1) := by
    unfold emitAugGraphCost; rw [hsz]; wr_nlinarith
  have hT : linkedBagTimeConst (fun _ => C_k) C' k * (K.size + 1) =
      (200 * (C_k * (k + 1) + C' * (k * k + k + 1) + k * k + 3 * k + 4) + 300) *
      (K.size + 1) := rfl
  refine ⟨hK'm, hlen'_le, hbud_le, hemit_le, ?_, ?_⟩
  · rw [hT]; wr_nlinarith
  · rw [hT]; wr_nlinarith

private lemma linkedBag_workspace_block_list {hp outPtr v1 k : ℕ} {l1 l2 : List ℕ}
    (h1 : hp + 2 + l1.length + 2 ≤ outPtr) (h2 : outPtr + l2.length ≤ v1) :
    Assn.list (hp + 2) l1 * (hp + 2 + l1.length ↦ outPtr) *
      (hp + 2 + l1.length + 1 ↦ l2.length) *
      Assn.block (hp + 2 + l1.length + 2) (outPtr - (hp + 2 + l1.length + 2)) *
      Assn.list outPtr l2 *
      Assn.block (outPtr + l2.length) (v1 - (outPtr + l2.length)) *
      Assn.block v1 k ≤
    Assn.block (hp + 2) (v1 + k - (hp + 2)) := by
  have hstep1 : Assn.list (hp + 2) l1 * (hp + 2 + l1.length ↦ outPtr) *
      (hp + 2 + l1.length + 1 ↦ l2.length) *
      Assn.block (hp + 2 + l1.length + 2) (outPtr - (hp + 2 + l1.length + 2)) *
      Assn.list outPtr l2 *
      Assn.block (outPtr + l2.length) (v1 - (outPtr + l2.length)) *
      Assn.block v1 k ≤
      Assn.block (hp + 2) l1.length * Assn.block (hp + 2 + l1.length) 1 *
      Assn.block (hp + 2 + l1.length + 1) 1 *
      Assn.block (hp + 2 + l1.length + 2) (outPtr - (hp + 2 + l1.length + 2)) *
      Assn.block outPtr l2.length *
      Assn.block (outPtr + l2.length) (v1 - (outPtr + l2.length)) *
      Assn.block v1 k := by
    apply Assn.mul_le_mul_of_le _ le_rfl
    apply Assn.mul_le_mul_of_le _ le_rfl
    apply Assn.mul_le_mul_of_le _ (Assn.list_le_block rfl)
    apply Assn.mul_le_mul_of_le _ le_rfl
    apply Assn.mul_le_mul_of_le _ block_of_pt
    exact Assn.mul_le_mul_of_le (Assn.list_le_block rfl) block_of_pt
  refine le_trans hstep1 (le_of_eq ?_)
  rw [block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega),
      block_merge_eq (by wr_omega), block_merge_eq (by wr_omega), block_merge_eq (by wr_omega)]
  congr 1; wr_omega

private lemma td_k_le_encode_length (D : TreeDecomp) : D.k ≤ D.encode.length := by
  rw [treeDecomp_encode_split D]; simp only [List.length_append, List.length_cons, List.length_nil]
  have hfm : D.bags.length ≤ (D.bags.flatMap encList).length := by
    induction D.bags with
    | nil => simp
    | cons b bs ih => simp [encList]; wr_omega
  change D.bags.length ≤ _; wr_omega

theorem linkedBagMain_meets {w C' : ℕ} {C : ℕ → ℕ}
    {p : Program} {f emitP leanP findP extP : ℕ}
    (hproc : p.procs[f]? = some (linkedBagMain emitP leanP findP extP))
    (hemit : Meets w p emitP ((emitAugGraphSpec w).withCost fun x _ =>
      emitAugGraphCost x.1.m x.2.1.length x.2.2.1))
    (hlean : Meets w p leanP (leanSpec w C C'))
    (hfind : Meets w p findP ((findCliqueBagSpec w).withCost fun x _ =>
      110 * x.1.encode.length + 50))
    (hext : Meets w p extP ((extractBagMarksSpec w).withCost fun x _ => 45 * x.1.length + 25)) :
    Meets w p f (linkedBagSpec w (linkedBagTimeConst C C')) := by
  sep_enter ⟨k, K, Ω, r⟩ with hk hK hΩnd hΩlt hgfit homfit hhpfit
  have hΩlen : Ω.length ≤ K.n := nodup_lt_length_le hΩnd hΩlt
  have hK'valid : (augCliqueGraph K Ω k).IsValid := augCliqueGraph_isValid hK hΩlt k
  obtain ⟨hw2, hkk_lt, hk_lt, hnk_lt⟩ := linkedBag_fit_bounds hhpfit
  obtain ⟨hK'm, hlen'_le, hbud_le, hemit_le, hspace_le, htime_le⟩ :=
    linkedBag_budget_bounds (K := K) (Ω := Ω) (k := k) (C_k := C k) (C' := C') hΩlen
  have hK'len : (augCliqueGraph K Ω k).encode.length = 2 + 2 * (augCliqueGraph K Ω k).m :=
    graph_encode_length (augCliqueGraph K Ω k)
  have htLb_eq : linkedBagTimeConst (fun _ => C k) C' k = linkedBagTimeConst C C' k := rfl
  rw [htLb_eq] at hspace_le htime_le
  have hm'_lt : (augCliqueGraph K Ω k).m < 2 ^ w := by wr_omega
  generalize hT_def : linkedBagTimeConst C C' k * (K.size + 1) = T at *
  let rem1 := T - (2 + (augCliqueGraph K Ω k).encode.length + leanBudget (C k) C' (augCliqueGraph K Ω k))
  have hrem1_ge : k + K.n ≤ rem1 := by wr_omega
  have hfree_eq : T + r = 2 + ((augCliqueGraph K Ω k).encode.length +
      (leanBudget (C k) C' (augCliqueGraph K Ω k) + (rem1 + r))) := by wr_omega
  have hlean_fit1 : hp + 2 + (augCliqueGraph K Ω k).encode.length < 2 ^ w := by wr_omega
  have hlean_fit2 : hp + 2 + (augCliqueGraph K Ω k).encode.length +
      leanBudget (C k) C' (augCliqueGraph K Ω k) + (rem1 + r) < 2 ^ w := by wr_omega
  sep_apply (congrArg (Assn.free hp) hfree_eq)
  sep_apply free_split hp 2 ((augCliqueGraph K Ω k).encode.length +
    (leanBudget (C k) C' (augCliqueGraph K Ω k) + (rem1 + r)))
  sep_apply free_two hp
  sep_apply free_split (hp + 2) (augCliqueGraph K Ω k).encode.length
    (leanBudget (C k) C' (augCliqueGraph K Ω k) + (rem1 + r))
  sep_apply free_eq_list (hp + 2) (augCliqueGraph K Ω k).encode.length
  have hKenc_head : K.encode = [K.n] ++ (K.m :: flatPairs K.edges) := by rfl
  sep_apply (congrArg (Assn.list g) hKenc_head)
  sep_apply Assn.list_append g [K.n] (K.m :: flatPairs K.edges)
  sep_step -- n := mem[g]
  have hn_eq : n = K.n := by simpa using hn
  subst hn_eq
  sep_apply (Assn.list_append g [K.n] (K.m :: flatPairs K.edges)).symm
  rw [← hKenc_head]
  have hg2 : g + 2 < 2 ^ w := by
    have := graph_encode_length K; wr_omega
  sep_step from (K, Ω, k, List.replicate (augCliqueGraph K Ω k).encode.length 0) -- len := emitP(...)
  subst hlen
  sep_step -- h1 := hp + 2 + len
  subst hh1
  sep_step from (k, augCliqueGraph K Ω k, rem1 + r) with hout_ge hout_le hv1_le hDlean -- v1 := leanP(...)
  obtain ⟨⟨tStar, htStar, huniqStar⟩, hlinked_all⟩ := linkedBag_of_isLean hK hΩlt hk hDlean
  have hR_linked : IsLinkedBag K Ω.toFinset (D.bag tStar.1 \ freshClique K.n k) k :=
    hlinked_all tStar htStar
  have hDenc_le : D.encode.length ≤ leanBudget (C k) C' (augCliqueGraph K Ω k) := by wr_omega
  have hDk_lt : D.k < 2 ^ w := lt_of_le_of_lt (td_k_le_encode_length D) (by wr_omega)
  have hout_fit : outPtr + D.encode.length < 2 ^ w := by wr_omega
  have hStarLt : tStar.1 < D.bags.length := tStar.2
  have hall_lt : ∀ t : Fin D.k, ∀ u ∈ D.bags[t.1]'t.2, u < K.n + k := by
    intro t u hu
    have hu_bag : u ∈ D.bag t.1 := by
      simp only [TreeDecomp.bag, List.mem_toFinset, List.getD_eq_getElem _ _ t.2]
      exact hu
    exact hDlean.1.2.2.2.2.1 t u hu_bag
  have huniq_nat : ∀ t : Fin D.k, freshClique K.n k ⊆ D.bag t.1 → t.1 = tStar.1 :=
    fun t ht => congrArg Fin.val (huniqStar t ht)
  have hrem1_eq : rem1 + r = k + (K.n + ((rem1 - (k + K.n)) + r)) := by wr_omega
  sep_apply (congrArg (Assn.free v1) hrem1_eq)
  sep_apply free_split v1 k (K.n + ((rem1 - (k + K.n)) + r))
  sep_apply free_split (v1 + k) K.n ((rem1 - (k + K.n)) + r)
  sep_apply free_eq_list v1 k
  sep_apply free_eq_list (v1 + k) K.n
  sep_step -- outPtr := mem[h1]
  sep_step from (D, K.n, k, tStar.1) -- found := findP(outPtr, n, k, v1)
  subst hfound
  sep_step -- marks := v1 + k
  have hsplit_star := encode_split_bag D tStar.2
  have hsplit_star_assn :
      Assn.list outPtr D.encode =
      Assn.list outPtr ([D.k] ++ (D.bags.take tStar.1).flatMap encList) *
      Assn.list (outPtr + 1 + bagOffset D.bags tStar.1)
        ((D.bags[tStar.1]'hStarLt).length :: (D.bags[tStar.1]'hStarLt)) *
      Assn.list (outPtr + 1 + bagOffset D.bags tStar.1 + (1 + (D.bags[tStar.1]'hStarLt).length))
        ((D.bags.drop (tStar.1 + 1)).flatMap encList ++ encPairs D.treeEdges) := by
    conv_lhs => rw [hsplit_star]
    rw [Assn.list_append, Assn.list_append]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, bagOffset]
    congr 1
    · congr 1; congr 1; wr_omega
    · congr 1; wr_omega
  sep_apply hsplit_star_assn
  have hbstar_le : (D.bags[tStar.1]'hStarLt).length ≤ D.encode.length := by
    rw [hsplit_star]; simp [List.length_append]; wr_omega
  sep_step from (D.bags[tStar.1]'hStarLt, K.n) -- x := extP(found, n, marks)
  sep_apply hsplit_star_assn.symm
  sep_step -- mem[hp] := marks
  sep_step -- mem[hp + 1] := n
  sep_apply linkedBag_workspace_block_list hout_ge hout_le
  have htail_comm : (rem1 - (k + K.n)) + r = r + (rem1 - (k + K.n)) := Nat.add_comm _ _
  sep_apply (congrArg (Assn.free (v1 + k + K.n)) htail_comm)
  sep_apply free_split (v1 + k + K.n) r (rem1 - (k + K.n))
  have hMspec := markBagPrefix_spec K.n (D.bags[tStar.1]'hStarLt)
  have hMset : Wram.markSet (markBagPrefix K.n (List.replicate K.n 0) (D.bags[tStar.1]'hStarLt)) =
      ((D.bag tStar.1 \ freshClique K.n k : Finset ℕ) : Set ℕ) := by
    ext u
    simp only [Wram.markSet, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_sdiff,
      TreeDecomp.bag, List.mem_toFinset, List.getD_eq_getElem _ _ hStarLt, hMspec.1]
    constructor
    · rintro ⟨hu, hne⟩
      exact ⟨(hMspec.2 u hu).mp hne, fun hq => by have := (mem_freshClique_iff.mp hq).1; wr_omega⟩
    · rintro ⟨hu_mem, hu_notq⟩
      have hu_lt : u < K.n := by
        have := hall_lt tStar u hu_mem
        by_contra hge; push Not at hge
        exact hu_notq (mem_freshClique_iff.mpr ⟨hge, this⟩)
      exact ⟨hu_lt, (hMspec.2 u hu_lt).mpr hu_mem⟩
  generalize hM_eq : markBagPrefix K.n (List.replicate K.n 0) (D.bags[tStar.1]'hStarLt) = M at *
  generalize hR_eq : (D.bag tStar.1 \ freshClique K.n k) = R at *
  have hMlen : M.length = K.n := hMspec.1
  sep_step -- return marks + n
  sep_exists g, om, hp, (v1 + k), M, R
  have hzero : v1 + k + K.n - (v1 + k + K.n) = 0 := Nat.sub_self _
  rw [hzero]
  simp only [Assn.block_zero, one_mul]
  sep_entail

/-! ## Packaging Lemma 8.2(a) as a deterministic linkable module from `LeanContract` -/

/-- The helper procedures of Lemma 8.2(a) (linking `copy` from `arrayMod` and the `LeanContract`
entry under `leanName`), independent of `k`. -/
def linkedBagHelperMod (leanName : String) : Module String := ⟨[
  ("lb_emitCliqueInner", fun _ => emitCliqueInner),
  ("lb_emitCliqueEdges", fun idx => emitCliqueEdges (idx "lb_emitCliqueInner")),
  ("lb_emitJoinInner", fun _ => emitJoinInner),
  ("lb_emitJoinEdges", fun idx => emitJoinEdges (idx "lb_emitJoinInner")),
  ("lb_emitAugGraph", fun idx =>
    emitAugGraph (idx "copy") (idx "lb_emitCliqueEdges") (idx "lb_emitJoinEdges")),
  ("lb_scanOneBag", fun _ => scanOneBag),
  ("lb_findCliqueBag", fun idx => findCliqueBag (idx "lb_scanOneBag")),
  ("lb_extractBagMarks", fun _ => extractBagMarks),
  ("lb_main", fun idx =>
    linkedBagMain (idx "lb_emitAugGraph") (idx leanName) (idx "lb_findCliqueBag")
      (idx "lb_extractBagMarks"))
]⟩

theorem linkedBagHelperMod_noRand (leanName : String) :
    (linkedBagHelperMod leanName).NoRand := by
  unfold linkedBagHelperMod; wram_no_rand

/-- **Lemma 8.2(a), linear-time word-RAM algorithm** (Section 8):
assuming `LeanContract`, there is a computable linear time-bound function `tLb : ℕ → ℕ` and one
self-contained deterministic linkable `Module String` (for all `k ≥ 1`, with `k` read at run time)
with entry `entry` meeting `linkedBagSpec w tLb` in linear time `tLb k * (K.size + 1)`. -/
theorem lemma_8_2_a_algo (hLean : LeanContract) :
    ∃ (tLb : ℕ → ℕ), Computable tLb ∧
      ∃ (m : Module String) (entry : String),
        m.NoRand ∧ m.names.Nodup ∧ entry ∈ m.names ∧
        ∀ (w : ℕ) (p : Program) (idx : String → ℕ), m.Placed p idx →
          Meets w p (idx entry) (linkedBagSpec w tLb) := by
  obtain ⟨C, C', _, _, _, _, _, hC, _, _, _, _, mLean, entryLean, _, hLeanNoRand, hLeanNodup, _, _, hLeanMeets⟩ := hLean
  refine ⟨linkedBagTimeConst C C', computable_linkedBagTimeConst hC C', ?_⟩
  let mLean' : Module String := renameModule (fun s => "lean_" ++ s) mLean
  let mCopy : Module String := ⟨[("copy", fun _ => copy)]⟩
  let mHelp : Module String := linkedBagHelperMod ("lean_" ++ entryLean)
  let mAll : Module String := ⟨mHelp.procs ++ mCopy.procs ++ mLean'.procs⟩
  have hNoRand : mAll.NoRand := by
    intro q hq idx
    simp only [mAll, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact linkedBagHelperMod_noRand _ q hq idx
    · simp only [mCopy, List.mem_singleton] at hq; subst hq; wram_no_rand
    · exact renameModule_noRand _ hLeanNoRand q hq idx
  have hNodup : mAll.names.Nodup := by
    have h1 : (mHelp.names ++ mCopy.names).Nodup := by
      have : mHelp.names ++ mCopy.names =
          ["lb_emitCliqueInner", "lb_emitCliqueEdges", "lb_emitJoinInner", "lb_emitJoinEdges",
           "lb_emitAugGraph", "lb_scanOneBag", "lb_findCliqueBag", "lb_extractBagMarks",
           "lb_main", "copy"] := rfl
      rw [this]; decide
    have h2 : mLean'.names.Nodup :=
      renameModule_names_nodup (fun a b h => by simpa using h) hLeanNodup
    have hnames : mAll.names = (mHelp.names ++ mCopy.names) ++ mLean'.names := by
      simp [mAll, Module.names, List.map_append, List.append_assoc]
    rw [hnames, List.nodup_append]
    refine ⟨h1, h2, fun a ha b hb hab => ?_⟩
    subst hab
    rw [renameModule_names, List.mem_map] at hb
    obtain ⟨s, _, rfl⟩ := hb
    have hlist : mHelp.names ++ mCopy.names =
        ["lb_emitCliqueInner", "lb_emitCliqueEdges", "lb_emitJoinInner", "lb_emitJoinEdges",
         "lb_emitAugGraph", "lb_scanOneBag", "lb_findCliqueBag", "lb_extractBagMarks",
         "lb_main", "copy"] := rfl
    rw [hlist] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    have htake : ("lean_" ++ s).toList.take 5 = ['l', 'e', 'a', 'n', '_'] := by
      simp [String.toList_append]
    rcases ha with h | h | h | h | h | h | h | h | h | h <;>
      (have := congrArg (fun x => x.toList.take 5) h; rw [htake] at this; exact absurd this (by decide))
  have hMem : "lb_main" ∈ mAll.names := by
    simp [mAll, mHelp, linkedBagHelperMod, Module.names]
  refine ⟨mAll, "lb_main", hNoRand, hNodup, hMem, ?_⟩
  intro w p idx hPlaced
  have hpHelp : mHelp.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, hq])
  have hpCopy : mCopy.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, hq])
  have hpLean' : mLean'.Placed p idx := fun n b hq => hPlaced n b (by simp [mAll, hq])
  have hpLean : mLean.Placed p (idx ∘ fun s => "lean_" ++ s) := placed_of_renameModule hpLean'
  have h_copy := copy_meets (w := w) (hpCopy.get (n := "copy") (b := fun _ => copy) (by simp [mCopy]))
  have h_clqIn := emitCliqueInner_meets (w := w)
    (hpHelp.get (n := "lb_emitCliqueInner") (b := fun _ => emitCliqueInner) (by first | mem_step | simp [mHelp, linkedBagHelperMod]))
  have h_clq := emitCliqueEdges_meets (w := w)
    (hpHelp.get (n := "lb_emitCliqueEdges") (b := fun idx => emitCliqueEdges (idx "lb_emitCliqueInner"))
      (by first | mem_step | simp [mHelp, linkedBagHelperMod])) h_clqIn
  have h_joinIn := emitJoinInner_meets (w := w)
    (hpHelp.get (n := "lb_emitJoinInner") (b := fun _ => emitJoinInner) (by first | mem_step | simp [mHelp, linkedBagHelperMod]))
  have h_join := emitJoinEdges_meets (w := w)
    (hpHelp.get (n := "lb_emitJoinEdges") (b := fun idx => emitJoinEdges (idx "lb_emitJoinInner"))
      (by first | mem_step | simp [mHelp, linkedBagHelperMod])) h_joinIn
  have h_emit := emitAugGraph_meets (w := w)
    (hpHelp.get (n := "lb_emitAugGraph")
      (b := fun idx => emitAugGraph (idx "copy") (idx "lb_emitCliqueEdges") (idx "lb_emitJoinEdges"))
      (by first | mem_step | simp [mHelp, linkedBagHelperMod])) h_copy h_clq h_join
  have h_scan := scanOneBag_meets (w := w)
    (hpHelp.get (n := "lb_scanOneBag") (b := fun _ => scanOneBag) (by first | mem_step | simp [mHelp, linkedBagHelperMod]))
  have h_find := findCliqueBag_meets (w := w)
    (hpHelp.get (n := "lb_findCliqueBag") (b := fun idx => findCliqueBag (idx "lb_scanOneBag"))
      (by first | mem_step | simp [mHelp, linkedBagHelperMod])) h_scan
  have h_ext := extractBagMarks_meets (w := w)
    (hpHelp.get (n := "lb_extractBagMarks") (b := fun _ => extractBagMarks) (by first | mem_step | simp [mHelp, linkedBagHelperMod]))
  have h_lean : Meets w p (idx ("lean_" ++ entryLean)) (leanSpec w C C') :=
    (hLeanMeets w p (idx ∘ fun s => "lean_" ++ s) hpLean).1
  exact linkedBagMain_meets
    (hpHelp.get (n := "lb_main")
      (b := fun idx => linkedBagMain (idx "lb_emitAugGraph") (idx ("lean_" ++ entryLean))
        (idx "lb_findCliqueBag") (idx "lb_extractBagMarks"))
      (by first | mem_step | simp [mHelp, linkedBagHelperMod])) h_emit h_lean h_find h_ext

end MinorDecomp
