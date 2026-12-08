module

public import MinorDecomp.Crooked.GridAug
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Word-RAM Construction of the Augmented Grid and Rotated Crooked Matchings

This file implements and verifies the two Word-RAM setup procedures of **Lemma 12.1**
(`lem:r5s-selector`, Section 12):

1. `buildAugGrid` (with flat helper procedures `copyAugWords`, `writeAugHoriz`, `writeAugVert`,
   `writeAugTermBot`, `writeAugTerms`): given a society `S` at `sPtr` and `m ≥ 1` (`1 ≤ |Ω|`),
   writes `(augGridGraph S m).encode` at `gOut` and `augTerminals S m` at
   `gOut + (augGridGraph S m).encode.length`, preserving `S.encode` read-only, in `O(m * S.size + m)`
   time and space.
2. `genRotCrookedMatchings` (with helpers `emitRotCrookedPerm`, `genRotCrookedShift`, reusing
   `unrankOnePerm` from `MinorDecomp/Nest/CropAlgo.lean`): given `u ≥ 1` at run time, writes
   `encodeMatchings (rotatedCrookedMatchings u)` at `hp + u` (using `hp .. hp + u - 1` as Fisher–Yates
   scratch) in `O(u^2 * u! + 1)` time and space.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-! ## Section 1: Pure flat-edge helpers for `augGridGraph` -/

/-- Flattened word representation of a list of edge pairs `(u, v) ↦ [u, v]`. -/
def flatEdgePairs (es : List (ℕ × ℕ)) : List ℕ :=
  es.flatMap fun e => [e.1, e.2]

theorem flatEdgePairs_length (es : List (ℕ × ℕ)) :
    (flatEdgePairs es).length = 2 * es.length := by
  induction es with
  | nil => simp [flatEdgePairs]
  | cons e tl ih => simp [flatEdgePairs] at ih ⊢; wr_omega

theorem flatEdgePairs_append (es₁ es₂ : List (ℕ × ℕ)) :
    flatEdgePairs (es₁ ++ es₂) = flatEdgePairs es₁ ++ flatEdgePairs es₂ := by
  simp [flatEdgePairs]

theorem graph_encode_eq (G : Graph) :
    G.encode = [G.n, G.m] ++ flatEdgePairs G.edges := by
  simp [Graph.encode, encPairs, Graph.m, flatEdgePairs]

theorem augGridGraph_encode_eq (S : Society) (m : ℕ) :
    (augGridGraph S m).encode =
      [(augGridGraph S m).n, (augGridGraph S m).m] ++
      flatEdgePairs S.graph.edges ++
      flatEdgePairs (augHorizEdges S.graph.n m S.sites.length) ++
      flatEdgePairs (augVertEdges S.graph.n m S.sites.length) ++
      flatEdgePairs (augTermEdges S.graph.n m S.sites.length) ++
      flatEdgePairs (augBotEdges S.graph.n m S.sites) := by
  simp only [graph_encode_eq, augGridGraph, flatEdgePairs_append, List.append_assoc]

theorem augGridGraph_encode_length (S : Society) (m : ℕ) :
    (augGridGraph S m).encode.length = 2 + 2 * (augGridGraph S m).m := by
  rw [graph_encode_eq, List.length_append, flatEdgePairs_length]
  simp [Graph.m]

theorem society_encode_split (S : Society) :
    S.encode = [S.graph.n, S.graph.m] ++ flatEdgePairs S.graph.edges ++ [S.sites.length] ++ S.sites := by
  simp [Society.encode, graph_encode_eq, encList, List.append_assoc]

/-! ## Section 2: `copyAugWords` -/

/-- Copy `len` words from `src` to `dst` into a zero-initialized tank. -/
wram_def copyAugWords (src, dst, len) {
  for i in 0 .. len {
    v := mem[src + i]
    mem[dst + i] := v
  }
  return dst + len
}

def copyAugWordsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (xs, ro) args =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, dst, xs.length] ∧
        src + xs.length < 2 ^ w ∧
        dst + xs.length + ro < 2 ^ w⌝ *
      Assn.list src xs * Assn.tank dst (xs.length + ro)
  post := fun (xs, ro) args ret =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, dst, xs.length] ∧ ret = dst + xs.length⌝ *
      Assn.list src xs * Assn.list dst xs * Assn.tank (dst + xs.length) ro

def copyAugWordsCost (len : ℕ) : ℕ := 40 * len + 40

private def copyPrefix (xs : List ℕ) (i : ℕ) : List ℕ :=
  xs.take i ++ List.replicate (xs.length - i) 0

private theorem copyPrefix_length {xs : List ℕ} {i : ℕ} (hi : i ≤ xs.length) :
    (copyPrefix xs i).length = xs.length := by
  simp [copyPrefix]; wr_omega

private theorem copyPrefix_set {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (copyPrefix xs i).set i (xs[i]'hi) = copyPrefix xs (i + 1) := by
  have hlen := copyPrefix_length (show i ≤ xs.length by wr_omega)
  have hlenS := copyPrefix_length (show i + 1 ≤ xs.length by wr_omega)
  apply List.ext_getElem (by simp [hlen, hlenS])
  intro j hj _
  have hjx : j < xs.length := by simp [hlen] at hj; exact hj
  rw [List.getElem_set]
  by_cases hji : i = j
  · subst hji
    simp only [↓reduceIte, copyPrefix]
    rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take]
  · simp only [hji, ↓reduceIte, copyPrefix]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_take,
        List.getElem_append_left (by simp; wr_omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_replicate,
        List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]

theorem copyAugWords_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some copyAugWords) :
    Meets w p f ((copyAugWordsSpec w).withCost fun x _ => copyAugWordsCost x.1.length) := by
  sep_enter ⟨xs, ro⟩ with hsfit hdfit
  sep_apply Assn.tank_take dst xs.length ro
  sep_apply (show Assn.list dst (List.replicate xs.length 0) = Assn.list dst (copyPrefix xs 0) by
    simp [copyPrefix])
  sep_for (fun i (v_old : ℕ) =>
    ⟨[src, dst, xs.length, i, v_old],
      i ≤ xs.length,
      30 * (xs.length - i) + 15,
      [Assn.list src xs, Assn.list dst (copyPrefix xs i), Assn.tank (dst + xs.length) ro]⟩)
    with v_old
  · have hlen := copyPrefix_length (show i ≤ xs.length by wr_omega)
    sep_run
    rw [copyPrefix_set hhi]
  · have hfull : copyPrefix xs xs.length = xs := by simp [copyPrefix]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_run
  · unfold copyAugWordsCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-! ## Section 3: `writeAugHoriz` and `writeAugVert` -/

/-- Write the horizontal edges of row `r` (`2 * (n - 1)` words) into `dst`. -/
wram_def writeAugHorizRow (gN, n, r, dst) {
  base := gN + r * n
  lim := n - 1
  for c in 0 .. lim {
    u := base + c
    mem[dst + c + c] := u
    mem[dst + c + c + 1] := u + 1
  }
  return dst + lim + lim
}

def augHorizRowWords (gN n r : ℕ) : List ℕ :=
  flatEdgePairs ((List.range (n - 1)).map fun c => (augGridVert gN n r c, augGridVert gN n r (c + 1)))

theorem augHorizRowWords_length (gN n r : ℕ) :
    (augHorizRowWords gN n r).length = 2 * (n - 1) := by
  simp [augHorizRowWords, flatEdgePairs_length]

def writeAugHorizRowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gN, n, r, ro) args =>
    ⨆ dst : ℕ,
      ⌜args = [gN, n, r, dst] ∧ 1 ≤ n ∧
        gN + r * n + n < 2 ^ w ∧
        dst + 2 * (n - 1) + ro < 2 ^ w⌝ *
      Assn.tank dst (2 * (n - 1) + ro)
  post := fun (gN, n, r, ro) args ret =>
    ⨆ dst : ℕ,
      ⌜args = [gN, n, r, dst] ∧ ret = dst + 2 * (n - 1)⌝ *
      Assn.list dst (augHorizRowWords gN n r) *
      Assn.tank (dst + 2 * (n - 1)) ro

def writeAugHorizRowCost (n : ℕ) : ℕ := 50 * n + 60

private def horizRowPrefix (gN n r c : ℕ) : List ℕ :=
  ((List.range c).flatMap fun k => [augGridVert gN n r k, augGridVert gN n r (k + 1)]) ++
    List.replicate (2 * (n - 1) - 2 * c) 0

private theorem horizRowPrefix_length {gN n r c : ℕ} (hc : c ≤ n - 1) :
    (horizRowPrefix gN n r c).length = 2 * (n - 1) := by
  have h1 : ((List.range c).flatMap fun k => [augGridVert gN n r k, augGridVert gN n r (k + 1)]).length = 2 * c := by
    induction c with
    | zero => simp
    | succ k ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  simp [horizRowPrefix, h1]; wr_omega

private theorem horizRowPrefix_set_two {gN n r c : ℕ} (hc : c < n - 1) :
    ((horizRowPrefix gN n r c).set (c + c) (gN + r * n + c)).set (c + c + 1) (gN + r * n + c + 1) =
      horizRowPrefix gN n r (c + 1) := by
  have h1 : ∀ k, ((List.range k).flatMap fun i => [augGridVert gN n r i, augGridVert gN n r (i + 1)]).length = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ m ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  have hlen := horizRowPrefix_length (gN := gN) (r := r) (show c ≤ n - 1 by wr_omega)
  have hlenS := horizRowPrefix_length (gN := gN) (r := r) (show c + 1 ≤ n - 1 by wr_omega)
  apply List.ext_getElem (by simp [hlen, hlenS])
  intro j hj _
  have hjr : j < 2 * (n - 1) := by simp [hlen] at hj; exact hj
  have hsplit : horizRowPrefix gN n r (c + 1) =
      ((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n r (i + 1)]) ++
      ([augGridVert gN n r c, augGridVert gN n r (c + 1)] ++ List.replicate (2 * (n - 1) - 2 * (c + 1)) 0) := by
    simp [horizRowPrefix, List.range_succ, List.flatMap_append, List.append_assoc]
  rw [List.getElem_set, List.getElem_set]
  by_cases hj2 : c + c + 1 = j
  · subst hj2
    simp only [↓reduceIte, hsplit]
    rw [List.getElem_append_right (by rw [h1]; wr_omega)]
    have hidx : c + c + 1 - ((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n r (i + 1)]).length = 1 := by
      rw [h1]; wr_omega
    rw [List.getElem_append_left (by rw [hidx]; simp)]
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    simp [augGridVert]; wr_omega
  · by_cases hj1' : c + c = j
    · subst hj1'
      simp only [hj2, ↓reduceIte, hsplit]
      rw [List.getElem_append_right (by rw [h1]; wr_omega)]
      have hidx : c + c - ((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n r (i + 1)]).length = 0 := by
        rw [h1]; wr_omega
      rw [List.getElem_append_left (by rw [hidx]; simp)]
      simp only [hidx, List.getElem_cons_zero]
      simp [augGridVert]
    · simp only [hj2, hj1', ↓reduceIte]
      have hL : (horizRowPrefix gN n r c)[j]'(by wr_omega) =
          (((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n r (i + 1)]) ++
            List.replicate (2 * (n - 1) - 2 * c) 0)[j]'(by rw [List.length_append, h1, List.length_replicate]; wr_omega) := rfl
      have hR : (horizRowPrefix gN n r (c + 1))[j]'(by wr_omega) =
          (((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n r (i + 1)]) ++
            ([augGridVert gN n r c, augGridVert gN n r (c + 1)] ++
              List.replicate (2 * (n - 1) - 2 * (c + 1)) 0))[j]'(by
                rw [List.length_append, List.length_append, h1, List.length_cons, List.length_cons,
                  List.length_nil, List.length_replicate]; wr_omega) := by
        simp only [hsplit]
      rw [hL, hR]
      by_cases hlt : j < 2 * c
      · rw [List.getElem_append_left (by rw [h1]; wr_omega), List.getElem_append_left (by rw [h1]; wr_omega)]
      · rw [List.getElem_append_right (by rw [h1]; wr_omega), List.getElem_append_right (by rw [h1]; wr_omega),
          List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; rw [h1]; wr_omega)]
        simp

theorem writeAugHorizRow_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeAugHorizRow) :
    Meets w p f ((writeAugHorizRowSpec w).withCost fun x _ => writeAugHorizRowCost x.2.1) := by
  sep_enter ⟨gN, n, r, ro⟩ with hn1 hbfit hdfit
  sep_step -- base := gN + r * n
  sep_step -- lim := n - 1
  sep_apply Assn.tank_take dst (2 * (n - 1)) ro
  sep_apply (show Assn.list dst (List.replicate (2 * (n - 1)) 0) =
      Assn.list dst (horizRowPrefix gN n r 0) by simp [horizRowPrefix])
  sep_for (fun c (u_old : ℕ) =>
    ⟨[gN, n, r, dst, gN + r * n, n - 1, c, u_old],
      c ≤ n - 1,
      40 * (n - 1 - c) + 20,
      [Assn.list dst (horizRowPrefix gN n r c), Assn.tank (dst + 2 * (n - 1)) ro]⟩)
    with u_old
  · have hlen := horizRowPrefix_length (gN := gN) (r := r) (show c ≤ n - 1 by wr_omega)
    sep_run
    subst hu
    rw [horizRowPrefix_set_two hhi]
  · have hfull : horizRowPrefix gN n r (n - 1) = augHorizRowWords gN n r := by
      simp [horizRowPrefix, augHorizRowWords, flatEdgePairs, List.flatMap_map]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_run
  · unfold writeAugHorizRowCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-- Write all horizontal edges of the `m × n` grid into `dst` by calling `writeAugHorizRow`. -/
wram_def writeAugHoriz (rowP : ℕ) (gN, m, n, dst) {
  pos := dst
  for r in 0 .. m {
    pos := rowP(gN, n, r, pos)
    tmp := 0
  }
  return pos
}

def writeAugHorizSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gN, m, n, ro) args =>
    ⨆ dst : ℕ,
      ⌜args = [gN, m, n, dst] ∧ 1 ≤ n ∧
        gN + m * n < 2 ^ w ∧
        dst + 2 * (m * (n - 1)) + ro < 2 ^ w⌝ *
      Assn.tank dst (2 * (m * (n - 1)) + ro)
  post := fun (gN, m, n, ro) args ret =>
    ⨆ dst : ℕ,
      ⌜args = [gN, m, n, dst] ∧ ret = dst + 2 * (m * (n - 1))⌝ *
      Assn.list dst (flatEdgePairs (augHorizEdges gN m n)) *
      Assn.tank (dst + 2 * (m * (n - 1))) ro

def writeAugHorizCost (m n : ℕ) : ℕ := m * (50 * n + 115) + 40

private def horizPrefix (gN n r : ℕ) : List ℕ :=
  (List.range r).flatMap (augHorizRowWords gN n)

private theorem horizPrefix_length (gN n r : ℕ) :
    (horizPrefix gN n r).length = 2 * (r * (n - 1)) := by
  induction r with
  | zero => simp [horizPrefix]
  | succ k ih =>
    simp only [horizPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, augHorizRowWords_length] at ih ⊢
    rw [ih, Nat.succ_mul]; ring

private theorem horizPrefix_eq_flat (gN m n : ℕ) :
    horizPrefix gN n m = flatEdgePairs (augHorizEdges gN m n) := by
  induction m with
  | zero => simp [horizPrefix, augHorizEdges, flatEdgePairs]
  | succ k ih =>
    simp only [horizPrefix, augHorizEdges, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, flatEdgePairs_append] at ih ⊢
    rw [ih]; rfl

theorem writeAugHoriz_meets {w : ℕ} {p : Program} {f rowP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (writeAugHoriz rowP))
    (hrow : Meets w p rowP ((writeAugHorizRowSpec w).withCost fun x _ => writeAugHorizRowCost x.2.1)) :
    Meets w p f ((writeAugHorizSpec w).withCost fun x _ => writeAugHorizCost x.2.1 x.2.2.1) := by
  sep_enter ⟨gN, m, n, ro⟩ with hn1 hbfit hdfit
  sep_step -- pos := dst
  have h0 : Assn.tank dst (2 * (m * (n - 1)) + ro) =
      Assn.list dst (horizPrefix gN n 0) *
      Assn.tank (dst + 2 * (0 * (n - 1))) (2 * ((m - 0) * (n - 1)) + ro) := by
    simp [horizPrefix]
  sep_apply h0
  sep_for (fun r =>
    ⟨[gN, m, n, dst, dst + 2 * (r * (n - 1)), r, 0],
      r ≤ m,
      (m - r) * (50 * n + 100) + 20,
      [Assn.list dst (horizPrefix gN n r),
       Assn.tank (dst + 2 * (r * (n - 1))) (2 * ((m - r) * (n - 1)) + ro)]⟩)
  · have hrem : 2 * ((m - r) * (n - 1)) + ro =
        2 * (n - 1) + (2 * ((m - (r + 1)) * (n - 1)) + ro) := by
      have h1 : m - r = (m - (r + 1)) + 1 := by wr_omega
      rw [h1]; ring
    have hmul_le : (r + 1) * n ≤ m * n := Nat.mul_le_mul_right n hhi
    rw [Nat.succ_mul] at hmul_le
    have hmul_e : (r + 1) * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right (n - 1) hhi
    rw [Nat.succ_mul] at hmul_e
    have hsum_e : r * (n - 1) + (m - r) * (n - 1) = m * (n - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by wr_omega)]
    sep_apply (congrArg (Assn.tank (dst + 2 * (r * (n - 1)))) hrem)
    sep_step from (gN, n, r, 2 * ((m - (r + 1)) * (n - 1)) + ro)
    have hcat : Assn.list dst (horizPrefix gN n r) *
        Assn.list (dst + 2 * (r * (n - 1))) (augHorizRowWords gN n r) =
        Assn.list dst (horizPrefix gN n (r + 1)) := by
      have hl := horizPrefix_length gN n r
      rw [← hl, ← Assn.list_append]
      congr 1; simp [horizPrefix, List.range_succ, List.flatMap_append]
    sep_apply hcat
    have hadd : dst + 2 * (r * (n - 1)) + 2 * (n - 1) = dst + 2 * ((r + 1) * (n - 1)) := by ring
    sep_step -- tmp := 0
    unfold writeAugHorizRowCost; push_cast; wr_linarith
  · sep_apply (congrArg (Assn.list dst) (horizPrefix_eq_flat gN m n))
    simp only [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
    sep_run
  · unfold writeAugHorizCost; simp only [Nat.sub_zero]; push_cast; wr_linarith

/-- Write the vertical edges between row `r` and row `r + 1` (`2 * n` words) into `dst`. -/
wram_def writeAugVertRow (gN, n, r, dst) {
  base := gN + r * n
  for c in 0 .. n {
    u := base + c
    mem[dst + c + c] := u
    mem[dst + c + c + 1] := u + n
  }
  return dst + n + n
}

def augVertRowWords (gN n r : ℕ) : List ℕ :=
  flatEdgePairs ((List.range n).map fun c => (augGridVert gN n r c, augGridVert gN n (r + 1) c))

theorem augVertRowWords_length (gN n r : ℕ) :
    (augVertRowWords gN n r).length = 2 * n := by
  simp [augVertRowWords, flatEdgePairs_length]

def writeAugVertRowSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gN, n, r, ro) args =>
    ⨆ dst : ℕ,
      ⌜args = [gN, n, r, dst] ∧
        gN + (r + 2) * n < 2 ^ w ∧
        dst + 2 * n + ro < 2 ^ w⌝ *
      Assn.tank dst (2 * n + ro)
  post := fun (gN, n, r, ro) args ret =>
    ⨆ dst : ℕ,
      ⌜args = [gN, n, r, dst] ∧ ret = dst + 2 * n⌝ *
      Assn.list dst (augVertRowWords gN n r) *
      Assn.tank (dst + 2 * n) ro

def writeAugVertRowCost (n : ℕ) : ℕ := 50 * n + 60

private def vertRowPrefix (gN n r c : ℕ) : List ℕ :=
  ((List.range c).flatMap fun k => [augGridVert gN n r k, augGridVert gN n (r + 1) k]) ++
    List.replicate (2 * n - 2 * c) 0

private theorem vertRowPrefix_length {gN n r c : ℕ} (hc : c ≤ n) :
    (vertRowPrefix gN n r c).length = 2 * n := by
  have h1 : ((List.range c).flatMap fun k => [augGridVert gN n r k, augGridVert gN n (r + 1) k]).length = 2 * c := by
    induction c with
    | zero => simp
    | succ k ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  simp [vertRowPrefix, h1]; wr_omega

private theorem vertRowPrefix_set_two {gN n r c : ℕ} (hc : c < n) :
    ((vertRowPrefix gN n r c).set (c + c) (gN + r * n + c)).set (c + c + 1) (gN + r * n + c + n) =
      vertRowPrefix gN n r (c + 1) := by
  have h1 : ∀ k, ((List.range k).flatMap fun i => [augGridVert gN n r i, augGridVert gN n (r + 1) i]).length = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ m ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  have hlen := vertRowPrefix_length (gN := gN) (r := r) (show c ≤ n by wr_omega)
  have hlenS := vertRowPrefix_length (gN := gN) (r := r) (show c + 1 ≤ n by wr_omega)
  apply List.ext_getElem (by simp [hlen, hlenS])
  intro j hj _
  have hjr : j < 2 * n := by simp [hlen] at hj; exact hj
  have hsplit : vertRowPrefix gN n r (c + 1) =
      ((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n (r + 1) i]) ++
      ([augGridVert gN n r c, augGridVert gN n (r + 1) c] ++ List.replicate (2 * n - 2 * (c + 1)) 0) := by
    simp [vertRowPrefix, List.range_succ, List.flatMap_append, List.append_assoc]
  rw [List.getElem_set, List.getElem_set]
  by_cases hj2 : c + c + 1 = j
  · subst hj2
    simp only [↓reduceIte, hsplit]
    rw [List.getElem_append_right (by rw [h1]; wr_omega)]
    have hidx : c + c + 1 - ((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n (r + 1) i]).length = 1 := by
      rw [h1]; wr_omega
    rw [List.getElem_append_left (by rw [hidx]; simp)]
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    simp [augGridVert, Nat.succ_mul]; wr_omega
  · by_cases hj1' : c + c = j
    · subst hj1'
      simp only [hj2, ↓reduceIte, hsplit]
      rw [List.getElem_append_right (by rw [h1]; wr_omega)]
      have hidx : c + c - ((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n (r + 1) i]).length = 0 := by
        rw [h1]; wr_omega
      rw [List.getElem_append_left (by rw [hidx]; simp)]
      simp only [hidx, List.getElem_cons_zero]
      simp [augGridVert]
    · simp only [hj2, hj1', ↓reduceIte]
      have hL : (vertRowPrefix gN n r c)[j]'(by wr_omega) =
          (((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n (r + 1) i]) ++
            List.replicate (2 * n - 2 * c) 0)[j]'(by rw [List.length_append, h1, List.length_replicate]; wr_omega) := rfl
      have hR : (vertRowPrefix gN n r (c + 1))[j]'(by wr_omega) =
          (((List.range c).flatMap fun i => [augGridVert gN n r i, augGridVert gN n (r + 1) i]) ++
            ([augGridVert gN n r c, augGridVert gN n (r + 1) c] ++
              List.replicate (2 * n - 2 * (c + 1)) 0))[j]'(by
                rw [List.length_append, List.length_append, h1, List.length_cons, List.length_cons,
                  List.length_nil, List.length_replicate]; wr_omega) := by
        simp only [hsplit]
      rw [hL, hR]
      by_cases hlt : j < 2 * c
      · rw [List.getElem_append_left (by rw [h1]; wr_omega), List.getElem_append_left (by rw [h1]; wr_omega)]
      · rw [List.getElem_append_right (by rw [h1]; wr_omega), List.getElem_append_right (by rw [h1]; wr_omega),
          List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; rw [h1]; wr_omega)]
        simp

theorem writeAugVertRow_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeAugVertRow) :
    Meets w p f ((writeAugVertRowSpec w).withCost fun x _ => writeAugVertRowCost x.2.1) := by
  sep_enter ⟨gN, n, r, ro⟩ with hbfit hdfit
  have hrn : r * n + n + n = (r + 2) * n := by rw [Nat.add_mul]; wr_omega
  sep_step -- base := gN + r * n
  sep_apply Assn.tank_take dst (2 * n) ro
  sep_apply (show Assn.list dst (List.replicate (2 * n) 0) =
      Assn.list dst (vertRowPrefix gN n r 0) by simp [vertRowPrefix])
  sep_for (fun c (u_old : ℕ) =>
    ⟨[gN, n, r, dst, gN + r * n, c, u_old],
      c ≤ n,
      40 * (n - c) + 20,
      [Assn.list dst (vertRowPrefix gN n r c), Assn.tank (dst + 2 * n) ro]⟩)
    with u_old
  · have hlen := vertRowPrefix_length (gN := gN) (r := r) (show c ≤ n by wr_omega)
    sep_run
    subst hu
    rw [vertRowPrefix_set_two hhi]
  · have hfull : vertRowPrefix gN n r n = augVertRowWords gN n r := by
      simp [vertRowPrefix, augVertRowWords, flatEdgePairs, List.flatMap_map]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_run
  · unfold writeAugVertRowCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-- Write all vertical edges of the `m × n` grid into `dst` by calling `writeAugVertRow`. -/
wram_def writeAugVert (rowP : ℕ) (gN, m, n, dst) {
  pos := dst
  lim := m - 1
  for r in 0 .. lim {
    pos := rowP(gN, n, r, pos)
    tmp := 0
  }
  return pos
}

def writeAugVertSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gN, m, n, ro) args =>
    ⨆ dst : ℕ,
      ⌜args = [gN, m, n, dst] ∧ 1 ≤ m ∧
        gN + m * n < 2 ^ w ∧
        dst + 2 * ((m - 1) * n) + ro < 2 ^ w⌝ *
      Assn.tank dst (2 * ((m - 1) * n) + ro)
  post := fun (gN, m, n, ro) args ret =>
    ⨆ dst : ℕ,
      ⌜args = [gN, m, n, dst] ∧ ret = dst + 2 * ((m - 1) * n)⌝ *
      Assn.list dst (flatEdgePairs (augVertEdges gN m n)) *
      Assn.tank (dst + 2 * ((m - 1) * n)) ro

def writeAugVertCost (m n : ℕ) : ℕ := m * (50 * n + 115) + 45

private def vertPrefix (gN n r : ℕ) : List ℕ :=
  (List.range r).flatMap (augVertRowWords gN n)

private theorem vertPrefix_length (gN n r : ℕ) :
    (vertPrefix gN n r).length = 2 * (r * n) := by
  induction r with
  | zero => simp [vertPrefix]
  | succ k ih =>
    simp only [vertPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, augVertRowWords_length] at ih ⊢
    rw [ih, Nat.succ_mul]; ring

private theorem vertPrefix_eq_flat (gN m n : ℕ) :
    vertPrefix gN n (m - 1) = flatEdgePairs (augVertEdges gN m n) := by
  have haux : ∀ k, vertPrefix gN n k =
      flatEdgePairs ((List.range k).flatMap fun r =>
        (List.range n).map fun c => (augGridVert gN n r c, augGridVert gN n (r + 1) c)) := by
    intro k; induction k with
    | zero => simp [vertPrefix, flatEdgePairs]
    | succ s ih =>
      simp only [vertPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, flatEdgePairs_append] at ih ⊢
      rw [ih]; rfl
  exact haux (m - 1)

theorem writeAugVert_meets {w : ℕ} {p : Program} {f rowP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (writeAugVert rowP))
    (hrow : Meets w p rowP ((writeAugVertRowSpec w).withCost fun x _ => writeAugVertRowCost x.2.1)) :
    Meets w p f ((writeAugVertSpec w).withCost fun x _ => writeAugVertCost x.2.1 x.2.2.1) := by
  sep_enter ⟨gN, m, n, ro⟩ with hm1 hbfit hdfit
  sep_step -- pos := dst
  sep_step -- lim := m - 1
  have h0 : Assn.tank dst (2 * ((m - 1) * n) + ro) =
      Assn.list dst (vertPrefix gN n 0) *
      Assn.tank (dst + 2 * (0 * n)) (2 * ((m - 1 - 0) * n) + ro) := by
    simp [vertPrefix]
  sep_apply h0
  sep_for (fun r =>
    ⟨[gN, m, n, dst, dst + 2 * (r * n), m - 1, r, 0],
      r ≤ m - 1,
      (m - 1 - r) * (50 * n + 100) + 20,
      [Assn.list dst (vertPrefix gN n r),
       Assn.tank (dst + 2 * (r * n)) (2 * ((m - 1 - r) * n) + ro)]⟩)
  · have hrem : 2 * ((m - 1 - r) * n) + ro =
        2 * n + (2 * ((m - 1 - (r + 1)) * n) + ro) := by
      have h1 : m - 1 - r = (m - 1 - (r + 1)) + 1 := by wr_omega
      rw [h1]; ring
    have hmul_le : (r + 2) * n ≤ m * n := Nat.mul_le_mul_right n (by wr_omega)
    have hmul_e : (r + 1) * n ≤ (m - 1) * n := Nat.mul_le_mul_right n hhi
    rw [Nat.succ_mul] at hmul_e
    have hsum_e : r * n + (m - 1 - r) * n = (m - 1) * n := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (by wr_omega)]
    sep_apply (congrArg (Assn.tank (dst + 2 * (r * n))) hrem)
    sep_step from (gN, n, r, 2 * ((m - 1 - (r + 1)) * n) + ro)
    have hcat : Assn.list dst (vertPrefix gN n r) *
        Assn.list (dst + 2 * (r * n)) (augVertRowWords gN n r) =
        Assn.list dst (vertPrefix gN n (r + 1)) := by
      have hl := vertPrefix_length gN n r
      rw [← hl, ← Assn.list_append]
      congr 1; simp [vertPrefix, List.range_succ, List.flatMap_append]
    sep_apply hcat
    have hadd : dst + 2 * (r * n) + 2 * n = dst + 2 * ((r + 1) * n) := by ring
    sep_step -- tmp := 0
    unfold writeAugVertRowCost; push_cast; wr_linarith
  · sep_apply (congrArg (Assn.list dst) (vertPrefix_eq_flat gN m n))
    simp only [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
    sep_run
  · unfold writeAugVertCost; simp only [Nat.sub_zero]
    have hle : (m - 1) * (50 * n + 109) ≤ m * (50 * n + 115) :=
      Nat.mul_le_mul (by wr_omega) (by wr_omega)
    have hleZ : (((m - 1) * (50 * n + 109) : ℕ) : ℤ) ≤ ((m * (50 * n + 115) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hle
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by wr_omega
    push_cast at hleZ ⊢; rw [hcast] at hleZ ⊢; wr_linarith

/-! ## Section 4: `writeAugTermEdges`, `writeAugBotEdges`, and `writeAugTerms` -/

/-- Write the `m` terminal attachment edges (`2 * m` words) at `dst` (for `1 ≤ n`). -/
wram_def writeAugTermEdges (gN, m, n, dst) {
  tBase := gN + m * n
  for r in 0 .. m {
    mem[dst + r + r] := tBase + r
    mem[dst + r + r + 1] := gN + r * n
  }
  return dst + m + m
}

def writeAugTermEdgesSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (gN, m, n, ro) args =>
    ⨆ dst : ℕ,
      ⌜args = [gN, m, n, dst] ∧ 1 ≤ n ∧
        gN + m * n + m < 2 ^ w ∧
        dst + 2 * m + ro < 2 ^ w⌝ *
      Assn.tank dst (2 * m + ro)
  post := fun (gN, m, n, ro) args ret =>
    ⨆ dst : ℕ,
      ⌜args = [gN, m, n, dst] ∧ ret = dst + 2 * m⌝ *
      Assn.list dst (flatEdgePairs (augTermEdges gN m n)) *
      Assn.tank (dst + 2 * m) ro

def writeAugTermEdgesCost (m : ℕ) : ℕ := 50 * m + 55

private def termEdgesPrefix (gN m n r : ℕ) : List ℕ :=
  ((List.range r).flatMap fun k => [augTermVert gN m n k, augGridVert gN n k 0]) ++
    List.replicate (2 * m - 2 * r) 0

private theorem termEdgesPrefix_length {gN m n r : ℕ} (hr : r ≤ m) :
    (termEdgesPrefix gN m n r).length = 2 * m := by
  have h1 : ((List.range r).flatMap fun k => [augTermVert gN m n k, augGridVert gN n k 0]).length = 2 * r := by
    induction r with
    | zero => simp
    | succ k ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  simp [termEdgesPrefix, h1]; wr_omega

private theorem termEdgesPrefix_set_two {gN m n r : ℕ} (hr : r < m) :
    ((termEdgesPrefix gN m n r).set (r + r) (gN + m * n + r)).set (r + r + 1) (gN + r * n) =
      termEdgesPrefix gN m n (r + 1) := by
  have h1 : ∀ k, ((List.range k).flatMap fun i => [augTermVert gN m n i, augGridVert gN n i 0]).length = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ s ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  have hlen := termEdgesPrefix_length (gN := gN) (n := n) (show r ≤ m by wr_omega)
  have hlenS := termEdgesPrefix_length (gN := gN) (n := n) (show r + 1 ≤ m by wr_omega)
  apply List.ext_getElem (by simp [hlen, hlenS])
  intro j hj _
  have hjr : j < 2 * m := by simp [hlen] at hj; exact hj
  have hsplit : termEdgesPrefix gN m n (r + 1) =
      ((List.range r).flatMap fun i => [augTermVert gN m n i, augGridVert gN n i 0]) ++
      ([augTermVert gN m n r, augGridVert gN n r 0] ++ List.replicate (2 * m - 2 * (r + 1)) 0) := by
    simp [termEdgesPrefix, List.range_succ, List.flatMap_append, List.append_assoc]
  rw [List.getElem_set, List.getElem_set]
  by_cases hj2 : r + r + 1 = j
  · subst hj2
    simp only [↓reduceIte, hsplit]
    rw [List.getElem_append_right (by rw [h1]; wr_omega)]
    have hidx : r + r + 1 - ((List.range r).flatMap fun i => [augTermVert gN m n i, augGridVert gN n i 0]).length = 1 := by
      rw [h1]; wr_omega
    rw [List.getElem_append_left (by rw [hidx]; simp)]
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
    simp [augGridVert]
  · by_cases hj1' : r + r = j
    · subst hj1'
      simp only [hj2, ↓reduceIte, hsplit]
      rw [List.getElem_append_right (by rw [h1]; wr_omega)]
      have hidx : r + r - ((List.range r).flatMap fun i => [augTermVert gN m n i, augGridVert gN n i 0]).length = 0 := by
        rw [h1]; wr_omega
      rw [List.getElem_append_left (by rw [hidx]; simp)]
      simp only [hidx, List.getElem_cons_zero]
      simp [augTermVert]
    · simp only [hj2, hj1', ↓reduceIte]
      have hL : (termEdgesPrefix gN m n r)[j]'(by wr_omega) =
          (((List.range r).flatMap fun i => [augTermVert gN m n i, augGridVert gN n i 0]) ++
            List.replicate (2 * m - 2 * r) 0)[j]'(by rw [List.length_append, h1, List.length_replicate]; wr_omega) := rfl
      have hR : (termEdgesPrefix gN m n (r + 1))[j]'(by wr_omega) =
          (((List.range r).flatMap fun i => [augTermVert gN m n i, augGridVert gN n i 0]) ++
            ([augTermVert gN m n r, augGridVert gN n r 0] ++
              List.replicate (2 * m - 2 * (r + 1)) 0))[j]'(by
                rw [List.length_append, List.length_append, h1, List.length_cons, List.length_cons,
                  List.length_nil, List.length_replicate]; wr_omega) := by
        simp only [hsplit]
      rw [hL, hR]
      by_cases hlt : j < 2 * r
      · rw [List.getElem_append_left (by rw [h1]; wr_omega), List.getElem_append_left (by rw [h1]; wr_omega)]
      · rw [List.getElem_append_right (by rw [h1]; wr_omega), List.getElem_append_right (by rw [h1]; wr_omega),
          List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; rw [h1]; wr_omega)]
        simp

theorem writeAugTermEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeAugTermEdges) :
    Meets w p f ((writeAugTermEdgesSpec w).withCost fun x _ => writeAugTermEdgesCost x.2.1) := by
  sep_enter ⟨gN, m, n, ro⟩ with hn1 hbfit hdfit
  sep_step -- tBase := gN + m * n
  sep_apply Assn.tank_take dst (2 * m) ro
  sep_apply (show Assn.list dst (List.replicate (2 * m) 0) =
      Assn.list dst (termEdgesPrefix gN m n 0) by simp [termEdgesPrefix])
  sep_for (fun r =>
    ⟨[gN, m, n, dst, gN + m * n, r],
      r ≤ m,
      40 * (m - r) + 20,
      [Assn.list dst (termEdgesPrefix gN m n r), Assn.tank (dst + 2 * m) ro]⟩)
  · have hlen := termEdgesPrefix_length (gN := gN) (n := n) (show r ≤ m by wr_omega)
    have hmul : r * n ≤ m * n := Nat.mul_le_mul_right n (by wr_omega)
    sep_run
    rw [termEdgesPrefix_set_two hhi]
  · have hfull : termEdgesPrefix gN m n m = flatEdgePairs (augTermEdges gN m n) := by
      have hn0 : 0 < n := by wr_omega
      simp [termEdgesPrefix, augTermEdges, hn0, flatEdgePairs, List.flatMap_map]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_run
  · unfold writeAugTermEdgesCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-- Write the `n` bottom attachment edges (`2 * n` words) at `dst` (for `1 ≤ m`). -/
wram_def writeAugBotEdges (gN, n, sitesPtr, dst) {
  for c in 0 .. n {
    s := mem[sitesPtr + c]
    mem[dst + c + c] := gN + c
    mem[dst + c + c + 1] := s
  }
  return dst + n + n
}

def writeAugBotEdgesSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (gN, m, sites, ro) args =>
    ⨆ (sitesPtr : ℕ) (dst : ℕ),
      ⌜args = [gN, sites.length, sitesPtr, dst] ∧ 1 ≤ m ∧
        gN + sites.length < 2 ^ w ∧
        sitesPtr + sites.length < 2 ^ w ∧
        dst + 2 * sites.length + ro < 2 ^ w⌝ *
      Assn.list sitesPtr sites * Assn.tank dst (2 * sites.length + ro)
  post := fun (gN, m, sites, ro) args ret =>
    ⨆ (sitesPtr : ℕ) (dst : ℕ),
      ⌜args = [gN, sites.length, sitesPtr, dst] ∧ ret = dst + 2 * sites.length⌝ *
      Assn.list sitesPtr sites *
      Assn.list dst (flatEdgePairs (augBotEdges gN m sites)) *
      Assn.tank (dst + 2 * sites.length) ro

def writeAugBotEdgesCost (n : ℕ) : ℕ := 50 * n + 50

private def botEdgesPrefix (gN : ℕ) (sites : List ℕ) (c : ℕ) : List ℕ :=
  ((List.range c).flatMap fun k => [augGridVert gN sites.length 0 k, sites.getD k 0]) ++
    List.replicate (2 * sites.length - 2 * c) 0

private theorem botEdgesPrefix_length {gN : ℕ} {sites : List ℕ} {c : ℕ} (hc : c ≤ sites.length) :
    (botEdgesPrefix gN sites c).length = 2 * sites.length := by
  have h1 : ((List.range c).flatMap fun k => [augGridVert gN sites.length 0 k, sites.getD k 0]).length = 2 * c := by
    induction c with
    | zero => simp
    | succ k ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  simp [botEdgesPrefix]; wr_omega

private theorem botEdgesPrefix_set_two {gN : ℕ} {sites : List ℕ} {c : ℕ} (hc : c < sites.length) :
    ((botEdgesPrefix gN sites c).set (c + c) (gN + c)).set (c + c + 1) (sites[c]'hc) =
      botEdgesPrefix gN sites (c + 1) := by
  have h1 : ∀ k, ((List.range k).flatMap fun i => [augGridVert gN sites.length 0 i, sites.getD i 0]).length = 2 * k := by
    intro k; induction k with
    | zero => simp
    | succ s ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  have hlen := botEdgesPrefix_length (gN := gN) (sites := sites) (show c ≤ sites.length by wr_omega)
  have hlenS := botEdgesPrefix_length (gN := gN) (sites := sites) (show c + 1 ≤ sites.length by wr_omega)
  apply List.ext_getElem (by simp [hlen, hlenS])
  intro j hj _
  have hjr : j < 2 * sites.length := by simp [hlen] at hj; exact hj
  have hsplit : botEdgesPrefix gN sites (c + 1) =
      ((List.range c).flatMap fun i => [augGridVert gN sites.length 0 i, sites.getD i 0]) ++
      ([augGridVert gN sites.length 0 c, sites.getD c 0] ++ List.replicate (2 * sites.length - 2 * (c + 1)) 0) := by
    simp [botEdgesPrefix, List.range_succ, List.flatMap_append, List.append_assoc]
  rw [List.getElem_set, List.getElem_set]
  by_cases hj2 : c + c + 1 = j
  · subst hj2
    simp only [↓reduceIte, hsplit]
    rw [List.getElem_append_right (by rw [h1]; wr_omega)]
    have hidx : c + c + 1 - ((List.range c).flatMap fun i => [augGridVert gN sites.length 0 i, sites.getD i 0]).length = 1 := by
      rw [h1]; wr_omega
    rw [List.getElem_append_left (by rw [hidx]; simp)]
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero, List.getD_eq_getElem sites 0 hc]
  · by_cases hj1' : c + c = j
    · subst hj1'
      simp only [hj2, ↓reduceIte, hsplit]
      rw [List.getElem_append_right (by rw [h1]; wr_omega)]
      have hidx : c + c - ((List.range c).flatMap fun i => [augGridVert gN sites.length 0 i, sites.getD i 0]).length = 0 := by
        rw [h1]; wr_omega
      rw [List.getElem_append_left (by rw [hidx]; simp)]
      simp only [hidx, List.getElem_cons_zero]
      simp [augGridVert]
    · simp only [hj2, hj1', ↓reduceIte]
      have hL : (botEdgesPrefix gN sites c)[j]'(by wr_omega) =
          (((List.range c).flatMap fun i => [augGridVert gN sites.length 0 i, sites.getD i 0]) ++
            List.replicate (2 * sites.length - 2 * c) 0)[j]'(by rw [List.length_append, h1, List.length_replicate]; wr_omega) := rfl
      have hR : (botEdgesPrefix gN sites (c + 1))[j]'(by wr_omega) =
          (((List.range c).flatMap fun i => [augGridVert gN sites.length 0 i, sites.getD i 0]) ++
            ([augGridVert gN sites.length 0 c, sites.getD c 0] ++
              List.replicate (2 * sites.length - 2 * (c + 1)) 0))[j]'(by
                rw [List.length_append, List.length_append, h1, List.length_cons, List.length_cons,
                  List.length_nil, List.length_replicate]; wr_omega) := by
        simp only [hsplit]
      rw [hL, hR]
      by_cases hlt : j < 2 * c
      · rw [List.getElem_append_left (by rw [h1]; wr_omega), List.getElem_append_left (by rw [h1]; wr_omega)]
      · rw [List.getElem_append_right (by rw [h1]; wr_omega), List.getElem_append_right (by rw [h1]; wr_omega),
          List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; rw [h1]; wr_omega)]
        simp

theorem writeAugBotEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeAugBotEdges) :
    Meets w p f ((writeAugBotEdgesSpec w).withCost fun x _ => writeAugBotEdgesCost x.2.2.1.length) := by
  sep_enter ⟨gN, m, sites, ro⟩ with hm1 hbfit hsfit hdfit
  sep_apply Assn.tank_take dst (2 * sites.length) ro
  sep_apply (show Assn.list dst (List.replicate (2 * sites.length) 0) =
      Assn.list dst (botEdgesPrefix gN sites 0) by simp [botEdgesPrefix])
  sep_for (fun c (s_old : ℕ) =>
    ⟨[gN, sites.length, sitesPtr, dst, c, s_old],
      c ≤ sites.length,
      40 * (sites.length - c) + 20,
      [Assn.list sitesPtr sites, Assn.list dst (botEdgesPrefix gN sites c),
       Assn.tank (dst + 2 * sites.length) ro]⟩)
    with s_old
  · have hlen := botEdgesPrefix_length (gN := gN) (sites := sites) (show c ≤ sites.length by wr_omega)
    sep_run
    rw [botEdgesPrefix_set_two hhi]
  · have hfull : botEdgesPrefix gN sites sites.length = flatEdgePairs (augBotEdges gN m sites) := by
      have hm0 : 0 < m := by wr_omega
      simp [botEdgesPrefix, augBotEdges, hm0, flatEdgePairs, List.flatMap_map]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_run
  · unfold writeAugBotEdgesCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-- Write the `m` row terminals `augTerminals S m` at `dst`. -/
wram_def writeAugTerms (gN, m, n, dst) {
  tBase := gN + m * n
  for r in 0 .. m {
    mem[dst + r] := tBase + r
  }
  return dst + m
}

def writeAugTermsSpec (w : ℕ) : Spec (Society × ℕ × ℕ) where
  pre := fun (S, m, ro) args =>
    ⨆ dst : ℕ,
      ⌜args = [S.graph.n, m, S.sites.length, dst] ∧
        S.graph.n + m * S.sites.length + m < 2 ^ w ∧
        dst + m + ro < 2 ^ w⌝ *
      Assn.tank dst (m + ro)
  post := fun (S, m, ro) args ret =>
    ⨆ dst : ℕ,
      ⌜args = [S.graph.n, m, S.sites.length, dst] ∧ ret = dst + m⌝ *
      Assn.list dst (augTerminals S m) * Assn.tank (dst + m) ro

def writeAugTermsCost (m : ℕ) : ℕ := 40 * m + 45

private def termsPrefix (gN m n r : ℕ) : List ℕ :=
  ((List.range r).map fun k => augTermVert gN m n k) ++ List.replicate (m - r) 0

private theorem termsPrefix_length {gN m n r : ℕ} (hr : r ≤ m) :
    (termsPrefix gN m n r).length = m := by
  simp [termsPrefix]; wr_omega

private theorem termsPrefix_set {gN m n r : ℕ} (hr : r < m) :
    (termsPrefix gN m n r).set r (gN + m * n + r) = termsPrefix gN m n (r + 1) := by
  have hlen := termsPrefix_length (gN := gN) (n := n) (show r ≤ m by wr_omega)
  have hlenS := termsPrefix_length (gN := gN) (n := n) (show r + 1 ≤ m by wr_omega)
  apply List.ext_getElem (by simp [hlen, hlenS])
  intro j hj _
  have hjm : j < m := by simp [hlen] at hj; exact hj
  rw [List.getElem_set]
  by_cases hrj : r = j
  · subst hrj
    simp only [↓reduceIte, termsPrefix]
    rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
    rfl
  · simp only [hrj, ↓reduceIte, termsPrefix]
    by_cases hlt : j < r
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_map, List.getElem_range,
        List.getElem_append_left (by simp; wr_omega), List.getElem_map, List.getElem_range]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_replicate,
        List.getElem_append_right (by simp; wr_omega), List.getElem_replicate]

theorem writeAugTerms_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some writeAugTerms) :
    Meets w p f ((writeAugTermsSpec w).withCost fun x _ => writeAugTermsCost x.2.1) := by
  sep_enter ⟨S, m, ro⟩ with hbfit hdfit
  sep_step -- tBase := gN + m * n
  sep_apply Assn.tank_take dst m ro
  sep_apply (show Assn.list dst (List.replicate m 0) =
      Assn.list dst (termsPrefix S.graph.n m S.sites.length 0) by simp [termsPrefix])
  sep_for (fun r =>
    ⟨[S.graph.n, m, S.sites.length, dst, S.graph.n + m * S.sites.length, r],
      r ≤ m,
      30 * (m - r) + 15,
      [Assn.list dst (termsPrefix S.graph.n m S.sites.length r), Assn.tank (dst + m) ro]⟩)
  · have hlen := termsPrefix_length (gN := S.graph.n) (n := S.sites.length) (show r ≤ m by wr_omega)
    sep_run
    rw [termsPrefix_set hhi]
  · have hfull : termsPrefix S.graph.n m S.sites.length m = augTerminals S m := by
      simp [termsPrefix, augTerminals]
    sep_apply (congrArg (Assn.list dst) hfull)
    sep_run
  · unfold writeAugTermsCost; simp only [Nat.sub_zero]; push_cast; wr_omega

/-! ## Section 5: `buildAugGrid` -/

/-- Build `(augGridGraph S m).encode` at `gOut` followed immediately by `augTerminals S m` at
`xOut = gOut + (augGridGraph S m).encode.length`, returning `xOut`. -/
wram_def buildAugGrid (copyP horizP vertP termEP botEP termsP : ℕ) (sPtr, m, gOut) {
  gN := mem[sPtr]
  gM := mem[sPtr + 1]
  sitesHdr := sPtr + 2 + gM + gM
  n := mem[sitesHdr]
  augN := gN + m * n + m
  augM := gM + m * (n - 1) + (m - 1) * n + m + n
  mem[gOut] := augN
  mem[gOut + 1] := augM
  p1 := copyP(sPtr + 2, gOut + 2, gM + gM)
  p2 := horizP(gN, m, n, p1)
  p3 := vertP(gN, m, n, p2)
  p4 := termEP(gN, m, n, p3)
  xOut := botEP(gN, n, sitesHdr + 1, p4)
  endPtr := termsP(gN, m, n, xOut)
  return xOut
}

def buildAugGridSpace (S : Society) (m : ℕ) : ℕ :=
  (augGridGraph S m).encode.length + m

def buildAugGridCost (S : Society) (m : ℕ) : ℕ :=
  80 * S.graph.m + m * (100 * S.sites.length + 340) + 50 * S.sites.length + 450

def buildAugGridSpec (w : ℕ) : Spec (Society × ℕ × ℕ) where
  pre := fun (S, m, ro) args =>
    ⨆ (sPtr : ℕ) (gOut : ℕ),
      ⌜args = [sPtr, m, gOut] ∧ 1 ≤ m ∧ 1 ≤ S.sites.length ∧
        (augGridGraph S m).n < 2 ^ w ∧
        (augGridGraph S m).m < 2 ^ w ∧
        sPtr + S.encode.length < 2 ^ w ∧
        gOut + buildAugGridSpace S m + ro < 2 ^ w⌝ *
      Assn.list sPtr S.encode *
      Assn.tank gOut (buildAugGridSpace S m + ro)
  post := fun (S, m, ro) args ret =>
    ⨆ (sPtr : ℕ) (gOut : ℕ),
      ⌜args = [sPtr, m, gOut] ∧ ret = gOut + (augGridGraph S m).encode.length⌝ *
      Assn.list sPtr S.encode *
      Assn.list gOut (augGridGraph S m).encode *
      Assn.list (gOut + (augGridGraph S m).encode.length) (augTerminals S m) *
      Assn.tank (gOut + buildAugGridSpace S m) ro

theorem buildAugGrid_meets {w : ℕ} {p : Program} {f copyP horizP vertP termEP botEP termsP : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (buildAugGrid copyP horizP vertP termEP botEP termsP))
    (hcopy : Meets w p copyP ((copyAugWordsSpec w).withCost fun x _ => copyAugWordsCost x.1.length))
    (hhoriz : Meets w p horizP ((writeAugHorizSpec w).withCost fun x _ => writeAugHorizCost x.2.1 x.2.2.1))
    (hvert : Meets w p vertP ((writeAugVertSpec w).withCost fun x _ => writeAugVertCost x.2.1 x.2.2.1))
    (htermE : Meets w p termEP ((writeAugTermEdgesSpec w).withCost fun x _ => writeAugTermEdgesCost x.2.1))
    (hbotE : Meets w p botEP ((writeAugBotEdgesSpec w).withCost fun x _ => writeAugBotEdgesCost x.2.2.1.length))
    (hterms : Meets w p termsP ((writeAugTermsSpec w).withCost fun x _ => writeAugTermsCost x.2.1)) :
    Meets w p f ((buildAugGridSpec w).withCost fun x _ => buildAugGridCost x.1 x.2.1) := by
  sep_enter ⟨S, m, ro⟩ with hm1 hn1 hNfit hMfit hsfit hgfit
  wr_set gN := S.graph.n
  wr_set gM := S.graph.m
  wr_set n := S.sites.length
  have haugN : (augGridGraph S m).n = gN + m * n + m := rfl
  have haugM : (augGridGraph S m).m = gM + m * (n - 1) + (m - 1) * n + m + n := by
    have hm0 : 0 < m := by wr_omega
    have hn0 : 0 < S.sites.length := by wr_omega
    rw [augGridGraph_m S m]; simp [hm0, hn0, gM, n]
  have helen : (augGridGraph S m).encode.length =
      2 + 2 * gM + 2 * (m * (n - 1)) + 2 * ((m - 1) * n) + 2 * m + 2 * n := by
    rw [augGridGraph_encode_length, haugM]; wr_omega
  have hflat_len : (flatEdgePairs S.graph.edges).length = 2 * gM := flatEdgePairs_length S.graph.edges
  have hs_split : Assn.list sPtr S.encode =
      (sPtr ↦ gN) * (sPtr + 1 ↦ gM) *
      Assn.list (sPtr + 2) (flatEdgePairs S.graph.edges) *
      (sPtr + 2 + 2 * gM ↦ n) *
      Assn.list (sPtr + 2 + 2 * gM + 1) S.sites := by
    rw [society_encode_split, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [Assn.list_cons, Assn.list_nil, List.length_append, List.length_cons, List.length_nil,
      hflat_len, gN, gM, n, mul_one, mul_assoc]
    have h1 : sPtr + (0 + 1 + 1) = sPtr + 2 := by wr_omega
    have h2 : sPtr + (0 + 1 + 1 + 2 * S.graph.m) = sPtr + 2 + 2 * S.graph.m := by wr_omega
    have h3 : sPtr + (0 + 1 + 1 + 2 * S.graph.m + (0 + 1)) = sPtr + 2 + 2 * S.graph.m + 1 := by wr_omega
    rw [h1, h2, h3]
  have hs_len : S.encode.length = 2 + 2 * gM + 1 + n := by
    rw [society_encode_split]; simp [hflat_len, n]; wr_omega
  sep_apply hs_split
  sep_step -- gN := mem[sPtr]
  sep_step -- gM := mem[sPtr + 1]
  sep_step -- sitesHdr := sPtr + 2 + gM + gM
  sep_step -- n := mem[sitesHdr]
  sep_step -- augN := gN + m * n + m
  sep_step -- augM := ...
  have hsp_eq : buildAugGridSpace S m + ro =
      2 + (2 * gM + (2 * (m * (n - 1)) + (2 * ((m - 1) * n) + (2 * m + (2 * n + (m + ro)))))) := by
    unfold buildAugGridSpace; wr_omega
  sep_apply (congrArg (Assn.tank gOut) hsp_eq)
  sep_apply Assn.tank_take gOut 2 _
  sep_apply (show Assn.list gOut (List.replicate 2 0) = (gOut ↦ 0) * (gOut + 1 ↦ 0) by
    simp [List.replicate, Assn.list_cons, Assn.list_nil])
  sep_step -- mem[gOut] := augN
  sep_step -- mem[gOut + 1] := augM
  sep_step from (flatEdgePairs S.graph.edges,
    2 * (m * (n - 1)) + (2 * ((m - 1) * n) + (2 * m + (2 * n + (m + ro)))))
  sep_step from (gN, m, n, 2 * ((m - 1) * n) + (2 * m + (2 * n + (m + ro))))
  sep_step from (gN, m, n, 2 * m + (2 * n + (m + ro)))
  sep_step from (gN, m, n, 2 * n + (m + ro))
  have hgn_lt : gN + S.sites.length < 2 ^ w := by
    have h1 : 1 * n ≤ m * n := Nat.mul_le_mul_right n hm1
    wr_omega
  sep_step from (gN, m, S.sites, m + ro)
  sep_step from (S, m, ro)
  -- Reassemble `S.encode` and `(augGridGraph S m).encode`!
  sep_apply hs_split.symm
  have haug_cat : (gOut ↦ gN + m * n + m) * (gOut + 1 ↦ gM + m * (n - 1) + (m - 1) * n + m + n) *
      Assn.list (gOut + 2) (flatEdgePairs S.graph.edges) *
      Assn.list (gOut + 2 + 2 * gM) (flatEdgePairs (augHorizEdges gN m n)) *
      Assn.list (gOut + 2 + 2 * gM + 2 * (m * (n - 1))) (flatEdgePairs (augVertEdges gN m n)) *
      Assn.list (gOut + 2 + 2 * gM + 2 * (m * (n - 1)) + 2 * ((m - 1) * n))
        (flatEdgePairs (augTermEdges gN m n)) *
      Assn.list (gOut + 2 + 2 * gM + 2 * (m * (n - 1)) + 2 * ((m - 1) * n) + 2 * m)
        (flatEdgePairs (augBotEdges gN m S.sites)) =
      Assn.list gOut (augGridGraph S m).encode := by
    have hn0 : 0 < S.sites.length := by wr_omega
    rw [augGridGraph_encode_eq S m, haugN, haugM]
    simp only [Assn.list_append, Assn.list_cons, Assn.list_nil, List.length_append,
      List.length_cons, List.length_nil, flatEdgePairs_length, augHorizEdges_length,
      augVertEdges_length, augTermEdges, hn0, ↓reduceIte, List.length_map, List.length_range,
      gN, gM, n, mul_one, mul_assoc]
    have h1 : gOut + (0 + 1 + 1) = gOut + 2 := by wr_omega
    have h2 : gOut + (0 + 1 + 1 + 2 * S.graph.edges.length) = gOut + 2 + 2 * S.graph.edges.length := by wr_omega
    have h3 : gOut + (0 + 1 + 1 + 2 * S.graph.edges.length + 2 * (m * (S.sites.length - 1))) =
        gOut + 2 + 2 * S.graph.edges.length + 2 * (m * (S.sites.length - 1)) := by wr_omega
    have h4 : gOut + (0 + 1 + 1 + 2 * S.graph.edges.length + 2 * (m * (S.sites.length - 1)) +
        2 * ((m - 1) * S.sites.length)) =
        gOut + 2 + 2 * S.graph.edges.length + 2 * (m * (S.sites.length - 1)) +
        2 * ((m - 1) * S.sites.length) := by wr_omega
    have h5 : gOut + (0 + 1 + 1 + 2 * S.graph.edges.length + 2 * (m * (S.sites.length - 1)) +
        2 * ((m - 1) * S.sites.length) + 2 * m) =
        gOut + 2 + 2 * S.graph.edges.length + 2 * (m * (S.sites.length - 1)) +
        2 * ((m - 1) * S.sites.length) + 2 * m := by wr_omega
    simp only [Graph.m, h1, h2, h3, h4, h5]
  have hp1_eq : p1 = gOut + 2 + 2 * gM := by rw [hp1, hflat_len]
  have hp2_eq : p2 = gOut + 2 + 2 * gM + 2 * (m * (n - 1)) := by rw [hp2, hp1_eq]
  have hp3_eq : p3 = gOut + 2 + 2 * gM + 2 * (m * (n - 1)) + 2 * ((m - 1) * n) := by rw [hp3, hp2_eq]
  have hp4_eq : p4 = gOut + 2 + 2 * gM + 2 * (m * (n - 1)) + 2 * ((m - 1) * n) + 2 * m := by rw [hp4, hp3_eq]
  have hxOut_eq : xOut = gOut + (augGridGraph S m).encode.length := by rw [hxOut, hp4_eq]; wr_omega
  have hend_eq : xOut + m = gOut + buildAugGridSpace S m := by unfold buildAugGridSpace; wr_omega
  rw [hp1_eq, hp2_eq, hp3_eq, hp4_eq] at *
  sep_apply haug_cat
  sep_apply (congrArg (fun a => Assn.list a (augTerminals S m)) hxOut_eq)
  sep_apply (congrArg (fun a => Assn.tank a ro) hend_eq)
  rw [hxOut_eq]
  sep_step -- return xOut
  unfold buildAugGridCost copyAugWordsCost writeAugHorizCost writeAugVertCost
    writeAugTermEdgesCost writeAugBotEdgesCost writeAugTermsCost
  rw [hflat_len]
  dsimp only [gM, n]
  push_cast; wr_linarith

/-! ## Section 6: `emitRotCrookedPerm`, `genRotCrookedShift`, and `genRotCrookedMatchings` -/

/-- Check whether the permutation `π` at `pPtr` (`length = u`) is crooked
(`π[0] ≠ u - 1 ∧ π[u - 1] ≠ 0`), and if so emit `encPairs (rotPermToPairs u s π)` at `outPos`
and return `outPos + 1 + 2 * u`, else return `outPos`. -/
wram_def emitRotCrookedPerm (u, s, pPtr, outPos) {
  p0 := mem[pPtr + 0]
  pl := mem[pPtr + (u - 1)]
  if p0 == u - 1 {
    return outPos
  } else {
    if pl == 0 {
      return outPos
    } else {
      m := u + u
      mem[outPos] := u
      for i in 0 .. u {
        v := mem[pPtr + i]
        a := (s + i) % m
        b := (s + u + v) % m
        mem[outPos + 1 + i + i] := a
        mem[outPos + 1 + i + i + 1] := b
      }
      return outPos + 1 + m
    }
  }
}

def emitRotCrookedPermSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (u, s, π, ro) args =>
    ⨆ (pPtr : ℕ) (outPos : ℕ),
      ⌜args = [u, s, pPtr, outPos] ∧ 1 ≤ u ∧ s < u ∧ π.Perm (List.range u) ∧
        3 * u < 2 ^ w ∧
        outPos + (1 + 2 * u) + ro < 2 ^ w⌝ *
      Assn.list pPtr π *
      Assn.tank outPos (1 + 2 * u + ro)
  post := fun (u, s, π, ro) args ret =>
    ⨆ (pPtr : ℕ) (outPos : ℕ),
      let em : List ℕ :=
        if π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 then encPairs (rotPermToPairs u s π) else []
      ⌜args = [u, s, pPtr, outPos] ∧ ret = outPos + em.length⌝ *
      Assn.list pPtr π *
      Assn.list outPos em *
      Assn.tank (outPos + em.length) (1 + 2 * u - em.length + ro)

def emitRotCrookedPermCost (u : ℕ) : ℕ := 75 * u + 80

private def rotPairsPrefix (u s : ℕ) (π : List ℕ) (i : ℕ) : List ℕ :=
  ((List.range i).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]) ++
    List.replicate (2 * u - 2 * i) 0

private theorem rotPairsPrefix_length {u s i : ℕ} (π : List ℕ) (hi : i ≤ u) :
    (rotPairsPrefix u s π i).length = 2 * u := by
  have h1 : ((List.range i).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]).length = 2 * i := by
    induction i with
    | zero => simp
    | succ k ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  simp [rotPairsPrefix]; wr_omega

private theorem rotPairsPrefix_set_two {u s i : ℕ} (π : List ℕ) (hi : i < u) :
    ((rotPairsPrefix u s π i).set (i + i) ((s + i) % (u + u))).set (i + i + 1)
      ((s + u + π.getD i 0) % (u + u)) = rotPairsPrefix u s π (i + 1) := by
  have h2u : u + u = 2 * u := by wr_omega
  rw [h2u]
  have h1 : ∀ m, ((List.range m).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]).length = 2 * m := by
    intro m; induction m with
    | zero => simp
    | succ k ih => simp [List.range_succ, List.flatMap_append]; wr_omega
  have hlen := rotPairsPrefix_length (u := u) (s := s) π (show i ≤ u by wr_omega)
  have hlenS := rotPairsPrefix_length (u := u) (s := s) π (show i + 1 ≤ u by wr_omega)
  apply List.ext_getElem (by simp [hlen, hlenS])
  intro j hj _
  have hjr : j < 2 * u := by simp [hlen] at hj; exact hj
  have hsplit : rotPairsPrefix u s π (i + 1) =
      ((List.range i).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]) ++
      ([(s + i) % (2 * u), (s + u + π.getD i 0) % (2 * u)] ++ List.replicate (2 * u - 2 * (i + 1)) 0) := by
    simp [rotPairsPrefix, List.range_succ, List.flatMap_append, List.append_assoc]
  rw [List.getElem_set, List.getElem_set]
  by_cases hj2 : i + i + 1 = j
  · subst hj2
    simp only [↓reduceIte, hsplit]
    rw [List.getElem_append_right (by rw [h1]; wr_omega)]
    have hidx : i + i + 1 - ((List.range i).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]).length = 1 := by
      rw [h1]; wr_omega
    rw [List.getElem_append_left (by rw [hidx]; simp)]
    simp only [hidx, List.getElem_cons_succ, List.getElem_cons_zero]
  · by_cases hj1' : i + i = j
    · subst hj1'
      simp only [hj2, ↓reduceIte, hsplit]
      rw [List.getElem_append_right (by rw [h1]; wr_omega)]
      have hidx : i + i - ((List.range i).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]).length = 0 := by
        rw [h1]; wr_omega
      rw [List.getElem_append_left (by rw [hidx]; simp)]
      simp only [hidx, List.getElem_cons_zero]
    · simp only [hj2, hj1', ↓reduceIte]
      have hL : (rotPairsPrefix u s π i)[j]'(by wr_omega) =
          (((List.range i).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]) ++
            List.replicate (2 * u - 2 * i) 0)[j]'(by rw [List.length_append, h1, List.length_replicate]; wr_omega) := rfl
      have hR : (rotPairsPrefix u s π (i + 1))[j]'(by wr_omega) =
          (((List.range i).flatMap fun k => [(s + k) % (2 * u), (s + u + π.getD k 0) % (2 * u)]) ++
            ([(s + i) % (2 * u), (s + u + π.getD i 0) % (2 * u)] ++
              List.replicate (2 * u - 2 * (i + 1)) 0))[j]'(by
                rw [List.length_append, List.length_append, h1, List.length_cons, List.length_cons,
                  List.length_nil, List.length_replicate]; wr_omega) := by
        simp only [hsplit]
      rw [hL, hR]
      by_cases hlt : j < 2 * i
      · rw [List.getElem_append_left (by rw [h1]; wr_omega), List.getElem_append_left (by rw [h1]; wr_omega)]
      · rw [List.getElem_append_right (by rw [h1]; wr_omega), List.getElem_append_right (by rw [h1]; wr_omega),
          List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; rw [h1]; wr_omega)]
        simp

theorem emitRotCrookedPerm_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some emitRotCrookedPerm) :
    Meets w p f ((emitRotCrookedPermSpec w).withCost fun x _ => emitRotCrookedPermCost x.1) := by
  sep_enter ⟨u, s, π, ro⟩ with hu1 hsu hπ h3u hofit
  have hπlen : π.length = u := hπ.length_eq.trans List.length_range
  have hπlt : ∀ i < u, π.getD i 0 < u := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_range.mp (hπ.subset (List.getElem_mem _))
  have hget0 : π[0]'(by wr_omega) = π.getD 0 0 := (List.getD_eq_getElem _ _ _).symm
  have hgetl : π[u - 1]'(by wr_omega) = π.getD (u - 1) 0 := (List.getD_eq_getElem _ _ _).symm
  sep_step -- p0 := mem[pPtr + 0]
  sep_step -- pl := mem[pPtr + (u - 1)]
  subst hpl
  sep_step -- if p0 == u - 1
  · have hnot : ¬ (π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0) := by
      have h0 : π[0]'(by wr_omega) = u - 1 := by simpa using hcond
      rw [hget0] at h0; exact fun h => h.1 h0
    have hem : (if π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 then
        encPairs (rotPermToPairs u s π) else []) = [] := ite_eq_right hnot
    sep_step
    · rw [hem]; simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
      sep_entail; unfold emitRotCrookedPermCost; push_cast; wr_omega
    · rw [hem]; simp
  · sep_step -- if pl == 0
    · have hnot : ¬ (π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0) := by
        have hl : π[u - 1]'(by wr_omega) = 0 := by
          have hsub : pPtr + (u - 1) - pPtr = u - 1 := by wr_omega
          simpa [hsub] using hcond_1
        rw [hgetl] at hl; exact fun h => h.2 hl
      have hem : (if π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 then
          encPairs (rotPermToPairs u s π) else []) = [] := ite_eq_right hnot
      sep_step
      · rw [hem]; simp only [List.length_nil, Nat.add_zero, Nat.sub_zero, Assn.list_nil, one_mul]
        sep_entail; unfold emitRotCrookedPermCost; push_cast; wr_omega
      · rw [hem]; simp
    · have hcr : π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 := by
        have h0 : π[0]'(by wr_omega) ≠ u - 1 := by simpa using hcond
        have hl : π[u - 1]'(by wr_omega) ≠ 0 := by
          have hsub : pPtr + (u - 1) - pPtr = u - 1 := by wr_omega
          simpa [hsub] using hcond_1
        rw [hget0] at h0; rw [hgetl] at hl; exact ⟨h0, hl⟩
      have hem : (if π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 then
          encPairs (rotPermToPairs u s π) else []) = encPairs (rotPermToPairs u s π) := ite_eq_left hcr
      sep_step -- m := u + u
      sep_apply Assn.tank_take outPos (1 + 2 * u) ro
      sep_apply (show Assn.list outPos (List.replicate (1 + 2 * u) 0) =
          (outPos ↦ 0) * Assn.list (outPos + 1) (rotPairsPrefix u s π 0) by
        simp [rotPairsPrefix, Nat.add_comm 1 (2 * u), List.replicate_succ, Assn.list_cons])
      sep_step -- mem[outPos] := u
      sep_for (fun i (st : ℕ × ℕ × ℕ) =>
        ⟨[u, s, pPtr, outPos, π[pPtr + 0 - pPtr]'(by wr_omega), π[pPtr + (u - 1) - pPtr]'(by wr_omega),
          u + u, i, st.1, st.2.1, st.2.2],
          i ≤ u,
          60 * (u - i) + 25,
          [Assn.list pPtr π, outPos ↦ u,
           Assn.list (outPos + 1) (rotPairsPrefix u s π i),
           Assn.tank (outPos + (1 + 2 * u)) ro]⟩)
        with ⟨v_old, a_old, b_old⟩
      · have hlen := rotPairsPrefix_length (u := u) (s := s) π (show i ≤ u by wr_omega)
        have hgi : π[i]'(by wr_omega) = π.getD i 0 := (List.getD_eq_getElem _ _ _).symm
        have hpi_lt : π.getD i 0 < u := hπlt i hhi
        sep_step -- v := mem[pPtr + i]
        sep_run
        subst ha hb
        rw [hgi, rotPairsPrefix_set_two π hhi]
      · have hfull : (outPos ↦ u) * Assn.list (outPos + 1) (rotPairsPrefix u s π u) =
            Assn.list outPos (encPairs (rotPermToPairs u s π)) := by
          have h1 : rotPairsPrefix u s π u = (rotPermToPairs u s π).flatMap fun p => [p.1, p.2] := by
            simp [rotPairsPrefix, rotPermToPairs, List.flatMap_map]
          have hlen_p : (rotPermToPairs u s π).length = u := by simp [rotPermToPairs]
          rw [h1, encPairs, hlen_p, Assn.list_cons]
        sep_apply hfull
        have hel : (encPairs (rotPermToPairs u s π)).length = 1 + 2 * u := by
          rw [encPairs_length]; simp [rotPermToPairs]
        sep_step
        · rw [hem]
        · rw [hem, hel]; simp only [Nat.sub_self, Nat.zero_add]; sep_entail
        · rw [hem, hel]; wr_omega
      · unfold emitRotCrookedPermCost; push_cast; wr_omega

/-- Matchings generated for a single shift `s` over `idx ∈ 0 .. k - 1`. -/
def rotShiftMatchingsPrefix (u s k : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range k).filterMap fun idx =>
    let π := unrankPerm u idx
    if π.getD 0 0 ≠ u - 1 ∧ π.getD (u - 1) 0 ≠ 0 then
      some (rotPermToPairs u s π)
    else none

theorem rotShiftMatchingsPrefix_length_le (u s k : ℕ) :
    (rotShiftMatchingsPrefix u s k).length ≤ k := by
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem rotShiftMatchingsPrefix_enc_length (u s k : ℕ) :
    ((rotShiftMatchingsPrefix u s k).flatMap encPairs).length =
      (rotShiftMatchingsPrefix u s k).length * (1 + 2 * u) := by
  have hall : ∀ m ∈ rotShiftMatchingsPrefix u s k, (encPairs m).length = 1 + 2 * u := by
    intro m hm
    simp only [rotShiftMatchingsPrefix, List.mem_filterMap, List.mem_range] at hm
    obtain ⟨idx, _, h⟩ := hm
    split_ifs at h with hc
    have hmeq := (Option.some.inj h).symm
    rw [hmeq, encPairs_length]; simp [rotPermToPairs]
  have haux : ∀ (ls : List (List (ℕ × ℕ))), (∀ m ∈ ls, (encPairs m).length = 1 + 2 * u) →
      (ls.flatMap encPairs).length = ls.length * (1 + 2 * u) := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons a tl ih =>
      intro h
      rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
        ih (fun m hm => h m (List.mem_cons_of_mem _ hm)), List.length_cons, Nat.succ_mul]
      ring
  exact haux _ hall

/-- Emit all crooked matchings for a single rotation shift `s < u`, returning the new `outPos`. -/
wram_def genRotCrookedShift (unrankP emitRotP : ℕ) (u, s, fact, pPtr, outPos) {
  pos := outPos
  for idx in 0 .. fact {
    x := unrankP(u, idx, pPtr)
    pos := emitRotP(u, s, pPtr, pos)
    tmp := 0
  }
  return pos
}

def genRotCrookedShiftSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (u, s, initP, ro) args =>
    ⨆ (pPtr : ℕ) (outPos : ℕ),
      ⌜args = [u, s, Nat.factorial u, pPtr, outPos] ∧ 1 ≤ u ∧ s < u ∧
        initP.length = u ∧ 3 * u < 2 ^ w ∧ Nat.factorial u < 2 ^ w ∧
        pPtr + u < 2 ^ w ∧
        outPos + Nat.factorial u * (1 + 2 * u) + ro < 2 ^ w⌝ *
      Assn.list pPtr initP *
      Assn.tank outPos (Nat.factorial u * (1 + 2 * u) + ro)
  post := fun (u, s, _, ro) args ret =>
    ⨆ (pPtr : ℕ) (outPos : ℕ) (finP : List ℕ),
      let enc := (rotShiftMatchingsPrefix u s (Nat.factorial u)).flatMap encPairs
      ⌜args = [u, s, Nat.factorial u, pPtr, outPos] ∧
        finP.length = u ∧ ret = outPos + enc.length⌝ *
      Assn.list pPtr finP *
      Assn.list outPos enc *
      Assn.tank (outPos + enc.length) (Nat.factorial u * (1 + 2 * u) - enc.length + ro)

def genRotCrookedShiftCost (u : ℕ) : ℕ :=
  Nat.factorial u * (210 * u + 245) + 45

theorem genRotCrookedShift_meets {w : ℕ} {p : Program} {f unrankP emitRotP : ℕ} (hw : 1 < 2 ^ w)
    (hproc : p.procs[f]? = some (genRotCrookedShift unrankP emitRotP))
    (hunr : Meets w p unrankP ((unrankOnePermSpec w).withCost fun x _ => unrankOnePermCost x.1))
    (hemit : Meets w p emitRotP ((emitRotCrookedPermSpec w).withCost fun x _ => emitRotCrookedPermCost x.1)) :
    Meets w p f ((genRotCrookedShiftSpec w).withCost fun x _ => genRotCrookedShiftCost x.1) := by
  sep_enter ⟨u, s, initP, ro⟩ with hu1 hsu hinit h3u hfacfit hpfit hofit
  sep_step -- pos := outPos
  have h0 : Assn.tank outPos (Nat.factorial u * (1 + 2 * u) + ro) =
      Assn.list outPos ((rotShiftMatchingsPrefix u s 0).flatMap encPairs) *
      Assn.tank (outPos + ((rotShiftMatchingsPrefix u s 0).flatMap encPairs).length)
        (Nat.factorial u * (1 + 2 * u) - ((rotShiftMatchingsPrefix u s 0).flatMap encPairs).length + ro) := by
    simp [rotShiftMatchingsPrefix]
  sep_apply h0
  sep_for (fun idx (st : List ℕ × ℕ) =>
    let enc := (rotShiftMatchingsPrefix u s idx).flatMap encPairs
    ⟨[u, s, Nat.factorial u, pPtr, outPos, outPos + enc.length, idx, st.2, 0],
      idx ≤ Nat.factorial u ∧ st.1.length = u,
      (Nat.factorial u - idx) * (210 * u + 230) + 20,
      [Assn.list pPtr st.1,
       Assn.list outPos enc,
       Assn.tank (outPos + enc.length) (Nat.factorial u * (1 + 2 * u) - enc.length + ro)]⟩)
    with ⟨curP, x_old⟩
  · wr_set enc := (rotShiftMatchingsPrefix u s idx).flatMap encPairs
    have hms_le : (rotShiftMatchingsPrefix u s idx).length ≤ idx := rotShiftMatchingsPrefix_length_le u s idx
    have henc_len : enc.length = (rotShiftMatchingsPrefix u s idx).length * (1 + 2 * u) :=
      rotShiftMatchingsPrefix_enc_length u s idx
    have hroom : 1 + 2 * u ≤ Nat.factorial u * (1 + 2 * u) - enc.length := by
      have h1 : (rotShiftMatchingsPrefix u s idx).length + 1 ≤ Nat.factorial u := by wr_omega
      have h2 := Nat.mul_le_mul_right (1 + 2 * u) h1
      rw [Nat.succ_mul] at h2; wr_omega
    have hrem_split : Nat.factorial u * (1 + 2 * u) - enc.length + ro =
        1 + 2 * u + (Nat.factorial u * (1 + 2 * u) - enc.length - (1 + 2 * u) + ro) := by wr_omega
    have hfac_sub : Nat.factorial u - idx = (Nat.factorial u - (idx + 1)) + 1 := by wr_omega
    sep_step from (u, idx, curP)
    sep_apply (congrArg (Assn.tank (outPos + enc.length)) hrem_split)
    have hπ := unrankPerm_perm u idx
    sep_step from (u, s, unrankPerm u idx, Nat.factorial u * (1 + 2 * u) - enc.length - (1 + 2 * u) + ro)
    wr_set em : List ℕ :=
      if (unrankPerm u idx).getD 0 0 ≠ u - 1 ∧ (unrankPerm u idx).getD (u - 1) 0 ≠ 0 then
        encPairs (rotPermToPairs u s (unrankPerm u idx)) else []
    have hnext_enc : enc ++ em = (rotShiftMatchingsPrefix u s (idx + 1)).flatMap encPairs := by
      simp only [enc, em, rotShiftMatchingsPrefix, List.range_succ, List.filterMap_append,
        List.filterMap_cons, List.filterMap_nil, List.flatMap_append]
      split_ifs <;> simp
    have hcat : Assn.list outPos enc * Assn.list (outPos + enc.length) em =
        Assn.list outPos ((rotShiftMatchingsPrefix u s (idx + 1)).flatMap encPairs) := by
      rw [← Assn.list_append, hnext_enc]
    sep_apply hcat
    have helen_next : ((rotShiftMatchingsPrefix u s (idx + 1)).flatMap encPairs).length =
        enc.length + em.length := by rw [← hnext_enc, List.length_append]
    have hem_le : em.length ≤ 1 + 2 * u := by
      dsimp only [em]; split_ifs
      · rw [encPairs_length]; simp [rotPermToPairs]
      · simp
    have htank_eq : 1 + 2 * u - em.length +
        (Nat.factorial u * (1 + 2 * u) - enc.length - (1 + 2 * u) + ro) =
        Nat.factorial u * (1 + 2 * u) - ((rotShiftMatchingsPrefix u s (idx + 1)).flatMap encPairs).length + ro := by
      wr_omega
    have hptr_eq : outPos + enc.length + em.length =
        outPos + ((rotShiftMatchingsPrefix u s (idx + 1)).flatMap encPairs).length := by wr_omega
    sep_step -- tmp := 0
    · unfold unrankOnePermCost emitRotCrookedPermCost; push_cast; wr_linarith
    · exact hπ.length_eq.trans List.length_range
  · sep_step
  · unfold genRotCrookedShiftCost; simp only [Nat.sub_zero]; push_cast; wr_linarith

/-- Generate `encodeMatchings (rotatedCrookedMatchings u)` at `hp + u`, returning the end pointer. -/
wram_def genRotCrookedMatchings (shiftP : ℕ) (u, hp) {
  fact := 1
  for j in 1 .. u + 1 {
    fact := fact * j
  }
  outPos := hp + u + 1
  for s in 0 .. u {
    outPos := shiftP(u, s, fact, hp, outPos)
    tmp := 0
  }
  step := 1 + u + u
  mem[hp + u] := (outPos - (hp + u + 1)) / step
  return outPos
}

def genRotCrookedSpace (u : ℕ) : ℕ :=
  u + 1 + u * Nat.factorial u * (1 + 2 * u)

def genRotCrookedMatchingsCost (u : ℕ) : ℕ :=
  u * (Nat.factorial u * (210 * u + 250) + 120) + 45 * u + 220

def genRotCrookedMatchingsSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (u, ro) args =>
    ⨆ hp : ℕ,
      ⌜args = [u, hp] ∧ 1 ≤ u ∧
        3 * u < 2 ^ w ∧
        hp + genRotCrookedSpace u + ro < 2 ^ w⌝ *
      Assn.tank hp (genRotCrookedSpace u + ro)
  post := fun (u, ro) args ret =>
    ⨆ hp : ℕ,
      let ms := rotatedCrookedMatchings u
      ⌜args = [u, hp] ∧ ret = hp + u + (encodeMatchings ms).length ∧
        (encodeMatchings ms).length ≤ 1 + u * Nat.factorial u * (1 + 2 * u)⌝ *
      Assn.block hp u *
      Assn.list (hp + u) (encodeMatchings ms) *
      Assn.tank (hp + u + (encodeMatchings ms).length)
        (genRotCrookedSpace u - u - (encodeMatchings ms).length + ro)

private def rotMatchingsPrefix (u s : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range s).flatMap fun r => rotShiftMatchingsPrefix u r (Nat.factorial u)

private theorem rotMatchingsPrefix_length_le (u s : ℕ) :
    (rotMatchingsPrefix u s).length ≤ s * Nat.factorial u := by
  induction s with
  | zero => simp [rotMatchingsPrefix]
  | succ k ih =>
    simp only [rotMatchingsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, Nat.succ_mul] at ih ⊢
    have h1 := rotShiftMatchingsPrefix_length_le u k (Nat.factorial u)
    wr_omega

private theorem rotMatchingsPrefix_enc_length (u s : ℕ) :
    ((rotMatchingsPrefix u s).flatMap encPairs).length =
      (rotMatchingsPrefix u s).length * (1 + 2 * u) := by
  induction s with
  | zero => simp [rotMatchingsPrefix]
  | succ k ih =>
    simp only [rotMatchingsPrefix, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, Nat.add_mul] at ih ⊢
    rw [ih, rotShiftMatchingsPrefix_enc_length]

theorem encodeMatchings_rotCrooked_length_le (u : ℕ) :
    (encodeMatchings (rotatedCrookedMatchings u)).length ≤ 1 + u * Nat.factorial u * (1 + 2 * u) := by
  have heq : rotMatchingsPrefix u u = rotatedCrookedMatchings u := rfl
  have h1 := rotMatchingsPrefix_enc_length u u
  have h2 := rotMatchingsPrefix_length_le u u
  have h3 := Nat.mul_le_mul_right (1 + 2 * u) h2
  simp only [encodeMatchings, List.length_cons, ← heq, h1]
  wr_omega

theorem genRotCrookedMatchings_meets {w : ℕ} {p : Program} {f shiftP : ℕ} (hw : 1 < 2 ^ w)
    (hproc : p.procs[f]? = some (genRotCrookedMatchings shiftP))
    (hshift : Meets w p shiftP ((genRotCrookedShiftSpec w).withCost fun x _ => genRotCrookedShiftCost x.1)) :
    Meets w p f ((genRotCrookedMatchingsSpec w).withCost fun x _ => genRotCrookedMatchingsCost x.1) := by
  sep_enter ⟨u, ro⟩ with hu1 h3u hfit
  have hfac_le : Nat.factorial u ≤ genRotCrookedSpace u := by
    unfold genRotCrookedSpace
    have h1 : 1 * Nat.factorial u ≤ u * Nat.factorial u := Nat.mul_le_mul_right _ hu1
    have h2 : u * Nat.factorial u * 1 ≤ u * Nat.factorial u * (1 + 2 * u) := Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hfac_lt : Nat.factorial u < 2 ^ w := lt_of_le_of_lt hfac_le (by wr_omega)
  sep_step -- fact := 1
  sep_for (fun j =>
    ⟨[u, hp, Nat.factorial (j - 1), j, 0, 0, 0, 0],
      1 ≤ j ∧ j ≤ u + 1,
      20 * (u + 1 - j) + (u * (Nat.factorial u * (210 * u + 250) + 110) + 120),
      [Assn.tank hp (genRotCrookedSpace u + ro)]⟩)
  · have hfac_mono : Nat.factorial j ≤ Nat.factorial u := Nat.factorial_le (by wr_omega)
    have hmul_eq : Nat.factorial (j - 1) * j = Nat.factorial j := by
      have : j = (j - 1) + 1 := by wr_omega
      conv_rhs => rw [this, Nat.factorial_succ]
      rw [Nat.mul_comm]; congr 1
    sep_run
  · simp only [Nat.add_sub_cancel]
    have hgs_eq : genRotCrookedSpace u + ro =
        u + (1 + (u * Nat.factorial u * (1 + 2 * u) + ro)) := by
      unfold genRotCrookedSpace; wr_omega
    sep_apply (congrArg (Assn.tank hp) hgs_eq)
    sep_apply Assn.tank_take hp u (1 + (u * Nat.factorial u * (1 + 2 * u) + ro))
    sep_apply Assn.tank_take (hp + u) 1 (u * Nat.factorial u * (1 + 2 * u) + ro)
    sep_apply (show Assn.list (hp + u) (List.replicate 1 0) = (hp + u ↦ 0) by simp)
    sep_step -- outPos := hp + u + 1
    have hsp0 : Assn.tank (hp + u + 1) (u * Nat.factorial u * (1 + 2 * u) + ro) =
        Assn.list (hp + u + 1) ((rotMatchingsPrefix u 0).flatMap encPairs) *
        Assn.tank (hp + u + 1 + ((rotMatchingsPrefix u 0).flatMap encPairs).length)
          (u * Nat.factorial u * (1 + 2 * u) - ((rotMatchingsPrefix u 0).flatMap encPairs).length + ro) := by
      simp [rotMatchingsPrefix]
    sep_apply hsp0
    -- empty prefix has length zero
    have hlen0 : ((rotMatchingsPrefix u 0).flatMap encPairs).length = 0 := by
      simp [rotMatchingsPrefix]
    sep_for (fun s (curP : List ℕ) =>
      let enc := (rotMatchingsPrefix u s).flatMap encPairs
      ⟨[u, hp, Nat.factorial u, u + 1, hp + u + 1 + enc.length, s, 0, 0],
        s ≤ u ∧ curP.length = u,
        (u - s) * (Nat.factorial u * (210 * u + 250) + 95) + 60,
        [Assn.list hp curP, hp + u ↦ 0,
         Assn.list (hp + u + 1) enc,
         Assn.tank (hp + u + 1 + enc.length)
           (u * Nat.factorial u * (1 + 2 * u) - enc.length + ro)]⟩)
      with curP
    · wr_set enc := (rotMatchingsPrefix u s).flatMap encPairs
      have hlen_le := rotMatchingsPrefix_length_le u s
      have henc_len := rotMatchingsPrefix_enc_length u s
      have hroom : Nat.factorial u * (1 + 2 * u) ≤ u * Nat.factorial u * (1 + 2 * u) - enc.length := by
        have h1 : (s + 1) * Nat.factorial u ≤ u * Nat.factorial u := Nat.mul_le_mul_right _ hhi
        have h2 : (rotMatchingsPrefix u s).length + Nat.factorial u ≤ u * Nat.factorial u := by
          rw [Nat.succ_mul] at h1; wr_omega
        have h3 := Nat.mul_le_mul_right (1 + 2 * u) h2
        rw [Nat.add_mul] at h3; rw [henc_len]; wr_omega
      have hrem_split : u * Nat.factorial u * (1 + 2 * u) - enc.length + ro =
          Nat.factorial u * (1 + 2 * u) +
            (u * Nat.factorial u * (1 + 2 * u) - enc.length - Nat.factorial u * (1 + 2 * u) + ro) := by wr_omega
      have hus_eq : u - s = (u - (s + 1)) + 1 := by wr_omega
      have hofit_s : hp + u + 1 + enc.length + Nat.factorial u * (1 + 2 * u) +
          (u * Nat.factorial u * (1 + 2 * u) - enc.length - Nat.factorial u * (1 + 2 * u) + ro) < 2 ^ w := by
        have h1 : (s + 1) * Nat.factorial u ≤ u * Nat.factorial u := Nat.mul_le_mul_right _ hhi
        have h2 : (rotMatchingsPrefix u s).length + Nat.factorial u ≤ u * Nat.factorial u := by
          rw [Nat.succ_mul] at h1; wr_omega
        have h3 := Nat.mul_le_mul_right (1 + 2 * u) h2
        rw [Nat.add_mul] at h3
        have henc_eq : enc.length = (rotMatchingsPrefix u s).length * (1 + 2 * u) := henc_len
        wr_omega
      sep_apply (congrArg (Assn.tank (hp + u + 1 + enc.length)) hrem_split)
      sep_step from (u, s, curP,
        u * Nat.factorial u * (1 + 2 * u) - enc.length - Nat.factorial u * (1 + 2 * u) + ro)
      wr_set encS := (rotShiftMatchingsPrefix u s (Nat.factorial u)).flatMap encPairs
      have hnext_enc : enc ++ encS = (rotMatchingsPrefix u (s + 1)).flatMap encPairs := by
        simp [enc, encS, rotMatchingsPrefix, List.range_succ, List.flatMap_append]
      have hcat : Assn.list (hp + u + 1) enc * Assn.list (hp + u + 1 + enc.length) encS =
          Assn.list (hp + u + 1) ((rotMatchingsPrefix u (s + 1)).flatMap encPairs) := by
        rw [← Assn.list_append, hnext_enc]
      sep_apply hcat
      have helen_next : ((rotMatchingsPrefix u (s + 1)).flatMap encPairs).length =
          enc.length + encS.length := by rw [← hnext_enc, List.length_append]
      have hencS_le : encS.length ≤ Nat.factorial u * (1 + 2 * u) := by
        rw [show encS.length = (rotShiftMatchingsPrefix u s (Nat.factorial u)).length * (1 + 2 * u)
          from rotShiftMatchingsPrefix_enc_length u s (Nat.factorial u)]
        exact Nat.mul_le_mul_right _ (rotShiftMatchingsPrefix_length_le u s (Nat.factorial u))
      have htank_eq : Nat.factorial u * (1 + 2 * u) - encS.length +
          (u * Nat.factorial u * (1 + 2 * u) - enc.length - Nat.factorial u * (1 + 2 * u) + ro) =
          u * Nat.factorial u * (1 + 2 * u) - ((rotMatchingsPrefix u (s + 1)).flatMap encPairs).length + ro := by
        wr_omega
      have hptr_eq : hp + u + 1 + enc.length + encS.length =
          hp + u + 1 + ((rotMatchingsPrefix u (s + 1)).flatMap encPairs).length := by wr_omega
      sep_step -- tmp := 0
      unfold genRotCrookedShiftCost; push_cast; wr_linarith
    · have hfull : rotMatchingsPrefix u u = rotatedCrookedMatchings u := rfl
      have hlen_enc := rotMatchingsPrefix_enc_length u u
      have hlen_le := encodeMatchings_rotCrooked_length_le u
      have hdiv : ((rotMatchingsPrefix u u).flatMap encPairs).length / (1 + u + u) =
          (rotatedCrookedMatchings u).length := by
        rw [hlen_enc, hfull, show 1 + u + u = 1 + 2 * u by wr_omega, Nat.mul_div_cancel _ (by wr_omega)]
      sep_step -- step := 1 + u + u
      sep_step -- mem[hp + u] := ...
      rw [Nat.add_sub_cancel_left, hstep, hdiv]
      have hlist_eq : (hp + u ↦ (rotatedCrookedMatchings u).length) *
          Assn.list (hp + u + 1) ((rotMatchingsPrefix u u).flatMap encPairs) =
          Assn.list (hp + u) (encodeMatchings (rotatedCrookedMatchings u)) := by
        rw [hfull]; simp [encodeMatchings, Assn.list_cons]
      sep_apply hlist_eq
      sep_apply Assn.list_le_block hinv_2_1
      have helen_full : (encodeMatchings (rotatedCrookedMatchings u)).length =
          1 + ((rotMatchingsPrefix u u).flatMap encPairs).length := by
        simp [encodeMatchings, hfull]; wr_omega
      have hptr_final : hp + u + 1 + ((rotMatchingsPrefix u u).flatMap encPairs).length =
          hp + u + (encodeMatchings (rotatedCrookedMatchings u)).length := by wr_omega
      have hrem_final : u * Nat.factorial u * (1 + 2 * u) - ((rotMatchingsPrefix u u).flatMap encPairs).length + ro =
          genRotCrookedSpace u - u - (encodeMatchings (rotatedCrookedMatchings u)).length + ro := by
        unfold genRotCrookedSpace; wr_omega
      sep_step
  · unfold genRotCrookedMatchingsCost; push_cast; wr_linarith

end MinorDecomp
