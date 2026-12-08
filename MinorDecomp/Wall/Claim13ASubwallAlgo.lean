module

public import MinorDecomp.Wall.Claim13ALayout
public import MinorDecomp.Wram.ComponentsOff
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Linear-Time Word-RAM Subwall Mask & Off-Wall Graph Helpers (Claim 13.A)

This file implements and verifies three deterministic linear-time Word-RAM primitives used by
**Claim 13.A** (`claim:flat-wall`, Section 13; `[RS95, (9.4), (9.6)]`):

1. `markSlice`: marks every index in a slice `src[lo .. lo + len)` into a `0/1` mark array `dst`.
2. `diffMask`: computes the set-difference mark array `mIn = mSub \ mPer` (`W_sub.insideVerts`).
3. `buildOffWallGraph`: given `G.encode`, `isWallEdge`, and deletion mask `M_Z`, emits
   `(offWallGraph G isWallEdge M_Z).encode` in `O(G.m + 1)` time. Passing `isWallEdge = 0` also
   yields `(G.deleteVerts Z).encode` (keeping `n = G.n` and removing all edges incident to `Z`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

/-! ## 1. `markSlice`: mark indices `src[lo .. lo + len)` into mark array `dst` -/

/-- Pure prefix update of `markSlice`: mark elements `L[lo], …, L[lo + k - 1]` in `M`. -/
def markSlicePrefix (L M : List ℕ) (lo : ℕ) : ℕ → List ℕ
  | 0 => M
  | k + 1 =>
    let prev := markSlicePrefix L M lo k
    let v := L.getD (lo + k) 0
    if v < M.length then prev.set v 1 else prev

lemma length_markSlicePrefix (L M : List ℕ) (lo k : ℕ) :
    (markSlicePrefix L M lo k).length = M.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [markSlicePrefix]
    split_ifs <;> simp [ih]

lemma markSlicePrefix_getD_ne_zero_iff (L M : List ℕ) (lo k x : ℕ) (hx : x < M.length) :
    (markSlicePrefix L M lo k).getD x 0 ≠ 0 ↔
      M.getD x 0 ≠ 0 ∨ ∃ t < k, L.getD (lo + t) 0 = x := by
  induction k with
  | zero => simp [markSlicePrefix]
  | succ k ih =>
    simp only [markSlicePrefix]
    have hlen : (markSlicePrefix L M lo k).length = M.length := length_markSlicePrefix L M lo k
    split_ifs with hlt
    · by_cases heq : L.getD (lo + k) 0 = x
      · rw [heq, List.getD_eq_getElem _ _ (by simp [hlen, hx]), List.getElem_set_self]
        simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
        exact Or.inr ⟨k, Nat.lt_succ_self k, heq⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hx]), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega), ih]
        constructor
        · rintro (hm | ⟨t, ht, hlt'⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨t, by wr_omega, hlt'⟩
        · rintro (hm | ⟨t, ht, hlt'⟩)
          · exact Or.inl hm
          · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt'' | rfl
            · exact Or.inr ⟨t, hlt'', hlt'⟩
            · exact (heq hlt').elim
    · rw [ih]
      constructor
      · rintro (hm | ⟨t, ht, hlt'⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨t, by wr_omega, hlt'⟩
      · rintro (hm | ⟨t, ht, hlt'⟩)
        · exact Or.inl hm
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt'' | rfl
          · exact Or.inr ⟨t, hlt'', hlt'⟩
          · wr_omega

lemma markSlicePrefix_getD_lt (L M : List ℕ) (lo k x B : ℕ)
    (hM : ∀ y < M.length, M.getD y 0 < B) (hB : 1 < B) (hx : x < M.length) :
    (markSlicePrefix L M lo k).getD x 0 < B := by
  induction k with
  | zero => exact hM x hx
  | succ k ih =>
    simp only [markSlicePrefix]
    have hlen := length_markSlicePrefix L M lo k
    split_ifs with hlt
    · by_cases heq : L.getD (lo + k) 0 = x
      · rw [heq, List.getD_eq_getElem _ _ (by simp [hlen, hx]), List.getElem_set_self]; exact hB
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hx]), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact ih
    · exact ih

/-- Word-RAM procedure `markSlice`: marks `src[lo .. lo + len - 1]` into `dst[0 .. n - 1]`. -/
wram_def markSlice (src, lo, len, dst) {
  v := 0
  for k in 0 .. len {
    v := mem[src + lo + k]
    mem[dst + v] := 1
  }
  return 0
}

def markSliceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (L, M, lo, len) args =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, lo, len, dst] ∧
        lo + len ≤ L.length ∧
        (∀ t < len, L.getD (lo + t) 0 < M.length) ∧
        src + L.length < 2 ^ w ∧ dst + M.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list src L * Assn.list dst M
  post := fun (L, M, lo, len) args ret =>
    ⨆ (src : ℕ) (dst : ℕ),
      ⌜args = [src, lo, len, dst] ∧ ret = 0⌝ *
      Assn.list src L * Assn.list dst (markSlicePrefix L M lo len)

theorem markSlice_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some markSlice) :
    Meets w p f ((markSliceSpec w).withCost fun (_, _, _, len) _ => 50 * len + 30) := by
  sep_enter ⟨L, M, lo, len⟩ with hle hlt hsrc hdst hw1
  sep_run
  sep_for (fun k v_t =>
    ⟨[src, lo, len, dst, v_t, k], k ≤ len, 35 * (len - k) + 10,
      [Assn.list src L, Assn.list dst (markSlicePrefix L M lo k)]⟩) with v_t
  · have hlenk : (markSlicePrefix L M lo k).length = M.length := length_markSlicePrefix L M lo k
    have hvlt : L.getD (lo + k) 0 < M.length := hlt k (by wr_omega)
    have hidx : lo + k < L.length := by wr_omega
    have hget : L[lo + k]'hidx = L.getD (lo + k) 0 := (List.getD_eq_getElem L 0 hidx).symm
    sep_step -- v := mem[src + lo + k]
    rw [hget] at hv; subst hv
    sep_step -- mem[dst + v] := 1
    have hstep : (markSlicePrefix L M lo k).set (L.getD (lo + k) 0) 1 =
        markSlicePrefix L M lo (k + 1) := by
      simp only [markSlicePrefix]
      rw [ite_eq_left_iff.mpr (fun h => (h hvlt).elim)]
    rw [hstep]
  · sep_run

/-! ## 2. `diffMask`: compute `M_in = M_sub \ M_per` -/

/-- Pure prefix of `diffMask`: after `k` steps, entries `v < k` are `1` iff
`M_sub[v] ≠ 0 ∧ M_per[v] = 0`. -/
def diffMaskPrefix (n : ℕ) (M_sub M_per : List ℕ) : ℕ → List ℕ
  | 0 => List.replicate n 0
  | k + 1 =>
    let prev := diffMaskPrefix n M_sub M_per k
    if M_sub.getD k 0 ≠ 0 ∧ M_per.getD k 0 = 0 then prev.set k 1 else prev

lemma length_diffMaskPrefix (n : ℕ) (M_sub M_per : List ℕ) (k : ℕ) :
    (diffMaskPrefix n M_sub M_per k).length = n := by
  induction k with
  | zero => simp [diffMaskPrefix]
  | succ k ih => simp only [diffMaskPrefix]; split_ifs <;> simp [ih]

lemma diffMaskPrefix_getD_ne_zero_iff (n : ℕ) (M_sub M_per : List ℕ) (k x : ℕ) (hx : x < n) :
    (diffMaskPrefix n M_sub M_per k).getD x 0 ≠ 0 ↔
      x < k ∧ M_sub.getD x 0 ≠ 0 ∧ M_per.getD x 0 = 0 := by
  induction k with
  | zero =>
    rw [diffMaskPrefix, List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]; simp
  | succ k ih =>
    simp only [diffMaskPrefix]
    have hlen := length_diffMaskPrefix n M_sub M_per k
    split_ifs with hc
    · by_cases hxk : x = k
      · subst hxk; rw [List.getD_eq_getElem _ _ (by simp [hlen, hx]), List.getElem_set_self]
        exact ⟨fun _ => ⟨Nat.lt_succ_self x, hc.1, hc.2⟩, fun _ => one_ne_zero⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hlen, hx]), List.getElem_set_ne (by wr_omega),
          ← List.getD_eq_getElem _ 0 (by wr_omega), ih]
        wr_omega
    · rw [ih]
      constructor
      · intro ⟨h1, h2, h3⟩; exact ⟨by wr_omega, h2, h3⟩
      · intro ⟨h1, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | rfl
        · exact ⟨hlt, h2, h3⟩
        · exact (hc ⟨h2, h3⟩).elim

lemma markSet_diffMaskPrefix (n : ℕ) (M_sub M_per : List ℕ)
    (hs : M_sub.length = n) (hp : M_per.length = n) :
    markSet (diffMaskPrefix n M_sub M_per n) = markSet M_sub \ markSet M_per := by
  ext x
  simp only [markSet, Set.mem_sdiff, Set.mem_ofPred_eq, length_diffMaskPrefix, hs, hp]
  by_cases hx : x < n
  · rw [diffMaskPrefix_getD_ne_zero_iff n M_sub M_per n x hx]
    simp [hx]
  · simp [hx]

/-- Word-RAM procedure `diffMask`: sets `mIn[v] := 1` iff `mSub[v] ≠ 0 ∧ mPer[v] = 0`. -/
wram_def diffMask (n, mSub, mPer, mIn) {
  for v in 0 .. n {
    if mem[mSub + v] {
      if mem[mPer + v] {
      } else {
        mem[mIn + v] := 1
      }
    }
  }
  return 0
}

def diffMaskSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (n, M_sub, M_per) args =>
    ⨆ (mSub : ℕ) (mPer : ℕ) (mIn : ℕ),
      ⌜args = [n, mSub, mPer, mIn] ∧
        M_sub.length = n ∧ M_per.length = n ∧
        mSub + n < 2 ^ w ∧ mPer + n < 2 ^ w ∧ mIn + n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list mSub M_sub * Assn.list mPer M_per * Assn.list mIn (List.replicate n 0)
  post := fun (n, M_sub, M_per) args ret =>
    ⨆ (mSub : ℕ) (mPer : ℕ) (mIn : ℕ),
      ⌜args = [n, mSub, mPer, mIn] ∧ ret = 0⌝ *
      Assn.list mSub M_sub * Assn.list mPer M_per *
      Assn.list mIn (diffMaskPrefix n M_sub M_per n)

theorem diffMask_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some diffMask) :
    Meets w p f ((diffMaskSpec w).withCost fun (n, _, _) _ => 60 * n + 30) := by
  sep_enter ⟨n, M_sub, M_per⟩ with hs hp hmS hmP hmI hw1
  sep_for (fun v =>
    ⟨[n, mSub, mPer, mIn, v], v ≤ n, 50 * (n - v) + 10,
      [Assn.list mSub M_sub, Assn.list mPer M_per,
       Assn.list mIn (diffMaskPrefix n M_sub M_per v)]⟩)
  · have hlen := length_diffMaskPrefix n M_sub M_per v
    have hgetS : M_sub[v]'(by wr_omega) = M_sub.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgetP : M_per[v]'(by wr_omega) = M_per.getD v 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    sep_step -- if mem[mSub + v]
    · sep_step -- if mem[mPer + v]
      · have hstep : diffMaskPrefix n M_sub M_per v = diffMaskPrefix n M_sub M_per (v + 1) := by
          simp only [diffMaskPrefix, hgetS, hgetP] at hcond hcond_1 ⊢
          rw [ite_eq_right_iff.mpr (fun h => by wr_omega)]
        rw [hstep]; sep_run
      · sep_step -- mem[mIn + v] := 1
        have hstep : (diffMaskPrefix n M_sub M_per v).set v 1 =
            diffMaskPrefix n M_sub M_per (v + 1) := by
          simp only [diffMaskPrefix, hgetS, hgetP] at hcond hcond_1 ⊢
          rw [ite_eq_left_iff.mpr (fun h => (h ⟨hcond, hcond_1⟩).elim)]
        rw [hstep]
    · have hstep : diffMaskPrefix n M_sub M_per v = diffMaskPrefix n M_sub M_per (v + 1) := by
        simp only [diffMaskPrefix, hgetS] at hcond ⊢
        rw [ite_eq_right_iff.mpr (fun h => by wr_omega)]
      rw [hstep]; sep_run
  · sep_run

/-! ## 3. `buildOffWallGraph`: emit `(offWallGraph G isWallEdge M_Z).encode` -/

/-- Prefix of filtered edge pairs for `offWallGraph` over the first `k` edges of `G`. -/
def offWallPairsPrefix (G : Graph) (isWallEdge M_Z : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  ((List.finRange G.m).take k).filterMap fun j =>
    let e := G.edge j
    if isWallEdge.getD j.1 0 = 0 ∧ M_Z.getD e.1 0 = 0 ∧ M_Z.getD e.2 0 = 0 then
      some e
    else none

lemma offWallPairsPrefix_zero (G : Graph) (we mz : List ℕ) :
    offWallPairsPrefix G we mz 0 = [] := by
  simp [offWallPairsPrefix]

lemma offWallPairsPrefix_all (G : Graph) (we mz : List ℕ) :
    offWallPairsPrefix G we mz G.m = (offWallGraph G we mz).edges := by
  simp [offWallPairsPrefix, offWallGraph, List.take_of_length_le]

lemma offWallPairsPrefix_succ (G : Graph) (we mz : List ℕ) {k : ℕ} (hk : k < G.m) :
    offWallPairsPrefix G we mz (k + 1) =
      offWallPairsPrefix G we mz k ++
        (let e := G.edge ⟨k, hk⟩
         if we.getD k 0 = 0 ∧ mz.getD e.1 0 = 0 ∧ mz.getD e.2 0 = 0 then [e] else []) := by
  unfold offWallPairsPrefix
  have htake : (List.finRange G.m).take (k + 1) = (List.finRange G.m).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]
    rfl
  rw [htake, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  split_ifs <;> rfl

lemma offWallPairsPrefix_length_le (G : Graph) (we mz : List ℕ) (k : ℕ) :
    (offWallPairsPrefix G we mz k).length ≤ k := by
  unfold offWallPairsPrefix
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- Word-RAM procedure `buildOffWallGraph`: writes `(offWallGraph G we mz).encode` at `out`
(over a zeroed `(2 + 2 * G.m)`-word buffer) and returns `m_off`. -/
wram_def buildOffWallGraph (g, we, mz, out) {
  n := mem[g]
  m := mem[g + 1]
  e := g + 1 + 1
  mem[out] := n
  cnt := 0
  u := 0
  v := 0
  for j in 0 .. m {
    if mem[we + j] {
    } else {
      u := mem[e + j + j]
      v := mem[e + j + j + 1]
      if mem[mz + u] {
      } else {
        if mem[mz + v] {
        } else {
          mem[out + 1 + 1 + cnt + cnt] := u
          mem[out + 1 + 1 + cnt + cnt + 1] := v
          cnt := cnt + 1
        }
      }
    }
  }
  mem[out + 1] := cnt
  return cnt
}

def buildOffWallGraphSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, we, mz) args =>
    ⨆ (g : ℕ) (pWe : ℕ) (pMz : ℕ) (out : ℕ),
      ⌜args = [g, pWe, pMz, out] ∧
        G.IsValid ∧ we.length = G.m ∧ mz.length = G.n ∧
        g + 1 + 1 + (G.m + G.m) < 2 ^ w ∧
        pWe + G.m < 2 ^ w ∧ pMz + G.n < 2 ^ w ∧
        out + 1 + 1 + (G.m + G.m) < 2 ^ w⌝ *
      Assn.list g G.encode * Assn.list pWe we * Assn.list pMz mz *
      Assn.list out (List.replicate (2 + (G.m + G.m)) 0)
  post := fun (G, we, mz) args cnt =>
    ⨆ (g : ℕ) (pWe : ℕ) (pMz : ℕ) (out : ℕ),
      ⌜args = [g, pWe, pMz, out] ∧
        cnt = (offWallGraph G we mz).m⌝ *
      Assn.list g G.encode * Assn.list pWe we * Assn.list pMz mz *
      Assn.list out (offWallGraph G we mz).encode *
      Assn.block (out + 1 + 1 + (cnt + cnt)) (G.m + G.m - (cnt + cnt))

private lemma edgeCells_getElem_fst (G : Graph) {j : ℕ} (hj : j < G.m) :
    (edgeCells G.edges)[j + j]'(by rw [length_edgeCells]; exact Nat.add_lt_add hj hj) =
      (G.edge ⟨j, hj⟩).1 := by
  have haux : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (edgeCells es)[k + k]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).1 := by
    intro es
    induction es with
    | nil => intro k hk; simp at hk
    | cons p ps ih =>
      intro k hk
      cases k with
      | zero => simp [edgeCells]
      | succ k' =>
        have hk' : k' < ps.length := by simpa using hk
        have hstep := ih k' hk'
        have hidx : (k' + 1) + (k' + 1) = (k' + k') + 2 := by wr_omega
        have heq : edgeCells (p :: ps) = p.1 :: p.2 :: edgeCells ps := by simp [edgeCells]
        simp only [heq, hidx, List.getElem_cons_succ]
        exact hstep
  exact haux G.edges j hj

private lemma edgeCells_getElem_snd (G : Graph) {j : ℕ} (hj : j < G.m) :
    (edgeCells G.edges)[j + j + 1]'(by rw [length_edgeCells]; dsimp [Graph.m] at hj; wr_omega) =
      (G.edge ⟨j, hj⟩).2 := by
  have haux : ∀ (es : List (ℕ × ℕ)) (k : ℕ) (hk : k < es.length),
      (edgeCells es)[k + k + 1]'(by rw [length_edgeCells]; wr_omega) = (es[k]'hk).2 := by
    intro es
    induction es with
    | nil => intro k hk; simp at hk
    | cons p ps ih =>
      intro k hk
      cases k with
      | zero => simp [edgeCells]
      | succ k' =>
        have hk' : k' < ps.length := by simpa using hk
        have hstep := ih k' hk'
        have hidx : (k' + 1) + (k' + 1) + 1 = (k' + k' + 1) + 2 := by wr_omega
        have heq : edgeCells (p :: ps) = p.1 :: p.2 :: edgeCells ps := by simp [edgeCells]
        simp only [heq, hidx, List.getElem_cons_succ]
        exact hstep
  exact haux G.edges j hj

private lemma rep_split_two (out k : ℕ) :
    Assn.list out (List.replicate (2 + k) 0) =
      (out ↦ 0) * (out + 1 ↦ 0) * Assn.list (out + 1 + 1) (List.replicate k 0) := by
  rw [show 2 + k = (1 + 1) + k by wr_omega, List.replicate_add, List.replicate_add]
  simp only [List.replicate_one, Assn.list_append, Assn.list_cons, Assn.list_nil, mul_one,
    List.length_cons, List.length_nil]
  rw [show out + 1 + 1 = out + (1 + 1) by wr_omega]; ac_rfl

theorem buildOffWallGraph_meets {w : ℕ} {p : Program} {f : ℕ}
    (hproc : p.procs[f]? = some buildOffWallGraph) :
    Meets w p f ((buildOffWallGraphSpec w).withCost fun (G, _, _) _ => 120 * G.m + 80) := by
  sep_enter ⟨G, we, mz⟩ with hG hweLen hmzLen hgfit hwefit hmzfit houtfit
  sep_apply (list_encode_eq g G)
  sep_apply (rep_split_two out (G.m + G.m))
  sep_run
  have hpad0 : List.replicate (G.m + G.m) 0 =
      padList (G.m + G.m) (edgeCells (offWallPairsPrefix G we mz 0)) := by
    simp [offWallPairsPrefix_zero, edgeCells, padList_nil]
  sep_apply (congrArg (Assn.list (out + 1 + 1)) hpad0)
  sep_for (fun j (uv : ℕ × ℕ) =>
    ⟨[g, pWe, pMz, out, G.n, G.m, g + 1 + 1, (offWallPairsPrefix G we mz j).length, uv.1, uv.2, j],
      j ≤ G.m, 95 * (G.m - j) + 25,
      [g ↦ G.n, g + 1 ↦ G.m, Assn.list (g + 1 + 1) (edgeCells G.edges),
       Assn.list pWe we, Assn.list pMz mz,
       out ↦ G.n, out + 1 ↦ 0,
       Assn.list (out + 1 + 1) (padList (G.m + G.m) (edgeCells (offWallPairsPrefix G we mz j)))]⟩)
    with uv
  · have hcnt_le : (offWallPairsPrefix G we mz j).length ≤ j :=
      offWallPairsPrefix_length_le G we mz j
    have hcnt_lt : (offWallPairsPrefix G we mz j).length < G.m := by wr_omega
    have hpad_len : (padList (G.m + G.m) (edgeCells (offWallPairsPrefix G we mz j))).length =
        G.m + G.m := length_padList (by rw [length_edgeCells]; wr_omega)
    have hedge_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
    have hwget : we[j]'(by wr_omega) = we.getD j 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
    have hgv := hG (G.edge ⟨j, hhi⟩) (List.getElem_mem (show j < G.edges.length from hhi))
    have hsucc := offWallPairsPrefix_succ G we mz (k := j) (by wr_omega)
    sep_step -- if mem[we + j]
    · have hnot : ¬ (we.getD j 0 = 0 ∧ mz.getD (G.edge ⟨j, by wr_omega⟩).1 0 = 0 ∧
          mz.getD (G.edge ⟨j, by wr_omega⟩).2 0 = 0) := fun h => by wr_omega
      rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), List.append_nil] at hsucc
      rw [← hsucc]; sep_run
    · sep_step -- u := mem[e + j + j]
      rw [edgeCells_getElem_fst G (by wr_omega)] at hu; subst hu
      sep_step -- v := mem[e + j + j + 1]
      rw [edgeCells_getElem_snd G (by wr_omega)] at hv; subst hv
      have hmzu : mz[(G.edge ⟨j, by wr_omega⟩).1]'(by wr_omega) =
          mz.getD (G.edge ⟨j, by wr_omega⟩).1 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      have hmzv : mz[(G.edge ⟨j, by wr_omega⟩).2]'(by wr_omega) =
          mz.getD (G.edge ⟨j, by wr_omega⟩).2 0 := (List.getD_eq_getElem _ 0 (by wr_omega)).symm
      sep_step -- if mem[mz + u]
      · have hnot : ¬ (we.getD j 0 = 0 ∧ mz.getD (G.edge ⟨j, by wr_omega⟩).1 0 = 0 ∧
            mz.getD (G.edge ⟨j, by wr_omega⟩).2 0 = 0) := fun h => by wr_omega
        rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), List.append_nil] at hsucc
        rw [← hsucc]; sep_run
      · sep_step -- if mem[mz + v]
        · have hnot : ¬ (we.getD j 0 = 0 ∧ mz.getD (G.edge ⟨j, by wr_omega⟩).1 0 = 0 ∧
              mz.getD (G.edge ⟨j, by wr_omega⟩).2 0 = 0) := fun h => by wr_omega
          rw [ite_eq_right_iff.mpr (fun h => (hnot h).elim), List.append_nil] at hsucc
          rw [← hsucc]; sep_run
        · sep_step -- mem[out + 1 + 1 + cnt + cnt] := u
          sep_step -- mem[out + 1 + 1 + cnt + cnt + 1] := v
          have hcond_all : we.getD j 0 = 0 ∧ mz.getD (G.edge ⟨j, by wr_omega⟩).1 0 = 0 ∧
              mz.getD (G.edge ⟨j, by wr_omega⟩).2 0 = 0 := ⟨by wr_omega, by wr_omega, by wr_omega⟩
          rw [ite_eq_left_iff.mpr (fun h => (h hcond_all).elim)] at hsucc
          have hset := padList_set_two (cap := G.m) (es := offWallPairsPrefix G we mz j)
            hcnt_lt (G.edge ⟨j, by wr_omega⟩).1 (G.edge ⟨j, by wr_omega⟩).2
          have hlen_next : (offWallPairsPrefix G we mz (j + 1)).length =
              (offWallPairsPrefix G we mz j).length + 1 := by
            rw [hsucc, List.length_append]; simp
          rw [← hsucc] at hset
          sep_step -- cnt := cnt + 1
  · sep_step -- mem[out + 1] := cnt
    have hall : offWallPairsPrefix G we mz G.m = (offWallGraph G we mz).edges :=
      offWallPairsPrefix_all G we mz
    have hcnt_eq : (offWallPairsPrefix G we mz G.m).length = (offWallGraph G we mz).m := by
      rw [hall]; rfl
    have hfinish :
        (out ↦ G.n) * (out + 1 ↦ (offWallPairsPrefix G we mz G.m).length) *
          Assn.list (out + 1 + 1)
            (padList (G.m + G.m) (edgeCells (offWallPairsPrefix G we mz G.m))) ≤
        Assn.list out (offWallGraph G we mz).encode *
          Assn.block (out + 1 + 1 + ((offWallGraph G we mz).m + (offWallGraph G we mz).m))
            (G.m + G.m - ((offWallGraph G we mz).m + (offWallGraph G we mz).m)) := by
      rw [hcnt_eq, hall, list_encode_eq out (offWallGraph G we mz)]
      have hm_le : (offWallGraph G we mz).edges.length ≤ G.m := offWallGraph_m_le G we mz
      have hpad := list_padList_le (out + 1 + 1) (G.m + G.m)
        (xs := edgeCells (offWallGraph G we mz).edges) (by rw [length_edgeCells]; wr_omega)
      rw [length_edgeCells] at hpad
      have h1 : (out ↦ G.n) * (out + 1 ↦ (offWallGraph G we mz).m) *
            Assn.list (out + 1 + 1) (padList (G.m + G.m) (edgeCells (offWallGraph G we mz).edges)) ≤
          (out ↦ (offWallGraph G we mz).n) * (out + 1 ↦ (offWallGraph G we mz).m) *
            (Assn.list (out + 1 + 1) (edgeCells (offWallGraph G we mz).edges) *
              Assn.block (out + 1 + 1 + ((offWallGraph G we mz).m + (offWallGraph G we mz).m))
                (G.m + G.m - ((offWallGraph G we mz).m + (offWallGraph G we mz).m))) :=
        Assn.mul_le_mul_of_le le_rfl hpad
      exact le_trans h1 (le_of_eq (by ac_rfl))
    sep_apply hfinish
    sep_apply (list_encode_eq g G).symm
    sep_run

end MinorDecomp.Wall
