module

public import MinorDecomp.Wall.Lemma131WallCycles
import MinorDecomp.Wram.FastArithHook

/-!
# Wall Row-Subpath Extraction and Radial Trimming Procedures for Lemma 13.1

This file supplies the remaining wall-reading Word-RAM procedures for **Lemma 13.1**
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph
Minor Decomposition in Almost-Linear Time* (version of November 27, 2026):

* `readRowLeft`: walks leftward along row `row` of `W₀` from `jHi` down to `jLo`, emitting the
  full oriented vertex list (`pos + 1` vertices) and `eMap`-remapped edge list (`pos` edges) of
  `rowSubpathLeft` in `O(|P| + (jHi - jLo))` time.
* `findLastHit`: returns the last index `a < nV` with `mask[qV[a]] ≠ 0` in `O(nV + 1)` time.
* `findFirstHit`: returns the first index `b < nV` with `mask[qV[b]] ≠ 0` in `O(nV + 1)` time.
* `trimRemapRow`: finds `a` (`Ω_work`) and `b` (`Ω_e`) via `findLastHit` / `findFirstHit`, slices
  `[a..b]`, remaps vertices via `vMap` and edges via `eMap`, and writes `Path.encode` to `out` in
  `O(qLen + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp.Wall

/-! ## 1. `readRowLeft`: leftward horizontal row subpath -/

/-- Pure prefix of the first `m` leftward horizontal vertex segments of row `row` from `jHi`. -/
def rowLeftSegV (gHV : ℕ → List ℕ) (bt : List ℕ) (Q row jHi m : ℕ) : List ℕ :=
  (List.range m).flatMap fun k =>
    let c := jHi - k
    orientSegV (gHV (row * (2 * Q - 1) + (c - 1))) (bt.getD (row * (2 * Q) + c) 0)

/-- Pure prefix of the first `m` leftward horizontal remapped edge segments of row `row` from `jHi`. -/
def rowLeftSegE (gHV gHE : ℕ → List ℕ) (bt eMap : List ℕ) (Q row jHi m : ℕ) : List ℕ :=
  (List.range m).flatMap fun k =>
    let c := jHi - k
    let eI := row * (2 * Q - 1) + (c - 1)
    orientSegE (gHV eI) (gHE eI) eMap (bt.getD (row * (2 * Q) + c) 0)

/-- Word-RAM procedure `readRowLeft`: walks leftward along row `row` of `W₀` from `jHi` down to
`jLo`, writing the full vertex list (`pos + 1` vertices) into `dstV` and remapped edges (`pos`
edges) into `dstE`, returning `pos`. -/
wram_def readRowLeft (appH : ℕ) (oh, vh, ohe, hE, bt, Q, row, jHi, jLo, eMap, dstV, dstE) {
  pos := 0
  steps := jHi - jLo
  for k in 0 .. steps {
    c := jHi - k
    pos := appH(oh, vh, ohe, hE, bt, Q, row, c - 1, c, eMap, dstV, dstE, pos)
    c := 0
  }
  mem[dstV + pos] := mem[bt + row * (2 * Q) + jLo]
  return pos
}

/-- Specification of `readRowLeft`. -/
def readRowLeftSpec (w : ℕ) :
    Spec ((ℕ → List ℕ) × (ℕ → List ℕ) × List ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (gHV, gHE, bt, Q, row, jHi, jLo, eMap, cap) args =>
    let steps := jHi - jLo
    let tot := (rowLeftSegE gHV gHE bt eMap Q row jHi steps).length
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pBT, Q, row, jHi, jLo, pEM, pDV, pDE] ∧
        2 ≤ Q ∧ row < Q ∧ jLo ≤ jHi ∧ jHi < 2 * Q ∧
        bt.length = Q * (2 * Q) ∧
        (∀ k, k < steps →
          let eI := row * (2 * Q - 1) + (jHi - k - 1)
          (gHV eI).length = (gHE eI).length + 1 ∧
          ∀ t (ht : t < (gHE eI).length), (gHE eI)[t]'ht < eMap.length) ∧
        tot + 1 ≤ cap ∧
        pOH + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pVH + start gHV (Q * (2 * Q - 1)) < 2 ^ w ∧
        pOHE + Q * (2 * Q - 1) + 1 < 2 ^ w ∧
        pHE + start gHE (Q * (2 * Q - 1)) < 2 ^ w ∧
        pBT + Q * (2 * Q) < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pDV + cap < 2 ^ w ∧
        pDE + cap < 2 ^ w⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.list pBT bt * Assn.list pEM eMap *
      Assn.free pDV cap * Assn.free pDE cap
  post := fun (gHV, gHE, bt, Q, row, jHi, jLo, eMap, cap) args ret =>
    let steps := jHi - jLo
    let vs := rowLeftSegV gHV bt Q row jHi steps ++ [bt.getD (row * (2 * Q) + jLo) 0]
    let es := rowLeftSegE gHV gHE bt eMap Q row jHi steps
    ⨆ (pOH : ℕ) (pVH : ℕ) (pOHE : ℕ) (pHE : ℕ) (pBT : ℕ) (pEM : ℕ) (pDV : ℕ) (pDE : ℕ),
      ⌜args = [pOH, pVH, pOHE, pHE, pBT, Q, row, jHi, jLo, pEM, pDV, pDE] ∧
        ret = es.length⌝ *
      Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV *
      Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE *
      Assn.list pBT bt * Assn.list pEM eMap *
      Assn.list pDV vs * Assn.free (pDV + vs.length) (cap - vs.length) *
      Assn.list pDE es * Assn.free (pDE + es.length) (cap - es.length)

/-- Explicit linear step bound for `readRowLeft`. -/
def readRowLeftCost (steps tot : ℕ) : ℕ := 65 * tot + 220 * steps + 60

theorem readRowLeft_meets {w : ℕ} {p : Program} {f appH : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (readRowLeft appH))
    (happH : Meets w p appH ((appendHorizEdgeSpec w).withCost fun x _ =>
      appendHorizEdgeCost (x.2.1 (x.2.2.2.2.1 * (2 * x.2.2.2.1 - 1) +
        x.2.2.2.2.2.1)).length)) :
    Meets w p f ((readRowLeftSpec w).withCost fun x _ =>
      readRowLeftCost (x.2.2.2.2.2.1 - x.2.2.2.2.2.2.1)
        (rowLeftSegE x.1 x.2.1 x.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2.1 (x.2.2.2.2.2.1 - x.2.2.2.2.2.2.1)).length) := by
  sep_enter ⟨gHV, gHE, bt, Q, row, jHi, jLo, eMap, cap⟩ with
    hQ2 hrow hjle hjHi hbtl hValid hcap hpOH hpVH hpOHE hpHE hpBT hpEM hpDV hpDE
  dsimp only [readRowLeftCost]
  let steps := jHi - jLo
  let D := List.replicate cap 0
  have hDlen : D.length = cap := List.length_replicate
  have h2Q_lt : 2 * Q < 2 ^ w := by
    have : 2 * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ hQ2
    wr_omega
  let prefV (k : ℕ) := rowLeftSegV gHV bt Q row jHi k
  let prefE (k : ℕ) := rowLeftSegE gHV gHE bt eMap Q row jHi k
  let tot := (prefE steps).length
  have htot_le : tot + 1 ≤ cap := hcap
  have hprefV_len : ∀ k ≤ steps, (prefV k).length = (prefE k).length := by
    intro k hk
    induction k with
    | zero => simp [prefV, prefE, rowLeftSegV, rowLeftSegE]
    | succ k ih =>
      simp only [prefV, prefE, rowLeftSegV, rowLeftSegE, List.range_succ, List.flatMap_append,
        List.length_append, List.flatMap_singleton]
      exact congrArg₂ (· + ·) (ih (by wr_omega))
        (by rw [orientSegV_length (hValid k (by wr_omega)).1, orientSegE_length rfl])
  have hpref_mono : ∀ a b, a ≤ b → (prefE a).length ≤ (prefE b).length := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    simp only [prefE, rowLeftSegE, List.range_add, List.flatMap_append, List.length_append]
    wr_omega
  have hpref0V : Assn.free pDV cap = Assn.list pDV (prefV 0 ++ D.drop (prefE 0).length) := by
    simp [Assn.free, prefV, prefE, rowLeftSegV, rowLeftSegE, D]
  have hpref0E : Assn.free pDE cap = Assn.list pDE (prefE 0 ++ D.drop (prefE 0).length) := by
    simp [Assn.free, prefE, rowLeftSegE, D]
  sep_apply hpref0V
  sep_apply hpref0E
  sep_step; sep_step; try subst steps_1 -- pos := 0; steps := jHi - jLo
  sep_for (fun k (c_t : ℕ) =>
    ⟨[pOH, pVH, pOHE, pHE, pBT, Q, row, jHi, jLo, pEM, pDV, pDE,
      (prefE k).length, steps, k, c_t],
     k ≤ steps,
     65 * (tot - (prefE k).length) + 200 * (steps - k) + 30,
     [Assn.adj pOH pVH (Q * (2 * Q - 1)) gHV, Assn.adj pOHE pHE (Q * (2 * Q - 1)) gHE,
      Assn.list pBT bt, Assn.list pEM eMap,
      Assn.list pDV (prefV k ++ D.drop (prefE k).length),
      Assn.list pDE (prefE k ++ D.drop (prefE k).length)]⟩) with c_t
  · have hk : k < steps := by wr_omega
    have hVk := hValid k hk
    obtain ⟨hgv_len, hge_lt⟩ := hVk
    have hlenV_eq : (prefV k).length = (prefE k).length := hprefV_len k (by wr_omega)
    have hcurV_len : (prefV k ++ D.drop (prefE k).length).length = cap := by
      have := hpref_mono k steps (by wr_omega)
      simp [hlenV_eq, hDlen]; wr_omega
    have hcurE_len : (prefE k ++ D.drop (prefE k).length).length = cap := by
      have := hpref_mono k steps (by wr_omega)
      simp [hDlen]; wr_omega
    have hDV_lt : pDV + (prefV k ++ D.drop (prefE k).length).length < 2 ^ w := by wr_omega
    have hDE_lt : pDE + (prefE k ++ D.drop (prefE k).length).length < 2 ^ w := by wr_omega
    have hsuccV : prefV (k + 1) = prefV k ++
        orientSegV (gHV (row * (2 * Q - 1) + (jHi - k - 1))) (bt.getD (row * (2 * Q) + (jHi - k)) 0) := by
      simp [prefV, rowLeftSegV, List.range_succ, List.flatMap_append]
    have hsuccE : prefE (k + 1) = prefE k ++
        orientSegE (gHV (row * (2 * Q - 1) + (jHi - k - 1)))
          (gHE (row * (2 * Q - 1) + (jHi - k - 1))) eMap (bt.getD (row * (2 * Q) + (jHi - k)) 0) := by
      simp [prefE, rowLeftSegE, List.range_succ, List.flatMap_append]
    have hlen_succE : (prefE (k + 1)).length = (prefE k).length +
        (gHE (row * (2 * Q - 1) + (jHi - k - 1))).length := by
      rw [hsuccE, List.length_append, orientSegE_length rfl]
    have hnext_le : (prefE (k + 1)).length ≤ tot := hpref_mono (k + 1) steps (by wr_omega)
    have hposV_le : (prefE k).length + (gHE (row * (2 * Q - 1) + (jHi - k - 1))).length ≤
        (prefV k ++ D.drop (prefE k).length).length := by wr_omega
    have hposE_le : (prefE k).length + (gHE (row * (2 * Q - 1) + (jHi - k - 1))).length ≤
        (prefE k ++ D.drop (prefE k).length).length := by wr_omega
    have happV_eq := append_seg_prefix (D := D) (pref := prefV k)
      (seg := orientSegV (gHV (row * (2 * Q - 1) + (jHi - k - 1))) (bt.getD (row * (2 * Q) + (jHi - k)) 0))
      (by rw [hlenV_eq, orientSegV_length hgv_len, hDlen]; wr_omega)
    rw [hlenV_eq, orientSegV_length hgv_len] at happV_eq
    have happE_eq := append_seg_prefix (D := D) (pref := prefE k)
      (seg := orientSegE (gHV (row * (2 * Q - 1) + (jHi - k - 1)))
        (gHE (row * (2 * Q - 1) + (jHi - k - 1))) eMap (bt.getD (row * (2 * Q) + (jHi - k)) 0))
      (by rw [orientSegE_length rfl, hDlen]; wr_omega)
    rw [orientSegE_length rfl] at happE_eq
    sep_step; try subst c -- c := jHi - k
    sep_step from (gHV, gHE, bt, Q, row, jHi - k - 1, jHi - k, eMap,
      prefV k ++ D.drop (prefE k).length, prefE k ++ D.drop (prefE k).length, (prefE k).length)
    try subst pos
    rw [happV_eq, ← hsuccV, happE_eq, ← hsuccE, ← hlen_succE]
    sep_step -- c := 0
    · dsimp only [appendHorizEdgeCost]; clear * - hlen_succE hnext_le hk; wr_omega
  · -- Post-loop: write final vertex bt[row * (2 * Q) + jLo] and return pos
    have hlen_fin : (prefV steps).length = tot := hprefV_len steps le_rfl
    have hbtIdx : row * (2 * Q) + jLo < bt.length := by
      rw [hbtl]
      have h1 : (row + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (row + 1) * (2 * Q) = row * (2 * Q) + 2 * Q := by ring
      wr_omega
    have hbt_get : bt[row * (2 * Q) + jLo]'hbtIdx = bt.getD (row * (2 * Q) + jLo) 0 :=
      (List.getD_eq_getElem _ _ hbtIdx).symm
    have hset_fin : (prefV steps ++ D.drop tot).set tot (bt.getD (row * (2 * Q) + jLo) 0) =
        (prefV steps ++ [bt.getD (row * (2 * Q) + jLo) 0]) ++ D.drop (tot + 1) := by
      have h1 := list_set_prefix_step (D := D) (pref := prefV steps)
        (v := bt.getD (row * (2 * Q) + jLo) 0) (by rw [hlen_fin, hDlen]; wr_omega)
      rwa [hlen_fin] at h1
    have hcurV_len : (prefV (jHi - jLo) ++ D.drop (prefE (jHi - jLo)).length).length = cap := by
      have h1 : (prefV (jHi - jLo)).length = (prefE (jHi - jLo)).length := hprefV_len steps le_rfl
      have h2 : (prefE (jHi - jLo)).length = (rowLeftSegE gHV gHE bt eMap Q row jHi (jHi - jLo)).length := rfl
      simp [h1, hDlen]; wr_omega
    have htot_eq : (prefE (jHi - jLo)).length = tot := rfl
    have hlt_cap : (prefE (jHi - jLo)).length < cap := by
      have h2 : (prefE (jHi - jLo)).length = (rowLeftSegE gHV gHE bt eMap Q row jHi (jHi - jLo)).length := rfl
      wr_omega
    sep_step -- mem[dstV + pos] := mem[bt + row * (2 * Q) + jLo]
    rw [hbt_get, htot_eq, hset_fin]
    have hsplitV : Assn.list pDV
        ((prefV steps ++ [bt.getD (row * (2 * Q) + jLo) 0]) ++ D.drop (tot + 1)) =
        Assn.list pDV (prefV steps ++ [bt.getD (row * (2 * Q) + jLo) 0]) *
        Assn.free (pDV + (prefV steps ++ [bt.getD (row * (2 * Q) + jLo) 0]).length)
          (cap - (prefV steps ++ [bt.getD (row * (2 * Q) + jLo) 0]).length) := by
      have hl : (prefV steps ++ [bt.getD (row * (2 * Q) + jLo) 0]).length = tot + 1 := by
        simp [hlen_fin]
      rw [← hl, Assn.list_append, List.drop_replicate]; rfl
    have hsplitE : Assn.list pDE (prefE steps ++ D.drop tot) =
        Assn.list pDE (prefE steps) * Assn.free (pDE + (prefE steps).length) (cap - (prefE steps).length) := by
      rw [Assn.list_append, List.drop_replicate]; rfl
    sep_apply hsplitV
    sep_apply hsplitE
    sep_step -- return pos
  · dsimp only [prefE, rowLeftSegE, steps, tot]; clear * -; simp; wr_omega

/-! ## 2. `findLastHit`, `findFirstHit`, and `trimRemapRow` -/

/-- Last index in `0 .. m - 1` where `mask[qV[t]] ≠ 0` (or `0` if none). -/
def lastHitPrefix (qV mask : List ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if mask.getD (qV.getD m 0) 0 ≠ 0 then m else lastHitPrefix qV mask m

/-- First index in `0 .. m - 1` where `mask[qV[t]] ≠ 0` (paired with `found ∈ {0, 1}`). -/
def firstHitPrefix (qV mask : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
    let prev := firstHitPrefix qV mask m
    if prev.2 = 0 then
      if mask.getD (qV.getD m 0) 0 ≠ 0 then (m, 1) else prev
    else prev

lemma lastHitPrefix_spec {qV mask : List ℕ} {n : ℕ}
    (hex : ∃ t < n, mask.getD (qV.getD t 0) 0 ≠ 0) :
    let a := lastHitPrefix qV mask n
    a < n ∧ mask.getD (qV.getD a 0) 0 ≠ 0 ∧
    ∀ t < n, a < t → mask.getD (qV.getD t 0) 0 = 0 := by
  induction n with
  | zero => rcases hex with ⟨t, ht, _⟩; wr_omega
  | succ m ih =>
    dsimp only [lastHitPrefix]
    by_cases hm : mask.getD (qV.getD m 0) 0 ≠ 0
    · rw [ite_eq_left hm]
      exact ⟨Nat.lt_succ_self m, hm, fun t ht hgt => by wr_omega⟩
    · rw [ite_eq_right hm]
      have hex' : ∃ t < m, mask.getD (qV.getD t 0) 0 ≠ 0 := by
        rcases hex with ⟨t, ht, hne⟩
        by_cases htm : t = m
        · subst htm; exact (hm hne).elim
        · exact ⟨t, by wr_omega, hne⟩
      obtain ⟨h1, h2, h3⟩ := ih hex'
      refine ⟨by wr_omega, h2, fun t ht hgt => ?_⟩
      by_cases htm : t = m
      · subst htm; exact not_not.mp hm
      · exact h3 t (by wr_omega) hgt

lemma firstHitPrefix_spec {qV mask : List ℕ} {n : ℕ}
    (hex : ∃ t < n, mask.getD (qV.getD t 0) 0 ≠ 0) :
    let res := firstHitPrefix qV mask n
    res.2 = 1 ∧ res.1 < n ∧ mask.getD (qV.getD res.1 0) 0 ≠ 0 ∧
    ∀ t < res.1, mask.getD (qV.getD t 0) 0 = 0 := by
  induction n with
  | zero => rcases hex with ⟨t, ht, _⟩; wr_omega
  | succ m ih =>
    dsimp only [firstHitPrefix]
    by_cases hex' : ∃ t < m, mask.getD (qV.getD t 0) 0 ≠ 0
    · obtain ⟨hf, hlt, hne, hmin⟩ := ih hex'
      rw [ite_eq_right (by wr_omega)]
      exact ⟨hf, by wr_omega, hne, hmin⟩
    · have hzero : ∀ t < m, mask.getD (qV.getD t 0) 0 = 0 := by
        intro t ht; by_contra hne; exact hex' ⟨t, ht, hne⟩
      have hprev0 : (firstHitPrefix qV mask m).2 = 0 := by
        clear ih hex hex'
        induction m with
        | zero => rfl
        | succ k ihk =>
          dsimp only [firstHitPrefix]
          rw [ite_eq_left (ihk fun t ht => hzero t (by wr_omega))]
          rw [ite_eq_right (by rw [hzero k (Nat.lt_succ_self k)]; wr_omega)]
          exact ihk fun t ht => hzero t (by wr_omega)
      have hm : mask.getD (qV.getD m 0) 0 ≠ 0 := by
        rcases hex with ⟨t, ht, hne⟩
        by_cases htm : t = m
        · rwa [← htm]
        · exact (hne (hzero t (by wr_omega))).elim
      rw [ite_eq_left hprev0, ite_eq_left hm]
      exact ⟨rfl, Nat.lt_succ_self m, hm, hzero⟩

/-- Word-RAM procedure `findLastHit`: returns `lastHitPrefix qV mask nV`. -/
wram_def findLastHit (qV, nV, mask) {
  res := 0
  for t in 0 .. nV {
    v := mem[qV + t]
    if mem[mask + v] {
      res := t
    }
  }
  return res
}

/-- Specification of `findLastHit`. -/
def findLastHitSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (qV, mask) args =>
    ⨆ (pQ : ℕ) (pM : ℕ),
      ⌜args = [pQ, qV.length, pM] ∧
        (∀ t < qV.length, qV.getD t 0 < mask.length) ∧
        pQ + qV.length < 2 ^ w ∧ pM + mask.length < 2 ^ w⌝ *
      Assn.list pQ qV * Assn.list pM mask
  post := fun (qV, mask) args ret =>
    ⨆ (pQ : ℕ) (pM : ℕ),
      ⌜args = [pQ, qV.length, pM] ∧ ret = lastHitPrefix qV mask qV.length⌝ *
      Assn.list pQ qV * Assn.list pM mask

/-- Explicit linear step bound for `findLastHit`. -/
def findLastHitCost (nV : ℕ) : ℕ := 50 * nV + 30

theorem findLastHit_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some findLastHit) :
    Meets w p f ((findLastHitSpec w).withCost fun x _ => findLastHitCost x.1.length) := by
  sep_enter ⟨qV, mask⟩ with hlt hpQ hpM
  dsimp only [findLastHitCost]
  sep_step -- res := 0
  sep_for (fun t (v_t : ℕ) =>
    ⟨[pQ, qV.length, pM, lastHitPrefix qV mask t, t, v_t],
     t ≤ qV.length,
     35 * (qV.length - t) + 12,
     [Assn.list pQ qV, Assn.list pM mask]⟩) with v_t
  · have hvt := hlt t (by wr_omega)
    have hqv : qV[t]'(by wr_omega) = qV.getD t 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hmg : mask[qV.getD t 0]'hvt = mask.getD (qV.getD t 0) 0 :=
      (List.getD_eq_getElem _ _ hvt).symm
    sep_step
    sep_step -- if mem[mask + v]
    · simp only [hqv] at hcond; rw [hmg] at hcond
      have hnext : lastHitPrefix qV mask (t + 1) = t := by
        simp only [lastHitPrefix]; rw [ite_eq_left hcond]
      rw [hnext]; sep_run
    · simp only [hqv] at hcond; rw [hmg] at hcond
      have hnext : lastHitPrefix qV mask (t + 1) = lastHitPrefix qV mask t := by
        simp only [lastHitPrefix]; rw [ite_eq_right (by wr_omega)]
      rw [hnext]; sep_run
  · sep_run

/-- Word-RAM procedure `findFirstHit`: returns `(firstHitPrefix qV mask nV).1`. -/
wram_def findFirstHit (qV, nV, mask) {
  res := 0
  found := 0
  for t in 0 .. nV {
    if found == 0 {
      v := mem[qV + t]
      if mem[mask + v] {
        res := t
        found := 1
      }
    }
  }
  return res
}

/-- Specification of `findFirstHit`. -/
def findFirstHitSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (qV, mask) args =>
    ⨆ (pQ : ℕ) (pM : ℕ),
      ⌜args = [pQ, qV.length, pM] ∧
        (∀ t < qV.length, qV.getD t 0 < mask.length) ∧
        pQ + qV.length < 2 ^ w ∧ pM + mask.length < 2 ^ w⌝ *
      Assn.list pQ qV * Assn.list pM mask
  post := fun (qV, mask) args ret =>
    ⨆ (pQ : ℕ) (pM : ℕ),
      ⌜args = [pQ, qV.length, pM] ∧ ret = (firstHitPrefix qV mask qV.length).1⌝ *
      Assn.list pQ qV * Assn.list pM mask

/-- Explicit linear step bound for `findFirstHit`. -/
def findFirstHitCost (nV : ℕ) : ℕ := 65 * nV + 35

theorem findFirstHit_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some findFirstHit) :
    Meets w p f ((findFirstHitSpec w).withCost fun x _ => findFirstHitCost x.1.length) := by
  sep_enter ⟨qV, mask⟩ with hlt hpQ hpM
  dsimp only [findFirstHitCost]
  sep_step; sep_step -- res := 0; found := 0
  sep_for (fun t (v_t : ℕ) =>
    ⟨[pQ, qV.length, pM, (firstHitPrefix qV mask t).1, (firstHitPrefix qV mask t).2, t, v_t],
     t ≤ qV.length,
     50 * (qV.length - t) + 12,
     [Assn.list pQ qV, Assn.list pM mask]⟩) with v_t
  · have hvt := hlt t (by wr_omega)
    have hqv : qV[t]'(by wr_omega) = qV.getD t 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hmg : mask[qV.getD t 0]'hvt = mask.getD (qV.getD t 0) 0 :=
      (List.getD_eq_getElem _ _ hvt).symm
    sep_step -- if found == 0
    · sep_step
      sep_step -- if mem[mask + v]
      · simp only [hqv] at hcond_1; rw [hmg] at hcond_1
        have hnext : firstHitPrefix qV mask (t + 1) = (t, 1) := by
          simp only [firstHitPrefix]; rw [ite_eq_left hcond, ite_eq_left hcond_1]
        rw [hnext]; sep_run
      · simp only [hqv] at hcond_1; rw [hmg] at hcond_1
        have hnext : firstHitPrefix qV mask (t + 1) = firstHitPrefix qV mask t := by
          simp only [firstHitPrefix]; rw [ite_eq_left hcond, ite_eq_right (by wr_omega)]
        rw [hnext]; sep_run
    · have hnext : firstHitPrefix qV mask (t + 1) = firstHitPrefix qV mask t := by
        simp only [firstHitPrefix]; rw [ite_eq_right hcond]
      rw [hnext]; sep_run
  · sep_run

/-- Pure encoded trimmed remapped path emitted by `trimRemapRow`. -/
def trimmedRemappedPath (qV qE onW onE vMap eMap : List ℕ) (qLen : ℕ) : Path :=
  let a := lastHitPrefix qV onW (qLen + 1)
  let b := (firstHitPrefix qV onE (qLen + 1)).1
  let lenE := b - a
  { verts := (List.range (lenE + 1)).map fun t => vMap.getD (qV.getD (a + t) 0) 0
    edges := (List.range lenE).map fun t => eMap.getD (qE.getD (a + t) 0) 0 }

/-- Word-RAM procedure `trimRemapRow`: finds `a = lastHitPrefix` on `onW` and `b = firstHitPrefix`
on `onE`, slices `[a..b]` of `(qV, qE)`, remaps vertices via `vMap` and edges via `eMap`, and
writes `Path.encode` into `out`, returning `2 * (b - a) + 3`. -/
wram_def trimRemapRow (lastP firstP : ℕ) (qV, qE, qLen, onW, onE, vMap, eMap, out) {
  a := lastP(qV, qLen + 1, onW)
  b := firstP(qV, qLen + 1, onE)
  lenE := b - a
  mem[out] := lenE + 1
  for t in 0 .. (lenE + 1) {
    v := mem[qV + a + t]
    mem[out + 1 + t] := mem[vMap + v]
  }
  mem[out + lenE + 2] := lenE
  for t in 0 .. lenE {
    e := mem[qE + a + t]
    mem[out + lenE + 3 + t] := mem[eMap + e]
  }
  return lenE + lenE + 3
}

/-- Specification of `trimRemapRow`. -/
def trimRemapRowSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (qV, qE, qLen, onW, onE, vMap, eMap, cap) args =>
    let a := lastHitPrefix qV onW (qLen + 1)
    let b := (firstHitPrefix qV onE (qLen + 1)).1
    ⨆ (pQV : ℕ) (pQE : ℕ) (pW : ℕ) (pE : ℕ) (pVM : ℕ) (pEM : ℕ) (pOut : ℕ),
      ⌜args = [pQV, pQE, qLen, pW, pE, pVM, pEM, pOut] ∧
        qV.length = qLen + 1 ∧ qE.length = qLen ∧
        a ≤ b ∧ b ≤ qLen ∧
        (∀ t < qLen + 1, qV.getD t 0 < onW.length ∧ qV.getD t 0 < onE.length ∧
          qV.getD t 0 < vMap.length) ∧
        (∀ t < qLen, qE.getD t 0 < eMap.length) ∧
        2 * (b - a) + 3 ≤ cap ∧
        pQV + qLen + 1 < 2 ^ w ∧
        pQE + qLen < 2 ^ w ∧
        pW + onW.length < 2 ^ w ∧
        pE + onE.length < 2 ^ w ∧
        pVM + vMap.length < 2 ^ w ∧
        pEM + eMap.length < 2 ^ w ∧
        pOut + cap < 2 ^ w⌝ *
      Assn.list pQV qV * Assn.list pQE qE * Assn.list pW onW * Assn.list pE onE *
      Assn.list pVM vMap * Assn.list pEM eMap * Assn.free pOut cap
  post := fun (qV, qE, qLen, onW, onE, vMap, eMap, cap) args ret =>
    let P := trimmedRemappedPath qV qE onW onE vMap eMap qLen
    let enc := P.encode
    ⨆ (pQV : ℕ) (pQE : ℕ) (pW : ℕ) (pE : ℕ) (pVM : ℕ) (pEM : ℕ) (pOut : ℕ),
      ⌜args = [pQV, pQE, qLen, pW, pE, pVM, pEM, pOut] ∧ ret = enc.length⌝ *
      Assn.list pQV qV * Assn.list pQE qE * Assn.list pW onW * Assn.list pE onE *
      Assn.list pVM vMap * Assn.list pEM eMap *
      Assn.list pOut enc * Assn.free (pOut + enc.length) (cap - enc.length)

/-- Explicit linear step bound for `trimRemapRow`. -/
def trimRemapRowCost (qLen : ℕ) : ℕ := 260 * qLen + 320

theorem trimRemapRow_meets {w : ℕ} {p : Program} {f lastP firstP : ℕ} (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some (trimRemapRow lastP firstP))
    (hlast : Meets w p lastP ((findLastHitSpec w).withCost fun x _ => findLastHitCost x.1.length))
    (hfirst : Meets w p firstP ((findFirstHitSpec w).withCost fun x _ => findFirstHitCost x.1.length)) :
    Meets w p f ((trimRemapRowSpec w).withCost fun x _ => trimRemapRowCost x.2.2.1) := by
  sep_enter ⟨qV, qE, qLen, onW, onE, vMap, eMap, cap⟩ with
    hqVl hqEl hab hb hVlt hElt hcap hpQV hpQE hpW hpE hpVM hpEM hpOut
  dsimp only [trimRemapRowCost]
  let a0 := lastHitPrefix qV onW (qLen + 1)
  let b0 := (firstHitPrefix qV onE (qLen + 1)).1
  let lenE0 := b0 - a0
  let D := List.replicate cap 0
  have hDlen : D.length = cap := List.length_replicate
  have hltW : ∀ t < qV.length, qV.getD t 0 < onW.length := fun t ht => (hVlt t (by wr_omega)).1
  have hltE : ∀ t < qV.length, qV.getD t 0 < onE.length := fun t ht => (hVlt t (by wr_omega)).2.1
  have hfree0 : Assn.free pOut cap = Assn.list pOut D := rfl
  sep_apply hfree0
  sep_step from (qV, onW)
  try subst a; rw [hqVl]
  sep_step from (qV, onE)
  try subst b; rw [hqVl]
  sep_step; try subst lenE
  let vs (k : ℕ) := (List.range k).map fun t => vMap.getD (qV.getD (a0 + t) 0) 0
  let es (k : ℕ) := (List.range k).map fun t => eMap.getD (qE.getD (a0 + t) 0) 0
  have hvs_l : ∀ k, (vs k).length = k := fun k => by simp [vs]
  have hes_l : ∀ k, (es k).length = k := fun k => by simp [es]
  have hset0 : D.set 0 (lenE0 + 1) = ((lenE0 + 1) :: vs 0) ++ D.drop (1 + 0) := by
    have h := list_set_prefix_step (D := D) (pref := []) (v := lenE0 + 1) (by simp [hDlen]; wr_omega)
    simpa [vs] using h
  sep_step -- mem[out] := lenE + 1
  rw [hset0]
  sep_for (fun t (v_t : ℕ) =>
    ⟨[pQV, pQE, qLen, pW, pE, pVM, pEM, pOut, a0, b0, lenE0, t, v_t, 0],
     t ≤ lenE0 + 1,
     45 * (lenE0 + 1 - t) + (60 * lenE0 + 40),
     [Assn.list pQV qV, Assn.list pQE qE, Assn.list pW onW, Assn.list pE onE,
      Assn.list pVM vMap, Assn.list pEM eMap,
      Assn.list pOut (((lenE0 + 1) :: vs t) ++ D.drop (1 + t))]⟩) with v_t
  · have ht : t < lenE0 + 1 := by wr_omega
    have hvt := hVlt (a0 + t) (by wr_omega)
    have hcur_l : (((lenE0 + 1) :: vs t) ++ D.drop (1 + t)).length = cap := by
      simp [hvs_l, hDlen]; wr_omega
    have hqv_g : qV[a0 + t]'(by wr_omega) = qV.getD (a0 + t) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hvm_g : vMap[qV.getD (a0 + t) 0]'hvt.2.2 = vMap.getD (qV.getD (a0 + t) 0) 0 :=
      (List.getD_eq_getElem _ _ hvt.2.2).symm
    have hsetV : (((lenE0 + 1) :: vs t) ++ D.drop (1 + t)).set (t + 1)
        (vMap.getD (qV.getD (a0 + t) 0) 0) =
        ((lenE0 + 1) :: vs (t + 1)) ++ D.drop (1 + (t + 1)) := by
      have h1 := list_set_prefix_step (D := D) (pref := (lenE0 + 1) :: vs t)
        (v := vMap.getD (qV.getD (a0 + t) 0) 0) (by simp [hvs_l, hDlen]; wr_omega)
      simp only [List.length_cons, hvs_l] at h1
      rw [show t + 1 + 1 = 1 + (t + 1) by wr_omega] at h1
      rw [show 1 + t = t + 1 by wr_omega]
      rw [h1]; congr 1; simp [vs, List.range_succ]
    sep_step; try subst v; rw [hqv_g]
    sep_step; rw [hvm_g, hsetV]
  · have hcur_l : (((lenE0 + 1) :: vs ((firstHitPrefix qV onE (qLen + 1)).1 - lastHitPrefix qV onW (qLen + 1) + 1)) ++
        D.drop (1 + ((firstHitPrefix qV onE (qLen + 1)).1 - lastHitPrefix qV onW (qLen + 1) + 1))).length = cap := by
      simp [hvs_l, hDlen]; wr_omega
    have hsetL : (((lenE0 + 1) :: vs ((firstHitPrefix qV onE (qLen + 1)).1 - lastHitPrefix qV onW (qLen + 1) + 1)) ++
        D.drop (1 + ((firstHitPrefix qV onE (qLen + 1)).1 - lastHitPrefix qV onW (qLen + 1) + 1))).set (lenE0 + 2) lenE0 =
        (((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es 0) ++ D.drop (lenE0 + 3 + 0) := by
      have h1 := list_set_prefix_step (D := D) (pref := (lenE0 + 1) :: vs (lenE0 + 1))
        (v := lenE0) (by simp [hvs_l, hDlen]; wr_omega)
      simp only [List.length_cons, hvs_l] at h1
      change (((lenE0 + 1) :: vs (lenE0 + 1)) ++ D.drop (1 + (lenE0 + 1))).set (lenE0 + 2) lenE0 = _
      rw [show 1 + (lenE0 + 1) = lenE0 + 2 by wr_omega]
      rw [show lenE0 + 1 + 1 = lenE0 + 2 by wr_omega] at h1
      rw [h1]; simp [es]
    sep_step -- mem[out + lenE + 2] := lenE
    rw [hsetL]
    sep_for (fun t (e_t : ℕ) =>
      ⟨[pQV, pQE, qLen, pW, pE, pVM, pEM, pOut, a0, b0, lenE0, t, v_t, e_t],
       t ≤ lenE0,
       45 * (lenE0 - t) + 15,
       [Assn.list pQV qV, Assn.list pQE qE, Assn.list pW onW, Assn.list pE onE,
        Assn.list pVM vMap, Assn.list pEM eMap,
        Assn.list pOut ((((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es t) ++ D.drop (lenE0 + 3 + t))]⟩) with e_t
    · have ht : t < lenE0 := by wr_omega
      have het := hElt (a0 + t) (by wr_omega)
      have hcur_l2 : ((((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es t) ++ D.drop (lenE0 + 3 + t)).length = cap := by
        simp [hvs_l, hes_l, hDlen]; wr_omega
      have hqe_g : qE[a0 + t]'(by wr_omega) = qE.getD (a0 + t) 0 :=
        (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hem_g : eMap[qE.getD (a0 + t) 0]'het = eMap.getD (qE.getD (a0 + t) 0) 0 :=
        (List.getD_eq_getElem _ _ het).symm
      have hsetE : ((((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es t) ++ D.drop (lenE0 + 3 + t)).set
          (lenE0 + t + 3) (eMap.getD (qE.getD (a0 + t) 0) 0) =
          ((((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es (t + 1)) ++ D.drop (lenE0 + 3 + (t + 1))) := by
        have h1 := list_set_prefix_step (D := D)
          (pref := ((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es t)
          (v := eMap.getD (qE.getD (a0 + t) 0) 0) (by simp [hvs_l, hes_l, hDlen]; wr_omega)
        have hpl : (((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es t).length = lenE0 + 3 + t := by
          simp [hvs_l, hes_l]; wr_omega
        rw [hpl] at h1; rw [show lenE0 + t + 3 = lenE0 + 3 + t by wr_omega, h1]; congr 1
        simp [es, List.range_succ, List.append_assoc]
      sep_step; try subst e; rw [hqe_g]
      sep_step; rw [hem_g, hsetE]
    · have henc_eq : ((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es lenE0 =
          (trimmedRemappedPath qV qE onW onE vMap eMap qLen).encode := by
        simp [trimmedRemappedPath, Path.encode, encList, vs, es, a0, b0, lenE0]
      have henc_len : (trimmedRemappedPath qV qE onW onE vMap eMap qLen).encode.length =
          lenE0 + lenE0 + 3 := by
        rw [← henc_eq]; simp [hvs_l, hes_l]; wr_omega
      have hsplit : Assn.list pOut
          ((((lenE0 + 1) :: vs (lenE0 + 1)) ++ lenE0 :: es lenE0) ++ D.drop (lenE0 + 3 + lenE0)) =
          Assn.list pOut (trimmedRemappedPath qV qE onW onE vMap eMap qLen).encode *
          Assn.free (pOut + (trimmedRemappedPath qV qE onW onE vMap eMap qLen).encode.length)
            (cap - (trimmedRemappedPath qV qE onW onE vMap eMap qLen).encode.length) := by
        rw [henc_eq, show lenE0 + 3 + lenE0 =
            (trimmedRemappedPath qV qE onW onE vMap eMap qLen).encode.length by wr_omega,
            Assn.list_append, List.drop_replicate]; rfl
      sep_apply hsplit
      sep_step -- return lenE + lenE + 3
  · dsimp only [findLastHitCost, findFirstHitCost, lenE0, a0, b0]; clear * - hab hb; wr_omega

end MinorDecomp.Wall
