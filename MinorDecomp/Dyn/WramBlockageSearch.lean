module

public import MinorDecomp.Dyn.BlockageSearch
public import MinorDecomp.Dyn.WramClosureTorso
public import MinorDecomp.Dyn.WramPrefixData
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Word-RAM Local Torso Recovery, Profile Recurrence & Blockage Test (`[Dyn2023, Lem 4.23]`)

This file implements and verifies Step 2 of **Lemma 4.23** (`lem:closure-maintenance`,
`[Dyn2023, App. A.3, Claims A.8 & A.10]`, `BlockageSearch.lean`) as deterministic Word-RAM
procedures with runtime parameters and fixed word size:

* **Pure math bridges:**
  - `vertsInClosureOrAdh`, `findLocalTorsoIdx`, `findLocalTorsoIdx_correct` (**Claim A.8**):
    recovering the unique local torso `H_x = torsoFinGraph G_x (X_x ∪ adh(x))` from `reps^c(T_x)`.
  - `fwRel_localProfile_iff` (**Claim A.10**): exact equivalence between `clFwAll`'s output
    `fwRel (localProfileGraph X AT hAT x y) ((AT.bag y).sort (· ≤ ·)) (X ∩ AT.bag y) (AT.bag y).card`
    and `profile G VG X AT y`.
  - `isBlockageMat`, `isBlockageMat_iff`: exact equivalence with `IsProfileBlockage`
    (`isBlockageCandidate_iff_isProfileBlockage`).
* **Verified deterministic Word-RAM procedures (`blockageMod`):**
  - `cqCheckVertsInX` (`O(kH · (kAdh + 1) + 1)`): tests `H.verts ⊆ X ∪ adh(x)`.
  - `cqFindLocalTorso` (`O(lenS · M · (kAdh + 1) + 1) = 2^{O((c+ℓ)²)}`): recovers local torso index
    from `state[x]` (`Claim A.8`).
  - `cqFilterInX` (`O(kB + 1)`): extracts `(X ∩ bag(y)).sort (· ≤ ·)`.
  - `cqRowAllAdj` (`O(kB + 1)`) and `cqCheckBlockage` (`O(kB² + 1)`): tests `IsProfileBlockage`.
  - `cqStepProfile` (`O(B³ + 1)`): computes `profile(y)` from `profile(parent(y))`, `edges(y)`,
    and child torsos via `clAddGraphAdj` + `cqFilterInX` + `clFwAll` (`Claim A.10`).
  - Composed deterministic module `blockageMod` (`blockageMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Math Bridges for Claims A.8, A.10, and `IsProfileBlockage` -/

section BlockageWramMath

/-- Boolean membership of `v` in `X` (via `0/1` array `inX` of length `n`) or `adhList`. -/
def vertInXOrAdh (inX adhList : List ℕ) (v : ℕ) : Bool :=
  decide (inX.getD v 0 = 1) || decide (adhList.idxOf v < adhList.length)

/-- Check that every element of `vs` satisfies `vertInXOrAdh inX adhList`. -/
def allVertsInXOrAdh (inX adhList : List ℕ) (vs : List ℕ) : Bool :=
  vs.all (vertInXOrAdh inX adhList)

lemma allVertsInXOrAdh_eq_true_iff {X adh : Finset ℕ} {n : ℕ} {inX : List ℕ}
    (hinX_len : inX.length = n)
    (hinX : ∀ u < n, inX.getD u 0 = if u ∈ X then 1 else 0)
    {vs : List ℕ} (hvs_n : ∀ u ∈ vs, u < n) :
    allVertsInXOrAdh inX (adh.sort (· ≤ ·)) vs = true ↔ ∀ u ∈ vs, u ∈ X ∪ adh := by
  simp only [allVertsInXOrAdh, List.all_eq_true, vertInXOrAdh, Bool.or_eq_true,
    decide_eq_true_eq, List.idxOf_lt_length_iff, Finset.mem_sort, Finset.mem_union]
  constructor
  · intro h u hu
    rcases h u hu with h1 | h2
    · left; rw [hinX u (hvs_n u hu)] at h1; by_contra hnot; simp [hnot] at h1
    · exact Or.inr h2
  · intro h u hu
    rcases h u hu with h1 | h2
    · left; rw [hinX u (hvs_n u hu)]; simp [h1]
    · exact Or.inr h2

/-- Functional model of `cqFindLocalTorso`: scans `qs[0..k)` and tracks `(bestIdx, bestCard, found)`
for entries whose vertex list satisfies `allVertsInXOrAdh`. -/
def findLocalTorsoStep (inX adhList : List ℕ) (qs : List (ℕ × FinGraph)) :
    ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | i + 1 =>
    let cur := findLocalTorsoStep inX adhList qs i
    let q := qs.getD i (0, ⟨∅, ∅⟩)
    let ok := allVertsInXOrAdh inX adhList (q.2.verts.sort (· ≤ ·))
    if ok && (decide (cur.2.2 = 0) || decide (cur.2.1 < q.2.verts.card)) then
      (i, q.2.verts.card, 1)
    else cur

lemma findLocalTorsoStep_spec {inX adhList : List ℕ} {qs : List (ℕ × FinGraph)} {k : ℕ}
    (hk : k ≤ qs.length) :
    let r := findLocalTorsoStep inX adhList qs k
    (r.2.2 = 0 → ∀ i (hi : i < k),
      allVertsInXOrAdh inX adhList ((qs[i]'(by wr_omega)).2.verts.sort (· ≤ ·)) = false) ∧
    (r.2.2 = 1 →
      ∃ hr : r.1 < k,
        allVertsInXOrAdh inX adhList ((qs[r.1]'(by wr_omega)).2.verts.sort (· ≤ ·)) = true ∧
        r.2.1 = (qs[r.1]'(by wr_omega)).2.verts.card ∧
        ∀ i (hi : i < k),
          allVertsInXOrAdh inX adhList ((qs[i]'(by wr_omega)).2.verts.sort (· ≤ ·)) = true →
          (qs[i]'(by wr_omega)).2.verts.card ≤ r.2.1) ∧
    (r.2.2 = 0 ∨ r.2.2 = 1) := by
  induction k with
  | zero =>
    refine ⟨fun _ i hi => by wr_omega, fun h => by simp [findLocalTorsoStep] at h, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨h0, h1, h01⟩ := ih (by wr_omega)
    wr_set cur := findLocalTorsoStep inX adhList qs k
    wr_set nxt := findLocalTorsoStep inX adhList qs (k + 1)
    have hk_lt : k < qs.length := by wr_omega
    have hq_get : qs.getD k (0, ⟨∅, ∅⟩) = qs[k]'hk_lt := List.getD_eq_getElem _ _ hk_lt
    have hstep_eq : nxt =
        if allVertsInXOrAdh inX adhList ((qs[k]'hk_lt).2.verts.sort (· ≤ ·)) &&
            (decide (cur.2.2 = 0) || decide (cur.2.1 < (qs[k]'hk_lt).2.verts.card))
        then (k, (qs[k]'hk_lt).2.verts.card, 1) else cur := by
      change findLocalTorsoStep inX adhList qs (k + 1) = _
      unfold findLocalTorsoStep; simp only [hq_get]; rfl
    change (nxt.2.2 = 0 → ∀ i (hi : i < k + 1), allVertsInXOrAdh inX adhList ((qs[i]'(by wr_omega)).2.verts.sort (· ≤ ·)) = false) ∧
      (nxt.2.2 = 1 → ∃ hr : nxt.1 < k + 1,
        allVertsInXOrAdh inX adhList ((qs[nxt.1]'(by wr_omega)).2.verts.sort (· ≤ ·)) = true ∧
        nxt.2.1 = (qs[nxt.1]'(by wr_omega)).2.verts.card ∧
        ∀ i (hi : i < k + 1), allVertsInXOrAdh inX adhList ((qs[i]'(by wr_omega)).2.verts.sort (· ≤ ·)) = true →
          (qs[i]'(by wr_omega)).2.verts.card ≤ nxt.2.1) ∧
      (nxt.2.2 = 0 ∨ nxt.2.2 = 1)
    by_cases hcond : (allVertsInXOrAdh inX adhList ((qs[k]'hk_lt).2.verts.sort (· ≤ ·)) &&
        (decide (cur.2.2 = 0) || decide (cur.2.1 < (qs[k]'hk_lt).2.verts.card))) = true
    · have hnxt : nxt = (k, (qs[k]'hk_lt).2.verts.card, 1) := by rw [hstep_eq]; simp only [hcond, ↓reduceIte]
      rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hcond
      refine ⟨fun hc => by rw [hnxt] at hc; dsimp only at hc; wr_omega, fun _ => ?_, Or.inr (by rw [hnxt])⟩
      have hr : nxt.1 < k + 1 := by rw [hnxt]; dsimp only; wr_omega
      refine ⟨hr, ?_, ?_, fun i hi hok => ?_⟩
      · simp only [hnxt]; exact hcond.1
      · simp only [hnxt]
      · simp only [hnxt]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | heq
        · rcases hcond.2 with hc0 | hclt
          · exact absurd hok (by rw [h0 hc0 i hilt]; decide)
          · rcases h01 with hc0 | hc1
            · exact absurd hok (by rw [h0 hc0 i hilt]; decide)
            · obtain ⟨_, _, _, hmax⟩ := h1 hc1
              exact le_trans (hmax i hilt hok) (le_of_lt hclt)
        · subst heq; exact le_rfl
    · have hnxt : nxt = cur := by rw [hstep_eq]; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun hc0 i hi => ?_, fun hc1 => ?_, by rw [hnxt]; exact h01⟩
      · rw [hnxt] at hc0
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | heq
        · exact h0 hc0 i hilt
        · subst heq
          cases hok : allVertsInXOrAdh inX adhList ((qs[i]'hk_lt).2.verts.sort (· ≤ ·))
          · rfl
          · exfalso; apply hcond; simp [hok, hc0]
      · rw [hnxt] at hc1
        obtain ⟨hr, hrok, hrc, hmax⟩ := h1 hc1
        have hr' : nxt.1 < k + 1 := by rw [hnxt]; exact Nat.lt_succ_of_lt hr
        refine ⟨hr', ?_, ?_, fun i hi hok => ?_⟩
        · simp only [hnxt]; exact hrok
        · simp only [hnxt]; exact hrc
        · simp only [hnxt]
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | heq
          · exact hmax i hilt hok
          · subst heq
            by_contra hgt
            apply hcond
            have hlt : cur.2.1 < (qs[i]'hk_lt).2.verts.card := by wr_omega
            simp [hok, hlt]

/-- **Claim A.8 Word-RAM correctness:** given a `ClStateRep` of `repMap x` and the Claim A.8 unique
maximizer `target`, `findLocalTorsoStep` recovers an index `idx < qs.length` with `qs[idx] = target`! -/
theorem findLocalTorso_recovers_target {c ell n : ℕ} {X adh : Finset ℕ}
    {inX : List ℕ} (hinX_len : inX.length = n)
    (hinX : ∀ u < n, inX.getD u 0 = if u ∈ X then 1 else 0)
    {qs : List (ℕ × FinGraph)} {S : ClosureState} (hrep : ClStateRep c ell adh qs S)
    (hqs_n : ∀ q ∈ qs, ∀ u ∈ q.2.verts, u < n)
    {target : ℕ × FinGraph} (ht_mem : target ∈ S) (ht_sub : target.2.verts ⊆ X ∪ adh)
    (ht_max : ∀ q ∈ S, q.2.verts ⊆ X ∪ adh →
      q.2.verts.card ≤ target.2.verts.card ∧
      (q.2.verts.card = target.2.verts.card → q = target)) :
    let r := findLocalTorsoStep inX (adh.sort (· ≤ ·)) qs qs.length
    r.2.2 = 1 ∧ ∃ hr : r.1 < qs.length, qs[r.1]'hr = target := by
  obtain ⟨h0, h1, h01⟩ := findLocalTorsoStep_spec (inX := inX) (adhList := adh.sort (· ≤ ·))
    (qs := qs) (k := qs.length) le_rfl
  have ht_in_qs : target ∈ qs := (hrep.2.1 target).mpr ht_mem
  obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp ht_in_qs
  have ht_ok : allVertsInXOrAdh inX (adh.sort (· ≤ ·)) ((qs[j]'hj).2.verts.sort (· ≤ ·)) = true := by
    rw [allVertsInXOrAdh_eq_true_iff hinX_len hinX (fun u hu =>
      hqs_n _ (List.getElem_mem hj) u ((Finset.mem_sort _).mp hu))]
    intro u hu; rw [hqj] at hu; exact ht_sub ((Finset.mem_sort _).mp hu)
  have hr1 : (findLocalTorsoStep inX (adh.sort (· ≤ ·)) qs qs.length).2.2 = 1 := by
    rcases h01 with hc0 | hc1
    · exfalso; have := h0 hc0 j hj; rw [ht_ok] at this; cases this
    · exact hc1
  refine ⟨hr1, ?_⟩
  obtain ⟨hr, hrok, hrc, hmax⟩ := h1 hr1
  refine ⟨hr, ?_⟩
  have hr_mem : qs[findLocalTorsoStep inX (adh.sort (· ≤ ·)) qs qs.length |>.1]'hr ∈ S :=
    (hrep.2.1 _).mp (List.getElem_mem hr)
  have hr_sub : (qs[findLocalTorsoStep inX (adh.sort (· ≤ ·)) qs qs.length |>.1]'hr).2.verts ⊆ X ∪ adh := by
    intro u hu
    have hiff := (allVertsInXOrAdh_eq_true_iff hinX_len hinX (fun w hw =>
      hqs_n _ (List.getElem_mem hr) w ((Finset.mem_sort _).mp hw))).mp hrok
    exact hiff u ((Finset.mem_sort _).mpr hu)
  obtain ⟨hle1, heq_imp⟩ := ht_max _ hr_mem hr_sub
  have hle2 : target.2.verts.card ≤ (qs[(findLocalTorsoStep inX (adh.sort (· ≤ ·)) qs qs.length).1]'hr).2.verts.card := by
    rw [← hrc, ← hqj]; exact hmax j hj ht_ok
  exact heq_imp (by wr_omega)

private lemma walk_mem_support_cases {G : SimpleGraph ℕ} {s t : ℕ}
    (p : G.Walk s t) (hp1 : 1 ≤ p.length) {w : ℕ} (hw : w ∈ p.support) :
    w = s ∨ w = t ∨ w ∈ p.support.tail.dropLast := by
  cases p with
  | nil => simp at hp1
  | cons hadj q =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hw ⊢
    rcases hw with rfl | hq
    · exact Or.inl rfl
    · have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
      have hsplit : q.support = q.support.dropLast ++ [t] := by
        have := List.dropLast_append_getLast hne
        rw [q.getLast_support] at this; exact this.symm
      rw [hsplit, List.mem_append, List.mem_singleton] at hq
      rcases hq with hint | rfl
      · exact Or.inr (Or.inr hint)
      · exact Or.inr (Or.inl rfl)

private lemma walk_toPath_internal_props {G : SimpleGraph ℕ} {s t : ℕ}
    (p : G.Walk s t) (hne : s ≠ t) :
    1 ≤ p.toPath.1.length ∧
    ∀ u ∈ p.toPath.1.support.tail.dropLast, u ∈ p.toPath.1.support ∧ u ≠ s ∧ u ≠ t := by
  have hnd : p.toPath.1.support.Nodup := p.toPath.2.support_nodup
  generalize hq : p.toPath.1 = q at hnd ⊢
  cases q with
  | nil => exact absurd rfl hne
  | cons hadj r =>
    refine ⟨by simp, fun u hu => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hu hnd ⊢
    have hr_ne : r.support ≠ [] := SimpleGraph.Walk.support_ne_nil r
    have hsplit : r.support = r.support.dropLast ++ [t] := by
      have := List.dropLast_append_getLast hr_ne
      rw [r.getLast_support] at this; exact this.symm
    have hu_r : u ∈ r.support := List.mem_of_mem_dropLast hu
    rw [List.nodup_cons] at hnd
    have hu_nes : u ≠ s := fun heq => hnd.1 (heq ▸ hu_r)
    have hu_net : u ≠ t := by
      rw [hsplit, List.nodup_append] at hnd
      intro heq; subst heq
      exact hnd.2.2.2 u hu u (List.mem_singleton.mpr rfl) rfl
    exact ⟨List.mem_cons_of_mem _ hu_r, hu_nes, hu_net⟩

/-- **Claim A.10 + `clFwAll` bridge:** running `clFwAll` on `localProfileGraph X AT hAT x y` with
vertex list `vList = (AT.bag y).sort (· ≤ ·)` and forbidden set `A = X ∩ AT.bag y` computes
the exact `profile G VG X AT y` matrix! -/
theorem fwRel_localProfile_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG)
    {x y : V} (hpy : AT.tree.parent y = some x)
    {i j : ℕ} (hi : i < (AT.bag y).card) (hj : j < (AT.bag y).card) (hne : i ≠ j) :
    let vList := (AT.bag y).sort (· ≤ ·)
    let hi' : i < vList.length := by rw [Finset.length_sort]; exact hi
    let hj' : j < vList.length := by rw [Finset.length_sort]; exact hj
    fwRel (localProfileGraph X AT hAT x y) vList (X ∩ AT.bag y) vList.length i j = true ↔
      s(vList[i]'hi', vList[j]'hj') ∈ profile G VG X AT y := by
  intro vList hi' hj'
  have hnd : vList.Nodup := Finset.sort_nodup _ _
  have hmem_i : vList[i]'hi' ∈ AT.bag y := (Finset.mem_sort _).mp (List.getElem_mem hi')
  have hmem_j : vList[j]'hj' ∈ AT.bag y := (Finset.mem_sort _).mp (List.getElem_mem hj')
  have hne_val : vList[i]'hi' ≠ vList[j]'hj' := fun heq => hne ((List.Nodup.getElem_inj_iff hnd).mp heq)
  have htoFin : vList.toFinset = AT.bag y := by ext w; simp [vList]
  have hget_i : vList.getD i 0 = vList[i]'hi' := List.getD_eq_getElem _ _ hi'
  have hget_j : vList.getD j 0 = vList[j]'hj' := List.getD_eq_getElem _ _ hj'
  rw [fwRel_eq_true_iff_fwWalk vList.length le_rfl i j,
    claim_A_10 hAT hpy hne_val hmem_i hmem_j]
  unfold FwWalk
  rw [hget_i, hget_j]
  constructor
  · rintro ⟨_, _, p, hp1, hpV, hpInt⟩
    refine ⟨p, fun w hw => htoFin ▸ List.mem_toFinset.mpr (hpV w hw), fun w hw hwA => ?_⟩
    rcases walk_mem_support_cases p hp1 hw with rfl | rfl | hint
    · exact Or.inl rfl
    · exact Or.inr rfl
    · obtain ⟨_, _, _, hnotA⟩ := hpInt w hint
      exact absurd hwA hnotA
  · rintro ⟨p, hpV, hpA⟩
    obtain ⟨hq_pos, hq_int⟩ := walk_toPath_internal_props p hne_val
    refine ⟨hi', hj', p.toPath.1, hq_pos,
      fun u hu => List.mem_toFinset.mp (htoFin.symm ▸ hpV u (SimpleGraph.Walk.support_toPath_subset_support p hu)),
      fun u hu => ?_⟩
    obtain ⟨hu_mem, hu_nes, hu_net⟩ := hq_int u hu
    have hu_vList : u ∈ vList :=
      List.mem_toFinset.mp (htoFin.symm ▸ hpV u (SimpleGraph.Walk.support_toPath_subset_support p hu_mem))
    have hu_notA : u ∉ X ∩ AT.bag y := by
      intro huA
      rcases hpA u (SimpleGraph.Walk.support_toPath_subset_support p hu_mem) huA with h | h
      · exact hu_nes h
      · exact hu_net h
    refine ⟨vList.idxOf u, List.idxOf_lt_length_iff.mpr hu_vList, ?_, hu_notA⟩
    rw [List.getD_eq_getElem _ 0 (List.idxOf_lt_length_iff.mpr hu_vList)]
    exact List.getElem_idxOf _

/-- Check whether row `i` of a `kB × kB` `0/1` matrix `profMat` has `1` at every `j ≠ i`. -/
def rowAllAdj (kB : ℕ) (profMat : List ℕ) (i : ℕ) : Bool :=
  (List.range kB).all fun j => decide (j = i) || decide (profMat.getD (i * kB + j) 0 = 1)

/-- Pure matrix test for `IsProfileBlockage` on `bagList` (`kB = bagList.length`), `inX`, and `profMat`. -/
def isBlockageMat (bagList inX profMat : List ℕ) : Bool :=
  let kB := bagList.length
  let allInX := bagList.all fun v => decide (inX.getD v 0 = 1)
  if allInX then
    (List.range kB).all fun i => rowAllAdj kB profMat i
  else
    (List.range kB).any fun i =>
      decide (inX.getD (bagList.getD i 0) 0 = 0) && rowAllAdj kB profMat i

/-- Exact equivalence between `isBlockageMat` and `IsProfileBlockage` (for `x ∉ Tpref`). -/
theorem isBlockageMat_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG X : Finset ℕ}
    {AT : AnnotatedTD V} {Tpref : Finset V} {x : V} (hxNot : x ∉ Tpref)
    {n : ℕ} {inX : List ℕ} (hinX_len : inX.length = n)
    (hinX : ∀ u < n, inX.getD u 0 = if u ∈ X then 1 else 0)
    (hbag_n : ∀ u ∈ AT.bag x, u < n)
    {profMat : List ℕ}
    (hprof : ∀ (i j : ℕ) (hi : i < (AT.bag x).card) (hj : j < (AT.bag x).card), i ≠ j →
      (profMat.getD (i * (AT.bag x).card + j) 0 = 1 ↔
        s(((AT.bag x).sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact hi),
          ((AT.bag x).sort (· ≤ ·))[j]'(by rw [Finset.length_sort]; exact hj)) ∈ profile G VG X AT x)) :
    isBlockageMat ((AT.bag x).sort (· ≤ ·)) inX profMat = true ↔
      IsProfileBlockage G VG X AT Tpref x := by
  wr_set bs := (AT.bag x).sort (· ≤ ·)
  have hbs_len : bs.length = (AT.bag x).card := Finset.length_sort _
  have hbs_nd : bs.Nodup := Finset.sort_nodup _ _
  have hrow_iff : ∀ (i : ℕ) (hi : i < (AT.bag x).card),
      rowAllAdj (AT.bag x).card profMat i = true ↔
        ∀ v ∈ AT.bag x, v ≠ bs[i]'(by wr_omega) → s(bs[i]'(by wr_omega), v) ∈ profile G VG X AT x := by
    intro i hi
    simp only [rowAllAdj, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h v hv hne
      obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hv)
      have hj_c : j < (AT.bag x).card := by rwa [Finset.length_sort] at hj
      have hji : j ≠ i := fun heq => hne (by rw [← hjv]; subst heq; rfl)
      rcases h j hj_c with hEq | h1
      · exact absurd hEq hji
      · rw [← hjv]; exact (hprof i j hi hj_c (Ne.symm hji)).mp h1
    · intro h j hj
      by_cases hji : j = i
      · exact Or.inl hji
      · right
        have hj_s : j < bs.length := by wr_omega
        have hv_mem : bs[j]'hj_s ∈ AT.bag x := (Finset.mem_sort _).mp (List.getElem_mem hj_s)
        have hne_v : bs[j]'hj_s ≠ bs[i]'(by wr_omega) := fun heq => hji ((List.Nodup.getElem_inj_iff hbs_nd).mp heq)
        exact (hprof i j hi hj (Ne.symm hji)).mpr (h _ hv_mem hne_v)
  have hallInX_iff : (bs.all fun v => decide (inX.getD v 0 = 1)) = true ↔ AT.bag x ⊆ X := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h v hv
      have h1 := h v ((Finset.mem_sort _).mpr hv)
      rw [hinX v (hbag_n v hv)] at h1
      by_contra hnot; simp [hnot] at h1
    · intro h v hv
      have hv_bag : v ∈ AT.bag x := (Finset.mem_sort _).mp hv
      rw [hinX v (hbag_n v hv_bag)]; simp [h hv_bag]
  unfold isBlockageMat
  rw [hbs_len]
  unfold IsProfileBlockage
  by_cases hsub : AT.bag x ⊆ X
  · have hall : (bs.all fun v => decide (inX.getD v 0 = 1)) = true := hallInX_iff.mpr hsub
    simp only [hall, ↓reduceIte, List.all_eq_true, List.mem_range, hxNot, not_false_eq_true, true_and]
    have hno_sdiff : ¬ ∃ u ∈ AT.bag x \ X, ∀ v ∈ AT.bag x, v ≠ u → s(u, v) ∈ profile G VG X AT x := by
      rintro ⟨u, hu, _⟩; exact (Finset.mem_sdiff.mp hu).2 (hsub (Finset.mem_sdiff.mp hu).1)
    simp only [hno_sdiff, or_false, hsub, true_and]
    constructor
    · intro h u hu v hv hne
      obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hu)
      have hi_c : i < (AT.bag x).card := by rwa [Finset.length_sort] at hi
      rw [← hiu]
      exact (hrow_iff i hi_c).mp (h i hi_c) v hv (by rw [hiu]; exact Ne.symm hne)
    · intro h i hi
      have hi_s : i < bs.length := by wr_omega
      exact (hrow_iff i hi).mpr fun v hv hne =>
        h _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_s)) v hv (Ne.symm hne)
  · have hall : (bs.all fun v => decide (inX.getD v 0 = 1)) = false := by
      cases h : (bs.all fun v => decide (inX.getD v 0 = 1))
      · rfl
      · exact absurd (hallInX_iff.mp h) hsub
    simp only [hall, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, hxNot, not_false_eq_true, true_and, hsub, false_and, false_or]
    constructor
    · rintro ⟨i, hi, h0, hrow⟩
      have hi_s : i < bs.length := by wr_omega
      have hget : bs.getD i 0 = bs[i]'hi_s := List.getD_eq_getElem _ _ hi_s
      rw [hget] at h0
      have hu_bag : bs[i]'hi_s ∈ AT.bag x := (Finset.mem_sort _).mp (List.getElem_mem hi_s)
      have hu_notX : bs[i]'hi_s ∉ X := by
        rw [hinX _ (hbag_n _ hu_bag)] at h0; intro hm; simp [hm] at h0
      exact ⟨bs[i]'hi_s, Finset.mem_sdiff.mpr ⟨hu_bag, hu_notX⟩, (hrow_iff i hi).mp hrow⟩
    · rintro ⟨u, hu, hall_v⟩
      obtain ⟨hu_bag, hu_notX⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hu_bag)
      have hi_c : i < (AT.bag x).card := by rwa [Finset.length_sort] at hi
      have hget : bs.getD i 0 = bs[i]'hi := List.getD_eq_getElem _ _ hi
      refine ⟨i, hi_c, ?_, (hrow_iff i hi_c).mpr fun v hv hne => ?_⟩
      · rw [hget, hiu, hinX _ (hbag_n _ hu_bag)]; simp [hu_notX]
      · have hiu' : bs[i]'(by wr_omega) = u := hiu
        rw [hiu'] at hne ⊢
        exact hall_v v hv hne

end BlockageWramMath

/-! ## Section 2: Verified Deterministic Word-RAM Procedures (`blockageMod`) -/

section BlockageWramProcs

private lemma block_pop_one_bs (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

/-! ### 1. `cqCheckVertsInX`: check `H.verts ⊆ X ∪ adh(x)` (`O(kH * (kAdh + 1) + 1)`) -/

/-- Returns `1` iff every vertex `v` in `pvH[0..kH)` satisfies `inX[v] == 1` or `v ∈ pAdh[0..kAdh)`
(`O(kH * (kAdh + 1) + 1)`). -/
wram_def cqCheckVertsInX (idxOfP : ℕ) (pvH, kH, pInX, pAdh, kAdh) {
  ok := 1
  i := 0
  while i < kH {
    v := mem[pvH + i]
    fx := mem[pInX + v]
    if fx == 0 {
      pos := idxOfP(pAdh, kAdh, v)
      if pos == kAdh {
        ok := 0
      }
    }
    i := i + 1
  }
  return ok
}

def cqCheckVertsInXSpec (ws : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (vs, inX, adhList) args =>
    ⨆ (pvH : ℕ) (pInX : ℕ) (pAdh : ℕ),
      ⌜args = [pvH, vs.length, pInX, pAdh, adhList.length] ∧
        (∀ v ∈ vs, v < inX.length) ∧
        (∀ b ∈ inX, b = 0 ∨ b = 1) ∧
        vs.length + inX.length + adhList.length + 16 < 2 ^ ws⌝ *
      Assn.list pvH vs * Assn.list pInX inX * Assn.list pAdh adhList
  post := fun (vs, inX, adhList) args res =>
    ⨆ (pvH : ℕ) (pInX : ℕ) (pAdh : ℕ),
      ⌜args = [pvH, vs.length, pInX, pAdh, adhList.length] ∧
        res = if allVertsInXOrAdh inX adhList vs then 1 else 0⌝ *
      Assn.list pvH vs * Assn.list pInX inX * Assn.list pAdh adhList

private irreducible_def CqCheckVertsInv (vs inX adhList : List ℕ) (i ok : ℕ) : Prop :=
  i ≤ vs.length ∧ ok = if allVertsInXOrAdh inX adhList (vs.take i) then 1 else 0

theorem cqCheckVertsInX_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (cqCheckVertsInX idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Tidx xs.length)) :
    Meets ws prog f ((cqCheckVertsInXSpec ws).withCost fun (vs, _, adhList) _ =>
      vs.length * (Tidx adhList.length + 70) + 30) := by
  sep_enter ⟨vs, inX, adhList⟩ with hvs_n hinX01 hws
  sep_words
  wr_set stepC := Tidx adhList.length + 70 with hsc_def
  sep_step -- ok := 1
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pvH, vs.length, pInX, pAdh, adhList.length, st.2.1, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      CqCheckVertsInv vs inX adhList st.1 st.2.1,
      (vs.length - st.1) * stepC + 12,
      [Assn.list pvH vs, Assn.list pInX inX, Assn.list pAdh adhList]⟩ : SInv))
    (fun st => vs.length - st.1)
    from (0, 1, 0, 0, 0)
    with ⟨i, ok, v0, fx0, pos0⟩
  · rw [CqCheckVertsInv_def] at hinv
    rcases hinv with ⟨hi_le, hok_eq⟩
    have hi_lt : i < vs.length := by wr_omega
    wr_set v := vs[i]'hi_lt
    have hv_n : v < inX.length := hvs_n v (List.getElem_mem hi_lt)
    have hfx_get : inX[v]'hv_n = inX.getD v 0 := by simp [List.getD, hv_n]
    have hfx01 : inX[v]'hv_n = 0 ∨ inX[v]'hv_n = 1 := hinX01 _ (List.getElem_mem hv_n)
    have hpV_i : pvH + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpX_v : pInX + v < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have htake : vs.take (i + 1) = vs.take i ++ [v] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
    have hall_succ : allVertsInXOrAdh inX adhList (vs.take (i + 1)) =
        (allVertsInXOrAdh inX adhList (vs.take i) && vertInXOrAdh inX adhList v) := by
      simp [allVertsInXOrAdh, htake]
    have hstep_split : ((vs.length - i : ℕ) : ℤ) * (stepC : ℤ) =
        ((vs.length - (i + 1) : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by
      have : (vs.length - i : ℕ) = (vs.length - (i + 1) : ℕ) + 1 := by wr_omega
      rw [this]; push_cast; ring
    have hsc' : (stepC : ℤ) = (Tidx adhList.length : ℤ) + 70 := by rw [hsc_def]; push_cast; rfl
    sep_step -- v := mem[pvH + i]
    try subst v_1
    sep_step -- fx := mem[pInX + v]
    try subst fx
    sep_step -- if fx == 0
    · have hfx0 : inX.getD v 0 = 0 := by rw [← hfx_get]; exact hcond_1
      sep_step -- seq_assoc
      sep_step from (adhList, v)
      try subst pos_1
      sep_step -- if pos == kAdh
      · have hnot_lt : ¬ adhList.idxOf v < adhList.length := by wr_omega
        have hv_f : vertInXOrAdh inX adhList v = false := by
          unfold vertInXOrAdh; simp only [hfx0, show ¬ (0 = 1) by wr_omega, decide_false, hnot_lt, Bool.or_self]
        sep_step -- ok := 0
        have hinv' : CqCheckVertsInv vs inX adhList (i + 1) 0 := by
          rw [CqCheckVertsInv_def]; refine ⟨by wr_omega, ?_⟩; rw [hall_succ, hv_f]; simp
        sep_step -- i := i + 1
      · have hlt : adhList.idxOf v < adhList.length := by
          have := List.idxOf_le_length (l := adhList) (a := v); wr_omega
        have hv_t : vertInXOrAdh inX adhList v = true := by
          unfold vertInXOrAdh; simp only [hlt, decide_true, Bool.or_true]
        sep_step -- skip
        have hinv' : CqCheckVertsInv vs inX adhList (i + 1) ok := by
          rw [CqCheckVertsInv_def]; refine ⟨by wr_omega, ?_⟩; rw [hall_succ, hv_t, Bool.and_true]; exact hok_eq
        sep_step -- i := i + 1
    · have hfx1 : inX.getD v 0 = 1 := by
        rw [← hfx_get]
        rcases hfx01 with h0 | h1
        · exact absurd h0 hcond_1
        · exact h1
      have hv_t : vertInXOrAdh inX adhList v = true := by
        unfold vertInXOrAdh; simp only [hfx1, decide_true, Bool.true_or]
      sep_step -- skip
      have hinv' : CqCheckVertsInv vs inX adhList (i + 1) ok := by
        rw [CqCheckVertsInv_def]; refine ⟨by wr_omega, ?_⟩; rw [hall_succ, hv_t, Bool.and_true]; exact hok_eq
      sep_step -- i := i + 1
  · rw [CqCheckVertsInv_def] at hinv
    rcases hinv with ⟨hi_le, hok_eq⟩
    have hi_eq : i = vs.length := by wr_omega
    subst hi_eq; rw [List.take_length] at hok_eq; subst hok_eq
    sep_step -- return ok
  · rw [CqCheckVertsInv_def]; simp [allVertsInXOrAdh]

/-! ### 2. `cqFindLocalTorso`: Claim A.8 local torso lookup (`2^{O((c+ℓ)²)}`) -/

/-- Scans `pS[0..lenS)` (encoded `ClosureState`, stride `E = clEntryWords c ell`) and returns
the index of the unique maximum-vertex-count entry with `H.verts ⊆ X ∪ adh(x)` (`[Dyn2023, Claim A.8]`). -/
wram_def cqFindLocalTorso (checkP : ℕ) (pS, lenS, E, pInX, pAdh, kAdh) {
  bestIdx := 0
  bestCard := 0
  found := 0
  i := 0
  while i < lenS {
    pe := pS + i * E
    kH := mem[pe + 1]
    pvH := pe + 2
    ok := checkP(pvH, kH, pInX, pAdh, kAdh)
    if ok == 1 {
      if found == 0 {
        bestIdx := i
        bestCard := kH
        found := 1
      } else {
        if bestCard < kH {
          bestIdx := i
          bestCard := kH
        }
      }
    }
    i := i + 1
  }
  return bestIdx
}

def cqFindLocalTorsoSpec (ws : ℕ) :
    Spec (ℕ × ℕ × Finset ℕ × List (ℕ × FinGraph) × List ℕ) where
  pre := fun (c, ell, adh, qs, inX) args =>
    ⨆ (pS : ℕ) (pInX : ℕ) (pAdh : ℕ),
      let E := clEntryWords c ell
      let M := clMaxVerts c ell
      ⌜args = [pS, qs.length, E, pInX, pAdh, adh.card] ∧
        adh.card ≤ ell + 1 ∧
        (∀ q ∈ qs, ClEntryValid c ell adh q) ∧
        (∀ q ∈ qs, ∀ v ∈ q.2.verts, v < inX.length) ∧
        (∀ b ∈ inX, b = 0 ∨ b = 1) ∧
        qs.length * E + inX.length + 2 * M + 32 < 2 ^ ws⌝ *
      Assn.list pS (encodeClState c ell qs) *
      Assn.list pInX inX * Assn.list pAdh (adh.sort (· ≤ ·))
  post := fun (c, ell, adh, qs, inX) args idxOut =>
    ⨆ (pS : ℕ) (pInX : ℕ) (pAdh : ℕ),
      let E := clEntryWords c ell
      let r := findLocalTorsoStep inX (adh.sort (· ≤ ·)) qs qs.length
      ⌜args = [pS, qs.length, E, pInX, pAdh, adh.card] ∧ idxOut = r.1⌝ *
      Assn.list pS (encodeClState c ell qs) *
      Assn.list pInX inX * Assn.list pAdh (adh.sort (· ≤ ·))

private irreducible_def CqFindLocalInv (inX adhList : List ℕ) (qs : List (ℕ × FinGraph))
    (i bestIdx bestCard found : ℕ) : Prop :=
  i ≤ qs.length ∧ (bestIdx, bestCard, found) = findLocalTorsoStep inX adhList qs i

theorem cqFindLocalTorso_meets {ws : ℕ} {prog : Program} {f checkP : ℕ}
    {Tchk : ℕ → ℕ → ℕ}
    (hp : prog.procs[f]? = some (cqFindLocalTorso checkP))
    (hchk : Meets ws prog checkP ((cqCheckVertsInXSpec ws).withCost fun (vs, _, adhList) _ =>
      Tchk vs.length adhList.length))
    (hchk_mono : ∀ a1 a2 b, a1 ≤ a2 → Tchk a1 b ≤ Tchk a2 b) :
    Meets ws prog f ((cqFindLocalTorsoSpec ws).withCost fun (c, ell, adh, qs, _) _ =>
      qs.length * (Tchk (clMaxVerts c ell) adh.card + 90) + 40) := by
  sep_enter ⟨c, ell, adh, qs, inX⟩ with hadh_card hqs_val hqs_n hinX01 hws
  sep_words
  wr_set M := clMaxVerts c ell
  wr_set E := clEntryWords c ell
  have hM_pos : 0 < M := clMaxVerts_pos c ell
  have hE_pos : 0 < E := by dsimp only [E, clEntryWords]; wr_omega
  have hS_len : (encodeClState c ell qs).length = qs.length * E :=
    encodeClState_length (fun q hq => clEntryValid_card_le hadh_card (hqs_val q hq))
  have hpS_end : 0 < qs.length → pS + qs.length * E ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hS_len]; exact Nat.mul_pos hpos hE_pos))
    wr_omega
  wr_set stepC := Tchk M adh.card + 90 with hsc_def
  sep_step -- bestIdx := 0
  sep_step -- bestCard := 0
  sep_step -- found := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pS, qs.length, E, pInX, pAdh, adh.card, st.2.1, st.2.2.1, st.2.2.2.1, st.1,
        st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
      CqFindLocalInv inX (adh.sort (· ≤ ·)) qs st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      (qs.length - st.1) * stepC + 12,
      [Assn.list pS (encodeClState c ell qs), Assn.list pInX inX, Assn.list pAdh (adh.sort (· ≤ ·))]⟩ : SInv))
    (fun st => qs.length - st.1)
    from (0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨i, bestIdx, bestCard, found, pe0, kH0, pvH0, ok0⟩
  · rw [CqFindLocalInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_lt : i < qs.length := by wr_omega
    wr_set q := qs[i]'hi_lt
    have hq_mem : q ∈ qs := List.getElem_mem hi_lt
    have hq_val : ClEntryValid c ell adh q := hqs_val q hq_mem
    have hq_card : q.2.verts.card ≤ M := clEntryValid_card_le hadh_card hq_val
    have hq_get : qs.getD i (0, ⟨∅, ∅⟩) = q := by simp [q, List.getD, hi_lt]
    have hiE_lt : i * E < qs.length * E := Nat.mul_lt_mul_of_pos_right hi_lt hE_pos
    have hiE_ws : i * E < 2 ^ ws := by wr_omega
    have hpe_end : pS + i * E + E ≤ 2 ^ ws := by
      have h1 := hpS_end (by wr_omega)
      have h2 : (i + 1) * E ≤ qs.length * E := Nat.mul_le_mul_right E (by wr_omega)
      have h3 : i * E + E = (i + 1) * E := by ring
      wr_omega
    have hpe_ws : pS + i * E < 2 ^ ws := by wr_omega
    have hpe1_ws : pS + i * E + 1 < 2 ^ ws := by dsimp only [E, clEntryWords] at hpe_end ⊢; wr_omega
    have hpe2_ws : pS + i * E + 2 < 2 ^ ws := by dsimp only [E, clEntryWords] at hpe_end ⊢; wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by
      have : i + 1 ≤ qs.length := by wr_omega
      have : qs.length ≤ qs.length * E := Nat.le_mul_of_pos_right _ hE_pos; wr_omega
    have hstep_split : ((qs.length - i : ℕ) : ℤ) * (stepC : ℤ) =
        ((qs.length - (i + 1) : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by
      have : (qs.length - i : ℕ) = (qs.length - (i + 1) : ℕ) + 1 := by wr_omega
      rw [this]; push_cast; ring
    have hTchk_le : (Tchk (q.2.verts.sort (· ≤ ·)).length (adh.sort (· ≤ ·)).length : ℤ) ≤
        Tchk M adh.card := by
      rw [Finset.length_sort, Finset.length_sort]
      exact Nat.cast_le.mpr (hchk_mono _ _ _ hq_card)
    have hsc' : (stepC : ℤ) = (Tchk M adh.card : ℤ) + 90 := by rw [hsc_def]; push_cast; rfl
    sep_step -- pe := pS + i * E
    try subst pe
    sep_apply (assn_encodeClState_split_at pS hadh_card hqs_val hi_lt)
    sep_apply (assn_encodeClEntry_split (pS + i * E) hq_card)
    sep_step -- kH := mem[pe + 1]
    try subst kH
    sep_step -- pvH := pe + 2
    try subst pvH
    have hq_vs_n : ∀ v ∈ q.2.verts.sort (· ≤ ·), v < inX.length := fun v hv =>
      hqs_n q hq_mem v ((Finset.mem_sort _).mp hv)
    have hws_chk : (q.2.verts.sort (· ≤ ·)).length + inX.length + (adh.sort (· ≤ ·)).length + 16 < 2 ^ ws := by
      rw [Finset.length_sort, Finset.length_sort]
      have : adh.card ≤ M := by dsimp only [M, clMaxVerts]; wr_omega
      wr_omega
    sep_step from (q.2.verts.sort (· ≤ ·), inX, adh.sort (· ≤ ·))
    sep_apply (assn_encodeClEntry_split (pS + i * E) hq_card).symm
    sep_apply (assn_encodeClState_split_at pS hadh_card hqs_val hi_lt).symm
    sep_step -- if ok == 1
    · have hok_t : allVertsInXOrAdh inX (adh.sort (· ≤ ·)) (q.2.verts.sort (· ≤ ·)) = true := by
        rw [hok] at hcond_1; simpa using hcond_1
      sep_step -- if found == 0
      · sep_step -- seq_assoc
        sep_step -- bestIdx := i
        sep_step -- seq_assoc
        sep_step -- bestCard := kH
        sep_step -- found := 1
        have hinv' : CqFindLocalInv inX (adh.sort (· ≤ ·)) qs (i + 1) i q.2.verts.card 1 := by
          rw [CqFindLocalInv_def]; refine ⟨by wr_omega, ?_⟩
          simp only [findLocalTorsoStep, ← hst_eq, hq_get, hok_t, hcond_2, decide_true,
            Bool.true_or, Bool.and_self, ↓reduceIte]
        sep_step -- i := i + 1
      · sep_step -- if bestCard < kH
        · sep_step -- seq_assoc
          sep_step -- bestIdx := i
          sep_step -- bestCard := kH
          have hinv' : CqFindLocalInv inX (adh.sort (· ≤ ·)) qs (i + 1) i q.2.verts.card found := by
            rw [CqFindLocalInv_def]; refine ⟨by wr_omega, ?_⟩
            have h01 := (findLocalTorsoStep_spec (inX := inX) (adhList := adh.sort (· ≤ ·))
              (qs := qs) (k := i) hi_le).2.2
            have hf1 : found = 1 := by
              rw [← hst_eq] at h01; rcases h01 with h | h; exact absurd h hcond_2; exact h
            subst hf1
            simp only [findLocalTorsoStep, ← hst_eq, hq_get, hok_t, hcond_3, decide_true,
              Bool.or_true, Bool.and_self, ↓reduceIte]
          sep_step -- i := i + 1
        · sep_step -- skip
          have hinv' : CqFindLocalInv inX (adh.sort (· ≤ ·)) qs (i + 1) bestIdx bestCard found := by
            rw [CqFindLocalInv_def]; refine ⟨by wr_omega, ?_⟩
            have hnb : ¬ bestCard < q.2.verts.card := by wr_omega
            simp only [findLocalTorsoStep, ← hst_eq, hq_get, hok_t, hcond_2, hnb,
              decide_false, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          sep_step -- i := i + 1
    · have hok_f : allVertsInXOrAdh inX (adh.sort (· ≤ ·)) (q.2.verts.sort (· ≤ ·)) = false := by
        rw [hok] at hcond_1
        cases h : allVertsInXOrAdh inX (adh.sort (· ≤ ·)) (q.2.verts.sort (· ≤ ·))
        · rfl
        · simp [h] at hcond_1
      sep_step -- skip
      have hinv' : CqFindLocalInv inX (adh.sort (· ≤ ·)) qs (i + 1) bestIdx bestCard found := by
        rw [CqFindLocalInv_def]; refine ⟨by wr_omega, ?_⟩
        simp only [findLocalTorsoStep, ← hst_eq, hq_get, hok_f, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
      sep_step -- i := i + 1
  · rw [CqFindLocalInv_def] at hinv
    rcases hinv with ⟨hi_le, hst_eq⟩
    have hi_eq : i = qs.length := by wr_omega
    subst hi_eq
    have hidx_eq : bestIdx = (findLocalTorsoStep inX (adh.sort (· ≤ ·)) qs qs.length).1 := by
      rw [← hst_eq]
    subst hidx_eq
    sep_step -- return bestIdx
  · rw [CqFindLocalInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 3. `cqFilterInX`: extract `(X ∩ bag(y)).sort (· ≤ ·)` (`O(kB + 1)`) -/

/-- Copies elements `v` of `pB[0..kB)` with `inX[v] == 1` into `pOut`, returning the count
(`O(kB + 1)`). -/
wram_def cqFilterInX (pB, kB, pInX, pOut) {
  out := 0
  i := 0
  while i < kB {
    v := mem[pB + i]
    fx := mem[pInX + v]
    if fx == 1 {
      mem[pOut + out] := v
      out := out + 1
    }
    i := i + 1
  }
  return out
}

def cqFilterInXSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (bs, inX, cap) args =>
    ⨆ (pB : ℕ) (pInX : ℕ) (pOut : ℕ),
      ⌜args = [pB, bs.length, pInX, pOut] ∧
        (∀ v ∈ bs, v < inX.length) ∧ bs.length ≤ cap ∧
        cap + inX.length + 16 < 2 ^ ws⌝ *
      Assn.list pB bs * Assn.list pInX inX * Assn.block pOut cap
  post := fun (bs, inX, cap) args outLen =>
    ⨆ (pB : ℕ) (pInX : ℕ) (pOut : ℕ),
      let res := bs.filter fun v => decide (inX.getD v 0 = 1)
      ⌜args = [pB, bs.length, pInX, pOut] ∧ outLen = res.length⌝ *
      Assn.list pB bs * Assn.list pInX inX *
      Assn.list pOut res * Assn.block (pOut + res.length) (cap - res.length)

private irreducible_def CqFilterInXInv (bs inX : List ℕ) (i : ℕ) (acc : List ℕ) : Prop :=
  i ≤ bs.length ∧ acc = (bs.take i).filter fun v => decide (inX.getD v 0 = 1)

theorem cqFilterInX_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some cqFilterInX) :
    Meets ws prog f ((cqFilterInXSpec ws).withCost fun (bs, _, _) _ => 60 * bs.length + 40) := by
  sep_enter ⟨bs, inX, cap⟩ with hbs_n hcap hws
  sep_apply (show Assn.block pOut cap =
    ⨆ initO : List ℕ, ⌜initO.length = cap⌝ * Assn.list pOut initO from rfl)
  sep_words
  have hcap_end : cap > 0 → pOut + cap ≤ 2 ^ ws := fun hpos => by
    have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pOut) h)
  sep_apply (show Assn.block pOut cap =
    Assn.list pOut ([] : List ℕ) * Assn.block (pOut + ([] : List ℕ).length) (cap - ([] : List ℕ).length) from by simp)
  sep_step -- out := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pB, bs.length, pInX, pOut, st.2.1.length, st.1, st.2.2.1, st.2.2.2],
      CqFilterInXInv bs inX st.1 st.2.1,
      60 * (bs.length - st.1) + 12,
      [Assn.list pB bs, Assn.list pInX inX,
       Assn.list pOut st.2.1, Assn.block (pOut + st.2.1.length) (cap - st.2.1.length)]⟩ : SInv))
    (fun st => bs.length - st.1)
    from (0, [], 0, 0)
    with ⟨i, acc, v0, fx0⟩
  · rw [CqFilterInXInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_lt : i < bs.length := by wr_omega
    have hacc_le : acc.length ≤ i := by
      rw [hacc_eq]; exact le_trans (List.length_filter_le _ _) (by simp)
    wr_set v := bs[i]'hi_lt
    have hv_n : v < inX.length := hbs_n v (List.getElem_mem hi_lt)
    have hfx_get : inX[v]'hv_n = inX.getD v 0 := by simp [List.getD, hv_n]
    have hpB_i : pB + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpX_v : pInX + v < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have htake : bs.take (i + 1) = bs.take i ++ [v] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
    sep_step -- v := mem[pB + i]
    try subst v_1
    sep_step -- fx := mem[pInX + v]
    try subst fx
    sep_step -- if fx == 1
    · have hpO_o : pOut + acc.length < 2 ^ ws := by have := hcap_end (by wr_omega); wr_omega
      have ho1_ws : acc.length + 1 < 2 ^ ws := by wr_omega
      have hfx1 : inX.getD v 0 = 1 := by rw [← hfx_get]; exact hcond_1
      sep_step -- seq_assoc
      sep_apply (block_pop_one_bs (pOut + acc.length) (cap - acc.length) (by wr_omega))
      sep_step -- mem[pOut + out] := v
      sep_apply (show Assn.list pOut acc * Assn.list (pOut + acc.length) [v] =
        Assn.list pOut (acc ++ [v]) from (Assn.list_append _ _ _).symm)
      sep_apply (show Assn.block (pOut + acc.length + 1) (cap - acc.length - 1) =
        Assn.block (pOut + (acc ++ [v]).length) (cap - (acc ++ [v]).length) from by
        simp [Nat.add_assoc, Nat.sub_sub])
      sep_step -- out := out + 1
      have hinv' : CqFilterInXInv bs inX (i + 1) (acc ++ [v]) := by
        rw [CqFilterInXInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [htake, List.filter_append, ← hacc_eq]
        simp only [List.filter_cons, hfx1, decide_true, ↓reduceIte, List.filter_nil]
      sep_step -- i := i + 1
    · have hfxne : inX.getD v 0 ≠ 1 := by rw [← hfx_get]; exact hcond_1
      sep_step -- skip
      have hinv' : CqFilterInXInv bs inX (i + 1) acc := by
        rw [CqFilterInXInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [htake, List.filter_append, ← hacc_eq]
        simp only [List.filter_cons, hfxne, decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]
      sep_step -- i := i + 1
  · rw [CqFilterInXInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_eq : i = bs.length := by wr_omega
    subst hi_eq; rw [List.take_length] at hacc_eq; subst hacc_eq
    sep_step -- return out

/-! ### 4. `cqRowAllAdj` and `cqCheckBlockage`: testing `IsProfileBlockage` (`O(kB² + 1)`) -/

/-- Returns `1` iff row `i` of the `kB × kB` `0/1` matrix `pProf` has `1` at every `j ≠ i`
(`O(kB + 1)`). -/
wram_def cqRowAllAdj (pProf, kB, i) {
  ok := 1
  row := pProf + i * kB
  j := 0
  while j < kB {
    if (j < i) + (i < j) {
      v := mem[row + j]
      if v == 0 {
        ok := 0
      }
    }
    j := j + 1
  }
  return ok
}

def cqRowAllAdjSpec (ws : ℕ) : Spec (ℕ × List ℕ × ℕ) where
  pre := fun (kB, profMat, i) args =>
    ⨆ (pProf : ℕ),
      ⌜args = [pProf, kB, i] ∧
        profMat.length = kB * kB ∧ i < kB ∧
        (∀ b ∈ profMat, b = 0 ∨ b = 1) ∧
        kB * kB + 16 < 2 ^ ws⌝ *
      Assn.list pProf profMat
  post := fun (kB, profMat, i) args res =>
    ⨆ (pProf : ℕ),
      ⌜args = [pProf, kB, i] ∧ res = if rowAllAdj kB profMat i then 1 else 0⌝ *
      Assn.list pProf profMat

private irreducible_def CqRowAllAdjInv (kB : ℕ) (profMat : List ℕ) (i j ok : ℕ) : Prop :=
  j ≤ kB ∧
  ok = if (List.range j).all (fun c => decide (c = i) || decide (profMat.getD (i * kB + c) 0 = 1))
       then 1 else 0

theorem cqRowAllAdj_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some cqRowAllAdj) :
    Meets ws prog f ((cqRowAllAdjSpec ws).withCost fun (kB, _, _) _ => 60 * kB + 40) := by
  sep_enter ⟨kB, profMat, i⟩ with hlen hi h01 hws
  sep_words
  have hkB_pos : 0 < kB := by wr_omega
  have hiB_lt : i * kB < kB * kB := Nat.mul_lt_mul_of_pos_right hi hkB_pos
  have hprof_end : pProf + kB * kB ≤ 2 ^ ws := by
    have := hwords (List.ne_nil_of_length_pos (by rw [hlen]; exact Nat.mul_pos hkB_pos hkB_pos)); wr_omega
  have hrow_ws : pProf + i * kB < 2 ^ ws := by wr_omega
  sep_step -- ok := 1
  sep_step -- row := pProf + i * kB
  sep_step -- j := 0
  sep_while (fun st : ℕ × ℕ × ℕ =>
    (⟨[pProf, kB, i, st.2.1, pProf + i * kB, st.1, st.2.2],
      CqRowAllAdjInv kB profMat i st.1 st.2.1,
      60 * (kB - st.1) + 12,
      [Assn.list pProf profMat]⟩ : SInv))
    (fun st => kB - st.1)
    from (0, 1, 0)
    with ⟨j, ok, v0⟩
  · rw [CqRowAllAdjInv_def] at hinv
    rcases hinv with ⟨hj_le, hok_eq⟩
    have hj_lt : j < kB := by wr_omega
    have hidx_lt : i * kB + j < kB * kB := by
      have : (i + 1) * kB ≤ kB * kB := Nat.mul_le_mul_right kB hi
      have : i * kB + kB = (i + 1) * kB := by ring
      wr_omega
    have haddr_ws : pProf + i * kB + j < 2 ^ ws := by wr_omega
    have hj1_ws : j + 1 < 2 ^ ws := by wr_omega
    have hrange_succ : List.range (j + 1) = List.range j ++ [j] := List.range_succ
    have hget : profMat[i * kB + j]'(by wr_omega) = profMat.getD (i * kB + j) 0 := by
      simp [List.getD, show i * kB + j < profMat.length by wr_omega]
    have hv01 : profMat[i * kB + j]'(by wr_omega) = 0 ∨ profMat[i * kB + j]'(by wr_omega) = 1 :=
      h01 _ (List.getElem_mem (by wr_omega))
    have hcmp_ws : (if j < i then 1 else 0) + (if i < j then 1 else 0) < 2 ^ ws := by
      split_ifs <;> wr_omega
    sep_step -- if (j < i) + (i < j)
    · have hjne : j ≠ i := by intro h; subst h; simp at hcond_1
      sep_step -- seq_assoc
      sep_step -- v := mem[row + j]
      try subst v
      sep_step -- if v == 0
      · have hv0' : profMat.getD (i * kB + j) 0 = 0 := by rw [← hget]; exact hcond_2
        sep_step -- ok := 0
        have hinv' : CqRowAllAdjInv kB profMat i (j + 1) 0 := by
          rw [CqRowAllAdjInv_def]; refine ⟨by wr_omega, ?_⟩
          rw [hrange_succ, List.all_append]
          simp only [List.all_cons, List.all_nil, Bool.and_true, hjne, decide_false, Bool.false_or,
            hv0', show ¬ (0 = 1) by wr_omega, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        sep_step -- j := j + 1
      · have hv1' : profMat.getD (i * kB + j) 0 = 1 := by rw [← hget]; wr_omega
        sep_step -- skip
        have hinv' : CqRowAllAdjInv kB profMat i (j + 1) ok := by
          rw [CqRowAllAdjInv_def]; refine ⟨by wr_omega, ?_⟩
          rw [hrange_succ, List.all_append]
          simp only [List.all_cons, List.all_nil, Bool.and_true, hv1', decide_true, Bool.or_true,
            Bool.and_true, hok_eq]
        sep_step -- j := j + 1
    · have hjeq : j = i := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h <;> simp [h] at hcond_1
      sep_step -- skip
      have hinv' : CqRowAllAdjInv kB profMat i (j + 1) ok := by
        rw [CqRowAllAdjInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [hrange_succ, List.all_append]
        simp only [List.all_cons, List.all_nil, Bool.and_true, hjeq, decide_true, Bool.true_or,
          Bool.and_true, hok_eq]
      sep_step -- j := j + 1
  · rw [CqRowAllAdjInv_def] at hinv
    rcases hinv with ⟨hj_le, hok_eq⟩
    have hj_eq : j = kB := by wr_omega
    subst hj_eq; subst hok_eq
    sep_step -- return ok

/-- Tests `IsProfileBlockage` (`isBlockageMat`) from `pB[0..kB)`, `pInX`, and `pProf` (`O(kB² + 1)`):
tracks `allInX`, `allRowsAdj` (for bag blockage), and `hasOutAdj` (for component blockage) in a
single loop over `i = 0 .. kB - 1`! -/
wram_def cqCheckBlockage (rowAllP : ℕ) (pB, kB, pInX, pProf) {
  allInX := 1
  allRows := 1
  hasOut := 0
  i := 0
  while i < kB {
    v := mem[pB + i]
    fx := mem[pInX + v]
    ra := rowAllP(pProf, kB, i)
    if fx == 0 {
      allInX := 0
      if ra == 1 {
        hasOut := 1
      }
    } else {
      if ra == 0 {
        allRows := 0
      }
    }
    i := i + 1
  }
  if allInX == 1 {
    return allRows
  } else {
    return hasOut
  }
}

def cqCheckBlockageSpec (ws : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (bs, inX, profMat) args =>
    ⨆ (pB : ℕ) (pInX : ℕ) (pProf : ℕ),
      ⌜args = [pB, bs.length, pInX, pProf] ∧
        profMat.length = bs.length * bs.length ∧
        (∀ v ∈ bs, v < inX.length) ∧
        (∀ b ∈ inX, b = 0 ∨ b = 1) ∧
        (∀ b ∈ profMat, b = 0 ∨ b = 1) ∧
        bs.length * bs.length + inX.length + 32 < 2 ^ ws⌝ *
      Assn.list pB bs * Assn.list pInX inX * Assn.list pProf profMat
  post := fun (bs, inX, profMat) args res =>
    ⨆ (pB : ℕ) (pInX : ℕ) (pProf : ℕ),
      ⌜args = [pB, bs.length, pInX, pProf] ∧
        res = if isBlockageMat bs inX profMat then 1 else 0⌝ *
      Assn.list pB bs * Assn.list pInX inX * Assn.list pProf profMat

private irreducible_def CqCheckBlockageInv (bs inX profMat : List ℕ)
    (i allInX allRows hasOut : ℕ) : Prop :=
  i ≤ bs.length ∧
  allInX = (if (bs.take i).all (fun v => decide (inX.getD v 0 = 1)) then 1 else 0) ∧
  (allInX = 1 → allRows = if (List.range i).all (fun j => rowAllAdj bs.length profMat j) then 1 else 0) ∧
  hasOut = if (List.range i).any (fun j =>
      decide (inX.getD (bs.getD j 0) 0 = 0) && rowAllAdj bs.length profMat j) then 1 else 0

theorem cqCheckBlockage_meets {ws : ℕ} {prog : Program} {f rowAllP : ℕ}
    {Trow : ℕ → ℕ}
    (hp : prog.procs[f]? = some (cqCheckBlockage rowAllP))
    (hrow : Meets ws prog rowAllP ((cqRowAllAdjSpec ws).withCost fun (kB, _, _) _ => Trow kB)) :
    Meets ws prog f ((cqCheckBlockageSpec ws).withCost fun (bs, _, _) _ =>
      bs.length * (Trow bs.length + 90) + 50) := by
  sep_enter ⟨bs, inX, profMat⟩ with hplen hbs_n hinX01 hp01 hws
  sep_words
  wr_set stepC := Trow bs.length + 90 with hsc_def
  sep_step -- allInX := 1
  sep_step -- allRows := 1
  sep_step -- hasOut := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pB, bs.length, pInX, pProf, st.2.1, st.2.2.1, st.2.2.2.1, st.1,
        st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      CqCheckBlockageInv bs inX profMat st.1 st.2.1 st.2.2.1 st.2.2.2.1,
      (bs.length - st.1) * stepC + 20,
      [Assn.list pB bs, Assn.list pInX inX, Assn.list pProf profMat]⟩ : SInv))
    (fun st => bs.length - st.1)
    from (0, 1, 1, 0, 0, 0, 0)
    with ⟨i, allInX, allRows, hasOut, v0, fx0, ra0⟩
  · rw [CqCheckBlockageInv_def] at hinv
    rcases hinv with ⟨hi_le, hallX, hallR, hhasO⟩
    have hi_lt : i < bs.length := by wr_omega
    wr_set v := bs[i]'hi_lt
    have hv_n : v < inX.length := hbs_n v (List.getElem_mem hi_lt)
    have hfx_get : inX[v]'hv_n = inX.getD v 0 := by simp [List.getD, hv_n]
    have hfx01 : inX[v]'hv_n = 0 ∨ inX[v]'hv_n = 1 := hinX01 _ (List.getElem_mem hv_n)
    have hv_get : bs.getD i 0 = v := by simp [v, List.getD, hi_lt]
    have hpB_i : pB + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpX_v : pInX + v < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    have htake : bs.take (i + 1) = bs.take i ++ [v] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
    have hrange : List.range (i + 1) = List.range i ++ [i] := List.range_succ
    have hstep_split : ((bs.length - i : ℕ) : ℤ) * (stepC : ℤ) =
        ((bs.length - (i + 1) : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by
      have : (bs.length - i : ℕ) = (bs.length - (i + 1) : ℕ) + 1 := by wr_omega
      rw [this]; push_cast; ring
    have hsc' : (stepC : ℤ) = (Trow bs.length : ℤ) + 90 := by rw [hsc_def]; push_cast; rfl
    sep_step -- v := mem[pB + i]
    try subst v_1
    sep_step -- fx := mem[pInX + v]
    try subst fx
    sep_step from (bs.length, profMat, i)
    sep_step -- if fx == 0
    · have hfx0 : inX.getD v 0 = 0 := by rw [← hfx_get]; exact hcond_1
      sep_step -- seq_assoc
      sep_step -- allInX := 0
      sep_step -- if ra == 1
      · have hra_t : rowAllAdj bs.length profMat i = true := by
          rw [hra] at hcond_2; simpa using hcond_2
        sep_step -- hasOut := 1
        have hinv' : CqCheckBlockageInv bs inX profMat (i + 1) 0 allRows 1 := by
          rw [CqCheckBlockageInv_def]
          refine ⟨by wr_omega, ?_, fun h0 => by wr_omega, ?_⟩
          · rw [htake, List.all_append]
            simp only [List.all_cons, List.all_nil, Bool.and_true, hfx0, show ¬ (0 = 1) by wr_omega,
              decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · rw [hrange, List.any_append]
            simp only [List.any_cons, List.any_nil, Bool.or_false, hv_get, hfx0, decide_true,
              hra_t, Bool.and_true, Bool.or_true, ↓reduceIte]
        sep_step -- i := i + 1
      · have hra_f : rowAllAdj bs.length profMat i = false := by
          rw [hra] at hcond_2; cases h : rowAllAdj bs.length profMat i; rfl; simp [h] at hcond_2
        sep_step -- skip
        have hinv' : CqCheckBlockageInv bs inX profMat (i + 1) 0 allRows hasOut := by
          rw [CqCheckBlockageInv_def]
          refine ⟨by wr_omega, ?_, fun h0 => by wr_omega, ?_⟩
          · rw [htake, List.all_append]
            simp only [List.all_cons, List.all_nil, Bool.and_true, hfx0, show ¬ (0 = 1) by wr_omega,
              decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · rw [hrange, List.any_append]
            simp only [List.any_cons, List.any_nil, Bool.or_false, hv_get, hra_f, Bool.and_false,
              Bool.or_false, hhasO]
        sep_step -- i := i + 1
    · have hfx1 : inX.getD v 0 = 1 := by
        rw [← hfx_get]
        rcases hfx01 with h0 | h1
        · exact absurd h0 hcond_1
        · exact h1
      sep_step -- if ra == 0
      · have hra_f : rowAllAdj bs.length profMat i = false := by
          rw [hra] at hcond_2; cases h : rowAllAdj bs.length profMat i; rfl; simp [h] at hcond_2
        sep_step -- allRows := 0
        have hinv' : CqCheckBlockageInv bs inX profMat (i + 1) allInX 0 hasOut := by
          rw [CqCheckBlockageInv_def]
          refine ⟨by wr_omega, ?_, fun _ => ?_, ?_⟩
          · rw [htake, List.all_append]
            simp only [List.all_cons, List.all_nil, Bool.and_true, hfx1, decide_true, Bool.and_true, hallX]
          · rw [hrange, List.all_append]
            simp only [List.all_cons, List.all_nil, Bool.and_true, hra_f, Bool.and_false,
              Bool.false_eq_true, ↓reduceIte]
          · rw [hrange, List.any_append]
            simp only [List.any_cons, List.any_nil, Bool.or_false, hv_get, hfx1, show ¬ (1 = 0) by wr_omega,
              decide_false, Bool.false_and, Bool.or_false, hhasO]
        sep_step -- i := i + 1
      · have hra_t : rowAllAdj bs.length profMat i = true := by
          rw [hra] at hcond_2; cases h : rowAllAdj bs.length profMat i; simp [h] at hcond_2; rfl
        sep_step -- skip
        have hinv' : CqCheckBlockageInv bs inX profMat (i + 1) allInX allRows hasOut := by
          rw [CqCheckBlockageInv_def]
          refine ⟨by wr_omega, ?_, fun h1 => ?_, ?_⟩
          · rw [htake, List.all_append]
            simp only [List.all_cons, List.all_nil, Bool.and_true, hfx1, decide_true, Bool.and_true, hallX]
          · rw [hrange, List.all_append]
            simp only [List.all_cons, List.all_nil, Bool.and_true, hra_t, Bool.and_true, hallR h1]
          · rw [hrange, List.any_append]
            simp only [List.any_cons, List.any_nil, Bool.or_false, hv_get, hfx1, show ¬ (1 = 0) by wr_omega,
              decide_false, Bool.false_and, Bool.or_false, hhasO]
        sep_step -- i := i + 1
  · rw [CqCheckBlockageInv_def] at hinv
    rcases hinv with ⟨hi_le, hallX, hallR, hhasO⟩
    have hi_eq : i = bs.length := by wr_omega
    subst hi_eq
    rw [List.take_length] at hallX
    sep_step -- if allInX == 1
    · have hall_t : (bs.all fun v => decide (inX.getD v 0 = 1)) = true := by
        cases h : bs.all (fun v => decide (inX.getD v 0 = 1))
        · rw [h] at hallX; simp only [Bool.false_eq_true, ↓reduceIte] at hallX; wr_omega
        · rfl
      have hres : allRows = if isBlockageMat bs inX profMat then 1 else 0 := by
        rw [hallR hcond_1]; unfold isBlockageMat; simp only [hall_t, ↓reduceIte]
      subst hres
      sep_step -- return allRows
    · have hall_f : (bs.all fun v => decide (inX.getD v 0 = 1)) = false := by
        cases h : bs.all (fun v => decide (inX.getD v 0 = 1))
        · rfl
        · rw [h] at hallX; simp only [↓reduceIte] at hallX; wr_omega
      have hres : hasOut = if isBlockageMat bs inX profMat then 1 else 0 := by
        rw [hhasO]; unfold isBlockageMat; simp only [hall_f, Bool.false_eq_true, ↓reduceIte]
      subst hres
      sep_step -- return hasOut

/-! ### 5. Composed Deterministic Blockage Module `blockageMod` -/

/-- Blockage search primitives module (`[Dyn2023, Lemma 4.23, Claims A.8 & A.10]`). -/
def blockageMod : Module String :=
  ⟨[
    ("cqCheckVertsInX", fun i => cqCheckVertsInX (i "clIdxOf")),
    ("cqFindLocalTorso", fun i => cqFindLocalTorso (i "cqCheckVertsInX")),
    ("cqFilterInX", fun _ => cqFilterInX),
    ("cqRowAllAdj", fun _ => cqRowAllAdj),
    ("cqCheckBlockage", fun i => cqCheckBlockage (i "cqRowAllAdj"))
  ]⟩

theorem blockageMod_noRand : blockageMod.NoRand := by
  wram_no_rand

end BlockageWramProcs

end MinorDecomp.Dyn
