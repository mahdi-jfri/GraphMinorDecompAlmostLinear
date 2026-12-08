module

public import MinorDecomp.Torso.MapCompressPass
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Pass-level Word-RAM procedures for linear-time `BaseMap` compression (`MapCompressPassProcs`)

This file implements and verifies the six shared pass-level Word-RAM procedures used by Pass 1
(primal contraction) and Pass 2 (dual deletion) in `MapCompressAlgo.lean`:

1. `mapLabelOrbits`: partitions `0 .. F - 1` into `(tA, tB)`-orbits, writing a canonical orbit
   representative `val[z] < F` for every flag `z` (`val[a] = val[b] ↔ SameOrb F tA tB a b`).
2. `mapSeedPred`: seeds the BFS queue with all `(tA, tB)`-orbits containing a flag `z` with
   `pred[z] ≠ 0`.
3. `mapSeedVortices`: seeds the BFS queue with the `(tA, tB)`-orbits of the `b` marked flags
   `vFaces[0 .. b - 1]`.
4. `mapBfsForest`: expands a multi-source BFS spanning forest across non-real `tCross` edges,
   recording `(eList[k], orbLo[k], orbHi[k])` and proving `ForestData`.
5. `mapApplyStep` & `mapApplyForest`: iterates `k = 0 .. eCnt - 1` calling `mapSpliceEdge` and
   `mapFillSlice` while `4 < alive`, computing `applyForestState` in `O(F + 1)` total time.
6. `mapRemapFaces`: remaps `vFaces[0 .. b - 1]` to surviving compacted flag indices via `faceId`,
   `survFace`, and `newIdx`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

private lemma getD_eq_getElem' {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := List.getD_eq_getElem l 0 hi

private lemma getD_set_self' {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  rw [getD_eq_getElem' (by simp [hi]), List.getElem_set_self]

private lemma getD_set_ne' {l : List ℕ} {i j v : ℕ} (hne : j ≠ i) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [getD_eq_getElem' (by simp [hj]), getD_eq_getElem' hj, List.getElem_set_ne (Ne.symm hne)]
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

private lemma floodQueueGood_zero {F : ℕ} {q : List ℕ} (hq : q.length = F) :
    FloodQueueGood F (List.replicate F 0) q 0 := by
  refine ⟨by simp, hq, Nat.zero_le F, by simp, fun i hi => by wr_omega, fun x hx => ?_⟩
  rw [getD_eq_getElem' (by simp [hx])]
  simp

private lemma floodQueue_tl_lt {F : ℕ} {vis q : List ℕ} {tl y : ℕ}
    (hgood : FloodQueueGood F vis q tl) (hy : y < F) (hy0 : vis.getD y 0 = 0) : tl < F := by
  have hle : tl ≤ F := hgood.2.2.1
  by_contra hge
  have heq : tl = F := by wr_omega
  subst tl
  have htake : q.take F = q := List.take_of_length_le (by rw [hgood.2.1])
  have hmem : y ∈ q.take F := by
    rw [htake]; exact q_mem_all hgood.2.1 (htake ▸ hgood.2.2.2.1) hgood.2.2.2.2.1 ⟨y, hy⟩
  exact absurd hy0 ((hgood.2.2.2.2.2 y hy).mpr hmem)

private lemma mem_take_append_split {q : List ℕ} {tl0 tl x : ℕ}
    (hle : tl0 ≤ tl) (htl : tl ≤ q.length) :
    x ∈ q.take tl ↔ x ∈ q.take tl0 ∨ x ∈ (q.drop tl0).take (tl - tl0) := by
  rw [q_take_split_slice hle htl, List.mem_append]

private lemma take_eq_of_take_eq {q₁ q₂ : List ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : q₁.take b = q₂.take b) : q₁.take a = q₂.take a := by
  have h1 : q₁.take a = (q₁.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
  have h2 : q₂.take a = (q₂.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
  rw [h1, h, ← h2]

private lemma drop_take_eq_of_take_eq {q₁ q₂ : List ℕ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : q₁.take c = q₂.take c) : (q₁.drop a).take (b - a) = (q₂.drop a).take (b - a) := by
  have h1 : (q₁.drop a).take (b - a) = ((q₁.take c).drop a).take (b - a) := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
  have h2 : (q₂.drop a).take (b - a) = ((q₂.take c).drop a).take (b - a) := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by wr_omega)]
  rw [h1, h, ← h2]

/-! ## 1. `mapLabelOrbits` -/

/-- Label every flag `z < F` with a canonical representative `val[z] < F` of its `(tA, tB)`-orbit. -/
wram_def mapLabelOrbits (floodP fillP : ℕ) (F, tA, tB, vis, val, q) {
  tmp := fillP(vis, F, 0)
  tl := 0
  z := 0
  while z < F {
    if mem[vis + z] == 0 {
      tl := floodP(tA, tB, vis, val, q, z, z, tl)
    }
    z := z + 1
  }
  return 0
}

/-- Input bundle for `mapLabelOrbits`. -/
structure MapLabelInput where
  F : ℕ
  tA : List ℕ
  tB : List ℕ
  vis0 : List ℕ
  val0 : List ℕ
  q0 : List ℕ

/-- Loop invariant for `mapLabelOrbits`. -/
structure LabelOrbsInv (s : MapLabelInput) (vis val q : List ℕ) (tl z : ℕ) : Prop where
  z_le : z ≤ s.F
  good : FloodQueueGood s.F vis q tl
  val_len : val.length = s.F
  closed : ∀ i < s.F, vis.getD i 0 ≠ 0 →
    vis.getD (s.tA.getD i 0) 0 ≠ 0 ∧ vis.getD (s.tB.getD i 0) 0 ≠ 0
  done_lt : ∀ i < z, vis.getD i 0 ≠ 0
  val_lt : ∀ i < s.F, vis.getD i 0 ≠ 0 → val.getD i 0 < s.F
  val_orb : ∀ (a : Fin s.F), vis.getD a.1 0 ≠ 0 →
    ∀ (hv : val.getD a.1 0 < s.F), SameOrb s.F s.tA s.tB a ⟨val.getD a.1 0, hv⟩
  val_eq : ∀ a b : Fin s.F, vis.getD a.1 0 ≠ 0 → vis.getD b.1 0 ≠ 0 →
    SameOrb s.F s.tA s.tB a b → val.getD a.1 0 = val.getD b.1 0

/-- Specification for `mapLabelOrbits`. -/
def mapLabelOrbitsSpec (w : ℕ) : Spec MapLabelInput where
  pre := fun s args => ⨆ (pA : ℕ) (pB : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ),
    ⌜args = [s.F, pA, pB, pVis, pVal, pQ] ∧
      s.tA.length = s.F ∧ s.tB.length = s.F ∧ s.vis0.length = s.F ∧
      s.val0.length = s.F ∧ s.q0.length = s.F ∧
      s.F < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ i < s.F, s.tA.getD i 0 < s.F ∧ s.tB.getD i 0 < s.F) ∧
      (∀ i < s.F, s.tA.getD (s.tA.getD i 0) 0 = i ∧ s.tB.getD (s.tB.getD i 0) 0 = i)⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pVis s.vis0 *
    Assn.list pVal s.val0 * Assn.list pQ s.q0
  post := fun s args r => ⨆ (pA : ℕ) (pB : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ)
      (vis' : List ℕ) (val' : List ℕ) (q' : List ℕ),
    ⌜args = [s.F, pA, pB, pVis, pVal, pQ] ∧ r = 0 ∧
      vis'.length = s.F ∧ val'.length = s.F ∧ q'.length = s.F ∧
      (∀ z < s.F, val'.getD z 0 < s.F) ∧
      (∀ a b : Fin s.F, val'.getD a.1 0 = val'.getD b.1 0 ↔ SameOrb s.F s.tA s.tB a b)⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pVis vis' *
    Assn.list pVal val' * Assn.list pQ q'

theorem mapLabelOrbits_meets {w : ℕ} {p : Program} {f floodP fillP : ℕ}
    (hp : p.procs[f]? = some (mapLabelOrbits floodP fillP))
    (hflood : Meets w p floodP (mapFloodOrbitSpec w))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((mapLabelOrbitsSpec w).withCost fun s _ => 350 * s.F + 180) := by
  sep_enter s with htA htB hvis0 hval0 hq0 hFfit hw hlt hinv
  sep_step from (s.vis0, 0) -- fill(vis, F, 0)
  rw [hvis0]
  sep_step -- tl := 0
  sep_step -- z := 0
  have hinv0 : LabelOrbsInv s (List.replicate s.F 0) s.val0 s.q0 0 0 := by
    refine ⟨Nat.zero_le _, floodQueueGood_zero hq0, hval0, ?_, fun i hi => by wr_omega, ?_, ?_, ?_⟩
    · intro i hi hne; rw [getD_eq_getElem' (by simp [hi])] at hne; simp at hne
    · intro i hi hne; rw [getD_eq_getElem' (by simp [hi])] at hne; simp at hne
    · intro a hne; rw [getD_eq_getElem' (by simp [a.2])] at hne; simp at hne
    · intro a _ hne; rw [getD_eq_getElem' (by simp [a.2])] at hne; simp at hne
  sep_while (fun (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[s.F, pA, pB, pVis, pVal, pQ, 0, st.2.2.2.1, st.2.2.2.2],
        LabelOrbsInv s st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2,
        170 * (s.F - st.2.2.2.1) + 140 * (s.F - st.2.2.2.2) + 25,
        [Assn.list pA s.tA, Assn.list pB s.tB, Assn.list pVis st.1, Assn.list pVal st.2.1,
         Assn.list pQ st.2.2.1]⟩ : SInv))
    (fun st => s.F - st.2.2.2.2)
    from (List.replicate s.F 0, s.val0, s.q0, 0, 0)
    with ⟨vis', val', q', tl', z⟩
  · have hgood := hinv_1.good
    have hvlen := hgood.1; have hqlen := hgood.2.1; have htl_le := hgood.2.2.1
    have hval_len := hinv_1.val_len
    have hcl := hinv_1.closed
    sep_step -- if vis[z] == 0
    · have hz0 : vis'.getD z 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      have hz_fit : z < 2 ^ w := hcond.trans hFfit
      sep_step from ⟨s.F, s.tA, s.tB, vis', val', q', z, z, tl'⟩
        with htl_lt hgood1 hval1_len hq_pref hvis_old hval_old hval_new hnew_iff hcl1
      have hinv_next : LabelOrbsInv s vis'_1 val'_1 q'_1 tl (z + 1) := by
        have htl1_le : tl ≤ s.F := hgood1.2.2.1
        have hvis1_iff : ∀ x < s.F, vis'_1.getD x 0 ≠ 0 ↔
            vis'.getD x 0 ≠ 0 ∨ x ∈ (q'_1.drop tl').take (tl - tl') := by
          intro x hx
          rw [hgood1.2.2.2.2.2 x hx,
            mem_take_append_split (tl0 := tl') htl_lt.le (by rw [hgood1.2.1]; exact htl1_le),
            hq_pref, ← hgood.2.2.2.2.2 x hx]
        refine ⟨by wr_omega, hgood1, hval1_len, hcl1, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases hiz : i = z
          · subst hiz
            exact (hvis1_iff i hcond).mpr (Or.inr ((hnew_iff ⟨i, hcond⟩ hcond).mpr (Relation.EqvGen.refl _)))
          · have hold := hinv_1.done_lt i (by wr_omega)
            rw [hvis_old i (by wr_omega) hold]; exact hold
        · intro i hi hvi
          by_cases hm : i ∈ (q'_1.drop tl').take (tl - tl')
          · rw [hval_new i hm]; exact hcond
          · rw [hval_old i hi hm]
            have hold : vis'.getD i 0 ≠ 0 := ((hvis1_iff i hi).mp hvi).resolve_right hm
            exact hinv_1.val_lt i hi hold
        · intro a hva hv_lt
          by_cases hm : a.1 ∈ (q'_1.drop tl').take (tl - tl')
          · have hveq : val'_1.getD a.1 0 = z := hval_new a.1 hm
            have h1 := (hnew_iff a hcond).mp hm
            have hfin : (⟨val'_1.getD a.1 0, hv_lt⟩ : Fin s.F) = ⟨z, hcond⟩ := Fin.ext hveq
            rw [hfin]; exact Relation.EqvGen.symm _ _ h1
          · have hveq : val'_1.getD a.1 0 = val'.getD a.1 0 := hval_old a.1 a.2 hm
            have hold : vis'.getD a.1 0 ≠ 0 := ((hvis1_iff a.1 a.2).mp hva).resolve_right hm
            have hv0 : val'.getD a.1 0 < s.F := hveq ▸ hv_lt
            have hfin : (⟨val'_1.getD a.1 0, hv_lt⟩ : Fin s.F) = ⟨val'.getD a.1 0, hv0⟩ := Fin.ext hveq
            rw [hfin]; exact hinv_1.val_orb a hold hv0
        · intro a b hva hvb hab
          by_cases hma : a.1 ∈ (q'_1.drop tl').take (tl - tl')
          · have hza : SameOrb s.F s.tA s.tB ⟨z, hcond⟩ a := (hnew_iff a hcond).mp hma
            have hmb : b.1 ∈ (q'_1.drop tl').take (tl - tl') :=
              (hnew_iff b hcond).mpr (Relation.EqvGen.trans _ _ _ hza hab)
            rw [hval_new a.1 hma, hval_new b.1 hmb]
          · have hmb : b.1 ∉ (q'_1.drop tl').take (tl - tl') := fun hmb => by
              have hzb : SameOrb s.F s.tA s.tB ⟨z, hcond⟩ b := (hnew_iff b hcond).mp hmb
              exact hma ((hnew_iff a hcond).mpr (Relation.EqvGen.trans _ _ _ hzb (Relation.EqvGen.symm _ _ hab)))
            rw [hval_old a.1 a.2 hma, hval_old b.1 b.2 hmb]
            have hoa : vis'.getD a.1 0 ≠ 0 := ((hvis1_iff a.1 a.2).mp hva).resolve_right hma
            have hob : vis'.getD b.1 0 ≠ 0 := ((hvis1_iff b.1 b.2).mp hvb).resolve_right hmb
            exact hinv_1.val_eq a b hoa hob hab
      sep_run
    · have hz1 : vis'.getD z 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      have hinv_next : LabelOrbsInv s vis' val' q' tl' (z + 1) := by
        refine ⟨by wr_omega, hgood, hval_len, hcl, ?_, hinv_1.val_lt, hinv_1.val_orb, hinv_1.val_eq⟩
        intro i hi
        by_cases hiz : i = z
        · subst hiz; exact hz1
        · exact hinv_1.done_lt i (by wr_omega)
      sep_run
  · have hz_eq : z = s.F := by have := hinv_1.z_le; wr_omega
    subst hz_eq
    have htl_le := hinv_1.good.2.2.1
    have hall : ∀ i < s.F, vis'.getD i 0 ≠ 0 := hinv_1.done_lt
    have hvlt : ∀ i < s.F, val'.getD i 0 < s.F := fun i hi => hinv_1.val_lt i hi (hall i hi)
    have hiff : ∀ a b : Fin s.F, val'.getD a.1 0 = val'.getD b.1 0 ↔ SameOrb s.F s.tA s.tB a b := by
      intro a b
      constructor
      · intro heq
        have h1 := hinv_1.val_orb a (hall a.1 a.2) (hvlt a.1 a.2)
        have h2 := hinv_1.val_orb b (hall b.1 b.2) (hvlt b.1 b.2)
        have hfin : (⟨val'.getD a.1 0, hvlt a.1 a.2⟩ : Fin s.F) = ⟨val'.getD b.1 0, hvlt b.1 b.2⟩ :=
          Fin.ext heq
        exact Relation.EqvGen.trans _ _ _ h1 (hfin ▸ Relation.EqvGen.symm _ _ h2)
      · exact hinv_1.val_eq a b (hall a.1 a.2) (hall b.1 b.2)
    have hv_len := hinv_1.good.1
    have hq_len := hinv_1.good.2.1
    have hval_len := hinv_1.val_len
    sep_run

/-! ## 2. `mapSeedPred` and `mapSeedVortices` -/

/-- Seed the BFS queue with every `(tA, tB)`-orbit containing a flag `z < F` with `pred[z] ≠ 0`. -/
wram_def mapSeedPred (floodP : ℕ) (F, tA, tB, pred, vis, val, q, tl) {
  z := 0
  while z < F {
    if mem[pred + z] {
      if mem[vis + z] == 0 {
        tl := floodP(tA, tB, vis, val, q, z, z, tl)
      }
    }
    z := z + 1
  }
  return tl
}

/-- Input bundle for `mapSeedPred`. -/
structure MapSeedPredInput where
  F : ℕ
  tA : List ℕ
  tB : List ℕ
  pred : List ℕ
  vis0 : List ℕ
  val0 : List ℕ
  q0 : List ℕ
  tl0 : ℕ

/-- Loop invariant for `mapSeedPred`. -/
structure SeedPredInv (s : MapSeedPredInput) (vis val q : List ℕ) (tl z : ℕ) : Prop where
  z_le : z ≤ s.F
  tl_ge : s.tl0 ≤ tl
  good : FloodQueueGood s.F vis q tl
  val_len : val.length = s.F
  closed : ∀ i < s.F, vis.getD i 0 ≠ 0 →
    vis.getD (s.tA.getD i 0) 0 ≠ 0 ∧ vis.getD (s.tB.getD i 0) 0 ≠ 0
  q_pref : q.take s.tl0 = s.q0.take s.tl0
  vis_old : ∀ i < s.F, s.vis0.getD i 0 ≠ 0 → vis.getD i 0 ≠ 0
  done_pred : ∀ i < z, s.pred.getD i 0 ≠ 0 → vis.getD i 0 ≠ 0
  only_seeded : ∀ a : Fin s.F, vis.getD a.1 0 ≠ 0 →
    s.vis0.getD a.1 0 ≠ 0 ∨ ∃ w : Fin s.F, s.pred.getD w.1 0 ≠ 0 ∧ SameOrb s.F s.tA s.tB w a

/-- Specification for `mapSeedPred` (using amortized credit potential `170 * (F - tl)`). -/
def mapSeedPredSpec (w : ℕ) : Spec MapSeedPredInput where
  pre := fun s args => ⨆ (pA : ℕ) (pB : ℕ) (pP : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ),
    ⌜args = [s.F, pA, pB, pP, pVis, pVal, pQ, s.tl0] ∧
      s.tA.length = s.F ∧ s.tB.length = s.F ∧ s.pred.length = s.F ∧
      s.val0.length = s.F ∧ s.F < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ i < s.F, s.tA.getD i 0 < s.F ∧ s.tB.getD i 0 < s.F) ∧
      (∀ i < s.F, s.tA.getD (s.tA.getD i 0) 0 = i ∧ s.tB.getD (s.tB.getD i 0) 0 = i) ∧
      (∀ i < s.F, s.vis0.getD i 0 ≠ 0 →
        s.vis0.getD (s.tA.getD i 0) 0 ≠ 0 ∧ s.vis0.getD (s.tB.getD i 0) 0 ≠ 0) ∧
      FloodQueueGood s.F s.vis0 s.q0 s.tl0⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pP s.pred *
    Assn.list pVis s.vis0 * Assn.list pVal s.val0 * Assn.list pQ s.q0 *
    $ ((170 * (s.F - s.tl0) + 150 * s.F + 40 : ℕ) : ℤ)
  post := fun s args tl' => ⨆ (pA : ℕ) (pB : ℕ) (pP : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ)
      (vis' : List ℕ) (val' : List ℕ) (q' : List ℕ),
    ⌜args = [s.F, pA, pB, pP, pVis, pVal, pQ, s.tl0] ∧
      s.tl0 ≤ tl' ∧ FloodQueueGood s.F vis' q' tl' ∧ val'.length = s.F ∧
      q'.take s.tl0 = s.q0.take s.tl0 ∧
      (∀ i < s.F, vis'.getD i 0 ≠ 0 →
        vis'.getD (s.tA.getD i 0) 0 ≠ 0 ∧ vis'.getD (s.tB.getD i 0) 0 ≠ 0) ∧
      (∀ i < s.F, s.vis0.getD i 0 ≠ 0 → vis'.getD i 0 ≠ 0) ∧
      (∀ i < s.F, s.pred.getD i 0 ≠ 0 → vis'.getD i 0 ≠ 0) ∧
      (∀ a : Fin s.F, vis'.getD a.1 0 ≠ 0 →
        s.vis0.getD a.1 0 ≠ 0 ∨ ∃ w : Fin s.F, s.pred.getD w.1 0 ≠ 0 ∧ SameOrb s.F s.tA s.tB w a)⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pP s.pred *
    Assn.list pVis vis' * Assn.list pVal val' * Assn.list pQ q' *
    $ ((170 * (s.F - tl') : ℕ) : ℤ)

theorem mapSeedPred_meets {w : ℕ} {p : Program} {f floodP : ℕ}
    (hp : p.procs[f]? = some (mapSeedPred floodP))
    (hflood : Meets w p floodP (mapFloodOrbitSpec w)) :
    Meets w p f (mapSeedPredSpec w) := by
  sep_enter s with htA htB hpred hval0 hFfit hw hlt hinv hcl0 hgood0
  sep_step -- z := 0
  have hinv0 : SeedPredInv s s.vis0 s.val0 s.q0 s.tl0 0 :=
    ⟨Nat.zero_le _, le_refl _, hgood0, hval0, hcl0, rfl, fun _ _ h => h,
      fun _ hi => by wr_omega, fun a ha => Or.inl ha⟩
  sep_while (fun (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ) =>
      (⟨[s.F, pA, pB, pP, pVis, pVal, pQ, st.2.2.2.1, st.2.2.2.2],
        SeedPredInv s st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2,
        170 * (s.F - st.2.2.2.1) + 150 * (s.F - st.2.2.2.2) + 25,
        [Assn.list pA s.tA, Assn.list pB s.tB, Assn.list pP s.pred,
         Assn.list pVis st.1, Assn.list pVal st.2.1, Assn.list pQ st.2.2.1]⟩ : SInv))
    (fun st => s.F - st.2.2.2.2)
    from (s.vis0, s.val0, s.q0, s.tl0, 0)
    with ⟨vis', val', q', tl', z⟩
  · have hgood := hinv_1.good
    have hvlen := hgood.1; have hqlen := hgood.2.1; have htl_le := hgood.2.2.1
    have hval_len := hinv_1.val_len; have hcl := hinv_1.closed
    sep_step -- if pred[z]
    · have hpz : s.pred.getD z 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      sep_step -- if vis[z] == 0
      · have hz0 : vis'.getD z 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
        have hz_fit : z < 2 ^ w := hcond.trans hFfit
        sep_step from ⟨s.F, s.tA, s.tB, vis', val', q', z, z, tl'⟩
          with htl_lt hgood1 hval1_len hq_pref1 hvis_old hval_old hval_new hnew_iff hcl1
        have hinv_next : SeedPredInv s vis'_1 val'_1 q'_1 tl (z + 1) := by
          have htl1_le : tl ≤ s.F := hgood1.2.2.1
          have htl0_le : s.tl0 ≤ tl' := hinv_1.tl_ge
          have hvis1_iff : ∀ x < s.F, vis'_1.getD x 0 ≠ 0 ↔
              vis'.getD x 0 ≠ 0 ∨ x ∈ (q'_1.drop tl').take (tl - tl') := by
            intro x hx
            rw [hgood1.2.2.2.2.2 x hx,
              mem_take_append_split (tl0 := tl') htl_lt.le (by rw [hgood1.2.1]; exact htl1_le),
              hq_pref1, ← hgood.2.2.2.2.2 x hx]
          refine ⟨by wr_omega, by wr_omega, hgood1, hval1_len, hcl1, ?_, ?_, ?_, ?_⟩
          · exact (take_eq_of_take_eq htl0_le hq_pref1).trans hinv_1.q_pref
          · intro i hi h0
            have h1 := hinv_1.vis_old i hi h0
            rw [hvis_old i hi h1]; exact h1
          · intro i hi hpi
            by_cases hiz : i = z
            · subst hiz
              exact (hvis1_iff i hcond).mpr (Or.inr ((hnew_iff ⟨i, hcond⟩ hcond).mpr (Relation.EqvGen.refl _)))
            · have h1 := hinv_1.done_pred i (by wr_omega) hpi
              rw [hvis_old i (by wr_omega) h1]; exact h1
          · intro a hva
            rcases (hvis1_iff a.1 a.2).mp hva with hold | hnew
            · exact hinv_1.only_seeded a hold
            · exact Or.inr ⟨⟨z, hcond⟩, hpz, (hnew_iff a hcond).mp hnew⟩
        sep_run
      · have hz1 : vis'.getD z 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
        have hinv_next : SeedPredInv s vis' val' q' tl' (z + 1) := by
          refine ⟨by wr_omega, hinv_1.tl_ge, hgood, hval_len, hcl, hinv_1.q_pref, hinv_1.vis_old,
            ?_, hinv_1.only_seeded⟩
          intro i hi hpi
          by_cases hiz : i = z
          · subst hiz; exact hz1
          · exact hinv_1.done_pred i (by wr_omega) hpi
        sep_run
    · have hpz : s.pred.getD z 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      have hinv_next : SeedPredInv s vis' val' q' tl' (z + 1) := by
        refine ⟨by wr_omega, hinv_1.tl_ge, hgood, hval_len, hcl, hinv_1.q_pref, hinv_1.vis_old,
          ?_, hinv_1.only_seeded⟩
        intro i hi hpi
        by_cases hiz : i = z
        · subst hiz; exact absurd hpz hpi
        · exact hinv_1.done_pred i (by wr_omega) hpi
      sep_run
  · have hz_eq : z = s.F := by have := hinv_1.z_le; wr_omega
    subst hz_eq
    have htl_ge := hinv_1.tl_ge
    have hgood := hinv_1.good
    have htl_le := hgood.2.2.1
    have hval_len := hinv_1.val_len
    have hqp := hinv_1.q_pref
    have hcl := hinv_1.closed
    have hvo := hinv_1.vis_old
    have hdp := hinv_1.done_pred
    have hos := hinv_1.only_seeded
    sep_run

/-- Seed the BFS queue with the `(tA, tB)`-orbits of the `b` marked flags `vFaces[0 .. b - 1]`. -/
wram_def mapSeedVortices (floodP : ℕ) (F, b, tA, tB, vFaces, vis, val, q, tl) {
  i := 0
  while i < b {
    f := mem[vFaces + i]
    if mem[vis + f] == 0 {
      tl := floodP(tA, tB, vis, val, q, f, f, tl)
    }
    i := i + 1
  }
  return tl
}

/-- Input bundle for `mapSeedVortices`. -/
structure MapSeedVortInput where
  F : ℕ
  tA : List ℕ
  tB : List ℕ
  vFaces : List ℕ
  vis0 : List ℕ
  val0 : List ℕ
  q0 : List ℕ
  tl0 : ℕ

/-- Loop invariant for `mapSeedVortices`. -/
structure SeedVortInv (s : MapSeedVortInput) (vis val q : List ℕ) (tl i : ℕ) : Prop where
  i_le : i ≤ s.vFaces.length
  tl_ge : s.tl0 ≤ tl
  good : FloodQueueGood s.F vis q tl
  val_len : val.length = s.F
  closed : ∀ x < s.F, vis.getD x 0 ≠ 0 →
    vis.getD (s.tA.getD x 0) 0 ≠ 0 ∧ vis.getD (s.tB.getD x 0) 0 ≠ 0
  vis_old : ∀ x < s.F, s.vis0.getD x 0 ≠ 0 → vis.getD x 0 ≠ 0
  done_vort : ∀ j < i, vis.getD (s.vFaces.getD j 0) 0 ≠ 0
  only_seeded : ∀ a : Fin s.F, vis.getD a.1 0 ≠ 0 →
    s.vis0.getD a.1 0 ≠ 0 ∨
    ∃ (j : Fin s.vFaces.length) (hj : s.vFaces.getD j.1 0 < s.F),
      SameOrb s.F s.tA s.tB ⟨s.vFaces.getD j.1 0, hj⟩ a

/-- Specification for `mapSeedVortices` (amortized potential `170 * (F - tl)`). -/
def mapSeedVorticesSpec (w : ℕ) : Spec MapSeedVortInput where
  pre := fun s args => ⨆ (pA : ℕ) (pB : ℕ) (pVF : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ),
    ⌜args = [s.F, s.vFaces.length, pA, pB, pVF, pVis, pVal, pQ, s.tl0] ∧
      s.tA.length = s.F ∧ s.tB.length = s.F ∧ s.val0.length = s.F ∧
      s.F < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ j < s.vFaces.length, s.vFaces.getD j 0 < s.F) ∧
      (∀ x < s.F, s.tA.getD x 0 < s.F ∧ s.tB.getD x 0 < s.F) ∧
      (∀ x < s.F, s.tA.getD (s.tA.getD x 0) 0 = x ∧ s.tB.getD (s.tB.getD x 0) 0 = x) ∧
      (∀ x < s.F, s.vis0.getD x 0 ≠ 0 →
        s.vis0.getD (s.tA.getD x 0) 0 ≠ 0 ∧ s.vis0.getD (s.tB.getD x 0) 0 ≠ 0) ∧
      FloodQueueGood s.F s.vis0 s.q0 s.tl0⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pVF s.vFaces *
    Assn.list pVis s.vis0 * Assn.list pVal s.val0 * Assn.list pQ s.q0 *
    $ ((170 * (s.F - s.tl0) + 150 * s.vFaces.length + 40 : ℕ) : ℤ)
  post := fun s args tl' => ⨆ (pA : ℕ) (pB : ℕ) (pVF : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ)
      (vis' : List ℕ) (val' : List ℕ) (q' : List ℕ),
    ⌜args = [s.F, s.vFaces.length, pA, pB, pVF, pVis, pVal, pQ, s.tl0] ∧
      s.tl0 ≤ tl' ∧ FloodQueueGood s.F vis' q' tl' ∧ val'.length = s.F ∧
      (∀ x < s.F, vis'.getD x 0 ≠ 0 →
        vis'.getD (s.tA.getD x 0) 0 ≠ 0 ∧ vis'.getD (s.tB.getD x 0) 0 ≠ 0) ∧
      (∀ x < s.F, s.vis0.getD x 0 ≠ 0 → vis'.getD x 0 ≠ 0) ∧
      (∀ j < s.vFaces.length, vis'.getD (s.vFaces.getD j 0) 0 ≠ 0) ∧
      (∀ a : Fin s.F, vis'.getD a.1 0 ≠ 0 →
        s.vis0.getD a.1 0 ≠ 0 ∨
        ∃ (j : Fin s.vFaces.length) (hj : s.vFaces.getD j.1 0 < s.F),
          SameOrb s.F s.tA s.tB ⟨s.vFaces.getD j.1 0, hj⟩ a)⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pVF s.vFaces *
    Assn.list pVis vis' * Assn.list pVal val' * Assn.list pQ q' *
    $ ((170 * (s.F - tl') : ℕ) : ℤ)

theorem mapSeedVortices_meets {w : ℕ} {p : Program} {f floodP : ℕ}
    (hp : p.procs[f]? = some (mapSeedVortices floodP))
    (hflood : Meets w p floodP (mapFloodOrbitSpec w)) :
    Meets w p f (mapSeedVorticesSpec w) := by
  sep_enter s with htA htB hval0 hFfit hw hvlt hlt hinv hcl0 hgood0
  sep_step -- i := 0
  have hinv0 : SeedVortInv s s.vis0 s.val0 s.q0 s.tl0 0 :=
    ⟨Nat.zero_le _, le_refl _, hgood0, hval0, hcl0, fun _ _ h => h,
      fun _ hj => by wr_omega, fun a ha => Or.inl ha⟩
  sep_while (fun (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
      (⟨[s.F, s.vFaces.length, pA, pB, pVF, pVis, pVal, pQ, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2],
        SeedVortInv s st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1,
        170 * (s.F - st.2.2.2.1) + 150 * (s.vFaces.length - st.2.2.2.2.1) + 25,
        [Assn.list pA s.tA, Assn.list pB s.tB, Assn.list pVF s.vFaces,
         Assn.list pVis st.1, Assn.list pVal st.2.1, Assn.list pQ st.2.2.1]⟩ : SInv))
    (fun st => s.vFaces.length - st.2.2.2.2.1)
    from (s.vis0, s.val0, s.q0, s.tl0, 0, 0)
    with ⟨vis', val', q', tl', i, f_r⟩
  · have hgood := hinv_1.good
    have hvlen := hgood.1; have hqlen := hgood.2.1; have htl_le := hgood.2.2.1
    have hval_len := hinv_1.val_len; have hcl := hinv_1.closed
    wr_set fv := s.vFaces.getD i 0
    have hfv_lt : fv < s.F := hvlt i hcond
    have hfv_el : s.vFaces[i]'hcond = fv := (getD_eq_getElem' hcond).symm
    sep_step with hf_eq -- f := vFaces[i]
    rw [hfv_el] at hf_eq
    subst hf_eq
    have hfv_lt' : fv < vis'.length := by wr_omega
    sep_step -- if vis[f] == 0
    · have hf0 : vis'.getD fv 0 = 0 := by rwa [getD_eq_getElem' hfv_lt']
      have hfv_fit : fv < 2 ^ w := hfv_lt.trans hFfit
      sep_step from ⟨s.F, s.tA, s.tB, vis', val', q', fv, fv, tl'⟩
        with htl_lt hgood1 hval1_len hq_pref1 hvis_old hval_old hval_new hnew_iff hcl1
      have hinv_next : SeedVortInv s vis'_1 val'_1 q'_1 tl (i + 1) := by
        have htl1_le : tl ≤ s.F := hgood1.2.2.1
        have htl0_le : s.tl0 ≤ tl' := hinv_1.tl_ge
        have hvis1_iff : ∀ x < s.F, vis'_1.getD x 0 ≠ 0 ↔
            vis'.getD x 0 ≠ 0 ∨ x ∈ (q'_1.drop tl').take (tl - tl') := by
          intro x hx
          rw [hgood1.2.2.2.2.2 x hx,
            mem_take_append_split (tl0 := tl') htl_lt.le (by rw [hgood1.2.1]; exact htl1_le),
            hq_pref1, ← hgood.2.2.2.2.2 x hx]
        refine ⟨by wr_omega, by wr_omega, hgood1, hval1_len, hcl1, ?_, ?_, ?_⟩
        · intro x hx h0
          have h1 := hinv_1.vis_old x hx h0
          rw [hvis_old x hx h1]; exact h1
        · intro j hj
          by_cases hji : j = i
          · subst hji
            exact (hvis1_iff fv hfv_lt).mpr (Or.inr ((hnew_iff ⟨fv, hfv_lt⟩ hfv_lt).mpr (Relation.EqvGen.refl _)))
          · have h1 := hinv_1.done_vort j (by wr_omega)
            rw [hvis_old _ (hvlt j (by wr_omega)) h1]; exact h1
        · intro a hva
          rcases (hvis1_iff a.1 a.2).mp hva with hold | hnew
          · exact hinv_1.only_seeded a hold
          · exact Or.inr ⟨⟨i, hcond⟩, hfv_lt, (hnew_iff a hfv_lt).mp hnew⟩
      sep_run
    · have hf1 : vis'.getD fv 0 ≠ 0 := by rwa [getD_eq_getElem' hfv_lt']
      have hinv_next : SeedVortInv s vis' val' q' tl' (i + 1) := by
        refine ⟨by wr_omega, hinv_1.tl_ge, hgood, hval_len, hcl, hinv_1.vis_old, ?_, hinv_1.only_seeded⟩
        intro j hj
        by_cases hji : j = i
        · subst hji; exact hf1
        · exact hinv_1.done_vort j (by wr_omega)
      sep_run
  · have hi_eq : i = s.vFaces.length := by have := hinv_1.i_le; wr_omega
    subst hi_eq
    have htl_ge := hinv_1.tl_ge
    have hgood := hinv_1.good
    have htl_le := hgood.2.2.1
    have hval_len := hinv_1.val_len
    have hcl := hinv_1.closed
    have hvo := hinv_1.vis_old
    have hdv := hinv_1.done_vort
    have hos := hinv_1.only_seeded
    sep_run

/-! ## 3. `mapBfsForest` -/

/-- Multi-source BFS spanning forest across non-real `tCross` edges, recording each tree edge
`eList[k]` and the queue slice `[orbLo[k], orbHi[k])` of its newly flooded `(tA, tB)`-orbit. -/
wram_def mapBfsForest (floodP : ℕ) (F, tA, tB, tCross, real, vis, val, q, tl, eList, orbLo, orbHi) {
  hd := 0
  eCnt := 0
  while hd < tl {
    x := mem[q + hd]
    hd := hd + 1
    if mem[real + x] == 0 {
      y := mem[tCross + x]
      if mem[vis + y] == 0 {
        mem[eList + eCnt] := x
        mem[orbLo + eCnt] := tl
        tl := floodP(tA, tB, vis, val, q, y, y, tl)
        mem[orbHi + eCnt] := tl
        eCnt := eCnt + 1
      }
    }
  }
  return eCnt
}

/-- Input bundle for `mapBfsForest`. -/
structure MapBfsForestInput where
  F : ℕ
  tA : List ℕ
  tB : List ℕ
  tCross : List ℕ
  real : List ℕ
  vis0 : List ℕ
  val0 : List ℕ
  q0 : List ℕ
  tl0 : ℕ
  eList0 : List ℕ
  orbLo0 : List ℕ
  orbHi0 : List ℕ

/-- Loop invariant for `mapBfsForest`. -/
structure BfsForestInv (s : MapBfsForestInput) (vis val q eList orbLo orbHi : List ℕ)
    (hd tl eCnt : ℕ) : Prop where
  hd_le : hd ≤ tl
  tl_ge : s.tl0 ≤ tl
  good : FloodQueueGood s.F vis q tl
  val_len : val.length = s.F
  closed : ∀ i < s.F, vis.getD i 0 ≠ 0 →
    vis.getD (s.tA.getD i 0) 0 ≠ 0 ∧ vis.getD (s.tB.getD i 0) 0 ≠ 0
  q_pref : q.take s.tl0 = s.q0.take s.tl0
  eCnt_le : eCnt ≤ tl - s.tl0
  eList_len : eList.length = s.F
  orbLo_len : orbLo.length = s.F
  orbHi_len : orbHi.length = s.F
  slice_bounds : ∀ k < eCnt, orbLo.getD k 0 < orbHi.getD k 0 ∧ orbHi.getD k 0 ≤ tl
  slice_first : 0 < eCnt → orbLo.getD 0 0 = s.tl0
  slice_chain : ∀ k, k + 1 < eCnt → orbLo.getD (k + 1) 0 = orbHi.getD k 0
  slice_last : 0 < eCnt → orbHi.getD (eCnt - 1) 0 = tl
  slice_empty : eCnt = 0 → s.tl0 = tl
  edge_in_prev : ∀ k < eCnt, eList.getD k 0 ∈ q.take (orbLo.getD k 0)
  edge_nonreal : ∀ k < eCnt, s.real.getD (eList.getD k 0) 0 = 0
  slice_is_orb : ∀ k < eCnt, ∀ (x : Fin s.F) (hy : s.tCross.getD (eList.getD k 0) 0 < s.F),
    x.1 ∈ (q.drop (orbLo.getD k 0)).take (orbHi.getD k 0 - orbLo.getD k 0) ↔
      SameOrb s.F s.tA s.tB ⟨s.tCross.getD (eList.getD k 0) 0, hy⟩ x
  expanded : ∀ i < hd, s.real.getD (q.getD i 0) 0 = 0 → vis.getD (s.tCross.getD (q.getD i 0) 0) 0 ≠ 0

/-- Specification for `mapBfsForest` (amortized potential `170 * (F - tl0) + 220 * F + 60`). -/
def mapBfsForestSpec (w : ℕ) : Spec MapBfsForestInput where
  pre := fun s args =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pR : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ)
      (pE : ℕ) (pLo : ℕ) (pHi : ℕ),
    ⌜args = [s.F, pA, pB, pC, pR, pVis, pVal, pQ, s.tl0, pE, pLo, pHi] ∧
      s.tA.length = s.F ∧ s.tB.length = s.F ∧ s.tCross.length = s.F ∧ s.real.length = s.F ∧
      s.val0.length = s.F ∧ s.eList0.length = s.F ∧ s.orbLo0.length = s.F ∧ s.orbHi0.length = s.F ∧
      0 < s.tl0 ∧ s.F < 2 ^ w ∧ 1 < 2 ^ w ∧
      (∀ i < s.F, s.tA.getD i 0 < s.F ∧ s.tB.getD i 0 < s.F ∧ s.tCross.getD i 0 < s.F) ∧
      (∀ i < s.F, s.tA.getD (s.tA.getD i 0) 0 = i ∧ s.tB.getD (s.tB.getD i 0) 0 = i) ∧
      (∀ i < s.F, s.vis0.getD i 0 ≠ 0 →
        s.vis0.getD (s.tA.getD i 0) 0 ≠ 0 ∧ s.vis0.getD (s.tB.getD i 0) 0 ≠ 0) ∧
      FloodQueueGood s.F s.vis0 s.q0 s.tl0⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pC s.tCross * Assn.list pR s.real *
    Assn.list pVis s.vis0 * Assn.list pVal s.val0 * Assn.list pQ s.q0 *
    Assn.list pE s.eList0 * Assn.list pLo s.orbLo0 * Assn.list pHi s.orbHi0 *
    $ ((170 * (s.F - s.tl0) + 220 * s.F + 60 : ℕ) : ℤ)
  post := fun s args eCnt =>
    ⨆ (pA : ℕ) (pB : ℕ) (pC : ℕ) (pR : ℕ) (pVis : ℕ) (pVal : ℕ) (pQ : ℕ)
      (pE : ℕ) (pLo : ℕ) (pHi : ℕ)
      (vis' : List ℕ) (val' : List ℕ) (q' : List ℕ) (eList' : List ℕ) (orbLo' : List ℕ) (orbHi' : List ℕ),
    ⌜args = [s.F, pA, pB, pC, pR, pVis, pVal, pQ, s.tl0, pE, pLo, pHi] ∧
      (∃ tl', BfsForestInv s vis' val' q' eList' orbLo' orbHi' tl' tl' eCnt) ∧
      (∀ i < s.F, vis'.getD i 0 ≠ 0 → s.real.getD i 0 = 0 → vis'.getD (s.tCross.getD i 0) 0 ≠ 0)⌝ *
    Assn.list pA s.tA * Assn.list pB s.tB * Assn.list pC s.tCross * Assn.list pR s.real *
    Assn.list pVis vis' * Assn.list pVal val' * Assn.list pQ q' *
    Assn.list pE eList' * Assn.list pLo orbLo' * Assn.list pHi orbHi'

/-- Extract `ForestData` from a completed `BfsForestInv` once `tl' = F` (by `primal_forest_complete`
or `dual_forest_complete`). -/
theorem bfsForestInv_to_forestData {s : MapBfsForestInput} {vis val q eList orbLo orbHi : List ℕ}
    {eCnt : ℕ} (hinv : BfsForestInv s vis val q eList orbLo orbHi s.F s.F eCnt) (htl0 : 0 < s.tl0) :
    ForestData s.F s.tA s.tB s.tCross s.real s.tl0 q eList orbLo orbHi eCnt := by
  have hgood := hinv.good
  have hqlen := hgood.2.1
  have htakeF : q.take s.F = q := List.take_of_length_le (by wr_omega)
  refine ⟨hqlen, htakeF ▸ hgood.2.2.2.1, hgood.2.2.2.2.1, htl0, hinv.tl_ge,
    by have := hinv.eCnt_le; wr_omega, hinv.eList_len, hinv.orbLo_len, hinv.orbHi_len,
    hinv.slice_bounds, hinv.slice_first, hinv.slice_chain, hinv.slice_last,
    hinv.slice_empty, hinv.edge_in_prev, hinv.edge_nonreal, hinv.slice_is_orb⟩

private lemma bfsForestInv_step {s : MapBfsForestInput}
    {vis' val' q' eList' orbLo' orbHi' vis1 val1 q1 : List ℕ}
    {hd tl' tl eCnt x y : ℕ}
    (hlt : ∀ i < s.F, s.tA.getD i 0 < s.F ∧ s.tB.getD i 0 < s.F ∧ s.tCross.getD i 0 < s.F)
    (hinv_1 : BfsForestInv s vis' val' q' eList' orbLo' orbHi' hd tl' eCnt)
    (hcond : hd < tl') (hx_def : x = q'.getD hd 0)
    (hrx0 : s.real.getD x 0 = 0) (hy_def : y = s.tCross.getD x 0)
    (hy_lt : y < s.F) (heCnt_lt : eCnt < s.F)
    (htl_lt : tl' < tl) (hgood1 : FloodQueueGood s.F vis1 q1 tl)
    (hval1_len : val1.length = s.F) (hq_pref1 : q1.take tl' = q'.take tl')
    (hvis_old : ∀ z < s.F, vis'.getD z 0 ≠ 0 → vis1.getD z 0 = vis'.getD z 0)
    (hnew_iff : ∀ (a : Fin s.F) (hy : y < s.F),
      a.1 ∈ (q1.drop tl').take (tl - tl') ↔ SameOrb s.F s.tA s.tB ⟨y, hy⟩ a)
    (hcl1 : ∀ i < s.F, vis1.getD i 0 ≠ 0 →
      vis1.getD (s.tA.getD i 0) 0 ≠ 0 ∧ vis1.getD (s.tB.getD i 0) 0 ≠ 0) :
    BfsForestInv s vis1 val1 q1
      (eList'.set eCnt x) (orbLo'.set eCnt tl') (orbHi'.set eCnt tl)
      (hd + 1) tl (eCnt + 1) := by
  have hgood := hinv_1.good
  have hqlen := hgood.2.1; have htl_le := hgood.2.2.1
  have htl1_le : tl ≤ s.F := hgood1.2.2.1
  have helen := hinv_1.eList_len; have hlolen := hinv_1.orbLo_len; have hhilen := hinv_1.orbHi_len
  have htl0_le : s.tl0 ≤ tl' := hinv_1.tl_ge
  have hx_in_tl : x ∈ q1.take tl' := by
    rw [hq_pref1]
    have hidx : hd < (q'.take tl').length := by simp [hqlen]; wr_omega
    have hx_el : (q'.take tl')[hd]'hidx = x := by
      rw [List.getElem_take, ← getD_eq_getElem' (by wr_omega), ← hx_def]
    rw [← hx_el]; exact List.getElem_mem hidx
  have hy_vis1 : vis1.getD y 0 ≠ 0 := by
    rw [hgood1.2.2.2.2.2 y hy_lt,
      mem_take_append_split (tl0 := tl') htl_lt.le (by rw [hgood1.2.1]; exact htl1_le)]
    exact Or.inr ((hnew_iff ⟨y, hy_lt⟩ hy_lt).mpr (Relation.EqvGen.refl _))
  refine ⟨by wr_omega, by wr_omega, hgood1, hval1_len, hcl1, ?_, by have := hinv_1.eCnt_le; wr_omega,
    by simp [helen], by simp [hlolen], by simp [hhilen], ?_, ?_, ?_, ?_,
    fun h => by wr_omega, ?_, ?_, ?_, ?_⟩
  · exact (take_eq_of_take_eq htl0_le hq_pref1).trans hinv_1.q_pref
  · intro k hk
    by_cases hke : k = eCnt
    · subst hke
      rw [getD_set_self' (by wr_omega), getD_set_self' (by wr_omega)]
      exact ⟨htl_lt, le_refl _⟩
    · rw [getD_set_ne' hke, getD_set_ne' hke]
      have hbd := hinv_1.slice_bounds k (by wr_omega)
      exact ⟨hbd.1, hbd.2.trans htl_lt.le⟩
  · intro _
    by_cases he0' : eCnt = 0
    · subst he0'; rw [getD_set_self' (by wr_omega)]; exact (hinv_1.slice_empty rfl).symm
    · rw [getD_set_ne' (by wr_omega : 0 ≠ eCnt)]; exact hinv_1.slice_first (by wr_omega)
  · intro k hk
    by_cases hk1 : k + 1 = eCnt
    · rw [hk1, getD_set_self' (by wr_omega), getD_set_ne' (by wr_omega)]
      have := hinv_1.slice_last (by wr_omega)
      have hsub : eCnt - 1 = k := by wr_omega
      rw [hsub] at this; exact this.symm
    · rw [getD_set_ne' hk1, getD_set_ne' (by wr_omega)]
      exact hinv_1.slice_chain k (by wr_omega)
  · intro _; simp only [Nat.add_sub_cancel]; exact getD_set_self' (by wr_omega)
  · intro k hk
    by_cases hke : k = eCnt
    · subst hke; rw [getD_set_self' (by wr_omega), getD_set_self' (by wr_omega)]; exact hx_in_tl
    · rw [getD_set_ne' hke, getD_set_ne' hke]
      have hbd := hinv_1.slice_bounds k (by wr_omega)
      rw [take_eq_of_take_eq (by wr_omega) hq_pref1]
      exact hinv_1.edge_in_prev k (by wr_omega)
  · intro k hk
    by_cases hke : k = eCnt
    · subst hke; rw [getD_set_self' (by wr_omega)]; exact hrx0
    · rw [getD_set_ne' hke]; exact hinv_1.edge_nonreal k (by wr_omega)
  · intro k hk a hya
    by_cases hke : k = eCnt
    · subst hke
      have hxe : (eList'.set k x).getD k 0 = x := getD_set_self' (by wr_omega)
      have hlo_e : (orbLo'.set k tl').getD k 0 = tl' := getD_set_self' (by wr_omega)
      have hhi_e : (orbHi'.set k tl).getD k 0 = tl := getD_set_self' (by wr_omega)
      simp only [hlo_e, hhi_e]
      have hya' : y < s.F := hy_lt
      have heq_f : (⟨s.tCross.getD ((eList'.set k x).getD k 0) 0, hya⟩ : Fin s.F) = ⟨y, hya'⟩ :=
        Fin.ext (by dsimp only; rw [hxe, hy_def])
      rw [heq_f]; exact hnew_iff a hya'
    · have hxe : (eList'.set eCnt x).getD k 0 = eList'.getD k 0 := getD_set_ne' hke
      have hlo_e : (orbLo'.set eCnt tl').getD k 0 = orbLo'.getD k 0 := getD_set_ne' hke
      have hhi_e : (orbHi'.set eCnt tl).getD k 0 = orbHi'.getD k 0 := getD_set_ne' hke
      simp only [hlo_e, hhi_e]
      have hbd := hinv_1.slice_bounds k (by wr_omega)
      rw [drop_take_eq_of_take_eq hbd.1.le hbd.2 hq_pref1]
      have hya' : s.tCross.getD (eList'.getD k 0) 0 < s.F := hxe ▸ hya
      have heq_f : (⟨s.tCross.getD ((eList'.set eCnt x).getD k 0) 0, hya⟩ : Fin s.F) =
          ⟨s.tCross.getD (eList'.getD k 0) 0, hya'⟩ := Fin.ext (by dsimp only; rw [hxe])
      rw [heq_f]; exact hinv_1.slice_is_orb k (by wr_omega) a hya'
  · intro i hi hri
    have hqi : q1.getD i 0 = q'.getD i 0 := by
      have hi_lt : i < tl' := by wr_omega
      have h1 : (q1.take tl')[i]'(by simp [hgood1.2.1]; wr_omega) =
          (q'.take tl')[i]'(by simp [hqlen]; wr_omega) := by simp [hq_pref1]
      simp only [List.getElem_take] at h1
      rw [getD_eq_getElem' (by rw [hgood1.2.1]; wr_omega), getD_eq_getElem' (by wr_omega), h1]
    rw [hqi] at hri ⊢
    by_cases hih : i = hd
    · subst hih; rw [← hx_def, ← hy_def]; exact hy_vis1
    · have hprev := hinv_1.expanded i (by wr_omega) hri
      rw [hvis_old _ (hlt _ (hgood.2.2.2.2.1 i (by wr_omega))).2.2 hprev]
      exact hprev

set_option maxHeartbeats 600000 in
theorem mapBfsForest_meets {w : ℕ} {p : Program} {f floodP : ℕ}
    (hp : p.procs[f]? = some (mapBfsForest floodP))
    (hflood : Meets w p floodP (mapFloodOrbitSpec w)) :
    Meets w p f (mapBfsForestSpec w) := by
  sep_enter s with htA htB htC hreal hval0 he0 hlo0 hhi0 htl0_pos hFfit hw hlt hinv hcl0 hgood0
  have hltAB : ∀ i < s.F, s.tA.getD i 0 < s.F ∧ s.tB.getD i 0 < s.F :=
    fun i hi => ⟨(hlt i hi).1, (hlt i hi).2.1⟩
  sep_step -- hd := 0
  sep_step -- eCnt := 0
  have hinv0 : BfsForestInv s s.vis0 s.val0 s.q0 s.eList0 s.orbLo0 s.orbHi0 0 s.tl0 0 :=
    ⟨Nat.zero_le _, le_refl _, hgood0, hval0, hcl0, rfl, Nat.zero_le _, he0, hlo0, hhi0,
      fun _ hk => by wr_omega, fun h => by wr_omega, fun _ hk => by wr_omega, fun h => by wr_omega,
      fun _ => rfl, fun _ hk => by wr_omega, fun _ hk => by wr_omega, fun _ hk => by wr_omega,
      fun _ hi => by wr_omega⟩
  sep_while (fun (st : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨[s.F, pA, pB, pC, pR, pVis, pVal, pQ, st.2.2.2.2.2.2.2.1, pE, pLo, pHi,
          st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2],
        BfsForestInv s st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1
          st.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.1 st.2.2.2.2.2.2.2.2.1,
        170 * (s.F - st.2.2.2.2.2.2.2.1) + 220 * (s.F - st.2.2.2.2.2.2.1) + 30,
        [Assn.list pA s.tA, Assn.list pB s.tB, Assn.list pC s.tCross, Assn.list pR s.real,
         Assn.list pVis st.1, Assn.list pVal st.2.1, Assn.list pQ st.2.2.1,
         Assn.list pE st.2.2.2.1, Assn.list pLo st.2.2.2.2.1, Assn.list pHi st.2.2.2.2.2.1]⟩ : SInv))
    (fun st => s.F - st.2.2.2.2.2.2.1)
    from (s.vis0, s.val0, s.q0, s.eList0, s.orbLo0, s.orbHi0, 0, s.tl0, 0, 0, 0)
    with ⟨vis', val', q', eList', orbLo', orbHi', hd, tl', eCnt, x_r, y_r⟩
  · have hgood := hinv_1.good
    have hvlen := hgood.1; have hqlen := hgood.2.1; have htl_le := hgood.2.2.1
    have hval_len := hinv_1.val_len; have hcl := hinv_1.closed
    have helen := hinv_1.eList_len; have hlolen := hinv_1.orbLo_len; have hhilen := hinv_1.orbHi_len
    have hhd_lt : hd < s.F := by wr_omega
    have hhd_q : hd < q'.length := by wr_omega
    wr_set x := q'.getD hd 0
    have hx_lt : x < s.F := hgood.2.2.2.2.1 hd hcond
    have hx_el : q'[hd]'hhd_q = x := (getD_eq_getElem' hhd_q).symm
    have hx_real : x < s.real.length := hreal.symm ▸ hx_lt
    have hx_cross : x < s.tCross.length := htC.symm ▸ hx_lt
    sep_step -- x := q[hd]
    rw [hx_el]
    sep_step -- hd := hd + 1
    sep_step -- if real[x] == 0
    · have hrx0 : s.real.getD x 0 = 0 := by rwa [getD_eq_getElem' hx_real]
      wr_set y := s.tCross.getD x 0
      have hy_lt : y < s.F := (hlt x hx_lt).2.2
      have hy_el : s.tCross[x]'hx_cross = y := (getD_eq_getElem' hx_cross).symm
      sep_step with hy_eq -- y := tCross[x]
      rw [hy_el] at hy_eq
      subst hy_eq
      have hy_vis_lt : y < vis'.length := hvlen.symm ▸ hy_lt
      sep_step -- if vis[y] == 0
      · have hy0 : vis'.getD y 0 = 0 := by rwa [getD_eq_getElem' hy_vis_lt]
        have htl_lt_F : tl' < s.F := floodQueue_tl_lt hgood hy_lt hy0
        have heCnt_lt : eCnt < s.F := by have := hinv_1.eCnt_le; wr_omega
        have heCnt_e : eCnt < eList'.length := helen.symm ▸ heCnt_lt
        have heCnt_lo : eCnt < orbLo'.length := hlolen.symm ▸ heCnt_lt
        have heCnt_hi : eCnt < orbHi'.length := hhilen.symm ▸ heCnt_lt
        have hy_fit : y < 2 ^ w := hy_lt.trans hFfit
        sep_step -- eList[eCnt] := x
        sep_step -- orbLo[eCnt] := tl
        sep_step from ⟨s.F, s.tA, s.tB, vis', val', q', y, y, tl'⟩
          with htl_lt hgood1 hval1_len hq_pref1 hvis_old hval_old hval_new hnew_iff hcl1
        have htl1_le : tl ≤ s.F := hgood1.2.2.1
        have htl1_fit : tl < 2 ^ w := lt_of_le_of_lt htl1_le hFfit
        have hinv_next : BfsForestInv s vis'_1 val'_1 q'_1 (eList'.set eCnt x)
            (orbLo'.set eCnt tl') (orbHi'.set eCnt tl) (hd + 1) tl (eCnt + 1) :=
          bfsForestInv_step hlt hinv_1 hcond rfl hrx0 rfl hy_lt heCnt_lt
            htl_lt hgood1 hval1_len hq_pref1 hvis_old hnew_iff hcl1
        have heCnt1_fit : eCnt + 1 < 2 ^ w := lt_of_le_of_lt heCnt_lt hFfit
        have hmeas : s.F - (hd + 1) < s.F - hd := Nat.sub_lt_sub_left hhd_lt (Nat.lt_succ_self hd)
        clear hinv0 hgood0 hcl0 hinv hlt hltAB hinv_1 hgood hcl hgood1 hq_pref1 hvis_old
          hval_old hval_new hnew_iff hcl1 hrx0 hy0 hx_el hy_el hval1_len hval_len
          hvlen hqlen helen hlolen hhilen heCnt_e heCnt_lo hcond_2 hcond_1 hx_real hx_cross hy_vis_lt
        sep_step -- orbHi[eCnt] := tl
        sep_run
      · have hy1 : vis'.getD y 0 ≠ 0 := by rwa [getD_eq_getElem' hy_vis_lt]
        have hinv_next : BfsForestInv s vis' val' q' eList' orbLo' orbHi' (hd + 1) tl' eCnt := by
          refine ⟨by wr_omega, hinv_1.tl_ge, hgood, hval_len, hcl, hinv_1.q_pref, hinv_1.eCnt_le,
            helen, hlolen, hhilen, hinv_1.slice_bounds, hinv_1.slice_first, hinv_1.slice_chain,
            hinv_1.slice_last, hinv_1.slice_empty, hinv_1.edge_in_prev, hinv_1.edge_nonreal,
            hinv_1.slice_is_orb, ?_⟩
          intro i hi hri
          by_cases hih : i = hd
          · subst hih; exact hy1
          · exact hinv_1.expanded i (by wr_omega) hri
        have hmeas : s.F - (hd + 1) < s.F - hd := Nat.sub_lt_sub_left hhd_lt (Nat.lt_succ_self hd)
        clear hinv0 hgood0 hcl0 hinv hlt hltAB hinv_1 hgood hcl hrx0 hy1 hx_el hy_el
          hval_len hvlen hqlen helen hlolen hhilen hcond_2 hcond_1 hx_real hx_cross hy_vis_lt
        sep_run
    · have hrx1 : s.real.getD x 0 ≠ 0 := by rwa [getD_eq_getElem' hx_real]
      have hinv_next : BfsForestInv s vis' val' q' eList' orbLo' orbHi' (hd + 1) tl' eCnt := by
        refine ⟨by wr_omega, hinv_1.tl_ge, hgood, hval_len, hcl, hinv_1.q_pref, hinv_1.eCnt_le,
          helen, hlolen, hhilen, hinv_1.slice_bounds, hinv_1.slice_first, hinv_1.slice_chain,
          hinv_1.slice_last, hinv_1.slice_empty, hinv_1.edge_in_prev, hinv_1.edge_nonreal,
          hinv_1.slice_is_orb, ?_⟩
        intro i hi hri
        by_cases hih : i = hd
        · subst hih; exact absurd hri hrx1
        · exact hinv_1.expanded i (by wr_omega) hri
      have hmeas : s.F - (hd + 1) < s.F - hd := Nat.sub_lt_sub_left hhd_lt (Nat.lt_succ_self hd)
      clear hinv0 hgood0 hcl0 hinv hlt hltAB hinv_1 hgood hcl hrx1 hx_el
        hval_len hvlen hqlen helen hlolen hhilen hcond_1 hx_real hx_cross
      sep_run
  · have hhd_eq : hd = tl' := by have := hinv_1.hd_le; wr_omega
    subst hhd_eq
    have htl_le := hinv_1.good.2.2.1
    have hinv_ex : ∃ tl_w, BfsForestInv s vis' val' q' eList' orbLo' orbHi' tl_w tl_w eCnt :=
      ⟨hd, hinv_1⟩
    have hstep_closed : ∀ i < s.F, vis'.getD i 0 ≠ 0 → s.real.getD i 0 = 0 →
        vis'.getD (s.tCross.getD i 0) 0 ≠ 0 := by
      intro i hi hvi hri
      have hm := (hinv_1.good.2.2.2.2.2 i hi).mp hvi
      obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hm
      simp only [List.length_take, hinv_1.good.2.1] at hj
      have hj' : j < hd := by wr_omega
      rw [List.getElem_take, ← getD_eq_getElem' (by rw [hinv_1.good.2.1]; have := hinv_1.good.2.2.1; wr_omega)] at heq
      rw [← heq] at hri ⊢
      exact hinv_1.expanded j hj' hri
    sep_run

/-! ## 4. `mapApplyStep` and `mapApplyForest` -/

/-- One edge-reduction + orbit-value update step of `mapApplyForest`. -/
wram_def mapApplyStep (spliceP fillSliceP : ℕ) (t0, t1, t2, dead, val, q, x, lo, hi, mode) {
  rv := mem[val + x]
  tmp := spliceP(t0, t1, t2, dead, mode, x)
  tmp := fillSliceP(val, q, lo, hi, rv)
  return 0
}

/-- Input bundle for `mapApplyStep`. -/
structure MapApplyStepInput where
  F : ℕ
  t0 : List ℕ
  t1 : List ℕ
  t2 : List ℕ
  real : List ℕ
  dead : List ℕ
  val : List ℕ
  q : List ℕ
  x : ℕ
  lo : ℕ
  hi : ℕ
  mode : ℕ
  M : BaseMap
  mx : Fin M.F

/-- Specification for `mapApplyStep`. -/
def mapApplyStepSpec (w : ℕ) : Spec MapApplyStepInput where
  pre := fun s args => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pd : ℕ) (pV : ℕ) (pQ : ℕ),
    ⌜args = [p0, p1, p2, pd, pV, pQ, s.x, s.lo, s.hi, s.mode] ∧
      s.M.IsClosed ∧ s.val.length = s.F ∧ s.q.length = s.F ∧
      s.lo ≤ s.hi ∧ s.hi ≤ s.F ∧ s.x < s.F ∧
      (∀ p, s.lo ≤ p → p < s.hi → s.q.getD p 0 < s.F) ∧
      (∃ lg : LiveGeom s.F s.t0 s.t1 s.t2 s.real s.dead s.M, s.x = (lg.equiv s.mx).1.1) ∧
      (∀ i < s.F, s.t0.getD i 0 < s.F ∧ s.t1.getD i 0 < s.F ∧ s.t2.getD i 0 < s.F) ∧
      s.F < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list p0 s.t0 * Assn.list p1 s.t1 * Assn.list p2 s.t2 * Assn.list pd s.dead *
    Assn.list pV s.val * Assn.list pQ s.q
  post := fun s args r => ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pd : ℕ) (pV : ℕ) (pQ : ℕ),
    ⌜args = [p0, p1, p2, pd, pV, pQ, s.x, s.lo, s.hi, s.mode] ∧ r = 0⌝ *
    Assn.list p0 s.t0 * Assn.list p1 (spliceT1 s.t0 s.t1 s.t2 s.dead s.mode s.x) *
    Assn.list p2 s.t2 * Assn.list pd (markEdgeDead s.t0 s.t2 s.dead s.x) *
    Assn.list pV (fillSlice s.val s.q s.lo s.hi (s.val.getD s.x 0)) * Assn.list pQ s.q

theorem mapApplyStep_meets {w : ℕ} {p : Program} {f spliceP fillSliceP : ℕ}
    (hp : p.procs[f]? = some (mapApplyStep spliceP fillSliceP))
    (hsplice : Meets w p spliceP ((mapSpliceEdgeSpec w).withCost fun _ _ => 580))
    (hfill : Meets w p fillSliceP ((mapFillSliceSpec w).withCost fun x _ => 35 * (x.2.2.2.1 - x.2.2.1) + 20)) :
    Meets w p f ((mapApplyStepSpec w).withCost fun s _ => 35 * (s.hi - s.lo) + 640) := by
  sep_enter s with hcl hval_len hq_len hlo hhi hx hqlt hlg hlt hFfit hw
  sep_step -- rv := val[x]
  have hrv_eq : s.val[s.x]'(by wr_omega) = s.val.getD s.x 0 := (getD_eq_getElem' (by wr_omega)).symm
  sep_step from ⟨s.F, s.t0, s.t1, s.t2, s.real, s.dead, s.M, s.mode, s.mx⟩
  sep_step from (s.val, s.q, s.lo, s.hi, s.val[s.x]'(by wr_omega))
  · rw [hrv_eq]
    sep_run
  · intro i hi1 hi2; rw [hval_len]; exact hqlt i hi1 hi2

/-- Apply `mapApplyStep` along the `eCnt` forest edges while `4 < alive`, returning `alive`. -/
wram_def mapApplyForest (stepP : ℕ) (F, t0, t1, t2, dead, val, q, eList, orbLo, orbHi, eCnt, mode) {
  alive := F
  k := 0
  while k < eCnt {
    if 4 < alive {
      x := mem[eList + k]
      lo := mem[orbLo + k]
      hi := mem[orbHi + k]
      tmp := stepP(t0, t1, t2, dead, val, q, x, lo, hi, mode)
      alive := alive - 4
    }
    k := k + 1
  }
  return alive
}

/-- Input bundle for `mapApplyForest`. -/
structure MapApplyForestInput where
  F : ℕ
  t0 : List ℕ
  t1 : List ℕ
  t2 : List ℕ
  real : List ℕ
  dead : List ℕ
  val : List ℕ
  q : List ℕ
  eList : List ℕ
  orbLo : List ℕ
  orbHi : List ℕ
  eCnt : ℕ
  mode : ℕ

/-- Specification for `mapApplyForest`: given that every active step `k < eCnt` with `4 < ak` has a
closed `BaseMap` with `LiveGeom` at edge `eList[k]` and disjoint ordered slices `[orbLo[k], orbHi[k])`,
runs in `O(F + 1)` time and updates `(t1, dead, val)` to `applyForestState ... eCnt`. -/
def mapApplyForestSpec (w : ℕ) : Spec MapApplyForestInput where
  pre := fun s args =>
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pd : ℕ) (pV : ℕ) (pQ : ℕ) (pE : ℕ) (pLo : ℕ) (pHi : ℕ),
    ⌜args = [s.F, p0, p1, p2, pd, pV, pQ, pE, pLo, pHi, s.eCnt, s.mode] ∧
      s.t0.length = s.F ∧ s.t1.length = s.F ∧ s.t2.length = s.F ∧ s.dead.length = s.F ∧
      s.val.length = s.F ∧ s.q.length = s.F ∧
      s.eList.length = s.F ∧ s.orbLo.length = s.F ∧ s.orbHi.length = s.F ∧
      s.eCnt ≤ s.F ∧ s.F < 2 ^ w ∧ 4 < 2 ^ w ∧
      (∀ i < s.F, s.q.getD i 0 < s.F) ∧
      (∀ i < s.F, s.t0.getD i 0 < s.F ∧ s.t2.getD i 0 < s.F) ∧
      (∀ k < s.eCnt, s.orbLo.getD k 0 < s.orbHi.getD k 0 ∧ s.orbHi.getD k 0 ≤ s.F) ∧
      (∀ k, k + 1 < s.eCnt → s.orbHi.getD k 0 ≤ s.orbLo.getD (k + 1) 0) ∧
      (∀ k < s.eCnt,
        let st := applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F k
        4 < st.2.2.2 →
          s.eList.getD k 0 < s.F ∧ st.2.2.1.length = s.F ∧
          (∀ i < s.F, st.1.getD i 0 < s.F) ∧
          ∃ (Mk : BaseMap) (xk : Fin Mk.F) (lg : LiveGeom s.F s.t0 st.1 s.t2 s.real st.2.1 Mk),
            Mk.IsClosed ∧ s.eList.getD k 0 = (lg.equiv xk).1.1)⌝ *
    Assn.list p0 s.t0 * Assn.list p1 s.t1 * Assn.list p2 s.t2 * Assn.list pd s.dead *
    Assn.list pV s.val * Assn.list pQ s.q * Assn.list pE s.eList *
    Assn.list pLo s.orbLo * Assn.list pHi s.orbHi
  post := fun s args alive =>
    ⨆ (p0 : ℕ) (p1 : ℕ) (p2 : ℕ) (pd : ℕ) (pV : ℕ) (pQ : ℕ) (pE : ℕ) (pLo : ℕ) (pHi : ℕ),
    let st := applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F s.eCnt
    ⌜args = [s.F, p0, p1, p2, pd, pV, pQ, pE, pLo, pHi, s.eCnt, s.mode] ∧ alive = st.2.2.2⌝ *
    Assn.list p0 s.t0 * Assn.list p1 st.1 * Assn.list p2 s.t2 * Assn.list pd st.2.1 *
    Assn.list pV st.2.2.1 * Assn.list pQ s.q * Assn.list pE s.eList *
    Assn.list pLo s.orbLo * Assn.list pHi s.orbHi

private def slicePos (orbLo : List ℕ) (F eCnt k : ℕ) : ℕ :=
  if k < eCnt then orbLo.getD k 0 else F

set_option maxHeartbeats 600000 in
theorem mapApplyForest_meets {w : ℕ} {p : Program} {f stepP : ℕ}
    (hp : p.procs[f]? = some (mapApplyForest stepP))
    (hstep : Meets w p stepP ((mapApplyStepSpec w).withCost fun s _ => 35 * (s.hi - s.lo) + 640)) :
    Meets w p f ((mapApplyForestSpec w).withCost fun s _ => 780 * s.F + 80) := by
  sep_enter s with ht0 ht1 ht2 hdead hval hq he hlo hhi heCnt hFfit hw hqlt hlt02 hbd hchain hok
  sep_step -- alive := F
  sep_step -- k := 0
  have hpos0 : slicePos s.orbLo s.F s.eCnt 0 ≤ s.F := by
    unfold slicePos; split_ifs with h
    · have := hbd 0 h; wr_omega
    · exact le_refl _
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let fs := applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F st.1
      (⟨[s.F, p0, p1, p2, pd, pV, pQ, pE, pLo, pHi, s.eCnt, s.mode, fs.2.2.2, st.1,
          st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
        st.1 ≤ s.eCnt,
        35 * (s.F - slicePos s.orbLo s.F s.eCnt st.1) + 720 * (s.eCnt - st.1) + 30,
        [Assn.list p0 s.t0, Assn.list p1 fs.1, Assn.list p2 s.t2, Assn.list pd fs.2.1,
         Assn.list pV fs.2.2.1, Assn.list pQ s.q, Assn.list pE s.eList,
         Assn.list pLo s.orbLo, Assn.list pHi s.orbHi]⟩ : SInv))
    (fun st => s.eCnt - st.1)
    from (0, 0, 0, 0, 0)
    with ⟨k, x_r, lo_r, hi_r, tmp_r⟩
  · rcases hfs : applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F k
      with ⟨t1k, dk, vk, ak⟩
    dsimp only
    sep_step -- if 4 < alive
    · have hal : 4 < ak := hcond_1
      have hok_k := hok k hcond
      rw [hfs] at hok_k
      obtain ⟨hx_lt, hvk_len, ht1k_lt, Mk, xk, lg, hMk_cl, hxk_eq⟩ := hok_k hal
      have hbd_k := hbd k hcond
      have hpos_k : slicePos s.orbLo s.F s.eCnt k = s.orbLo.getD k 0 := by simp [slicePos, hcond]
      have hpos_s : s.orbHi.getD k 0 ≤ slicePos s.orbLo s.F s.eCnt (k + 1) := by
        unfold slicePos; split_ifs with h
        · exact hchain k h
        · exact hbd_k.2
      have hpos_le : slicePos s.orbLo s.F s.eCnt (k + 1) ≤ s.F := by
        unfold slicePos; split_ifs with h
        · have := hbd (k + 1) h; wr_omega
        · exact le_refl _
      have hk_e : k < s.eList.length := by wr_omega
      have hk_lo : k < s.orbLo.length := by wr_omega
      have hk_hi : k < s.orbHi.length := by wr_omega
      have hx_el : s.eList[k]'hk_e = s.eList.getD k 0 := (getD_eq_getElem' hk_e).symm
      have hlo_el : s.orbLo[k]'hk_lo = s.orbLo.getD k 0 := (getD_eq_getElem' hk_lo).symm
      have hhi_el : s.orbHi[k]'hk_hi = s.orbHi.getD k 0 := (getD_eq_getElem' hk_hi).symm
      sep_step -- seq_assoc 1
      sep_step -- x := eList[k]
      sep_step -- seq_assoc 2
      sep_step -- lo := orbLo[k]
      sep_step -- seq_assoc 3
      sep_step -- hi := orbHi[k]
      sep_step -- seq_assoc 4 / ready for call
      sep_step from ⟨s.F, s.t0, t1k, s.t2, s.real, dk, vk, s.q,
          s.eList.getD k 0, s.orbLo.getD k 0, s.orbHi.getD k 0, s.mode, Mk, xk⟩
      · have hsucc := applyForestState_succ_pos hfs hal
        have hs1 : spliceT1 s.t0 t1k s.t2 dk s.mode (s.eList.getD k 0) =
            (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).1 := by
          rw [hsucc]
        have hs2 : markEdgeDead s.t0 s.t2 dk (s.eList.getD k 0) =
            (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).2.1 := by
          rw [hsucc]
        have hs3 : fillSlice vk s.q (s.orbLo.getD k 0) (s.orbHi.getD k 0) (vk.getD (s.eList.getD k 0) 0) =
            (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).2.2.1 := by
          rw [hsucc]
        have hs4 : ak - 4 =
            (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).2.2.2 := by
          rw [hsucc]
        rw [hs1, hs2, hs3]
        sep_run
      · intro p _ hp2; exact hqlt p (by wr_omega)
      · exact ⟨lg, hxk_eq⟩
      · intro i hi; exact ⟨(hlt02 i hi).1, ht1k_lt i hi, (hlt02 i hi).2⟩
    · have hnal : ¬ 4 < ak := by wr_omega
      have hsucc := applyForestState_succ_neg hfs hnal
      have hs1 : t1k =
          (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).1 := by
        rw [hsucc]
      have hs2 : dk =
          (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).2.1 := by
        rw [hsucc]
      have hs3 : vk =
          (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).2.2.1 := by
        rw [hsucc]
      have hs4 : ak =
          (applyForestState s.t0 s.t1 s.t2 s.dead s.val s.q s.eList s.orbLo s.orbHi s.mode s.F (k + 1)).2.2.2 := by
        rw [hsucc]
      have hpos_le : slicePos s.orbLo s.F s.eCnt k ≤ slicePos s.orbLo s.F s.eCnt (k + 1) := by
        unfold slicePos; simp only [hcond, ↓reduceIte]
        split_ifs with h1
        · have := hbd k hcond; have := hchain k h1; wr_omega
        · have := hbd k hcond; wr_omega
      have hpos_F : slicePos s.orbLo s.F s.eCnt (k + 1) ≤ s.F := by
        unfold slicePos; split_ifs with h
        · have := hbd (k + 1) h; wr_omega
        · exact le_refl _
      rw [hs1, hs2, hs3]
      sep_run
  · have hk_eq : k = s.eCnt := by wr_omega
    subst hk_eq
    have hpos_end : slicePos s.orbLo s.F s.eCnt s.eCnt = s.F := by simp [slicePos]
    sep_run

/-! ## 5. `mapRemapFaces` -/

/-- Build `survFace[faceId[z]] := newIdx[z]` over living flags `z < F`, then remap each
`vFaces[i] := survFace[faceId[vFaces[i]]]`. -/
wram_def mapRemapFaces (F, b, dead, newIdx, faceId, survFace, vFaces) {
  fid := 0
  for z in 0 .. F {
    if mem[dead + z] == 0 {
      fid := mem[faceId + z]
      mem[survFace + fid] := mem[newIdx + z]
      fid := 0
    }
  }
  f := 0
  for i in 0 .. b {
    f := mem[vFaces + i]
    fid := mem[faceId + f]
    mem[vFaces + i] := mem[survFace + fid]
    f := 0
    fid := 0
  }
  return 0
}

/-- Pure prefix build of `survFace` in Loop 1 of `mapRemapFaces`. -/
def buildSurvFace (dead newIdx faceId surv0 : List ℕ) : ℕ → List ℕ
  | 0 => surv0
  | k + 1 =>
    let prev := buildSurvFace dead newIdx faceId surv0 k
    if dead.getD k 0 = 0 then prev.set (faceId.getD k 0) (newIdx.getD k 0) else prev

lemma buildSurvFace_length (dead newIdx faceId surv0 : List ℕ) (k : ℕ) :
    (buildSurvFace dead newIdx faceId surv0 k).length = surv0.length := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp [buildSurvFace]; split_ifs <;> simp [ih]

lemma buildSurvFace_spec {F : ℕ} {dead newIdx faceId surv0 : List ℕ} (hsurv : surv0.length = F)
    {k c : ℕ} (hc : c < F) (hex : ∃ z < k, dead.getD z 0 = 0 ∧ faceId.getD z 0 = c) :
    ∃ z < k, dead.getD z 0 = 0 ∧ faceId.getD z 0 = c ∧
      (buildSurvFace dead newIdx faceId surv0 k).getD c 0 = newIdx.getD z 0 := by
  induction k with
  | zero => obtain ⟨z, hz, _⟩ := hex; wr_omega
  | succ k ih =>
    dsimp only [buildSurvFace]
    by_cases hcur : dead.getD k 0 = 0 ∧ faceId.getD k 0 = c
    · simp only [hcur.1, ↓reduceIte, hcur.2]
      refine ⟨k, Nat.lt_succ_self k, hcur.1, hcur.2, ?_⟩
      exact getD_set_self' (by rw [buildSurvFace_length, hsurv]; exact hc)
    · have hex_prev : ∃ z < k, dead.getD z 0 = 0 ∧ faceId.getD z 0 = c := by
        obtain ⟨z, hz, hdz, hfz⟩ := hex
        by_cases hzk : z = k
        · subst hzk; exact absurd ⟨hdz, hfz⟩ hcur
        · exact ⟨z, by wr_omega, hdz, hfz⟩
      obtain ⟨z, hz, hdz, hfz, hget⟩ := ih hex_prev
      refine ⟨z, by wr_omega, hdz, hfz, ?_⟩
      split_ifs with hd
      · have hne : c ≠ faceId.getD k 0 := fun h => hcur ⟨hd, h.symm⟩
        rw [getD_set_ne' hne]; exact hget
      · exact hget

/-- Input bundle for `mapRemapFaces`. -/
structure MapRemapFacesInput where
  F : ℕ
  dead : List ℕ
  newIdx : List ℕ
  faceId : List ℕ
  surv0 : List ℕ
  vFaces0 : List ℕ

/-- Specification for `mapRemapFaces`. -/
def mapRemapFacesSpec (w : ℕ) : Spec MapRemapFacesInput where
  pre := fun s args => ⨆ (pD : ℕ) (pIdx : ℕ) (pFid : ℕ) (pSurv : ℕ) (pVF : ℕ),
    ⌜args = [s.F, s.vFaces0.length, pD, pIdx, pFid, pSurv, pVF] ∧
      s.dead.length = s.F ∧ s.newIdx.length = s.F ∧ s.faceId.length = s.F ∧ s.surv0.length = s.F ∧
      (∀ z < s.F, s.faceId.getD z 0 < s.F) ∧
      (∀ i < s.vFaces0.length, s.vFaces0.getD i 0 < s.F) ∧
      (∀ i < s.vFaces0.length,
        ∃ z < s.F, s.dead.getD z 0 = 0 ∧ s.faceId.getD z 0 = s.faceId.getD (s.vFaces0.getD i 0) 0) ∧
      1 < 2 ^ w⌝ *
    Assn.list pD s.dead * Assn.list pIdx s.newIdx * Assn.list pFid s.faceId *
    Assn.list pSurv s.surv0 * Assn.list pVF s.vFaces0
  post := fun s args r => ⨆ (pD : ℕ) (pIdx : ℕ) (pFid : ℕ) (pSurv : ℕ) (pVF : ℕ)
      (surv' : List ℕ) (vFaces' : List ℕ),
    ⌜args = [s.F, s.vFaces0.length, pD, pIdx, pFid, pSurv, pVF] ∧ r = 0 ∧
      surv'.length = s.F ∧ vFaces'.length = s.vFaces0.length ∧
      (∀ i < s.vFaces0.length,
        ∃ z < s.F, s.dead.getD z 0 = 0 ∧
          s.faceId.getD z 0 = s.faceId.getD (s.vFaces0.getD i 0) 0 ∧
          vFaces'.getD i 0 = s.newIdx.getD z 0)⌝ *
    Assn.list pD s.dead * Assn.list pIdx s.newIdx * Assn.list pFid s.faceId *
    Assn.list pSurv surv' * Assn.list pVF vFaces'

theorem mapRemapFaces_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some mapRemapFaces) :
    Meets w p f ((mapRemapFacesSpec w).withCost fun s _ => 50 * s.F + 50 * s.vFaces0.length + 50) := by
  sep_enter s with hd hidx hfid hsurv hfid_lt hvlt hsurv_ex hw
  wr_set b := s.vFaces0.length
  sep_step -- fid := 0
  sep_for fun z =>
      ⟨[s.F, b, pD, pIdx, pFid, pSurv, pVF, 0, z, 0, 0], z ≤ s.F,
       38 * (s.F - z) + 50 * b + 35,
       [Assn.list pD s.dead, Assn.list pIdx s.newIdx, Assn.list pFid s.faceId,
        Assn.list pSurv (buildSurvFace s.dead s.newIdx s.faceId s.surv0 z),
        Assn.list pVF s.vFaces0]⟩
  · have hslen := buildSurvFace_length s.dead s.newIdx s.faceId s.surv0 z
    sep_step -- if dead[z] == 0
    · have hdz : s.dead.getD z 0 = 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      have hfz_lt : s.faceId[z]'(by wr_omega) < (buildSurvFace s.dead s.newIdx s.faceId s.surv0 z).length := by
        rw [hslen, hsurv, ← getD_eq_getElem' (by wr_omega)]; exact hfid_lt z hhi
      sep_step with hfid_eq -- fid := faceId[z]
      subst hfid_eq
      sep_run
      dsimp only [buildSurvFace]
      simp only [hdz, ↓reduceIte]
      rw [getD_eq_getElem' (by wr_omega), getD_eq_getElem' (by wr_omega)]
    · have hdz : s.dead.getD z 0 ≠ 0 := by rwa [getD_eq_getElem' (by wr_omega)]
      sep_run
      dsimp only [buildSurvFace]; simp only [hdz, ↓reduceIte]
  · wr_set surv' := buildSurvFace s.dead s.newIdx s.faceId s.surv0 s.F
    have hsurv'_len : surv'.length = s.F := by rw [buildSurvFace_length, hsurv]
    let vFaces' : List ℕ := List.ofFn fun i : Fin b =>
      surv'.getD (s.faceId.getD (s.vFaces0.getD i.1 0) 0) 0
    have hvf'_len : vFaces'.length = b := by simp [vFaces']
    let mix := fun i => vFaces'.take i ++ s.vFaces0.drop i
    have hmix0 : mix 0 = s.vFaces0 := by simp [mix]
    sep_apply (congrArg (Assn.list pVF) hmix0).symm
    sep_step -- f := 0
    sep_for fun i =>
        ⟨[s.F, b, pD, pIdx, pFid, pSurv, pVF, 0, s.F, 0, i], i ≤ b,
         38 * (b - i) + 10,
         [Assn.list pD s.dead, Assn.list pIdx s.newIdx, Assn.list pFid s.faceId,
          Assn.list pSurv surv', Assn.list pVF (mix i)]⟩
    · have hmix_len : (mix i).length = b := by
        simp only [mix, List.length_append, List.length_take, List.length_drop, hvf'_len]
        rw [Nat.min_eq_left hinv_1]; exact Nat.add_sub_of_le hinv_1
      have hmix_i : (mix i)[i]'(by wr_omega) = s.vFaces0.getD i 0 := by
        simp only [mix]
        rw [List.getElem_append_right (by simp [hvf'_len])]
        simp only [List.length_take, hvf'_len, Nat.min_eq_left hinv_1, Nat.sub_self, List.getElem_drop,
          Nat.add_zero]
        exact (getD_eq_getElem' hhi).symm
      have hf_lt : (mix i)[i]'(by wr_omega) < s.faceId.length := by rw [hmix_i, hfid]; exact hvlt i hhi
      sep_step with hf_1
      rw [hmix_i] at hf_1
      subst hf_1
      have hfid_f_lt : s.faceId[s.vFaces0.getD i 0]'(by rw [hfid]; exact hvlt i hhi) < surv'.length := by
        rw [hsurv'_len, ← getD_eq_getElem' (by rw [hfid]; exact hvlt i hhi)]; exact hfid_lt _ (hvlt i hhi)
      sep_step with hfid_1
      have hfid_eq : s.faceId[s.vFaces0.getD i 0]'(by rw [hfid]; exact hvlt i hhi) =
          s.faceId.getD (s.vFaces0.getD i 0) 0 := (getD_eq_getElem' _).symm
      rw [hfid_eq] at hfid_1
      subst hfid_1
      sep_run
      simp only [mix]
      apply set_take_append_drop (by wr_omega) (by wr_omega)
      dsimp only [vFaces']
      rw [List.getElem_ofFn, ← getD_eq_getElem' (by wr_omega)]
    · have hmix_end : mix b = vFaces' := by
        simp [mix, List.take_of_length_le hvf'_len.le, List.drop_of_length_le (le_refl b)]
      rw [hmix_end]
      have hrem : ∀ i < b, ∃ z < s.F, s.dead.getD z 0 = 0 ∧
          s.faceId.getD z 0 = s.faceId.getD (s.vFaces0.getD i 0) 0 ∧
          vFaces'.getD i 0 = s.newIdx.getD z 0 := by
        intro i hi
        have hfc_lt : s.faceId.getD (s.vFaces0.getD i 0) 0 < s.F := hfid_lt _ (hvlt i hi)
        obtain ⟨z, hz, hdz, hfz, hget⟩ := buildSurvFace_spec hsurv hfc_lt (hsurv_ex i hi)
        refine ⟨z, hz, hdz, hfz, ?_⟩
        rw [getD_ofFn _ hi]; exact hget
      sep_run

end MinorDecomp
