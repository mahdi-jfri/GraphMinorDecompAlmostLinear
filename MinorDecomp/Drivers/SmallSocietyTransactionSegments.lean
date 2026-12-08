module

public import MinorDecomp.Drivers.SmallSocietyCrooked
public import MinorDecomp.Drivers.SmallSocietySegments
public import MinorDecomp.Drivers.SmallSocietyDepthSearch
public import MinorDecomp.Drivers.SmallSocietyBounds
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Testing endpoint separation for a segment pair

Visit the two endpoints of every path. A pair of segments works only
when it is disjoint and puts each pair of endpoints on opposite sides.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Check every pair of endpoints against the two segment witnesses. -/
wram_def checkedEveryOpposite (opposite : ℕ) (a, n, startA, lenA, startB, lenB, e, k) {
  for i in 0 .. k {
    u := mem[e + (i + i)]
    v := mem[e + (i + i + 1)]
    ok := opposite(a, n, startA, lenA, startB, lenB, u, v)
    if ok == 0 { return 0 }
  }
  return 1
}

/-- The condition on the two ends of a path in the transaction definition. -/
def OppositePathEnds (A B : Set ℕ) (P : Path) : Prop :=
  (P.first ∈ A ∧ P.last ∈ B) ∨ (P.first ∈ B ∧ P.last ∈ A)

/-- The test owns the society vertex list and the paired end list and changes neither. -/
def checkedEveryOppositeSpec (w : ℕ) : Spec (List ℕ × Transaction × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (Ω, T, startA, lenA, startB, lenB) args => ⨆ (a : ℕ) (e : ℕ),
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB, e, T.paths.length] ∧
      a + Ω.length < 2 ^ w ∧ e + T.ends.length < 2 ^ w ∧
      startA + lenA < 2 ^ w ∧ startB + lenB < 2 ^ w ∧
      lenA ≤ Ω.length ∧ lenB ≤ Ω.length ∧ 1 < 2 ^ w⌝ *
    Assn.list a Ω * Assn.list e T.ends * $ (((90 * lenA + 90 * lenB + 300) * T.paths.length + 40 : ℕ) : ℤ)
  post := fun (Ω, T, startA, lenA, startB, lenB) args r => ⨆ (a : ℕ) (e : ℕ),
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB, e, T.paths.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∀ P ∈ T.paths, OppositePathEnds (segmentSites Ω startA lenA) (segmentSites Ω startB lenB) P)⌝ *
    Assn.list a Ω * Assn.list e T.ends

/-- The loop decides the endpoint clause for the fixed segments. -/
theorem checkedEveryOpposite_meets {w : ℕ} {p : Program} {f opposite : ℕ}
    (hp : p.procs[f]? = some (checkedEveryOpposite opposite))
    (hOpp : Meets w p opposite (checkedOppositeSegmentsSpec w)) :
    Meets w p f (checkedEveryOppositeSpec w) := by
  sep_enter ⟨Ω, T, startA, lenA, startB, lenB⟩ with ha he hfa hfb hla hlb hw
  let A := segmentSites Ω startA lenA
  let B := segmentSites Ω startB lenB
  have hLen := pathEnds_length T.paths
  change T.ends.length = 2 * T.paths.length at hLen
  sep_for (fun i (r : ℕ × ℕ × ℕ) =>
    ⟨[a, Ω.length, startA, lenA, startB, lenB, e, T.paths.length, i, r.1, r.2.1, r.2.2],
      i ≤ T.paths.length ∧ (∀ j < i, ∀ hj : j < T.paths.length, OppositePathEnds A B T.paths[j]),
      (90 * lenA + 90 * lenB + 270) * (T.paths.length - i) + 5,
      [Assn.list a Ω, Assn.list e T.ends]⟩) with ⟨oldU, oldV, oldOk⟩
  · have hu : T.ends[i + i]'(by wr_omega) = T.paths[i].first := pathEnds_get_first T.paths hhi
    have hv : T.ends[i + i + 1]'(by wr_omega) = T.paths[i].last := pathEnds_get_last T.paths hhi
    sep_step
    sep_step
    sep_step from (Ω, startA, lenA, startB, lenB, T.paths[i].first, T.paths[i].last)
    have htest : ok = 1 ↔ OppositePathEnds A B T.paths[i] := by assumption
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (T.paths.length : ℤ) - i := by wr_omega
        have hm := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 90 * lenA + 90 * lenB + 270 by positivity)
        push_cast
        wr_linarith only [hm]
      exact ⟨fun he => by wr_omega, fun hall => by
        have := htest.mpr (hall _ (List.getElem_mem hhi))
        wr_omega⟩
    · sep_run
      intro j hj hj'
      rcases Nat.lt_or_eq_of_le (show j ≤ i by wr_omega) with hlt | rfl
      · exact hinv_1 j hlt hj'
      · exact htest.mp (by wr_omega)
  · sep_run
    refine ⟨fun _ P hP => ?_, fun _ => rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hP
    exact hinv_1 j (by wr_omega) hj

/-- A fixed pair works when the segments are disjoint and separate each path's ends. -/
def SegmentPairWorks (Ω : List ℕ) (T : Transaction) (startA lenA startB lenB : ℕ) : Prop :=
  let A := segmentSites Ω startA lenA
  let B := segmentSites Ω startB lenB
  Disjoint A B ∧ ∀ P ∈ T.paths, OppositePathEnds A B P

/-- First test disjointness, then test the endpoint pairs. -/
wram_def checkedSegmentPair (disjoint opposite : ℕ)
    (a, n, startA, lenA, startB, lenB, e, k) {
  apart := disjoint(a, n, startA, lenA, startB, lenB)
  if apart == 0 { return 0 }
  result := opposite(a, n, startA, lenA, startB, lenB, e, k)
  return result
}

/-- The cost is bounded by the full society vertex count for each segment. -/
def segmentPairCost (ns paths : ℕ) : ℕ :=
  (45 * ns + 130) * ns + (180 * ns + 300) * paths + 150

/-- This test decides `SegmentPairWorks` for candidates within the society vertex count. -/
def checkedSegmentPairSpec (w : ℕ) : Spec (List ℕ × Transaction × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (Ω, T, startA, lenA, startB, lenB) args => ⨆ (a : ℕ) (e : ℕ),
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB, e, T.paths.length] ∧
      a + Ω.length < 2 ^ w ∧ e + T.ends.length < 2 ^ w ∧
      startA + lenA < 2 ^ w ∧ startB + lenB < 2 ^ w ∧
      lenA ≤ Ω.length ∧ lenB ≤ Ω.length ∧ 1 < 2 ^ w⌝ *
    Assn.list a Ω * Assn.list e T.ends * $ (segmentPairCost Ω.length T.paths.length : ℤ)
  post := fun (Ω, T, startA, lenA, startB, lenB) args r => ⨆ (a : ℕ) (e : ℕ),
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB, e, T.paths.length] ∧ r ≤ 1 ∧
      (r = 1 ↔ SegmentPairWorks Ω T startA lenA startB lenB)⌝ * Assn.list a Ω * Assn.list e T.ends

/-- Each subtest decides one conjunct of the segment pair condition. -/
theorem checkedSegmentPair_meets {w : ℕ} {p : Program} {f disjoint opposite : ℕ}
    (hp : p.procs[f]? = some (checkedSegmentPair disjoint opposite))
    (hDisjoint : Meets w p disjoint (checkedSegmentsDisjointSpec w))
    (hOpp : Meets w p opposite (checkedEveryOppositeSpec w)) :
    Meets w p f (checkedSegmentPairSpec w) := by
  sep_enter ⟨Ω, T, startA, lenA, startB, lenB⟩ with ha he hfa hfb hla hlb hw
  have h1 : (45 * lenB + 130) * lenA ≤ (45 * Ω.length + 130) * Ω.length :=
    Nat.mul_le_mul (by wr_omega) hla
  have h2 : (90 * lenA + 90 * lenB + 300) * T.paths.length ≤
      (180 * Ω.length + 300) * T.paths.length :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have h1z : (45 * (lenB : ℤ) + 130) * lenA ≤ (45 * (Ω.length : ℤ) + 130) * Ω.length := by
    exact_mod_cast h1
  have h2z : (90 * (lenA : ℤ) + 90 * lenB + 300) * T.paths.length ≤
      (180 * (Ω.length : ℤ) + 300) * T.paths.length := by exact_mod_cast h2
  simp only [segmentPairCost]
  sep_step from (Ω, startA, lenA, startB, lenB) with hbit hApart
  sep_step
  · sep_run
    exact ⟨fun he => by wr_omega, fun hg => by have := hApart.mpr hg.1; wr_omega⟩
  · sep_step
    sep_step from (Ω, T, startA, lenA, startB, lenB) with hbit' hEnds
    sep_run
    rw [SegmentPairWorks, hEnds]
    exact ⟨fun h => ⟨hApart.mp (by wr_omega), h⟩, And.right⟩

/-- The society vertex and end arrays, with their runtime addresses. -/
abbrev SegmentWitnessInput := List ℕ × Transaction × ℕ × ℕ

/-- The context for enumerating witnesses consists of the society vertex and endpoint arrays. -/
def segmentWitnessFrame (w : ℕ) (x : SegmentWitnessInput) (ctx : ℕ) : Assn :=
  let (Ω, T, a, e) := x
  ⌜ctx + 4 < 2 ^ w ∧ a + Ω.length < 2 ^ w ∧ e + T.ends.length < 2 ^ w ∧
    Ω.length + Ω.length + 1 < 2 ^ w⌝ *
    Assn.list ctx [a, Ω.length, e, T.paths.length] * Assn.list a Ω * Assn.list e T.ends

/-- The four words are the two starts and two lengths of a segment witness. -/
def segmentWitnessAccept (x : SegmentWitnessInput) (ws : List ℕ) : Prop :=
  ws.length = 4 ∧ ws.getD 0 0 ≤ x.1.length ∧ ws.getD 1 0 ≤ x.1.length ∧
    ws.getD 2 0 ≤ x.1.length ∧ ws.getD 3 0 ≤ x.1.length ∧
    SegmentPairWorks x.1 x.2.1 (ws.getD 0 0) (ws.getD 1 0) (ws.getD 2 0) (ws.getD 3 0)

/-- The cost includes reading the context and validating the four numbers. -/
def segmentWitnessCost (x : SegmentWitnessInput) (_ : ℕ) : ℕ :=
  segmentPairCost x.1.length x.2.1.paths.length + 250

/-- Read and test a candidate pair of segments. -/
wram_def checkedSegmentWitness (pair : ℕ) (ctx, a, n) {
  if n == 4 { skip } else { return 0 }
  sites := mem[ctx]
  ns := mem[ctx + 1]
  ends := mem[ctx + 2]
  k := mem[ctx + 3]
  startA := mem[a]
  lenA := mem[a + 1]
  startB := mem[a + 2]
  lenB := mem[a + 3]
  if ns < startA { return 0 }
  if ns < lenA { return 0 }
  if ns < startB { return 0 }
  if ns < lenB { return 0 }
  accepted := pair(sites, ns, startA, lenA, startB, lenB, ends, k)
  return accepted
}

/-- The witness test decides its predicate on arbitrary word strings. -/
theorem checkedSegmentWitness_meets {w : ℕ} {p : Program} {f pair : ℕ}
    (hp : p.procs[f]? = some (checkedSegmentWitness pair))
    (hPair : Meets w p pair (checkedSegmentPairSpec w)) :
    Meets w p f (depthCandidateSpec w (segmentWitnessFrame w) segmentWitnessAccept segmentWitnessCost) := by
  sep_enter ⟨⟨Ω, T, s, e⟩, ctx, ws⟩ with hArray
  sep_apply (show segmentWitnessFrame w (Ω, T, s, e) ctx =
    ⌜ctx + 4 < 2 ^ w ∧ s + Ω.length < 2 ^ w ∧
      e + T.ends.length < 2 ^ w ∧ Ω.length + Ω.length + 1 < 2 ^ w⌝ *
      Assn.list ctx [s, Ω.length, e, T.paths.length] *
      Assn.list s Ω * Assn.list e T.ends from rfl)
  have hw : 4 < 2 ^ w := by wr_omega
  have hMem : Assn.list ctx [s, Ω.length, e, T.paths.length] * Assn.list s Ω *
      Assn.list e T.ends ≤ segmentWitnessFrame w (Ω, T, s, e) ctx := by
    unfold segmentWitnessFrame
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨by assumption, by assumption, by assumption, by assumption⟩ le_rfl
  simp only [segmentWitnessCost]
  sep_step
  · sep_step
    have h0 : 0 < ws.length := by wr_omega
    have h1 : 1 < ws.length := by wr_omega
    have h2 : 2 < ws.length := by wr_omega
    have h3 : 3 < ws.length := by wr_omega
    sep_step
    simp only [List.getElem_cons_zero] at hsites
    subst sites
    sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hns
    subst ns
    sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hends
    subst ends
    sep_step
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk
    subst k
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    swap
    sep_step
    sep_step
    swap
    sep_step
    sep_step
    swap
    sep_step
    sep_step
    swap
    sep_step
    sep_step from (Ω, T, ws[0], ws[1], ws[2], ws[3])
    have good : accepted = 1 ↔ SegmentPairWorks Ω T ws[0] ws[1] ws[2] ws[3] := by assumption
    · sep_apply hMem
      sep_run
      simp_all only [segmentWitnessAccept, List.getD_eq_getElem _ _ h0,
        List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3, true_and]
    all_goals
      sep_apply hMem
      sep_run
    all_goals
      simp only [segmentWitnessAccept, List.getD_eq_getElem _ _ h0,
        List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ h3,
        Nat.zero_ne_one]
      refine ⟨False.elim, ?_⟩
      rintro ⟨_, hsa, hla, hsb, hlb, _⟩
      wr_omega
  · sep_apply hMem
    sep_run
    simp [segmentWitnessAccept, hcond]

/-- A bounded four-word witness exists exactly when the paths have the two segments
required by the transaction definition. -/
theorem segment_witness_iff (Ω : List ℕ) (T : Transaction) (s e : ℕ) :
    (∃ ws : List ℕ, ws.length = 4 ∧ (∀ v ∈ ws, v < Ω.length + 1) ∧
      segmentWitnessAccept (Ω, T, s, e) ws) ↔
    ∃ A B, IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B ∧
      ∀ P ∈ T.paths, OppositePathEnds A B P := by
  constructor
  · rintro ⟨ws, _, _, _, _, ha, _, hb, h⟩
    exact ⟨_, _, ⟨_, _, ha, rfl⟩, ⟨_, _, hb, rfl⟩, h.1, h.2⟩
  · rintro ⟨A, B, hA, hB, hd, hP⟩
    obtain ⟨sa, la, hsa, hla, rfl⟩ := (isSegment_iff_bounded_start Ω A).mp hA
    obtain ⟨sb, lb, hsb, hlb, rfl⟩ := (isSegment_iff_bounded_start Ω B).mp hB
    have ha : sa ≤ Ω.length := by wr_omega
    have hb : sb ≤ Ω.length := by wr_omega
    refine ⟨[sa, la, sb, lb], rfl, ?_, rfl, ha, hla, hb, hlb, hd, hP⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> wr_omega

/-- Search the four witness words over the bounded alphabet of cyclic positions. -/
wram_def checkedHasSegments (scan : ℕ) (ctx, tmp) {
  ns := mem[ctx + 1]
  base := ns + 1
  ok := scan(ctx, tmp, 4, base)
  return ok
}

/-- The segment search returns a bit and reuses a four-word buffer. -/
def checkedHasSegmentsSpec (w : ℕ) : Spec SegmentWitnessInput where
  pre := fun (Ω, T, s, e) args => ⨆ (ctx : ℕ) (tmp : ℕ),
    ⌜args = [ctx, tmp] ∧ tmp + 4 < 2 ^ w⌝ * Assn.list tmp (List.replicate 4 0) *
    segmentWitnessFrame w (Ω, T, s, e) ctx *
    $ ((((segmentWitnessCost (Ω, T, s, e) 4 + 70 * 4 + 160) * (Ω.length + 1) ^ 4 + 150) : ℕ) : ℤ)
  post := fun (Ω, T, s, e) args r => ⨆ (ctx : ℕ) (tmp : ℕ),
    ⌜args = [ctx, tmp] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ A B, IsSegment Ω A ∧ IsSegment Ω B ∧ Disjoint A B ∧
        ∀ P ∈ T.paths, OppositePathEnds A B P)⌝ *
    Assn.block tmp 4 * segmentWitnessFrame w (Ω, T, s, e) ctx

/-- Exhaustion of the four-word witnesses decides the transaction's segment clause. -/
theorem checkedHasSegments_meets {w : ℕ} {p : Program} {f scan : ℕ}
    (hp : p.procs[f]? = some (checkedHasSegments scan))
    (hScan : Meets w p scan
      (scanDepthCandidatesSpec w (segmentWitnessFrame w) segmentWitnessAccept segmentWitnessCost)) :
    Meets w p f (checkedHasSegmentsSpec w) := by
  sep_enter ⟨Ω, T, s, e⟩
  sep_apply (show segmentWitnessFrame w (Ω, T, s, e) ctx =
    ⌜ctx + 4 < 2 ^ w ∧ s + Ω.length < 2 ^ w ∧
      e + T.ends.length < 2 ^ w ∧ Ω.length + Ω.length + 1 < 2 ^ w⌝ *
      Assn.list ctx [s, Ω.length, e, T.paths.length] *
      Assn.list s Ω * Assn.list e T.ends from rfl)
  have hMem : Assn.list ctx [s, Ω.length, e, T.paths.length] * Assn.list s Ω *
      Assn.list e T.ends ≤ segmentWitnessFrame w (Ω, T, s, e) ctx := by
    unfold segmentWitnessFrame
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨h_1, h_2, h_3, h_4⟩ le_rfl
  sep_step
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hns
  subst ns
  sep_step
  sep_apply hMem
  sep_step from ((Ω, T, s, e), ctx, 4, Ω.length + 1) with _ hbit hfound
  sep_run
  rwa [segment_witness_iff] at hfound

end MinorDecomp
