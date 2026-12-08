module

public import MinorDecomp.Drivers.SmallSocietyChecker
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Checking segments of a cyclic order

To test membership in a segment, scan its consecutive positions, reducing
each position modulo the society vertex count.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

/-- Test whether a vertex belongs to the cyclic segment with the given start and length. -/
wram_def checkedSegmentMember (a, n, start, len, v) {
  for j in 0 .. len {
    pos := (start + j) % n
    if mem[a + pos] == v { return 1 }
  }
  return 0
}

/-- Membership in the set described by the witnesses in `IsSegment` (Section 4). -/
def segmentMemberSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (Ω, start, len, v) args => ⨆ a : ℕ,
    ⌜args = [a, Ω.length, start, len, v] ∧ a + Ω.length < 2 ^ w ∧
      start + len < 2 ^ w ∧ len ≤ Ω.length ∧ 1 < 2 ^ w⌝ *
    Assn.list a Ω * $ ((45 * len + 25 : ℕ) : ℤ)
  post := fun (Ω, start, len, v) args r => ⨆ a : ℕ,
    ⌜args = [a, Ω.length, start, len, v] ∧ r ≤ 1 ∧
      (r = 1 ↔ ∃ j < len, Ω.getD ((start + j) % Ω.length) 0 = v)⌝ *
    Assn.list a Ω

/-- The membership scan agrees with the finite description of a cyclic segment. -/
theorem checkedSegmentMember_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some checkedSegmentMember) :
    Meets w p f (segmentMemberSpec w) := by
  sep_enter ⟨Ω, start, len, v⟩ with ha hfit hlen hw
  sep_for (fun j (prevPos : ℕ) =>
    ⟨[a, Ω.length, start, len, v, j, prevPos],
      j ≤ len ∧ ∀ t < j, Ω.getD ((start + t) % Ω.length) 0 ≠ v,
      30 * (len - j) + 5, [Assn.list a Ω]⟩) with prevPos
  · have hm := Nat.mod_lt (start + j) (by wr_omega : 0 < Ω.length)
    sep_step
    subst pos
    sep_run
    · exact ⟨fun _ => ⟨j, hhi, (List.getD_eq_getElem _ _ hm).trans hcond⟩,
        fun _ => rfl⟩
    · intro t ht htEq
      rcases Nat.lt_or_eq_of_le (show t ≤ j by wr_omega) with hlt | rfl
      · exact hinv_1 t hlt htEq
      · exact hcond ((List.getD_eq_getElem _ _ hm).symm.trans htEq)
  · sep_run
    exact ⟨fun he => by wr_omega, fun ⟨j, hj, he⟩ =>
      False.elim (hinv_1 j (by wr_omega) he)⟩

/-- The set of society vertices at the consecutive positions of a segment in Section 4. -/
def segmentSites (Ω : List ℕ) (start len : ℕ) : Set ℕ :=
  {v | ∃ j < len, Ω.getD ((start + j) % Ω.length) 0 = v}

/-- Scan the first segment for a society vertex that also belongs to the second segment. -/
wram_def checkedSegmentsDisjoint (hasSite : ℕ) (a, n, startA, lenA, startB, lenB) {
  for j in 0 .. lenA {
    pos := (startA + j) % n
    v := mem[a + pos]
    hit := hasSite(a, n, startB, lenB, v)
    if hit == 1 { return 0 }
  }
  return 1
}

/-- Two segment witnesses meet the disjointness condition of a transaction. -/
def checkedSegmentsDisjointSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (Ω, startA, lenA, startB, lenB) args => ⨆ a : ℕ,
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB] ∧ a + Ω.length < 2 ^ w ∧
      startA + lenA < 2 ^ w ∧ startB + lenB < 2 ^ w ∧
      lenA ≤ Ω.length ∧ lenB ≤ Ω.length ∧ 1 < 2 ^ w⌝ *
    Assn.list a Ω * $ (((45 * lenB + 130) * lenA + 30 : ℕ) : ℤ)
  post := fun (Ω, startA, lenA, startB, lenB) args r => ⨆ a : ℕ,
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB] ∧ r ≤ 1 ∧
      (r = 1 ↔ Disjoint (segmentSites Ω startA lenA) (segmentSites Ω startB lenB))⌝ *
    Assn.list a Ω

/-- The segment scan decides disjointness even when a segment wraps around. -/
theorem checkedSegmentsDisjoint_meets {w : ℕ} {p : Program} {f test : ℕ}
    (hp : p.procs[f]? = some (checkedSegmentsDisjoint test))
    (hTest : Meets w p test (segmentMemberSpec w)) :
    Meets w p f (checkedSegmentsDisjointSpec w) := by
  sep_enter ⟨Ω, startA, lenA, startB, lenB⟩ with ha hfitA hfitB hlenA hlenB hw
  sep_for (fun j (r : ℕ × ℕ × ℕ) =>
    ⟨[a, Ω.length, startA, lenA, startB, lenB, j, r.1, r.2.1, r.2.2],
      j ≤ lenA ∧ (∀ t < j, Ω.getD ((startA + t) % Ω.length) 0 ∉ segmentSites Ω startB lenB),
      (45 * lenB + 110) * (lenA - j) + 5, [Assn.list a Ω]⟩) with ⟨oldPos, oldV, oldHit⟩
  · have hm := Nat.mod_lt (startA + j) (by wr_omega : 0 < Ω.length)
    have hg := List.getD_eq_getElem Ω 0 hm
    sep_step
    subst pos
    sep_step
    sep_step from (Ω, startB, lenB, Ω[(startA + j) % Ω.length]) with _ hhit hmem
    change hit = 1 ↔ Ω[(startA + j) % Ω.length] ∈ segmentSites Ω startB lenB at hmem
    sep_step
    · sep_run
      · have hd : (1 : ℤ) ≤ (lenA : ℤ) - j := by wr_omega
        have hb := mul_le_mul_of_nonneg_left hd
          (show (0 : ℤ) ≤ 45 * lenB + 110 by positivity)
        push_cast
        wr_linarith only [hb]
      refine ⟨fun he => by wr_omega, fun hd => False.elim ?_⟩
      exact Set.disjoint_left.mp hd (show Ω[(startA + j) % Ω.length] ∈
        segmentSites Ω startA lenA from ⟨j, hhi, hg⟩) (hmem.mp hcond)
    · sep_run
      intro t ht htMem
      rcases Nat.lt_or_eq_of_le (show t ≤ j by wr_omega) with hlt | rfl
      · exact hinv_1 t hlt htMem
      · exact hcond (hmem.mpr (hg ▸ htMem))
  · sep_run
    refine ⟨fun _ => Set.disjoint_left.mpr ?_, fun _ => rfl⟩
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hv
    exact hinv_1 j (by wr_omega)

/-- Test whether two endpoints lie on opposite sides of a disjoint segment pair. -/
wram_def checkedOppositeSegments (hasSite : ℕ) (a, n, startA, lenA, startB, lenB, u, v) {
  leftA := hasSite(a, n, startA, lenA, u)
  rightB := hasSite(a, n, startB, lenB, v)
  leftB := hasSite(a, n, startB, lenB, u)
  rightA := hasSite(a, n, startA, lenA, v)
  if leftA == 1 {
    if rightB == 1 { return 1 }
  }
  if leftB == 1 {
    if rightA == 1 { return 1 }
  }
  return 0
}

/-- The two endpoint orientations in the segment condition of a transaction. -/
def checkedOppositeSegmentsSpec (w : ℕ) :
    Spec (List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (Ω, startA, lenA, startB, lenB, u, v) args => ⨆ a : ℕ,
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB, u, v] ∧
      a + Ω.length < 2 ^ w ∧ startA + lenA < 2 ^ w ∧ startB + lenB < 2 ^ w ∧
      lenA ≤ Ω.length ∧ lenB ≤ Ω.length ∧ 1 < 2 ^ w⌝ *
    Assn.list a Ω * $ ((90 * lenA + 90 * lenB + 210 : ℕ) : ℤ)
  post := fun (Ω, startA, lenA, startB, lenB, u, v) args r => ⨆ a : ℕ,
    ⌜args = [a, Ω.length, startA, lenA, startB, lenB, u, v] ∧ r ≤ 1 ∧
      (r = 1 ↔ (u ∈ segmentSites Ω startA lenA ∧ v ∈ segmentSites Ω startB lenB) ∨
        (u ∈ segmentSites Ω startB lenB ∧ v ∈ segmentSites Ω startA lenA))⌝ *
    Assn.list a Ω

/-- The endpoint test accepts precisely when each segment contains one endpoint. -/
theorem checkedOppositeSegments_meets {w : ℕ} {p : Program} {f test : ℕ}
    (hp : p.procs[f]? = some (checkedOppositeSegments test))
    (hTest : Meets w p test (segmentMemberSpec w)) :
    Meets w p f (checkedOppositeSegmentsSpec w) := by
  sep_enter ⟨Ω, startA, lenA, startB, lenB, u, v⟩ with ha hfa hfb hla hlb hw
  sep_step from (Ω, startA, lenA, u) with hlaBit hlaMem
  sep_step from (Ω, startB, lenB, v) with hrbBit hrbMem
  sep_step from (Ω, startB, lenB, u) with hlbBit hlbMem
  sep_step from (Ω, startA, lenA, v) with hraBit hraMem
  change leftA = 1 ↔ u ∈ segmentSites Ω startA lenA at hlaMem
  change rightB = 1 ↔ v ∈ segmentSites Ω startB lenB at hrbMem
  change leftB = 1 ↔ u ∈ segmentSites Ω startB lenB at hlbMem
  change rightA = 1 ↔ v ∈ segmentSites Ω startA lenA at hraMem
  sep_run
  all_goals rw [← hlaMem, ← hrbMem, ← hlbMem, ← hraMem]
  all_goals wr_omega

end MinorDecomp
