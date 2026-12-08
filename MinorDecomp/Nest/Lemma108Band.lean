module

public import MinorDecomp.Nest.Lemma108Prep
import MinorDecomp.Wram.FastArithHook

/-!
# The rectangle of Lemma 10.8

The first step of the proof of Lemma 10.8 (`lem:disk-split`) chooses a wide
planar group of the crooked transaction `Q` and its guards, and draws them with Lemma 10.7.

* `PlanarChoice`: `r` consecutive planar paths of `Q` whose ends miss the extreme ends of both
  boundaries, and either one guard between the two gaps that crosses all of them, or one cross in
  each gap. `exists_planarChoice` finds it with `extractPlanarSubfamilyAndGuards`.
-/

namespace MinorDecomp

public section

namespace SplitInput

variable {p B x M : ℕ} (I : SplitInput p B x M)

/-- A planar group of `Q` and its guards (Lemma 10.8). The group is the paths at
the red boundary positions `sel 0 < … < sel (r-1)`, whose blue mates decrease. Its ends miss the
extreme ends of both boundaries. The guards are the paths at the positions `guards`: either one path
whose ends lie in different gaps (the sole guard), or two crossing paths in each gap. -/
structure PlanarChoice (r : ℕ) where
  hr : 0 < r
  sel : Fin r → Fin I.u
  sel_mono : StrictMono sel
  sel_anti : StrictAnti fun i => I.π (sel i)
  lo_pos : 0 < (sel ⟨0, hr⟩).1
  hi_lt : (sel ⟨r - 1, by wr_omega⟩).1 < I.u - 1
  blo_pos : 0 < (I.π (sel ⟨r - 1, by wr_omega⟩)).1
  bhi_lt : (I.π (sel ⟨0, hr⟩)).1 < I.u - 1
  guards : List (Fin I.u)
  guards_spec :
    (∃ m, guards = [m] ∧
      ((m < sel ⟨0, hr⟩ ∧ I.π m < I.π (sel ⟨r - 1, by wr_omega⟩)) ∨
        (sel ⟨r - 1, by wr_omega⟩ < m ∧ I.π (sel ⟨0, hr⟩) < I.π m))) ∨
    (∃ gL1 gL2 gR1 gR2, guards = [gL1, gL2, gR1, gR2] ∧
      gL1 < gL2 ∧ gL2 < sel ⟨0, hr⟩ ∧ I.π (sel ⟨0, hr⟩) < I.π gL1 ∧ I.π gL1 < I.π gL2 ∧
      sel ⟨r - 1, by wr_omega⟩ < gR1 ∧ gR1 < gR2 ∧ I.π gR1 < I.π gR2 ∧
      I.π gR2 < I.π (sel ⟨r - 1, by wr_omega⟩))

/-- **A planar group and its guards exist**: at most `2B - 2` paths are used by
a maximal family of disjoint crossing pairs, which has fewer than `B` pairs by the exclusion, and
the remaining planar paths contain `r` consecutive ones missing the marked extreme ends. -/
theorem exists_planarChoice {r : ℕ} (hr : 1 ≤ r) (hu : 9 * r + 2 * B ≤ I.u) :
    Nonempty (I.PlanarChoice r) := by
  have hu2 : 2 ≤ I.u := by have := I.u_ge; have := I.x_ge; wr_omega
  have h0 := I.hπ0
  have h1 := I.pi_last_ne
  obtain ⟨sel, hmono, hanti, hb, hg⟩ := extractPlanarSubfamilyAndGuards (u := I.u) I.hB hr hu I.π
    (by convert h0 using 2) (by convert h1 using 2) I.no_perm_crosses
  rcases hg with ⟨m, hm⟩ | ⟨gL1, gL2, gR1, gR2, h⟩
  · exact ⟨⟨by wr_omega, sel, hmono, hanti, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, [m],
      Or.inl ⟨m, rfl, hm⟩⟩⟩
  · exact ⟨⟨by wr_omega, sel, hmono, hanti, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
      [gL1, gL2, gR1, gR2], Or.inr ⟨gL1, gL2, gR1, gR2, rfl, h⟩⟩⟩

end SplitInput

end

end MinorDecomp
