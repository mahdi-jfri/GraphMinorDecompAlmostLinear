/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Nest.BandAlgoLetterHandleArcs
public import MinorDecomp.Nest.Lemma107LetterHandleLayers
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The level cycles of a handle computed by the letter program

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* draws the level cycles of a handle from the middles of four
paths and four arcs of a cycle (`LetterHandleCycles`). `letterHandleCycles_exists` proves that such
cycles exist. The letter program computes them: the contact of each radial path with the cycle of
level `i` (`lastIdxInMask`), the four arcs (`lcCycleArcAvoiding`), and the glued cycle
(`spliceCycleDet`). Here we show that for any level cycles `cyc` of the mathematics, the program
computes exactly the contacts, the arcs and the cycles of `cyc`.

* The contacts (`LetterHandleCycles.ax_eq`, `LetterHandleCycles.ay_eq`): the radial paths are
  orthogonal to the cycle, and the middle of a path does not use an edge of the cycle, so the
  contact of `cyc` ends the stretch of the radial path on the cycle (`lastIdxInMask_eq_of_orth`).
* The arcs (`LetterHandleCycles.arc1_eq`, …, `arc4_eq`): each arc of `cyc` runs along the cycle
  and misses the other six contacts, since these are ends of the other three arcs, and the four
  arcs are disjoint (`lcCycleArcAvoiding_eq`).
* The cycles (`LetterHandleCycles.D_eq`): the program glues the same eight parts.

So the level cycles of the mathematics are unique, and the program computes them.
-/

namespace MinorDecomp

@[expose] public section

/-- The index of the cycle of level `i` of a handle: cycle `g + 1 + i`. -/
abbrev letterLevelRing {s n : ℕ} {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (i : Fin (3 * n + 3)) : Fin s :=
  ⟨g.1 + 1 + i.1, by have := i.2; wr_omega⟩

namespace LetterHandleCycles

variable {S : Society} {R : Rendition} {T : TracedMap S R} {hR : R.IsRendition S}
  {arcChoice : Fin R.cells.length → Bool} {s n : ℕ} {hn : 10 ≤ n} {C : Fin s → Cycle}
  {hN : T.IsNest hR C} {g : Fin s} {hg_room : g.1 + 3 * n + 3 < s}
  {rc : RingCropData T hR arcChoice hN g} {radX radY : Fin 2 → Fin (8 * n) → Path}
  {bx by_ : Fin 2 → Fin (8 * n) → ℕ} {hbx : ∀ φ k, bx φ k + 1 < (radX φ k).verts.length}
  {hby : ∀ φ k, by_ φ k + 1 < (radY φ k).verts.length} {rail : Fin 2 → Fin (8 * n) → Path}
  {E_rect : Fin 2 → Set ℕ} {gG : ℕ} {radG : Fin gG → Path}

/-- The contact of the `X` radial path of path `k` of family `φ` with the cycle of level `i`. -/
abbrev cX (cyc : LetterHandleCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby
    rail E_rect radG) (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) : ℕ :=
  (radX φ k).verts.getD (cyc.ax i φ k) 0

/-- The contact of the `Y` radial path of path `k` of family `φ` with the cycle of level `i`. -/
abbrev cY (cyc : LetterHandleCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby
    rail E_rect radG) (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) : ℕ :=
  (radY φ k).verts.getD (cyc.ay i φ k) 0

variable (cyc : LetterHandleCycles T hR arcChoice hn hN hg_room rc radX radY bx by_ hbx hby
  rail E_rect radG)

/-! ## 1. The contacts -/

/-- **The program finds the `X` contacts of `cyc`.** The radial path is orthogonal to the cycle, and
the first edge of the middle, which is the edge of the radial path after the contact, is not an edge
of the cycle (`hmid`). -/
theorem ax_eq (hXorth : ∀ φ k (r : Fin s), IsOrthogonalToCycle (radX φ k) (C r))
    (hXlen : ∀ φ k, (radX φ k).edges.length + 1 = (radX φ k).verts.length)
    (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    lastIdxInMask (markListMask S.graph.n (C (letterLevelRing hg_room i)).verts) (radX φ k).verts =
      cyc.ax i φ k := by
  have hax := cyc.hax i φ k
  have hbxk := hbx φ k
  refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
    (hXorth φ k _) (hXlen φ k) (by wr_omega) (cyc.hax_C i φ k) fun he hC => ?_
  refine (cyc.hmid i φ k).2.2.2.2.2.2 _ ?_ hC
  simp only [letterHMid, letterMid, Path.append, Path.subpath, List.append_assoc, List.mem_append,
    List.mem_map, List.mem_range]
  refine Or.inl ⟨0, by wr_omega, ?_⟩
  rw [Nat.add_zero, List.getD_eq_getElem _ _ he]

/-- **The program finds the `Y` contacts of `cyc`**, as for the `X` contacts: the last edge of the
middle, which is the edge of the `Y` radial path after the contact, is not an edge of the cycle. -/
theorem ay_eq (hYorth : ∀ φ k (r : Fin s), IsOrthogonalToCycle (radY φ k) (C r))
    (hYlen : ∀ φ k, (radY φ k).edges.length + 1 = (radY φ k).verts.length)
    (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    lastIdxInMask (markListMask S.graph.n (C (letterLevelRing hg_room i)).verts) (radY φ k).verts =
      cyc.ay i φ k := by
  have hay := cyc.hay i φ k
  have hbyk := hby φ k
  refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
    (hYorth φ k _) (hYlen φ k) (by wr_omega) (cyc.hay_C i φ k) fun he hC => ?_
  refine (cyc.hmid i φ k).2.2.2.2.2.2 _ ?_ hC
  simp only [letterHMid, letterMid, Path.append, Path.subpath, Path.reverse, List.append_assoc,
    List.mem_append, List.mem_map, List.mem_range, List.mem_reverse]
  refine Or.inr (Or.inr ⟨0, by wr_omega, ?_⟩)
  rw [Nat.add_zero, List.getD_eq_getElem _ _ he]

/-! ## 2. The arcs -/

/-- The contacts are the ends of the arcs. -/
private theorem cX_eq (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    cyc.cX i φ k = (radX φ k).verts[cyc.ax i φ k]'(by
      have := cyc.hax i φ k; have := hbx φ k; wr_omega) := by
  simp only [cX]
  rw [List.getD_eq_getElem]

private theorem cY_eq (i : Fin (3 * n + 3)) (φ : Fin 2) (k : Fin (8 * n)) :
    cyc.cY i φ k = (radY φ k).verts[cyc.ay i φ k]'(by
      have := cyc.hay i φ k; have := hby φ k; wr_omega) := by
  simp only [cY]
  rw [List.getD_eq_getElem]

private theorem first_mem {P : Path} (h : P.verts ≠ []) : P.first ∈ P.verts := by
  unfold Path.first
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil h
  rw [hxl]; exact List.mem_cons_self

private theorem last_mem {P : Path} (h : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.getLast_mem h

/-- The facts on the four arcs of level `i` that the arc lemma uses. -/
private theorem arc_facts (i : Fin (3 * n + 3)) :
    ∀ P ∈ [cyc.arc1 i, cyc.arc2 i, cyc.arc3 i, cyc.arc4 i],
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      (∀ v ∈ P.verts, v ∈ (C (letterLevelRing hg_room i)).verts) ∧
      (∀ e ∈ P.edges, e ∈ (C (letterLevelRing hg_room i)).edges) ∧
      P.first ∈ P.verts ∧ P.last ∈ P.verts := fun P hP => by
  obtain ⟨hpath, -, hv, he, -⟩ := cyc.harc i P hP
  exact ⟨hpath, hv, he, first_mem hpath.1, last_mem hpath.1⟩

/-- The arcs of level `i` are pairwise disjoint. -/
private theorem arc_disj (i : Fin (3 * n + 3)) :
    Disjoint {v | v ∈ (cyc.arc1 i).verts} {v | v ∈ (cyc.arc2 i).verts} ∧
    Disjoint {v | v ∈ (cyc.arc1 i).verts} {v | v ∈ (cyc.arc3 i).verts} ∧
    Disjoint {v | v ∈ (cyc.arc1 i).verts} {v | v ∈ (cyc.arc4 i).verts} ∧
    Disjoint {v | v ∈ (cyc.arc2 i).verts} {v | v ∈ (cyc.arc3 i).verts} ∧
    Disjoint {v | v ∈ (cyc.arc2 i).verts} {v | v ∈ (cyc.arc4 i).verts} ∧
    Disjoint {v | v ∈ (cyc.arc3 i).verts} {v | v ∈ (cyc.arc4 i).verts} := by
  have h := cyc.harc_disj i
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩

private theorem not_mem_of_disj {P Q : Path} {x : ℕ} (h : Disjoint {v | v ∈ P.verts} {v | v ∈ Q.verts})
    (hx : x ∈ Q.verts) : x ∉ P.verts := fun hxP => Set.disjoint_left.mp h hxP hx

private theorem not_mem_of_disj' {P Q : Path} {x : ℕ} (h : Disjoint {v | v ∈ Q.verts} {v | v ∈ P.verts})
    (hx : x ∈ Q.verts) : x ∉ P.verts := fun hxP => Set.disjoint_left.mp h hx hxP

/-- **The program finds the first arc of `cyc`**, from the `X` contact of path `b` of `A` to the
`X` contact of path `a` of `B`, missing the other six contacts. -/
theorem arc1_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    lcCycleArcAvoiding (C (letterLevelRing hg_room i)) (cyc.cX i 0 b) (cyc.cX i 1 a)
      [cyc.cX i 0 a, cyc.cX i 1 b, cyc.cY i 0 a, cyc.cY i 0 b, cyc.cY i 1 a, cyc.cY i 1 b] =
      cyc.arc1 i := by
  intro a b
  obtain ⟨d12, d13, d14, -, -, -⟩ := arc_disj cyc i
  obtain ⟨hp, hv, he, -, -⟩ := arc_facts cyc i (cyc.arc1 i) (by simp)
  obtain ⟨-, -, -, hf2, hl2⟩ := arc_facts cyc i (cyc.arc2 i) (by simp)
  obtain ⟨-, -, -, hf3, hl3⟩ := arc_facts cyc i (cyc.arc3 i) (by simp)
  obtain ⟨-, hv4, -, hf4, hl4⟩ := arc_facts cyc i (cyc.arc4 i) (by simp)
  have e1 := cyc.harc1 i; have e2 := cyc.harc2 i; have e3 := cyc.harc3 i; have e4 := cyc.harc4 i
  rw [cX_eq, cX_eq, ← e1.1, ← e1.2]
  refine lcCycleArcAvoiding_eq (hN.grounded _).1 hp hv he ?_ (w := cyc.cX i 0 a) (by simp)
    (by rw [cX_eq, ← e4.2]; exact hv4 _ hl4)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cX_eq, ← e4.2]; exact not_mem_of_disj d14 hl4
  · rw [cX_eq, ← e2.1]; exact not_mem_of_disj d12 hf2
  · rw [cY_eq, ← e3.1]; exact not_mem_of_disj d13 hf3
  · rw [cY_eq, ← e2.2]; exact not_mem_of_disj d12 hl2
  · rw [cY_eq, ← e4.1]; exact not_mem_of_disj d14 hf4
  · rw [cY_eq, ← e3.2]; exact not_mem_of_disj d13 hl3

/-- **The program finds the second arc of `cyc`**, from the `X` contact of path `b` of `B` to the
`Y` contact of path `b` of `A`. -/
theorem arc2_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    lcCycleArcAvoiding (C (letterLevelRing hg_room i)) (cyc.cX i 1 b) (cyc.cY i 0 b)
      [cyc.cX i 0 a, cyc.cX i 0 b, cyc.cX i 1 a, cyc.cY i 0 a, cyc.cY i 1 a, cyc.cY i 1 b] =
      cyc.arc2 i := by
  intro a b
  obtain ⟨d12, -, -, d23, d24, -⟩ := arc_disj cyc i
  obtain ⟨-, -, -, hf1, hl1⟩ := arc_facts cyc i (cyc.arc1 i) (by simp)
  obtain ⟨hp, hv, he, -, -⟩ := arc_facts cyc i (cyc.arc2 i) (by simp)
  obtain ⟨-, -, -, hf3, hl3⟩ := arc_facts cyc i (cyc.arc3 i) (by simp)
  obtain ⟨-, hv4, -, hf4, hl4⟩ := arc_facts cyc i (cyc.arc4 i) (by simp)
  have e1 := cyc.harc1 i; have e2 := cyc.harc2 i; have e3 := cyc.harc3 i; have e4 := cyc.harc4 i
  rw [cX_eq, cY_eq, ← e2.1, ← e2.2]
  refine lcCycleArcAvoiding_eq (hN.grounded _).1 hp hv he ?_ (w := cyc.cX i 0 a) (by simp)
    (by rw [cX_eq, ← e4.2]; exact hv4 _ hl4)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cX_eq, ← e4.2]; exact not_mem_of_disj d24 hl4
  · rw [cX_eq, ← e1.1]; exact not_mem_of_disj' d12 hf1
  · rw [cX_eq, ← e1.2]; exact not_mem_of_disj' d12 hl1
  · rw [cY_eq, ← e3.1]; exact not_mem_of_disj d23 hf3
  · rw [cY_eq, ← e4.1]; exact not_mem_of_disj d24 hf4
  · rw [cY_eq, ← e3.2]; exact not_mem_of_disj d23 hl3

/-- **The program finds the third arc of `cyc`**, from the `Y` contact of path `a` of `A` to the
`Y` contact of path `b` of `B`. -/
theorem arc3_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    lcCycleArcAvoiding (C (letterLevelRing hg_room i)) (cyc.cY i 0 a) (cyc.cY i 1 b)
      [cyc.cX i 0 a, cyc.cX i 0 b, cyc.cX i 1 a, cyc.cX i 1 b, cyc.cY i 0 b, cyc.cY i 1 a] =
      cyc.arc3 i := by
  intro a b
  obtain ⟨-, d13, -, d23, -, d34⟩ := arc_disj cyc i
  obtain ⟨-, -, -, hf1, hl1⟩ := arc_facts cyc i (cyc.arc1 i) (by simp)
  obtain ⟨-, -, -, hf2, hl2⟩ := arc_facts cyc i (cyc.arc2 i) (by simp)
  obtain ⟨hp, hv, he, -, -⟩ := arc_facts cyc i (cyc.arc3 i) (by simp)
  obtain ⟨-, hv4, -, hf4, hl4⟩ := arc_facts cyc i (cyc.arc4 i) (by simp)
  have e1 := cyc.harc1 i; have e2 := cyc.harc2 i; have e3 := cyc.harc3 i; have e4 := cyc.harc4 i
  rw [cY_eq, cY_eq, ← e3.1, ← e3.2]
  refine lcCycleArcAvoiding_eq (hN.grounded _).1 hp hv he ?_ (w := cyc.cX i 0 a) (by simp)
    (by rw [cX_eq, ← e4.2]; exact hv4 _ hl4)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cX_eq, ← e4.2]; exact not_mem_of_disj d34 hl4
  · rw [cX_eq, ← e1.1]; exact not_mem_of_disj' d13 hf1
  · rw [cX_eq, ← e1.2]; exact not_mem_of_disj' d13 hl1
  · rw [cX_eq, ← e2.1]; exact not_mem_of_disj' d23 hf2
  · rw [cY_eq, ← e2.2]; exact not_mem_of_disj' d23 hl2
  · rw [cY_eq, ← e4.1]; exact not_mem_of_disj d34 hf4

/-- **The program finds the fourth arc of `cyc`**, from the `Y` contact of path `a` of `B` around
to the `X` contact of path `a` of `A`. -/
theorem arc4_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    lcCycleArcAvoiding (C (letterLevelRing hg_room i)) (cyc.cY i 1 a) (cyc.cX i 0 a)
      [cyc.cX i 0 b, cyc.cX i 1 a, cyc.cX i 1 b, cyc.cY i 0 a, cyc.cY i 0 b, cyc.cY i 1 b] =
      cyc.arc4 i := by
  intro a b
  obtain ⟨-, -, d14, -, d24, d34⟩ := arc_disj cyc i
  obtain ⟨-, hv1, -, hf1, hl1⟩ := arc_facts cyc i (cyc.arc1 i) (by simp)
  obtain ⟨-, -, -, hf2, hl2⟩ := arc_facts cyc i (cyc.arc2 i) (by simp)
  obtain ⟨-, -, -, hf3, hl3⟩ := arc_facts cyc i (cyc.arc3 i) (by simp)
  obtain ⟨hp, hv, he, -, -⟩ := arc_facts cyc i (cyc.arc4 i) (by simp)
  have e1 := cyc.harc1 i; have e2 := cyc.harc2 i; have e3 := cyc.harc3 i; have e4 := cyc.harc4 i
  rw [cY_eq, cX_eq, ← e4.1, ← e4.2]
  refine lcCycleArcAvoiding_eq (hN.grounded _).1 hp hv he ?_ (w := cyc.cX i 0 b) (by simp)
    (by rw [cX_eq, ← e1.1]; exact hv1 _ hf1)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cX_eq, ← e1.1]; exact not_mem_of_disj' d14 hf1
  · rw [cX_eq, ← e1.2]; exact not_mem_of_disj' d14 hl1
  · rw [cX_eq, ← e2.1]; exact not_mem_of_disj' d24 hf2
  · rw [cY_eq, ← e3.1]; exact not_mem_of_disj' d34 hf3
  · rw [cY_eq, ← e2.2]; exact not_mem_of_disj' d24 hl2
  · rw [cY_eq, ← e3.2]; exact not_mem_of_disj' d34 hl3

/-! ## 3. The cycles -/

/-- **The program glues the level cycle of `cyc`**: the eight parts of `hD_eq`, with the middles
built by `lcMidPath`. -/
theorem D_eq (i : Fin (3 * n + 3)) :
    let a := letterRailA hn i; let b := letterRailB hn i
    let mid (φ : Fin 2) (k : Fin (8 * n)) : Path :=
      lcMidPath (radX φ k) (cyc.ax i φ k) (bx φ k) (rail φ k) (radY φ k) (cyc.ay i φ k) (by_ φ k)
    spliceCycleDet [mid 0 a, cyc.arc3 i, (mid 1 b).reverse, cyc.arc2 i, (mid 0 b).reverse,
      cyc.arc1 i, mid 1 a, cyc.arc4 i] = cyc.D i :=
  (cyc.hD_eq i).symm

end LetterHandleCycles

end

end MinorDecomp
