module

public import MinorDecomp.Nest.Lemma107Full
import MinorDecomp.Wram.FastArithHook

/-!
# The levels of a picture of Lemma 10.7

Lemma 10.8 (`lem:disk-split`) uses the levels of the picture of Lemma 10.7: the
closed insides of the cycles `D_i` are nested, and only the cycles join an inside to the rest.
This file proves the facts that the separation step uses, for any picture (`BandPicture`).

* `inside_le`, `not_Dcyc_of_lt`, `opening_mem`, `Dcyc_not_Vout`, `inside_disj`: the closed
  insides grow with the level, a closed inside misses the farther cycles, the opening nodes lie
  strictly inside every level, and the cycles miss the outstanding graph.
* `strict_step`: an edge from a vertex strictly inside a level stays in the closed inside, or
  starts at an opening node.
* `walk_meets_cycle`: a walk from the closed level-`i` inside of an opening to a vertex outside it
  meets every cycle `D_j` with `j < i` of that opening, when it never steps from `D_i` straight
  out of the closed level-`i` inside.
-/

namespace MinorDecomp

@[expose] public section

namespace BandPicture

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (pic : BandPicture D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-! ## Nested closed insides -/

theorem inside_mono_aux (o : Fin κ.openings) :
    ∀ d (i : ℕ) (h : i + d < 3 * n + 2),
      (∀ v ∈ (pic.inside o ⟨i, by wr_omega⟩).verts, v ∈ (pic.inside o ⟨i + d, h⟩).verts) ∧
      ∀ e ∈ (pic.inside o ⟨i, by wr_omega⟩).edges, e ∈ (pic.inside o ⟨i + d, h⟩).edges
  | 0 => fun _ _ => ⟨fun _ hv => hv, fun _ he => he⟩
  | d + 1 => fun i h => by
    obtain ⟨h1, h2⟩ := inside_mono_aux o d i (by wr_omega)
    have hn := pic.nested o ⟨i + d, by wr_omega⟩ (by simp only; wr_omega)
    exact ⟨fun v hv => (hn.1 v (h1 v hv)).1, fun e he => hn.2 e (h2 e he)⟩

/-- The closed insides grow with the level. -/
theorem inside_le {o : Fin κ.openings} {i j : Fin (3 * n + 2)} (hij : i ≤ j) {v : ℕ}
    (hv : v ∈ (pic.inside o i).verts) : v ∈ (pic.inside o j).verts := by
  have h := (pic.inside_mono_aux o (j.1 - i.1) i.1 (by wr_omega)).1 v hv
  have e : (⟨i.1 + (j.1 - i.1), by wr_omega⟩ : Fin (3 * n + 2)) = j := Fin.ext (by
    have : i.1 ≤ j.1 := hij; simp only; wr_omega)
  rwa [e] at h

theorem inside_le_edges {o : Fin κ.openings} {i j : Fin (3 * n + 2)} (hij : i ≤ j) {e : ℕ}
    (he : e ∈ (pic.inside o i).edges) : e ∈ (pic.inside o j).edges := by
  have h := (pic.inside_mono_aux o (j.1 - i.1) i.1 (by wr_omega)).2 e he
  have e' : (⟨i.1 + (j.1 - i.1), by wr_omega⟩ : Fin (3 * n + 2)) = j := Fin.ext (by
    have : i.1 ≤ j.1 := hij; simp only; wr_omega)
  rwa [e'] at h

/-- A closed inside misses the cycles of the farther levels. -/
theorem not_Dcyc_of_lt {o : Fin κ.openings} {i j : Fin (3 * n + 2)} (hij : i < j) {v : ℕ}
    (hv : v ∈ (pic.inside o i).verts) : v ∉ (pic.Dcyc o j).verts := by
  have hj : j.1 - 1 + 1 < 3 * n + 2 := by have := j.2; have : i.1 < j.1 := hij; wr_omega
  have hv' := pic.inside_le (j := ⟨j.1 - 1, by wr_omega⟩)
    (show i.1 ≤ j.1 - 1 by have : i.1 < j.1 := hij; wr_omega) hv
  have h := (pic.nested o ⟨j.1 - 1, by wr_omega⟩ hj).1 v hv'
  have e : (⟨j.1 - 1 + 1, hj⟩ : Fin (3 * n + 2)) = j := Fin.ext (by
    have : i.1 < j.1 := hij; simp only; wr_omega)
  rw [e] at h
  exact h.2

theorem Dcyc_sub_inside {o : Fin κ.openings} {i : Fin (3 * n + 2)} {v : ℕ}
    (hv : v ∈ (pic.Dcyc o i).verts) : v ∈ (pic.inside o i).verts :=
  (pic.Dcyc_in_inside o i).1 v hv

/-- The opening nodes lie strictly inside every level. -/
theorem opening_mem {o : Fin κ.openings} {v : ℕ} (hv : v ∈ pic.opening o)
    (i : Fin (3 * n + 2)) : v ∈ (pic.inside o i).verts ∧ v ∉ (pic.Dcyc o i).verts := by
  obtain ⟨h0, h0'⟩ := pic.opening_inside o v hv
  refine ⟨pic.inside_le (Nat.zero_le _) h0, ?_⟩
  by_cases hi : i.1 = 0
  · have e : i = ⟨0, by wr_omega⟩ := Fin.ext hi
    rw [e]; exact h0'
  · exact pic.not_Dcyc_of_lt (show (⟨0, by wr_omega⟩ : Fin (3 * n + 2)) < i by
      show 0 < i.1; wr_omega) h0

/-- The cycles miss the outstanding graph. -/
theorem Dcyc_not_Vout {o : Fin κ.openings} {i : Fin (3 * n + 2)} {v : ℕ}
    (hv : v ∈ (pic.Dcyc o i).verts) : v ∉ pic.Vout := fun hV =>
  (pic.opening_mem (pic.Vout_inside o i v hV (pic.Dcyc_sub_inside hv)) i).2 hv

/-- Closed insides of different openings are disjoint, at any levels. -/
theorem inside_disj {o o' : Fin κ.openings} (hoo' : o ≠ o') {i j : Fin (3 * n + 2)} {v : ℕ}
    (hv : v ∈ (pic.inside o i).verts) (hv' : v ∈ (pic.inside o' j).verts) : False := by
  let k : Fin (3 * n + 2) := ⟨max i.1 j.1, by have := i.2; have := j.2; wr_omega⟩
  exact Set.disjoint_left.mp (pic.disjoint o o' k hoo')
    (pic.inside_le (show i.1 ≤ max i.1 j.1 from le_max_left _ _) hv)
    (pic.inside_le (show j.1 ≤ max i.1 j.1 from le_max_right _ _) hv')

theorem inside_not_Z {o : Fin κ.openings} {i : Fin (3 * n + 2)} {v : ℕ}
    (hv : v ∈ (pic.inside o i).verts) : v ∉ pic.Z :=
  (pic.inside_sub o i).2.1 v hv

theorem Vout_not_Z {v : ℕ} (hv : v ∈ pic.Vout) : v ∉ pic.Z := (pic.Vout_sub v hv).2

/-! ## One step from a level -/

/-- The ends of an edge whose ends avoid `Z`. -/
theorem ends_not_Z {e : ℕ} {h : e < S.graph.m} {a b : ℕ} (hJ : Joins (S.graph.edge ⟨e, h⟩) a b)
    (ha : a ∉ pic.Z) (hb : b ∉ pic.Z) :
    (S.graph.edge ⟨e, h⟩).1 ∉ pic.Z ∧ (S.graph.edge ⟨e, h⟩).2 ∉ pic.Z := by
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> exact ⟨by assumption, by assumption⟩

/-- The separation of a level, for an edge given by its two ends. -/
theorem sep {e : ℕ} {h : e < S.graph.m} {a b : ℕ} (hJ : Joins (S.graph.edge ⟨e, h⟩) a b)
    (ha : a ∉ pic.Z) (hb : b ∉ pic.Z) (o : Fin κ.openings) (i : Fin (3 * n + 2))
    (hai : a ∈ (pic.inside o i).verts) (had : a ∉ (pic.Dcyc o i).verts) :
    (b ∈ (pic.inside o i).verts ∨ b ∈ pic.Vout) ∧ (e ∈ (pic.inside o i).edges ∨ e ∈ pic.Eout) := by
  obtain ⟨h1, h2⟩ := pic.ends_not_Z hJ ha hb
  exact pic.separate i e h h1 h2 a b (by rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
    o hai had

/-- **An edge from strictly inside a level** stays in the closed inside, or starts at an opening
node. -/
theorem strict_step {e : ℕ} {h : e < S.graph.m} {a b : ℕ} (hJ : Joins (S.graph.edge ⟨e, h⟩) a b)
    (ha : a ∉ pic.Z) (hb : b ∉ pic.Z) {o : Fin κ.openings} {i : Fin (3 * n + 2)}
    (hai : a ∈ (pic.inside o i).verts) (had : a ∉ (pic.Dcyc o i).verts) :
    b ∈ (pic.inside o i).verts ∨ a ∈ pic.opening o := by
  obtain ⟨hb', he'⟩ := pic.sep hJ ha hb o i hai had
  rcases hb' with hb' | hbV
  · exact Or.inl hb'
  rcases he' with he' | he'
  · obtain ⟨_, h1, h2⟩ := (pic.inside_sub o i).1.2 e he'
    rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl (e2 ▸ h2)
    · exact Or.inl (e1 ▸ h1)
  · obtain ⟨h', h1, h2⟩ := pic.Eout_sub e he'
    have haV : a ∈ pic.Vout := by
      rcases hJ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact e1 ▸ h1
      · exact e2 ▸ h2
    exact Or.inr (pic.Vout_inside o i a haV hai)

/-! ## A walk out of a level meets the inner cycles -/

/-- **A walk from the closed level-`i` inside of opening `o` to a vertex outside it meets every
cycle `D_j` with `j < i` of `o`**. The walk starts outside the closed level-`j`
inside. It leaves the closed level-`i` inside only through an opening node of `o`, since it never
steps from `D_i` straight out of it. The opening nodes lie inside level `j`, and the walk enters
the closed level-`j` inside only through `D_j`, since an outstanding vertex in the closed level-`i`
inside is an opening node. -/
theorem walk_meets_cycle {G' : SimpleGraph ℕ} {Q : ℕ → Prop}
    (hG' : ∀ a b, G'.Adj a b → ∃ e, ∃ h : e < S.graph.m, Joins (S.graph.edge ⟨e, h⟩) a b)
    (hQ : ∀ v, Q v → v ∉ pic.Z) (o : Fin κ.openings) {i j : Fin (3 * n + 2)}
    (hrim : ∀ y z, G'.Adj y z → Q y → Q z → y ∈ (pic.Dcyc o i).verts →
      z ∈ (pic.inside o i).verts) :
    ∀ {a v' : ℕ} (w : G'.Walk a v'), a ∈ (pic.inside o i).verts → a ∉ (pic.inside o j).verts →
      v' ∉ (pic.inside o i).verts → (∀ z ∈ w.support, Q z) →
      ∃ z ∈ w.support, z ∈ (pic.Dcyc o j).verts := by
  intro a v' w
  induction w with
  | nil => intro ha _ hv' _; exact absurd ha hv'
  | @cons a b _ hab rest ih =>
    intro ha haj hv' hQw
    have hQa : Q a := hQw a (by simp)
    have hQb : Q b := hQw b (by simp)
    have haZ := hQ a hQa
    have hbZ := hQ b hQb
    obtain ⟨e, he, hJ⟩ := hG' a b hab
    have hopen : a ∉ pic.opening o := fun hao => haj (pic.opening_mem hao j).1
    by_cases hbi : b ∈ (pic.inside o i).verts
    · by_cases hbj : b ∈ (pic.inside o j).verts
      · -- `b` enters the closed level-`j` inside, so it is on `D_j`
        refine ⟨b, by simp, ?_⟩
        by_contra hbD
        rcases pic.strict_step (Or.symm hJ) hbZ haZ hbj hbD with h | h
        · exact haj h
        · obtain ⟨hreg, _⟩ := pic.sep (Or.symm hJ) hbZ haZ o j hbj hbD
          rcases hreg with h' | h'
          · exact haj h'
          · exact hopen (pic.Vout_inside o i a h' ha)
      · obtain ⟨z, hz, hzD⟩ := ih hbi hbj hv' (fun z hz => hQw z (by simp [hz]))
        exact ⟨z, by simp [hz], hzD⟩
    · -- `a` is not on `D_i`, so it is strictly inside and the step leaves at an opening node
      have haD : a ∉ (pic.Dcyc o i).verts := fun haD => hbi (hrim a b hab hQa hQb haD)
      rcases pic.strict_step hJ haZ hbZ ha haD with h | h
      · exact absurd h hbi
      · exact absurd h hopen

end BandPicture

end

end MinorDecomp
