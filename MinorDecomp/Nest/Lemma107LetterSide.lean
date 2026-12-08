module

public import MinorDecomp.Plane.CycleSides
import MinorDecomp.Wram.FastArithHook

/-!
# Paths that leave a corner of a cycle

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) draws the level cycles `D_1, …,
D_{3n+2}` inside the closed inside of `D_{3n+3}`. We cut that inside into pieces along chords. In
the annulus, a piece is cut off by a chord and an arc of the hole. The part of a lower level cycle
in this piece runs between two vertices of that arc. To lift it into the piece, we must know that
it lies on the side of the cut away from the hole.

This is a local fact at the first vertex. Around a vertex of a cycle `C` on a sphere, only two
edges belong to `C`, and they split the flags at the vertex into two runs. One run is the corner
of the face next to `C` (`C[j]` and `τ₁ C[j]`), and every other flag is on the side of `τ₂ C[j]`
(`letterCorner_side`). A path that starts with such a flag and then avoids `C` stays on that side
(`letterPath_side`).
-/

namespace MinorDecomp

public section

private theorem letter_succ_mod_inj {m j L : ℕ} (hm : m < L) (hj : j < L)
    (h : (m + 1) % L = (j + 1) % L) : m = j := by
  rcases Nat.lt_or_ge (m + 1) L with h1 | h1 <;> rcases Nat.lt_or_ge (j + 1) L with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show j + 1 = L by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show m + 1 = L by omega, Nat.mod_self] at h; omega
  · omega

/-- **The flags at a corner of a cycle.** Let `C` be a cycle on a sphere, and let `C[j']` be the
edge of `C` that comes into the vertex of `C[j]` along the same face (`τ₀ C[j'] = τ₁ C[j]`). Then
every flag at that vertex is `C[j]`, or `τ₁ C[j]`, or on the side of `τ₂ C[j]`. The reason: the
only edges of `C` at the vertex are those of `C[j]` and `C[j']`, since the vertices of a cycle are
distinct. Walking around the vertex from `τ₂ C[j]`, we cross no edge of `C` until we come back to
the corner. -/
theorem letterCorner_side {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {j j' : ℕ} (hj : j < C.length)
    (hj' : j' < C.length) (hprev : M.t0 C[j'] = M.t1 C[j])
    {z : Fin M.F} (hz : M.SameVertex z C[j]) :
    z = C[j] ∨ z = M.t1 C[j] ∨ M.SameFaceSide C z (M.t2 C[j]) := by
  have hdiff := (Map.cycle_two_sides hM hχ hC).2.1
  have hcov := (Map.cycle_two_sides hM hχ hC).2.2
  have hy_mem : C[j] ∈ C := List.getElem_mem hj
  have hy'_mem : C[j'] ∈ C := List.getElem_mem hj'
  -- `C[j']` and `C[j]` bound the same face.
  have hyy' : M.SameFaceSide C C[j'] C[j] :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
      (Relation.EqvGen.rel _ _ (Or.inl (Or.inr (by rw [hprev, hM.t1_t1]))))
  -- So their far sides agree.
  have h2' : M.SameFaceSide C (M.t2 C[j']) (M.t2 C[j]) := by
    rcases hcov C[j] hy_mem (M.t2 C[j']) with h | h
    · exact absurd (Relation.EqvGen.trans _ _ _ hyy' (Relation.EqvGen.symm _ _ h))
        (hdiff _ hy'_mem)
    · exact h
  have h21 : M.SameFaceSide C (M.t2 (M.t1 C[j])) (M.t2 C[j]) := by
    rw [← hprev, ← hM.t0_t2]
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))) h2'
  -- The positions of `C` at the vertex.
  have hidx : ∀ m (hm : m < C.length), M.SameVertex C[m] C[j] → m = j := by
    intro m hm hsv
    by_contra hne
    exact hC.2.1 ⟨m, hm⟩ ⟨j, hj⟩ (fun h => hne (congrArg Fin.val h)) hsv
  have hnext : ∀ m (hm : m < C.length), M.SameVertex (M.t0 C[m]) C[j] → m = j' := by
    intro m hm hsv
    have hpos : 0 < C.length := hC.1
    have h1 := hC.2.2.2 ⟨m, hm⟩
    have h2 := hC.2.2.2 ⟨j', hj'⟩
    simp only [Fin.getElem_fin] at h1 h2
    have hm1 : (m + 1) % C.length = j :=
      hidx _ (Nat.mod_lt _ hpos) ((Map.sameVertex_symm h1).trans hsv)
    have hj1 : (j' + 1) % C.length = j := by
      refine hidx _ (Nat.mod_lt _ hpos) ((Map.sameVertex_symm h2).trans ?_)
      rw [hprev]
      exact Map.sameVertex_symm (M.sameVertex_t1 _)
    exact letter_succ_mod_inj hm hj' (hm1.trans hj1.symm)
  -- The flags at the vertex on an edge of `C`.
  have hon : ∀ w, M.SameVertex w C[j] → M.OnCycle C w →
      w = C[j] ∨ w = M.t2 C[j] ∨ w = M.t1 C[j] ∨ w = M.t2 (M.t1 C[j]) := by
    rintro w hw ⟨c, hc, hse⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hc
    rcases (Map.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
    · have := hidx m hm hw
      subst this
      exact Or.inl rfl
    · have := hnext m hm hw
      subst this
      exact Or.inr (Or.inr (Or.inl hprev))
    · have := hidx m hm ((M.sameVertex_t2 _).trans hw)
      subst this
      exact Or.inr (Or.inl rfl)
    · rw [hM.t0_t2] at hw ⊢
      have := hnext m hm ((M.sameVertex_t2 _).trans hw)
      subst this
      rw [hprev]
      exact Or.inr (Or.inr (Or.inr rfl))
  -- The property, and that it is kept by the steps around the vertex.
  let Q : Fin M.F → Prop := fun w =>
    w = C[j] ∨ w = M.t1 C[j] ∨ M.SameFaceSide C w (M.t2 C[j])
  have hstep : ∀ w, M.SameVertex w C[j] → Q w → Q (M.t1 w) ∧ Q (M.t2 w) := by
    intro w hw hQ
    rcases hQ with rfl | rfl | h
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Relation.EqvGen.refl _))⟩
    · exact ⟨Or.inl (hM.t1_t1 _), Or.inr (Or.inr h21)⟩
    · refine ⟨Or.inr (Or.inr (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl)))) h)), ?_⟩
      by_cases hOn : M.OnCycle C w
      · rcases hon w hw hOn with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Relation.EqvGen.refl _))
        · exact Or.inl (hM.t2_t2 _)
        · exact Or.inr (Or.inr h21)
        · exact Or.inr (Or.inl (hM.t2_t2 _))
      · exact Or.inr (Or.inr (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hOn⟩))) h))
  have hgen : ∀ a b, Relation.EqvGen M.vStep a b → M.SameVertex a C[j] → (Q a ↔ Q b) := by
    intro a b hab
    induction hab with
    | rel a b h =>
      intro ha
      rcases h with rfl | rfl
      · have hb : M.SameVertex (M.t1 a) C[j] := (Map.sameVertex_symm (M.sameVertex_t1 a)).trans ha
        refine ⟨fun hQ => (hstep a ha hQ).1, fun hQ => ?_⟩
        have := (hstep _ hb hQ).1
        rwa [hM.t1_t1] at this
      · have hb : M.SameVertex (M.t2 a) C[j] := (Map.sameVertex_symm (M.sameVertex_t2 a)).trans ha
        refine ⟨fun hQ => (hstep a ha hQ).2, fun hQ => ?_⟩
        have := (hstep _ hb hQ).2
        rwa [hM.t2_t2] at this
    | refl => intro _; exact Iff.rfl
    | symm a b hab ih =>
      intro hb
      exact (ih ((Map.sameVertex_iff_eqvGen.mpr hab).trans hb)).symm
    | trans a b c hab _ ih1 ih2 =>
      intro ha
      exact (ih1 ha).trans
        (ih2 ((Map.sameVertex_symm (Map.sameVertex_iff_eqvGen.mpr hab)).trans ha))
  exact (hgen _ _ (Map.sameVertex_iff_eqvGen.mp (Map.sameVertex_symm hz))
    (M.sameVertex_refl _)).mp (Or.inl rfl)

/-- **A path from a corner stays on one side.** A path of flags `Ψ` that misses the edges of `C`,
starts at the vertex of `C[j]` with a flag other than `C[j]` and `τ₁ C[j]`, and whose later
vertices are off `C`, lies on the side of `τ₂ C[j]`. The first flag is there by
`letterCorner_side`. Each later flag is reached through a vertex off `C`, which does not change
the side. -/
theorem letterPath_side {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {j j' : ℕ} (hj : j < C.length)
    (hj' : j' < C.length) (hprev : M.t0 C[j'] = M.t1 C[j])
    {Ψ : List (Fin M.F)} (hΨ : 0 < Ψ.length)
    (hstart : M.SameVertex Ψ[0] C[j]) (hne : Ψ[0] ≠ C[j] ∧ Ψ[0] ≠ M.t1 C[j])
    (hlink : ∀ k (hk : k + 1 < Ψ.length), M.SameVertex (M.t0 Ψ[k]) Ψ[k + 1])
    (hinner : ∀ k (hk : k + 1 < Ψ.length), ∀ c ∈ C, ¬ M.SameVertex c (M.t0 Ψ[k])) :
    ∀ c ∈ Ψ, M.SameFaceSide C c (M.t2 C[j]) := by
  have h0 : M.SameFaceSide C Ψ[0] (M.t2 C[j]) := by
    rcases letterCorner_side hM hχ hC hj hj' hprev hstart with h | h | h
    · exact absurd h hne.1
    · exact absurd h hne.2
    · exact h
  have hall : ∀ k (hk : k < Ψ.length), M.SameFaceSide C Ψ[k] (M.t2 C[j]) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have h1 : M.SameFaceSide C (M.t0 Ψ[k]) Ψ[k + 1] :=
        Map.sameFaceSide_of_sameVertex_not_on_cycle hM hC (hinner k hk) (hlink k hk)
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1)
        (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))))
          (ih (by omega)))
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
  exact hall k hk

end

end MinorDecomp
