module

public import MinorDecomp.Nest.Lemma107LetterRingSep
import MinorDecomp.Wram.FastArithHook

/-!
# The level traces separate and nest, from their crossings with the seams

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads the closed inside of each
level cycle `D_i` from its trace `Γ_i`. For a letter the child sphere is a cycle of pieces, and
`ring_color` colors it for one trace, given the switch vertices of each seam. Here we find those
switch vertices from simpler facts about the trace.

Each flag of a trace lies in one piece. Where the trace changes piece, its vertex is a node of
two pieces, so it is an inner node of a seam of both (`switch_seam`). We take as `S j` the switch
vertices on seam `j`. Their number is odd when the trace has an arc that starts in the piece
before seam `j`, ends in the piece after it, and holds all its crossings with seam `j` and no
other seam node (`switchVerts_arc_parity`). Then every trace separates the opening from
the outside, and the traces are nested when, on some seam, a later trace passes beyond all nodes
of an earlier one (`ring_levels`).
-/

namespace MinorDecomp

@[expose] public section

/-- One step forward after one step back. -/
theorem letter_next_prev {len s : ℕ} (hs : s < len) : ((s + len - 1) % len + 1) % len = s := by
  rw [Nat.mod_add_mod, show s + len - 1 + 1 = s + len by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hs]

/-- The two cases of `x % n` for `x < 2n`. -/
theorem letter_mod_cases {x n : ℕ} (h : x < 2 * n) :
    (x < n ∧ x % n = x) ∨ (n ≤ x ∧ x % n = x - n) := by
  rcases Nat.lt_or_ge x n with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · exact Or.inr ⟨h1, by rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]⟩

/-- The places on a cycle of length `n`, read backwards from `a` and forwards from `b`. -/
theorem letter_rev_idx {n a b d : ℕ} (ha : a < n) (hb : b < n) (hd : d < n) :
    (n - 1 - (n - 1 - a + d + 1) % n + 1) % n = (b + ((a + n - b) % n + n - 1 - d) % n + 1) % n ∧
    (d < (a + n - b) % n → ((a + n - b) % n + n - 1 - d) % n < (a + n - b) % n) ∧
    ((a + n - b) % n ≤ d → (a + n - b) % n ≤ ((a + n - b) % n + n - 1 - d) % n) := by
  have e1 := letter_mod_cases (x := a + n - b) (n := n) (by omega)
  generalize (a + n - b) % n = A at e1 ⊢
  have e2 := letter_mod_cases (x := n - 1 - a + d + 1) (n := n) (by omega)
  generalize (n - 1 - a + d + 1) % n = i at e2 ⊢
  have e3 := letter_mod_cases (x := n - 1 - i + 1) (n := n) (by omega)
  generalize (n - 1 - i + 1) % n = X at e3 ⊢
  have e4 := letter_mod_cases (x := A + n - 1 - d) (n := n) (by omega)
  generalize (A + n - 1 - d) % n = d' at e4 ⊢
  have e5 := letter_mod_cases (x := b + d' + 1) (n := n) (by omega)
  generalize (b + d' + 1) % n = Y at e5 ⊢
  omega

/-- On a cycle, the other end (`t0`) of a flag carries the label of the next flag. -/
theorem letter_lab_t0_next {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)}
    (hC : M.IsCycle C) {i : ℕ} (hi : i < C.length) :
    M.lab (M.t0 C[i]) = M.lab (C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1)) :=
  letterLab_eq_of_sameVertex hM (hC.2.2.2 ⟨i, hi⟩)

/-- The label of flag `i` of the reversed cycle is the label of flag `len - i` of the cycle. -/
theorem letter_rev_lab_at {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)}
    (hC : M.IsCycle C) {i : ℕ} (hi : i < (M.reverseCycle C).length) :
    M.lab (M.reverseCycle C)[i] =
      M.lab (C[(C.length - 1 - i + 1) % C.length]'(Nat.mod_lt _ hC.1)) := by
  have hi' : i < C.length := by simpa [Map.reverseCycle_length] using hi
  rw [Map.reverseCycle_getElem _ _ _ hi', (hM.2.1 _).2, letter_lab_t0_next hM hC (by omega)]

/-- The reversed cycle carries the labels of the cycle. -/
theorem letter_rev_lab {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)} (hC : M.IsCycle C)
    (v : Option ℕ) : (∃ z ∈ M.reverseCycle C, M.lab z = v) ↔ ∃ c ∈ C, M.lab c = v := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨_, List.getElem_mem _, (letter_rev_lab_at hM hC hi).symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hp : C.length - 1 - (i + C.length - 1) % C.length < (M.reverseCycle C).length := by
      rw [Map.reverseCycle_length]; omega
    refine ⟨_, List.getElem_mem hp, ?_⟩
    rw [letter_rev_lab_at hM hC hp]
    have h1 := Nat.mod_lt (i + C.length - 1) hC.1
    simp only [show C.length - 1 - (C.length - 1 - (i + C.length - 1) % C.length) =
      (i + C.length - 1) % C.length by omega, letter_next_prev hi]

namespace LetterRingLabels

variable {k : ℕ} {L : LetterRingLabels k}

theorem mem_quad {i : Fin k} {v : ℕ} :
    v ∈ L.quad i ↔ v = L.a i ∨ v ∈ L.inI i ∨ v = L.a (L.sc i) ∨ v ∈ L.inR (L.sc i) ∨
      v = L.b (L.sc i) ∨ v ∈ L.inO i ∨ v = L.b i ∨ v ∈ L.inR i := by
  simp only [quad, List.mem_append, List.mem_singleton, List.mem_reverse, or_assoc]

/-- A node of the opening edges lies in one of them. -/
theorem inI_inj (hL : L.all.Nodup) {u : ℕ} {j j' : Fin k} (hu : u ∈ L.inI j)
    (hu' : u ∈ L.inI j') : j = j' := by
  unfold all at hL
  have hC := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hL).1).1).2.1
  have hC' := List.nodup_flatMap.mp hC
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint L.inI) := ⟨fun _ _ h => h.symm⟩
  exact hC'.2.forall (List.mem_finRange j) (List.mem_finRange j') hne hu hu'

/-- A node of the outside edges lies in one of them. -/
theorem inO_inj (hL : L.all.Nodup) {u : ℕ} {j j' : Fin k} (hu : u ∈ L.inO j)
    (hu' : u ∈ L.inO j') : j = j' := by
  unfold all at hL
  have hD := (List.nodup_append.mp (List.nodup_append.mp hL).1).2.1
  have hD' := List.nodup_flatMap.mp hD
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint L.inO) := ⟨fun _ _ h => h.symm⟩
  exact hD'.2.forall (List.mem_finRange j) (List.mem_finRange j') hne hu hu'

/-- A label of two different quadrilaterals that is not a corner is an inner node of a seam of
both. -/
theorem quad_two (hL : L.all.Nodup) {p p' : Fin k} (hpp : p ≠ p') {v : ℕ}
    (hv : v ∈ L.quad p) (hv' : v ∈ L.quad p') (ha : ∀ j, v ≠ L.a j) (hb : ∀ j, v ≠ L.b j) :
    ∃ j, v ∈ L.inR j ∧ (j = p ∨ j = L.sc p) ∧ (j = p' ∨ j = L.sc p') := by
  obtain ⟨_, _, _, _, _, _, hIO, hIR, hOR, hRR, _⟩ := blocks hL
  have key : ∀ q, v ∈ L.quad q →
      v ∈ L.inI q ∨ v ∈ L.inO q ∨ ∃ j, v ∈ L.inR j ∧ (j = q ∨ j = L.sc q) := by
    intro q hq
    rcases mem_quad.mp hq with h | h | h | h | h | h | h | h
    · exact absurd h (ha _)
    · exact Or.inl h
    · exact absurd h (ha _)
    · exact Or.inr (Or.inr ⟨_, h, Or.inr rfl⟩)
    · exact absurd h (hb _)
    · exact Or.inr (Or.inl h)
    · exact absurd h (hb _)
    · exact Or.inr (Or.inr ⟨_, h, Or.inl rfl⟩)
  rcases key p hv with h1 | h1 | ⟨j, hj, hjp⟩ <;> rcases key p' hv' with h2 | h2 | ⟨j', hj', hjp'⟩
  · exact absurd (inI_inj hL h1 h2) hpp
  · exact absurd h2 (hIO _ _ _ h1)
  · exact absurd hj' (hIR _ _ _ h1)
  · exact absurd h1 (hIO _ _ _ h2)
  · exact absurd (inO_inj hL h1 h2) hpp
  · exact absurd hj' (hOR _ _ _ h1)
  · exact absurd hj (hIR _ _ _ h2)
  · exact absurd hj (hOR _ _ _ h2)
  · obtain rfl := hRR _ _ _ hj hj'
    exact ⟨j, hj, hjp, hjp'⟩

/-- A quadrilateral that holds an inner node of seam `sc i` is that of piece `i` or `sc i`. -/
theorem quad_inR_sc (hL : L.all.Nodup) (hsc_inj : Function.Injective L.sc) {i p : Fin k}
    {v : ℕ} (hv : v ∈ L.inR (L.sc i)) (hvp : v ∈ L.quad p) : p = i ∨ p = L.sc i := by
  obtain ⟨_, _, _, _, _, hR, _, hIR, hOR, hRR, _⟩ := blocks hL
  rcases mem_quad.mp hvp with h | h | h | h | h | h | h | h
  · exact absurd h.symm (hR _ _ _ hv).1
  · exact absurd hv (hIR _ _ _ h)
  · exact absurd h.symm (hR _ _ _ hv).1
  · exact Or.inl (hsc_inj (hRR _ _ _ hv h)).symm
  · exact absurd h.symm (hR _ _ _ hv).2
  · exact absurd hv (hOR _ _ _ h)
  · exact absurd h.symm (hR _ _ _ hv).2
  · exact Or.inr (hRR _ _ _ hv h).symm

end LetterRingLabels

namespace LetterRingData

variable {k : ℕ} (D : LetterRingData k)

/-- On a flag lifted from piece `q`, the test for piece `p` is whether `p = q`. -/
theorem inPiece_eq {c : Fin D.fin.A.F} {q : Fin k}
    (hc : ∃ b, ¬ (D.P q).SameFace (D.g q) b ∧ c = (D.lp q).f b) (p : Fin k) :
    D.inPiece p c = decide (q = p) := by
  obtain ⟨b, hb, rfl⟩ := hc
  by_cases hqp : q = p
  · subst hqp
    rw [D.inPiece_lp q hb]
    simp
  · rw [D.inPiece_lp_ne (Ne.symm hqp) hb]
    simp [hqp]

/-- A label of a quadrilateral of the skeleton is a node of the skeleton. -/
theorem node_of_quad {L : LetterRingLabels k} (hq : ∀ i, D.B.faceLabs (D.q i) = (L.quad i).map some)
    {i : Fin k} {v : ℕ} (hv : v ∈ L.quad i) : D.B.IsNode v := by
  have hm : some v ∈ D.B.faceLabs (D.q i) := by rw [hq i]; exact List.mem_map_of_mem hv
  simp only [NodeMap.faceLabs, Map.faceFlags, List.mem_map, List.mem_ofFn] at hm
  obtain ⟨_, ⟨_, rfl⟩, hlab⟩ := hm
  exact ⟨_, hlab⟩

theorem mem_quad_of {L : LetterRingLabels k} (hq : ∀ i, D.B.faceLabs (D.q i) = (L.quad i).map some)
    {i : Fin k} {v : ℕ} (h : some v ∈ D.B.faceLabs (D.fs ⟨i.1 + 2, by omega⟩)) : v ∈ L.quad i := by
  change some v ∈ D.B.faceLabs (D.q i) at h
  rw [hq i] at h
  obtain ⟨a, ha, he⟩ := List.mem_map.mp h
  exact Option.some.inj he ▸ ha

/-- **A switch is on a seam.** Let each flag of a cycle `Γ` be lifted from piece `pc c`. Where `Γ`
changes piece, from the flag at `sp` to the flag at `s`, the vertex `v` between them is a node of
both pieces. So it is an inner node of a seam of both, unless it is a corner. -/
theorem switch_seam {L : LetterRingLabels k} (hL : L.all.Nodup)
    (hq : ∀ i, D.B.faceLabs (D.q i) = (L.quad i).map some)
    {Γ : List (Fin D.fin.A.F)} (hΓ : D.fin.A.IsCycle Γ) (pc : Fin D.fin.A.F → Fin k)
    (hpc : ∀ c ∈ Γ, ∃ b, ¬ (D.P (pc c)).SameFace (D.g (pc c)) b ∧ c = (D.lp (pc c)).f b)
    {s sp : ℕ} (hs : s < Γ.length) (hsp : sp < Γ.length) (hnext : (sp + 1) % Γ.length = s)
    {v : ℕ} (hv : D.fin.A.lab Γ[s] = some v) (ha : ∀ j, v ≠ L.a j) (hb : ∀ j, v ≠ L.b j)
    (hsw : pc Γ[s] ≠ pc Γ[sp]) :
    ∃ j, v ∈ L.inR j ∧ (j = pc Γ[s] ∨ j = L.sc (pc Γ[s])) ∧
      (j = pc Γ[sp] ∨ j = L.sc (pc Γ[sp])) := by
  obtain ⟨b, hb_off, hb_eq⟩ := hpc _ (List.getElem_mem hs)
  obtain ⟨b', hb'_off, hb'_eq⟩ := hpc _ (List.getElem_mem hsp)
  have hlink := hΓ.2.2.2 ⟨sp, hsp⟩
  have hidx : Γ[(sp + 1) % Γ.length]'(Nat.mod_lt _ (by omega)) = Γ[s] := by
    congr 1
  simp only [Fin.getElem_fin] at hlink
  rw [hidx] at hlink
  have hlab0 : D.fin.A.lab (D.fin.A.t0 Γ[sp]) = some v :=
    (letterLab_eq_of_sameVertex D.fin.valid hlink).trans hv
  have hn1 : (D.P (pc Γ[s])).IsNode v := ⟨b, ((D.lp _).lab b hb_off).symm.trans (hb_eq ▸ hv)⟩
  have hn2 : (D.P (pc Γ[sp])).IsNode v := by
    refine ⟨(D.P _).t0 b', ?_⟩
    rw [← (D.lp _).lab _ ((D.lp _).U_t0 b' hb'_off), ← (D.lp _).t0 b' hb'_off, ← hb'_eq]
    exact hlab0
  have h1 := D.mem_quad_of hq (D.hnodesP _ _ v hsw hn1 hn2)
  have h2 := D.mem_quad_of hq (D.hnodesP _ _ v (Ne.symm hsw) hn2 hn1)
  exact L.quad_two hL hsw h1 h2 ha hb

/-- Where a cycle meets an inner node of seam `sc i`, its flags on both sides are lifted from
piece `i` or piece `sc i`. -/
theorem piece_at_seam {L : LetterRingLabels k} (hL : L.all.Nodup)
    (hsc_inj : Function.Injective L.sc) (hq : ∀ i, D.B.faceLabs (D.q i) = (L.quad i).map some)
    {q : Fin k} {i : Fin k} {v : ℕ} (hvR : v ∈ L.inR (L.sc i)) (hv : (D.P q).IsNode v) :
    q = i ∨ q = L.sc i := by
  have hvq : v ∈ L.quad i := LetterRingLabels.mem_quad.mpr (Or.inr (Or.inr (Or.inr (Or.inl hvR))))
  exact LetterRingLabels.quad_inR_sc hL hsc_inj hvR
    (D.mem_quad_of hq (D.hnodesB q v (D.node_of_quad hq hvq) hv))

/-- Filtering the switch vertices by a test on the labels keeps the switches of two sides alike,
when the two sides change together at every flag whose label passes the test. -/
theorem letter_filter_switchVerts {α : Type*} {Γ : List α} (hpos : 0 < Γ.length)
    (side₁ side₂ : α → Bool) (lab : α → Option ℕ) (P : ℕ → Bool)
    (h : ∀ (s : ℕ) (hs : s < Γ.length), P ((lab Γ[s]).getD 0) = true →
      (side₁ Γ[s] ≠ side₁ (Γ[(s + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)) ↔
        side₂ Γ[s] ≠ side₂ (Γ[(s + Γ.length - 1) % Γ.length]'(Nat.mod_lt _ hpos)))) :
    (switchVerts Γ side₁ lab).filter P = (switchVerts Γ side₂ lab).filter P := by
  simp only [switchVerts, hpos, ↓reduceDIte, List.filter_map, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro s hs
  rw [List.mem_range] at hs
  simp only [hs, ↓reduceDIte, Function.comp_apply]
  by_cases hP : P ((lab Γ[s]).getD 0) = true
  · rw [hP, Bool.true_and, Bool.true_and]
    exact decide_eq_decide.mpr (h s hs hP)
  · simp only [Bool.not_eq_true] at hP
    rw [hP, Bool.false_and, Bool.false_and]

/-- **The traces of the levels separate and nest.** Let `Γ l` be cycles of the child sphere,
with labelled flags, off the corners of the skeleton, and each flag lifted from a piece `pc l c`
off its sealing face on both sides. For each level `l` and seam `j`, let the cycle have an arc
from position `s₁` to position `s₂` that starts in the piece before seam `j`, ends in the piece
after it, meets no other seam inside, and holds all its nodes of seam `j`. Then each `Γ l`
separates the opening from the outside. Suppose also that the cycles have no common label, and for
`l < l'` some flag of `Γ l'` lies on a seam beyond all nodes of `Γ l` on it. Then the opening side
of `Γ l` lies in the opening side of `Γ l'`. -/
theorem ring_levels (L : LetterRingLabels k) (hL : L.all.Nodup) (hsc : ∀ i, L.sc i ≠ i)
    (hsc_inj : Function.Injective L.sc)
    (hq : ∀ i, D.B.faceLabs (D.q i) = (L.quad i).map some)
    {foL ftL : List ℕ} (hfo : D.B.faceLabs (D.fs 0) = foL.map some) (hfo_len : 2 ≤ foL.length)
    (hfo_mem : ∀ u ∈ foL, ∃ j, u = L.a j ∨ u ∈ L.inI j)
    (hft : D.B.faceLabs (D.fs 1) = ftL.map some) (hft_len : 2 ≤ ftL.length)
    (hft_mem : ∀ u ∈ ftL, L.IsOut u)
    {m : ℕ} (Γ : Fin m → List (Fin D.fin.A.F)) (hΓ : ∀ l, D.fin.A.IsCycle (Γ l))
    (hΓ_lab : ∀ l, ∀ c ∈ Γ l, ∃ v, D.fin.A.lab c = some v)
    (hcorner : ∀ l, ∀ c ∈ Γ l, ∀ j, D.fin.A.lab c ≠ some (L.a j) ∧ D.fin.A.lab c ≠ some (L.b j))
    (pc : Fin m → Fin D.fin.A.F → Fin k)
    (hpc : ∀ l, ∀ c ∈ Γ l, ∃ b, ¬ (D.P (pc l c)).SameFace (D.g (pc l c)) b ∧
      ¬ (D.P (pc l c)).SameFace (D.g (pc l c)) ((D.P (pc l c)).t2 b) ∧ c = (D.lp (pc l c)).f b)
    (harc : ∀ l j, ∃ (s₁ s₂ : ℕ) (h₁ : s₁ < (Γ l).length) (h₂ : s₂ < (Γ l).length),
      L.sc (pc l (Γ l)[s₁]) = j ∧ pc l (Γ l)[s₂] = j ∧
      ∀ d {v : ℕ},
        D.fin.A.lab ((Γ l)[(s₁ + d + 1) % (Γ l).length]'(Nat.mod_lt _ (hΓ l).1)) = some v →
        (d < (s₂ + (Γ l).length - s₁) % (Γ l).length → ∀ j', v ∈ L.inR j' → j' = j) ∧
        ((s₂ + (Γ l).length - s₁) % (Γ l).length ≤ d → d < (Γ l).length → v ∉ L.inR j))
    (hdisj : ∀ l l', l ≠ l' → ∀ c₁ ∈ Γ l, ∀ c₂ ∈ Γ l', D.fin.A.lab c₁ ≠ D.fin.A.lab c₂)
    (hwit : ∀ l l', l < l' → ∃ j, ∃ v ∈ L.inR j, (∃ c ∈ Γ l', D.fin.A.lab c = some v) ∧
      ∀ c ∈ Γ l, ∀ w, D.fin.A.lab c = some w → w ∈ L.inR j →
        (L.seam j).idxOf w ≤ (L.seam j).idxOf v) :
    (∀ l, ¬ D.fin.A.SameFaceSide (Γ l) D.fo D.ft) ∧
    ∀ l l', l < l' → ∀ z, D.fin.A.SameFaceSide (Γ l) z D.fo →
      D.fin.A.SameFaceSide (Γ l') z D.fo := by
  classical
  -- The test for piece `p` on a flag of `Γ l`.
  have hpcI : ∀ l, ∀ c ∈ Γ l, ∀ p, D.inPiece p c = decide (pc l c = p) := fun l c hc p => by
    obtain ⟨b, hb, -, hbe⟩ := hpc l c hc
    exact D.inPiece_eq ⟨b, hb, hbe⟩ p
  -- The switch vertices of seam `j`.
  let S : Fin m → Fin k → List ℕ := fun l j =>
    (switchVerts (Γ l) (D.inPiece j) D.fin.A.lab).filter fun v => decide (v ∈ L.inR j)
  have hS_sub : ∀ l j, ∀ v ∈ S l j, v ∈ L.inR j := fun l j v hv => by
    simpa using (List.mem_filter.mp hv).2
  -- Every switch vertex of piece `i` is on seam `i` or seam `sc i`.
  have hsw_seam : ∀ l i, ∀ v ∈ switchVerts (Γ l) (D.inPiece i) D.fin.A.lab,
      v ∈ L.inR i ∨ v ∈ L.inR (L.sc i) := by
    intro l i v hv
    have hpos := (hΓ l).1
    obtain ⟨s, hs, hne, hlv⟩ := (mem_switchVerts_iff hpos _ _ v).mp hv
    have hsp : (s + (Γ l).length - 1) % (Γ l).length < (Γ l).length := Nat.mod_lt _ hpos
    obtain ⟨w, hw⟩ := hΓ_lab l _ (List.getElem_mem hs)
    rw [hw, Option.getD_some] at hlv
    subst hlv
    have hmem := List.getElem_mem hs
    rw [hpcI l _ hmem, hpcI l _ (List.getElem_mem hsp)] at hne
    have hpc_ne : pc l (Γ l)[s] ≠ pc l (Γ l)[(s + (Γ l).length - 1) % (Γ l).length] :=
      fun h => hne (by rw [h])
    obtain ⟨j, hj, hj1, hj2⟩ := D.switch_seam hL hq (hΓ l) (pc l)
      (fun c hc => let ⟨b, hb, _, hbe⟩ := hpc l c hc; ⟨b, hb, hbe⟩) hs hsp
      (letter_next_prev hs) hw (fun j h => (hcorner l _ hmem j).1 (by rw [hw, h]))
      (fun j h => (hcorner l _ hmem j).2 (by rw [hw, h])) hpc_ne
    by_cases h1 : pc l (Γ l)[s] = i
    · rw [h1] at hj1
      rcases hj1 with rfl | rfl
      · exact Or.inl hj
      · exact Or.inr hj
    · have h2 : pc l (Γ l)[(s + (Γ l).length - 1) % (Γ l).length] = i := by
        by_contra h2
        apply hne
        simp [h1, h2]
      rw [h2] at hj2
      rcases hj2 with rfl | rfl
      · exact Or.inl hj
      · exact Or.inr hj
  -- The switches of seam `sc i` are the same for piece `i` and piece `sc i`.
  have hS_same : ∀ l i, (switchVerts (Γ l) (D.inPiece i) D.fin.A.lab).filter
      (fun v => decide (v ∈ L.inR (L.sc i))) = S l (L.sc i) := by
    intro l i
    have hpos := (hΓ l).1
    apply letter_filter_switchVerts hpos
    intro s hs hP
    have hsp : (s + (Γ l).length - 1) % (Γ l).length < (Γ l).length := Nat.mod_lt _ hpos
    obtain ⟨w, hw⟩ := hΓ_lab l _ (List.getElem_mem hs)
    rw [hw, Option.getD_some] at hP
    have hwR : w ∈ L.inR (L.sc i) := of_decide_eq_true hP
    have hmem := List.getElem_mem hs
    have hmem' := List.getElem_mem hsp
    -- the piece of the flag at `s`
    obtain ⟨b, hb, -, hbe⟩ := hpc l _ hmem
    have hx : pc l (Γ l)[s] = i ∨ pc l (Γ l)[s] = L.sc i :=
      D.piece_at_seam hL hsc_inj hq hwR ⟨b, ((D.lp _).lab b hb).symm.trans (hbe ▸ hw)⟩
    -- the piece of the flag before it
    obtain ⟨b', hb', -, hbe'⟩ := hpc l _ hmem'
    have hlink := (hΓ l).2.2.2 ⟨_, hsp⟩
    have hidx : (Γ l)[((s + (Γ l).length - 1) % (Γ l).length + 1) % (Γ l).length]'(Nat.mod_lt _
        (by omega)) = (Γ l)[s] := by
      congr 1
      exact letter_next_prev hs
    simp only [Fin.getElem_fin] at hlink
    rw [hidx] at hlink
    have hlab0 := (letterLab_eq_of_sameVertex D.fin.valid hlink).trans hw
    have hy : pc l (Γ l)[(s + (Γ l).length - 1) % (Γ l).length] = i ∨
        pc l (Γ l)[(s + (Γ l).length - 1) % (Γ l).length] = L.sc i := by
      refine D.piece_at_seam hL hsc_inj hq hwR ⟨(D.P _).t0 b', ?_⟩
      rw [← (D.lp _).lab _ ((D.lp _).U_t0 b' hb'), ← (D.lp _).t0 b' hb', ← hbe']
      exact hlab0
    rw [hpcI l _ hmem, hpcI l _ hmem', hpcI l _ hmem, hpcI l _ hmem']
    have hi := hsc i
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hx, hy, hi, Ne.symm hi]
  -- So the switch vertices of piece `i` are those of seam `sc i` and of seam `i`.
  have hSW : ∀ l i, (switchVerts (Γ l) (D.inPiece i) D.fin.A.lab).Perm (S l (L.sc i) ++ S l i) := by
    intro l i
    obtain ⟨_, _, _, _, _, _, _, _, _, hRR, _⟩ := LetterRingLabels.blocks hL
    rw [← hS_same l i]
    refine (List.filter_append_perm (fun v => decide (v ∈ L.inR (L.sc i))) _).symm.trans ?_
    refine List.Perm.append_left _ (List.Perm.of_eq (List.filter_congr fun v hv => ?_))
    rcases hsw_seam l i v hv with h | h
    · have : v ∉ L.inR (L.sc i) := fun h' => hsc i (hRR _ _ _ h' h)
      simp [h, this]
    · have : v ∉ L.inR i := fun h' => hsc i (hRR _ _ _ h h')
      simp [h, this]
  -- An odd number of switches on each seam, from the arc.
  have hS_odd : ∀ l j, (S l j).length % 2 = 1 := by
    intro l j
    obtain ⟨s₁, s₂, h₁, h₂, hsc₁, hpc₂, harc'⟩ := harc l j
    have hpos := (hΓ l).1
    have hpar := switchVerts_arc_parity hpos (D.inPiece j) D.fin.A.lab
      (fun v => decide (v ∈ L.inR j)) h₁ h₂
      (fun d hd hne => by
        have hs : (s₁ + d + 1) % (Γ l).length < (Γ l).length := Nat.mod_lt _ hpos
        have hsp : (s₁ + d) % (Γ l).length < (Γ l).length := Nat.mod_lt _ hpos
        have hmem := List.getElem_mem hs
        obtain ⟨w, hw⟩ := hΓ_lab l _ hmem
        rw [hw, Option.getD_some]
        rw [hpcI l _ hmem, hpcI l _ (List.getElem_mem hsp)] at hne
        have hpc_ne : pc l ((Γ l)[(s₁ + d + 1) % (Γ l).length]) ≠
            pc l ((Γ l)[(s₁ + d) % (Γ l).length]) := fun h => hne (by rw [h])
        obtain ⟨j', hj', -, -⟩ := D.switch_seam hL hq (hΓ l) (pc l)
          (fun c hc => let ⟨b, hb, _, hbe⟩ := hpc l c hc; ⟨b, hb, hbe⟩) hs hsp
          (by rw [Nat.mod_add_mod]) hw (fun j h => (hcorner l _ hmem j).1 (by rw [hw, h]))
          (fun j h => (hcorner l _ hmem j).2 (by rw [hw, h])) hpc_ne
        rw [(harc' d hw).1 hd j' hj'] at hj'
        exact decide_eq_true hj')
      (fun d hd hdl _ => by
        have hs : (s₁ + d + 1) % (Γ l).length < (Γ l).length := Nat.mod_lt _ hpos
        obtain ⟨w, hw⟩ := hΓ_lab l _ (List.getElem_mem hs)
        rw [hw, Option.getD_some]
        exact decide_eq_false ((harc' d hw).2 hd hdl))
    have hne₁ : pc l (Γ l)[s₁] ≠ j := fun h => hsc _ (h ▸ hsc₁)
    rw [hpcI l _ (List.getElem_mem h₁), hpcI l _ (List.getElem_mem h₂), hpc₂,
      xorParity_eq_filter_mod2] at hpar
    simp only [hne₁, decide_true, decide_false, Bool.false_xor, decide_eq_true_eq] at hpar
    exact hpar
  -- The coloring of each level.
  have hcol : ∀ l, ∃ col : Fin D.fin.A.F → Bool,
      (∀ z, D.fin.A.SameFace D.fo z → col z = false) ∧
      (∀ z, D.fin.A.SameFace D.ft z → col z = true) ∧
      (∀ a b, D.fin.A.SameFaceSide (Γ l) a b → col a = col b) ∧
      ∀ j, ∀ v ∈ L.inR j, (∀ c ∈ Γ l, D.fin.A.lab c ≠ some v) → ∀ z, D.fin.A.lab z = some v →
        col z = xorParity (fun w => decide ((L.seam j).idxOf w ≤ (L.seam j).idxOf v)) (S l j) := by
    intro l
    refine D.ring_color L hL hq hfo hfo_len hfo_mem hft hft_len hft_mem (hΓ l) (hΓ_lab l)
      (fun i => ?_) (fun i => ?_) (fun i c hc hin => ?_) (S l) (hS_sub l) (hS_odd l) (hSW l)
    · obtain ⟨_, s₂, _, h₂, _, hpc₂, _⟩ := harc l i
      exact ⟨_, List.getElem_mem h₂, by rw [hpcI l _ (List.getElem_mem h₂), hpc₂]; simp⟩
    · obtain ⟨s₁, _, h₁, _, hsc₁, _, _⟩ := harc l i
      have hne₁ : pc l (Γ l)[s₁] ≠ i := fun h => hsc _ (h ▸ hsc₁)
      exact ⟨_, List.getElem_mem h₁, by rw [hpcI l _ (List.getElem_mem h₁)]; simp [hne₁]⟩
    · obtain ⟨b, hb, hb2, hbe⟩ := hpc l c hc
      rw [hpcI l c hc] at hin
      have hi : pc l c = i := of_decide_eq_true hin
      subst hi
      exact ⟨b, hb, hb2, hbe⟩
  refine ⟨fun l => ?_, fun l l' hll z hz => ?_⟩
  · obtain ⟨col, hO, hT, hside, -⟩ := hcol l
    exact D.ring_sep hO hT hside
  · obtain ⟨col, hO, hT, hside, hseam⟩ := hcol l
    have hne : l ≠ l' := ne_of_lt hll
    obtain ⟨j, v, hvR, ⟨c₂, hc₂, hc₂v⟩, hidx⟩ := hwit l l' hll
    have hoff : ∀ c ∈ Γ l, D.fin.A.lab c ≠ some v := fun c hc h =>
      hdisj l l' hne c hc c₂ hc₂ (h.trans hc₂v.symm)
    have hc₂col : col c₂ = true := by
      rw [hseam j v hvR hoff c₂ hc₂v]
      rw [xorParity_true (fun w hw => ?_)]
      · exact decide_eq_true (hS_odd l j)
      · have hwR := hS_sub l j w hw
        have hw' := (List.mem_filter.mp hw).1
        obtain ⟨s, hs, -, hlw⟩ := (mem_switchVerts_iff (hΓ l).1 _ _ w).mp hw'
        obtain ⟨u, hu⟩ := hΓ_lab l _ (List.getElem_mem hs)
        rw [hu, Option.getD_some] at hlw
        subst hlw
        exact decide_eq_true (hidx _ (List.getElem_mem hs) u hu hwR)
    exact D.ring_nested (hΓ l) (hΓ l') (hΓ_lab l) (hΓ_lab l') (hdisj l l' hne) hO hT hside hc₂
      hc₂col z hz

/-- **`ring_levels` in the order of the level cycles.** The same as `ring_levels`, but each arc
runs from a flag `b` in the piece after seam `j` to a flag `a` in the piece before it: the
traces go around the cycle the other way. Then `ring_levels` applies to the reversed traces,
which have the same labels and the same sides. -/
theorem ring_levels_rev (L : LetterRingLabels k) (hL : L.all.Nodup) (hsc : ∀ i, L.sc i ≠ i)
    (hsc_inj : Function.Injective L.sc)
    (hq : ∀ i, D.B.faceLabs (D.q i) = (L.quad i).map some)
    {foL ftL : List ℕ} (hfo : D.B.faceLabs (D.fs 0) = foL.map some) (hfo_len : 2 ≤ foL.length)
    (hfo_mem : ∀ u ∈ foL, ∃ j, u = L.a j ∨ u ∈ L.inI j)
    (hft : D.B.faceLabs (D.fs 1) = ftL.map some) (hft_len : 2 ≤ ftL.length)
    (hft_mem : ∀ u ∈ ftL, L.IsOut u)
    {m : ℕ} (Γ : Fin m → List (Fin D.fin.A.F)) (hΓ : ∀ l, D.fin.A.IsCycle (Γ l))
    (hΓ_lab : ∀ l, ∀ c ∈ Γ l, ∃ v, D.fin.A.lab c = some v)
    (hcorner : ∀ l, ∀ c ∈ Γ l, ∀ j, D.fin.A.lab c ≠ some (L.a j) ∧ D.fin.A.lab c ≠ some (L.b j))
    (pc : Fin m → Fin D.fin.A.F → Fin k)
    (hpc : ∀ l, ∀ c ∈ Γ l, ∃ b, ¬ (D.P (pc l c)).SameFace (D.g (pc l c)) b ∧
      ¬ (D.P (pc l c)).SameFace (D.g (pc l c)) ((D.P (pc l c)).t2 b) ∧ c = (D.lp (pc l c)).f b)
    (harc : ∀ l j, ∃ (b a : ℕ) (hb : b < (Γ l).length) (ha : a < (Γ l).length),
      pc l (Γ l)[b] = j ∧ L.sc (pc l (Γ l)[a]) = j ∧
      ∀ d {v : ℕ},
        D.fin.A.lab ((Γ l)[(b + d + 1) % (Γ l).length]'(Nat.mod_lt _ (hΓ l).1)) = some v →
        (d < (a + (Γ l).length - b) % (Γ l).length → ∀ j', v ∈ L.inR j' → j' = j) ∧
        ((a + (Γ l).length - b) % (Γ l).length ≤ d → d < (Γ l).length → v ∉ L.inR j))
    (hdisj : ∀ l l', l ≠ l' → ∀ c₁ ∈ Γ l, ∀ c₂ ∈ Γ l', D.fin.A.lab c₁ ≠ D.fin.A.lab c₂)
    (hwit : ∀ l l', l < l' → ∃ j, ∃ v ∈ L.inR j, (∃ c ∈ Γ l', D.fin.A.lab c = some v) ∧
      ∀ c ∈ Γ l, ∀ w, D.fin.A.lab c = some w → w ∈ L.inR j →
        (L.seam j).idxOf w ≤ (L.seam j).idxOf v) :
    (∀ l, ¬ D.fin.A.SameFaceSide (Γ l) D.fo D.ft) ∧
    ∀ l l', l < l' → ∀ z, D.fin.A.SameFaceSide (Γ l) z D.fo →
      D.fin.A.SameFaceSide (Γ l') z D.fo := by
  have hA := D.fin.valid
  -- A flag of a reversed trace carries the label of a flag of the trace.
  have hrev : ∀ l, ∀ z ∈ D.fin.A.reverseCycle (Γ l), ∃ c ∈ Γ l, D.fin.A.lab c = D.fin.A.lab z :=
    fun l z hz => (letter_rev_lab hA (hΓ l) _).mp ⟨z, hz, rfl⟩
  -- Undoing the reversal of a flag.
  have hback : ∀ x, D.fin.A.t0 (D.fin.A.t2 (D.fin.A.t2 (D.fin.A.t0 x))) = x := fun x => by
    rw [hA.1.t2_t2, hA.1.t0_t0]
  -- A reversed flag of piece `p` is a flag of piece `p`.
  have hflip : ∀ (p : Fin k) (b : Fin (D.P p).F), ¬ (D.P p).SameFace (D.g p) b →
      ¬ (D.P p).SameFace (D.g p) ((D.P p).t2 b) → ∃ b', ¬ (D.P p).SameFace (D.g p) b' ∧
        ¬ (D.P p).SameFace (D.g p) ((D.P p).t2 b') ∧
        D.fin.A.t2 (D.fin.A.t0 ((D.lp p).f b)) = (D.lp p).f b' := by
    intro p b hb1 hb2
    have hU := (D.lp p).U_t0
    refine ⟨(D.P p).t2 ((D.P p).t0 b), ?_, ?_, ?_⟩
    · rw [← ((D.hP p).1).t0_t2]; exact hU _ hb2
    · rw [((D.hP p).1).t2_t2]; exact hU _ hb1
    · rw [(D.lp p).t0 b hb1, (D.lp p).t2 _ (hU _ hb1)
        (by rw [← ((D.hP p).1).t0_t2]; exact hU _ hb2)]
  obtain ⟨h1, h2⟩ := D.ring_levels L hL hsc hsc_inj hq hfo hfo_len hfo_mem hft hft_len hft_mem
    (fun l => D.fin.A.reverseCycle (Γ l)) (fun l => Map.reverseCycle_isCycle hA.1 (hΓ l))
    (fun l c hc => by
      obtain ⟨c', hc', he⟩ := hrev l c hc
      obtain ⟨v, hv⟩ := hΓ_lab l c' hc'
      exact ⟨v, he ▸ hv⟩)
    (fun l c hc j => by
      obtain ⟨c', hc', he⟩ := hrev l c hc
      rw [← he]
      exact hcorner l c' hc' j)
    (fun l z => pc l (D.fin.A.t0 (D.fin.A.t2 z)))
    (fun l z hz => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      rw [hback]
      obtain ⟨b, hb1, hb2, hxb⟩ := hpc l x (List.mem_reverse.mp hx)
      have key := hflip (pc l x) b hb1 hb2
      rw [← hxb] at key
      exact key)
    (fun l j => by
      obtain ⟨b, a, hb, ha, hpb, hpa, hlab⟩ := harc l j
      have hlen := Map.reverseCycle_length D.fin.A.toMap (Γ l)
      have hpos := (hΓ l).1
      refine ⟨(Γ l).length - 1 - a, (Γ l).length - 1 - b, by omega, by omega, ?_, ?_, ?_⟩
      · simp only [Map.reverseCycle_getElem _ _ _ (by omega : (Γ l).length - 1 - a < (Γ l).length),
          hback, show (Γ l).length - 1 - ((Γ l).length - 1 - a) = a by omega]
        exact hpa
      · simp only [Map.reverseCycle_getElem _ _ _ (by omega : (Γ l).length - 1 - b < (Γ l).length),
          hback, show (Γ l).length - 1 - ((Γ l).length - 1 - b) = b by omega]
        exact hpb
      intro d v hv
      rw [letter_rev_lab_at hA (hΓ l)] at hv
      simp only [hlen] at hv ⊢
      -- The run length is the same both ways.
      have hrun : ((Γ l).length - 1 - b + (Γ l).length - ((Γ l).length - 1 - a)) %
          (Γ l).length = (a + (Γ l).length - b) % (Γ l).length := by
        rw [show (Γ l).length - 1 - b + (Γ l).length - ((Γ l).length - 1 - a) =
          a + (Γ l).length - b by omega]
      rw [hrun]
      -- The place of the label from `b`.
      have hd : d < (Γ l).length →
          ((Γ l).length - 1 - ((Γ l).length - 1 - a + d + 1) % (Γ l).length + 1) % (Γ l).length =
            (b + ((a + (Γ l).length - b) % (Γ l).length + (Γ l).length - 1 - d) % (Γ l).length +
              1) % (Γ l).length := fun hd => (letter_rev_idx ha hb hd).1
      refine ⟨fun hdA => ?_, fun hAd hdn => ?_⟩
      · have hdn : d < (Γ l).length := lt_of_lt_of_le hdA (Nat.mod_lt _ hpos).le
        simp only [hd hdn] at hv
        exact (hlab _ hv).1 ((letter_rev_idx ha hb hdn).2.1 hdA)
      · simp only [hd hdn] at hv
        exact (hlab _ hv).2 ((letter_rev_idx ha hb hdn).2.2 hAd) (Nat.mod_lt _ hpos))
    (fun l l' hll c₁ hc₁ c₂ hc₂ => by
      obtain ⟨c₁', hc₁', he₁⟩ := hrev l c₁ hc₁
      obtain ⟨c₂', hc₂', he₂⟩ := hrev l' c₂ hc₂
      rw [← he₁, ← he₂]
      exact hdisj l l' hll c₁' hc₁' c₂' hc₂')
    (fun l l' hll => by
      obtain ⟨j, v, hv, ⟨c, hc, hcv⟩, hall⟩ := hwit l l' hll
      refine ⟨j, v, hv, (letter_rev_lab hA (hΓ l') _).mpr ⟨c, hc, hcv⟩, fun c' hc' w hw hwR => ?_⟩
      obtain ⟨c'', hc'', he⟩ := hrev l c' hc'
      exact hall c'' hc'' w (he.trans hw) hwR)
  refine ⟨fun l => ?_, fun l l' hll z hz => ?_⟩
  · have := h1 l
    rwa [Map.reverseCycle_sameFaceSide_iff] at this
  · have := h2 l l' hll z (by rwa [Map.reverseCycle_sameFaceSide_iff])
    rwa [Map.reverseCycle_sameFaceSide_iff] at this

end LetterRingData

end

end MinorDecomp
