module

public import MinorDecomp.Nest.Lemma107LetterRunColor
public import MinorDecomp.Nest.Lemma107LetterArc
import Mathlib.Data.List.GetD
import all MinorDecomp.Nest.PlanarCyclesMixed
import MinorDecomp.Wram.FastArithHook

/-!
# The sides of a cycle that runs around the cycle of pieces

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) needs that each trace `Γ_i`
separates the opening from the outside, and that the traces are nested. For a letter, the child
sphere is a cycle of pieces pasted into a prism skeleton (`LetterRingData`), and `Γ_i` goes once
around the cycle. It crosses each seam between two pieces, maybe back and forth many times near
the boundaries, but an odd number of times in all.

We color each piece with the coloring for several chords (`piece_color`). Next to the sealing
face of a piece, the color at a corner is the parity of the switch vertices up to that corner. We
then glue the pieces with a rule on the labels of the skeleton (`LetterRingLabels.inner`): along
a seam the color is the parity of the switch vertices of the seam up to that point, on the
opening it is `false`, on the outside `true`. The two pieces at a seam agree on it, since the
switch count of the other seam of a piece is odd (`quad_seal`). The result (`ring_color`) is a
coloring of the child sphere that is constant on each side of `Γ`, with the opening and the
outside of different colors.
-/

namespace MinorDecomp

@[expose] public section

/-- The parity of the elements that fail a test. -/
theorem letter_xorParity_not {α : Type*} (p : α → Bool) (l : List α) :
    xorParity (fun v => !p v) l = xor (decide (l.length % 2 = 1)) (xorParity p l) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [xorParity_cons, xorParity_cons, ih, List.length_cons]
    have h : decide ((tl.length + 1) % 2 = 1) = !decide (tl.length % 2 = 1) := by
      rcases Nat.mod_two_eq_zero_or_one tl.length with h | h <;> simp [h, Nat.add_mod]
    rw [h]
    cases p a <;> cases decide (tl.length % 2 = 1) <;> cases xorParity p tl <;> rfl

/-- An entry of a list in its middle block. -/
theorem letter_getElem_block {α : Type*} {Q A B C : List α} (hQ : Q = A ++ B ++ C) {p : ℕ}
    (hp : A.length ≤ p) (hpB : p < A.length + B.length) (h : p < Q.length) :
    Q[p] = B[p - A.length]'(by omega) := by
  subst hQ
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right hp]

/-- The labels of a simple face are distinct. -/
theorem letterFaceLabs_nodup {M : NodeMap} (hM : M.IsValid) {x : Fin M.F}
    (hS : M.IsSimpleFace x) {Q : List ℕ} (hQ : M.faceLabs x = Q.map some) : Q.Nodup := by
  have hL := letterFaceLength_eq hQ
  rw [List.nodup_iff_injective_get]
  intro p q hpq
  have hp := letterLab_faceStep hM hQ p.1
  have hq := letterLab_faceStep hM hQ q.1
  rw [Nat.mod_eq_of_lt p.2, List.getD_eq_getElem _ _ p.2] at hp
  rw [Nat.mod_eq_of_lt q.2, List.getD_eq_getElem _ _ q.2] at hq
  have hpq' : Q[p.1] = Q[q.1] := hpq
  rw [hpq'] at hp
  have hv := hM.2.2 _ _ _ hp hq
  have := hS.2 ⟨p.1, by rw [hL]; exact p.2⟩ ⟨q.1, by rw [hL]; exact q.2⟩ hv
  have h' := congrArg Fin.val this
  exact Fin.ext h'

/-- The two ends of an edge of a face with distinct labels are two distinct labels of the face. -/
theorem letterFace_edge_labs {M : NodeMap} (hM : M.IsValid) {x : Fin M.F} {Λ : List ℕ}
    (hΛ : M.faceLabs x = Λ.map some) (hnd : Λ.Nodup) (hlen : 2 ≤ Λ.length) {a : Fin M.F}
    (ha : M.SameFace x a) :
    ∃ u w, u ∈ Λ ∧ w ∈ Λ ∧ u ≠ w ∧ M.lab a = some u ∧ M.lab (M.t0 a) = some w := by
  have hL := letterFaceLength_eq hΛ
  obtain ⟨m, hm, bb, rfl⟩ := exists_letterFaceFlag hM.1 ha
  rw [hL] at hm
  have h1 := letterLab_faceStep hM hΛ m
  have h2 := letterLab_t0_faceStep hM hΛ m
  have hm1 : (m + 1) % Λ.length < Λ.length := Nat.mod_lt _ (by omega)
  rw [Nat.mod_eq_of_lt hm, List.getD_eq_getElem _ _ hm] at h1
  rw [List.getD_eq_getElem _ _ hm1] at h2
  have hne : Λ[m] ≠ Λ[(m + 1) % Λ.length] := by
    intro h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    rcases Nat.lt_or_ge (m + 1) Λ.length with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at this; omega
    · rw [show m + 1 = Λ.length by omega, Nat.mod_self] at this; omega
  cases bb
  · exact ⟨_, _, List.getElem_mem _, List.getElem_mem _, hne, h1, h2⟩
  · refine ⟨_, _, List.getElem_mem _, List.getElem_mem _, Ne.symm hne, h2, ?_⟩
    change M.lab (M.t0 (M.t0 (M.faceStep^[m] x))) = _
    rw [hM.1.t0_t0]
    exact h1

/-- Both ends of every edge of a labelled cycle carry labels of the cycle. -/
theorem letterCycle_labV {M : NodeMap} (hM : M.IsValid) {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, M.lab c = some v) :
    ∀ c ∈ Γ, (∃ u ∈ {u | ∃ c ∈ Γ, M.lab c = some u}, M.lab c = some u) ∧
      ∃ u ∈ {u | ∃ c ∈ Γ, M.lab c = some u}, M.lab (M.t0 c) = some u := by
  intro c hc
  obtain ⟨u, hu⟩ := hΓ_lab c hc
  refine ⟨⟨u, ⟨c, hc, hu⟩, hu⟩, ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hc
  have hlink := hΓ.2.2.2 ⟨t, ht⟩
  have hmem : Γ[(t + 1) % Γ.length]'(Nat.mod_lt _ (by omega)) ∈ Γ := List.getElem_mem _
  obtain ⟨u', hu'⟩ := hΓ_lab _ hmem
  exact ⟨u', ⟨_, hmem, hu'⟩, (letterLab_eq_of_sameVertex hM hlink).trans hu'⟩

/-- The labels of a cycle skeleton with `k` pieces, as in `letterRing4Skeleton`. Piece `i` lies
between seam `i` and seam `sc i`. -/
structure LetterRingLabels (k : ℕ) where
  /-- The next seam. -/
  sc : Fin k → Fin k
  /-- The corners on the opening. -/
  a : Fin k → ℕ
  /-- The corners on the outside. -/
  b : Fin k → ℕ
  /-- The nodes inside the edges of the opening. -/
  inI : Fin k → List ℕ
  /-- The nodes inside the edges of the outside. -/
  inO : Fin k → List ℕ
  /-- The nodes inside the seams. -/
  inR : Fin k → List ℕ

namespace LetterRingLabels

variable {k : ℕ} (L : LetterRingLabels k)

/-- The labels of the quadrilateral of piece `i`, read from `a i`. -/
def quad (i : Fin k) : List ℕ :=
  [L.a i] ++ L.inI i ++ [L.a (L.sc i)] ++ L.inR (L.sc i) ++ [L.b (L.sc i)] ++ (L.inO i).reverse ++
    [L.b i] ++ (L.inR i).reverse

/-- The labels of seam `j`, from `a j` to `b j`. -/
def seam (j : Fin k) : List ℕ := [L.a j] ++ L.inR j ++ [L.b j]

/-- All labels of the skeleton. -/
def all : List ℕ :=
  (List.finRange k).map L.a ++ (List.finRange k).map L.b ++ (List.finRange k).flatMap L.inI ++
    (List.finRange k).flatMap L.inO ++ (List.finRange k).flatMap L.inR

/-- A label on the outside: a corner `b j` or a node of `inO j`. -/
def IsOut (u : ℕ) : Prop := ∃ j, u = L.b j ∨ u ∈ L.inO j

/-- Being on the outside is decidable. -/
instance (u : ℕ) : Decidable (L.IsOut u) := by unfold IsOut; infer_instance

/-- **The colors next to the skeleton.** Next to an edge of seam `j` from `u` to `w`, the parity
of the switch vertices `S j` up to the nearer of `u` and `w`. Next to any other edge, `true` on
the outside and `false` on the opening. -/
def inner (S : Fin k → List ℕ) : Option ℕ → Option ℕ → Bool
  | some u, some w =>
    match (List.finRange k).find? (fun j => decide (u ∈ L.seam j ∧ w ∈ L.seam j)) with
    | some j => xorParity (fun v => decide ((L.seam j).idxOf v ≤
        min ((L.seam j).idxOf u) ((L.seam j).idxOf w))) (S j)
    | none => decide (L.IsOut u)
  | _, _ => false

variable {L}

/-- The five kinds of labels of a skeleton with distinct labels are disjoint. -/
theorem blocks (hL : L.all.Nodup) :
    (∀ j j', L.a j = L.a j' → j = j') ∧ (∀ j j', L.b j = L.b j' → j = j') ∧
    (∀ j j', L.a j ≠ L.b j') ∧
    (∀ j j' u, u ∈ L.inI j' → L.a j ≠ u ∧ L.b j ≠ u) ∧
    (∀ j j' u, u ∈ L.inO j' → L.a j ≠ u ∧ L.b j ≠ u) ∧
    (∀ j j' u, u ∈ L.inR j' → L.a j ≠ u ∧ L.b j ≠ u) ∧
    (∀ j j' u, u ∈ L.inI j → u ∉ L.inO j') ∧ (∀ j j' u, u ∈ L.inI j → u ∉ L.inR j') ∧
    (∀ j j' u, u ∈ L.inO j → u ∉ L.inR j') ∧
    (∀ j j' u, u ∈ L.inR j → u ∈ L.inR j' → j = j') ∧ (∀ j, (L.inR j).Nodup) := by
  unfold all at hL
  simp only [List.nodup_append, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_finRange, true_and] at hL
  obtain ⟨⟨⟨⟨hA, hB, hAB⟩, hC, hABC⟩, hD, hABCD⟩, hE, hABCDE⟩ := hL
  have hE' := List.nodup_flatMap.mp hE
  refine ⟨fun j j' h => List.inj_on_of_nodup_map hA (List.mem_finRange j) (List.mem_finRange j') h,
    fun j j' h => List.inj_on_of_nodup_map hB (List.mem_finRange j) (List.mem_finRange j') h,
    fun j j' => hAB _ ⟨j, rfl⟩ _ ⟨j', rfl⟩,
    fun j j' u hu => ⟨hABC _ (Or.inl ⟨j, rfl⟩) u ⟨j', hu⟩, hABC _ (Or.inr ⟨j, rfl⟩) u ⟨j', hu⟩⟩,
    fun j j' u hu => ⟨hABCD _ (Or.inl (Or.inl ⟨j, rfl⟩)) u ⟨j', hu⟩,
      hABCD _ (Or.inl (Or.inr ⟨j, rfl⟩)) u ⟨j', hu⟩⟩,
    fun j j' u hu => ⟨hABCDE _ (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))) u ⟨j', hu⟩,
      hABCDE _ (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))) u ⟨j', hu⟩⟩,
    fun j j' u hu hu' => hABCD u (Or.inr ⟨j, hu⟩) u ⟨j', hu'⟩ rfl,
    fun j j' u hu hu' => hABCDE u (Or.inl (Or.inr ⟨j, hu⟩)) u ⟨j', hu'⟩ rfl,
    fun j j' u hu hu' => hABCDE u (Or.inr ⟨j, hu⟩) u ⟨j', hu'⟩ rfl, ?_,
    fun j => hE'.1 j (List.mem_finRange j)⟩
  intro j j' u hu hu'
  by_contra hne
  have : Std.Symm (Function.onFun List.Disjoint L.inR) := ⟨fun _ _ h => h.symm⟩
  exact hE'.2.forall (List.mem_finRange j) (List.mem_finRange j') hne hu hu'

/-- A label is on at most one seam. -/
theorem seam_unique (hL : L.all.Nodup) {u : ℕ} {j j' : Fin k} (h : u ∈ L.seam j)
    (h' : u ∈ L.seam j') : j = j' := by
  obtain ⟨ha, hb, hab, _, _, hR, _, _, _, hRR, _⟩ := blocks hL
  simp only [seam, List.mem_append, List.mem_singleton] at h h'
  rcases h with (rfl | h) | rfl <;> rcases h' with (h' | h') | h'
  · exact ha _ _ h'
  · exact absurd rfl ((hR j j' _ h').1)
  · exact absurd h' (hab _ _)
  · exact absurd h'.symm ((hR j' j _ h).1)
  · exact hRR _ _ _ h h'
  · exact absurd h'.symm ((hR j' j _ h).2)
  · exact absurd h'.symm (hab _ _)
  · exact absurd rfl ((hR j j' _ h').2)
  · exact hb _ _ h'

/-- A node of an edge of the opening is on no seam. -/
theorem inI_not_seam (hL : L.all.Nodup) {u : ℕ} {i j : Fin k} (hu : u ∈ L.inI i) :
    u ∉ L.seam j := by
  obtain ⟨_, _, _, hI, _, _, _, hIR, _, _, _⟩ := blocks hL
  simp only [seam, List.mem_append, List.mem_singleton]
  rintro ((h | h) | h)
  · exact (hI j i u hu).1 h.symm
  · exact hIR i j u hu h
  · exact (hI j i u hu).2 h.symm

/-- A node of an edge of the outside is on no seam. -/
theorem inO_not_seam (hL : L.all.Nodup) {u : ℕ} {i j : Fin k} (hu : u ∈ L.inO i) :
    u ∉ L.seam j := by
  obtain ⟨_, _, _, _, hO, _, _, _, hOR, _, _⟩ := blocks hL
  simp only [seam, List.mem_append, List.mem_singleton]
  rintro ((h | h) | h)
  · exact (hO j i u hu).1 h.symm
  · exact hOR i j u hu h
  · exact (hO j i u hu).2 h.symm

/-- A corner of the opening is not on the outside. -/
theorem a_not_out (hL : L.all.Nodup) (i : Fin k) : ¬ L.IsOut (L.a i) := by
  obtain ⟨_, _, hab, _, hO, _, _, _, _, _, _⟩ := blocks hL
  rintro ⟨j, h | h⟩
  · exact hab _ _ h
  · exact (hO i j _ h).1 rfl

/-- A node of an edge of the opening is not on the outside. -/
theorem inI_not_out (hL : L.all.Nodup) {u : ℕ} {i : Fin k} (hu : u ∈ L.inI i) :
    ¬ L.IsOut u := by
  obtain ⟨_, _, _, hI, _, _, hIO, _, _, _, _⟩ := blocks hL
  rintro ⟨j, h | h⟩
  · exact (hI j i u hu).2 h.symm
  · exact hIO i j u hu h

/-- The corner `a i` is only on seam `i`. -/
theorem a_mem_seam (hL : L.all.Nodup) {i j : Fin k} (h : L.a i ∈ L.seam j) : j = i :=
  seam_unique hL h (by simp [seam])

/-- The corner `b i` is only on seam `i`. -/
theorem b_mem_seam (hL : L.all.Nodup) {i j : Fin k} (h : L.b i ∈ L.seam j) : j = i :=
  seam_unique hL h (by simp [seam])

/-- The labels of a seam are distinct. -/
theorem seam_nodup (hL : L.all.Nodup) (j : Fin k) : (L.seam j).Nodup := by
  obtain ⟨_, _, hab, _, _, hR, _, _, _, _, hRn⟩ := blocks hL
  simp only [seam, List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_self, List.mem_singleton, true_and, List.mem_append]
  refine ⟨⟨hRn j, fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩
  · subst hx; exact (hR j j y hy).1
  · subst hy
    rcases hx with hx | hx
    · subst hx; exact hab j j
    · exact fun h => (hR j j x hx).2 h.symm

/-- A seam has its inner nodes and two corners. -/
theorem seam_length (j : Fin k) : (L.seam j).length = (L.inR j).length + 2 := by
  simp [seam]

/-- An inner node of a seam is strictly between its corners. -/
theorem idxOf_seam_inR (hL : L.all.Nodup) {v : ℕ} {j : Fin k} (hv : v ∈ L.inR j) :
    1 ≤ (L.seam j).idxOf v ∧ (L.seam j).idxOf v ≤ (L.inR j).length := by
  obtain ⟨_, _, _, _, _, hR, _, _, _, _, _⟩ := blocks hL
  have hne : L.a j ≠ v := (hR j j v hv).1
  unfold seam
  rw [List.singleton_append, List.cons_append, List.idxOf_cons_ne _ hne,
    List.idxOf_append_of_mem hv]
  have := List.idxOf_lt_length_of_mem hv
  omega


/-- The rule along a seam. -/
theorem inner_seam (hL : L.all.Nodup) (S : Fin k → List ℕ) {u w : ℕ} {j : Fin k}
    (hu : u ∈ L.seam j) (hw : w ∈ L.seam j) :
    L.inner S (some u) (some w) = xorParity (fun v => decide ((L.seam j).idxOf v ≤
      min ((L.seam j).idxOf u) ((L.seam j).idxOf w))) (S j) := by
  have hfind : (List.finRange k).find? (fun j => decide (u ∈ L.seam j ∧ w ∈ L.seam j)) =
      some j := by
    cases h : (List.finRange k).find? (fun j => decide (u ∈ L.seam j ∧ w ∈ L.seam j)) with
    | none =>
      exact absurd (by simp [hu, hw]) (List.find?_eq_none.mp h j (List.mem_finRange j))
    | some j' =>
      have h' := List.find?_some h
      simp only [decide_eq_true_eq] at h'
      rw [seam_unique hL h'.1 hu]
  simp only [inner, hfind]

/-- The rule off the seams. -/
theorem inner_none (S : Fin k → List ℕ) {u w : ℕ} (h : ∀ j, ¬ (u ∈ L.seam j ∧ w ∈ L.seam j)) :
    L.inner S (some u) (some w) = decide (L.IsOut u) := by
  have hfind : (List.finRange k).find? (fun j => decide (u ∈ L.seam j ∧ w ∈ L.seam j)) =
      none := List.find?_eq_none.mpr fun j _ => by simpa using h j
  simp only [inner, hfind]

/-- Two distinct labels on the opening are not on one seam. -/
theorem not_seam_of_in (hL : L.all.Nodup) {u w : ℕ}
    (hu : ∃ i, u = L.a i ∨ u ∈ L.inI i) (hw : ∃ i, w = L.a i ∨ w ∈ L.inI i) (huw : u ≠ w)
    (j : Fin k) : ¬ (u ∈ L.seam j ∧ w ∈ L.seam j) := by
  rintro ⟨hju, hjw⟩
  obtain ⟨i, rfl | hi⟩ := hu
  · obtain ⟨i', rfl | hi'⟩ := hw
    · rw [← a_mem_seam hL hju, ← a_mem_seam hL hjw] at huw
      exact huw rfl
    · exact inI_not_seam hL hi' hjw
  · exact inI_not_seam hL hi hju

/-- Two distinct labels on the outside are not on one seam. -/
theorem not_seam_of_out (hL : L.all.Nodup) {u w : ℕ} (hu : L.IsOut u) (hw : L.IsOut w)
    (huw : u ≠ w) (j : Fin k) : ¬ (u ∈ L.seam j ∧ w ∈ L.seam j) := by
  rintro ⟨hju, hjw⟩
  obtain ⟨i, rfl | hi⟩ := hu
  · obtain ⟨i', rfl | hi'⟩ := hw
    · rw [← b_mem_seam hL hju, ← b_mem_seam hL hjw] at huw
      exact huw rfl
    · exact inO_not_seam hL hi' hjw
  · exact inO_not_seam hL hi hju

/-- The rule on the opening gives `false`. -/
theorem inner_in (hL : L.all.Nodup) (S : Fin k → List ℕ) {u w : ℕ}
    (hu : ∃ i, u = L.a i ∨ u ∈ L.inI i) (hw : ∃ i, w = L.a i ∨ w ∈ L.inI i) (huw : u ≠ w) :
    L.inner S (some u) (some w) = false := by
  rw [inner_none S (not_seam_of_in hL hu hw huw), decide_eq_false_iff_not]
  obtain ⟨i, rfl | hi⟩ := hu
  · exact a_not_out hL i
  · exact inI_not_out hL hi

/-- The rule on the outside gives `true`. -/
theorem inner_out (hL : L.all.Nodup) (S : Fin k → List ℕ) {u w : ℕ} (hu : L.IsOut u)
    (hw : L.IsOut w) (huw : u ≠ w) : L.inner S (some u) (some w) = true := by
  rw [inner_none S (not_seam_of_out hL hu hw huw), decide_eq_true_eq]
  exact hu

/-- The number of corners of the quadrilateral of piece `i`. -/
theorem quad_length (i : Fin k) : (L.quad i).length = (L.inI i).length +
    (L.inR (L.sc i)).length + (L.inO i).length + (L.inR i).length + 4 := by
  simp only [quad, List.length_append, List.length_singleton, List.length_reverse]
  omega

/-- The first block of the quadrilateral: its side on the opening. -/
theorem quad_in (i : Fin k) {m : ℕ} (hm : m ≤ (L.inI i).length + 1) (h : m < (L.quad i).length) :
    ∃ j, (L.quad i)[m] = L.a j ∨ (L.quad i)[m] ∈ L.inI j := by
  have hQ : L.quad i = [] ++ ([L.a i] ++ L.inI i ++ [L.a (L.sc i)]) ++
      (L.inR (L.sc i) ++ [L.b (L.sc i)] ++ (L.inO i).reverse ++ [L.b i] ++ (L.inR i).reverse) := by
    simp [quad]
  rw [letter_getElem_block hQ (by simp) (by simp; omega) h]
  have hmem : ([L.a i] ++ L.inI i ++ [L.a (L.sc i)])[m - ([] : List ℕ).length]'(by
      simp; omega) ∈ [L.a i] ++ L.inI i ++ [L.a (L.sc i)] := List.getElem_mem _
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (h1 | h1) | h1
  · exact ⟨i, Or.inl h1⟩
  · exact ⟨i, Or.inr h1⟩
  · exact ⟨L.sc i, Or.inl h1⟩

/-- The second block of the quadrilateral: seam `sc i`, read forward. -/
theorem quad_seam (i : Fin k) {t : ℕ} (ht : t ≤ (L.inR (L.sc i)).length + 1)
    (h : (L.inI i).length + 1 + t < (L.quad i).length) :
    (L.quad i)[(L.inI i).length + 1 + t] = (L.seam (L.sc i))[t]'(by
      rw [seam_length]; omega) := by
  have hQ : L.quad i = ([L.a i] ++ L.inI i) ++ L.seam (L.sc i) ++
      ((L.inO i).reverse ++ [L.b i] ++ (L.inR i).reverse) := by
    simp [quad, seam]
  have hA : ([L.a i] ++ L.inI i).length = (L.inI i).length + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [letter_getElem_block hQ (by omega) (by rw [hA, seam_length]; omega) h]
  congr 1
  omega

/-- The third block of the quadrilateral: its side on the outside. -/
theorem quad_out (i : Fin k) {m : ℕ}
    (hm1 : (L.inI i).length + (L.inR (L.sc i)).length + 2 ≤ m)
    (hm2 : m ≤ (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3)
    (h : m < (L.quad i).length) : L.IsOut (L.quad i)[m] := by
  have hQ : L.quad i = ([L.a i] ++ L.inI i ++ [L.a (L.sc i)] ++ L.inR (L.sc i)) ++
      ([L.b (L.sc i)] ++ (L.inO i).reverse ++ [L.b i]) ++ (L.inR i).reverse := by
    simp [quad]
  have hA : ([L.a i] ++ L.inI i ++ [L.a (L.sc i)] ++ L.inR (L.sc i)).length =
      (L.inI i).length + (L.inR (L.sc i)).length + 2 := by
    simp only [List.length_append, List.length_singleton]; omega
  have hB : ([L.b (L.sc i)] ++ (L.inO i).reverse ++ [L.b i]).length = (L.inO i).length + 2 := by
    simp only [List.length_append, List.length_singleton, List.length_reverse]; omega
  rw [letter_getElem_block hQ (by omega) (by omega) h]
  have hmem : ([L.b (L.sc i)] ++ (L.inO i).reverse ++ [L.b i])[m -
      ([L.a i] ++ L.inI i ++ [L.a (L.sc i)] ++ L.inR (L.sc i)).length]'(by omega) ∈
        [L.b (L.sc i)] ++ (L.inO i).reverse ++ [L.b i] := List.getElem_mem _
  simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hmem
  rcases hmem with (h1 | h1) | h1
  · exact ⟨L.sc i, Or.inl h1⟩
  · exact ⟨i, Or.inr h1⟩
  · exact ⟨i, Or.inl h1⟩

/-- The last block of the quadrilateral: seam `i`, read backward. -/
theorem quad_back (i : Fin k) {d : ℕ} (hd : d ≤ (L.inR i).length)
    (h : (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 + d <
      (L.quad i).length) :
    (L.quad i)[(L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 + d] =
      (L.seam i)[(L.inR i).length + 1 - d]'(by rw [seam_length]; omega) := by
  have hQ : L.quad i = ([L.a i] ++ L.inI i ++ [L.a (L.sc i)] ++ L.inR (L.sc i) ++
      [L.b (L.sc i)] ++ (L.inO i).reverse) ++ ([L.b i] ++ (L.inR i).reverse) ++ [] := by
    simp [quad]
  have hA : ([L.a i] ++ L.inI i ++ [L.a (L.sc i)] ++ L.inR (L.sc i) ++
      [L.b (L.sc i)] ++ (L.inO i).reverse).length =
      (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 := by
    simp only [List.length_append, List.length_singleton, List.length_reverse]; omega
  have hB : ([L.b i] ++ (L.inR i).reverse).length = (L.inR i).length + 1 := by
    simp only [List.length_append, List.length_singleton, List.length_reverse]; omega
  rw [letter_getElem_block hQ (by omega) (by omega) h]
  have hrev : (L.seam i).reverse = ([L.b i] ++ (L.inR i).reverse) ++ [L.a i] := by
    simp [seam]
  have hsl := seam_length (L := L) i
  have h1 := List.getElem_of_eq hrev (i := d) (by rw [List.length_reverse]; omega)
  rw [List.getElem_append_left (by omega), List.getElem_reverse] at h1
  have e1 : (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 + d -
      ([L.a i] ++ L.inI i ++ [L.a (L.sc i)] ++ L.inR (L.sc i) ++ [L.b (L.sc i)] ++
        (L.inO i).reverse).length = d := by omega
  simp only [e1]
  rw [← h1]
  congr 1
  omega

/-- The first corner of the quadrilateral of piece `i` is the first corner of seam `i`. -/
theorem quad_zero (i : Fin k) (h : 0 < (L.quad i).length) :
    (L.quad i)[0] = (L.seam i)[0]'(by rw [seam_length]; omega) := by
  simp [quad, seam]

/-- Where the nodes of seam `sc i` sit on the quadrilateral of piece `i`. -/
theorem quad_idxOf_sc (hL : L.all.Nodup) (i : Fin k) (hq : (L.quad i).Nodup) {v : ℕ}
    (hv : v ∈ L.inR (L.sc i)) :
    (L.quad i).idxOf v = (L.inI i).length + 1 + (L.seam (L.sc i)).idxOf v := by
  have hvs : v ∈ L.seam (L.sc i) := by simp [seam, hv]
  obtain ⟨h1, h2⟩ := idxOf_seam_inR hL hv
  have hlt : (L.seam (L.sc i)).idxOf v < (L.seam (L.sc i)).length :=
    List.idxOf_lt_length_of_mem hvs
  have hlen := L.quad_length i
  have hget := L.quad_seam i (t := (L.seam (L.sc i)).idxOf v) (by omega) (by omega)
  rw [List.getElem_idxOf hlt] at hget
  have h := hq.idxOf_getElem _ (by omega : (L.inI i).length + 1 + (L.seam (L.sc i)).idxOf v <
    (L.quad i).length)
  rw [hget] at h
  exact h

/-- Where the nodes of seam `i` sit on the quadrilateral of piece `i`. -/
theorem quad_idxOf_self (hL : L.all.Nodup) (i : Fin k) (hq : (L.quad i).Nodup) {v : ℕ}
    (hv : v ∈ L.inR i) :
    (L.quad i).idxOf v = (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 +
      ((L.inR i).length + 1 - (L.seam i).idxOf v) := by
  have hvs : v ∈ L.seam i := by simp [seam, hv]
  obtain ⟨h1, h2⟩ := idxOf_seam_inR hL hv
  have hlt : (L.seam i).idxOf v < (L.seam i).length := List.idxOf_lt_length_of_mem hvs
  have hlen := L.quad_length i
  have hget := L.quad_back i (d := (L.inR i).length + 1 - (L.seam i).idxOf v) (by omega)
    (by omega)
  have e : (L.inR i).length + 1 - ((L.inR i).length + 1 - (L.seam i).idxOf v) =
      (L.seam i).idxOf v := by omega
  have hv' : (L.seam i)[(L.inR i).length + 1 - ((L.inR i).length + 1 - (L.seam i).idxOf v)]'(by
      rw [seam_length]; omega) = v := by
    simp only [e]
    exact List.getElem_idxOf hlt
  rw [hv'] at hget
  have h := hq.idxOf_getElem _ (by omega : (L.inI i).length + (L.inR (L.sc i)).length +
    (L.inO i).length + 3 + ((L.inR i).length + 1 - (L.seam i).idxOf v) < (L.quad i).length)
  rw [hget] at h
  exact h

/-- The corner after corner `s₃ + d` of the quadrilateral of piece `i`, where `s₃` is the corner
`b i`: it is the node `n₄ - d` of seam `i`, with `n₄` the number of inner nodes of seam `i`. -/
theorem quad_next_back (i : Fin k) {d : ℕ} (hd : d ≤ (L.inR i).length) :
    (L.quad i)[((L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 + d + 1) %
        (L.quad i).length]'(Nat.mod_lt _ (by rw [quad_length]; omega)) =
      (L.seam i)[(L.inR i).length - d]'(by rw [seam_length]; omega) := by
  have hlen := L.quad_length i
  rcases Nat.lt_or_ge d (L.inR i).length with hd' | hd'
  · have e : ((L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 + d + 1) %
        (L.quad i).length = (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3
          + (d + 1) := Nat.mod_eq_of_lt (by omega)
    simp only [e]
    rw [L.quad_back i (d := d + 1) (by omega) (by omega)]
    congr 1
    omega
  · have e : ((L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 + d + 1) %
        (L.quad i).length = 0 := by
      rw [hlen, show (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 + d + 1
        = (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + (L.inR i).length + 4
          by omega, Nat.mod_self]
    simp only [e]
    rw [L.quad_zero i (by omega)]
    congr 1
    omega

/-- **The colors along a quadrilateral.** The parity of the switch vertices at corners up to `m`
of the quadrilateral of piece `i` is the color the rule `inner` gives to the edge from corner `m`
to corner `m + 1`, read in either direction. -/
theorem quad_seal (hL : L.all.Nodup) (S : Fin k → List ℕ) (hS_sub : ∀ j, ∀ v ∈ S j, v ∈ L.inR j)
    (hS_odd : ∀ j, (S j).length % 2 = 1) (i : Fin k) (hq : (L.quad i).Nodup) {m : ℕ}
    (hm : m < (L.quad i).length) :
    xorParity (fun v => decide ((L.quad i).idxOf v ≤ m)) (S (L.sc i) ++ S i) =
        L.inner S (some (L.quad i)[m])
          (some ((L.quad i)[(m + 1) % (L.quad i).length]'(Nat.mod_lt _ (by omega)))) ∧
      xorParity (fun v => decide ((L.quad i).idxOf v ≤ m)) (S (L.sc i) ++ S i) =
        L.inner S (some ((L.quad i)[(m + 1) % (L.quad i).length]'(Nat.mod_lt _ (by omega))))
          (some (L.quad i)[m]) := by
  have hlen := L.quad_length i
  have hsc := fun v (hv : v ∈ S (L.sc i)) => L.quad_idxOf_sc hL i hq (hS_sub _ v hv)
  have hself := fun v (hv : v ∈ S i) => L.quad_idxOf_self hL i hq (hS_sub _ v hv)
  have hidx_sc := fun v (hv : v ∈ S (L.sc i)) => idxOf_seam_inR hL (hS_sub _ v hv)
  have hidx_self := fun v (hv : v ∈ S i) => idxOf_seam_inR hL (hS_sub _ v hv)
  -- The parity from seam `sc i`, and from seam `i`, in each range of `m`.
  have hsc_lo : m ≤ (L.inI i).length + 1 →
      xorParity (fun v => decide ((L.quad i).idxOf v ≤ m)) (S (L.sc i)) = false := fun h =>
    xorParity_false fun v hv => by
      have := hsc v hv; have := hidx_sc v hv
      simp only [decide_eq_false_iff_not]; omega
  have hsc_hi : (L.inI i).length + (L.inR (L.sc i)).length + 1 ≤ m →
      xorParity (fun v => decide ((L.quad i).idxOf v ≤ m)) (S (L.sc i)) = true := fun h => by
    rw [xorParity_true fun v hv => by
      have := hsc v hv; have := hidx_sc v hv
      simp only [decide_eq_true_eq]; omega]
    simp [hS_odd]
  have hself_lo : m ≤ (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3 →
      xorParity (fun v => decide ((L.quad i).idxOf v ≤ m)) (S i) = false := fun h =>
    xorParity_false fun v hv => by
      have := hself v hv; have := hidx_self v hv
      simp only [decide_eq_false_iff_not]; omega
  have hne : ∀ p q (hp : p < (L.quad i).length) (hq' : q < (L.quad i).length), p ≠ q →
      (L.quad i)[p] ≠ (L.quad i)[q] := fun p q hp hq' hpq h =>
    hpq ((List.Nodup.getElem_inj_iff hq).mp h)
  rcases Nat.lt_or_ge m ((L.inI i).length + 1) with hA | hA
  · -- On the opening side.
    have e : (m + 1) % (L.quad i).length = m + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [e]
    obtain ⟨j₁, hj₁⟩ := L.quad_in i (m := m) (by omega) hm
    obtain ⟨j₂, hj₂⟩ := L.quad_in i (m := m + 1) (by omega) (by omega)
    have hd := hne m (m + 1) hm (by omega) (by omega)
    rw [xorParity_append, hsc_lo (by omega), hself_lo (by omega),
      L.inner_in hL S ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ hd, L.inner_in hL S ⟨j₂, hj₂⟩ ⟨j₁, hj₁⟩ (Ne.symm hd)]
    exact ⟨rfl, rfl⟩
  rcases Nat.lt_or_ge m ((L.inI i).length + (L.inR (L.sc i)).length + 2) with hB | hB
  · -- Along seam `sc i`.
    obtain ⟨t, rfl⟩ : ∃ t, m = (L.inI i).length + 1 + t := ⟨m - ((L.inI i).length + 1), by omega⟩
    have e : ((L.inI i).length + 1 + t + 1) % (L.quad i).length =
        (L.inI i).length + 1 + (t + 1) := Nat.mod_eq_of_lt (by omega)
    simp only [e]
    rw [L.quad_seam i (t := t) (by omega) hm, L.quad_seam i (t := t + 1) (by omega) (by omega)]
    have hnd := seam_nodup hL (L.sc i)
    rw [L.inner_seam hL S (List.getElem_mem _) (List.getElem_mem _),
      L.inner_seam hL S (List.getElem_mem _) (List.getElem_mem _),
      hnd.idxOf_getElem, hnd.idxOf_getElem, xorParity_append,
      hself_lo (by omega), Bool.xor_false, min_eq_left (Nat.le_succ t),
      min_eq_right (Nat.le_succ t)]
    have hc : xorParity (fun v => decide ((L.quad i).idxOf v ≤ (L.inI i).length + 1 + t))
        (S (L.sc i)) = xorParity (fun v => decide ((L.seam (L.sc i)).idxOf v ≤ t))
          (S (L.sc i)) :=
      xorParity_congr fun v hv => by
        rw [hsc v hv]
        exact decide_eq_decide.mpr (by omega)
    exact ⟨hc, hc⟩
  rcases Nat.lt_or_ge m ((L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3)
    with hC | hC
  · -- On the outside.
    have e : (m + 1) % (L.quad i).length = m + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [e]
    have h1 := L.quad_out i (m := m) (by omega) (by omega) hm
    have h2 := L.quad_out i (m := m + 1) (by omega) (by omega) (by omega)
    have hd := hne m (m + 1) hm (by omega) (by omega)
    rw [xorParity_append, hsc_hi (by omega), hself_lo (by omega),
      L.inner_out hL S h1 h2 hd, L.inner_out hL S h2 h1 (Ne.symm hd)]
    exact ⟨rfl, rfl⟩
  · -- Along seam `i`, read backward.
    obtain ⟨d, rfl⟩ : ∃ d, m = (L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3
        + d := ⟨m - ((L.inI i).length + (L.inR (L.sc i)).length + (L.inO i).length + 3), by omega⟩
    have hnext := L.quad_next_back i (d := d) (by omega)
    rw [hnext, L.quad_back i (d := d) (by omega) hm]
    have hnd := seam_nodup hL i
    rw [L.inner_seam hL S (List.getElem_mem _) (List.getElem_mem _),
      L.inner_seam hL S (List.getElem_mem _) (List.getElem_mem _),
      hnd.idxOf_getElem, hnd.idxOf_getElem, xorParity_append, hsc_hi (by omega),
      min_eq_right (by omega), min_eq_left (by omega)]
    have hc : xorParity (fun v => decide ((L.quad i).idxOf v ≤ (L.inI i).length +
        (L.inR (L.sc i)).length + (L.inO i).length + 3 + d)) (S i) =
        xorParity (fun v => !decide ((L.seam i).idxOf v ≤ (L.inR i).length - d)) (S i) :=
      xorParity_congr fun v hv => by
        rw [hself v hv]
        have := hidx_self v hv
        by_cases h : (L.seam i).idxOf v ≤ (L.inR i).length - d
        · simp only [h, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
        · simp only [h, decide_false, Bool.not_false, decide_eq_true_eq]; omega
    rw [hc, letter_xorParity_not, decide_eq_true (hS_odd i)]
    cases xorParity (fun v => decide ((L.seam i).idxOf v ≤ (L.inR i).length - d)) (S i) <;>
      exact ⟨rfl, rfl⟩

end LetterRingLabels

namespace LetterRingData

variable {k : ℕ} (D : LetterRingData k)

/-- **The sides of a cycle that runs around the cycle.** Let the skeleton have the labels `L`. Let
`Γ` be a cycle of the child sphere that meets every piece and leaves every piece, as in
`piece_color`. Suppose its switch vertices for piece `i` are those of seam `sc i` and of seam `i`,
where `S j` lists those of seam `j`. They are inner nodes of seam `j`, and there is an odd number
of them, since `Γ` crosses each seam once in the end. Then the child sphere has a coloring that is
`false` on the opening, `true` on the outside, and constant on each side of `Γ`. At an inner node
`v` of seam `j` off `Γ`, the color is the parity of the switch vertices of seam `j` up to `v`. -/
theorem ring_color (L : LetterRingLabels k) (hL : L.all.Nodup)
    (hq : ∀ i, D.B.faceLabs (D.q i) = (L.quad i).map some)
    {foL ftL : List ℕ} (hfo : D.B.faceLabs (D.fs 0) = foL.map some) (hfo_len : 2 ≤ foL.length)
    (hfo_mem : ∀ u ∈ foL, ∃ j, u = L.a j ∨ u ∈ L.inI j)
    (hft : D.B.faceLabs (D.fs 1) = ftL.map some) (hft_len : 2 ≤ ftL.length)
    (hft_mem : ∀ u ∈ ftL, L.IsOut u)
    {Γ : List (Fin D.fin.A.F)} (hΓ : D.fin.A.IsCycle Γ)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, D.fin.A.lab c = some v)
    (hT : ∀ i, ∃ c ∈ Γ, D.inPiece i c = true) (hF : ∀ i, ∃ c ∈ Γ, D.inPiece i c = false)
    (hsplit : ∀ i, ∀ c ∈ Γ, D.inPiece i c = true → ∃ b, ¬ (D.P i).SameFace (D.g i) b ∧
      ¬ (D.P i).SameFace (D.g i) ((D.P i).t2 b) ∧ c = (D.lp i).f b)
    (S : Fin k → List ℕ) (hS_sub : ∀ j, ∀ v ∈ S j, v ∈ L.inR j)
    (hS_odd : ∀ j, (S j).length % 2 = 1)
    (hSW : ∀ i, (switchVerts Γ (D.inPiece i) D.fin.A.lab).Perm (S (L.sc i) ++ S i)) :
    ∃ col : Fin D.fin.A.F → Bool,
      (∀ z, D.fin.A.SameFace D.fo z → col z = false) ∧
      (∀ z, D.fin.A.SameFace D.ft z → col z = true) ∧
      (∀ a b, D.fin.A.SameFaceSide Γ a b → col a = col b) ∧
      ∀ j, ∀ v ∈ L.inR j, (∀ c ∈ Γ, D.fin.A.lab c ≠ some v) → ∀ z, D.fin.A.lab z = some v →
        col z = xorParity (fun w => decide ((L.seam j).idxOf w ≤ (L.seam j).idxOf v)) (S j) := by
  classical
  have hqnd : ∀ i, (L.quad i).Nodup := fun i => letterFaceLabs_nodup D.hB (D.q_simple i) (hq i)
  have hg : ∀ i, (D.P i).faceLabs (D.g i) = (L.quad i).map some := fun i =>
    (D.hg_labs i).trans (hq i)
  have hgL : ∀ i, (D.P i).faceLength (D.g i) = (L.quad i).length := fun i =>
    letterFaceLength_eq (hg i)
  have hQpos : ∀ i, 0 < (L.quad i).length := fun i => by rw [L.quad_length]; omega
  have hmemS : ∀ i v, v ∈ S (L.sc i) ++ S i → v ∈ L.quad i := by
    intro i v hv
    rcases List.mem_append.mp hv with h | h
    · have := hS_sub _ v h
      simp [LetterRingLabels.quad, this]
    · have := hS_sub _ v h
      simp [LetterRingLabels.quad, this]
  let pos : (i : Fin k) → ℕ → Fin ((D.P i).faceLength (D.g i)) := fun i v =>
    ⟨(L.quad i).idxOf v % (D.P i).faceLength (D.g i), Nat.mod_lt _ (by rw [hgL]; exact hQpos i)⟩
  have hpos_eq : ∀ i v, v ∈ S (L.sc i) ++ S i → (pos i v).1 = (L.quad i).idxOf v := by
    intro i v hv
    change (L.quad i).idxOf v % (D.P i).faceLength (D.g i) = _
    rw [hgL, Nat.mod_eq_of_lt (List.idxOf_lt_length_of_mem (hmemS i v hv))]
  have hpos : ∀ i, ∀ v ∈ switchVerts Γ (D.inPiece i) D.fin.A.lab,
      (D.P i).lab ((D.P i).faceStep^[(pos i v).1] (D.g i)) = some v := by
    intro i v hv
    have hv' := (hSW i).subset hv
    have hlt := List.idxOf_lt_length_of_mem (hmemS i v hv')
    rw [letterLab_faceStep (D.hP i) (hg i), hpos_eq i v hv', Nat.mod_eq_of_lt hlt,
      List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt]
  have hcol := fun i => D.piece_color i hΓ hΓ_lab (hT i) (hF i) (hsplit i) (pos i) (hpos i)
  choose cols hc_t0 hc_t1 hc_t2 hc_bd using hcol
  -- The color next to corner `m` of the sealing face of piece `i`.
  have hval : ∀ i (m : ℕ) (hm : m < (L.quad i).length),
      cols i ((D.P i).t2 ((D.P i).faceStep^[m] (D.g i))) =
        xorParity (fun v => decide ((L.quad i).idxOf v ≤ m)) (S (L.sc i) ++ S i) := by
    intro i m hm
    rw [hc_bd i ⟨m, by rw [hgL]; exact hm⟩, xorParity_perm _ (hSW i)]
    exact xorParity_congr fun v hv => by rw [hpos_eq i v hv]
  have hlab2 : ∀ x : Fin D.B.F, D.B.lab (D.B.t0 (D.B.t0 x)) = D.B.lab x := fun x => by
    rw [D.hB.1.t0_t0]
  obtain ⟨col, hcol_lp, hcol_O, hcol_T, hcol_side⟩ :=
    D.fin_color_lab Γ cols false true (L.inner S) (fun i b _ => hc_t0 i b)
      (fun i b _ => hc_t1 i b) hc_t2 (fun i m hm bb => by
        have hBL := letterFaceLength_eq (hq i)
        have hm' : m < (L.quad i).length := hBL ▸ hm
        have h1 := letterLab_faceStep D.hB (hq i) m
        have h2 := letterLab_t0_faceStep D.hB (hq i) m
        have hm1 : (m + 1) % (L.quad i).length < (L.quad i).length := Nat.mod_lt _ (by omega)
        rw [Nat.mod_eq_of_lt hm', List.getD_eq_getElem _ _ hm'] at h1
        rw [List.getD_eq_getElem _ _ hm1] at h2
        obtain ⟨hs1, hs2⟩ := L.quad_seal hL S hS_sub hS_odd i (hqnd i) hm'
        cases bb
        · change cols i ((D.P i).t2 ((D.P i).faceStep^[m] (D.g i))) =
            L.inner S (D.B.lab (D.B.faceStep^[m] (D.q i)))
              (D.B.lab (D.B.t0 (D.B.faceStep^[m] (D.q i))))
          rw [hval i m hm', h1, h2]
          exact hs1
        · change cols i ((D.P i).t2 ((D.P i).t0 ((D.P i).faceStep^[m] (D.g i)))) =
            L.inner S (D.B.lab (D.B.t0 (D.B.faceStep^[m] (D.q i))))
              (D.B.lab (D.B.t0 (D.B.t0 (D.B.faceStep^[m] (D.q i)))))
          rw [← (D.hP i).1.t0_t2, hc_t0, hval i m hm', hlab2, h1, h2]
          exact hs2)
      (fun a ha => by
        obtain ⟨u, w, hu, hw, huw, h1, h2⟩ := letterFace_edge_labs D.hB hfo
          (letterFaceLabs_nodup D.hB (D.hfs_simple 0) hfo) hfo_len ha
        rw [h1, h2]
        exact L.inner_in hL S (hfo_mem u hu) (hfo_mem w hw) huw)
      (fun a ha => by
        obtain ⟨u, w, hu, hw, huw, h1, h2⟩ := letterFace_edge_labs D.hB hft
          (letterFaceLabs_nodup D.hB (D.hfs_simple 1) hft) hft_len ha
        rw [h1, h2]
        exact L.inner_out hL S (hft_mem u hu) (hft_mem w hw) huw)
  refine ⟨col, hcol_O, hcol_T, hcol_side, ?_⟩
  intro j v hv hvΓ z hz
  -- The labels of `Γ`.
  let V : Set ℕ := {u | ∃ c ∈ Γ, D.fin.A.lab c = some u}
  have hΓ_V := letterCycle_labV D.fin.valid hΓ hΓ_lab
  have hvV : v ∉ V := fun ⟨c, hc, hcv⟩ => hvΓ c hc hcv
  -- The flag next to `v` on the sealing face of piece `j`.
  have hvs : v ∈ L.seam j := by simp [LetterRingLabels.seam, hv]
  obtain ⟨ht1, ht2⟩ := LetterRingLabels.idxOf_seam_inR hL hv
  have hlen := L.quad_length j
  have hp := L.quad_idxOf_self hL j (hqnd j) hv
  have hpQ : (L.quad j).idxOf v < (L.quad j).length := by omega
  have hb : ¬ (D.P j).SameFace (D.g j)
      ((D.P j).t2 ((D.P j).faceStep^[(L.quad j).idxOf v] (D.g j))) :=
    (D.hg_simple j).1 _ ((D.P j).toMap.sameFace_faceStep_iterate _ _)
  have hx := hcol_lp j _ hb
  rw [hval j _ hpQ, (L.quad_seal hL S hS_sub hS_odd j (hqnd j) hpQ).1,
    List.getElem_idxOf hpQ] at hx
  have hnext := L.quad_next_back j (d := (L.inR j).length + 1 - (L.seam j).idxOf v) (by omega)
  have e : (L.quad j).idxOf v = (L.inI j).length + (L.inR (L.sc j)).length + (L.inO j).length + 3
      + ((L.inR j).length + 1 - (L.seam j).idxOf v) := hp
  have hnext' : (L.quad j)[((L.quad j).idxOf v + 1) % (L.quad j).length]'(Nat.mod_lt _
      (by omega)) = (L.seam j)[(L.inR j).length - ((L.inR j).length + 1 -
        (L.seam j).idxOf v)]'(by rw [LetterRingLabels.seam_length]; omega) := by
    simp only [e]
    exact hnext
  rw [hnext'] at hx
  have hsl := L.seam_length j
  rw [L.inner_seam hL S hvs (List.getElem_mem _),
    (LetterRingLabels.seam_nodup hL j).idxOf_getElem] at hx
  rw [show min ((L.seam j).idxOf v) ((L.inR j).length - ((L.inR j).length + 1 -
    (L.seam j).idxOf v)) = (L.seam j).idxOf v - 1 by omega] at hx
  -- The flag `z` is at the same vertex, off `Γ`.
  have hxlab : D.fin.A.lab ((D.lp j).f ((D.P j).t2 ((D.P j).faceStep^[(L.quad j).idxOf v]
      (D.g j)))) = some v := by
    rw [(D.lp j).lab _ hb, letterLab_eq_of_sameVertex (D.hP j) ((D.P j).sameVertex_t2 _).symm,
      letterLab_faceStep (D.hP j) (hg j), Nat.mod_eq_of_lt hpQ, List.getD_eq_getElem _ _ hpQ,
      List.getElem_idxOf hpQ]
  have hzx := sameFaceSide_of_sameVertex_off_m D.fin.valid hΓ_V hvV hz
    (D.fin.valid.2.2 _ _ v hz hxlab)
  rw [hcol_side _ _ hzx, hx]
  refine xorParity_congr fun w hw => decide_eq_decide.mpr ?_
  -- A switch vertex of seam `j` is a label of `Γ`, so it is not `v`.
  have hwΓ : w ∈ switchVerts Γ (D.inPiece j) D.fin.A.lab :=
    (hSW j).symm.subset (List.mem_append_right _ hw)
  obtain ⟨s, hs, _, hsw⟩ := (mem_switchVerts_iff hΓ.1 _ _ w).mp hwΓ
  obtain ⟨u, hu⟩ := hΓ_lab _ (List.getElem_mem hs)
  rw [hu, Option.getD_some] at hsw
  subst hsw
  have hwv : u ≠ v := fun h => hvΓ _ (List.getElem_mem hs) (h ▸ hu)
  have hws : u ∈ L.seam j := by simp [LetterRingLabels.seam, hS_sub j u hw]
  have hidx : (L.seam j).idxOf u ≠ (L.seam j).idxOf v := fun h => hwv (by
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hws),
      ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hvs)]
    congr 1)
  omega

/-- **The trace separates.** A coloring that is `false` on the opening, `true` on the outside and
constant on each side of `Γ` puts the opening and the outside on different sides. -/
theorem ring_sep {Γ : List (Fin D.fin.A.F)} {col : Fin D.fin.A.F → Bool}
    (hO : ∀ z, D.fin.A.SameFace D.fo z → col z = false)
    (hT : ∀ z, D.fin.A.SameFace D.ft z → col z = true)
    (hside : ∀ a b, D.fin.A.SameFaceSide Γ a b → col a = col b) :
    ¬ D.fin.A.SameFaceSide Γ D.fo D.ft := fun h => by
  have := hside _ _ h
  rw [hO _ (D.fin.A.sameFace_refl _), hT _ (D.fin.A.sameFace_refl _)] at this
  exact Bool.false_ne_true this

/-- **Nested traces.** Let `Γ₁` and `Γ₂` be disjoint labelled cycles of the child sphere, and `col`
a coloring for `Γ₁` as in `ring_sep`. If a flag of `Γ₂` has color `true`, the color of the
outside, then the opening side of `Γ₁` lies in the opening side of `Γ₂`. The reason: `Γ₂` is
connected and misses `Γ₁`, so all of it is on the outside side of `Γ₁`
(`cycle_flags_on_side_of_disj_m`), and then `sameFaceSide_sub_of_cycle_on_side_m`
applies. -/
theorem ring_nested {Γ₁ Γ₂ : List (Fin D.fin.A.F)} (hΓ₁ : D.fin.A.IsCycle Γ₁)
    (hΓ₂ : D.fin.A.IsCycle Γ₂) (hΓ₁_lab : ∀ c ∈ Γ₁, ∃ v, D.fin.A.lab c = some v)
    (hΓ₂_lab : ∀ c ∈ Γ₂, ∃ v, D.fin.A.lab c = some v)
    (hdisj : ∀ c₁ ∈ Γ₁, ∀ c₂ ∈ Γ₂, D.fin.A.lab c₁ ≠ D.fin.A.lab c₂)
    {col : Fin D.fin.A.F → Bool} (hO : ∀ z, D.fin.A.SameFace D.fo z → col z = false)
    (hT : ∀ z, D.fin.A.SameFace D.ft z → col z = true)
    (hside : ∀ a b, D.fin.A.SameFaceSide Γ₁ a b → col a = col b)
    {c₂ : Fin D.fin.A.F} (hc₂ : c₂ ∈ Γ₂) (hcol : col c₂ = true) :
    ∀ z, D.fin.A.SameFaceSide Γ₁ z D.fo → D.fin.A.SameFaceSide Γ₂ z D.fo := by
  have hsep := D.ring_sep hO hT hside
  -- A flag of `Γ₁` whose color changes across it.
  have hc₁ : Γ₁[0]'hΓ₁.1 ∈ Γ₁ := List.getElem_mem _
  have hcc : col (Γ₁[0]'hΓ₁.1) ≠ col (D.fin.A.t2 (Γ₁[0]'hΓ₁.1)) := by
    intro heq
    obtain ⟨_, _, htwo⟩ := Map.cycle_two_sides D.fin.valid.1 D.fin.euler hΓ₁
    have hfo : col D.fo = col (Γ₁[0]'hΓ₁.1) := by
      rcases htwo _ hc₁ D.fo with h | h
      · exact hside _ _ h
      · rw [hside _ _ h, heq]
    have hft : col D.ft = col (Γ₁[0]'hΓ₁.1) := by
      rcases htwo _ hc₁ D.ft with h | h
      · exact hside _ _ h
      · rw [hside _ _ h, heq]
    rw [hO _ (D.fin.A.sameFace_refl _)] at hfo
    rw [hT _ (D.fin.A.sameFace_refl _), ← hfo] at hft
    exact absurd hft (by decide)
  have hc₂_side : D.fin.A.SameFaceSide Γ₁ c₂ D.ft :=
    (D.fin_sameFaceSide_iff hΓ₁ hside hc₁ hcc _ _).mpr
      (by rw [hcol, hT _ (D.fin.A.sameFace_refl _)])
  have hV₁ := letterCycle_labV D.fin.valid hΓ₁ hΓ₁_lab
  have hV₂ := letterCycle_labV D.fin.valid hΓ₂ hΓ₂_lab
  have hV : Disjoint {u | ∃ c ∈ Γ₂, D.fin.A.lab c = some u}
      {u | ∃ c ∈ Γ₁, D.fin.A.lab c = some u} :=
    Set.disjoint_left.mpr fun u ⟨c, hc, hcu⟩ ⟨c', hc', hcu'⟩ =>
      hdisj c' hc' c hc (hcu'.trans hcu.symm)
  have hall := cycle_flags_on_side_of_disj_m D.fin.valid hΓ₂ hV₂ hV₁ hV hc₂ hc₂_side
  exact fun z hz => sameFaceSide_sub_of_cycle_on_side_m D.fin.valid.1 (fun c hc => (hall c hc).1)
    (fun c hc => (hall c hc).2) (fun h => hsep h) hz

end LetterRingData

end

end MinorDecomp
