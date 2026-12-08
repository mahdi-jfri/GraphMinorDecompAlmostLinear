module

public import MinorDecomp.Lean.Tangle
public import MinorDecomp.Lean.LocalSearchSide
import MinorDecomp.Wram.FastArithHook

/-!
# The splitting process of Lemma 9.6

**Korhonen, Lemma 9.6** (`lem:partitionintowlsets`) splits a non-empty set `A` of
hyperedges into at most `2^{λ(A)}` well-linked parts with `λ(Cᵢ) ≤ λ(A)`. The proof starts with
the one part `A`. While some part `C` is not well-linked, Lemma 7.2 gives a split `(B₁, B₂)` of
`C` with `λ(B₁), λ(B₂) < λ(C)`, and `C` is replaced by `B₁` and `B₂`.

This file holds the facts about this process that the program uses. The parts are lists. The
test of a part is Lemma 7.2 with a number `kk`, which finds the part `kk`-well-linked or splits
it. The parts already found `kk`-well-linked are `D`, and the parts still to test are `P`. The
invariant `PwInv` says that `D ++ P` lists the hyperedges of `A` once each, that no part is
empty, that the parts in `D` are `kk`-well-linked, and that `∑ 2^{λ(C)} ≤ 2^{λ(A)}` over all
parts. It also says that the complement of each part is linked into the complement of `A`, and
that at most one part has order at least `kk`, since Lemma 7.2 gives `λ(B₁) < kk`. When
`λ(A) ≤ kk`, the parts in `D` are well-linked, which is Lemma 9.6. A split keeps the sum because
`2^a + 2^b ≤ 2^c` when `a, b < c` (`two_pow_add_le`). Since every term is at least `1`, there are
at most `2^{λ(A)}` parts, and `pwMeasure` counts the tests that are left.

The split of Lemma 7.2 comes as flags `F` on the part `p`: `pwFlag p F` lists the flagged
hyperedges and `pwUnflag p F` the others (`pwFlag_toFinset`, `pwUnflag_toFinset`).
-/

public section

open Finset

namespace MinorDecomp

namespace DownWL

variable {G : HGraph ℕ ℕ}

/-- The hyperedges of the part `p` whose flag in `F` is `1`. -/
@[expose] def pwFlag (p F : List ℕ) : List ℕ := ((p.zip F).filter fun q => q.2 = 1).map Prod.fst

/-- The hyperedges of the part `p` whose flag in `F` is not `1`. -/
@[expose] def pwUnflag (p F : List ℕ) : List ℕ := ((p.zip F).filter fun q => q.2 ≠ 1).map Prod.fst

lemma pwFlag_toFinset (p F : List ℕ) : (pwFlag p F).toFinset = lsFlagged p F := rfl

/-- The flagged and the unflagged hyperedges of `p`, one after the other, are `p` reordered. -/
lemma pwFlag_append_perm {p F : List ℕ} (hF : F.length = p.length) :
    (pwFlag p F ++ pwUnflag p F).Perm p := by
  unfold pwFlag pwUnflag
  rw [← List.map_append]
  have h := List.filter_append_perm (fun q : ℕ × ℕ => decide (q.2 = 1)) (p.zip F)
  have h2 : (p.zip F).filter (fun q => q.2 ≠ 1) =
      (p.zip F).filter (fun q => !decide (q.2 = 1)) := by
    congr 1
  rw [h2]
  have h3 := h.map Prod.fst
  rwa [List.map_fst_zip (by wr_omega)] at h3

private lemma mem_map_fst_filter {p F : List ℕ} (hF : F.length = p.length)
    (P : ℕ → Prop) [DecidablePred P] (x : ℕ) :
    x ∈ ((p.zip F).filter fun q => P q.2).map Prod.fst ↔
      ∃ i, ∃ hi : i < p.length, p[i] = x ∧ P (F[i]'(hF ▸ hi)) := by
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, hP⟩, rfl⟩
    obtain ⟨i, hi, hq⟩ := List.getElem_of_mem hab
    have hi' : i < p.length := by rw [List.length_zip] at hi; wr_omega
    refine ⟨i, hi', ?_, ?_⟩
    · have := congrArg Prod.fst hq; simpa using this
    · have := congrArg Prod.snd hq; simp at this; rw [this]; exact hP
  · rintro ⟨i, hi, rfl, hP⟩
    refine ⟨(p[i], F[i]'(hF ▸ hi)), ⟨?_, hP⟩, rfl⟩
    have hi2 : i < (p.zip F).length := by rw [List.length_zip]; wr_omega
    have : (p.zip F)[i]'hi2 = (p[i], F[i]'(hF ▸ hi)) := by simp
    rw [← this]; exact List.getElem_mem _

/-- With no repeated hyperedge, the unflagged hyperedges are the rest of `p`. -/
lemma pwUnflag_toFinset {p F : List ℕ} (hF : F.length = p.length) (hnd : p.Nodup) :
    (pwUnflag p F).toFinset = p.toFinset \ lsFlagged p F := by
  ext x
  rw [← pwFlag_toFinset, List.mem_toFinset, Finset.mem_sdiff, List.mem_toFinset,
    List.mem_toFinset]
  unfold pwFlag pwUnflag
  rw [mem_map_fst_filter hF (fun b => b ≠ 1), mem_map_fst_filter hF (fun b => b = 1)]
  constructor
  · rintro ⟨i, hi, rfl, hP⟩
    refine ⟨List.getElem_mem _, ?_⟩
    rintro ⟨j, hj, hji, hQ⟩
    have := (hnd.getElem_inj_iff (hi := hj) (hj := hi)).mp hji
    subst this
    exact hP hQ
  · rintro ⟨hx, hn⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, rfl, fun h => hn ⟨i, hi, rfl, h⟩⟩

/-- `2^a + 2^b ≤ 2^c` when `a < c` and `b < c`. -/
lemma two_pow_add_le {a b c : ℕ} (ha : a < c) (hb : b < c) : 2 ^ a + 2 ^ b ≤ 2 ^ c := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by wr_omega⟩
  have h1 : 2 ^ a ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  have h2 : 2 ^ b ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by wr_omega)
  rw [pow_succ]; wr_omega

/-- The weight `∑ 2^{λ(C)}` of a list of parts. -/
@[expose] def pwWeight (G : HGraph ℕ ℕ) (Q : List (List ℕ)) : ℕ :=
  (Q.map fun C => 2 ^ G.lam C.toFinset).sum

lemma pwWeight_cons (C : List ℕ) (Q : List (List ℕ)) :
    pwWeight G (C :: Q) = 2 ^ G.lam C.toFinset + pwWeight G Q := by
  simp [pwWeight]

lemma pwWeight_append (Q R : List (List ℕ)) :
    pwWeight G (Q ++ R) = pwWeight G Q + pwWeight G R := by
  simp [pwWeight]

/-- There are at most as many parts as their weight. -/
lemma length_le_pwWeight (Q : List (List ℕ)) : Q.length ≤ pwWeight G Q := by
  induction Q with
  | nil => simp [pwWeight]
  | cons C Q ih =>
    rw [pwWeight_cons, List.length_cons]
    have := Nat.one_le_two_pow (n := G.lam C.toFinset)
    wr_omega

/-- The number of parts of order at least `kk`. -/
@[expose] def pwBig (G : HGraph ℕ ℕ) (kk : ℕ) (Q : List (List ℕ)) : ℕ :=
  (Q.filter fun C => kk ≤ G.lam C.toFinset).length

lemma pwBig_append (kk : ℕ) (Q R : List (List ℕ)) :
    pwBig G kk (Q ++ R) = pwBig G kk Q + pwBig G kk R := by
  simp [pwBig, List.filter_append]

lemma pwBig_cons (kk : ℕ) (C : List ℕ) (Q : List (List ℕ)) :
    pwBig G kk (C :: Q) = (if kk ≤ G.lam C.toFinset then 1 else 0) + pwBig G kk Q := by
  unfold pwBig
  by_cases h : kk ≤ G.lam C.toFinset
  · simp [h]; wr_omega
  · simp [h]

/-- **The invariant of Lemma 9.6.** The parts `D` (found `kk`-well-linked) and `P` (still to
test) list the hyperedges of `A` once each, no part is empty, the parts in `D` are
`kk`-well-linked, and their weight is at most `2^{λ(A)}`. The complement of each part is linked
into the complement of `A`, and at most one part has order at least `kk`. -/
structure PwInv (G : HGraph ℕ ℕ) (kk : ℕ) (A : List ℕ) (D P : List (List ℕ)) : Prop where
  perm : (D ++ P).flatten.Perm A
  ne : ∀ C ∈ D ++ P, C ≠ []
  kwl : ∀ C ∈ D, G.IsKWellLinked kk C.toFinset
  weight : pwWeight G (D ++ P) ≤ 2 ^ G.lam A.toFinset
  link : ∀ C ∈ D ++ P, G.IsLinkedInto (G.compl C.toFinset) (G.compl A.toFinset)
  one : pwBig G kk (D ++ P) ≤ 1

/-- At the start, the one part is `A`. -/
lemma PwInv.init {kk : ℕ} {A : List ℕ} (hA : A ≠ []) : PwInv G kk A [] [A] where
  perm := by simp
  ne := by simpa using hA
  kwl := by simp
  weight := by simp [pwWeight]
  link := fun C hC => by
    have hCA : C = A := by simpa using hC
    rw [hCA]
    exact HGraph.isLinkedInto_refl _ _
  one := by
    unfold pwBig
    exact (List.length_filter_le _ _).trans (by simp)

/-- A part found `kk`-well-linked moves from `P` to `D`. -/
lemma PwInv.done {kk : ℕ} {A C : List ℕ} {D P : List (List ℕ)} (hI : PwInv G kk A D (C :: P))
    (hC : G.IsKWellLinked kk C.toFinset) : PwInv G kk A (D ++ [C]) P where
  perm := by simpa using hI.perm
  ne := fun X hX => hI.ne X (by simp at hX ⊢; tauto)
  kwl := fun X hX => by
    rcases List.mem_append.mp hX with h | h
    · exact hI.kwl X h
    · rw [List.mem_singleton.mp h]; exact hC
  weight := by simpa using hI.weight
  link := fun X hX => hI.link X (by simp at hX ⊢; tauto)
  one := by simpa using hI.one

/-- A split `(B₁, B₂)` of a part `C` with `λ(B₁), λ(B₂) < λ(C)` and `λ(B₁) < kk`, whose
complements are linked into the complement of `C`, replaces `C` by `B₁` and `B₂`. -/
lemma PwInv.split {kk : ℕ} {A C B₁ B₂ : List ℕ} {D P : List (List ℕ)}
    (hI : PwInv G kk A D (C :: P))
    (hperm : (B₁ ++ B₂).Perm C) (h₁ : G.lam B₁.toFinset < G.lam C.toFinset)
    (h₂ : G.lam B₂.toFinset < G.lam C.toFinset) (hk₁ : G.lam B₁.toFinset < kk)
    (hl₁ : G.IsLinkedInto (G.compl B₁.toFinset) (G.compl C.toFinset))
    (hl₂ : G.IsLinkedInto (G.compl B₂.toFinset) (G.compl C.toFinset)) :
    PwInv G kk A D (B₁ :: B₂ :: P) where
  perm := by
    have h := hI.perm
    simp only [List.flatten_append, List.flatten_cons] at h ⊢
    refine List.Perm.trans ?_ h
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc]
    exact hperm.append_right _
  ne := by
    intro X hX
    have hsub : ∀ B : List ℕ, B = [] → (B₁ ++ B₂).Perm C → B₁ = B ∨ B₂ = B → False := by
      rintro B rfl hp (rfl | rfl)
      · have : B₂.toFinset = C.toFinset := by
          ext x; simpa using hp.mem_iff (a := x)
        rw [this] at h₂; wr_omega
      · have : B₁.toFinset = C.toFinset := by
          ext x; simpa using hp.mem_iff (a := x)
        rw [this] at h₁; wr_omega
    rcases List.mem_append.mp hX with h | h
    · exact hI.ne X (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact fun he => hsub _ he hperm (Or.inl rfl)
      · rcases List.mem_cons.mp h with rfl | h
        · exact fun he => hsub _ he hperm (Or.inr rfl)
        · exact hI.ne X (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  kwl := hI.kwl
  weight := by
    have h := hI.weight
    rw [pwWeight_append, pwWeight_cons] at h
    rw [pwWeight_append, pwWeight_cons, pwWeight_cons]
    have := two_pow_add_le h₁ h₂
    wr_omega
  link := by
    have hC := hI.link C (by simp)
    intro X hX
    rcases List.mem_append.mp hX with h | h
    · exact hI.link X (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact hl₁.trans hC
      · rcases List.mem_cons.mp h with rfl | h
        · exact hl₂.trans hC
        · exact hI.link X (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  one := by
    have h := hI.one
    rw [pwBig_append, pwBig_cons] at h
    rw [pwBig_append, pwBig_cons, pwBig_cons]
    split_ifs at h ⊢ <;> wr_omega

/-- The number of tests left: each test moves a part to `D` or splits one, and both lower it. -/
def pwMeasure (G : HGraph ℕ ℕ) (A : List ℕ) (D P : List (List ℕ)) : ℕ :=
  2 * 2 ^ G.lam A.toFinset + P.length - 2 * (D.length + P.length)

lemma PwInv.measure_done {kk : ℕ} {A C : List ℕ} {D P : List (List ℕ)}
    (hI : PwInv G kk A D (C :: P)) :
    pwMeasure G A (D ++ [C]) P < pwMeasure G A D (C :: P) := by
  have := (length_le_pwWeight (G := G) (D ++ C :: P)).trans hI.weight
  simp only [List.length_append, List.length_cons] at this
  unfold pwMeasure
  simp only [List.length_append, List.length_cons]
  wr_omega

lemma PwInv.measure_split {kk : ℕ} {A C B₁ B₂ : List ℕ} {D P : List (List ℕ)}
    (hI' : PwInv G kk A D (B₁ :: B₂ :: P)) :
    pwMeasure G A D (B₁ :: B₂ :: P) < pwMeasure G A D (C :: P) := by
  have := (length_le_pwWeight (G := G) (D ++ B₁ :: B₂ :: P)).trans hI'.weight
  simp only [List.length_append, List.length_cons] at this
  unfold pwMeasure
  simp only [List.length_cons]
  wr_omega

/-- While a part is left to test, the measure is positive. -/
lemma PwInv.measure_pos {kk : ℕ} {A C : List ℕ} {D P : List (List ℕ)}
    (hI : PwInv G kk A D (C :: P)) :
    1 ≤ pwMeasure G A D (C :: P) := by
  have := (length_le_pwWeight (G := G) (D ++ C :: P)).trans hI.weight
  simp only [List.length_append, List.length_cons] at this
  unfold pwMeasure
  simp only [List.length_cons]
  wr_omega

/-- At the start, at most `2^{λ(A)+1}` tests are left. -/
lemma pwMeasure_init (A : List ℕ) : pwMeasure G A [] [A] < 2 * 2 ^ G.lam A.toFinset := by
  have := Nat.one_le_two_pow (n := G.lam A.toFinset)
  unfold pwMeasure; simp

/-- A part has order at most `λ(A)`, because `2^{λ(C)}` is one term of the weight. -/
lemma PwInv.lam_le {kk : ℕ} {A C : List ℕ} {D P : List (List ℕ)} (hI : PwInv G kk A D P)
    (hC : C ∈ D ++ P) : G.lam C.toFinset ≤ G.lam A.toFinset := by
  have h1 : 2 ^ G.lam C.toFinset ≤ pwWeight G (D ++ P) := by
    unfold pwWeight
    exact List.le_sum_of_mem (List.mem_map_of_mem hC)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans hI.weight)

/-- **Lemma 9.6 (Partition into well-linked sets)**, the output: when no part is left to test,
the parts `D` partition `A` into at most `2^{λ(A)}` non-empty `kk`-well-linked parts of order
at most `λ(A)`, of weight at most `2^{λ(A)}`. The complement of each part is linked into the
complement of `A`, and at most one part has order at least `kk`. When `λ(A) ≤ kk`, the parts
are well-linked (`IsKWellLinked.isWellLinked_of_lam_le`). -/
theorem PwInv.output {kk : ℕ} {A : List ℕ} {D : List (List ℕ)} (hI : PwInv G kk A D []) :
    D.flatten.Perm A ∧ (∀ C ∈ D, C ≠ []) ∧ (∀ C ∈ D, G.IsKWellLinked kk C.toFinset) ∧
      (∀ C ∈ D, G.lam C.toFinset ≤ G.lam A.toFinset) ∧ D.length ≤ 2 ^ G.lam A.toFinset ∧
      pwWeight G D ≤ 2 ^ G.lam A.toFinset ∧
      (∀ C ∈ D, G.IsLinkedInto (G.compl C.toFinset) (G.compl A.toFinset)) ∧
      pwBig G kk D ≤ 1 := by
  refine ⟨by simpa using hI.perm, fun C hC => hI.ne C (by simpa using hC), hI.kwl,
    fun C hC => hI.lam_le (by simpa using hC), ?_, by simpa using hI.weight,
    fun C hC => hI.link C (by simpa using hC), by simpa using hI.one⟩
  have := (length_le_pwWeight (G := G) (D ++ [])).trans hI.weight
  simpa using this

end DownWL

end MinorDecomp
