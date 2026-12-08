module

public import WordRAM.Sep.Bridge
public import WordRAM.Sep.Layouts
import MinorDecomp.Wram.FastArithHook

/-!
# Taking back a work area after a run

A procedure often owns a work area at the start and throws it away at the end (its post ends
with `Assn.gc`). A caller that must give the cells back, such as an entry that meets
`leanSpec`, then cannot. But the cells of the work area are still there: the procedure owned
them at the start, so the frame of the caller does not own them, and if the other atoms of the
post do not own them either, the caller may own them again, with the values they hold at the end.

`tri_reclaim` says this for a triple, and `meets_reclaim` for a procedure. The cells come back as
`⨆ m, Assn.cells D m`, which gives `Assn.block` for an interval (`block_of_cells`). The
predicates `Owns` and `Avoids` say which cells an assertion owns, and help to check the
hypotheses.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace MinorDecomp

/-- **Take back the cells of `D` after a run.** Suppose that the post is `Q * Assn.gc`, that the
heap of the pre owns the cells of `D`, and that for this heap no heap of `Q` owns any of them.
Then the post may own the cells of `D` in place of the garbage, with the values they hold at the
end. -/
theorem tri_reclaim {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} {D : Set ℕ} (ht : Tri w p P s (fun o ρ => Q o ρ * Assn.gc))
    (hD : ∀ ρ h c, P ρ h c → (∀ a ∈ D, h a ≠ none) ∧
      ∀ o ρ' h' c', Q o ρ' h' c' → ∀ a ∈ D, h' a = none) :
    Tri w p P s (fun o ρ => Q o ρ * ⨆ m, Assn.cells D m) := by
  classical
  intro st ω h hf c hPh hd hin hok hwo
  obtain ⟨o, st', k, h', c', hrun, hQgc, hd', hin', hok', hk⟩ :=
    ht st ω h hf c hPh hd hin hok hwo
  rw [Assn.mul_gc_mul_gc] at hQgc
  obtain ⟨h1, h2, c1, c2, hd12, rfl, rfl, hQ1, hgc⟩ := hQgc
  obtain ⟨hown, hQ⟩ := hD _ _ _ hPh
  have hQn := hQ _ _ _ _ hQ1
  -- the frame does not own the cells of `D`
  have hfD : ∀ a ∈ D, hf a = none := fun a ha =>
    (hd a).resolve_left (hown a ha)
  let hB : Heap := Heap.restrict D st'.mem
  let h2' : Heap := fun a => if a ∈ D then none else h2 a
  have hB_in : ∀ a, a ∈ D → hB a = some (st'.mem a) := fun a ha => Heap.restrict_apply_of_mem ha
  have hB_out : ∀ a, a ∉ D → hB a = none := fun a ha => Heap.restrict_apply_of_not_mem ha
  have d1 : h1.Disjoint hB := fun a => by
    by_cases ha : a ∈ D
    · exact Or.inl (hQn a ha)
    · exact Or.inr (hB_out a ha)
  have d2 : (h1.union hB).Disjoint h2' := fun a => by
    by_cases ha : a ∈ D
    · exact Or.inr (by simp [h2', ha])
    · rcases hd12 a with h | h
      · exact Or.inl (by rw [Heap.union_apply, h, hB_out a ha]; rfl)
      · exact Or.inr (by simp [h2', ha, h])
  -- the new heap agrees with the old one off `D`
  have hoff : ∀ a, a ∉ D → ((h1.union hB).union h2') a = (h1.union h2) a := fun a ha => by
    simp only [Heap.union_apply, hB_out a ha, h2', ha, ite_false]
    cases h1 a <;> rfl
  have hon : ∀ a, a ∈ D → ((h1.union hB).union h2') a = some (st'.mem a) := fun a ha => by
    simp only [Heap.union_apply, hQn a ha, hB_in a ha]
    rfl
  refine ⟨o, st', k, (h1.union hB).union h2', c1 + 0 + c2, hrun, ?_, ?_, ?_, ?_, by omega⟩
  · refine ⟨h1.union hB, h2', c1 + 0, c2, d2, rfl, rfl,
      ⟨h1, hB, c1, 0, d1, rfl, rfl, hQ1, ?_⟩, ?_⟩
    · exact (Assn.iSup_apply _ _ _).mpr ⟨st'.mem, rfl, rfl⟩
    · exact hgc
  · intro a
    by_cases ha : a ∈ D
    · exact Or.inr (hfD a ha)
    · rw [hoff a ha]; exact hd' a
  · intro a v hv
    by_cases ha : a ∈ D
    · rw [Heap.union_apply, hon a ha] at hv
      cases hv; rfl
    · rw [Heap.union_apply, hoff a ha] at hv
      exact hin' a v (by rw [Heap.union_apply]; exact hv)
  · intro a v hv
    by_cases ha : a ∈ D
    · obtain ⟨v0, hv0⟩ := Option.ne_none_iff_exists'.mp (hown a ha)
      exact hok a v0 hv0
    · rw [hoff a ha] at hv
      exact hok' a v hv

/-- **Take back the cells of `D x args` after a call.** The procedure meets `S`, whose post is at
most `Q * Assn.gc`. If each heap of the pre owns the cells of `D x args`, and for such a heap no
heap of `Q` owns any of them, then the procedure also meets the spec with the post
`Q * ⨆ m, Assn.cells (D x args) m`. -/
theorem meets_reclaim {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {Q : α → List ℕ → ℕ → Assn} {D : α → List ℕ → Set ℕ} (hS : Meets w p f S)
    (hpost : ∀ x args v, S.post x args v ≤ Q x args v * Assn.gc)
    (hD : ∀ x args h c, S.pre x args h c → (∀ a ∈ D x args, h a ≠ none) ∧
      ∀ v h' c', Q x args v h' c' → ∀ a ∈ D x args, h' a = none) :
    Meets w p f ⟨S.pre, fun x args v => Q x args v * ⨆ m, Assn.cells (D x args) m⟩ := by
  obtain ⟨body, hb, ht⟩ := hS
  refine ⟨body, hb, fun x args => ?_⟩
  have ht' := (ht x args).mono_post (Q' := fun o _ => Q x args o.value * Assn.gc)
    (fun o _ => hpost x args o.value)
  refine tri_reclaim ht' (fun ρ h c hP => ?_)
  obtain ⟨-, hpre⟩ := Assn.pure_mul_apply.mp hP
  obtain ⟨h1, h2⟩ := hD x args h c hpre
  exact ⟨h1, fun o _ h' c' hq => h2 o.value h' c' hq⟩

/-- The cells of an interval give a block. -/
theorem block_of_cells (a n : ℕ) :
    (⨆ m, Assn.cells (Set.Ico a (a + n)) m) ≤ Assn.block a n := by
  rw [iSup_le_iff]
  intro m
  have hl : ((List.range n).map fun i => m (a + i)).length = n := by simp
  refine le_trans (le_of_eq ?_) (Assn.list_le_block hl)
  rw [Assn.list_eq_cells, hl]
  apply Assn.cells_congr
  intro x hx
  simp only [Set.mem_Ico] at hx
  show m x = ((List.range n).map fun i => m (a + i)).getD (x - a) 0
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1
  omega

/-! ## Which cells an assertion owns -/

/-- Every heap of `P` owns every cell of `D`. -/
def Owns (D : Set ℕ) (P : Assn) : Prop := ∀ h c, P h c → ∀ a ∈ D, h a ≠ none

/-- No heap of `P` owns a cell of `D`. -/
def Avoids (D : Set ℕ) (P : Assn) : Prop := ∀ h c, P h c → ∀ a ∈ D, h a = none

theorem Owns.mul_left {D : Set ℕ} {P : Assn} (hP : Owns D P) (Q : Assn) : Owns D (P * Q) := by
  rintro h c ⟨h₁, h₂, c₁, c₂, -, rfl, -, hP₁, -⟩ a ha
  have := hP h₁ c₁ hP₁ a ha
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => exact absurd h₁a this
  | some v => simp

theorem Owns.mul_right {D : Set ℕ} {Q : Assn} (hQ : Owns D Q) (P : Assn) : Owns D (P * Q) := by
  rintro h c ⟨h₁, h₂, c₁, c₂, -, rfl, -, -, hQ₂⟩ a ha
  have := hQ h₂ c₂ hQ₂ a ha
  rw [Heap.union_apply]
  cases h₁a : h₁ a with
  | none => simpa using this
  | some v => simp

theorem Avoids.mul {D : Set ℕ} {P Q : Assn} (hP : Avoids D P) (hQ : Avoids D Q) :
    Avoids D (P * Q) := by
  rintro h c ⟨h₁, h₂, c₁, c₂, -, rfl, -, hP₁, hQ₂⟩ a ha
  rw [Heap.union_apply, hP h₁ c₁ hP₁ a ha, hQ h₂ c₂ hQ₂ a ha]
  rfl

theorem Avoids.iSup {ι : Sort*} {D : Set ℕ} {P : ι → Assn} (hP : ∀ i, Avoids D (P i)) :
    Avoids D (⨆ i, P i) := by
  intro h c hh a ha
  obtain ⟨i, hi⟩ := (Assn.iSup_apply _ _ _).mp hh
  exact hP i h c hi a ha

theorem owns_list (a : ℕ) (l : List ℕ) : Owns (Set.Ico a (a + l.length)) (Assn.list a l) := by
  rw [Assn.list_eq_cells]
  rintro h c ⟨rfl, -⟩ x hx
  rw [Heap.restrict_apply_of_mem hx]
  simp

theorem avoids_list {D : Set ℕ} (a : ℕ) (l : List ℕ) (hD : Disjoint D (Set.Ico a (a + l.length))) :
    Avoids D (Assn.list a l) := by
  rw [Assn.list_eq_cells]
  rintro h c ⟨rfl, -⟩ x hx
  exact Heap.restrict_apply_of_not_mem (Set.disjoint_left.mp hD hx)

/-- Two parts of a separating conjunction own disjoint cells. -/
theorem disjoint_of_owns {D E : Set ℕ} {P Q : Assn} (hP : Owns D P) (hQ : Owns E Q) {h : Heap}
    {c : ℤ} (hh : (P * Q) h c) : Disjoint D E := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, -, -, hP₁, hQ₂⟩ := hh
  refine Set.disjoint_left.mpr fun a haD haE => ?_
  rcases hd a with h | h
  · exact hP h₁ c₁ hP₁ a haD h
  · exact hQ h₂ c₂ hQ₂ a haE h

end MinorDecomp
