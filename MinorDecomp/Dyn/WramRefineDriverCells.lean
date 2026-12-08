module

public import WordRAM.Sep.Layouts
public import WordRAM.Sep.Exec
import MinorDecomp.Wram.FastArithHook

/-!
# Disjoint arrays fit in the memory together

The word facts of `sep_words` bound each array on its own: an array of `L` words at `a` has
`a + L ≤ 2 ^ w`. Some callees need a bound on the sum of the sizes of several arrays, for
instance the witness rebuild, whose bound adds the size of the table of the automaton, the size of
the rows of the states and the size of its scratch. Arrays in a separating conjunction own
disjoint cells, and every owned cell has an address below `2 ^ w`, so their sizes add up to at
most `2 ^ w`.

* `cellCount w h`: the number of owned cells of the heap `h` with an address below `2 ^ w`.
* `OwnsCells w P N`: an assertion that owns at least `N` cells, with instances for lists, blocks
  and products.
* `refTogether P`: the assertion `P` as one atom. Its word fact (an instance of `AtomWords`) is
  `N ≤ 2 ^ w`, so `sep_words` gives the bound on the sum once a proof groups the arrays with
  `sep_apply`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep

section RefCells

/-- The number of owned cells of `h` with an address below `2 ^ w`. -/
noncomputable def cellCount (w : ℕ) (h : Heap) : ℕ :=
  ((Finset.range (2 ^ w)).filter fun x => (h x).isSome).card

/-- At most `2 ^ w` cells have an address below `2 ^ w`. -/
lemma cellCount_le (w : ℕ) (h : Heap) : cellCount w h ≤ 2 ^ w :=
  le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])

/-- The cells of two disjoint heaps add up. -/
lemma cellCount_union {w : ℕ} {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    cellCount w (h₁.union h₂) = cellCount w h₁ + cellCount w h₂ := by
  unfold cellCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    have hx : ((h₁.union h₂) x).isSome = ((h₁ x).isSome || (h₂ x).isSome) := by
      rw [Heap.union_apply]
      cases h₁ x <;> rfl
    simp only [Finset.mem_filter, Finset.mem_union, hx, Bool.or_eq_true]
    tauto
  · rw [Finset.disjoint_filter]
    intro x _ h1 h2
    rcases hd x with h | h <;> simp [h] at h1 h2

/-- A heap of one cell with an address below `2 ^ w` has one cell. -/
lemma cellCount_single {w a v : ℕ} (ha : a < 2 ^ w) : cellCount w (Heap.single a v) = 1 := by
  unfold cellCount
  rw [Finset.card_eq_one]
  refine ⟨a, Finset.ext fun x => ?_⟩
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  by_cases hx : x = a
  · subst hx
    simp [Heap.single, ha]
  · simp [Heap.single, hx]

/-- The assertion `P` owns at least `N` cells with an address below `2 ^ w`, whenever all its
addresses are below `2 ^ w`. -/
class OwnsCells (w : ℕ) (P : Assn) (N : outParam ℕ) : Prop where
  le : ∀ h c, P h c → h.AddrOk w → N ≤ cellCount w h

/-- A list owns one cell for each entry. -/
instance OwnsCells.list {w a : ℕ} {l : List ℕ} : OwnsCells w (Assn.list a l) l.length := by
  induction l generalizing a with
  | nil => exact ⟨fun _ _ _ _ => Nat.zero_le _⟩
  | cons x xs ih =>
    refine ⟨fun h c hP hok => ?_⟩
    rw [Assn.list_cons] at hP
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, ⟨rfl, -⟩, h2P⟩ := hP
    rw [Heap.addrOk_union] at hok
    rw [cellCount_union hd, cellCount_single (Heap.addrOk_single.mp hok.1)]
    have := (ih (a := a + 1)).le h₂ c₂ h2P hok.2
    simp only [List.length_cons]
    omega

/-- A block of `n` words owns `n` cells. -/
instance OwnsCells.block {w a n : ℕ} : OwnsCells w (Assn.block a n) n := by
  refine ⟨fun h c hP hok => ?_⟩
  simp only [Assn.block, Assn.iSup_apply] at hP
  obtain ⟨l, h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨hlen, rfl, rfl⟩, h2⟩ := hP
  rw [Heap.empty_union] at hok ⊢
  rw [← hlen]
  exact OwnsCells.list.le h₂ c₂ h2 hok

/-- The cells of the two parts of a separating conjunction add up. -/
instance OwnsCells.mul {w N N' : ℕ} {P Q : Assn} [hP : OwnsCells w P N] [hQ : OwnsCells w Q N'] :
    OwnsCells w (P * Q) (N + N') := ⟨fun h c hPQ hok => by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, h1, h2⟩ := Assn.mul_apply.mp hPQ
  rw [Heap.addrOk_union] at hok
  rw [cellCount_union hd]
  exact Nat.add_le_add (hP.le _ _ h1 hok.1) (hQ.le _ _ h2 hok.2)⟩

/-- The assertion `P`, kept as one atom of a state, so that its word fact counts its cells. -/
def refTogether (P : Assn) : Assn := P

/-- The word fact of `refTogether P`: the cells that `P` owns fit in the memory. -/
instance atomWords_refTogether {w N : ℕ} {P : Assn} [hP : OwnsCells w P N] :
    AtomWords w (refTogether P) (N ≤ 2 ^ w) :=
  ⟨fun h c hP' hok _ _ _ => le_trans (hP.le h c hP' hok) (cellCount_le w h)⟩

end RefCells

end MinorDecomp.Dyn
