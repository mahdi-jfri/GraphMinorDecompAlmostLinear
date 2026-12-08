module

public import MinorDecomp.Planarity.Spec
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Target incidences in input edge order

Two uses of the adjacency builder give the arrays for the planarity test.
One stream carries the opposite endpoint, and the other carries the
original edge index. Both streams scan the oriented edge sides in input order.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM.Std Planarity

/-- Directed edge sides, with a payload formed from the head and edge index. -/
def planarIncidenceStream (payload : ℕ → ℕ → ℕ) (G : Graph) : List (ℕ × ℕ) :=
  G.edges.zipIdx.flatMap fun ((a, b), i) => [(a, payload b i), (b, payload a i)]

private theorem adjOf_incidenceStream_aux (payload : ℕ → ℕ → ℕ)
    (es : List ((ℕ × ℕ) × ℕ)) (u : ℕ)
    (h : ∀ e ∈ es, e.1.1 ≠ e.1.2) :
    adjOf (es.flatMap fun ((a, b), i) => [(a, payload b i), (b, payload a i)]) u =
      (es.filterMap fun ((a, b), i) =>
        if a = u then some (payload b i)
        else if b = u then some (payload a i) else none) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨⟨a, b⟩, i⟩ := e
    have hab := h ((a, b), i) (by simp)
    have ht : ∀ e ∈ es, e.1.1 ≠ e.1.2 :=
      fun e he => h e (List.mem_cons_of_mem _ he)
    have hind := ih ht
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, adjOf] at hind ⊢
    by_cases ha : a = u
    · subst u
      simp [hab.symm, hind]
    · by_cases hb : b = u <;> simp [ha, hb, hind]

/-- Grouping the streams by tail gives the incidence lists required by the
planarity test, with the same order for both payloads. -/
theorem adjOf_planarIncidenceStream {G : Graph} (hG : G.IsSimple)
    (payload : ℕ → ℕ → ℕ) (u : ℕ) :
    adjOf (planarIncidenceStream payload G) u =
      (incidences G u).map (fun p => payload p.1 p.2) := by
  unfold planarIncidenceStream incidences
  rw [adjOf_incidenceStream_aux]
  · rw [List.map_filterMap]
    apply List.filterMap_congr
    rintro ⟨⟨a, b⟩, i⟩ _
    by_cases ha : a = u <;> by_cases hb : b = u <;> simp [ha, hb]
  · intro e he
    exact hG.2.1 e.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp he))

/-- Each original edge contributes two records. -/
theorem planarIncidenceStream_length (G : Graph) (payload : ℕ → ℕ → ℕ) :
    (planarIncidenceStream payload G).length = 2 * G.m := by
  unfold planarIncidenceStream
  rw [List.length_flatMap]
  have he (x : (ℕ × ℕ) × ℕ) :
      (match x with | ((a, b), i) => [(a, payload b i), (b, payload a i)]).length = 2 := by
    rcases x with ⟨⟨a, b⟩, i⟩
    rfl
  simp only [he, List.map_const', List.sum_replicate, List.length_zipIdx, Graph.m, nsmul_eq_mul]
  exact Nat.mul_comm _ _

/-- The source of every directed record is an original vertex. -/
theorem planarIncidenceStream_tail {G : Graph} (hG : G.IsValid) (payload : ℕ → ℕ → ℕ)
    {x : ℕ × ℕ} (hx : x ∈ planarIncidenceStream payload G) : x.1 < G.n := by
  unfold planarIncidenceStream at hx
  obtain ⟨⟨⟨a, b⟩, i⟩, hi, hx⟩ := List.mem_flatMap.mp hx
  have hav := hG (a, b) (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact hav.1
  · exact hav.2

end MinorDecomp
