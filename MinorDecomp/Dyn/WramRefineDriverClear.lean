module

public import MinorDecomp.Dyn.WramZetaTrace0
public import MinorDecomp.Dyn.WramPrefixList
import MinorDecomp.Wram.FastArithHook

/-!
# Clearing the closure marks at the end of `refRefine`

The closure stage of `refRefine` (`refZetaStage`) marks the vertices of the closure `X` in an
array `inX` of `n` words, which must be all zero on entry. To keep the cost of `refRefine`
independent of `n`, the driver does not zero `inX` at the start. Instead it clears the marks it
set at the end of the run with `tdSetMarks` and the value `0`, in time `O(|X| + 1)`, using the
list `xToV` of the marked vertices. This file shows that this gives the zero array back, so the
next run of `refZetaStage` finds the marks of the empty set.
-/

@[expose] public section

namespace MinorDecomp.Dyn

section RefClearMarks

/-- The marks of a set `S`, cleared at the positions in `xToV` by `tdSetMarks`, give the zero
array. -/
lemma markSetRep_setMarks_zero {n : ℕ} {inX xToV vToX : List ℕ} {S : Finset ℕ}
    (h : MarkSetRep n inX xToV vToX S) :
    setMarksModel xToV inX 0 xToV.length = List.replicate n 0 := by
  obtain ⟨hlen, -, -, hget, -, hmem, -⟩ := h
  apply List.ext_getElem
  · rw [setMarksModel_length, List.length_replicate, hlen]
  · intro v h1 h2
    rw [List.getElem_replicate]
    have hv : v < inX.length := by rw [setMarksModel_length] at h1; exact h1
    rw [← List.getD_eq_getElem _ 0 h1, setMarksModel_getD hv]
    split_ifs with hx
    · rfl
    · have hvS : v ∉ S := fun hS => hx (by
        obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp ((hmem v).mpr hS)
        exact ⟨j, hj, by rw [List.getD_eq_getElem _ 0 hj]; exact hjv⟩)
      rw [hget v (by wr_omega)]
      simp only [hvS, ↓reduceIte]

/-- The bounds that `tdSetMarks` needs to clear the marks of a set `S` at the positions in
`xToV`. -/
lemma markSetRep_setMarks_pre {n : ℕ} {inX xToV vToX : List ℕ} {S : Finset ℕ}
    (h : MarkSetRep n inX xToV vToX S) :
    ∀ i (hi : i < xToV.length), xToV[i]'hi < inX.length := by
  obtain ⟨hlen, -, hS, -, -, hmem, -⟩ := h
  intro i hi
  rw [hlen]
  exact hS _ ((hmem _).mp (List.getElem_mem hi))

end RefClearMarks

end MinorDecomp.Dyn
