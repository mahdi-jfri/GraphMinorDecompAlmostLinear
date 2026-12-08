module

public import MinorDecomp.Nest.Lemma103
public import WordRAM.Std.Array
import MinorDecomp.Wram.FastArithHook

/-!
# Orienting a path towards the first boundary

The construction of `OrthTransData` at the start of `find_flat_transaction`
(GSW Lemma 7.1, arXiv:2504.02532v1) orients each path from its first
boundary to its second boundary. This file implements that choice using the first-boundary
mark array. A path whose first vertex is not marked is reversed, including
its edge list, by the standard array reversal procedure.
-/

namespace MinorDecomp.Wall

open WordRAM WordRAM.Sep

@[expose] public section

/-- Orient a transaction path from the marked boundary. -/
def flatOrientedPath (P : Path) (bankMarks : List ℕ) : Path :=
  if bankMarks.getD P.first 0 = 0 then P.reverse else P

/-- Orient one path in place, preserving the boundary marks. -/
wram_def flatOrientPath (reverseP : ℕ) (mx, vp, vn, ep, en) {
  first := mem[vp]
  marked := mem[mx + first]
  if marked {
    return 0
  } else {
    unused := reverseP(vp, vn)
    unused := reverseP(ep, en)
    return 0
  }
}

/-- Path-orientation specification for the first step of `OrthTransData.build`.
The vertex and edge arrays are oriented together. Their lengths are preserved.
The first-boundary marks are read only. -/
def flatOrientPathSpec (w : ℕ) : Spec (Path × List ℕ) where
  pre := fun (P, marks) args => ⨆ (mx : ℕ) (vp : ℕ) (ep : ℕ),
    ⌜args = [mx, vp, P.verts.length, ep, P.edges.length] ∧ 1 < 2 ^ w ∧
      P.verts ≠ [] ∧ P.first < marks.length⌝ *
    Assn.list mx marks * Assn.list vp P.verts * Assn.list ep P.edges
  post := fun (P, marks) args v => ⨆ (mx : ℕ) (vp : ℕ) (ep : ℕ),
    ⌜args = [mx, vp, P.verts.length, ep, P.edges.length] ∧ v = 0⌝ *
    Assn.list mx marks * Assn.list vp (flatOrientedPath P marks).verts *
    Assn.list ep (flatOrientedPath P marks).edges

/-- Path orientation takes linear time in the vertex and edge lists. -/
theorem flatOrientPath_meets {w : ℕ} {p : Program} {f reverseP : ℕ}
    (hp : p.procs[f]? = some (flatOrientPath reverseP))
    (hrev : Meets w p reverseP ((WordRAM.Std.reverseSpec w).withCost fun xs _ =>
      21 * xs.length + 20)) :
    Meets w p f ((flatOrientPathSpec w).withCost fun x _ =>
      21 * (x.1.verts.length + x.1.edges.length) + 100) := by
  sep_enter ⟨P, marks⟩ with hw hne hfirst
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hne
  have hfv : P.verts[0]'hpos = P.first := by
    cases P with
    | mk verts edges =>
      cases verts with
      | nil => contradiction
      | cons x xs => rfl
  have hidx : P.verts[0]'hpos < marks.length := by rw [hfv]; exact hfirst
  have hm : marks[P.verts[0]'hpos]'hidx = marks.getD P.first 0 := by
    rw [← List.getD_eq_getElem marks 0 hidx, hfv]
  sep_step
  subst first
  sep_step
  subst marked
  sep_step
  · have hn : marks.getD P.first 0 ≠ 0 := by simpa only [hm] using hcond
    have hor : flatOrientedPath P marks = P := by
      unfold flatOrientedPath
      split
      · contradiction
      · rfl
    dsimp only [Spec.withCost, flatOrientPathSpec]
    rw [hor]
    sep_run
  · have hz : marks.getD P.first 0 = 0 := by simpa only [hm] using hcond
    have hor : flatOrientedPath P marks = P.reverse := by
      unfold flatOrientedPath
      split
      · rfl
      · contradiction
    dsimp only [Spec.withCost, flatOrientPathSpec]
    rw [hor]
    sep_step from P.verts
    sep_step from P.edges
    sep_run

/-- The chosen orientation is an original path or its reversal. -/
theorem flatOrientedPath_eq (P : Path) (marks : List ℕ) :
    flatOrientedPath P marks = P ∨ flatOrientedPath P marks = P.reverse := by
  unfold flatOrientedPath
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Orientation preserves the number of vertices in the path. -/
@[simp] theorem flatOrientedPath_verts_length (P : Path) (marks : List ℕ) :
    (flatOrientedPath P marks).verts.length = P.verts.length := by
  rcases flatOrientedPath_eq P marks with h | h
  · rw [h]
  · rw [h]; simp [Path.reverse]

/-- Orientation preserves the number of edges in the path. -/
@[simp] theorem flatOrientedPath_edges_length (P : Path) (marks : List ℕ) :
    (flatOrientedPath P marks).edges.length = P.edges.length := by
  rcases flatOrientedPath_eq P marks with h | h
  · rw [h]
  · rw [h]; simp [Path.reverse]

end

end MinorDecomp.Wall
