module

public import MinorDecomp.Wall.FlatTransAlgoStripMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Boundaries trimmed to the outer paths of a strip

Lemma 10.6 (`lem:strip-cuts`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time*, returns planar strips `Q` of `S - Z` with boundaries `XQ` and `YQ`. Lemma
10.7 (`lem:band-step`) uses each strip with boundaries that start and end at the ends of its outer
paths. The strip program cuts its boundaries in this way. Each boundary is the part of a longer
boundary between the ends of the first and the last path of the strip. Here we state this trim and
prove it for such cuts.

1. `stripRail`: path `i` of the strip, that is, path `i` of `Q` turned to start on `XQ`, with its
   edges read in `S.graph`.
2. `StripBanksTrimmed`: `XQ` runs from the first end of path `0` to that of the last path, and
   `YQ` runs from the last end of the last path to that of path `0`.
3. `stripBanksTrimmed_subSlice`: boundaries cut by `subSlice` between the ends of the outer paths
   are trimmed.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Path `i` of a planar strip `Q` of `S - Z` with boundary `XQ`: path `i` of `Q`, turned to start
on `XQ`, with its edges read in `G` through `delEdgeOrig`. -/
def stripRail (G : Graph) (Z : Finset ℕ) (Q : Transaction) (XQ : List ℕ) (i : ℕ) : Path :=
  let P := Q.paths.getD i ⟨[], []⟩
  let P' := if P.first ∈ XQ then P else P.reverse
  ⟨P'.verts, P'.edges.map fun j => (delEdgeOrig G Z).getD j 0⟩

/-- The boundaries `XQ`, `YQ` of a planar strip with `n` paths are trimmed to the paths: `XQ` runs
from the first end of path `0` to that of path `n - 1`, and `YQ` from the last end of path
`n - 1` to that of path `0`. -/
def StripBanksTrimmed (G : Graph) (Z : Finset ℕ) (Q : Transaction) (XQ YQ : List ℕ) (n : ℕ) :
    Prop :=
  XQ.head? = some (stripRail G Z Q XQ 0).first ∧
  XQ.getLast? = some (stripRail G Z Q XQ (n - 1)).first ∧
  YQ.head? = some (stripRail G Z Q XQ (n - 1)).last ∧
  YQ.getLast? = some (stripRail G Z Q XQ 0).last

/-- The part of `l` from the place of `a` to the place of `b` starts at `a`. -/
private theorem subSlice_idxOf_head? {l : List ℕ} {a : ℕ} (b : ℕ) (ha : a ∈ l) :
    (subSlice l (l.idxOf a) (l.idxOf b)).head? = some a := by
  have hlt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  simp only [subSlice, List.head?_take, Nat.add_one_ne_zero, ↓reduceIte, List.head?_drop,
    List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-- The part of `l` from the place of `a` to the place of `b` ends at `b`, when `a` comes no later
than `b`. -/
private theorem subSlice_idxOf_getLast? {l : List ℕ} {a b : ℕ} (hb : b ∈ l)
    (hab : l.idxOf a ≤ l.idxOf b) :
    (subSlice l (l.idxOf a) (l.idxOf b)).getLast? = some b := by
  have hlt : l.idxOf b < l.length := List.idxOf_lt_length_iff.mpr hb
  have hlen : (subSlice l (l.idxOf a) (l.idxOf b)).length = l.idxOf b - l.idxOf a + 1 := by
    simp only [subSlice, List.length_take, List.length_drop]; wr_omega
  rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel]
  simp only [subSlice, List.getElem?_take, Nat.lt_add_one, ↓reduceIte, List.getElem?_drop]
  rw [Nat.add_sub_cancel' hab, List.getElem?_eq_getElem hlt, List.getElem_idxOf]

/-- Path `i` of the lift of `Q_orig` has the vertices of path `i` of `Q_orig`, when that path
starts on `XQ`: the lift keeps the vertices, so the path is not turned. -/
private theorem stripRail_canonicalLiftTx_verts {G : Graph} {Z : Finset ℕ} {Q_orig : Transaction}
    {XQ : List ℕ} {i : ℕ} (h : (Q_orig.paths.getD i ⟨[], []⟩).first ∈ XQ) :
    (stripRail G Z (canonicalLiftTx G Z Q_orig) XQ i).verts =
      (Q_orig.paths.getD i ⟨[], []⟩).verts := by
  have hget : (canonicalLiftTx G Z Q_orig).paths.getD i ⟨[], []⟩ =
      canonicalLiftPath G Z (Q_orig.paths.getD i ⟨[], []⟩) :=
    List.getD_map (f := canonicalLiftPath G Z) (l := Q_orig.paths) (n := i) (d := ⟨[], []⟩)
  have h' : (canonicalLiftPath G Z (Q_orig.paths.getD i ⟨[], []⟩)).first ∈ XQ := h
  simp only [stripRail, hget, h', ↓reduceIte]
  rfl

/-- Boundaries cut by `subSlice` between the ends of the outer paths `P₀` and `P₁` of `Q_orig` are
trimmed to the paths of the lift of `Q_orig`. The first ends lie on `Xall` with `P₀` first, and
the last ends lie on `Yall` with `P₁` first. -/
theorem stripBanksTrimmed_subSlice (G : Graph) (Z : Finset ℕ) {Q_orig : Transaction}
    {Xall Yall : List ℕ} {n : ℕ} {P₀ P₁ : Path}
    (h₀ : Q_orig.paths.getD 0 ⟨[], []⟩ = P₀) (h₁ : Q_orig.paths.getD (n - 1) ⟨[], []⟩ = P₁)
    (hx₀ : P₀.first ∈ Xall) (hx₁ : P₁.first ∈ Xall)
    (hx : Xall.idxOf P₀.first ≤ Xall.idxOf P₁.first)
    (hy₁ : P₁.last ∈ Yall) (hy₀ : P₀.last ∈ Yall)
    (hy : Yall.idxOf P₁.last ≤ Yall.idxOf P₀.last) :
    StripBanksTrimmed G Z (canonicalLiftTx G Z Q_orig)
      (subSlice Xall (Xall.idxOf P₀.first) (Xall.idxOf P₁.first))
      (subSlice Yall (Yall.idxOf P₁.last) (Yall.idxOf P₀.last)) n := by
  have hX₀ := subSlice_idxOf_head? P₁.first hx₀
  have hX₁ := subSlice_idxOf_getLast? hx₁ hx
  have hv₀ : (stripRail G Z (canonicalLiftTx G Z Q_orig)
      (subSlice Xall (Xall.idxOf P₀.first) (Xall.idxOf P₁.first)) 0).verts = P₀.verts := by
    rw [stripRail_canonicalLiftTx_verts
      (by rw [h₀]; exact List.mem_of_mem_head? (Option.mem_def.mpr hX₀)), h₀]
  have hv₁ : (stripRail G Z (canonicalLiftTx G Z Q_orig)
      (subSlice Xall (Xall.idxOf P₀.first) (Xall.idxOf P₁.first)) (n - 1)).verts = P₁.verts := by
    rw [stripRail_canonicalLiftTx_verts (by rw [h₁]; exact List.mem_of_getLast? hX₁), h₁]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX₀]; exact congrArg (fun l => some (List.headD l 0)) hv₀.symm
  · rw [hX₁]; exact congrArg (fun l => some (List.headD l 0)) hv₁.symm
  · rw [subSlice_idxOf_head? P₀.last hy₁]; exact congrArg (fun l => some (List.getLastD l 0)) hv₁.symm
  · rw [subSlice_idxOf_getLast? hy₀ hy]; exact congrArg (fun l => some (List.getLastD l 0)) hv₀.symm

end

end MinorDecomp.Wall
