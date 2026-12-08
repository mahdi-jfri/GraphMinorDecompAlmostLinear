module

public import MinorDecomp.Statement.Society
import MinorDecomp.Wram.FastArithHook

/-!
# Disjoint `A–B` paths and `A–B` separators

This file defines `A–B` paths, families of vertex-disjoint `A–B` paths, and `A–B` separators in an
induced subgraph `G[V]` of a graph `G` (which may have loops and parallel edges), using `Path` and
`Path.IsPathIn` from `MinorDecomp/Statement/Society.lean`.

An `A–B` path starts in `A`, ends in `B`, and has no other vertex in `A ∪ B` (allowing length zero,
a single vertex in `A ∩ B`). We also prove that every path in `G[V]` starting in `A` and ending in
`B` contains an `A–B` subpath on a subset of its vertices, so an `A–B` separator meets every path
from `A` to `B` in `G[V]`.
-/

@[expose] public section

namespace MinorDecomp.Flow

/-! ## Definitions -/

/-- `P` is an `A–B` path in `G[V]`: a path of `G` with all vertices in `V`, starting in `A`, ending
in `B`, and with no other vertex in `A ∪ B`. A path of length zero (`P.verts = [v]`) is allowed when
`v ∈ V ∩ A ∩ B`. -/
def IsABPath (G : Graph) (V A B : Set ℕ) (P : Path) : Prop :=
  P.IsPathIn G V {j | j < G.m} ∧
  P.first ∈ A ∧ P.last ∈ B ∧
  (∀ v ∈ P.verts, v ∈ A → v = P.first) ∧
  (∀ v ∈ P.verts, v ∈ B → v = P.last)

/-- A family of paths is pairwise vertex-disjoint. -/
def AreDisjointPaths (ps : List Path) : Prop :=
  ∀ i j : Fin ps.length, i ≠ j → ∀ v ∈ ps[i].verts, v ∉ ps[j].verts

/-- A family of pairwise vertex-disjoint `A–B` paths in `G[V]`. -/
def IsDisjointABPaths (G : Graph) (V A B : Set ℕ) (ps : List Path) : Prop :=
  (∀ P ∈ ps, IsABPath G V A B P) ∧ AreDisjointPaths ps

/-- `S` is an `A–B` separator in `G[V]`: a subset of `V` that meets every `A–B` path in `G[V]`. -/
def IsABSeparator (G : Graph) (V A B S : Set ℕ) : Prop :=
  S ⊆ V ∧ ∀ P : Path, IsABPath G V A B P → ∃ v ∈ P.verts, v ∈ S

/-- `A_side` is a reachable side of the `A–B` separator `S` in `G[V]`: `S ⊆ A_side ⊆ V`, every
source in `V ∩ A` lies in `A_side`, every sink in `V ∩ B` lies outside `A_side \ S`, and no edge
of `G` joins `A_side \ S` to `V \ A_side`. -/
def IsReachableSide (G : Graph) (V A B S A_side : Set ℕ) : Prop :=
  S ⊆ A_side ∧ A_side ⊆ V ∧
  (V ∩ A) ⊆ A_side ∧
  (∀ v ∈ V, v ∈ B → v ∈ A_side → v ∈ S) ∧
  (∀ u ∈ A_side \ S, ∀ v ∈ V \ A_side, ¬ G.adj.Adj u v)

/-! ## Basic path lemmas -/

theorem path_first_eq_getElem {P : Path} (h : P.verts ≠ []) :
    P.first = P.verts[0]'(List.length_pos_of_ne_nil h) := by
  rcases P with ⟨vs, es⟩
  cases vs with
  | nil => exact absurd rfl h
  | cons x xs => rfl

private theorem getLastD_eq_getLast {l : List ℕ} (h : l ≠ []) :
    l.getLastD 0 = l.getLast h := by
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => exact ih (List.cons_ne_nil _ _)

theorem path_last_eq_getElem {P : Path} (h : P.verts ≠ []) :
    P.last = P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil h; omega) := by
  rw [Path.last, getLastD_eq_getLast h, List.getLast_eq_getElem]

theorem path_first_mem {P : Path} (h : P.verts ≠ []) : P.first ∈ P.verts := by
  rw [path_first_eq_getElem h]; exact List.getElem_mem _

theorem path_last_mem {P : Path} (h : P.verts ≠ []) : P.last ∈ P.verts := by
  rw [path_last_eq_getElem h]; exact List.getElem_mem _

/-! ## Subpath restricting -/

private theorem subpath_isPathIn {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) {i j : ℕ} (hij : i ≤ j) (hj : j < P.verts.length) :
    Path.IsPathIn G V E ⟨(P.verts.drop i).take (j - i + 1), (P.edges.drop i).take (j - i)⟩ := by
  rcases hP with ⟨hne, hnd, hlen, hV, hE⟩
  have hvl : ((P.verts.drop i).take (j - i + 1)).length = j - i + 1 := by
    simp; omega
  have hel : ((P.edges.drop i).take (j - i)).length = j - i := by
    simp; omega
  refine ⟨?_, ?_, by dsimp only; omega, ?_, ?_⟩
  · intro h; dsimp only at h; rw [h] at hvl; simp at hvl
  · exact (hnd.sublist (List.drop_sublist i P.verts)).sublist (List.take_sublist _ _)
  · intro v hv
    exact hV v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  · intro ⟨r, hr⟩
    dsimp only at hr ⊢
    have hr' : r < j - i := by omega
    have hir : i + r < P.edges.length := by omega
    obtain ⟨hm, hmem, hjoin⟩ := hE ⟨i + r, hir⟩
    have hge : ((P.edges.drop i).take (j - i))[r]'hr = P.edges[i + r]'hir := by
      rw [List.getElem_take, List.getElem_drop]
    have hgv0 : ((P.verts.drop i).take (j - i + 1)).getD r 0 = P.verts.getD (i + r) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < ((P.verts.drop i).take (j - i + 1)).length),
        List.getElem?_eq_getElem (by omega : i + r < P.verts.length), Option.getD_some,
        List.getElem_take, List.getElem_drop]
    have hgv1 : ((P.verts.drop i).take (j - i + 1)).getD (r + 1) 0 =
        P.verts.getD (i + r + 1) 0 := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : r + 1 < ((P.verts.drop i).take (j - i + 1)).length),
        Nat.add_assoc,
        List.getElem?_eq_getElem (by omega : i + (r + 1) < P.verts.length), Option.getD_some,
        List.getElem_take, List.getElem_drop]
    simp only [Fin.getElem_fin] at hm hmem hjoin ⊢
    refine ⟨hge.symm ▸ hm, hge.symm ▸ hmem, ?_⟩
    rw [hgv0, hgv1]
    have hfin : (⟨((P.edges.drop i).take (j - i))[r]'hr, hge.symm ▸ hm⟩ : Fin G.m) =
        ⟨P.edges[i + r]'hir, hm⟩ := Fin.ext hge
    rw [hfin]
    exact hjoin

/-- Every path in `G[V]` starting in `A` and ending in `B` contains an `A–B` subpath whose vertices
form a subset of its vertices. -/
theorem exists_isABPath_of_path {G : Graph} {V A B : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V {j | j < G.m}) (hA : P.first ∈ A) (hB : P.last ∈ B) :
    ∃ Q : Path, IsABPath G V A B Q ∧ ∀ v ∈ Q.verts, v ∈ P.verts := by
  classical
  have hpos : 0 < P.verts.length := List.length_pos_of_ne_nil hP.1
  -- Let `j` be the smallest index whose vertex is in `B`.
  have hexB : ∃ j : ℕ, ∃ hj : j < P.verts.length, P.verts[j]'hj ∈ B :=
    ⟨P.verts.length - 1, by omega, by rwa [← path_last_eq_getElem hP.1]⟩
  let j := Nat.find hexB
  have hj_spec : ∃ hj : j < P.verts.length, P.verts[j]'hj ∈ B := Nat.find_spec hexB
  obtain ⟨hj, hjB⟩ := hj_spec
  have hj_min : ∀ t < j, ∀ ht : t < P.verts.length, P.verts[t]'ht ∉ B := fun t ht ht' htB =>
    Nat.find_min hexB ht ⟨ht', htB⟩
  -- Let `i ≤ j` be the largest index ≤ `j` whose vertex is in `A`.
  have hS_ne : ((Finset.range (j + 1)).filter fun t =>
      ∃ ht : t < P.verts.length, P.verts[t]'ht ∈ A).Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos, ?_⟩⟩
    rwa [← path_first_eq_getElem hP.1]
  let S := (Finset.range (j + 1)).filter fun t => ∃ ht : t < P.verts.length, P.verts[t]'ht ∈ A
  let i := S.max' hS_ne
  have hi_mem : i ∈ S := Finset.max'_mem S hS_ne
  have hi_le : i ≤ j := by
    have := (Finset.mem_filter.mp hi_mem).1
    rw [Finset.mem_range] at this; omega
  obtain ⟨hi, hiA⟩ := (Finset.mem_filter.mp hi_mem).2
  have hi_max : ∀ t, i < t → t ≤ j → ∀ ht : t < P.verts.length, P.verts[t]'ht ∉ A := by
    intro t hit htj ht htA
    have htm : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, htA⟩
    have := Finset.le_max' S t htm
    omega
  let Q : Path := ⟨(P.verts.drop i).take (j - i + 1), (P.edges.drop i).take (j - i)⟩
  have hQ_path := subpath_isPathIn hP hi_le hj
  have hQlen : Q.verts.length = j - i + 1 := by simp [Q]; omega
  have hQ_get : ∀ r (hr : r < Q.verts.length),
      Q.verts[r]'hr = P.verts[i + r]'(by omega) := fun r hr => by
    simp [Q]
  have hQ_first : Q.first = P.verts[i]'hi := by
    rw [path_first_eq_getElem hQ_path.1, hQ_get 0 (by omega)]; simp
  have hQ_last : Q.last = P.verts[j]'hj := by
    rw [path_last_eq_getElem hQ_path.1, hQ_get (Q.verts.length - 1) (by omega)]
    congr 1; omega
  refine ⟨Q, ⟨hQ_path, hQ_first ▸ hiA, hQ_last ▸ hjB, ?_, ?_⟩, ?_⟩
  · intro v hv hvA
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
    rw [hQ_get r hr] at hvA ⊢
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · rw [hQ_first]; simp
    · exact absurd hvA (hi_max (i + r) (by omega) (by omega) (by omega))
  · intro v hv hvB
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
    rw [hQ_get r hr] at hvB ⊢
    by_cases hrend : i + r = j
    · rw [hQ_last]; simp [hrend]
    · exact absurd hvB (hj_min (i + r) (by omega) (by omega))
  · intro v hv
    exact List.mem_of_mem_drop (List.mem_of_mem_take hv)

/-- An `A–B` separator in `G[V]` meets every path in `G[V]` starting in `A` and ending in `B`. -/
theorem IsABSeparator.meets_path {G : Graph} {V A B S : Set ℕ}
    (hS : IsABSeparator G V A B S) {P : Path} (hP : P.IsPathIn G V {j | j < G.m})
    (hA : P.first ∈ A) (hB : P.last ∈ B) : ∃ v ∈ P.verts, v ∈ S := by
  obtain ⟨Q, hQ, hsub⟩ := exists_isABPath_of_path hP hA hB
  obtain ⟨v, hvQ, hvS⟩ := hS.2 Q hQ
  exact ⟨v, hsub v hvQ, hvS⟩

end MinorDecomp.Flow
