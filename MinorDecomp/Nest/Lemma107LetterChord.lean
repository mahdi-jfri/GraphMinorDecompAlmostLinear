module

public import MinorDecomp.Nest.SplitCellRef
public import MinorDecomp.Nest.Lemma107PlanarCore
import all MinorDecomp.Nest.CycleSplit
import all MinorDecomp.Nest.StripRect
import MinorDecomp.Wram.FastArithHook

/-!
# Pieces of a sphere cut off by labelled cycles (Lemma 10.7 for one letter)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) reads, for a crosscap or a
handle, the closed inside of the last face cycle `D_{3n+2}` as a cycle of pieces around the one
opening. Each piece is one side of a cycle in a sphere: the refined outer annulus, or a refined
rectangle with its cap. The cycle runs along chords (traced paths of the graph) and along arcs of
one face. We cut each piece off with `NodeMap.splitSide`.

A cycle here is given by its flags and the node labels along it. This file proves:

* `letterIsCycle_of_labels`: flags whose labels are distinct, and whose next labels follow the
  list, form a cycle;
* `letterSplit_bdry_faceLabs`: the face that seals the cut has exactly these labels, and it is
  simple.
-/

namespace MinorDecomp

public section

/-- Two flags at the same vertex of a valid node map carry the same label. -/
theorem letterLab_eq_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (h : M.SameVertex a b) : M.lab a = M.lab b :=
  nodeMap_lab_eq_of_sameVertex hM h

/-- **A labelled cycle.** In a valid node map, a list `C` of at least three flags is a cycle when
its labels `ν` are distinct and the other end (`t0`) of each flag carries the next label. The
labels give distinct vertices, and equal labels give the same vertex (validity of the map). -/
theorem letterIsCycle_of_labels {M : NodeMap} (hM : M.IsValid) {C : List (Fin M.F)}
    {ν : List ℕ} (hlen : C.length = ν.length) (h3 : 3 ≤ ν.length) (hnd : ν.Nodup)
    (hlab : ∀ i : Fin C.length, M.lab C[i] = some (ν[i.1]'(hlen ▸ i.2)))
    (hnext : ∀ i : Fin C.length,
      M.lab (M.t0 C[i]) = some (ν[(i.1 + 1) % ν.length]'(Nat.mod_lt _ (by omega)))) :
    M.IsCycle C := by
  refine isCycle_of_distinct_verts hM.1 (by omega) (fun i j hij hsv => ?_) (fun i => ?_)
  · have h1 := letterLab_eq_of_sameVertex hM hsv
    rw [hlab i, hlab j] at h1
    have h2 := Option.some.inj h1
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h2))
  · have hj : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ (by omega)
    refine hM.2.2 _ _ (ν[(i.1 + 1) % ν.length]'(Nat.mod_lt _ (by omega))) (hnext i) ?_
    have := hlab ⟨(i.1 + 1) % C.length, hj⟩
    simp only [Fin.getElem_fin] at this
    rw [this]
    congr 2
    exact congrArg (fun k => (i.1 + 1) % k) hlen

/-- **The sealing face of a cut.** Cutting a sphere along a cycle `C` whose flags carry the labels
`ν` leaves a simple face (`splitBdryFlag`) whose labels, read from that flag, are exactly `ν`. -/
theorem letterSplit_bdry_faceLabs {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (side : Fin M.F) {ν : List ℕ}
    (hlen : C.length = ν.length)
    (hlab : ∀ i : Fin C.length, M.lab C[i] = some (ν[i.1]'(hlen ▸ i.2))) :
    (M.splitSide hM hχ C hC side).IsSimpleFace (M.toMap.splitBdryFlag hM.1 hχ C hC side) ∧
    (M.splitSide hM hχ C hC side).faceLabs (M.toMap.splitBdryFlag hM.1 hχ C hC side) =
      ν.map some := by
  refine ⟨Map.splitSide_bdryFace_isSimple hM.1 hχ hC, ?_⟩
  let S := M.toMap.splitSide hM.1 hχ C hC side
  let b := M.toMap.splitBdryFlag hM.1 hχ C hC side
  have hfl : S.faceLength b = C.length := Map.splitSide_bdryFace_length hM.1 hχ hC
  apply List.ext_getElem
  · simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn]
    exact hfl.trans hlen
  · intro k hk1 hk2
    have hk : k < C.length := by
      simp only [NodeMap.faceLabs, Map.faceFlags, List.length_map, List.length_ofFn] at hk1
      exact hfl ▸ hk1
    simp only [NodeMap.faceLabs, Map.faceFlags, List.getElem_map, List.getElem_ofFn]
    change M.lab (M.toMap.splitOut hM.1 hχ C hC side (S.faceStep^[k] b)) = _
    rw [Map.splitSide_bdryFace_iterate]
    have hmod : (⟨k % C.length, Nat.mod_lt _ hC.1⟩ : Fin C.length) = ⟨k, hk⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hmod]
    have hsv : M.toMap.SameVertex (C[k]'hk) (M.toMap.t2 (normCycleFlag M.toMap C side ⟨k, hk⟩)) :=
      (normCycleFlag_sameVertex ⟨k, hk⟩).trans (M.toMap.sameVertex_t2 _)
    rw [← letterLab_eq_of_sameVertex hM hsv]
    exact hlab ⟨k, hk⟩

end

end MinorDecomp
