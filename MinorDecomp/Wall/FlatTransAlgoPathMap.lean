module

public import MinorDecomp.Wall.GallaiJumps
import MinorDecomp.Wram.FastArithHook

/-!
# Transport of the forest program's paths

The induced-subgraph program renumbers vertices. The forest pass uses these
numbers, while the mesh argument of GSW Lemma 7.1 uses original
vertices. An injective map preserving edges transports the path and family
conditions without changing the number of paths.
-/

namespace MinorDecomp.Wall

public section

/-- Taking internal vertices commutes with renumbering. -/
theorem flatPathInner_map {V W : Type*} (f : V → W) (P : List V) :
    pathInner (P.map f) = (pathInner P).map f := by
  simp only [pathInner, ← List.map_tail, ← List.map_dropLast]

/-- The union of the transported family is the transported union. -/
theorem flatUnionFamily_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (𝒜 : Finset (Finset V)) :
    unionFamily (𝒜.image (fun X => X.image f)) = (unionFamily 𝒜).image f := by
  classical
  ext v
  simp only [unionFamily, Finset.mem_biUnion, id_eq, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, hv⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u, ⟨X, hX, hu⟩, rfl⟩
  · rintro ⟨u, ⟨X, hX, hu⟩, rfl⟩
    exact ⟨X.image f, ⟨X, hX, rfl⟩, Finset.mem_image_of_mem f hu⟩

/-- An endpoint of a mapped path comes from an endpoint of the original path. -/
theorem flatPathEnds_map {V W : Type*} (f : V → W) (P : List V) {x : W}
    (hx : x ∈ pathEnds (P.map f)) : ∃ y ∈ pathEnds P, f y = x := by
  rcases hx with hx | hx
  · rw [List.head?_map] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨y, Or.inl hy, rfl⟩
  · rw [List.getLast?_map] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact ⟨y, Or.inr hy, rfl⟩

end

end MinorDecomp.Wall
