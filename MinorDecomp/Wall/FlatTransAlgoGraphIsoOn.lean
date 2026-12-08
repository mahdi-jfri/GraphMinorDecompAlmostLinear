module

public import MinorDecomp.Wall.FlatTransAlgoPathMapOn
public import Mathlib.Combinatorics.SimpleGraph.Maps
import MinorDecomp.Wram.FastArithHook

/-!
# Using an induced-graph isomorphism on RAM vertex names

The standard induced-subgraph program supplies an isomorphism on the valid
vertex range. Extending it arbitrarily outside that range lets the list-path
transport lemmas use the isomorphism without changing any represented vertex.
-/

namespace MinorDecomp.Wall

@[expose] public section

/-- Extend an isomorphism from an induced graph using a default target vertex.
Only values on `U` represent graph vertices. -/
noncomputable def flatGraphIsoOnMap {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (e : G.induce U ≃g H) (d : W) (v : V) : W := by
  classical
  exact if h : v ∈ U then e ⟨v, h⟩ else d

/-- The extension agrees with the isomorphism on every represented vertex. -/
theorem flatGraphIsoOnMap_eq {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (e : G.induce U ≃g H) (d : W)
    {v : V} (hv : v ∈ U) : flatGraphIsoOnMap e d v = e ⟨v, hv⟩ := by
  simp only [flatGraphIsoOnMap, dite_eq_left hv]

/-- The extension is injective on represented vertices. -/
theorem flatGraphIsoOnMap_injOn {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (e : G.induce U ≃g H) (d : W) :
    Set.InjOn (flatGraphIsoOnMap e d) U := by
  intro u hu v hv heq
  rw [flatGraphIsoOnMap_eq e d hu, flatGraphIsoOnMap_eq e d hv] at heq
  exact congrArg Subtype.val (e.injective heq)

/-- The extension preserves edges between represented vertices. -/
theorem flatGraphIsoOnMap_adj {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} (e : G.induce U ≃g H) (d : W)
    {u v : V} (hu : u ∈ U) (hv : v ∈ U) (hadj : G.Adj u v) :
    H.Adj (flatGraphIsoOnMap e d u) (flatGraphIsoOnMap e d v) := by
  rw [flatGraphIsoOnMap_eq e d hu, flatGraphIsoOnMap_eq e d hv]
  exact e.map_rel_iff.mpr hadj

/-- The isomorphism transports an entire bounded linkage and keeps its size. -/
theorem flatFamilyLinkage_iso_on {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {U : Set V}
    (e : G.induce U ≃g H) (d : W) {𝒜 : Finset (Finset V)} {ℛ : Finset (List V)}
    (hA : ∀ X ∈ 𝒜, ∀ x ∈ X, x ∈ U)
    (hℛ : IsFamilyLinkage G 𝒜 ℛ) (hU : ∀ P ∈ ℛ, ∀ x ∈ P, x ∈ U) :
    IsFamilyLinkage H (𝒜.image (fun X => X.image (flatGraphIsoOnMap e d)))
        (ℛ.image (List.map (flatGraphIsoOnMap e d))) ∧
      (ℛ.image (List.map (flatGraphIsoOnMap e d))).card = ℛ.card := by
  classical
  exact ⟨flatFamilyLinkage_map_on (flatGraphIsoOnMap_injOn e d)
    (fun hu hv h => flatGraphIsoOnMap_adj e d hu hv h) hA hℛ hU,
    flatPathFamily_map_card_on (flatGraphIsoOnMap_injOn e d) ℛ hU⟩

end

end MinorDecomp.Wall
