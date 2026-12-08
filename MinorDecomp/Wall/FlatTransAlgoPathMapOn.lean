module

public import MinorDecomp.Wall.FlatTransAlgoPathMap
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Transport on the represented vertex set

A RAM graph has natural-number vertex names but represents only the names
below its order. Its map to the finite inner graph is injective on that set.
The path transport lemmas here require injectivity only on represented
vertices, so they apply to the induced-subgraph program's renumbering.
-/

namespace MinorDecomp.Wall

public section

/-- Simple paths map to simple paths when the map is injective on their vertices. -/
theorem flatSimplePath_map_on {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} {U : Set V} (hinj : Set.InjOn f U)
    (hadj : ∀ {u v}, u ∈ U → v ∈ U → G.Adj u v → H.Adj (f u) (f v))
    {P : List V} (hP : IsSimplePath G P) (hU : ∀ x ∈ P, x ∈ U) :
    IsSimplePath H (P.map f) := by
  refine ⟨fun h => hP.1 (List.map_eq_nil_iff.mp h), ?_, ?_⟩
  · exact List.Nodup.map_on
      (fun x hx y hy heq => hinj (hU x hx) (hU y hy) heq) hP.2.1
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact hadj (hU _ (List.getElem_mem (by omega)))
      (hU _ (List.getElem_mem hi)) (hP.2.2 i hi)

/-- Mapping is injective on lists whose vertices belong to the represented set. -/
theorem flatList_map_injective_on {V W : Type*} {f : V → W} {U : Set V}
    (hinj : Set.InjOn f U) {P Q : List V}
    (hP : ∀ x ∈ P, x ∈ U) (hQ : ∀ x ∈ Q, x ∈ U)
    (heq : P.map f = Q.map f) : P = Q := by
  induction P generalizing Q with
  | nil =>
    have h : Q.map f = [] := heq.symm
    exact (List.map_eq_nil_iff.mp h).symm
  | cons a P ih =>
    cases Q with
    | nil => simp at heq
    | cons b Q =>
      have hab : f a = f b := (List.cons.inj heq).1
      have ht : P.map f = Q.map f := (List.cons.inj heq).2
      have hab' : a = b := hinj (hP a (List.mem_cons_self)) (hQ b (List.mem_cons_self)) hab
      have htail := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
        (fun x hx => hQ x (List.mem_cons_of_mem _ hx)) ht
      exact congrArg₂ List.cons hab' htail

/-- Family-path transport needs injectivity only on the represented vertices. -/
theorem flatFamilyPath_map_on {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} {U : Set V}
    (hinj : Set.InjOn f U)
    (hadj : ∀ {u v}, u ∈ U → v ∈ U → G.Adj u v → H.Adj (f u) (f v))
    {𝒜 : Finset (Finset V)} (hA : ∀ X ∈ 𝒜, ∀ x ∈ X, x ∈ U)
    {P : List V} (hP : IsFamilyPath G 𝒜 P) (hU : ∀ x ∈ P, x ∈ U) :
    IsFamilyPath H (𝒜.image (fun X => X.image f)) (P.map f) := by
  classical
  obtain ⟨hpath, hlen, u, v, hhead, hlast, hu, hv, hinner, hpair⟩ := hP
  have hUA : ∀ x ∈ unionFamily 𝒜, x ∈ U := by
    intro x hx
    obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.mp hx
    exact hA X hX x hxX
  refine ⟨flatSimplePath_map_on hinj hadj hpath hU,
    by simpa only [List.length_map] using hlen,
    f u, f v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.head?_map, hhead, Option.map_some]
  · simp only [List.getLast?_map, hlast, Option.map_some]
  · rw [flatUnionFamily_image]
    exact Finset.mem_image_of_mem f hu
  · rw [flatUnionFamily_image]
    exact Finset.mem_image_of_mem f hv
  · intro x hx hxU
    rw [flatPathInner_map] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [flatUnionFamily_image] at hxU
    obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hxU
    have hyP : y ∈ P := List.mem_of_mem_tail (List.mem_of_mem_dropLast hy)
    exact hinner y hy ((hinj (hUA z hz) (hU y hyP) heq) ▸ hz)
  · intro X hX ⟨huX, hvX⟩
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨u', hu', heu⟩ := Finset.mem_image.mp huX
    obtain ⟨v', hv', hev⟩ := Finset.mem_image.mp hvX
    exact hpair Y hY ⟨(hinj (hA Y hY u' hu') (hUA u hu) heu) ▸ hu',
      (hinj (hA Y hY v' hv') (hUA v hv) hev) ▸ hv'⟩

/-- Mapping every path preserves the full family-linkage conditions. -/
theorem flatFamilyLinkage_map_on {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W} {U : Set V}
    (hinj : Set.InjOn f U)
    (hadj : ∀ {u v}, u ∈ U → v ∈ U → G.Adj u v → H.Adj (f u) (f v))
    {𝒜 : Finset (Finset V)} {ℛ : Finset (List V)}
    (hA : ∀ X ∈ 𝒜, ∀ x ∈ X, x ∈ U)
    (hℛ : IsFamilyLinkage G 𝒜 ℛ) (hU : ∀ P ∈ ℛ, ∀ x ∈ P, x ∈ U) :
    IsFamilyLinkage H (𝒜.image (fun X => X.image f)) (ℛ.image (List.map f)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact flatFamilyPath_map_on hinj hadj hA (hℛ.1 Q hQ) (hU Q hQ)
  · intro P hP Q hQ hne x hxP hxQ
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hxP
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hxQ
    exact hℛ.2.1 P' hP' Q' hQ' (fun h => hne (congrArg (List.map f) h))
      u hu ((hinj (hU Q' hQ' v hv) (hU P' hP' u hu) heq) ▸ hv)
  · intro X hX P hP Q hQ hne u hu v hv ⟨huX, hvX⟩
    obtain ⟨X', hX', rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨u', hu', rfl⟩ := flatPathEnds_map f P' hu
    obtain ⟨v', hv', rfl⟩ := flatPathEnds_map f Q' hv
    obtain ⟨a, ha, heqa⟩ := Finset.mem_image.mp huX
    obtain ⟨b, hb, heqb⟩ := Finset.mem_image.mp hvX
    exact hℛ.2.2 X' hX' P' hP' Q' hQ'
      (fun h => hne (congrArg (List.map f) h)) u' hu' v' hv'
      ⟨(hinj (hA X' hX' a ha) (hU P' hP' u' (by
        rcases hu' with hh | ht
        · exact List.mem_of_head? hh
        · exact List.mem_of_getLast? ht)) heqa) ▸ ha,
       (hinj (hA X' hX' b hb) (hU Q' hQ' v' (by
        rcases hv' with hh | ht
        · exact List.mem_of_head? hh
        · exact List.mem_of_getLast? ht)) heqb) ▸ hb⟩


/-- Linkage cardinality is unchanged under a map injective on represented vertices. -/
theorem flatPathFamily_map_card_on {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} {U : Set V} (hinj : Set.InjOn f U) (ℛ : Finset (List V))
    (hU : ∀ P ∈ ℛ, ∀ x ∈ P, x ∈ U) :
    (ℛ.image (List.map f)).card = ℛ.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro P hP Q hQ heq
  exact flatList_map_injective_on hinj (hU P hP) (hU Q hQ) heq

end

end MinorDecomp.Wall
