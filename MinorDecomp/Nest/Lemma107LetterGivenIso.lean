module

public import MinorDecomp.Nest.InnerCrop
public import MinorDecomp.Nest.Lemma107BandData
public import MinorDecomp.Nest.Lemma107LetterHost
public import MinorDecomp.Surface.PasteWords
import MinorDecomp.Wram.FastArithHook

/-!
# Transport of `BandSphere` and `LetterHost` along `NodeMapIso`

Extends `NodeMapIso` (defined in `MinorDecomp/Nest/InnerCrop.lean`) with composition (`trans`),
equality (`ofEq`), renumbering (`ofRenumber`), cycle/validity/refinement transport, and transport
of:
* `BandSphere` (`BandSphere.transportIso`), preserving `insideV`, `insideE`, `coreV`, `coreE`,
  and `topList` identically;
* `LetterHost` (`LetterHost.transportSph`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Additional `NodeMapIso` combinators -/

namespace NodeMapIso

/-- Composition of `NodeMapIso`s. -/
def trans {M₁ M₂ M₃ : NodeMap} (e₁ : NodeMapIso M₁ M₂) (e₂ : NodeMapIso M₂ M₃) :
    NodeMapIso M₁ M₃ where
  toMapIso := e₁.toMapIso.trans e₂.toMapIso
  map_lab x := (e₂.map_lab (e₁.e x)).trans (e₁.map_lab x)

/-- Isomorphism induced by equality of `NodeMap`s. -/
def ofEq {M₁ M₂ : NodeMap} (h : M₁ = M₂) : NodeMapIso M₁ M₂ :=
  h ▸ ⟨⟨Equiv.refl (Fin M₁.F), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- Isomorphism from `M` to `M.renumber e`. -/
def ofRenumber (M : NodeMap) {n : ℕ} (e : Fin M.F ≃ Fin n) : NodeMapIso M (M.renumber e) where
  toMapIso := M.toMap.renumberIso e
  map_lab x := NodeMap.renumber_lab e x

end NodeMapIso

end

public section

namespace NodeMapIso

theorem isValid_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) : M₁.IsValid ↔ M₂.IsValid :=
  ⟨φ.isValid_of, φ.symm.isValid_of⟩

theorem isCycle_iff {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) (Γ : List (Fin M₁.F)) :
    M₁.IsCycle Γ ↔ M₂.IsCycle (Γ.map φ.e) := by
  unfold Map.IsCycle
  simp only [List.length_map]
  constructor
  · rintro ⟨hpos, hv, he, hadj⟩
    refine ⟨hpos, fun i j hij hsv => ?_, fun i j hij hse => ?_, fun i => ?_⟩
    · simp only [Fin.getElem_fin, List.getElem_map] at hsv
      exact hv ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩
        (fun h => hij (Fin.ext (Fin.mk.inj h))) ((φ.sameVertex_iff _ _).mp hsv)
    · simp only [Fin.getElem_fin, List.getElem_map] at hse
      exact he ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩
        (fun h => hij (Fin.ext (Fin.mk.inj h))) ((φ.sameEdge_iff _ _).mp hse)
    · simp only [Fin.getElem_fin, List.getElem_map]
      rw [φ.map_t0]
      exact (φ.sameVertex_iff _ _).mpr (hadj ⟨i.1, by simpa using i.2⟩)
  · rintro ⟨hpos, hv, he, hadj⟩
    refine ⟨hpos, fun i j hij hsv => ?_, fun i j hij hse => ?_, fun i => ?_⟩
    · exact hv ⟨i.1, by simp [i.2]⟩ ⟨j.1, by simp [j.2]⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        (by simp only [Fin.getElem_fin, List.getElem_map]; exact (φ.sameVertex_iff _ _).mpr hsv)
    · exact he ⟨i.1, by simp [i.2]⟩ ⟨j.1, by simp [j.2]⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
        (by simp only [Fin.getElem_fin, List.getElem_map]; exact (φ.sameEdge_iff _ _).mpr hse)
    · have h := hadj ⟨i.1, by simp [i.2]⟩
      simp only [Fin.getElem_fin, List.getElem_map] at h
      rw [φ.map_t0] at h
      exact (φ.sameVertex_iff _ _).mp h

/-- Transport a `CellRefinement` along a `NodeMapIso`. -/
@[expose] def cellRefinement {M₁ M₂ : NodeMap} (φ : NodeMapIso M₁ M₂) {c : Cell}
    (r : CellRefinement M₁ c) : CellRefinement M₂ c where
  faceA := φ.e r.faceA
  faceB := φ.e r.faceB
  chord a b := φ.e (r.chord a b)
  faceB_eq_of_ne_two h := congrArg φ.e (r.faceB_eq_of_ne_two h)
  faceA_ne_faceB_of_two h hsf := r.faceA_ne_faceB_of_two h ((φ.sameFace_iff _ _).mp hsf)
  port_in_faceA p hp := by
    obtain ⟨z, hsf, hlab⟩ := r.port_in_faceA p hp
    exact ⟨φ.e z, (φ.sameFace_iff _ _).mpr hsf, (φ.map_lab z).trans hlab⟩
  port_in_faceB p hp := by
    obtain ⟨z, hsf, hlab⟩ := r.port_in_faceB p hp
    exact ⟨φ.e z, (φ.sameFace_iff _ _).mpr hsf, (φ.map_lab z).trans hlab⟩
  chord_lab a ha b hb hab := by
    obtain ⟨h1, h2⟩ := r.chord_lab a ha b hb hab
    exact ⟨(φ.map_lab _).trans h1, by rw [φ.map_t0]; exact (φ.map_lab _).trans h2⟩
  chord_t0 a ha b hb hab := by
    rw [φ.map_t0, r.chord_t0 a ha b hb hab]
  chord_sameFace_faceA a ha b hb hab :=
    (φ.sameFace_iff _ _).mpr (r.chord_sameFace_faceA a ha b hb hab)
  chord_t2_faceB_of_two h a ha b hb hab := by
    rw [φ.map_t2]
    exact (φ.sameFace_iff _ _).mpr (r.chord_t2_faceB_of_two h a ha b hb hab)
  chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab' := by
    rw [φ.sameEdge_iff]
    exact r.chord_sameEdge_iff a ha b hb hab a' ha' b' hb' hab'
  tri_boundary h3 y hy := by
    obtain ⟨x, rfl⟩ := φ.e.surjective y
    obtain ⟨a, ha, b, hb, hab, hse⟩ := r.tri_boundary h3 x ((φ.sameFace_iff _ _).mp hy)
    exact ⟨a, ha, b, hb, hab, (φ.sameEdge_iff _ _).mpr hse⟩
  tri_t2_ne h3 a ha b hb hab hsf := by
    rw [φ.map_t2] at hsf
    exact r.tri_t2_ne h3 a ha b hb hab ((φ.sameFace_iff _ _).mp hsf)

end NodeMapIso

/-! ## 2. Transport of `BandSphere` -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- Transport a `BandSphere` along a `NodeMapIso` `φ : NodeMapIso B.M M₂`. The cells, level
cycles, opening terminals, closed insides, vortex, and `topList` are unchanged. -/
@[expose] def transportIso {M₂ : NodeMap} (φ : NodeMapIso B.M M₂) : BandSphere G n where
  M := M₂
  valid := φ.isValid_of B.valid
  sphere := φ.eulerChar_eq.trans B.sphere
  fOpen := φ.e B.fOpen
  fOut := φ.e B.fOut
  nodes_lt v hv := B.nodes_lt v ((φ.isNode_iff v).mp hv)
  cells := B.cells
  refs k := φ.cellRefinement (B.refs k)
  cell_ord := B.cell_ord
  cell_nd := B.cell_nd
  cell_faces k₁ k₂ hne := by
    obtain ⟨h1, h2, h3, h4⟩ := B.cell_faces k₁ k₂ hne
    exact ⟨fun h => h1 ((φ.sameFace_iff _ _).mp h), fun h => h2 ((φ.sameFace_iff _ _).mp h),
      fun h => h3 ((φ.sameFace_iff _ _).mp h), fun h => h4 ((φ.sameFace_iff _ _).mp h)⟩
  cell_open k :=
    ⟨fun h => (B.cell_open k).1 ((φ.sameFace_iff _ _).mp h),
     fun h => (B.cell_open k).2 ((φ.sameFace_iff _ _).mp h)⟩
  cell_chords k₁ k₂ hne a ha b hb hab a' ha' b' hb' hab' hse :=
    B.cell_chords k₁ k₂ hne a ha b hb hab a' ha' b' hb' hab' ((φ.sameEdge_iff _ _).mp hse)
  cell_edges := B.cell_edges
  cell_edisj := B.cell_edisj
  cell_np c hc v hv hnode := B.cell_np c hc v hv ((φ.isNode_iff v).mp hnode)
  cell_sh k₁ k₂ hne v h1 h2 := (φ.isNode_iff v).mpr (B.cell_sh k₁ k₂ hne v h1 h2)
  ports := B.ports
  ports_nodup := B.ports_nodup
  ports_app := (φ.appearsAround_iff B.fOpen B.ports).mpr B.ports_app
  D := B.D
  Γ i := (B.Γ i).map φ.e
  D_cyc := B.D_cyc
  D_disj := B.D_disj
  D_cov := B.D_cov
  ports_off := B.ports_off
  Γ_cyc i := (φ.isCycle_iff (B.Γ i)).mp (B.Γ_cyc i)
  Γ_len i := by simpa using B.Γ_len i
  Γ_lab i d hd := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
    obtain ⟨⟨v1, hv1, hl1⟩, ⟨v2, hv2, hl2⟩⟩ := B.Γ_lab i c hc
    exact ⟨⟨v1, hv1, (φ.map_lab c).trans hl1⟩,
      ⟨v2, hv2, by rw [φ.map_t0]; exact (φ.map_lab _).trans hl2⟩⟩
  Γ_nodes i v := by
    rw [φ.isNode_iff v, ← B.Γ_nodes i v]
    constructor
    · rintro ⟨d, hd, hl⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
      exact ⟨c, hc, (φ.map_lab c).symm.trans hl⟩
    · rintro ⟨c, hc, hl⟩
      exact ⟨φ.e c, List.mem_map_of_mem hc, (φ.map_lab c).trans hl⟩
  Γ_match i ed hed := by
    obtain ⟨P, hP, hedP, hPv, hPe, hPf, hPl, hseg⟩ := B.Γ_match i ed hed
    refine ⟨P, hP, hedP, hPv, hPe, (φ.isNode_iff _).mpr hPf, (φ.isNode_iff _).mpr hPl,
      fun p q hp hq he hnp hnq hmid k hek => ?_⟩
    exact (φ.onCycle_iff (B.Γ i) _).mpr
      (hseg p q hp hq he ((φ.isNode_iff _).mp hnp) ((φ.isNode_iff _).mp hnq)
        (fun t ht1 ht2 hn => hmid t ht1 ht2 ((φ.isNode_iff _).mpr hn)) k hek)
  Γ_sep i h := B.Γ_sep i ((φ.sameFaceSide_iff (B.Γ i) B.fOpen B.fOut).mp h)
  Γ_nested i j hij y hy := by
    obtain ⟨x, rfl⟩ := φ.e.surjective y
    exact (φ.sameFaceSide_iff (B.Γ j) x B.fOpen).mpr
      (B.Γ_nested i j hij x ((φ.sameFaceSide_iff (B.Γ i) x B.fOpen).mp hy))

theorem transportIso_insideV {M₂ : NodeMap} (φ : NodeMapIso B.M M₂) (i : Fin (3 * n + 2)) :
    (B.transportIso φ).insideV i = B.insideV i := by
  ext v
  simp only [BandSphere.insideV, transportIso, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨y, hy, hl⟩ | ⟨k, hk, hv⟩ | hD)
    · obtain ⟨x, rfl⟩ := φ.e.surjective y
      exact Or.inl ⟨x, (φ.sameFaceSide_iff (B.Γ i) x B.fOpen).mp hy, (φ.map_lab x).symm.trans hl⟩
    · exact Or.inr (Or.inl ⟨k, (φ.sameFaceSide_iff (B.Γ i) (B.refs k).faceA B.fOpen).mp hk, hv⟩)
    · exact Or.inr (Or.inr hD)
  · rintro (⟨x, hx, hl⟩ | ⟨k, hk, hv⟩ | hD)
    · exact Or.inl ⟨φ.e x, (φ.sameFaceSide_iff (B.Γ i) x B.fOpen).mpr hx, (φ.map_lab x).trans hl⟩
    · exact Or.inr (Or.inl ⟨k, (φ.sameFaceSide_iff (B.Γ i) (B.refs k).faceA B.fOpen).mpr hk, hv⟩)
    · exact Or.inr (Or.inr hD)

theorem transportIso_insideE {M₂ : NodeMap} (φ : NodeMapIso B.M M₂) (i : Fin (3 * n + 2)) :
    (B.transportIso φ).insideE i = B.insideE i := by
  ext ed
  simp only [BandSphere.insideE, transportIso, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨k, hk, hed⟩ | hD)
    · exact Or.inl ⟨k, (φ.sameFaceSide_iff (B.Γ i) (B.refs k).faceA B.fOpen).mp hk, hed⟩
    · exact Or.inr hD
  · rintro (⟨k, hk, hed⟩ | hD)
    · exact Or.inl ⟨k, (φ.sameFaceSide_iff (B.Γ i) (B.refs k).faceA B.fOpen).mpr hk, hed⟩
    · exact Or.inr hD

theorem transportIso_coreV {M₂ : NodeMap} (φ : NodeMapIso B.M M₂) :
    (B.transportIso φ).coreV = B.coreV := by
  ext v
  simp only [BandSphere.coreV, transportIso, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨y, hy | hon, hl⟩ | ⟨k, hk, hv⟩)
    · obtain ⟨x, rfl⟩ := φ.e.surjective y
      exact Or.inl ⟨x, Or.inl ((φ.sameFaceSide_iff _ x B.fOpen).mp hy), (φ.map_lab x).symm.trans hl⟩
    · obtain ⟨x, rfl⟩ := φ.e.surjective y
      exact Or.inl ⟨x, Or.inr ((φ.onCycle_iff _ x).mp hon), (φ.map_lab x).symm.trans hl⟩
    · exact Or.inr ⟨k, (φ.sameFaceSide_iff _ (B.refs k).faceA B.fOpen).mp hk, hv⟩
  · rintro (⟨x, hx | hon, hl⟩ | ⟨k, hk, hv⟩)
    · exact Or.inl ⟨φ.e x, Or.inl ((φ.sameFaceSide_iff _ x B.fOpen).mpr hx), (φ.map_lab x).trans hl⟩
    · exact Or.inl ⟨φ.e x, Or.inr ((φ.onCycle_iff _ x).mpr hon), (φ.map_lab x).trans hl⟩
    · exact Or.inr ⟨k, (φ.sameFaceSide_iff _ (B.refs k).faceA B.fOpen).mpr hk, hv⟩

theorem transportIso_coreE {M₂ : NodeMap} (φ : NodeMapIso B.M M₂) :
    (B.transportIso φ).coreE = B.coreE := by
  ext ed
  simp only [BandSphere.coreE, transportIso, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, hed⟩
    exact ⟨k, (φ.sameFaceSide_iff _ (B.refs k).faceA B.fOpen).mp hk, hed⟩
  · rintro ⟨k, hk, hed⟩
    exact ⟨k, (φ.sameFaceSide_iff _ (B.refs k).faceA B.fOpen).mpr hk, hed⟩

theorem transportIso_topList {M₂ : NodeMap} (φ : NodeMapIso B.M M₂) :
    (B.transportIso φ).topList = B.topList := by
  unfold BandSphere.topList
  simp only [transportIso, List.map_map]
  congr 1
  funext c
  simp [Function.comp_apply, φ.map_lab]

end BandSphere

/-! ## 3. Transport of `LetterHost` -/

namespace LetterHost

/-- Transport a `LetterHost` between two `BandSphere`s with the same `coreV`, `coreE`, and
`topList`. The host rendition and vortex cell are unchanged. -/
@[expose] def transportSph {S : Society} {n : ℕ} {Z : Finset ℕ} {Vout Eout : Set ℕ}
    {sph₁ sph₂ : BandSphere S.graph n} {ℓ : SurfaceLetter}
    (H : LetterHost S Z Vout Eout sph₁ ℓ)
    (hV : sph₂.coreV = sph₁.coreV) (hE : sph₂.coreE = sph₁.coreE)
    (hT : sph₂.topList = sph₁.topList) :
    LetterHost S Z Vout Eout sph₂ ℓ where
  host := H.host
  hole := H.hole
  host_rend := by
    have hBV : bandHostV S.graph Z Vout (fun _ : Fin 1 => sph₂) =
        bandHostV S.graph Z Vout (fun _ : Fin 1 => sph₁) := by
      ext v; simp [bandHostV, hV, hT]
    have hBE : bandHostE S.graph Z Eout (fun _ : Fin 1 => sph₂) =
        bandHostE S.graph Z Eout (fun _ : Fin 1 => sph₁) := by
      ext e; simp [bandHostE, hE]
    rw [hBV, hBE]
    exact H.host_rend
  host_euler := H.host_euler
  host_orient := H.host_orient
  host_ordinary := H.host_ordinary
  hole_ports := H.hole_ports.trans hT.symm
  hole_verts := H.hole_verts
  hole_edges := H.hole_edges

end LetterHost

end

end MinorDecomp
