module

public import MinorDecomp.Flpsz.Section9Basic
public import GraphMinor.GM07.ExplicitW
public import GraphMinor.GM22.Explicit
import MinorDecomp.Bridge.PlaneDrawing
import GraphMinor.GM22.Section2Basic
import MinorDecomp.Wram.FastArithHook

/-!
# `[FLPSZ]` Proposition 9.2 from Graph Minors XXII (3.1)

This file proves `MinorDecomp.proposition_9_2`:
```lean
theorem proposition_9_2 : Proposition92Statement GraphMinor.GM22.hBound
```
with zero cycle loss and no hypothesis.

Given `G = Γ.toFinSimpleGraph.union K` where `Γ` is a `PlaneGraph`, we realize `Γ` as a drawing
`PD.drawing` inside the polygonal sphere `S = WordSpace PD.mapData.W` (`PlaneDrawing.lean`), embed
every `FinSimpleGraph` into `_root_.Graph (S ⊕ ℕ) (Set S ⊕ Sym2 ℕ)` via injective encoders
`(encV, encE)` matching `PD.drawing.toEmbeddedGraph Sum.inl Sum.inl` on `Γ`, transfer
`PlaneGraph.IsInsulated` to `GraphMinor.GM22.IsInsulated` (`PlaneDrawingData.isInsulated_of_planeGraph`),
apply `GraphMinor.GM22.theorem_3_1_explicit p`, and pull back the resulting subgraph `L'_gm`
to `L' : FinSimpleGraph` with `L'.IsSubgraph (G.deleteVert v)`, `SameEffectOn L L' Z`, and
`(L'.inter K).IsSubgraph L`.
-/

namespace MinorDecomp

open Set GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM22
open scoped _root_.Graph

/-! ## Graph translation between `FinSimpleGraph` and Mathlib `_root_.Graph` -/

private def toGMGraph {α β : Type} (encV : ℕ → α) (encE : Sym2 ℕ → β)
    (hE : Function.Injective encE) (H : FinSimpleGraph) : _root_.Graph α β where
  vertexSet := encV '' (H.verts : Set ℕ)
  edgeSet := encE '' H.adj.edgeSet
  IsLink e x y := ∃ u v : ℕ, H.adj.Adj u v ∧ e = encE s(u, v) ∧ x = encV u ∧ y = encV v
  isLink_symm _ _ := ⟨fun _ _ ⟨u, v, hadj, he, hx, hy⟩ =>
    ⟨v, u, hadj.symm, he.trans (congrArg encE Sym2.eq_swap), hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e a b c d ⟨u₁, v₁, _, rfl, rfl, rfl⟩ ⟨u₂, v₂, _, he, rfl, rfl⟩
    rcases Sym2.eq_iff.mp (hE he.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink e := by
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      induction e₀ using Sym2.ind with
      | _ u v => exact ⟨encV u, encV v, u, v, he₀, rfl, rfl, rfl⟩
    · rintro ⟨_, _, u, v, hadj, rfl, _, _⟩
      exact ⟨s(u, v), hadj, rfl⟩
  left_mem_of_isLink := by
    rintro _ _ _ ⟨u, v, hadj, _, rfl, _⟩
    exact ⟨u, (H.adj_verts u v hadj).1, rfl⟩

private theorem toGMGraph_le {α β : Type} {encV : ℕ → α} {encE : Sym2 ℕ → β}
    {hE : Function.Injective encE} {H₁ H₂ : FinSimpleGraph} (hsub : H₁.IsSubgraph H₂) :
    toGMGraph encV encE hE H₁ ≤ toGMGraph encV encE hE H₂ where
  vertexSet_mono := image_mono (Finset.coe_subset.mpr hsub.1)
  isLink_mono := by
    rintro e x y ⟨u, v, hadj, he, hx, hy⟩
    exact ⟨u, v, hsub.2 hadj, he, hx, hy⟩

private theorem areConnectedIn_toGMGraph_iff {α β : Type} {encV : ℕ → α} {encE : Sym2 ℕ → β}
    (hV : Function.Injective encV) (hE : Function.Injective encE) (H : FinSimpleGraph) (u w : ℕ) :
    AreConnectedIn (toGMGraph encV encE hE H) (encV u) (encV w) ↔
      u ∈ H.verts ∧ w ∈ H.verts ∧ H.adj.Reachable u w := by
  rw [areConnectedIn_iff_walk]
  have hmem : ∀ x : ℕ, encV x ∈ V(toGMGraph encV encE hE H) ↔ x ∈ H.verts := fun x => by
    constructor
    · rintro ⟨y, hy, heq⟩; exact hV heq ▸ hy
    · intro hx; exact ⟨x, hx, rfl⟩
  rw [hmem u, hmem w]
  refine and_congr_right fun hu => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨W⟩
    have haux : ∀ {x y : α}, GraphWalk (toGMGraph encV encE hE H) x y →
        ∀ a b : ℕ, x = encV a → y = encV b → H.adj.Reachable a b := by
      intro x y W
      induction W with
      | nil _ =>
        intro a b ha hb
        have hab : a = b := hV (ha.symm.trans hb)
        subst hab
        exact SimpleGraph.Reachable.refl a
      | @cons x₁ x₂ x₃ e hlink rest ih =>
        intro a b ha hb
        obtain ⟨u', v', hadj, -, hx₁, hx₂⟩ := hlink
        have hau : a = u' := hV (ha.symm.trans hx₁)
        subst hau
        exact (SimpleGraph.Adj.reachable hadj).trans (ih v' b hx₂ hb)
    exact haux W u w rfl rfl
  · intro hreach
    obtain ⟨p⟩ := hreach
    have hwalk : ∀ {a b : ℕ}, H.adj.Walk a b → a ∈ H.verts →
        Nonempty (GraphWalk (toGMGraph encV encE hE H) (encV a) (encV b)) := by
      intro a b p
      induction p with
      | nil =>
        intro ha
        exact ⟨GraphWalk.nil ((hmem _).mpr ha)⟩
      | @cons a b c hab rest ih =>
        intro _
        obtain ⟨W⟩ := ih (H.adj_verts a b hab).2
        exact ⟨GraphWalk.cons (e := encE s(a, b)) ⟨a, b, hab, rfl, rfl, rfl⟩ W⟩
    exact hwalk p hu

private theorem edgeSet_finite_finSimple (H : FinSimpleGraph) : H.adj.edgeSet.Finite := by
  have hsub : H.adj.edgeSet ⊆
      (fun q : ℕ × ℕ => s(q.1, q.2)) '' ((H.verts : Set ℕ) ×ˢ (H.verts : Set ℕ)) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact ⟨(u, v), H.adj_verts u v he, rfl⟩
  exact ((H.verts.finite_toSet.prod H.verts.finite_toSet).image _).subset hsub

/-! ## Main theorem: `[FLPSZ]` Proposition 9.2 -/

public section

/-- **`[FLPSZ]` Proposition 9.2** (`[FLPSZ]`, p. 44; `[RS12, (3.1)]`), with the explicit
computable monotone insulation bound `GraphMinor.GM22.hBound`, proved from
`GraphMinor.GM22.theorem_3_1_explicit` via the polygonal sphere `WordSpace W`. -/
theorem proposition_9_2 : Proposition92Statement GraphMinor.GM22.hBound := by
  classical
  refine ⟨fun p => (theorem_3_1_explicit.{0, 0, 0} p).1, ?_⟩
  intro p G K Γ hG _hOuter v hIns Z hZK hZcard L hLG
  obtain ⟨_, h31⟩ := theorem_3_1_explicit.{0, 0, 0} p
  let PD := PlaneDrawingData.ofPlaneGraph Γ
  let S := PD.Space
  let _ : T2Space S := PD.mapData.t2Space
  have hSurf : IsSurface S := PD.mapData.isSurface
  -- Ambient vertex/edge types `α := S ⊕ ℕ`, `β := Set S ⊕ Sym2 ℕ`.
  let ιV : S ↪ S ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  let ιE : Set S ↪ Set S ⊕ Sym2 ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  let encV : ℕ → S ⊕ ℕ := fun u =>
    if u ∈ Γ.verts then Sum.inl (PD.vertPt u) else Sum.inr u
  have hencV_inj : Function.Injective encV := by
    intro u w heq
    dsimp only [encV] at heq
    by_cases hu : u ∈ Γ.verts <;> by_cases hw : w ∈ Γ.verts <;>
      simp only [hu, hw, ↓reduceIte] at heq
    · exact PD.vertPt_injOn hu hw (Sum.inl.inj heq)
    · cases heq
    · cases heq
    · exact Sum.inr.inj heq
  let encE : Sym2 ℕ → Set S ⊕ Sym2 ℕ := fun e =>
    if he : e ∈ Γ.adj.edgeSet then
      Sum.inl (PD.graphDrawing.iso.edgeEquiv ⟨e, he⟩).1
    else Sum.inr e
  have hencE_inj : Function.Injective encE := by
    intro e₁ e₂ heq
    dsimp only [encE] at heq
    by_cases h1 : e₁ ∈ Γ.adj.edgeSet <;> by_cases h2 : e₂ ∈ Γ.adj.edgeSet <;>
      simp only [h1, h2, ↓reduceDIte] at heq
    · have hsub : PD.graphDrawing.iso.edgeEquiv ⟨e₁, h1⟩ = PD.graphDrawing.iso.edgeEquiv ⟨e₂, h2⟩ :=
        Subtype.ext (Sum.inl.inj heq)
      exact congrArg Subtype.val (PD.graphDrawing.iso.edgeEquiv.injective hsub)
    · cases heq
    · cases heq
    · exact Sum.inr.inj heq
  -- Translate `G, Γ, K, L` to `_root_.Graph (S ⊕ ℕ) (Set S ⊕ Sym2 ℕ)`.
  let G_gm := toGMGraph encV encE hencE_inj G
  let Γ_gm := toGMGraph encV encE hencE_inj Γ.toFinSimpleGraph
  let K_gm := toGMGraph encV encE hencE_inj K
  let L_gm := toGMGraph encV encE hencE_inj L
  have hVG_fin : V(G_gm).Finite := G.verts.finite_toSet.image encV
  have hEG_fin : E(G_gm).Finite := (edgeSet_finite_finSimple G).image encE
  have hΓG : Γ_gm ≤ G_gm := toGMGraph_le (hG ▸ FinSimpleGraph.le_union_left Γ.toFinSimpleGraph K)
  have hKG : K_gm ≤ G_gm := toGMGraph_le (hG ▸ FinSimpleGraph.le_union_right Γ.toFinSimpleGraph K)
  have hLG_gm : L_gm ≤ G_gm := toGMGraph_le hLG
  have hV_union : V(G_gm) = V(Γ_gm) ∪ V(K_gm) := by
    change encV '' (G.verts : Set ℕ) = encV '' (Γ.verts : Set ℕ) ∪ encV '' (K.verts : Set ℕ)
    rw [hG, FinSimpleGraph.union, Finset.coe_union, image_union]
    rfl
  have hE_union : E(G_gm) = E(Γ_gm) ∪ E(K_gm) := by
    change encE '' G.adj.edgeSet = encE '' Γ.adj.edgeSet ∪ encE '' K.adj.edgeSet
    rw [hG, FinSimpleGraph.union]
    have hedge : (Γ.toFinSimpleGraph.adj ⊔ K.adj).edgeSet = Γ.adj.edgeSet ∪ K.adj.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u w => rfl
    rw [hedge, image_union]
  -- Show `Γ_gm = PD.drawing.toEmbeddedGraph ιV ιE`.
  have hΓ_eq : Γ_gm = PD.drawing.toEmbeddedGraph ιV ιE := by
    refine _root_.Graph.ext ?_ ?_
    · change encV '' (Γ.verts : Set ℕ) = ιV '' PD.drawing.V
      rw [PD.drawing_V, image_image]
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, by simp [encV, ιV, Finset.mem_coe.mp hu]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, by simp [encV, ιV, Finset.mem_coe.mp hu]⟩
    · intro e x y
      change (∃ u w : ℕ, Γ.adj.Adj u w ∧ e = encE s(u, w) ∧ x = encV u ∧ y = encV w) ↔
        ∃ e₀ x₀ y₀, PD.drawing.toGraph.IsLink e₀ x₀ y₀ ∧ Sum.inl e₀ = e ∧ Sum.inl x₀ = x ∧ Sum.inl y₀ = y
      constructor
      · rintro ⟨u, w, hadj, rfl, rfl, rfl⟩
        have hu : u ∈ Γ.verts := (Γ.toFinSimpleGraph.adj_verts u w hadj).1
        have hw : w ∈ Γ.verts := (Γ.toFinSimpleGraph.adj_verts u w hadj).2
        have he : s(u, w) ∈ Γ.adj.edgeSet := hadj
        have hlink_raw : (finSimpleToRawGraph Γ.toFinSimpleGraph).IsLink s(u, w) u w := ⟨hadj, rfl⟩
        have hlink_dr := (PD.graphDrawing.iso.isLink_iff ⟨s(u, w), he⟩ ⟨u, hu⟩ ⟨w, hw⟩).mp hlink_raw
        have hu_pt : (PD.graphDrawing.iso.vertexEquiv ⟨u, hu⟩).1 = PD.vertPt u := PD.iso_vert ⟨u, hu⟩
        have hw_pt : (PD.graphDrawing.iso.vertexEquiv ⟨w, hw⟩).1 = PD.vertPt w := PD.iso_vert ⟨w, hw⟩
        exact ⟨_, _, _, hlink_dr, by simp [encE, he],
          by rw [hu_pt]; simp [encV, hu],
          by rw [hw_pt]; simp [encV, hw]⟩
      · rintro ⟨e₀, x₀, y₀, hlink, rfl, rfl, rfl⟩
        have he₀ : e₀ ∈ PD.drawing.E := hlink.edge_mem
        have hx₀ : x₀ ∈ PD.drawing.V := hlink.left_mem
        have hy₀ : y₀ ∈ PD.drawing.V := hlink.right_mem
        let e' := PD.graphDrawing.iso.edgeEquiv.symm ⟨e₀, he₀⟩
        let u' := PD.graphDrawing.iso.vertexEquiv.symm ⟨x₀, hx₀⟩
        let w' := PD.graphDrawing.iso.vertexEquiv.symm ⟨y₀, hy₀⟩
        have he'_eq : (PD.graphDrawing.iso.edgeEquiv e').1 = e₀ := by
          simp [e']
        have hu'_eq : PD.vertPt u'.1 = x₀ := by
          rw [← PD.iso_vert u']; simp [u']
        have hw'_eq : PD.vertPt w'.1 = y₀ := by
          rw [← PD.iso_vert w']; simp [w']
        have hlink_raw : (finSimpleToRawGraph Γ.toFinSimpleGraph).IsLink e'.1 u'.1 w'.1 := by
          rw [PD.graphDrawing.iso.isLink_iff e' u' w', he'_eq, PD.iso_vert u', PD.iso_vert w',
              hu'_eq, hw'_eq]
          exact hlink
        obtain ⟨hadj, he_sym2⟩ := hlink_raw
        refine ⟨u'.1, w'.1, hadj, ?_, ?_, ?_⟩
        · have he_mem : s(u'.1, w'.1) ∈ Γ.adj.edgeSet := hadj
          simp only [encE, he_mem, ↓reduceDIte]
          congr 1
          have hsub : (⟨s(u'.1, w'.1), he_mem⟩ : E(finSimpleToRawGraph Γ.toFinSimpleGraph)) = e' :=
            Subtype.ext he_sym2.symm
          rw [← he'_eq]
          exact (congrArg (fun z => (PD.graphDrawing.iso.edgeEquiv z).1) hsub).symm
        · have hu_mem : u'.1 ∈ Γ.verts := u'.2
          simp only [encV, hu_mem, ↓reduceIte, hu'_eq]
        · have hw_mem : w'.1 ∈ Γ.verts := w'.2
          simp only [encV, hw_mem, ↓reduceIte, hw'_eq]
  -- Preimage of `V(Γ_gm) ∩ V(K_gm)` under `ιV` is `PD.vertPt '' (Γ.verts ∩ K.verts)`.
  have hpre_inter : ιV ⁻¹' (V(Γ_gm) ∩ V(K_gm)) =
      PD.vertPt '' ((Γ.verts ∩ K.verts : Finset ℕ) : Set ℕ) := by
    ext q
    constructor
    · rintro ⟨⟨u, hu, huq⟩, ⟨w, hw, hwq⟩⟩
      have hu_mem : u ∈ Γ.verts := Finset.mem_coe.mp hu
      have hu_eq : (Sum.inl (PD.vertPt u) : S ⊕ ℕ) = Sum.inl q := by
        simpa [encV, ιV, hu_mem] using huq
      have hw_in : w ∈ Γ.verts := by
        by_contra hnot
        simp [encV, ιV, hnot] at hwq
      have huw : u = w := hencV_inj (huq.trans hwq.symm)
      subst huw
      exact ⟨u, Finset.mem_inter.mpr ⟨hu_mem, Finset.mem_coe.mp hw⟩, Sum.inl.inj hu_eq⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨huΓ, huK⟩ := Finset.mem_inter.mp hu
      exact ⟨⟨u, huΓ, by simp [encV, ιV, huΓ]⟩, ⟨u, huK, by simp [encV, ιV, huΓ]⟩⟩
  -- Vertex `v₀ = PD.vertPt v` is in `PD.drawing.V` and `hBound p`-insulated.
  have hv_in : v ∈ Γ.verts := hIns.2.1
  have hv₀ : PD.vertPt v ∈ PD.drawing.V := by
    rw [PD.drawing_V]; exact ⟨v, hv_in, rfl⟩
  have hIns_gm : IsInsulated PD.drawing (ιV ⁻¹' (V(Γ_gm) ∩ V(K_gm))) (hBound p)
      (PD.vertPt v) := by
    rw [hpre_inter]
    exact PD.isInsulated_of_planeGraph hIns
  -- Terminal set `Z_gm := encV '' Z`.
  let Z_gm : Set (S ⊕ ℕ) := encV '' (Z : Set ℕ)
  have hZK_gm : Z_gm ⊆ V(K_gm) := image_mono (Finset.coe_subset.mpr hZK)
  have hZcard_gm : Z_gm.ncard ≤ p := by
    rw [Set.ncard_image_of_injective _ hencV_inj, Set.ncard_coe_finset]
    exact hZcard
  -- Invoke Graph Minors XXII (3.1).
  obtain ⟨L'_gm, hL'_del, hSame, hInter⟩ :=
    h31 hSurf G_gm Γ_gm K_gm L_gm hVG_fin hEG_fin hΓG hKG hV_union hE_union
      PD.drawing ιV ιE hΓ_eq (PD.vertPt v) hv₀ hIns_gm Z_gm hZK_gm hZcard_gm hLG_gm
  have hdel_le : G_gm.deleteVerts {ιV (PD.vertPt v)} ≤ G_gm := _root_.Graph.deleteVerts_le
  have hL'_le_G : L'_gm ≤ G_gm := hL'_del.trans hdel_le
  -- Pull back `L'_gm` to `L' : FinSimpleGraph`.
  let L' : FinSimpleGraph :=
    { verts := G.verts.filter (fun u => encV u ∈ V(L'_gm))
      adj :=
        { Adj := fun u w => G.adj.Adj u w ∧ encE s(u, w) ∈ E(L'_gm)
          symm := ⟨fun _ _ ⟨hadj, he⟩ => ⟨hadj.symm, by rwa [Sym2.eq_swap]⟩⟩
          loopless := ⟨fun u ⟨hadj, _⟩ => G.adj.loopless.irrefl u hadj⟩ }
      adj_verts := fun u w ⟨hadj, he⟩ => by
        have hlinkG : G_gm.IsLink (encE s(u, w)) (encV u) (encV w) := ⟨u, w, hadj, rfl, rfl, rfl⟩
        have hlinkL' : L'_gm.IsLink (encE s(u, w)) (encV u) (encV w) :=
          (hL'_le_G.isLink_iff he).mpr hlinkG
        exact ⟨Finset.mem_filter.mpr ⟨(G.adj_verts u w hadj).1, hlinkL'.left_mem⟩,
               Finset.mem_filter.mpr ⟨(G.adj_verts u w hadj).2, hlinkL'.right_mem⟩⟩ }
  -- Verify `toGMGraph L' = L'_gm`.
  have hL'_eq : toGMGraph encV encE hencE_inj L' = L'_gm := by
    refine _root_.Graph.ext ?_ ?_
    · ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact (Finset.mem_filter.mp hu).2
      · intro hx
        have hxG : x ∈ V(G_gm) := hL'_le_G.vertexSet_mono hx
        obtain ⟨u, hu, rfl⟩ := hxG
        exact ⟨u, Finset.mem_filter.mpr ⟨hu, hx⟩, rfl⟩
    · intro e x y
      constructor
      · rintro ⟨u, w, ⟨hadj, he⟩, rfl, rfl, rfl⟩
        exact (hL'_le_G.isLink_iff he).mpr ⟨u, w, hadj, rfl, rfl, rfl⟩
      · intro hlink
        have he : e ∈ E(L'_gm) := hlink.edge_mem
        have hlinkG : G_gm.IsLink e x y := (hL'_le_G.isLink_iff he).mp hlink
        obtain ⟨u, w, hadj, rfl, rfl, rfl⟩ := hlinkG
        exact ⟨u, w, ⟨hadj, he⟩, rfl, rfl, rfl⟩
  refine ⟨L', ?_, ?_, ?_⟩
  -- 1. `L'.IsSubgraph (G.deleteVert v)`.
  · have hιv : ιV (PD.vertPt v) = encV v := by simp [ιV, encV, hv_in]
    have hL'_not_v : ∀ u ∈ L'.verts, u ∈ G.verts ∧ u ≠ v := by
      intro u hu
      obtain ⟨huG, huL'⟩ := Finset.mem_filter.mp hu
      have hmem_del : encV u ∈ V(G_gm.deleteVerts {ιV (PD.vertPt v)}) :=
        hL'_del.vertexSet_mono huL'
      have hne : encV u ≠ encV v := by
        simp only [hιv, _root_.Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at hmem_del
        exact hmem_del.2
      exact ⟨huG, fun h => hne (congrArg encV h)⟩
    refine ⟨fun u hu => FinSimpleGraph.mem_deleteVert_verts.mpr (hL'_not_v u hu), ?_⟩
    intro u w huw
    exact FinSimpleGraph.deleteVert_adj_iff.mpr
      ⟨huw.1, (hL'_not_v u (L'.adj_verts u w huw).1).2, (hL'_not_v w (L'.adj_verts u w huw).2).2⟩
  -- 2. `SameEffectOn L L' Z`.
  · have heff := effectOn_eq_iff_areConnectedIn.mp hSame
    rw [← hL'_eq] at heff
    refine ⟨fun z hz => ?_, fun u hu w hw huL hwL => ?_⟩
    · have hconn := heff (encV z) ⟨z, hz, rfl⟩ (encV z) ⟨z, hz, rfl⟩
      rw [areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L' z z,
          areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L z z] at hconn
      exact ⟨fun h => (hconn.mpr ⟨h, h, SimpleGraph.Reachable.refl z⟩).1,
             fun h => (hconn.mp ⟨h, h, SimpleGraph.Reachable.refl z⟩).1⟩
    · have hconn := heff (encV u) ⟨u, hu, rfl⟩ (encV w) ⟨w, hw, rfl⟩
      rw [areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L' u w,
          areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L u w] at hconn
      have huL' : u ∈ L'.verts := by
        have h1 := heff (encV u) ⟨u, hu, rfl⟩ (encV u) ⟨u, hu, rfl⟩
        rw [areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L' u u,
            areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L u u] at h1
        exact (h1.mpr ⟨huL, huL, SimpleGraph.Reachable.refl u⟩).1
      have hwL' : w ∈ L'.verts := by
        have h1 := heff (encV w) ⟨w, hw, rfl⟩ (encV w) ⟨w, hw, rfl⟩
        rw [areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L' w w,
            areConnectedIn_toGMGraph_iff hencV_inj hencE_inj L w w] at h1
        exact (h1.mpr ⟨hwL, hwL, SimpleGraph.Reachable.refl w⟩).1
      exact ⟨fun hr => (hconn.mpr ⟨huL, hwL, hr⟩).2.2,
             fun hr => (hconn.mp ⟨huL', hwL', hr⟩).2.2⟩
  -- 3. `(L'.inter K).IsSubgraph L`.
  · refine ⟨fun u hu => ?_, fun u w huw => ?_⟩
    · obtain ⟨huL', huK⟩ := Finset.mem_inter.mp hu
      have huL'_gm : encV u ∈ V(L'_gm) := (Finset.mem_filter.mp huL').2
      have hmem_inter : encV u ∈ V(subgraphInter G_gm L'_gm K_gm) := by
        rw [vertexSet_subgraphInter]
        exact ⟨huL'_gm, ⟨u, huK, rfl⟩⟩
      obtain ⟨w, hwL, heq⟩ := hInter.vertexSet_mono hmem_inter
      exact hencV_inj heq ▸ hwL
    · obtain ⟨huwL', huwK⟩ := huw
      have he_inter : encE s(u, w) ∈ E(subgraphInter G_gm L'_gm K_gm) := by
        rw [edgeSet_subgraphInter hL'_le_G hKG]
        exact ⟨huwL'.2, ⟨s(u, w), huwK, rfl⟩⟩
      obtain ⟨e₀, he₀, heq⟩ := hInter.edgeSet_mono he_inter
      have hsym : e₀ = s(u, w) := hencE_inj heq
      rw [hsym] at he₀
      exact he₀

end

end MinorDecomp
