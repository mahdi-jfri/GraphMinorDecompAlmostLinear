module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Society.Peel
import MinorDecomp.Maps.Faces
import MinorDecomp.Plane.NonAlternating
import MinorDecomp.Torso.AddChords
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.IntervalCases
import MinorDecomp.Wram.FastArithHook

/-!
# Claim 8.A ("Drawing small pieces as stars")

This file formalizes and proves the existence test in "Drawing small pieces as stars" (Section 8)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

> Suppose the exterior of `J` is drawn with the outer wheel, and possibly a second wheel replacing
> a vortex on at least four vertices. Suppose every nonempty set of `J - Ω` has at least four
> neighbours. If each requested attachment vertex set is a clique of exterior edges, all its
> grouped stars fit. For a triple, consider its triangle in the simple graph obtained by deleting
> loops and retaining one copy of each edge. After deleting its vertices, every surviving original
> exterior vertex reaches a surviving vertex of `Ω` by the neighbourhood bound. Replace vortex
> excursions by inner spokes and finish at the outer hub. The inner hub also reaches it through a
> surviving vortex boundary vertex. Thus the side away from the outer hub contains no vertex and is
> a triangular face. Distinct triples use distinct faces. Taper their stars inside those faces,
> leaving a thin edge strip for each pair and a sector for each singleton.

## Main definitions
* `simpleNbrs H V_J U`: open neighbourhood of `U` inside `V_J` with respect to `H : SimpleGraph ℕ`.
* `ExteriorDiskDrawing H V_J Ω V_ext E_ext C`: a clean sphere `NodeMap` drawing a simple exterior
  graph `(V_ext, E_ext)` of `H` together with a dedicated outer boundary cycle `∂f_out` on `Ω`
  (`|Ω| ≥ 4`) and an optional dedicated inner (vortex) boundary cycle `∂f_in` on `C` (`|C| ≥ 4`).
* `PieceGroup`: a grouped piece (terminals `Finset ℕ`, `verts`, `edges`) to be assigned a star/cell.

## Main results
* `claim_8_A_triple_faces`: under the four-neighbour bound off `Ω`, every exterior-clique triple
  `{a, b, c}` bounds a unique triangular face `f_T` off `f_out` (and off `f_in` when present).
* `claim_8_A_rendition`: converts an `ExteriorDiskDrawing` together with a valid partition of a
  society `S` into small-piece groups (and optional vortex cell on `C`) into a valid `Rendition`
  (`Rendition.IsRendition S`) whose nodes are exactly `V_ext`, with one cell per group.
* `embedInDisk_to_exteriorDiskDrawing`: turns any disk embedding of a simple 4-neighbour torso
  `(T, Ω)` (`|Ω| ≥ 4`) into an `ExteriorDiskDrawing` (`C = none`) via `NodeMap.addRimCycle` and
  `NodeMap.peelToConnectedSubgraph`.
-/

namespace MinorDecomp

@[expose] public section

/-- Open neighbourhood of `U` inside vertex set `V_J` with respect to a simple graph `H`. -/
noncomputable def simpleNbrs (H : SimpleGraph ℕ) (V_J U : Finset ℕ) : Finset ℕ := by
  classical
  exact V_J.filter fun v => v ∉ U ∧ ∃ u ∈ U, H.Adj u v

/-- A clean sphere `NodeMap` drawing of the exterior `(V_ext, E_ext)` of a graph `H` (on `V_J`),
with a dedicated outer boundary cycle `∂f_out` on `Ω` (`|Ω| ≥ 4`) and an optional dedicated inner
(vortex) boundary cycle `∂f_in` on `C` (`|C| ≥ 4`). -/
structure ExteriorDiskDrawing (H : SimpleGraph ℕ) (V_J : Finset ℕ) (Ω : List ℕ)
    (V_ext : Finset ℕ) (E_ext : SimpleGraph ℕ) (C : Option (List ℕ)) where
  /-- The sphere `NodeMap`. -/
  map : NodeMap
  /-- Validity of the `NodeMap`. -/
  isValid : map.IsValid
  /-- The map lies on the sphere (`χ = 2`). -/
  eulerChar : map.eulerChar = 2
  /-- Every flag of `map` carries a label in `V_ext`. -/
  all_labeled : ∀ z : Fin map.F, ∃ v ∈ V_ext, map.lab z = some v
  /-- The labeled nodes of `map` are precisely `V_ext`. -/
  isNode_iff : ∀ v, map.IsNode v ↔ v ∈ V_ext
  /-- A flag of the outer face. -/
  f_out : Fin map.F
  /-- The outer boundary has at least four society vertices. -/
  hΩ_len : 4 ≤ Ω.length
  /-- The outer boundary vertices are pairwise distinct. -/
  hΩ_nd : Ω.Nodup
  /-- Every outer society vertex lies in `V_ext`. -/
  hΩ_sub : ∀ v ∈ Ω, v ∈ V_ext
  /-- The outer face has exact length `Ω.length`. -/
  f_out_len : map.faceLength f_out = Ω.length
  /-- The corners of the outer face carry `Ω` in cyclic order. -/
  f_out_lab : ∀ i : Fin Ω.length, map.lab (map.faceStep^[i.1] f_out) = some Ω[i]
  /-- Optional flag of the inner (vortex) face. -/
  f_in : Option (Fin map.F)
  /-- `f_in = none` when `C = none`. -/
  f_in_none : C = none → f_in = none
  /-- Specification of `f_in` when `C = some cList`. -/
  f_in_some : ∀ cList, C = some cList →
    ∃ fi : Fin map.F, f_in = some fi ∧
      4 ≤ cList.length ∧ cList.Nodup ∧ (∀ v ∈ cList, v ∈ V_ext) ∧
      ¬ map.SameFace f_out fi ∧
      map.faceLength fi = cList.length ∧
      (∀ i : Fin cList.length, map.lab (map.faceStep^[i.1] fi) = some cList[i]) ∧
      (∀ i : Fin Ω.length, ∀ j : Fin cList.length,
        ¬ map.SameEdge (map.faceStep^[i.1] f_out) (map.faceStep^[j.1] fi))
  /-- Every exterior edge `E_ext.Adj u v` is realized by a non-boundary cycle edge of `map`. -/
  extEdge : ∀ u v : ℕ, E_ext.Adj u v →
    ∃ z : Fin map.F,
      map.lab z = some u ∧ map.lab (map.t0 z) = some v ∧
      (∀ i : Fin Ω.length, ¬ map.SameEdge z (map.faceStep^[i.1] f_out)) ∧
      (∀ cList fi, C = some cList → f_in = some fi →
        ∀ j : Fin cList.length, ¬ map.SameEdge z (map.faceStep^[j.1] fi))
  /-- Every non-boundary cycle edge of `map` joins two vertices adjacent in `E_ext`. -/
  nonRim_simple : ∀ z : Fin map.F,
    (∀ i : Fin Ω.length, ¬ map.SameEdge z (map.faceStep^[i.1] f_out)) →
    (∀ cList fi, C = some cList → f_in = some fi →
      ∀ j : Fin cList.length, ¬ map.SameEdge z (map.faceStep^[j.1] fi)) →
    ∃ u v, map.lab z = some u ∧ map.lab (map.t0 z) = some v ∧ E_ext.Adj u v
  /-- No two distinct non-boundary cycle edges of `map` have the same unordered endpoints (simple
  shadow). -/
  nonRim_unique : ∀ z₁ z₂ : Fin map.F,
    (∀ i : Fin Ω.length, ¬ map.SameEdge z₁ (map.faceStep^[i.1] f_out)) →
    (∀ cList fi, C = some cList → f_in = some fi →
      ∀ j : Fin cList.length, ¬ map.SameEdge z₁ (map.faceStep^[j.1] fi)) →
    (∀ i : Fin Ω.length, ¬ map.SameEdge z₂ (map.faceStep^[i.1] f_out)) →
    (∀ cList fi, C = some cList → f_in = some fi →
      ∀ j : Fin cList.length, ¬ map.SameEdge z₂ (map.faceStep^[j.1] fi)) →
    ∀ u v, map.lab z₁ = some u → map.lab (map.t0 z₁) = some v →
      ((map.lab z₂ = some u ∧ map.lab (map.t0 z₂) = some v) ∨
       (map.lab z₂ = some v ∧ map.lab (map.t0 z₂) = some u)) →
      map.SameEdge z₁ z₂
  /-- The exterior vertices lie in `V_J`. -/
  hV_sub : V_ext ⊆ V_J
  /-- Every edge of `H` inside `V_ext` is either an exterior edge or joins two vortex boundary
  society vertices. -/
  hH_ext : ∀ u ∈ V_ext, ∀ v ∈ V_ext, H.Adj u v →
    E_ext.Adj u v ∨ ∃ cList, C = some cList ∧ u ∈ cList ∧ v ∈ cList
  /-- Every edge of `H` leaving `V_ext` into `V_J \ V_ext` touches the vortex boundary `C`. -/
  hH_vortex_sep : ∀ u ∈ V_ext, ∀ v ∈ V_J, v ∉ V_ext → H.Adj u v →
    ∃ cList, C = some cList ∧ u ∈ cList

/-- A grouped small piece (terminals, vertices, edges) to be placed in its own cell. -/
structure PieceGroup where
  /-- Terminal set of the group (cardinality at most `3`). -/
  ports : Finset ℕ
  /-- Vertices of the cell (terminals included). -/
  verts : List ℕ
  /-- Edge numbers owned by the cell. -/
  edges : List ℕ

end

/-! ## Helper lemmas on `EqvGen`, faces, walks, and wheels -/

private theorem faceStep_iterate_mod' {M : Map} {f : Fin M.F} (n : ℕ) :
    M.faceStep^[n] f = M.faceStep^[n % M.faceLength f] f :=
  (M.faceStep_iterate_mod_faceLength f n).symm

private theorem walk_mem_support_append {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {x : V} (hx : x ∈ (p.append q).support) :
    x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
  rcases hx with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

/-- Every flag in the same face as `f` shares an edge with `M.faceStep^[i] f` for some
`i < M.faceLength f`. -/
private theorem exists_faceStep_sameEdge_of_sameFace {M : Map} (hM : M.IsClosed)
    {f w : Fin M.F} (hsf : M.SameFace f w) :
    ∃ i : Fin (M.faceLength f), M.SameEdge w (M.faceStep^[i.1] f) := by
  have hpos := hM.faceLength_pos f
  rcases (hM.sameFace_iff_orbits (x := f) (y := w)).mp hsf with ⟨k, rfl⟩ | h2
  · refine ⟨⟨k % M.faceLength f, Nat.mod_lt k hpos⟩, ?_⟩
    rw [faceStep_iterate_mod' k]
    exact M.sameEdge_refl _
  · obtain ⟨k, hk⟩ := hM.sameFaceOrbit_t0_iff.mp h2
    refine ⟨⟨k % M.faceLength f, Nat.mod_lt k hpos⟩, ?_⟩
    rw [← faceStep_iterate_mod' k, hk]
    exact M.sameEdge_t0 w

/-- If `f` has exact length `ω.length` and its corners carry `ω`, then `M.AppearsAround f ω`. -/
private theorem appearsAround_of_faceLength_lab {M : NodeMap} {f : Fin M.F} {ω : List ℕ}
    (hfl : M.faceLength f = ω.length)
    (hlab : ∀ i : Fin ω.length, M.lab (M.faceStep^[i.1] f) = some ω[i]) :
    M.AppearsAround f ω :=
  ⟨f, M.sameFace_refl f, fun i => i.1, fun _ _ hij => hij,
    fun i => by rw [hfl]; exact i.2, hlab⟩

private theorem mem_support_map_induce_prop {H : SimpleGraph ℕ} {P : Set ℕ}
    {a b : {x // x ∈ P}} (w : (H.induce P).Walk a b) {x : ℕ}
    (hx : x ∈ (w.map (SimpleGraph.Embedding.induce P).toHom).support) : x ∈ P := by
  induction w with
  | @nil u =>
    simp only [SimpleGraph.Walk.map_nil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hx ▸ u.2
  | @cons u v _ _ rest ih =>
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact u.2
    · exact ih hx'

/-- Under the 4-neighbour bound on `V_J \ Ω`, after deleting any set `T` of at most 3 vertices,
every surviving vertex `v ∈ V_J \ T` reaches a surviving society vertex `ω ∈ Ω \ T` in `H[V_J \ T]`.
-/
private theorem exists_walk_to_omega_avoiding {H : SimpleGraph ℕ} {V_J : Finset ℕ} {Ω : List ℕ}
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ V_J → Disjoint U Ω.toFinset →
      4 ≤ (simpleNbrs H V_J U).card)
    {T : Finset ℕ} (hT : T.card ≤ 3) {v : ℕ} (hv : v ∈ V_J) (hvT : v ∉ T) :
    ∃ (ω : ℕ) (w : H.Walk v ω),
      ω ∈ Ω ∧ ω ∉ T ∧ (∀ x ∈ w.support, x ∈ V_J ∧ x ∉ T) := by
  classical
  let P : Set ℕ := {x | x ∈ V_J ∧ x ∉ T}
  let U : Finset ℕ := V_J.filter fun x => ∃ hx : x ∈ P, (H.induce P).Reachable ⟨v, hv, hvT⟩ ⟨x, hx⟩
  have hvU : v ∈ U := by
    simp only [U, Finset.mem_filter]
    exact ⟨hv, ⟨hv, hvT⟩, SimpleGraph.Reachable.refl _⟩
  have hU_sub : U ⊆ V_J := Finset.filter_subset _ _
  have hN_sub : simpleNbrs H V_J U ⊆ T := by
    intro x hx
    simp only [simpleNbrs, Finset.mem_filter] at hx
    rcases hx with ⟨hxV, hxnotU, u, huU, hux⟩
    by_contra hxnotT
    apply hxnotU
    simp only [U, Finset.mem_filter] at huU ⊢
    rcases huU with ⟨_, _, hreach⟩
    exact ⟨hxV, ⟨hxV, hxnotT⟩, hreach.trans (SimpleGraph.Adj.reachable hux)⟩
  have hN_le : (simpleNbrs H V_J U).card ≤ 3 := le_trans (Finset.card_le_card hN_sub) hT
  have hnot_disj : ¬ Disjoint U Ω.toFinset := fun hdisj => by
    have := h4 U ⟨v, hvU⟩ hU_sub hdisj; omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨ω, hωU, hωΩ⟩ := hnot_disj
  simp only [U, Finset.mem_filter] at hωU
  obtain ⟨_, ⟨hωV, hωT⟩, ⟨w_ind⟩⟩ := hωU
  exact ⟨ω, w_ind.map (SimpleGraph.Embedding.induce P).toHom, List.mem_toFinset.mp hωΩ, hωT,
    fun x hx => mem_support_map_induce_prop w_ind hx⟩

/-- Lifting an `H`-walk avoiding `T` starting in `V_ext` and ending in `Ω` to a walk in the
wheel-augmented map `M_wh` reaching `h_out` while avoiding `T`. -/
private theorem lift_walk_to_hub {H : SimpleGraph ℕ} {V_J : Finset ℕ} {Ω : List ℕ}
    {V_ext : Finset ℕ} {E_ext : SimpleGraph ℕ} {C : Option (List ℕ)}
    (D : ExteriorDiskDrawing H V_J Ω V_ext E_ext C)
    {M_wh : NodeMap} (hM_wh : M_wh.IsValid) (emb : Fin D.map.F ↪ Fin M_wh.F)
    (hlab_emb : ∀ z, M_wh.lab (emb z) = D.map.lab z)
    (ht0_emb : ∀ z, M_wh.t0 (emb z) = emb (D.map.t0 z))
    (h_out : Fin M_wh.F) (hhout_lab : M_wh.lab h_out = none)
    (h_out_spoke : ∀ i : Fin Ω.length, ∃ s : Fin M_wh.F,
      M_wh.SameVertex s h_out ∧ M_wh.lab (M_wh.t0 s) = some Ω[i])
    (h_in_spoke : ∀ cList, C = some cList → ∃ h_in : Fin M_wh.F, M_wh.lab h_in = none ∧
      ∀ j : Fin cList.length, ∃ s : Fin M_wh.F,
        M_wh.SameVertex s h_in ∧ M_wh.lab (M_wh.t0 s) = some cList[j])
    {T : Finset ℕ}
    {v ω : ℕ} (hv_ext : v ∈ V_ext) (hω : ω ∈ Ω)
    (w : H.Walk v ω) (hw : ∀ x ∈ w.support, x ∈ V_J ∧ x ∉ T) :
    ∀ fv : Fin M_wh.F, M_wh.lab fv = some v →
      ∃ p : M_wh.toMap.graph.Walk (Quot.mk M_wh.vStep fv) (Quot.mk M_wh.vStep h_out),
        ∀ q ∈ p.support, ∀ z : Fin M_wh.F, Quot.mk M_wh.vStep z = q →
          ∀ t ∈ T, M_wh.lab z ≠ some t := by
  have hlab_avoid_hub : ∀ (h : Fin M_wh.F), M_wh.lab h = none →
      ∀ z : Fin M_wh.F, Quot.mk M_wh.vStep z = Quot.mk M_wh.vStep h →
        ∀ t ∈ T, M_wh.lab z ≠ some t := by
    intro h hh z hz t _ hlab
    have := hM_wh.lab_eq_of_sameVertex hz
    rw [hlab, hh] at this; cases this
  have hlab_avoid_val : ∀ (u : ℕ) (fu : Fin M_wh.F), M_wh.lab fu = some u → u ∉ T →
      ∀ z : Fin M_wh.F, Quot.mk M_wh.vStep z = Quot.mk M_wh.vStep fu →
        ∀ t ∈ T, M_wh.lab z ≠ some t := by
    intro u fu hfu huT z hz t ht hlab
    have := hM_wh.lab_eq_of_sameVertex hz
    rw [hlab, hfu] at this
    exact huT (Option.some.inj this ▸ ht)
  have hedge_ext : ∀ {a b : ℕ}, E_ext.Adj a b →
      ∀ fa fb : Fin M_wh.F, M_wh.lab fa = some a → M_wh.lab fb = some b →
        M_wh.toMap.graph.Adj (Quot.mk M_wh.vStep fa) (Quot.mk M_wh.vStep fb) := by
    intro a b hab fa fb hfa hfb
    obtain ⟨z, hz1, hz2, _, _⟩ := D.extEdge a b hab
    have hne : Quot.mk M_wh.vStep fa ≠ Quot.mk M_wh.vStep fb := fun h => by
      have := hM_wh.lab_eq_of_sameVertex h
      rw [hfa, hfb] at this; exact hab.ne (Option.some.inj this)
    refine ⟨hne, emb z, Or.inl ⟨?_, ?_⟩⟩
    · exact hM_wh.2.2 (emb z) fa a (by rw [hlab_emb, hz1]) hfa
    · exact hM_wh.2.2 (M_wh.t0 (emb z)) fb b (by rw [ht0_emb, hlab_emb, hz2]) hfb
  have hvertex_of_ext : ∀ u ∈ V_ext, ∃ fu : Fin M_wh.F, M_wh.lab fu = some u := by
    intro u hu
    obtain ⟨z, hz⟩ := (D.isNode_iff u).mpr hu
    exact ⟨emb z, by rw [hlab_emb, hz]⟩
  have hedge_cList : ∀ (cList : List ℕ) (hC : C = some cList),
      ∀ {a b : ℕ}, a ∈ cList → b ∈ cList → a ∉ T → b ∉ T →
      ∀ fa fb : Fin M_wh.F, M_wh.lab fa = some a → M_wh.lab fb = some b →
        ∃ p : M_wh.toMap.graph.Walk (Quot.mk M_wh.vStep fa) (Quot.mk M_wh.vStep fb),
          ∀ q ∈ p.support, ∀ z : Fin M_wh.F, Quot.mk M_wh.vStep z = q →
            ∀ t ∈ T, M_wh.lab z ≠ some t := by
    intro cList hC a b ha hb haT hbT fa fb hfa hfb
    obtain ⟨h_in, hhin_lab, hsp⟩ := h_in_spoke cList hC
    obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨sa, hsa_v, hsa_lab⟩ := hsp ⟨ia, hia⟩
    obtain ⟨sb, hsb_v, hsb_lab⟩ := hsp ⟨ib, hib⟩
    have hne1 : Quot.mk M_wh.vStep fa ≠ Quot.mk M_wh.vStep h_in := fun h => by
      have := hM_wh.lab_eq_of_sameVertex h; rw [hfa, hhin_lab] at this; cases this
    have hne2 : Quot.mk M_wh.vStep h_in ≠ Quot.mk M_wh.vStep fb := fun h => by
      have := hM_wh.lab_eq_of_sameVertex h; rw [hhin_lab, hfb] at this; cases this
    have hadj1 : M_wh.toMap.graph.Adj (Quot.mk M_wh.vStep fa) (Quot.mk M_wh.vStep h_in) :=
      ⟨hne1, sa, Or.inr ⟨hsa_v, hM_wh.2.2 (M_wh.t0 sa) fa _ hsa_lab hfa⟩⟩
    have hadj2 : M_wh.toMap.graph.Adj (Quot.mk M_wh.vStep h_in) (Quot.mk M_wh.vStep fb) :=
      ⟨hne2, sb, Or.inl ⟨hsb_v, hM_wh.2.2 (M_wh.t0 sb) fb _ hsb_lab hfb⟩⟩
    refine ⟨SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil), ?_⟩
    intro q hq z hz t ht
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact hlab_avoid_val _ fa hfa haT z hz t ht
    · exact hlab_avoid_hub h_in hhin_lab z hz t ht
    · exact hlab_avoid_val _ fb hfb hbT z hz t ht
  have hex_reentry : ∀ (cList : List ℕ) (_hC : C = some cList) {a b : ℕ} (q : H.Walk a b),
      b ∈ Ω → a ∈ V_J → a ∉ V_ext → (∀ x ∈ q.support, x ∈ V_J ∧ x ∉ T) →
      ∃ (v' : ℕ) (_hv'_ext : v' ∈ V_ext) (_hv'_c : v' ∈ cList) (q' : H.Walk v' b),
        q'.length ≤ q.length ∧ ∀ x ∈ q'.support, x ∈ V_J ∧ x ∉ T := by
    intro cList hC a b q
    induction q with
    | nil => intro hbΩ _ ha_out _; exact absurd (D.hΩ_sub _ hbΩ) ha_out
    | @cons a x b hax rest' ih' =>
      intro hbΩ ha_V ha_out hq
      have hx_info := hq x (by simp)
      have hrest'_q : ∀ z ∈ rest'.support, z ∈ V_J ∧ z ∉ T := fun z hz => hq z (by simp [hz])
      by_cases hx_ext : x ∈ V_ext
      · obtain ⟨cL', hC', hx_c'⟩ := D.hH_vortex_sep x hx_ext a ha_V ha_out hax.symm
        have hcEq : cL' = cList := Option.some.inj (hC'.symm.trans hC)
        exact ⟨x, hx_ext, hcEq ▸ hx_c', rest', by simp, hrest'_q⟩
      · obtain ⟨v', hv'_ext, hv'_c, q', hlen', hq'⟩ := ih' hbΩ hx_info.1 hx_ext hrest'_q
        exact ⟨v', hv'_ext, hv'_c, q', by simp; omega, hq'⟩
  have hbase : ∀ (fv : Fin M_wh.F), M_wh.lab fv = some ω → ω ∉ T →
      ∃ p : M_wh.toMap.graph.Walk (Quot.mk M_wh.vStep fv) (Quot.mk M_wh.vStep h_out),
        ∀ q ∈ p.support, ∀ z : Fin M_wh.F, Quot.mk M_wh.vStep z = q →
          ∀ t ∈ T, M_wh.lab z ≠ some t := by
    intro fv hfv hωT
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hω
    obtain ⟨s, hs_v, hs_lab⟩ := h_out_spoke ⟨i, hi⟩
    have hne : Quot.mk M_wh.vStep fv ≠ Quot.mk M_wh.vStep h_out := fun h => by
      have := hM_wh.lab_eq_of_sameVertex h; rw [hfv, hhout_lab] at this; cases this
    have hadj : M_wh.toMap.graph.Adj (Quot.mk M_wh.vStep fv) (Quot.mk M_wh.vStep h_out) :=
      ⟨hne, s, Or.inr ⟨hs_v, hM_wh.2.2 (M_wh.t0 s) fv _ hs_lab hfv⟩⟩
    refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, fun q hq z hz t ht => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hlab_avoid_val _ fv hfv hωT z hz t ht
    · exact hlab_avoid_hub h_out hhout_lab z hz t ht
  suffices h : ∀ (n : ℕ) {v : ℕ} (hv_ext : v ∈ V_ext) (w : H.Walk v ω),
      w.length ≤ n → (∀ x ∈ w.support, x ∈ V_J ∧ x ∉ T) →
      ∀ fv : Fin M_wh.F, M_wh.lab fv = some v →
        ∃ p : M_wh.toMap.graph.Walk (Quot.mk M_wh.vStep fv) (Quot.mk M_wh.vStep h_out),
          ∀ q ∈ p.support, ∀ z : Fin M_wh.F, Quot.mk M_wh.vStep z = q →
            ∀ t ∈ T, M_wh.lab z ≠ some t by
    exact h w.length hv_ext w le_rfl hw
  intro n
  induction n with
  | zero =>
    intro v _ w hlen hw fv hfv
    cases w with
    | nil => exact hbase fv hfv (hw _ (by simp)).2
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro v hv_ext w hlen hw fv hfv
    cases w with
    | nil => exact hbase fv hfv (hw _ (by simp)).2
    | @cons _ y _ hvy rest =>
      have hvT : v ∉ T := (hw v (by simp)).2
      have hy_info : y ∈ V_J ∧ y ∉ T := hw y (by simp)
      have hrest_hw : ∀ x ∈ rest.support, x ∈ V_J ∧ x ∉ T := fun x hx => hw x (by simp [hx])
      have hrest_len : rest.length ≤ n := by simp at hlen; omega
      by_cases hy_ext : y ∈ V_ext
      · obtain ⟨fy, hfy⟩ := hvertex_of_ext y hy_ext
        obtain ⟨p_rest, hp_rest⟩ := ih hy_ext rest hrest_len hrest_hw fy hfy
        rcases D.hH_ext v hv_ext y hy_ext hvy with hE | ⟨cList, hC, hv_c, hy_c⟩
        · have hadj := hedge_ext hE fv fy hfv hfy
          refine ⟨SimpleGraph.Walk.cons hadj p_rest, fun q hq z hz t ht => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
          rcases hq with rfl | hq'
          · exact hlab_avoid_val v fv hfv hvT z hz t ht
          · exact hp_rest q hq' z hz t ht
        · obtain ⟨p_step, hp_step⟩ := hedge_cList cList hC hv_c hy_c hvT hy_info.2 fv fy hfv hfy
          refine ⟨p_step.append p_rest, fun q hq z hz t ht => ?_⟩
          rcases walk_mem_support_append p_step p_rest hq with h1 | h2
          · exact hp_step q h1 z hz t ht
          · exact hp_rest q h2 z hz t ht
      · obtain ⟨cList, hC, hv_c⟩ := D.hH_vortex_sep v hv_ext y hy_info.1 hy_ext hvy
        obtain ⟨v', hv'_ext, hv'_c, rest', hlen', hrest'_hw⟩ :=
          hex_reentry cList hC rest hω hy_info.1 hy_ext hrest_hw
        have hv'T : v' ∉ T := (hrest'_hw v' (SimpleGraph.Walk.start_mem_support _)).2
        obtain ⟨fv', hfv'⟩ := hvertex_of_ext v' hv'_ext
        obtain ⟨p_jump, hp_jump⟩ := hedge_cList cList hC hv_c hv'_c hvT hv'T fv fv' hfv hfv'
        obtain ⟨p_tail, hp_tail⟩ := ih hv'_ext rest' (le_trans hlen' hrest_len) hrest'_hw fv' hfv'
        refine ⟨p_jump.append p_tail, fun q hq z hz t ht => ?_⟩
        rcases walk_mem_support_append p_jump p_tail hq with h1 | h2
        · exact hp_jump q h1 z hz t ht
        · exact hp_tail q h2 z hz t ht

/-- Attach the outer wheel (and optional inner vortex wheel) to an `ExteriorDiskDrawing` via
`NodeMap.addStarInFace`. -/
private theorem buildWheelDrawing {H : SimpleGraph ℕ} {V_J : Finset ℕ} {Ω : List ℕ}
    {V_ext : Finset ℕ} {E_ext : SimpleGraph ℕ} {C : Option (List ℕ)}
    (D : ExteriorDiskDrawing H V_J Ω V_ext E_ext C) :
    ∃ (M_wh : NodeMap) (emb : Fin D.map.F ↪ Fin M_wh.F) (h_out : Fin M_wh.F),
      M_wh.IsValid ∧ M_wh.eulerChar = 2 ∧
      (∀ v, M_wh.IsNode v ↔ v ∈ V_ext) ∧
      (∀ z, M_wh.lab (emb z) = D.map.lab z) ∧
      (∀ z, M_wh.t0 (emb z) = emb (D.map.t0 z)) ∧
      (∀ z, M_wh.t2 (emb z) = emb (D.map.t2 z)) ∧
      (∀ a b, M_wh.SameVertex (emb a) (emb b) ↔ D.map.SameVertex a b) ∧
      (∀ a b, M_wh.SameEdge (emb a) (emb b) ↔ D.map.SameEdge a b) ∧
      (∀ z, ¬ D.map.SameFace D.f_out z →
        (∀ fi, D.f_in = some fi → ¬ D.map.SameFace fi z) →
        M_wh.faceStep (emb z) = emb (D.map.faceStep z) ∧
        M_wh.faceLength (emb z) = D.map.faceLength z ∧
        (∀ w, M_wh.SameFace (emb z) (emb w) ↔ D.map.SameFace z w)) ∧
      M_wh.lab h_out = none ∧
      (∀ i : Fin Ω.length, ∃ s : Fin M_wh.F,
        M_wh.SameVertex s h_out ∧ M_wh.lab (M_wh.t0 s) = some Ω[i]) ∧
      (∀ i : Fin Ω.length, ∃ s : Fin M_wh.F,
        M_wh.SameVertex s h_out ∧ M_wh.SameFace s (emb (D.map.faceStep^[i.1] D.f_out))) ∧
      (C = none → ∀ z' : Fin M_wh.F, M_wh.lab z' = none → M_wh.SameVertex z' h_out) ∧
      (∀ cList, C = some cList → ∃ fi h_in, D.f_in = some fi ∧ M_wh.lab h_in = none ∧
        ¬ M_wh.SameVertex h_in h_out ∧
        (∀ j : Fin cList.length, ∃ s : Fin M_wh.F,
          M_wh.SameVertex s h_in ∧ M_wh.lab (M_wh.t0 s) = some cList[j]) ∧
        (∀ j : Fin cList.length, ∃ s : Fin M_wh.F,
          M_wh.SameVertex s h_in ∧ M_wh.SameFace s (emb (D.map.faceStep^[j.1] fi))) ∧
        (∀ z' : Fin M_wh.F, M_wh.lab z' = none →
          M_wh.SameVertex z' h_out ∨ M_wh.SameVertex z' h_in)) ∧
      (∀ z' : Fin M_wh.F, (∃ z, emb z = z') ∨ M_wh.lab z' = none ∨ M_wh.lab (M_wh.t0 z') = none) ∧
      (∀ z' : Fin M_wh.F, (∀ s : Fin M_wh.F, M_wh.lab s = none → ¬ M_wh.SameFace s z') →
        ∃ z : Fin D.map.F, ¬ D.map.SameFace D.f_out z ∧
          (∀ fi, D.f_in = some fi → ¬ D.map.SameFace fi z) ∧
          M_wh.SameFace z' (emb z)) := by
  have hdist_out : ∀ i j : Fin Ω.length, i ≠ j →
      ¬ D.map.SameVertex (D.map.faceStep^[i.1] D.f_out) (D.map.faceStep^[j.1] D.f_out) := by
    intro i j hij hsv
    have hEq := (D.f_out_lab i).symm.trans ((D.isValid.lab_eq_of_sameVertex hsv).trans (D.f_out_lab j))
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff D.hΩ_nd).mp (Option.some.inj hEq)))
  obtain ⟨M1, emb1, h_out1, spoke_out1, hM1v, hM1χ, hM1N, hlab1, ht01, ht21, hsv1, hse1, hunt1,
    hhout1_lab, _, hsp1_v, _, _, hcov1, htri1, hoff1⟩ :=
    D.map.addStarInFace D.isValid (by have := D.hΩ_len; omega : 2 ≤ Ω.length) D.f_out_len hdist_out
  have hM1_none : ∀ z' : Fin M1.F, M1.lab z' = none → M1.SameVertex z' h_out1 := by
    intro z' hz'
    rcases hcov1 z' with ⟨z, rfl⟩ | ⟨i, hi⟩
    · obtain ⟨v, _, hv⟩ := D.all_labeled z
      rw [hlab1, hv] at hz'; cases hz'
    · rcases (M1.sameEdge_iff hM1v.1).mp hi with rfl | rfl | rfl | rfl
      · exact (hsp1_v i).1
      · exfalso
        have hl := (hM1v.lab_eq_of_sameVertex (hsp1_v i).2).trans (by rw [hlab1, D.f_out_lab i])
        rw [hz'] at hl; cases hl
      · exact (M1.sameVertex_t2 _).symm.trans (hsp1_v i).1
      · exfalso
        have ht02 : M1.SameVertex (M1.t0 (M1.t2 (spoke_out1 i))) (M1.t0 (spoke_out1 i)) := by
          rw [hM1v.1.t0_t2]; exact (M1.sameVertex_t2 _).symm
        have hl := (hM1v.lab_eq_of_sameVertex (ht02.trans (hsp1_v i).2)).trans (by rw [hlab1, D.f_out_lab i])
        rw [hz'] at hl; cases hl
  rcases Option.eq_none_or_eq_some C with hC | ⟨cList, hC⟩
  · have hfi_none : D.f_in = none := D.f_in_none hC
    refine ⟨M1, emb1, h_out1, hM1v, hM1χ.trans D.eulerChar,
      fun v => (hM1N v).trans (D.isNode_iff v), hlab1, ht01, ht21, hsv1, hse1,
      fun z hz _ => ⟨(hunt1 z hz).1, (hunt1 z hz).2.1, (hunt1 z hz).2.2.1⟩,
      hhout1_lab,
      fun i => ⟨spoke_out1 i, (hsp1_v i).1,
        (hM1v.lab_eq_of_sameVertex (hsp1_v i).2).trans (by rw [hlab1, D.f_out_lab i])⟩,
      htri1, fun _ => hM1_none,
      (fun _ hCs => by rw [hC] at hCs; cases hCs),
      fun z' => ?_, fun z' hz' => ?_⟩
    · rcases hcov1 z' with ⟨z, rfl⟩ | ⟨i, hi⟩
      · exact Or.inl ⟨z, rfl⟩
      · rcases (M1.sameEdge_iff hM1v.1).mp hi with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ((hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab))
        · exact Or.inr (Or.inr (by rw [hM1v.1.t0_t0]; exact (hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab))
        · exact Or.inr (Or.inl (((hM1v.2.1 _).2).trans ((hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab)))
        · exact Or.inr (Or.inr (by rw [hM1v.1.t0_t0]; exact ((hM1v.2.1 _).2).trans ((hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab)))
    · obtain ⟨z, hz, hsf⟩ := hoff1 z' (fun s hs => hz' s ((hM1v.lab_eq_of_sameVertex hs).trans hhout1_lab))
      exact ⟨z, hz, (fun _ hfi => by rw [hfi_none] at hfi; cases hfi), hsf⟩
  · obtain ⟨fi, hfi, hc_len, hc_nd, _, hne_of, hfi_len, hfi_lab, _⟩ := D.f_in_some cList hC
    have hiter_fi : ∀ k : ℕ, M1.faceStep^[k] (emb1 fi) = emb1 (D.map.faceStep^[k] fi) := by
      intro k; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]
        exact (hunt1 _ (fun h => hne_of (h.trans (D.map.sameFace_faceStep_iterate fi k).symm))).1
    have hfi_len1 : M1.faceLength (emb1 fi) = cList.length :=
      (hunt1 fi hne_of).2.1.trans hfi_len
    have hdist_in : ∀ i j : Fin cList.length, i ≠ j →
        ¬ M1.SameVertex (M1.faceStep^[i.1] (emb1 fi)) (M1.faceStep^[j.1] (emb1 fi)) := by
      intro i j hij hsv
      rw [hiter_fi i.1, hiter_fi j.1] at hsv
      have hEq := (hfi_lab i).symm.trans ((D.isValid.lab_eq_of_sameVertex ((hsv1 _ _).mp hsv)).trans (hfi_lab j))
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hc_nd).mp (Option.some.inj hEq)))
    obtain ⟨M2, emb2, h_in2, spoke_in2, hM2v, hM2χ, hM2N, hlab2, ht02, ht22, hsv2, hse2, hunt2,
      hhin2_lab, hhin2_fresh, hsp2_v, _, _, hcov2, htri2, hoff2⟩ :=
      M1.addStarInFace hM1v (by omega : 2 ≤ cList.length) hfi_len1 hdist_in
    let emb : Fin D.map.F ↪ Fin M2.F := emb1.trans emb2
    have hnot_fi_hout : ∀ s : Fin M1.F, M1.SameVertex s h_out1 → ¬ M1.SameFace (emb1 fi) s := by
      intro s hsv_s hsf_s
      obtain ⟨k, hk⟩ := exists_faceStep_sameEdge_of_sameFace hM1v.1 hsf_s
      have hlab_s : M1.lab s = none := (hM1v.lab_eq_of_sameVertex hsv_s).trans hhout1_lab
      have hse_k : M1.SameEdge s (emb1 (D.map.faceStep^[k.1] fi)) := by
        rw [← hiter_fi k.1]; exact hk
      rcases (M1.sameEdge_iff hM1v.1).mp hse_k.symm with h | h | h | h
      · rw [h, hlab1] at hlab_s; obtain ⟨v, _, hv⟩ := D.all_labeled _; rw [hv] at hlab_s; cases hlab_s
      · rw [h, ht01, hlab1] at hlab_s; obtain ⟨v, _, hv⟩ := D.all_labeled _; rw [hv] at hlab_s; cases hlab_s
      · rw [h, ht21, hlab1] at hlab_s; obtain ⟨v, _, hv⟩ := D.all_labeled _; rw [hv] at hlab_s; cases hlab_s
      · rw [h, ht21, ht01, hlab1] at hlab_s; obtain ⟨v, _, hv⟩ := D.all_labeled _; rw [hv] at hlab_s; cases hlab_s
    have hM2_none : ∀ z' : Fin M2.F, M2.lab z' = none →
        M2.SameVertex z' (emb2 h_out1) ∨ M2.SameVertex z' h_in2 := by
      intro z' hz'
      rcases hcov2 z' with ⟨w1, rfl⟩ | ⟨j, hj⟩
      · left; exact (hsv2 _ _).mpr (hM1_none w1 ((hlab2 w1).symm.trans hz'))
      · right
        rcases (M2.sameEdge_iff hM2v.1).mp hj with rfl | rfl | rfl | rfl
        · exact (hsp2_v j).1
        · exfalso
          have hl := (hM2v.lab_eq_of_sameVertex (hsp2_v j).2).trans (by rw [hlab2, hiter_fi j.1, hlab1, hfi_lab j])
          rw [hz'] at hl; cases hl
        · exact (M2.sameVertex_t2 _).symm.trans (hsp2_v j).1
        · exfalso
          have ht02' : M2.SameVertex (M2.t0 (M2.t2 (spoke_in2 j))) (M2.t0 (spoke_in2 j)) := by
            rw [hM2v.1.t0_t2]; exact (M2.sameVertex_t2 _).symm
          have hl := (hM2v.lab_eq_of_sameVertex (ht02'.trans (hsp2_v j).2)).trans
            (by rw [hlab2, hiter_fi j.1, hlab1, hfi_lab j])
          rw [hz'] at hl; cases hl
    refine ⟨M2, emb, emb2 h_out1, hM2v, hM2χ.trans (hM1χ.trans D.eulerChar),
      fun v => (hM2N v).trans ((hM1N v).trans (D.isNode_iff v)),
      fun z => (hlab2 _).trans (hlab1 z),
      fun z => (ht02 _).trans (congrArg emb2 (ht01 z)),
      fun z => (ht22 _).trans (congrArg emb2 (ht21 z)),
      fun a b => (hsv2 _ _).trans (hsv1 a b),
      fun a b => (hse2 _ _).trans (hse1 a b),
      fun z hz_out hz_in => ?_,
      (hlab2 _).trans hhout1_lab,
      fun i => ⟨emb2 (spoke_out1 i), (hsv2 _ _).mpr (hsp1_v i).1, by
        rw [ht02, hlab2]
        exact (hM1v.lab_eq_of_sameVertex (hsp1_v i).2).trans (by rw [hlab1, D.f_out_lab i])⟩,
      fun i => ?_,
      (fun hCn => by rw [hC] at hCn; cases hCn),
      fun cL' hC' => ?_,
      fun z' => ?_, fun z' hz' => ?_⟩
    · have hnot_fi_z : ¬ M1.SameFace (emb1 fi) (emb1 z) := fun h =>
        hz_in fi hfi (((hunt1 fi hne_of).2.2.1 z).mp h)
      refine ⟨(hunt2 _ hnot_fi_z).1.trans (congrArg emb2 (hunt1 z hz_out).1),
        (hunt2 _ hnot_fi_z).2.1.trans (hunt1 z hz_out).2.1,
        fun w => ((hunt2 _ hnot_fi_z).2.2.1 (emb1 w)).trans ((hunt1 z hz_out).2.2.1 w)⟩
    · obtain ⟨s, hsv_s, hsf_s⟩ := htri1 i
      exact ⟨emb2 s, (hsv2 _ _).mpr hsv_s,
        ((hunt2 s (hnot_fi_hout s hsv_s)).2.2.1 _).mpr hsf_s⟩
    · have hcEq : cL' = cList := Option.some.inj (hC'.symm.trans hC)
      subst hcEq
      exact ⟨fi, h_in2, hfi, hhin2_lab, hhin2_fresh h_out1,
        fun j => ⟨spoke_in2 j, (hsp2_v j).1,
          (hM2v.lab_eq_of_sameVertex (hsp2_v j).2).trans (by rw [hlab2, hiter_fi j.1, hlab1, hfi_lab j])⟩,
        fun j => by
          obtain ⟨s, hsv_s, hsf_s⟩ := htri2 j
          rw [hiter_fi j.1] at hsf_s
          exact ⟨s, hsv_s, hsf_s⟩,
        hM2_none⟩
    · rcases hcov2 z' with ⟨w1, rfl⟩ | ⟨j, hj⟩
      · rcases hcov1 w1 with ⟨z, rfl⟩ | ⟨i, hi⟩
        · exact Or.inl ⟨z, rfl⟩
        · rcases (M1.sameEdge_iff hM1v.1).mp hi with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl ((hlab2 _).trans ((hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab)))
          · exact Or.inr (Or.inr (by rw [ht02, hlab2, hM1v.1.t0_t0]; exact (hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab))
          · exact Or.inr (Or.inl ((hlab2 _).trans (((hM1v.2.1 _).2).trans ((hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab))))
          · exact Or.inr (Or.inr (by rw [ht02, hlab2, hM1v.1.t0_t0]; exact ((hM1v.2.1 _).2).trans ((hM1v.lab_eq_of_sameVertex (hsp1_v i).1).trans hhout1_lab)))
      · rcases (M2.sameEdge_iff hM2v.1).mp hj with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ((hM2v.lab_eq_of_sameVertex (hsp2_v j).1).trans hhin2_lab))
        · exact Or.inr (Or.inr (by rw [hM2v.1.t0_t0]; exact (hM2v.lab_eq_of_sameVertex (hsp2_v j).1).trans hhin2_lab))
        · exact Or.inr (Or.inl (((hM2v.2.1 _).2).trans ((hM2v.lab_eq_of_sameVertex (hsp2_v j).1).trans hhin2_lab)))
        · exact Or.inr (Or.inr (by rw [hM2v.1.t0_t0]; exact ((hM2v.2.1 _).2).trans ((hM2v.lab_eq_of_sameVertex (hsp2_v j).1).trans hhin2_lab)))
    · obtain ⟨w1, hw1_off, hsf_w1⟩ := hoff2 z' (fun s hs => hz' s ((hM2v.lab_eq_of_sameVertex hs).trans hhin2_lab))
      obtain ⟨z, hz_out, hsf_z⟩ := hoff1 w1 (fun s hs hsf_sw => by
        have hnot_s := hnot_fi_hout s hs
        have hsf2 : M2.SameFace (emb2 s) z' :=
          (((hunt2 s hnot_s).2.2.1 w1).mpr hsf_sw).trans hsf_w1.symm
        exact hz' (emb2 s) ((hlab2 s).trans ((hM1v.lab_eq_of_sameVertex hs).trans hhout1_lab)) hsf2)
      have hz_in : ∀ fi', D.f_in = some fi' → ¬ D.map.SameFace fi' z := fun fi' hfi' h => by
        have hEq : fi' = fi := Option.some.inj (hfi'.symm.trans hfi)
        rw [hEq] at h
        exact hw1_off ((((hunt1 fi hne_of).2.2.1 z).mpr h).trans hsf_z.symm)
      exact ⟨z, hz_out, hz_in, hsf_w1.trans (((hunt2 w1 hw1_off).2.2.1 (emb1 z)).mpr hsf_z)⟩

/-! ## Claim 8.A — Part 1: unique triangular faces for exterior-clique triples -/

public section

/-- **Claim 8.A (Triangular face existence and uniqueness):**
On an `ExteriorDiskDrawing` of a 4-neighbour graph `H` off `Ω` (with outer boundary cycle `Ω` of
length `≥ 4` and optional vortex boundary `C` of length `≥ 4`), every exterior-clique triple
`{a, b, c} ⊆ V_ext` bounds a unique triangular face `f_T` of exact length `3` off `f_out` (and off
`f_in` when present) whose three corners carry `{a, b, c}` in cyclic order. Distinct triples yield
distinct faces. -/
theorem claim_8_A_triple_faces {H : SimpleGraph ℕ} {V_J : Finset ℕ} {Ω : List ℕ}
    {V_ext : Finset ℕ} {E_ext : SimpleGraph ℕ} {C : Option (List ℕ)}
    (D : ExteriorDiskDrawing H V_J Ω V_ext E_ext C)
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ V_J → Disjoint U Ω.toFinset →
      4 ≤ (simpleNbrs H V_J U).card)
    {a b c : ℕ} (_ha : a ∈ V_ext) (_hb : b ∈ V_ext) (_hc : c ∈ V_ext)
    (hab : E_ext.Adj a b) (hbc : E_ext.Adj b c) (hca : E_ext.Adj c a) :
    ∃ f_T : Fin D.map.F,
      D.map.faceLength f_T = 3 ∧
      ¬ D.map.SameFace D.f_out f_T ∧
      (∀ fi, D.f_in = some fi → ¬ D.map.SameFace fi f_T) ∧
      (∀ w : Fin D.map.F, D.map.SameFace f_T w →
        D.map.lab w = some a ∨ D.map.lab w = some b ∨ D.map.lab w = some c) ∧
      (D.map.AppearsAround f_T [a, b, c] ∨ D.map.AppearsAround f_T [a, c, b]) := by
  classical
  obtain ⟨M_wh, emb, h_out, hMwh_v, hMwh_χ, _, hlab_e, ht0_e, ht2_e, _, hse_e, hunt_e,
    hhout_lab, hsp_out, htri_out, hnone_C, hsome_C, hcov_wh, hoff_wh⟩ := buildWheelDrawing D
  obtain ⟨e_ab, hab1, hab2, hab_no, hab_ni⟩ := D.extEdge a b hab
  obtain ⟨e_bc, hbc1, hbc2, hbc_no, hbc_ni⟩ := D.extEdge b c hbc
  obtain ⟨e_ca, hca1, hca2, hca_no, hca_ni⟩ := D.extEdge c a hca
  let Δ : List (Fin M_wh.F) := [emb e_ab, emb e_bc, emb e_ca]
  have hΔ_cyc : M_wh.toMap.IsCycle Δ := by
    refine ⟨by simp [Δ], ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hlab_i : M_wh.lab Δ[i] = some (match i.1 with | 0 => a | 1 => b | _ => c) := by
        rcases i with ⟨i, hi⟩; simp [Δ] at hi
        interval_cases i <;> simp [Δ, hlab_e, hab1, hbc1, hca1]
      have hlab_j : M_wh.lab Δ[j] = some (match j.1 with | 0 => a | 1 => b | _ => c) := by
        rcases j with ⟨j, hj⟩; simp [Δ] at hj
        interval_cases j <;> simp [Δ, hlab_e, hab1, hbc1, hca1]
      have hEq := Option.some.inj (hlab_i.symm.trans ((hMwh_v.lab_eq_of_sameVertex hsv).trans hlab_j))
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; simp [Δ] at hi hj
      interval_cases i <;> interval_cases j
      all_goals try exact hij (Fin.ext rfl)
      all_goals try exact hab.ne hEq
      all_goals try exact hab.ne hEq.symm
      all_goals try exact hbc.ne hEq
      all_goals try exact hbc.ne hEq.symm
      all_goals try exact hca.ne hEq
      all_goals try exact hca.ne hEq.symm
    · intro i j hij hse
      have hends : ∀ (x y : Fin D.map.F) (u₁ v₁ u₂ v₂ : ℕ),
          D.map.lab x = some u₁ → D.map.lab (D.map.t0 x) = some v₁ →
          D.map.lab y = some u₂ → D.map.lab (D.map.t0 y) = some v₂ →
          D.map.SameEdge x y → (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
        intro x y u₁ v₁ u₂ v₂ hx1 hx2 hy1 hy2 h
        rcases (D.map.sameEdge_iff D.isValid.1).mp h with rfl | rfl | rfl | rfl
        · left; exact ⟨Option.some.inj (hx1.symm.trans hy1), Option.some.inj (hx2.symm.trans hy2)⟩
        · right
          exact ⟨Option.some.inj (hx1.symm.trans (by rw [D.isValid.1.t0_t0] at hy2; exact hy2)),
            Option.some.inj (hx2.symm.trans hy1)⟩
        · left
          exact ⟨Option.some.inj (hx1.symm.trans ((D.isValid.2.1 x).2.symm.trans hy1)),
            Option.some.inj (hx2.symm.trans ((D.isValid.2.1 (D.map.t0 x)).2.symm.trans
              (by rw [← D.isValid.1.t0_t2]; exact hy2)))⟩
        · right
          have hl1 : D.map.lab (D.map.t0 (D.map.t2 x)) = some v₁ := by
            rw [D.isValid.1.t0_t2, (D.isValid.2.1 _).2]; exact hx2
          have hl2 : D.map.lab (D.map.t0 (D.map.t0 (D.map.t2 x))) = some u₁ := by
            rw [D.isValid.1.t0_t0, (D.isValid.2.1 _).2]; exact hx1
          exact ⟨Option.some.inj (hl2.symm.trans hy2), Option.some.inj (hl1.symm.trans hy1)⟩
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; simp [Δ] at hi hj
      interval_cases i <;> interval_cases j
      all_goals try exact hij (Fin.ext rfl)
      all_goals (
        dsimp only [Δ] at hse
        have hse' := (hse_e _ _).mp hse)
      · rcases hends _ _ _ _ _ _ hab1 hab2 hbc1 hbc2 hse' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hab.ne h1
        · exact hca.ne h1.symm
      · rcases hends _ _ _ _ _ _ hab1 hab2 hca1 hca2 hse' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hca.ne h1.symm
        · exact hbc.ne h2
      · rcases hends _ _ _ _ _ _ hbc1 hbc2 hab1 hab2 hse' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hab.ne h1.symm
        · exact hca.ne h2
      · rcases hends _ _ _ _ _ _ hbc1 hbc2 hca1 hca2 hse' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hbc.ne h1
        · exact hab.ne h1.symm
      · rcases hends _ _ _ _ _ _ hca1 hca2 hab1 hab2 hse' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hca.ne h1
        · exact hbc.ne h1.symm
      · rcases hends _ _ _ _ _ _ hca1 hca2 hbc1 hbc2 hse' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hbc.ne h1.symm
        · exact hab.ne h2
    · intro i
      rcases i with ⟨i, hi⟩; simp [Δ] at hi
      interval_cases i
      · exact hMwh_v.2.2 _ _ b (by simp [Δ, ht0_e, hlab_e, hab2]) (by simp [Δ, hlab_e, hbc1])
      · exact hMwh_v.2.2 _ _ c (by simp [Δ, ht0_e, hlab_e, hbc2]) (by simp [Δ, hlab_e, hca1])
      · exact hMwh_v.2.2 _ _ a (by simp [Δ, ht0_e, hlab_e, hca2]) (by simp [Δ, hlab_e, hab1])
  let T : Finset ℕ := {a, b, c}
  have hT_card : T.card ≤ 3 := by
    have h1 : T.card ≤ ({b, c} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    have h2 : ({b, c} : Finset ℕ).card ≤ ({c} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
    simp at h2; omega
  have hΔ_labs : ∀ c' ∈ Δ, ∃ t ∈ T, M_wh.lab c' = some t := by
    intro c' hc'
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact ⟨a, by simp [T], by rw [hlab_e, hab1]⟩
    · exact ⟨b, by simp [T], by rw [hlab_e, hbc1]⟩
    · exact ⟨c, by simp [T], by rw [hlab_e, hca1]⟩
  have h_in_sp_for_lift : ∀ cList, C = some cList → ∃ h_in : Fin M_wh.F, M_wh.lab h_in = none ∧
      ∀ j : Fin cList.length, ∃ s : Fin M_wh.F,
        M_wh.SameVertex s h_in ∧ M_wh.lab (M_wh.t0 s) = some cList[j] := by
    intro cList hC
    obtain ⟨_, h_in, _, hl, _, hsp, _, _⟩ := hsome_C cList hC
    exact ⟨h_in, hl, hsp⟩
  have hside_ext_notT : ∀ z' : Fin M_wh.F, ∀ v ∈ V_ext, v ∉ T → M_wh.lab z' = some v →
      M_wh.toMap.SameFaceSide Δ z' h_out := by
    intro z' v hv hvT hlab_z
    obtain ⟨ω, w, hωΩ, _, hw⟩ := exists_walk_to_omega_avoiding h4 hT_card (D.hV_sub hv) hvT
    obtain ⟨p, hp⟩ := lift_walk_to_hub D hMwh_v emb hlab_e ht0_e h_out hhout_lab hsp_out
      h_in_sp_for_lift hv hωΩ w hw z' hlab_z
    refine Map.sameFaceSide_of_walk_avoiding_cycle hMwh_v.1 hΔ_cyc p (fun q hq c' hc' hEq => ?_) rfl rfl
    obtain ⟨t, htT, ht_lab⟩ := hΔ_labs c' hc'
    exact hp q hq c' hEq t htT ht_lab
  have hside_none : ∀ z' : Fin M_wh.F, M_wh.lab z' = none →
      M_wh.toMap.SameFaceSide Δ z' h_out := by
    intro z' hz'
    have hnot_on_Δ_none : ∀ w : Fin M_wh.F, M_wh.lab w = none →
        ∀ c' ∈ Δ, ¬ M_wh.SameVertex c' w := by
      intro w hw c' hc' hsv
      obtain ⟨t, _, ht⟩ := hΔ_labs c' hc'
      have := (hMwh_v.lab_eq_of_sameVertex hsv).symm.trans ht
      rw [hw] at this; cases this
    rcases Option.eq_none_or_eq_some C with hC | ⟨cList, hC⟩
    · exact Map.sameFaceSide_of_sameVertex_not_on_cycle hMwh_v.1 hΔ_cyc
        (hnot_on_Δ_none z' hz') (hnone_C hC z' hz')
    · obtain ⟨_, h_in, _, _, _, hsp_in, _, hnone_or⟩ := hsome_C cList hC
      rcases hnone_or z' hz' with hsv_out | hsv_in
      · exact Map.sameFaceSide_of_sameVertex_not_on_cycle hMwh_v.1 hΔ_cyc
          (hnot_on_Δ_none z' hz') hsv_out
      · obtain ⟨_, _, hc_len, hc_nd, hc_sub, _, _, _, _⟩ := D.f_in_some cList hC
        have hex_c0 : ∃ j : Fin cList.length, cList[j] ∉ T := by
          by_contra hall; push Not at hall
          have hsub : cList.toFinset ⊆ T := fun x hx => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
            exact hall ⟨j, hj⟩
          have hle := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hc_nd] at hle
          omega
        obtain ⟨j0, hj0_notT⟩ := hex_c0
        obtain ⟨s0, hs0_v, hs0_lab⟩ := hsp_in j0
        have h1 : M_wh.toMap.SameFaceSide Δ z' s0 :=
          Map.sameFaceSide_of_sameVertex_not_on_cycle hMwh_v.1 hΔ_cyc
            (hnot_on_Δ_none z' hz') (hsv_in.trans hs0_v.symm)
        have h2 : M_wh.toMap.SameFaceSide Δ s0 (M_wh.t0 s0) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        have h3 : M_wh.toMap.SameFaceSide Δ (M_wh.t0 s0) h_out :=
          hside_ext_notT (M_wh.t0 s0) cList[j0] (hc_sub _ (List.getElem_mem j0.2)) hj0_notT hs0_lab
        exact Relation.EqvGen.trans _ s0 _ h1 (Relation.EqvGen.trans _ (M_wh.t0 s0) _ h2 h3)
  obtain ⟨_, hΔ_sep, hΔ_cov⟩ := Map.cycle_two_sides hMwh_v.1 hMwh_χ hΔ_cyc
  have heab_in : emb e_ab ∈ Δ := by simp [Δ]
  have hside_in_ex : ∃ f_in_Δ : Fin M_wh.F,
      (f_in_Δ = emb e_ab ∨ f_in_Δ = M_wh.t2 (emb e_ab)) ∧
      ¬ M_wh.toMap.SameFaceSide Δ f_in_Δ h_out := by
    by_cases h1 : M_wh.toMap.SameFaceSide Δ (emb e_ab) h_out
    · refine ⟨M_wh.t2 (emb e_ab), Or.inr rfl, fun h2 =>
        hΔ_sep (emb e_ab) heab_in (Relation.EqvGen.trans _ h_out _ h1 (Relation.EqvGen.symm _ _ h2))⟩
    · exact ⟨emb e_ab, Or.inl rfl, h1⟩
  obtain ⟨f_in_Δ, _, hnot_out⟩ := hside_in_ex
  have hside_on_Δ : ∀ z' : Fin M_wh.F, M_wh.toMap.SameFaceSide Δ f_in_Δ z' → M_wh.toMap.OnCycle Δ z' := by
    intro z' hsz
    by_contra hnot_on
    apply hnot_out
    have hside_z_out : M_wh.toMap.SameFaceSide Δ z' h_out := by
      rcases hcov_wh z' with ⟨z, rfl⟩ | hnone1 | hnone2
      · obtain ⟨u, huV, hlu⟩ := D.all_labeled z
        obtain ⟨v, hvV, hlv⟩ := D.all_labeled (D.map.t0 z)
        by_cases huT : u ∈ T
        · by_cases hvT : v ∈ T
          · by_cases hrim_out : ∃ i : Fin Ω.length, D.map.SameEdge z (D.map.faceStep^[i.1] D.f_out)
            · obtain ⟨i, hi⟩ := hrim_out
              obtain ⟨s, hsv_s, hsf_s⟩ := htri_out i
              have hside_s : M_wh.toMap.SameFaceSide Δ s h_out :=
                hside_none s ((hMwh_v.lab_eq_of_sameVertex hsv_s).trans hhout_lab)
              have hside_rim : M_wh.toMap.SameFaceSide Δ (emb z) (emb (D.map.faceStep^[i.1] D.f_out)) := by
                have hse_wh : M_wh.SameEdge (emb z) (emb (D.map.faceStep^[i.1] D.f_out)) := (hse_e _ _).mpr hi
                rcases (M_wh.sameEdge_iff hMwh_v.1).mp hse_wh with h | h | h | h
                · rw [h]; exact Relation.EqvGen.refl _
                · rw [h]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
                · rw [h]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩)
                · rw [h]
                  exact Relation.EqvGen.trans _ (M_wh.t2 (emb z)) _
                    (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
                    (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
              have hside_fs : M_wh.toMap.SameFaceSide Δ (emb (D.map.faceStep^[i.1] D.f_out)) s :=
                (Map.sameFace_iff_eqvGen.mp hsf_s.symm).mono fun _ _ hr => Or.inl hr
              exact Relation.EqvGen.trans _ _ _ hside_rim (Relation.EqvGen.trans _ _ _ hside_fs hside_s)
            · push Not at hrim_out
              have hrim_in_or : (∀ cList fi, C = some cList → D.f_in = some fi →
                  ∀ j : Fin cList.length, ¬ D.map.SameEdge z (D.map.faceStep^[j.1] fi)) ∨
                  M_wh.toMap.SameFaceSide Δ (emb z) h_out := by
                rcases Option.eq_none_or_eq_some C with hC | ⟨cList, hC⟩
                · left; intro _ _ hCs; rw [hC] at hCs; cases hCs
                · obtain ⟨fi, h_in, hfi, hhin_lab, _, _, htri_in, _⟩ := hsome_C cList hC
                  by_cases hrim_in : ∃ j : Fin cList.length, D.map.SameEdge z (D.map.faceStep^[j.1] fi)
                  · right
                    obtain ⟨j, hj⟩ := hrim_in
                    obtain ⟨s, hsv_s, hsf_s⟩ := htri_in j
                    have hside_s : M_wh.toMap.SameFaceSide Δ s h_out :=
                      hside_none s ((hMwh_v.lab_eq_of_sameVertex hsv_s).trans hhin_lab)
                    have hse_wh : M_wh.SameEdge (emb z) (emb (D.map.faceStep^[j.1] fi)) := (hse_e _ _).mpr hj
                    have hside_rim : M_wh.toMap.SameFaceSide Δ (emb z) (emb (D.map.faceStep^[j.1] fi)) := by
                      rcases (M_wh.sameEdge_iff hMwh_v.1).mp hse_wh with h | h | h | h
                      · rw [h]; exact Relation.EqvGen.refl _
                      · rw [h]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
                      · rw [h]; exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩)
                      · rw [h]
                        exact Relation.EqvGen.trans _ (M_wh.t2 (emb z)) _
                          (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnot_on⟩))
                          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
                    have hside_fs : M_wh.toMap.SameFaceSide Δ (emb (D.map.faceStep^[j.1] fi)) s :=
                      (Map.sameFace_iff_eqvGen.mp hsf_s.symm).mono fun _ _ hr => Or.inl hr
                    exact Relation.EqvGen.trans _ _ _ hside_rim (Relation.EqvGen.trans _ _ _ hside_fs hside_s)
                  · push Not at hrim_in
                    left
                    intro cL' fi' hC' hfi'
                    have hcEq : cL' = cList := Option.some.inj (hC'.symm.trans hC)
                    have hfEq : fi' = fi := Option.some.inj (hfi'.symm.trans hfi)
                    subst hcEq; subst hfEq; exact hrim_in
              rcases hrim_in_or with hnot_in | hside_ok
              · exfalso
                obtain ⟨u', v', hlu', hlv', huv'_adj⟩ := D.nonRim_simple z hrim_out hnot_in
                have hu_eq : u = u' := Option.some.inj (hlu.symm.trans hlu')
                have hv_eq : v = v' := Option.some.inj (hlv.symm.trans hlv')
                subst hu_eq; subst hv_eq
                have hne_uv : u ≠ v := huv'_adj.ne
                simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT hvT
                rcases huT with hu_eq | hu_eq | hu_eq <;> rcases hvT with hv_eq | hv_eq | hv_eq
                all_goals try exact hne_uv (hu_eq.trans hv_eq.symm)
                · exact hnot_on ⟨emb e_ab, by simp [Δ], (hse_e _ _).mpr
                    (D.nonRim_unique e_ab z hab_no hab_ni hrim_out hnot_in a b hab1 hab2 (Or.inl ⟨hu_eq ▸ hlu, hv_eq ▸ hlv⟩))⟩
                · exact hnot_on ⟨emb e_ca, by simp [Δ], (hse_e _ _).mpr
                    (D.nonRim_unique e_ca z hca_no hca_ni hrim_out hnot_in c a hca1 hca2 (Or.inr ⟨hu_eq ▸ hlu, hv_eq ▸ hlv⟩))⟩
                · exact hnot_on ⟨emb e_ab, by simp [Δ], (hse_e _ _).mpr
                    (D.nonRim_unique e_ab z hab_no hab_ni hrim_out hnot_in a b hab1 hab2 (Or.inr ⟨hu_eq ▸ hlu, hv_eq ▸ hlv⟩))⟩
                · exact hnot_on ⟨emb e_bc, by simp [Δ], (hse_e _ _).mpr
                    (D.nonRim_unique e_bc z hbc_no hbc_ni hrim_out hnot_in b c hbc1 hbc2 (Or.inl ⟨hu_eq ▸ hlu, hv_eq ▸ hlv⟩))⟩
                · exact hnot_on ⟨emb e_ca, by simp [Δ], (hse_e _ _).mpr
                    (D.nonRim_unique e_ca z hca_no hca_ni hrim_out hnot_in c a hca1 hca2 (Or.inl ⟨hu_eq ▸ hlu, hv_eq ▸ hlv⟩))⟩
                · exact hnot_on ⟨emb e_bc, by simp [Δ], (hse_e _ _).mpr
                    (D.nonRim_unique e_bc z hbc_no hbc_ni hrim_out hnot_in b c hbc1 hbc2 (Or.inr ⟨hu_eq ▸ hlu, hv_eq ▸ hlv⟩))⟩
              · exact hside_ok
          · exact Relation.EqvGen.trans _ (M_wh.t0 (emb z)) _
              (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
              (hside_ext_notT _ v hvV hvT (by rw [ht0_e, hlab_e, hlv]))
        · exact hside_ext_notT _ u huV huT (by rw [hlab_e, hlu])
      · exact hside_none z' hnone1
      · exact Relation.EqvGen.trans _ (M_wh.t0 z') _
          (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
          (hside_none (M_wh.t0 z') hnone2)
    exact Relation.EqvGen.trans _ z' _ hsz hside_z_out
  have hside_eq_face : ∀ z' : Fin M_wh.F, M_wh.toMap.SameFaceSide Δ f_in_Δ z' → M_wh.SameFace f_in_Δ z' := by
    have haux : ∀ u v : Fin M_wh.F, M_wh.toMap.SameFaceSide Δ u v →
        M_wh.toMap.SameFaceSide Δ f_in_Δ u → M_wh.SameFace u v := by
      intro u v huv
      induction huv with
      | refl _ => intro _; exact M_wh.sameFace_refl _
      | symm x y hxy ih => intro hfx; exact (ih (Relation.EqvGen.trans _ _ _ hfx (Relation.EqvGen.symm _ _ hxy))).symm
      | trans x y w hxy _ ih1 ih2 => intro hfx; exact (ih1 hfx).trans (ih2 (Relation.EqvGen.trans _ _ _ hfx hxy))
      | rel x y hxy =>
        intro hfx
        rcases hxy with hf | ⟨rfl, hnot_on⟩
        · exact Quot.sound hf
        · exact absurd (hside_on_Δ x hfx) hnot_on
    intro z' hsz
    exact haux f_in_Δ z' hsz (Relation.EqvGen.refl _)
  have hno_hub_f_in : ∀ s : Fin M_wh.F, M_wh.lab s = none → ¬ M_wh.SameFace s f_in_Δ := by
    intro s hs hsf
    have hside_sf : M_wh.toMap.SameFaceSide Δ s f_in_Δ :=
      (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ hr => Or.inl hr
    exact hnot_out (Relation.EqvGen.trans _ s _ (Relation.EqvGen.symm _ _ hside_sf) (hside_none s hs))
  obtain ⟨f_T, hfT_out, hfT_in, hsf_fT⟩ := hoff_wh f_in_Δ hno_hub_f_in
  have hside_fT_iff : ∀ w : Fin D.map.F, D.map.SameFace f_T w ↔ M_wh.toMap.SameFaceSide Δ f_in_Δ (emb w) := by
    intro w
    constructor
    · intro hsf
      have hsf_wh : M_wh.SameFace f_in_Δ (emb w) :=
        hsf_fT.trans (((hunt_e f_T hfT_out hfT_in).2.2 w).mpr hsf)
      exact (Map.sameFace_iff_eqvGen.mp hsf_wh).mono fun _ _ hr => Or.inl hr
    · intro hside
      exact ((hunt_e f_T hfT_out hfT_in).2.2 w).mp (hsf_fT.symm.trans (hside_eq_face (emb w) hside))
  have hfT_on : ∀ w : Fin D.map.F, D.map.SameFace f_T w →
      D.map.SameEdge e_ab w ∨ D.map.SameEdge e_bc w ∨ D.map.SameEdge e_ca w := by
    intro w hw
    obtain ⟨c', hc', hse⟩ := hside_on_Δ (emb w) ((hside_fT_iff w).mp hw)
    simp only [Δ, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl
    · exact Or.inl ((hse_e _ _).mp hse)
    · exact Or.inr (Or.inl ((hse_e _ _).mp hse))
    · exact Or.inr (Or.inr ((hse_e _ _).mp hse))
  have heach_side : ∀ e ∈ [e_ab, e_bc, e_ca],
      (D.map.SameFace f_T e ∨ D.map.SameFace f_T (D.map.t2 e)) ∧
      ¬ (D.map.SameFace f_T e ∧ D.map.SameFace f_T (D.map.t2 e)) := by
    intro e he
    have heΔ : emb e ∈ Δ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [Δ]
    constructor
    · rcases hΔ_cov (emb e) heΔ f_in_Δ with h1 | h2
      · left; exact (hside_fT_iff e).mpr h1
      · right; exact (hside_fT_iff (D.map.t2 e)).mpr (by rw [← ht2_e]; exact h2)
    · rintro ⟨h1, h2⟩
      have hs1 := (hside_fT_iff e).mp h1
      have hs2 := (hside_fT_iff (D.map.t2 e)).mp h2
      rw [← ht2_e] at hs2
      exact hΔ_sep (emb e) heΔ (Relation.EqvGen.trans _ f_in_Δ _ (Relation.EqvGen.symm _ _ hs1) hs2)
  have hfT_labs : ∀ w : Fin D.map.F, D.map.SameFace f_T w →
      D.map.lab w = some a ∨ D.map.lab w = some b ∨ D.map.lab w = some c := by
    have hlab_se : ∀ (e w : Fin D.map.F) (u v : ℕ),
        D.map.lab e = some u → D.map.lab (D.map.t0 e) = some v → D.map.SameEdge e w →
        D.map.lab w = some u ∨ D.map.lab w = some v := by
      intro e w u v he1 he2 hse
      rcases (D.map.sameEdge_iff D.isValid.1).mp hse with rfl | rfl | rfl | rfl
      · exact Or.inl he1
      · exact Or.inr he2
      · exact Or.inl ((D.isValid.2.1 e).2.trans he1)
      · exact Or.inr (by rw [D.isValid.1.t0_t2, (D.isValid.2.1 _).2]; exact he2)
    intro w hw
    rcases hfT_on w hw with h1 | h2 | h3
    · rcases hlab_se e_ab w a b hab1 hab2 h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases hlab_se e_bc w b c hbc1 hbc2 h2 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases hlab_se e_ca w c a hca1 hca2 h3 with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  have hfl_le : D.map.faceLength f_T ≤ 3 := by
    let idxOf : {w : Fin D.map.F // D.map.SameFaceOrbit f_T w} → Fin 3 := fun w =>
      if D.map.SameEdge e_ab w.1 then ⟨0, by omega⟩
      else if D.map.SameEdge e_bc w.1 then ⟨1, by omega⟩
      else ⟨2, by omega⟩
    have hinj : Function.Injective idxOf := by
      have hsame_edge_eq : ∀ (e : Fin D.map.F), e ∈ [e_ab, e_bc, e_ca] →
          ∀ w₁ w₂ : Fin D.map.F, D.map.SameFaceOrbit f_T w₁ → D.map.SameFaceOrbit f_T w₂ →
            D.map.SameEdge e w₁ → D.map.SameEdge e w₂ → w₁ = w₂ := by
        intro e he w₁ w₂ ho1 ho2 hse1 hse2
        have hnot_both := (heach_side e he).2
        have hsf1 : D.map.SameFace f_T w₁ := Map.IsClosed.sameFace_of_sameFaceOrbit ho1
        have hsf2 : D.map.SameFace f_T w₂ := Map.IsClosed.sameFace_of_sameFaceOrbit ho2
        have hnot_t0 : ∀ x y : Fin D.map.F, D.map.SameFaceOrbit f_T x → D.map.SameFaceOrbit f_T y →
            x ≠ D.map.t0 y := by
          intro x y hx hy hEq
          have h1 : D.map.SameFaceOrbit y (D.map.t0 y) :=
            Map.sameFaceOrbit_trans (D.isValid.1.sameFaceOrbit_symm hy) (hEq ▸ hx)
          exact D.isValid.1.not_sameFaceOrbit_t0 y h1
        rcases (D.map.sameEdge_iff D.isValid.1).mp hse1 with rfl | rfl | rfl | rfl <;>
        rcases (D.map.sameEdge_iff D.isValid.1).mp hse2 with rfl | rfl | rfl | rfl
        all_goals try rfl
        all_goals try exact absurd rfl (hnot_t0 _ _ ho2 ho1)
        all_goals try exact absurd rfl (hnot_t0 _ _ ho1 ho2)
        all_goals try exact (hnot_both ⟨hsf1, hsf2⟩).elim
        all_goals try exact (hnot_both ⟨hsf2, hsf1⟩).elim
        all_goals try exact (hnot_both ⟨hsf1, hsf2.trans (D.map.sameFace_t0 _).symm⟩).elim
        all_goals try exact (hnot_both ⟨hsf2, hsf1.trans (D.map.sameFace_t0 _).symm⟩).elim
        all_goals try exact (hnot_both ⟨hsf1.trans (D.map.sameFace_t0 _).symm, hsf2⟩).elim
        all_goals try exact (hnot_both ⟨hsf2.trans (D.map.sameFace_t0 _).symm, hsf1⟩).elim
        all_goals try exact (hnot_both ⟨hsf1.trans (D.map.sameFace_t0 _).symm, hsf2.trans (D.map.sameFace_t0 _).symm⟩).elim
        all_goals try exact (hnot_both ⟨hsf2.trans (D.map.sameFace_t0 _).symm, hsf1.trans (D.map.sameFace_t0 _).symm⟩).elim
      intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
      apply Subtype.ext
      dsimp only [idxOf] at heq
      by_cases h1 : D.map.SameEdge e_ab w₁ <;> by_cases h2 : D.map.SameEdge e_ab w₂
      · exact hsame_edge_eq e_ab (by simp) w₁ w₂ hw₁ hw₂ h1 h2
      · simp only [h1, h2, ↓reduceIte] at heq; split_ifs at heq <;> simp at heq
      · simp only [h1, h2, ↓reduceIte] at heq; split_ifs at heq <;> simp at heq
      · by_cases h3 : D.map.SameEdge e_bc w₁ <;> by_cases h4 : D.map.SameEdge e_bc w₂
        · exact hsame_edge_eq e_bc (by simp) w₁ w₂ hw₁ hw₂ h3 h4
        · simp only [h1, h2, h3, h4, ↓reduceIte] at heq; simp at heq
        · simp only [h1, h2, h3, h4, ↓reduceIte] at heq; simp at heq
        · have hca1' : D.map.SameEdge e_ca w₁ := by
            rcases hfT_on w₁ (Map.IsClosed.sameFace_of_sameFaceOrbit hw₁) with h | h | h
            · exact absurd h h1
            · exact absurd h h3
            · exact h
          have hca2' : D.map.SameEdge e_ca w₂ := by
            rcases hfT_on w₂ (Map.IsClosed.sameFace_of_sameFaceOrbit hw₂) with h | h | h
            · exact absurd h h2
            · exact absurd h h4
            · exact h
          exact hsame_edge_eq e_ca (by simp) w₁ w₂ hw₁ hw₂ hca1' hca2'
    rw [← D.isValid.1.card_faceOrbit_eq_faceLength]
    have hle := Nat.card_le_card_of_injective idxOf hinj
    simpa using hle
  have hex_orb_lab : ∀ u : ℕ, (∃ w : Fin D.map.F, D.map.SameFace f_T w ∧ D.map.lab w = some u) →
      ∃ k < D.map.faceLength f_T, D.map.lab (D.map.faceStep^[k] f_T) = some u := by
    rintro u ⟨w, hsf, hlu⟩
    rcases D.isValid.1.corner_orbit_split hsf with ⟨ho, _⟩ | ⟨_, ho⟩
    · obtain ⟨k, hk, rfl⟩ := D.isValid.1.exists_lt_faceLength_of_sameFaceOrbit ho
      exact ⟨k, hk, hlu⟩
    · obtain ⟨k, hk, hEq⟩ := D.isValid.1.exists_lt_faceLength_of_sameFaceOrbit ho
      exact ⟨k, hk, hEq.symm ▸ ((D.isValid.2.1 w).1.trans hlu)⟩
  have ha_ex : ∃ k < D.map.faceLength f_T, D.map.lab (D.map.faceStep^[k] f_T) = some a := by
    apply hex_orb_lab a
    rcases (heach_side e_ab (by simp)).1 with h | h
    · exact ⟨e_ab, h, hab1⟩
    · exact ⟨D.map.t2 e_ab, h, (D.isValid.2.1 e_ab).2.trans hab1⟩
  have hb_ex : ∃ k < D.map.faceLength f_T, D.map.lab (D.map.faceStep^[k] f_T) = some b := by
    apply hex_orb_lab b
    rcases (heach_side e_bc (by simp)).1 with h | h
    · exact ⟨e_bc, h, hbc1⟩
    · exact ⟨D.map.t2 e_bc, h, (D.isValid.2.1 e_bc).2.trans hbc1⟩
  have hc_ex : ∃ k < D.map.faceLength f_T, D.map.lab (D.map.faceStep^[k] f_T) = some c := by
    apply hex_orb_lab c
    rcases (heach_side e_ca (by simp)).1 with h | h
    · exact ⟨e_ca, h, hca1⟩
    · exact ⟨D.map.t2 e_ca, h, (D.isValid.2.1 e_ca).2.trans hca1⟩
  obtain ⟨ka, hka, hlab_ka⟩ := ha_ex
  obtain ⟨kb, hkb, hlab_kb⟩ := hb_ex
  obtain ⟨kc, hkc, hlab_kc⟩ := hc_ex
  have hne_ab : ka ≠ kb := fun h => hab.ne (Option.some.inj (hlab_ka.symm.trans (h ▸ hlab_kb)))
  have hne_bc : kb ≠ kc := fun h => hbc.ne (Option.some.inj (hlab_kb.symm.trans (h ▸ hlab_kc)))
  have hne_ca : kc ≠ ka := fun h => hca.ne (Option.some.inj (hlab_kc.symm.trans (h ▸ hlab_ka)))
  have hfl_eq : D.map.faceLength f_T = 3 := by omega
  let r : Fin D.map.F := D.map.faceStep^[ka] f_T
  have hsf_r : D.map.SameFace f_T r := D.map.sameFace_faceStep_iterate f_T ka
  have hfl_r : D.map.faceLength r = 3 := (D.isValid.1.faceLength_eq_of_sameFace hsf_r).trans hfl_eq
  have hlab_r0 : D.map.lab r = some a := hlab_ka
  have hmod_step : ∀ j < 3, D.map.faceStep^[j] r = D.map.faceStep^[(ka + j) % 3] f_T := by
    intro j _
    dsimp only [r]
    rw [← Function.iterate_add_apply, Nat.add_comm, faceStep_iterate_mod', hfl_eq]
  have h12 : ((ka + 1) % 3 = kb ∧ (ka + 2) % 3 = kc) ∨ ((ka + 1) % 3 = kc ∧ (ka + 2) % 3 = kb) := by
    omega
  refine ⟨f_T, hfl_eq, hfT_out, hfT_in, hfT_labs, ?_⟩
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨r, hsf_r, fun i => i.1, fun _ _ hij => hij, fun i => by rw [hfl_r]; exact i.2, fun i => ?_⟩
    rcases i with ⟨i, hi⟩; simp at hi
    interval_cases i
    · simpa using hlab_r0
    · rw [hmod_step 1 (by omega), h1]; exact hlab_kb
    · rw [hmod_step 2 (by omega), h2]; exact hlab_kc
  · right
    refine ⟨r, hsf_r, fun i => i.1, fun _ _ hij => hij, fun i => by rw [hfl_r]; exact i.2, fun i => ?_⟩
    rcases i with ⟨i, hi⟩; simp at hi
    interval_cases i
    · simpa using hlab_r0
    · rw [hmod_step 1 (by omega), h1]; exact hlab_kc
    · rw [hmod_step 2 (by omega), h2]; exact hlab_kb

end

/-! ## Claim 8.A — Part 2: fitting all grouped stars on a wheel drawing -/

/-- Helper: extract 3 distinct elements from a `Finset ℕ` of cardinality `3`. -/
private theorem finset_card_three_iff {P : Finset ℕ} (hP : P.card = 3) :
    ∃ a b c : ℕ, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ P = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  let P1 := P.erase a
  have hP1 : P1.card = 2 := by rw [Finset.card_erase_of_mem ha, hP]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < P1.card)
  let P2 := P1.erase b
  have hP2 : P2.card = 1 := by rw [Finset.card_erase_of_mem hb, hP1]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hP2
  have hcP2 : c ∈ P2 := by rw [hc]; simp
  have hcP1 : c ∈ P1 := Finset.mem_of_mem_erase hcP2
  have hca : c ≠ a := (Finset.mem_erase.mp hcP1).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hcP2).1
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  refine ⟨a, b, c, hba.symm, hcb.symm, hca, ?_⟩
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · right; right
        have hxP2 : x ∈ P2 := Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hc, Finset.mem_singleton] at hxP2; exact hxP2
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact Finset.mem_of_mem_erase hb
    · exact Finset.mem_of_mem_erase hcP1

/-- Helper: extract 2 distinct elements from a `Finset ℕ` of cardinality `2`. -/
private theorem finset_card_two_iff {P : Finset ℕ} (hP : P.card = 2) :
    ∃ a b : ℕ, a ≠ b ∧ P = {a, b} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  let P1 := P.erase a
  have hP1 : P1.card = 1 := by rw [Finset.card_erase_of_mem ha, hP]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hP1
  have hbP1 : b ∈ P1 := by rw [hb]; simp
  have hba : b ≠ a := (Finset.mem_erase.mp hbP1).1
  refine ⟨a, b, hba.symm, ?_⟩
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have hxP1 : x ∈ P1 := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [hb, Finset.mem_singleton] at hxP1; exact hxP1
  · rintro (rfl | rfl)
    · exact ha
    · exact Finset.mem_of_mem_erase hbP1

public section

end

/-! ## Claim 8.A — Part 3: converting an `ExteriorDiskDrawing` + groups into a `Rendition` -/

/-- Inductively allocate pairwise distinct faces (all distinct from `f_out` and optional `f_in`)
for a list of `PieceGroup`s on an `ExteriorDiskDrawing`. -/
private theorem allocate_piece_faces {H : SimpleGraph ℕ} {V_J : Finset ℕ} {Ω : List ℕ}
    {V_ext : Finset ℕ} {E_ext : SimpleGraph ℕ} {C : Option (List ℕ)}
    (D : ExteriorDiskDrawing H V_J Ω V_ext E_ext C)
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ V_J → Disjoint U Ω.toFinset →
      4 ≤ (simpleNbrs H V_J U).card)
    (groups : List PieceGroup)
    (hgrp_ports : ∀ g ∈ groups, g.ports.card ≤ 3 ∧ g.ports ⊆ V_ext ∧
      ∀ u ∈ g.ports, ∀ v ∈ g.ports, u ≠ v → E_ext.Adj u v)
    (hgrp_tri_nodup : ∀ i j : Fin groups.length, i ≠ j →
      groups[i].ports.card = 3 → groups[i].ports ≠ groups[j].ports) :
    ∃ (M : NodeMap) (f_out' : Fin M.F) (f_in' : Option (Fin M.F))
      (pLists : Fin groups.length → List ℕ) (gFaces : Fin groups.length → Fin M.F),
      M.IsValid ∧ M.eulerChar = 2 ∧
      (∀ v, M.IsNode v ↔ v ∈ V_ext) ∧
      M.AppearsAround f_out' Ω ∧
      (C = none → f_in' = none) ∧
      (∀ cList, C = some cList → ∃ fi', f_in' = some fi' ∧ ¬ M.SameFace f_out' fi' ∧ M.AppearsAround fi' cList) ∧
      (∀ i : Fin groups.length,
        (pLists i).Nodup ∧ (pLists i).toFinset = groups[i].ports ∧
        M.AppearsAround (gFaces i) (pLists i) ∧
        ¬ M.SameFace (gFaces i) f_out' ∧
        (∀ fi', f_in' = some fi' → ¬ M.SameFace (gFaces i) fi')) ∧
      (∀ i j : Fin groups.length, i ≠ j → ¬ M.SameFace (gFaces i) (gFaces j)) := by
  classical
  let triIdx : List (Fin groups.length) := (List.finRange groups.length).filter fun i => decide (groups[i].ports.card = 3)
  let pairIdx : List (Fin groups.length) := (List.finRange groups.length).filter fun i => decide (groups[i].ports.card = 2)
  let smallIdx : List (Fin groups.length) := (List.finRange groups.length).filter fun i => decide (groups[i].ports.card ≤ 1)
  have htri_alloc : ∀ i : Fin groups.length, groups[i].ports.card = 3 →
      ∃ (pL : List ℕ) (f_T : Fin D.map.F),
        pL.Nodup ∧ pL.toFinset = groups[i].ports ∧
        D.map.AppearsAround f_T pL ∧
        ¬ D.map.SameFace f_T D.f_out ∧
        (∀ fi, D.f_in = some fi → ¬ D.map.SameFace f_T fi) ∧
        (∀ w : Fin D.map.F, D.map.SameFace f_T w → ∃ u ∈ groups[i].ports, D.map.lab w = some u) := by
    intro i hi3
    obtain ⟨_, hsub, hcliq⟩ := hgrp_ports groups[i] (List.getElem_mem i.2)
    obtain ⟨a, b, c, hab_ne, hbc_ne, hca_ne, hP_eq⟩ := finset_card_three_iff hi3
    have ha : a ∈ V_ext := hsub (by rw [hP_eq]; simp)
    have hb : b ∈ V_ext := hsub (by rw [hP_eq]; simp)
    have hc : c ∈ V_ext := hsub (by rw [hP_eq]; simp)
    have hab : E_ext.Adj a b := hcliq a (by rw [hP_eq]; simp) b (by rw [hP_eq]; simp) hab_ne
    have hbc : E_ext.Adj b c := hcliq b (by rw [hP_eq]; simp) c (by rw [hP_eq]; simp) hbc_ne
    have hca : E_ext.Adj c a := hcliq c (by rw [hP_eq]; simp) a (by rw [hP_eq]; simp) hca_ne
    obtain ⟨f_T, _, hout, hin, hlabs, happ⟩ := claim_8_A_triple_faces D h4 ha hb hc hab hbc hca
    have hlabs' : ∀ w, D.map.SameFace f_T w → ∃ u ∈ groups[i].ports, D.map.lab w = some u := fun w hw => by
      rcases hlabs w hw with h | h | h
      · exact ⟨a, by rw [hP_eq]; simp, h⟩
      · exact ⟨b, by rw [hP_eq]; simp, h⟩
      · exact ⟨c, by rw [hP_eq]; simp, h⟩
    rcases happ with h1 | h2
    · refine ⟨[a, b, c], f_T, by simp [hab_ne, hbc_ne, hca_ne.symm], ?_, h1,
        fun h => hout h.symm, fun fi hfi h => hin fi hfi h.symm, hlabs'⟩
      ext x; rw [hP_eq]; simp
    · refine ⟨[a, c, b], f_T, by simp [hca_ne.symm, hab_ne, hbc_ne.symm], ?_, h2,
        fun h => hout h.symm, fun fi hfi h => hin fi hfi h.symm, hlabs'⟩
      ext x; rw [hP_eq]; simp; tauto
  choose triPL triFace htri_nd htri_fin htri_app htri_out htri_in htri_labs using htri_alloc
  have htri_pair : ∀ i (hi : groups[i].ports.card = 3) j (hj : groups[j].ports.card = 3),
      i ≠ j → ¬ D.map.SameFace (triFace i hi) (triFace j hj) := by
    intro i hi j hj hij hsf
    have hsub : groups[j].ports ⊆ groups[i].ports := by
      intro u hu
      have huL : u ∈ triPL j hj := List.mem_toFinset.mp (htri_fin j hj ▸ hu)
      obtain ⟨r, hfr, pos, _, _, hlab⟩ := htri_app j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp huL
      obtain ⟨u', hu', hlu'⟩ := htri_labs i hi _ (hsf.trans (hfr.trans (D.map.sameFace_faceStep_iterate r _)))
      exact Option.some.inj ((hlab ⟨k, hk⟩).symm.trans hlu') ▸ hu'
    exact hgrp_tri_nodup i j hij hi (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Stage 2: Induct over `pairIdx`, peeling bigons via `NodeMap.addEdge_bigon_and_shrunk`.
  have hstage2 : ∀ (L : List (Fin groups.length)), L.Nodup →
      (∀ i ∈ L, groups[i].ports.card = 2) →
      ∃ (M : NodeMap) (emb : Fin D.map.F ↪ Fin M.F)
        (f_out' : Fin M.F) (f_in' : Option (Fin M.F))
        (pLists : ∀ i, i ∈ triIdx ∨ i ∈ L → List ℕ)
        (gFaces : ∀ i, i ∈ triIdx ∨ i ∈ L → Fin M.F),
        M.IsValid ∧ M.eulerChar = 2 ∧
        (∀ v, M.IsNode v ↔ v ∈ V_ext) ∧
        (∀ z, M.lab (emb z) = D.map.lab z) ∧
        (∀ z, M.t0 (emb z) = emb (D.map.t0 z)) ∧
        f_out' = emb D.f_out ∧
        M.AppearsAround f_out' Ω ∧
        (∀ z : Fin D.map.F, ¬ D.map.SameFace D.f_out z → ¬ M.SameFace f_out' (emb z)) ∧
        (C = none → f_in' = none) ∧
        (∀ cList, C = some cList → ∃ fi fi', D.f_in = some fi ∧ f_in' = some fi' ∧
          fi' = emb fi ∧ ¬ M.SameFace f_out' fi' ∧ M.AppearsAround fi' cList ∧
          (∀ z : Fin D.map.F, ¬ D.map.SameFace fi z → ¬ M.SameFace fi' (emb z))) ∧
        (∀ i (hi : i ∈ triIdx ∨ i ∈ L),
          (pLists i hi).Nodup ∧ (pLists i hi).toFinset = groups[i].ports ∧
          M.AppearsAround (gFaces i hi) (pLists i hi) ∧
          ¬ M.SameFace (gFaces i hi) f_out' ∧
          (∀ fi', f_in' = some fi' → ¬ M.SameFace (gFaces i hi) fi')) ∧
        (∀ i (hi : i ∈ triIdx ∨ i ∈ L) j (hj : j ∈ triIdx ∨ j ∈ L), i ≠ j →
          ¬ M.SameFace (gFaces i hi) (gFaces j hj)) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      have hf_out_app : D.map.AppearsAround D.f_out Ω :=
        appearsAround_of_faceLength_lab D.f_out_len D.f_out_lab
      refine ⟨D.map, Function.Embedding.refl _, D.f_out, D.f_in,
        fun i hi => triPL i (by have h := hi.resolve_right (List.not_mem_nil); simp [triIdx] at h; exact h),
        fun i hi => triFace i (by have h := hi.resolve_right (List.not_mem_nil); simp [triIdx] at h; exact h),
        D.isValid, D.eulerChar, D.isNode_iff, fun _ => rfl, fun _ => rfl, rfl, hf_out_app,
        fun _ h => h, D.f_in_none, fun cList hC => ?_,
        fun i hi =>
          let h3 : groups[i].ports.card = 3 := by
            have h := hi.resolve_right (List.not_mem_nil); simp [triIdx] at h; exact h
          ⟨htri_nd i h3, htri_fin i h3, htri_app i h3, htri_out i h3, htri_in i h3⟩,
        fun i hi j hj hij =>
          let h3i : groups[i].ports.card = 3 := by
            have h := hi.resolve_right (List.not_mem_nil); simp [triIdx] at h; exact h
          let h3j : groups[j].ports.card = 3 := by
            have h := hj.resolve_right (List.not_mem_nil); simp [triIdx] at h; exact h
          htri_pair i h3i j h3j hij⟩
      obtain ⟨fi, hfi, _, _, _, hne_of, hfi_len, hfi_lab, _⟩ := D.f_in_some cList hC
      exact ⟨fi, fi, hfi, hfi, rfl, hne_of, appearsAround_of_faceLength_lab hfi_len hfi_lab, fun _ h => h⟩
    | cons i₀ rest ih =>
      intro hnd hall
      rw [List.nodup_cons] at hnd
      obtain ⟨M, emb, f_out', f_in', pLists, gFaces, hMv, hMχ, hMN, hlab, ht0, hfout_eq,
        hfout_app, hfout_off, hfin_none, hfin_some, hg_info, hg_dist⟩ :=
        ih hnd.2 (fun i hi => hall i (List.mem_cons_of_mem _ hi))
      have hi₀_2 : groups[i₀].ports.card = 2 := hall i₀ (List.mem_cons_self ..)
      obtain ⟨_, _, hcliq_i₀⟩ := hgrp_ports groups[i₀] (List.getElem_mem i₀.2)
      obtain ⟨u, v, huv_ne, huv_eq⟩ := finset_card_two_iff hi₀_2
      have huv_adj : E_ext.Adj u v := hcliq_i₀ u (by rw [huv_eq]; simp) v (by rw [huv_eq]; simp) huv_ne
      obtain ⟨z_uv, hzu, hzv, hz_no, hz_ni⟩ := D.extEdge u v huv_adj
      have hz_not_fout : ¬ D.map.SameFace D.f_out z_uv := fun h => by
        obtain ⟨k, hk⟩ := exists_faceStep_sameEdge_of_sameFace D.isValid.1 h
        exact hz_no ⟨k.1, D.f_out_len ▸ k.2⟩ hk
      have hx_not_fout : ¬ M.SameFace f_out' (emb z_uv) := hfout_off z_uv hz_not_fout
      let x := emb z_uv
      let y := M.faceStep x
      have hx_u : M.lab x = some u := (hlab z_uv).trans hzu
      have hx_v : M.lab y = some v := by
        change M.lab (M.t1 (M.t0 x)) = some v
        rw [(hMv.2.1 _).1, ht0, hlab, hzv]
      have hxy : M.SameFaceOrbit x y := ⟨1, rfl⟩
      have hne_xy : x ≠ y := fun h => huv_ne (Option.some.inj (hx_u.symm.trans ((congrArg M.lab h).trans hx_v)))
      obtain ⟨hM'v, hM'χ, hM'N, hbigon_app, hneq_lr, _, _, _, _, hshrunk_app, hunt_bg⟩ :=
        M.addEdge_bigon_and_shrunk hMv hx_u hx_v huv_ne
      let M' := M.addEdge x y
      let emb' : Fin D.map.F ↪ Fin M'.F := emb.trans ⟨M.oldFlag, M.oldFlag_injective⟩
      let f_out'' : Fin M'.F := M.oldFlag f_out'
      let f_in'' : Option (Fin M'.F) := f_in'.map M.oldFlag
      have hnot_x_fout : ¬ M.SameFace x f_out' := fun h => hx_not_fout h.symm
      have hnot_x_fin : ∀ fi', f_in' = some fi' → ¬ M.SameFace x fi' := by
        intro fi' hfi'
        rcases Option.eq_none_or_eq_some C with hC | ⟨cList, hC⟩
        · rw [hfin_none hC] at hfi'; cases hfi'
        · obtain ⟨fi, fi₁, hfi, hfi₁, _, _, _, hfi₁_off⟩ := hfin_some cList hC
          have hEq : fi' = fi₁ := Option.some.inj (hfi'.symm.trans hfi₁)
          subst hEq
          obtain ⟨fi₂, hfi₂, _, _, _, _, hfi_len, _, _⟩ := D.f_in_some cList hC
          have hfiEq : fi = fi₂ := Option.some.inj (hfi.symm.trans hfi₂)
          subst hfiEq
          have hz_not_fin : ¬ D.map.SameFace fi z_uv := fun h => by
            obtain ⟨k, hk⟩ := exists_faceStep_sameEdge_of_sameFace D.isValid.1 h
            exact hz_ni cList fi hC hfi ⟨k.1, hfi_len ▸ k.2⟩ hk
          exact fun h => hfi₁_off z_uv hz_not_fin h.symm
      let updFace (f : Fin M.F) : Fin M'.F :=
        if M.SameFace x f then M.oldFlag y else M.oldFlag f
      have hupd_not_bigon : ∀ f : Fin M.F, ¬ M'.SameFace (M.oldFlag x) (updFace f) := fun f => by
        dsimp only [updFace]
        split_ifs with h
        · exact hneq_lr
        · exact (hunt_bg f h).1
      have hupd_not_unt : ∀ f g : Fin M.F, ¬ M.SameFace x g → ¬ M.SameFace f g →
          ¬ M'.SameFace (updFace f) (M.oldFlag g) := by
        intro f g hxg hfg
        dsimp only [updFace]
        split_ifs with hxf
        · exact (hunt_bg g hxg).2.1
        · intro hsf'
          exact hfg ((Map.addEdge_sameFace_untouched_iff hMv.1 hxy hne_xy hxf g).mp hsf')
      have hupd_dist : ∀ f₁ f₂ : Fin M.F, ¬ M.SameFace f₁ f₂ →
          ¬ M'.SameFace (updFace f₁) (updFace f₂) := by
        intro f₁ f₂ hne
        dsimp only [updFace]
        split_ifs with h1 h2 h2
        · exact (hne (h1.symm.trans h2)).elim
        · exact (hunt_bg f₂ h2).2.1
        · exact fun h => (hunt_bg f₁ h1).2.1 h.symm
        · exact fun h => hne ((Map.addEdge_sameFace_untouched_iff hMv.1 hxy hne_xy h1 f₂).mp h)
      have hupd_app : ∀ (f : Fin M.F) (ω' : List ℕ), M.AppearsAround f ω' →
          M'.AppearsAround (updFace f) ω' := by
        intro f ω' happ
        dsimp only [updFace]
        split_ifs with hxf
        · exact hshrunk_app ω' (NodeMap.appearsAround_of_sameFace hxf.symm happ)
        · exact (hunt_bg f hxf).2.2 ω' happ
      let pLists' : ∀ i, i ∈ triIdx ∨ i ∈ i₀ :: rest → List ℕ := fun i hi =>
        if h : i = i₀ then [u, v]
        else pLists i (by
          rcases hi with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ((List.mem_cons.mp h2).resolve_left h))
      let gFaces' : ∀ i, i ∈ triIdx ∨ i ∈ i₀ :: rest → Fin M'.F := fun i hi =>
        if h : i = i₀ then M.oldFlag x
        else updFace (gFaces i (by
          rcases hi with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ((List.mem_cons.mp h2).resolve_left h)))
      refine ⟨M', emb', f_out'', f_in'', pLists', gFaces',
        hM'v, hM'χ.trans hMχ, fun a => (hM'N a).trans (hMN a),
        fun z => by simp [emb', M', Map.oldFlag, (emb z).2, hlab z],
        fun z => by change M.extT0 (M.oldFlag (emb z)) = M.oldFlag (emb (D.map.t0 z)); rw [Map.extT0_old, ht0],
        by simp [f_out'', emb', hfout_eq],
        (hunt_bg f_out' hnot_x_fout).2.2 Ω hfout_app,
        fun z hz hsf => hfout_off z hz ((Map.addEdge_sameFace_untouched_iff hMv.1 hxy hne_xy hnot_x_fout (emb z)).mp hsf),
        fun hC => by simp [f_in'', hfin_none hC],
        fun cList hC => ?_, ?_, ?_⟩
      · obtain ⟨fi, fi', hfi, hfi', hfi'_eq, hne_of', hfi'_app, hfi'_off⟩ := hfin_some cList hC
        have hnx := hnot_x_fin fi' hfi'
        refine ⟨fi, M.oldFlag fi', hfi, by simp [f_in'', hfi'], by simp [emb', hfi'_eq],
          fun h => hne_of' ((Map.addEdge_sameFace_untouched_iff hMv.1 hxy hne_xy hnot_x_fout fi').mp h),
          (hunt_bg fi' hnx).2.2 cList hfi'_app,
          fun z hz hsf => hfi'_off z hz
            ((Map.addEdge_sameFace_untouched_iff hMv.1 hxy hne_xy hnx (emb z)).mp hsf)⟩
      · intro i hi
        dsimp only [pLists', gFaces']
        split_ifs with h
        · subst h
          refine ⟨by simp [huv_ne], by ext w; rw [huv_eq]; simp, hbigon_app, (hunt_bg f_out' hnot_x_fout).1, ?_⟩
          intro fi'' hfi''
          simp only [f_in'', Option.map_eq_some_iff] at hfi''
          obtain ⟨fi', hfi', rfl⟩ := hfi''
          exact (hunt_bg fi' (hnot_x_fin fi' hfi')).1
        · have hi_prev : i ∈ triIdx ∨ i ∈ rest := by
            rcases hi with h1 | h2
            · exact Or.inl h1
            · exact Or.inr ((List.mem_cons.mp h2).resolve_left h)
          obtain ⟨hnd_p, hfin_p, happ_p, hout_p, hin_p⟩ := hg_info i hi_prev
          refine ⟨hnd_p, hfin_p, hupd_app _ _ happ_p, hupd_not_unt _ _ hnot_x_fout hout_p, ?_⟩
          intro fi'' hfi''
          simp only [f_in'', Option.map_eq_some_iff] at hfi''
          obtain ⟨fi', hfi', rfl⟩ := hfi''
          exact hupd_not_unt _ _ (hnot_x_fin fi' hfi') (hin_p fi' hfi')
      · intro i hi j hj hij
        dsimp only [gFaces']
        split_ifs with h1 h2 h2
        · exact (hij (h1.trans h2.symm)).elim
        · exact hupd_not_bigon _
        · exact fun h => hupd_not_bigon _ h.symm
        · exact hupd_dist _ _ (hg_dist i _ j _ hij)
  have hp_nd : pairIdx.Nodup := (List.nodup_finRange _).filter _
  have hp_2 : ∀ i ∈ pairIdx, groups[i].ports.card = 2 := fun i hi => by simp [pairIdx] at hi; exact hi
  obtain ⟨M2, _, f_out2, f_in2, pLists2, gFaces2, hM2v, hM2χ, hM2N, _, _, _, hfout2_app, _,
    hfin2_none, hfin2_some, hg2_info, hg2_dist⟩ := hstage2 pairIdx hp_nd hp_2
  -- Stage 3: Induct over `smallIdx` (`card ≤ 1`), inserting monogons via `NodeMap.addLoop`.
  have hstage3 : ∀ (L : List (Fin groups.length)), L.Nodup →
      (∀ i ∈ L, groups[i].ports.card ≤ 1) →
      ∃ (M : NodeMap) (f_out' : Fin M.F) (f_in' : Option (Fin M.F))
        (pLists : ∀ i, i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ L → List ℕ)
        (gFaces : ∀ i, i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ L → Fin M.F),
        M.IsValid ∧ M.eulerChar = 2 ∧
        (∀ v, M.IsNode v ↔ v ∈ V_ext) ∧
        M.AppearsAround f_out' Ω ∧
        (C = none → f_in' = none) ∧
        (∀ cList, C = some cList → ∃ fi', f_in' = some fi' ∧ ¬ M.SameFace f_out' fi' ∧ M.AppearsAround fi' cList) ∧
        (∀ i (hi : i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ L),
          (pLists i hi).Nodup ∧ (pLists i hi).toFinset = groups[i].ports ∧
          M.AppearsAround (gFaces i hi) (pLists i hi) ∧
          ¬ M.SameFace (gFaces i hi) f_out' ∧
          (∀ fi', f_in' = some fi' → ¬ M.SameFace (gFaces i hi) fi')) ∧
        (∀ i (hi : i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ L) j (hj : j ∈ triIdx ∨ j ∈ pairIdx ∨ j ∈ L),
          i ≠ j → ¬ M.SameFace (gFaces i hi) (gFaces j hj)) := by
    intro L
    induction L with
    | nil =>
      intro _ _
      have hconv : ∀ i, i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ ([] : List (Fin groups.length)) → i ∈ triIdx ∨ i ∈ pairIdx :=
        fun _ hi => by rcases hi with h | h | h; exact Or.inl h; exact Or.inr h; exact (List.not_mem_nil h).elim
      refine ⟨M2, f_out2, f_in2, fun i hi => pLists2 i (hconv i hi), fun i hi => gFaces2 i (hconv i hi),
        hM2v, hM2χ, hM2N, hfout2_app, hfin2_none, fun cList hC => ?_,
        fun i hi => hg2_info i (hconv i hi),
        fun i hi j hj hij => hg2_dist i (hconv i hi) j (hconv j hj) hij⟩
      obtain ⟨_, fi2, _, hfi2, _, hne_of, happ_fi, _⟩ := hfin2_some cList hC
      exact ⟨fi2, hfi2, hne_of, happ_fi⟩
    | cons i₀ rest ih =>
      intro hnd hall
      rw [List.nodup_cons] at hnd
      obtain ⟨M, f_out', f_in', pLists, gFaces, hMv, hMχ, hMN, hfout_app, hfin_none, hfin_some,
        hg_info, hg_dist⟩ := ih hnd.2 (fun i hi => hall i (List.mem_cons_of_mem _ hi))
      have hi₀_le1 : groups[i₀].ports.card ≤ 1 := hall i₀ (List.mem_cons_self ..)
      obtain ⟨_, hsub_i₀, _⟩ := hgrp_ports groups[i₀] (List.getElem_mem i₀.2)
      have hcorner_ex : ∃ (w : Fin M.F) (pL0 : List ℕ),
          pL0.Nodup ∧ pL0.toFinset = groups[i₀].ports ∧
          (M.addLoop w).AppearsAround M.newFlag2 pL0 := by
        by_cases h0 : groups[i₀].ports.card = 0
        · refine ⟨f_out', [], List.nodup_nil, ?_, M.addLoop_monogon_appearsAround_nil f_out'⟩
          rw [Finset.card_eq_zero.mp h0]; rfl
        · have h1 : groups[i₀].ports.card = 1 := by omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
          obtain ⟨w, hw_lab⟩ := (hMN u).mpr (hsub_i₀ (by rw [hu_eq]; simp))
          refine ⟨w, [u], List.nodup_singleton u, ?_, M.addLoop_monogon_appearsAround_singleton w hw_lab⟩
          rw [hu_eq]; simp
      obtain ⟨w, pL0, hpL0_nd, hpL0_fin, hpL0_app⟩ := hcorner_ex
      let M' := M.addLoop w
      let pLists' : ∀ i, i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ i₀ :: rest → List ℕ := fun i hi =>
        if h : i = i₀ then pL0
        else pLists i (by
          rcases hi with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ((List.mem_cons.mp h3).resolve_left h)))
      let gFaces' : ∀ i, i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ i₀ :: rest → Fin M'.F := fun i hi =>
        if h : i = i₀ then M.newFlag2
        else M.oldFlag (gFaces i (by
          rcases hi with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ((List.mem_cons.mp h3).resolve_left h))))
      refine ⟨M', M.oldFlag f_out', f_in'.map M.oldFlag, pLists', gFaces',
        M.addLoop_isValid hMv w, (M.addLoop_eulerChar hMv w).trans hMχ,
        fun v => (M.addLoop_isNode_iff w v).trans (hMN v),
        M.addLoop_appearsAround_all hMv w f_out' hfout_app,
        fun hC => by simp [hfin_none hC], fun cList hC => ?_, ?_, ?_⟩
      · obtain ⟨fi', hfi', hne_of, happ_fi⟩ := hfin_some cList hC
        exact ⟨M.oldFlag fi', by simp [hfi'],
          fun h => hne_of ((Map.sameFace_addLoop_old_iff hMv.1 w).mp h),
          M.addLoop_appearsAround_all hMv w fi' happ_fi⟩
      · intro i hi
        dsimp only [pLists', gFaces']
        split_ifs with h
        · subst h
          refine ⟨hpL0_nd, hpL0_fin, hpL0_app, Map.addLoop_not_sameFace_new2_old hMv.1 w f_out', ?_⟩
          intro fi'' hfi''
          simp only [Option.map_eq_some_iff] at hfi''
          obtain ⟨fi', _, rfl⟩ := hfi''
          exact Map.addLoop_not_sameFace_new2_old hMv.1 w fi'
        · obtain ⟨hnd_p, hfin_p, happ_p, hout_p, hin_p⟩ := hg_info i _
          refine ⟨hnd_p, hfin_p, M.addLoop_appearsAround_all hMv w _ happ_p,
            fun hs => hout_p ((Map.sameFace_addLoop_old_iff hMv.1 w).mp hs), ?_⟩
          intro fi'' hfi''
          simp only [Option.map_eq_some_iff] at hfi''
          obtain ⟨fi', hfi', rfl⟩ := hfi''
          exact fun hs => hin_p fi' hfi' ((Map.sameFace_addLoop_old_iff hMv.1 w).mp hs)
      · intro i hi j hj hij
        dsimp only [gFaces']
        split_ifs with h1 h2 h2
        · exact (hij (h1.trans h2.symm)).elim
        · exact Map.addLoop_not_sameFace_new2_old hMv.1 w _
        · exact fun hs => Map.addLoop_not_sameFace_new2_old hMv.1 w _ hs.symm
        · exact fun hs => hg_dist i _ j _ hij ((Map.sameFace_addLoop_old_iff hMv.1 w).mp hs)
  have hs_nd : smallIdx.Nodup := (List.nodup_finRange _).filter _
  have hs_le1 : ∀ i ∈ smallIdx, groups[i].ports.card ≤ 1 := fun i hi => by simp [smallIdx] at hi; exact hi
  obtain ⟨M, f_out', f_in', pLists_all, gFaces_all, hMv, hMχ, hMN, hfout_app, hfin_none, hfin_some,
    hg_info, hg_dist⟩ := hstage3 smallIdx hs_nd hs_le1
  have hmem_all : ∀ i : Fin groups.length, i ∈ triIdx ∨ i ∈ pairIdx ∨ i ∈ smallIdx := fun i => by
    have hle := (hgrp_ports groups[i] (List.getElem_mem i.2)).1
    by_cases h3 : groups[i].ports.card = 3
    · left; simp only [triIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact h3
    · by_cases h2 : groups[i].ports.card = 2
      · right; left; simp only [pairIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact h2
      · right; right; simp only [smallIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; omega
  exact ⟨M, f_out', f_in', fun i => pLists_all i (hmem_all i), fun i => gFaces_all i (hmem_all i),
    hMv, hMχ, hMN, hfout_app, hfin_none, hfin_some, fun i => hg_info i (hmem_all i),
    fun i j hij => hg_dist i (hmem_all i) j (hmem_all j) hij⟩

public section

/-- **Claim 8.A (Rendition form):**
Given a valid society `S`, an `ExteriorDiskDrawing` of a 4-neighbour graph `H` off `S.sites`
(with `C = none` for an ordinary rendition, or `C = some cList` for a cylindrical rendition with
vortex boundary `cList`), and a valid decomposition of `S` into small `PieceGroup`s (each having
`≤ 3` terminals forming a clique of exterior edges, with distinct 3-terminal sets) plus an optional
vortex cell `(cVerts, cEdges)` when `C = some cList`, constructs a valid `Rendition` `R` of `S`
(`R.IsRendition S`) whose nodes are precisely `V_ext`, with one cell per group (and the vortex cell
as `R.center` when `C = some cList`). -/
theorem claim_8_A_rendition {S : Society} (_hS : S.IsValid)
    {H : SimpleGraph ℕ} {V_J : Finset ℕ} {V_ext : Finset ℕ} {E_ext : SimpleGraph ℕ}
    {C : Option (List ℕ)}
    (D : ExteriorDiskDrawing H V_J S.sites V_ext E_ext C)
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ V_J → Disjoint U S.sites.toFinset →
      4 ≤ (simpleNbrs H V_J U).card)
    (hV_n : ∀ v ∈ V_ext, v < S.graph.n)
    (groups : List PieceGroup)
    (hgrp_ports : ∀ g ∈ groups, g.ports.card ≤ 3 ∧ g.ports ⊆ V_ext ∧
      ∀ u ∈ g.ports, ∀ v ∈ g.ports, u ≠ v → E_ext.Adj u v)
    (hgrp_tri_nodup : ∀ i j : Fin groups.length, i ≠ j →
      groups[i].ports.card = 3 → groups[i].ports ≠ groups[j].ports)
    (hgrp_cell : ∀ g ∈ groups,
      (∀ v ∈ g.ports, v ∈ g.verts) ∧ (∀ v ∈ g.verts, v < S.graph.n) ∧
      (∀ j ∈ g.edges, ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∈ g.verts ∧ (S.graph.edge ⟨j, h⟩).2 ∈ g.verts) ∧
      (∀ v ∈ g.verts, v ∈ V_ext → v ∈ g.ports))
    (vortex : Option (List ℕ × List ℕ))
    (hvortex_none : C = none → vortex = none)
    (hvortex_some : ∀ cList, C = some cList → ∃ cV cE, vortex = some (cV, cE) ∧
      (∀ v ∈ cList, v ∈ cV) ∧ (∀ v ∈ cV, v < S.graph.n) ∧
      (∀ j ∈ cE, ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∈ cV ∧ (S.graph.edge ⟨j, h⟩).2 ∈ cV) ∧
      (∀ v ∈ cV, v ∈ V_ext → v ∈ cList))
    (hpart_edges : ∀ j < S.graph.m,
      (∃ i : Fin groups.length, j ∈ groups[i].edges ∧
        (∀ i' : Fin groups.length, j ∈ groups[i'].edges → i' = i) ∧
        (∀ cV cE, vortex = some (cV, cE) → j ∉ cE)) ∨
      (∃ cV cE, vortex = some (cV, cE) ∧ j ∈ cE ∧ ∀ i : Fin groups.length, j ∉ groups[i].edges))
    (hpart_verts : ∀ v < S.graph.n,
      v ∈ V_ext ∨ (∃ g ∈ groups, v ∈ g.verts) ∨
      (∃ cV cE, vortex = some (cV, cE) ∧ v ∈ cV))
    (hdisj_gg : ∀ i j : Fin groups.length, i ≠ j →
      ∀ v ∈ groups[i].verts, v ∈ groups[j].verts → v ∈ V_ext)
    (hdisj_gv : ∀ cV cE, vortex = some (cV, cE) →
      ∀ g ∈ groups, ∀ v ∈ g.verts, v ∈ cV → v ∈ V_ext) :
    ∃ R : Rendition,
      R.IsRendition S ∧
      (∀ v, R.map.IsNode v ↔ v ∈ V_ext) ∧
      R.cells.length = groups.length + (if C.isSome then 1 else 0) ∧
      (∀ i : Fin groups.length,
        ∃ h : i.1 < R.cells.length,
        let c := R.cells[i.1]'h
        c.ports.toFinset = groups[i].ports ∧ c.ports.length = groups[i].ports.card ∧
        c.verts = groups[i].verts ∧ c.edges = groups[i].edges) ∧
      (C = none → ∀ c ∈ R.cells, c.ports.length ≤ 3) ∧
      (∀ cList, C = some cList → ∃ cV cE, vortex = some (cV, cE) ∧
        R.center = groups.length ∧ R.IsCylindrical ∧
        ∃ h : groups.length < R.cells.length,
          R.cells[groups.length].ports = cList ∧
          R.cells[groups.length].verts = cV ∧
          R.cells[groups.length].edges = cE) := by
  classical
  obtain ⟨M, f_out', f_in', pLists, gFaces, hMv, hMχ, hMN, hfout_app, hfin_none, hfin_some,
    hg_info, hg_dist⟩ := allocate_piece_faces D h4 groups hgrp_ports hgrp_tri_nodup
  let gCells : List Cell := (List.finRange groups.length).map fun i =>
    ⟨pLists i, groups[i].verts, groups[i].edges, (gFaces i).1⟩
  have hgCells_len : gCells.length = groups.length := by simp [gCells]
  have hgCells_get : ∀ i : Fin groups.length,
      gCells[i.1]'(by rw [hgCells_len]; exact i.2) =
        ⟨pLists i, groups[i].verts, groups[i].edges, (gFaces i).1⟩ := fun i => by
    simp [gCells]
  rcases Option.eq_none_or_eq_some C with hC | ⟨cList, hC⟩
  · have hvx : vortex = none := hvortex_none hC
    let R : Rendition := ⟨M, f_out'.1, gCells, 0⟩
    refine ⟨R, ?_, hMN, by simp [R, hgCells_len, hC], ?_, ?_, fun _ hCs => by rw [hC] at hCs; cases hCs⟩
    · refine ⟨hMv, hMχ, fun v hv => hV_n v ((hMN v).mp hv), ⟨f_out'.2, hfout_app⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        simp only [R, gCells, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨i, rfl⟩
        obtain ⟨hnd, hfin, happ, _, _⟩ := hg_info i
        obtain ⟨hpv, hvn, _, _⟩ := hgrp_cell groups[i] (List.getElem_mem i.2)
        exact ⟨hnd, fun v hv => hpv v (hfin ▸ List.mem_toFinset.mpr hv), hvn, (gFaces i).2, happ⟩
      · intro c hc hc_lt ho_lt
        simp only [R, gCells, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨i, rfl⟩
        exact (hg_info i).2.2.2.1
      · intro i j hij hi_lt hj_lt
        have hi' : i.1 < groups.length := by simpa [R, hgCells_len] using i.2
        have hj' : j.1 < groups.length := by simpa [R, hgCells_len] using j.2
        have hci := hgCells_get ⟨i.1, hi'⟩
        have hcj := hgCells_get ⟨j.1, hj'⟩
        have hne : (⟨i.1, hi'⟩ : Fin groups.length) ≠ ⟨j.1, hj'⟩ :=
          fun h => hij (Fin.ext (congrArg (Fin.val : Fin groups.length → ℕ) h))
        have h1 : (⟨R.cells[i].face, hi_lt⟩ : Fin M.F) = gFaces ⟨i.1, hi'⟩ := by
          apply Fin.ext; simp only [Fin.getElem_fin]; dsimp only [R]; rw [hci]
        have h2 : (⟨R.cells[j].face, hj_lt⟩ : Fin M.F) = gFaces ⟨j.1, hj'⟩ := by
          apply Fin.ext; simp only [Fin.getElem_fin]; dsimp only [R]; rw [hcj]
        rw [h1, h2]; exact hg_dist ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne
      · intro c hc j hj
        simp only [R, gCells, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨i, rfl⟩
        exact (hgrp_cell groups[i] (List.getElem_mem i.2)).2.2.1 j hj
      · intro j hj
        rcases hpart_edges j hj with ⟨i, hi_mem, hi_uniq, _⟩ | ⟨_, _, hvx', _, _⟩
        · refine ⟨⟨i.1, by simp [R, hgCells_len]⟩, ?_, ?_⟩
          · simp only [Fin.getElem_fin]; dsimp only [R]; rw [hgCells_get i]; exact hi_mem
          · intro i' hi'
            have hi'_lt : i'.1 < groups.length := by simpa [R, hgCells_len] using i'.2
            simp only [Fin.getElem_fin] at hi'; dsimp only [R] at hi'; rw [hgCells_get ⟨i'.1, hi'_lt⟩] at hi'
            exact Fin.ext (congrArg (Fin.val : Fin groups.length → ℕ) (hi_uniq ⟨i'.1, hi'_lt⟩ hi'))
        · rw [hvx] at hvx'; cases hvx'
      · intro v hv
        rcases hpart_verts v hv with h1 | ⟨g, hg, hvg⟩ | ⟨_, _, hvx', _⟩
        · exact Or.inl ((hMN v).mpr h1)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
          exact Or.inr ⟨⟨pLists ⟨i, hi⟩, groups[i].verts, groups[i].edges, (gFaces ⟨i, hi⟩).1⟩,
            List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩, hvg⟩
        · rw [hvx] at hvx'; cases hvx'
      · intro c hc v hv hnode
        simp only [R, gCells, List.mem_map, List.mem_finRange, true_and] at hc
        rcases hc with ⟨i, rfl⟩
        have hfin := (hg_info i).2.1
        have hvP := (hgrp_cell groups[i] (List.getElem_mem i.2)).2.2.2 v hv ((hMN v).mp hnode)
        exact List.mem_toFinset.mp (hfin.symm ▸ hvP)
      · intro i j hij v hvi hvj
        have hi' : i.1 < groups.length := by simpa [R, hgCells_len] using i.2
        have hj' : j.1 < groups.length := by simpa [R, hgCells_len] using j.2
        simp only [Fin.getElem_fin] at hvi hvj
        dsimp only [R] at hvi hvj
        rw [hgCells_get ⟨i.1, hi'⟩] at hvi
        rw [hgCells_get ⟨j.1, hj'⟩] at hvj
        exact (hMN v).mpr (hdisj_gg ⟨i.1, hi'⟩ ⟨j.1, hj'⟩
          (fun h => hij (Fin.ext (congrArg (Fin.val : Fin groups.length → ℕ) h))) v hvi hvj)
    · intro i
      refine ⟨by simp [R, hgCells_len], ?_⟩
      dsimp only [R]; rw [hgCells_get i]
      obtain ⟨hnd, hfin, _, _, _⟩ := hg_info i
      refine ⟨hfin, ?_, rfl, rfl⟩
      rw [← List.toFinset_card_of_nodup hnd, hfin]
    · intro _ c hc
      simp only [R, gCells, List.mem_map, List.mem_finRange, true_and] at hc
      rcases hc with ⟨i, rfl⟩
      obtain ⟨hnd, hfin, _, _, _⟩ := hg_info i
      rw [← List.toFinset_card_of_nodup hnd, hfin]
      exact (hgrp_ports groups[i] (List.getElem_mem i.2)).1
  · obtain ⟨cV, cE, hvx, hc_pv, hc_vn, hc_edges, hc_node⟩ := hvortex_some cList hC
    obtain ⟨fi', hfi', hne_of', happ_fi'⟩ := hfin_some cList hC
    obtain ⟨_, _, _, hc_nd, _, _, _, _, _⟩ := D.f_in_some cList hC
    let vCell : Cell := ⟨cList, cV, cE, fi'.1⟩
    let R : Rendition := ⟨M, f_out'.1, gCells ++ [vCell], groups.length⟩
    have hRlen : R.cells.length = groups.length + 1 := by simp [R, hgCells_len]
    have hRget_lt : ∀ i : Fin groups.length,
        R.cells[i.1]'(by rw [hRlen]; omega) =
          ⟨pLists i, groups[i].verts, groups[i].edges, (gFaces i).1⟩ := fun i => by
      dsimp only [R]
      rw [List.getElem_append_left (by rw [hgCells_len]; exact i.2)]
      exact hgCells_get i
    have hRget_end : R.cells[groups.length]'(by rw [hRlen]; omega) = vCell := by
      dsimp only [R]
      rw [List.getElem_append_right (by rw [hgCells_len])]
      simp [hgCells_len]
    refine ⟨R, ?_, hMN, by simp [hRlen, hC], ?_, (fun hCn => by rw [hC] at hCn; cases hCn), fun cL' hC' => ?_⟩
    · refine ⟨hMv, hMχ, fun v hv => hV_n v ((hMN v).mp hv), ⟨f_out'.2, hfout_app⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc
        simp only [R, List.mem_append, List.mem_singleton] at hc
        rcases hc with hg | rfl
        · simp only [gCells, List.mem_map, List.mem_finRange, true_and] at hg
          rcases hg with ⟨i, rfl⟩
          obtain ⟨hnd, hfin, happ, _, _⟩ := hg_info i
          obtain ⟨hpv, hvn, _, _⟩ := hgrp_cell groups[i] (List.getElem_mem i.2)
          exact ⟨hnd, fun v hv => hpv v (hfin ▸ List.mem_toFinset.mpr hv), hvn, (gFaces i).2, happ⟩
        · exact ⟨hc_nd, hc_pv, hc_vn, fi'.2, happ_fi'⟩
      · intro c hc hc_lt ho_lt
        simp only [R, List.mem_append, List.mem_singleton] at hc
        rcases hc with hg | rfl
        · simp only [gCells, List.mem_map, List.mem_finRange, true_and] at hg
          rcases hg with ⟨i, rfl⟩
          exact (hg_info i).2.2.2.1
        · exact fun h => hne_of' h.symm
      · intro i j hij hi_lt hj_lt
        by_cases hi : i.1 < groups.length <;> by_cases hj : j.1 < groups.length
        · have h1 : (⟨R.cells[i].face, hi_lt⟩ : Fin M.F) = gFaces ⟨i.1, hi⟩ := by
            apply Fin.ext; simp only [Fin.getElem_fin]; rw [hRget_lt ⟨i.1, hi⟩]
          have h2 : (⟨R.cells[j].face, hj_lt⟩ : Fin M.F) = gFaces ⟨j.1, hj⟩ := by
            apply Fin.ext; simp only [Fin.getElem_fin]; rw [hRget_lt ⟨j.1, hj⟩]
          rw [h1, h2]; exact hg_dist ⟨i.1, hi⟩ ⟨j.1, hj⟩
            (fun h => hij (Fin.ext (congrArg (Fin.val : Fin groups.length → ℕ) h)))
        · have hj_eq : j.1 = groups.length := by have h := j.2; omega
          have h1 : (⟨R.cells[i].face, hi_lt⟩ : Fin M.F) = gFaces ⟨i.1, hi⟩ := by
            apply Fin.ext; simp only [Fin.getElem_fin]; rw [hRget_lt ⟨i.1, hi⟩]
          have h2 : (⟨R.cells[j].face, hj_lt⟩ : Fin M.F) = fi' := by
            apply Fin.ext; simp only [Fin.getElem_fin, hj_eq]; rw [hRget_end]
          rw [h1, h2]; exact (hg_info ⟨i.1, hi⟩).2.2.2.2 fi' hfi'
        · have hi_eq : i.1 = groups.length := by have h := i.2; omega
          have h1 : (⟨R.cells[i].face, hi_lt⟩ : Fin M.F) = fi' := by
            apply Fin.ext; simp only [Fin.getElem_fin, hi_eq]; rw [hRget_end]
          have h2 : (⟨R.cells[j].face, hj_lt⟩ : Fin M.F) = gFaces ⟨j.1, hj⟩ := by
            apply Fin.ext; simp only [Fin.getElem_fin]; rw [hRget_lt ⟨j.1, hj⟩]
          rw [h1, h2]; exact fun h => (hg_info ⟨j.1, hj⟩).2.2.2.2 fi' hfi' h.symm
        · have hi_eq : i.1 = groups.length := by have h := i.2; omega
          have hj_eq : j.1 = groups.length := by have h := j.2; omega
          exact (hij (Fin.ext (hi_eq.trans hj_eq.symm))).elim
      · intro c hc j hj
        simp only [R, List.mem_append, List.mem_singleton] at hc
        rcases hc with hg | rfl
        · simp only [gCells, List.mem_map, List.mem_finRange, true_and] at hg
          rcases hg with ⟨i, rfl⟩
          exact (hgrp_cell groups[i] (List.getElem_mem i.2)).2.2.1 j hj
        · exact hc_edges j hj
      · intro j hj
        rcases hpart_edges j hj with ⟨i, hi_mem, hi_uniq, hnot_cE⟩ | ⟨cV', cE', hvx', hj_cE, hnot_g⟩
        · refine ⟨⟨i.1, by rw [hRlen]; omega⟩, ?_, ?_⟩
          · simp only [Fin.getElem_fin]; rw [hRget_lt i]; exact hi_mem
          · intro i' hi'
            by_cases hlt : i'.1 < groups.length
            · simp only [Fin.getElem_fin] at hi'; rw [hRget_lt ⟨i'.1, hlt⟩] at hi'
              exact Fin.ext (congrArg (Fin.val : Fin groups.length → ℕ) (hi_uniq ⟨i'.1, hlt⟩ hi'))
            · have heq : i'.1 = groups.length := by have h := i'.2; omega
              simp only [Fin.getElem_fin, heq] at hi'; rw [hRget_end] at hi'
              exact absurd hi' (hnot_cE cV cE hvx)
        · have hpair := Option.some.inj (hvx'.symm.trans hvx)
          have hcE_eq : cE' = cE := congrArg Prod.snd hpair
          subst hcE_eq
          refine ⟨⟨groups.length, by rw [hRlen]; omega⟩, ?_, ?_⟩
          · simp only [Fin.getElem_fin]; rw [hRget_end]; exact hj_cE
          · intro i' hi'
            by_cases hlt : i'.1 < groups.length
            · simp only [Fin.getElem_fin] at hi'; rw [hRget_lt ⟨i'.1, hlt⟩] at hi'
              exact absurd hi' (hnot_g ⟨i'.1, hlt⟩)
            · have heq : i'.1 = groups.length := by have h := i'.2; omega
              exact Fin.ext heq
      · intro v hv
        rcases hpart_verts v hv with h1 | ⟨g, hg, hvg⟩ | ⟨cV', cE', hvx', hv_cV⟩
        · exact Or.inl ((hMN v).mpr h1)
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
          exact Or.inr ⟨⟨pLists ⟨i, hi⟩, groups[i].verts, groups[i].edges, (gFaces ⟨i, hi⟩).1⟩,
            List.mem_append_left _ (List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩), hvg⟩
        · have hcV_eq : cV' = cV := congrArg Prod.fst (Option.some.inj (hvx'.symm.trans hvx))
          exact Or.inr ⟨vCell, List.mem_append_right _ (List.mem_singleton_self _),
            by dsimp only [vCell]; rw [← hcV_eq]; exact hv_cV⟩
      · intro c hc v hv hnode
        simp only [R, List.mem_append, List.mem_singleton] at hc
        rcases hc with hg | rfl
        · simp only [gCells, List.mem_map, List.mem_finRange, true_and] at hg
          rcases hg with ⟨i, rfl⟩
          have hfin := (hg_info i).2.1
          have hvP := (hgrp_cell groups[i] (List.getElem_mem i.2)).2.2.2 v hv ((hMN v).mp hnode)
          exact List.mem_toFinset.mp (hfin.symm ▸ hvP)
        · exact hc_node v hv ((hMN v).mp hnode)
      · intro i j hij v hvi hvj
        by_cases hi : i.1 < groups.length <;> by_cases hj : j.1 < groups.length
        · simp only [Fin.getElem_fin] at hvi hvj
          rw [hRget_lt ⟨i.1, hi⟩] at hvi; rw [hRget_lt ⟨j.1, hj⟩] at hvj
          exact (hMN v).mpr (hdisj_gg ⟨i.1, hi⟩ ⟨j.1, hj⟩
            (fun h => hij (Fin.ext (congrArg (Fin.val : Fin groups.length → ℕ) h))) v hvi hvj)
        · have hj_eq : j.1 = groups.length := by have h := j.2; omega
          simp only [Fin.getElem_fin, hj_eq] at hvi hvj
          rw [hRget_lt ⟨i.1, hi⟩] at hvi; rw [hRget_end] at hvj
          exact (hMN v).mpr (hdisj_gv cV cE hvx groups[i.1] (List.getElem_mem hi) v hvi hvj)
        · have hi_eq : i.1 = groups.length := by have h := i.2; omega
          simp only [Fin.getElem_fin, hi_eq] at hvi hvj
          rw [hRget_end] at hvi; rw [hRget_lt ⟨j.1, hj⟩] at hvj
          exact (hMN v).mpr (hdisj_gv cV cE hvx groups[j.1] (List.getElem_mem hj) v hvj hvi)
        · have hi_eq : i.1 = groups.length := by have h := i.2; omega
          have hj_eq : j.1 = groups.length := by have h := j.2; omega
          exact (hij (Fin.ext (hi_eq.trans hj_eq.symm))).elim
    · intro i
      refine ⟨by rw [hRlen]; omega, ?_⟩
      rw [hRget_lt i]
      obtain ⟨hnd, hfin, _, _, _⟩ := hg_info i
      refine ⟨hfin, ?_, rfl, rfl⟩
      rw [← List.toFinset_card_of_nodup hnd, hfin]
    · have hcEq : cL' = cList := Option.some.inj (hC'.symm.trans hC)
      subst hcEq
      refine ⟨cV, cE, hvx, rfl, ⟨by change groups.length < R.cells.length; rw [hRlen]; omega, fun i hi => ?_⟩, by rw [hRlen]; omega, ?_, ?_, ?_⟩
      · have hlt : i.1 < groups.length := by have h := i.2; change i.1 ≠ groups.length at hi; omega
        simp only [Fin.getElem_fin]; rw [hRget_lt ⟨i.1, hlt⟩]
        obtain ⟨hnd, hfin, _, _, _⟩ := hg_info ⟨i.1, hlt⟩
        rw [← List.toFinset_card_of_nodup hnd, hfin]
        exact (hgrp_ports groups[i.1] (List.getElem_mem hlt)).1
      · rw [hRget_end]
      · rw [hRget_end]
      · rw [hRget_end]

end

/-! ## Converting a disk embedding of a 4-neighbour torso into an `ExteriorDiskDrawing` -/

public section

/-- Given a simple graph `T : SimpleGraph ℕ` on a finite vertex set `B : Finset ℕ` (`Ω ⊆ B`,
`4 ≤ Ω.length`, `Ω.Nodup`), where every nonempty `U ⊆ B \ Ω` has at least four neighbours in `T`
(in particular every vertex of `B` reaches `Ω` in `T`), and a sphere `NodeMap` embedding of
`(B, T, Ω)` in a disk, builds a clean `ExteriorDiskDrawing T B Ω B T none` via
`NodeMap.addRimCycle` and `NodeMap.peelToConnectedSubgraph`. -/
theorem embedInDisk_to_exteriorDiskDrawing {T : SimpleGraph ℕ} {B : Finset ℕ} {Ω : List ℕ}
    (h4 : ∀ U : Finset ℕ, U.Nonempty → U ⊆ B → Disjoint U Ω.toFinset →
      4 ≤ (simpleNbrs T B U).card)
    (hΩ_len : 4 ≤ Ω.length) (hΩ_nd : Ω.Nodup) (hΩ_sub : ∀ v ∈ Ω, v ∈ B)
    (hT_sub : ∀ u v, T.Adj u v → u ∈ B ∧ v ∈ B)
    {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {f₀ : Fin M.F} (happ : M.AppearsAround f₀ Ω)
    (h_emb : ∃ (φ : ∀ v ∈ B, Fin M.F)
        (ψ : ∀ (e : Sym2 ℕ), (∃ u v, e = s(u, v) ∧ T.Adj u v) → Fin M.F),
        (∀ v (hv : v ∈ B), M.lab (φ v hv) = some v) ∧
        (∀ e₁ h₁ e₂ h₂, M.SameEdge (ψ e₁ h₁) (ψ e₂ h₂) → e₁ = e₂) ∧
        (∀ u v (huv : T.Adj u v),
          let z := ψ s(u, v) ⟨u, v, rfl, huv⟩
          (M.lab z = some u ∧ M.lab (M.t0 z) = some v) ∨
          (M.lab z = some v ∧ M.lab (M.t0 z) = some u))) :
    Nonempty (ExteriorDiskDrawing T B Ω B T none) := by
  classical
  obtain ⟨φ, ψ, hφ_lab, _, hψ_ends⟩ := h_emb
  obtain ⟨M1, emb1, f', hM1v, hM1χ, _, hlab1, ht0_1, _, _, _, _,
    hf'_len, hf'_app, _, hf'_new, _⟩ := M.addRimCycle hM hΩ_len hΩ_nd happ
  have hrot_ex : ∃ f_rot : Fin M1.F,
      M1.SameFace f' f_rot ∧ M1.faceLength f_rot = Ω.length ∧
      (∀ i : Fin Ω.length, M1.lab (M1.faceStep^[i.1] f_rot) = some Ω[i]) ∧
      (∀ i : Fin Ω.length, ∀ z : Fin M.F, ¬ M1.SameEdge (M1.faceStep^[i.1] f_rot) (emb1 z)) := by
    obtain ⟨r, hsf_r, pos, hsm, hlt_pos, hlab_pos⟩ := hf'_app
    have hfl_r : M1.faceLength r = Ω.length := (hM1v.1.faceLength_eq_of_sameFace hsf_r).trans hf'_len
    have hpos_eq : ∀ i : Fin Ω.length, pos i = i.1 := by
      have hge : ∀ i : Fin Ω.length, i.1 ≤ pos i := by
        intro ⟨i, hi⟩
        induction i with
        | zero => exact Nat.zero_le _
        | succ k ihk =>
          have h1 : k ≤ pos ⟨k, by omega⟩ := ihk (by omega)
          have h2 : pos ⟨k, by omega⟩ < pos ⟨k + 1, hi⟩ := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          dsimp only; omega
      have hle : ∀ d : ℕ, ∀ i : Fin Ω.length, Ω.length - 1 - i.1 = d → pos i ≤ i.1 := by
        intro d; induction d with
        | zero => intro i hd; have := hlt_pos i; rw [hfl_r] at this; omega
        | succ d ihd =>
          intro i hd
          have hi1 : i.1 + 1 < Ω.length := by omega
          have h1 : pos ⟨i.1 + 1, hi1⟩ ≤ i.1 + 1 := ihd ⟨i.1 + 1, hi1⟩ (by dsimp only; omega)
          have h2 : pos i < pos ⟨i.1 + 1, hi1⟩ := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
          omega
      intro i; exact le_antisymm (hle (Ω.length - 1 - i.1) i rfl) (hge i)
    refine ⟨r, hsf_r, hfl_r, fun i => (congrArg (fun k => M1.lab (M1.faceStep^[k] r)) (hpos_eq i).symm).trans (hlab_pos i), fun i z hse => ?_⟩
    have hsf_ri : M1.SameFace f' (M1.faceStep^[i.1] r) := hsf_r.trans (M1.sameFace_faceStep_iterate r i.1)
    obtain ⟨k, hk⟩ := exists_faceStep_sameEdge_of_sameFace hM1v.1 hsf_ri
    exact hf'_new ⟨k.1, hf'_len ▸ k.2⟩ z (hk.symm.trans hse)
  obtain ⟨f_rot, _, hfrot_len, hfrot_lab, hfrot_new⟩ := hrot_ex
  let keep : Fin M1.F → Prop := fun z =>
    (∃ i : Fin Ω.length, M1.SameEdge z (M1.faceStep^[i.1] f_rot)) ∨
    (∃ e h, M1.SameEdge z (emb1 (ψ e h)))
  have hkeep_se : ∀ a b, M1.SameEdge a b → (keep a ↔ keep b) := fun a b hab => by
    constructor
    · rintro (⟨i, hi⟩ | ⟨e, he, hse⟩)
      · exact Or.inl ⟨i, hab.symm.trans hi⟩
      · exact Or.inr ⟨e, he, hab.symm.trans hse⟩
    · rintro (⟨i, hi⟩ | ⟨e, he, hse⟩)
      · exact Or.inl ⟨i, hab.trans hi⟩
      · exact Or.inr ⟨e, he, hab.trans hse⟩
  have hkeep_ne : ∃ z, keep z := ⟨f_rot, Or.inl ⟨⟨0, by omega⟩, M1.sameEdge_refl _⟩⟩
  have hfrot_all_keep : ∀ w : Fin M1.F, M1.SameFace f_rot w → keep w := fun w hw => by
    obtain ⟨k, hk⟩ := exists_faceStep_sameEdge_of_sameFace hM1v.1 hw
    exact Or.inl ⟨⟨k.1, hfrot_len ▸ k.2⟩, hk⟩
  have hkeep_lab_B : ∀ a : Fin M1.F, keep a → ∃ v ∈ B, M1.lab a = some v := by
    intro a ha
    rcases ha with ⟨i, hi⟩ | ⟨e, ⟨u, v, rfl, huv⟩, hse⟩
    · have hli := hfrot_lab i
      have hli0 : M1.lab (M1.t0 (M1.faceStep^[i.1] f_rot)) = some (Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
        have h1 : M1.lab (M1.faceStep (M1.faceStep^[i.1] f_rot)) =
            some (Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega))) := by
          rw [← Function.iterate_succ_apply' M1.faceStep, faceStep_iterate_mod', hfrot_len]
          exact hfrot_lab ⟨(i.1 + 1) % Ω.length, Nat.mod_lt _ (by omega)⟩
        exact ((hM1v.2.1 _).1).symm.trans h1
      rcases (M1.sameEdge_iff hM1v.1).mp hi.symm with rfl | rfl | rfl | rfl
      · exact ⟨Ω[i], hΩ_sub _ (List.getElem_mem i.2), hli⟩
      · exact ⟨Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega)), hΩ_sub _ (List.getElem_mem _), hli0⟩
      · exact ⟨Ω[i], hΩ_sub _ (List.getElem_mem i.2), (hM1v.2.1 _).2.trans hli⟩
      · exact ⟨Ω[(i.1 + 1) % Ω.length]'(Nat.mod_lt _ (by omega)), hΩ_sub _ (List.getElem_mem _),
          by rw [hM1v.1.t0_t2, (hM1v.2.1 _).2]; exact hli0⟩
    · have h12 : (M1.lab (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩)) = some u ∧
          M1.lab (M1.t0 (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩))) = some v) ∨
        (M1.lab (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩)) = some v ∧
          M1.lab (M1.t0 (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩))) = some u) := by
        rcases hψ_ends u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hlab1 _).trans h1, by rw [ht0_1, hlab1, h2]⟩
        · exact Or.inr ⟨(hlab1 _).trans h1, by rw [ht0_1, hlab1, h2]⟩
      rcases (M1.sameEdge_iff hM1v.1).mp hse.symm with rfl | rfl | rfl | rfl
      · rcases h12 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨u, (hT_sub u v huv).1, h1⟩
        · exact ⟨v, (hT_sub u v huv).2, h1⟩
      · rcases h12 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨v, (hT_sub u v huv).2, h2⟩
        · exact ⟨u, (hT_sub u v huv).1, h2⟩
      · rcases h12 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨u, (hT_sub u v huv).1, (hM1v.2.1 _).2.trans h1⟩
        · exact ⟨v, (hT_sub u v huv).2, (hM1v.2.1 _).2.trans h1⟩
      · rcases h12 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ⟨v, (hT_sub u v huv).2, by rw [hM1v.1.t0_t2, (hM1v.2.1 _).2]; exact h2⟩
        · exact ⟨u, (hT_sub u v huv).1, by rw [hM1v.1.t0_t2, (hM1v.2.1 _).2]; exact h2⟩
  have hkeep_conn_to_frot : ∀ a : Fin M1.F, keep a →
      ∃ w : M1.toMap.graph.Walk (Quot.mk M1.vStep a) (Quot.mk M1.vStep f_rot),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M1.F, keep z ∧
          ((Quot.mk M1.vStep z = u ∧ Quot.mk M1.vStep (M1.t0 z) = v) ∨
           (Quot.mk M1.vStep z = v ∧ Quot.mk M1.vStep (M1.t0 z) = u)) := by
    have hrim_walk : ∀ (k : ℕ) (hk : k < Ω.length),
        ∃ w : M1.toMap.graph.Walk (Quot.mk M1.vStep (M1.faceStep^[k] f_rot)) (Quot.mk M1.vStep f_rot),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M1.F, keep z ∧
            ((Quot.mk M1.vStep z = u ∧ Quot.mk M1.vStep (M1.t0 z) = v) ∨
             (Quot.mk M1.vStep z = v ∧ Quot.mk M1.vStep (M1.t0 z) = u)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨SimpleGraph.Walk.nil, fun _ _ h => by simp at h⟩
      | succ k ihk =>
        intro hk
        obtain ⟨w_prev, hw_prev⟩ := ihk (by omega)
        let e_k := M1.faceStep^[k] f_rot
        have he_k_keep : keep e_k := Or.inl ⟨⟨k, by omega⟩, M1.sameEdge_refl _⟩
        have ht0_eq : Quot.mk M1.vStep (M1.t0 e_k) = Quot.mk M1.vStep (M1.faceStep^[k + 1] f_rot) := by
          rw [Function.iterate_succ_apply']; exact M1.sameVertex_t1 (M1.t0 e_k)
        have hne : Quot.mk M1.vStep (M1.faceStep^[k + 1] f_rot) ≠ Quot.mk M1.vStep e_k := fun h => by
          have hl := (hfrot_lab ⟨k + 1, hk⟩).symm.trans ((hM1v.lab_eq_of_sameVertex h).trans (hfrot_lab ⟨k, by omega⟩))
          have hEq := (List.Nodup.getElem_inj_iff hΩ_nd).mp (Option.some.inj hl)
          simp only at hEq; omega
        have hadj : M1.toMap.graph.Adj (Quot.mk M1.vStep (M1.faceStep^[k + 1] f_rot)) (Quot.mk M1.vStep e_k) :=
          ⟨hne, e_k, Or.inr ⟨rfl, ht0_eq⟩⟩
        refine ⟨SimpleGraph.Walk.cons hadj w_prev, fun u v huv => ?_⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
        rcases huv with heq | htail
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨e_k, he_k_keep, Or.inr ⟨rfl, ht0_eq⟩⟩
          · exact ⟨e_k, he_k_keep, Or.inl ⟨rfl, ht0_eq⟩⟩
        · exact hw_prev u v htail
    have hliftT : ∀ {a b : ℕ} (q : T.Walk a b) (fa fb : Fin M1.F),
        M1.lab fa = some a → M1.lab fb = some b →
        ∃ p : M1.toMap.graph.Walk (Quot.mk M1.vStep fa) (Quot.mk M1.vStep fb),
          ∀ u v', s(u, v') ∈ p.edges → ∃ z : Fin M1.F, keep z ∧
            ((Quot.mk M1.vStep z = u ∧ Quot.mk M1.vStep (M1.t0 z) = v') ∨
             (Quot.mk M1.vStep z = v' ∧ Quot.mk M1.vStep (M1.t0 z) = u)) := by
      intro a b q
      induction q with
      | nil =>
        intro fa fb hfa hfb
        rw [hM1v.2.2 fa fb _ hfa hfb]
        exact ⟨SimpleGraph.Walk.nil, fun _ _ h => by simp at h⟩
      | @cons x y c hxy rest ihq =>
        intro fx fc hfx hfc
        let z0 := emb1 (ψ s(x, y) ⟨x, y, rfl, hxy⟩)
        have hz0_keep : keep z0 := Or.inr ⟨s(x, y), ⟨x, y, rfl, hxy⟩, M1.sameEdge_refl _⟩
        have hz0_ends : (M1.lab z0 = some x ∧ M1.lab (M1.t0 z0) = some y) ∨
            (M1.lab z0 = some y ∧ M1.lab (M1.t0 z0) = some x) := by
          rcases hψ_ends x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨(hlab1 _).trans h1, by rw [ht0_1, hlab1, h2]⟩
          · right; exact ⟨(hlab1 _).trans h1, by rw [ht0_1, hlab1, h2]⟩
        have hyB : y ∈ B := (hT_sub x y hxy).2
        let fy := emb1 (φ y hyB)
        have hfy : M1.lab fy = some y := (hlab1 _).trans (hφ_lab y hyB)
        obtain ⟨p_rest, hp_rest⟩ := ihq fy fc hfy hfc
        have hne_xy : Quot.mk M1.vStep fx ≠ Quot.mk M1.vStep fy := fun h =>
          hxy.ne (Option.some.inj (hfx.symm.trans ((hM1v.lab_eq_of_sameVertex h).trans hfy)))
        have hz0_v : (Quot.mk M1.vStep z0 = Quot.mk M1.vStep fx ∧ Quot.mk M1.vStep (M1.t0 z0) = Quot.mk M1.vStep fy) ∨
            (Quot.mk M1.vStep z0 = Quot.mk M1.vStep fy ∧ Quot.mk M1.vStep (M1.t0 z0) = Quot.mk M1.vStep fx) := by
          rcases hz0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hM1v.2.2 _ _ _ h1 hfx, hM1v.2.2 _ _ _ h2 hfy⟩
          · exact Or.inr ⟨hM1v.2.2 _ _ _ h1 hfy, hM1v.2.2 _ _ _ h2 hfx⟩
        have hadj : M1.toMap.graph.Adj (Quot.mk M1.vStep fx) (Quot.mk M1.vStep fy) :=
          ⟨hne_xy, z0, hz0_v⟩
        refine ⟨SimpleGraph.Walk.cons hadj p_rest, fun u v' huv => ?_⟩
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
        rcases huv with heq | htail
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨z0, hz0_keep, hz0_v⟩
          · exact ⟨z0, hz0_keep, hz0_v.symm⟩
        · exact hp_rest u v' htail
    intro a ha
    obtain ⟨v, hvB, hla⟩ := hkeep_lab_B a ha
    obtain ⟨ω, wT, hωΩ, _, _⟩ := exists_walk_to_omega_avoiding h4 (T := ∅) (by simp) hvB (by simp)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hωΩ
    obtain ⟨p1, hp1⟩ := hliftT wT a (M1.faceStep^[k] f_rot) hla (hfrot_lab ⟨k, hk⟩)
    obtain ⟨p2, hp2⟩ := hrim_walk k hk
    refine ⟨p1.append p2, fun u v' huv => ?_⟩
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at huv
    rcases huv with h1 | h2
    · exact hp1 u v' h1
    · exact hp2 u v' h2
  have hkeep_conn : ∀ a b : Fin M1.F, keep a → keep b →
      ∃ w : M1.toMap.graph.Walk (Quot.mk M1.vStep a) (Quot.mk M1.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M1.F, keep z ∧
          ((Quot.mk M1.vStep z = u ∧ Quot.mk M1.vStep (M1.t0 z) = v) ∨
           (Quot.mk M1.vStep z = v ∧ Quot.mk M1.vStep (M1.t0 z) = u)) := by
    intro a b ha hb
    obtain ⟨wa, hwa⟩ := hkeep_conn_to_frot a ha
    obtain ⟨wb, hwb⟩ := hkeep_conn_to_frot b hb
    refine ⟨wa.append wb.reverse, fun u v huv => ?_⟩
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at huv
    rcases huv with h1 | h2
    · exact hwa u v h1
    · exact hwb u v h2
  obtain ⟨M2, eqv, hM2v, hM2χ, hlab2, ht0_2, _, _, hse2, hface2⟩ :=
    M1.peelToConnectedSubgraph hM1v (hM1χ.trans hχ) hkeep_se hkeep_ne hkeep_conn
  let f_out2 : Fin M2.F := eqv ⟨f_rot, hfrot_all_keep f_rot (M1.sameFace_refl _)⟩
  obtain ⟨hiter2, hfl2, _, _⟩ := hface2 ⟨f_rot, hfrot_all_keep f_rot (M1.sameFace_refl _)⟩ hfrot_all_keep
  have hiter2_eq : ∀ k : ℕ, M2.faceStep^[k] f_out2 = eqv ⟨M1.faceStep^[k] f_rot,
      hfrot_all_keep _ (M1.sameFace_faceStep_iterate f_rot k)⟩ := by
    intro k
    apply eqv.symm.injective
    apply Subtype.ext
    simpa [f_out2] using hiter2 k
  have hnonRim_to_T : ∀ z2 : Fin M2.F,
      (∀ i : Fin Ω.length, ¬ M2.SameEdge z2 (M2.faceStep^[i.1] f_out2)) →
      ∃ u v, M2.lab z2 = some u ∧ M2.lab (M2.t0 z2) = some v ∧
        ∃ huv : T.Adj u v, M1.SameEdge (eqv.symm z2).1 (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩)) := by
    intro z2 hnr
    have hz_k : keep (eqv.symm z2).1 := (eqv.symm z2).2
    rcases hz_k with ⟨i, hi⟩ | ⟨e, ⟨u, v, rfl, huv⟩, hse⟩
    · exfalso
      apply hnr i
      rw [hiter2_eq i.1, ← Equiv.apply_symm_apply eqv z2]
      exact (hse2 (eqv.symm z2) _).mpr hi
    · have h12 : (M1.lab (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩)) = some u ∧
          M1.lab (M1.t0 (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩))) = some v) ∨
        (M1.lab (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩)) = some v ∧
          M1.lab (M1.t0 (emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩))) = some u) := by
        rcases hψ_ends u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(hlab1 _).trans h1, by rw [ht0_1, hlab1, h2]⟩
        · exact Or.inr ⟨(hlab1 _).trans h1, by rw [ht0_1, hlab1, h2]⟩
      have hlab_z2 : M2.lab z2 = M1.lab (eqv.symm z2).1 :=
        (congrArg M2.lab (Equiv.apply_symm_apply eqv z2).symm).trans (hlab2 (eqv.symm z2))
      have hlab_t0 : M2.lab (M2.t0 z2) = M1.lab (M1.t0 (eqv.symm z2).1) := by
        have h := ht0_2 (eqv.symm z2)
        rw [Equiv.apply_symm_apply] at h
        exact ((congrArg M2.lab (Equiv.apply_symm_apply eqv (M2.t0 z2)).symm).trans (hlab2 _)).trans (congrArg M1.lab h)
      have huv_pair : (M1.lab (eqv.symm z2).1 = some u ∧ M1.lab (M1.t0 (eqv.symm z2).1) = some v) ∨
          (M1.lab (eqv.symm z2).1 = some v ∧ M1.lab (M1.t0 (eqv.symm z2).1) = some u) := by
        rcases (M1.sameEdge_iff hM1v.1).mp hse.symm with h | h | h | h
        · rw [h]; exact h12
        · rw [h, hM1v.1.t0_t0]; exact h12.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
        · rw [h, (hM1v.2.1 _).2, hM1v.1.t0_t2, (hM1v.2.1 _).2]; exact h12
        · rw [h, hM1v.1.t0_t0, hM1v.1.t0_t2, (hM1v.2.1 _).2, (hM1v.2.1 _).2]
          exact h12.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)
      rcases huv_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u, v, hlab_z2.trans h1, hlab_t0.trans h2, huv, hse⟩
      · refine ⟨v, u, hlab_z2.trans h1, hlab_t0.trans h2, huv.symm, ?_⟩
        have hsym : s(v, u) = s(u, v) := Sym2.eq_swap
        have hψeq : ψ s(v, u) ⟨v, u, rfl, huv.symm⟩ = ψ s(u, v) ⟨u, v, rfl, huv⟩ := by congr 1
        rwa [hψeq]
  have hall_lab2 : ∀ z2 : Fin M2.F, ∃ v ∈ B, M2.lab z2 = some v := fun z2 => by
    have hlab_z2 : M2.lab z2 = M1.lab (eqv.symm z2).1 :=
      (congrArg M2.lab (Equiv.apply_symm_apply eqv z2).symm).trans (hlab2 (eqv.symm z2))
    rw [hlab_z2]; exact hkeep_lab_B _ (eqv.symm z2).2
  refine ⟨{
    map := M2
    isValid := hM2v
    eulerChar := hM2χ
    all_labeled := hall_lab2
    isNode_iff := fun v => by
      constructor
      · rintro ⟨z2, hz2⟩
        obtain ⟨u, huB, hlu⟩ := hall_lab2 z2
        exact Option.some.inj (hz2.symm.trans hlu) ▸ huB
      · intro hvB
        by_cases hvΩ : v ∈ Ω
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvΩ
          refine ⟨M2.faceStep^[i] f_out2, ?_⟩
          rw [hiter2_eq i, hlab2]; exact hfrot_lab ⟨i, hi⟩
        · have h4v := h4 {v} (Finset.singleton_nonempty v) (Finset.singleton_subset_iff.mpr hvB)
            (Finset.disjoint_singleton_left.mpr (by simpa using hvΩ))
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (simpleNbrs T B {v}).card)
          simp only [simpleNbrs, Finset.mem_filter, Finset.mem_singleton] at hw
          obtain ⟨_, _, u0, hu0, hvw⟩ := hw
          subst hu0
          let z1 := emb1 (ψ s(u0, w) ⟨u0, w, rfl, hvw⟩)
          have hz1_k : keep z1 := Or.inr ⟨s(u0, w), ⟨u0, w, rfl, hvw⟩, M1.sameEdge_refl _⟩
          rcases hψ_ends u0 w hvw with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨eqv ⟨z1, hz1_k⟩, (hlab2 _).trans ((hlab1 _).trans h1)⟩
          · have hz1t0_k : keep (M1.t0 z1) := (hkeep_se z1 (M1.t0 z1) (M1.sameEdge_t0 z1)).mp hz1_k
            refine ⟨eqv ⟨M1.t0 z1, hz1t0_k⟩, (hlab2 _).trans ?_⟩
            change M1.lab (M1.t0 (emb1 (ψ s(u0, w) ⟨u0, w, rfl, hvw⟩))) = some u0
            rw [ht0_1, hlab1, h2]
    f_out := f_out2
    hΩ_len := hΩ_len
    hΩ_nd := hΩ_nd
    hΩ_sub := hΩ_sub
    f_out_len := hfl2.trans hfrot_len
    f_out_lab := fun i => by rw [hiter2_eq i.1, hlab2]; exact hfrot_lab i
    f_in := none
    f_in_none := fun _ => rfl
    f_in_some := fun _ h => by cases h
    extEdge := fun u v huv => by
      let z1 := emb1 (ψ s(u, v) ⟨u, v, rfl, huv⟩)
      have hz1_k : keep z1 := Or.inr ⟨s(u, v), ⟨u, v, rfl, huv⟩, M1.sameEdge_refl _⟩
      have hnot_rim : ∀ i : Fin Ω.length, ¬ M1.SameEdge z1 (M1.faceStep^[i.1] f_rot) := fun i hse =>
        hfrot_new i (ψ s(u, v) ⟨u, v, rfl, huv⟩) hse.symm
      rcases hψ_ends u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨eqv ⟨z1, hz1_k⟩, (hlab2 _).trans ((hlab1 _).trans h1), ?_, fun i hse => ?_, fun _ _ h => by cases h⟩
        · have ht := ht0_2 ⟨z1, hz1_k⟩
          exact ((congrArg M2.lab (Equiv.apply_symm_apply eqv _).symm).trans (hlab2 _)).trans
            (by rw [ht]; change M1.lab (M1.t0 (emb1 _)) = some v; rw [ht0_1, hlab1, h2])
        · rw [hiter2_eq i.1] at hse
          exact hnot_rim i ((hse2 _ _).mp hse)
      · have hz1t0_k : keep (M1.t0 z1) := (hkeep_se z1 (M1.t0 z1) (M1.sameEdge_t0 z1)).mp hz1_k
        refine ⟨eqv ⟨M1.t0 z1, hz1t0_k⟩, (hlab2 _).trans ?_, ?_, fun i hse => ?_, fun _ _ h => by cases h⟩
        · change M1.lab (M1.t0 (emb1 _)) = some u; rw [ht0_1, hlab1, h2]
        · have ht := ht0_2 ⟨M1.t0 z1, hz1t0_k⟩
          exact ((congrArg M2.lab (Equiv.apply_symm_apply eqv _).symm).trans (hlab2 _)).trans
            (by rw [ht]; change M1.lab (M1.t0 (M1.t0 z1)) = some v; rw [hM1v.1.t0_t0]; exact (hlab1 _).trans h1)
        · rw [hiter2_eq i.1] at hse
          exact hnot_rim i ((M1.sameEdge_t0 z1).trans ((hse2 _ _).mp hse))
    nonRim_simple := fun z2 hnr _ => by
      obtain ⟨u, v, hu, hv, huv, _⟩ := hnonRim_to_T z2 hnr
      exact ⟨u, v, hu, hv, huv⟩
    nonRim_unique := fun z₁ z₂ hnr1 _ hnr2 _ u v h1u h1v h2uv => by
      obtain ⟨u₁, v₁, hu₁, hv₁, huv₁, hse₁⟩ := hnonRim_to_T z₁ hnr1
      obtain ⟨u₂, v₂, hu₂, hv₂, huv₂, hse₂⟩ := hnonRim_to_T z₂ hnr2
      have hEq1 : u₁ = u := Option.some.inj (hu₁.symm.trans h1u)
      have hEq2 : v₁ = v := Option.some.inj (hv₁.symm.trans h1v)
      subst hEq1; subst hEq2
      have hsym : s(u₁, v₁) = s(u₂, v₂) := by
        rcases h2uv with ⟨h2u, h2v⟩ | ⟨h2v, h2u⟩
        · rw [Option.some.inj (hu₂.symm.trans h2u), Option.some.inj (hv₂.symm.trans h2v)]
        · rw [Option.some.inj (hu₂.symm.trans h2v), Option.some.inj (hv₂.symm.trans h2u), Sym2.eq_swap]
      have hψeq : ψ s(u₁, v₁) ⟨u₁, v₁, rfl, huv₁⟩ = ψ s(u₂, v₂) ⟨u₂, v₂, rfl, huv₂⟩ := by congr 1
      rw [← Equiv.apply_symm_apply eqv z₁, ← Equiv.apply_symm_apply eqv z₂]
      exact (hse2 _ _).mpr (hse₁.trans (hψeq ▸ hse₂.symm))
    hV_sub := Finset.Subset.rfl
    hH_ext := fun _ _ _ _ h => Or.inl h
    hH_vortex_sep := fun _ _ _ hv1 hv2 _ => absurd hv1 hv2
  }⟩

end

end MinorDecomp
