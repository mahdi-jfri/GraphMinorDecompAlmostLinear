module

public import MinorDecomp.Rim.PlanarOps
public import MinorDecomp.Plane.CycleSides
public import MinorDecomp.Society.Peel
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Cycle peeling, crosscut splitting, and non-vortex cell drawing on sphere maps

This file provides the combinatorial-map primitives used in Lemma 9.2
(`MinorDecomp/Rim/RimBound.lean`), Claim 9.D (`MinorDecomp/Rim/SquareQuery.lean`), and Lemma 9.4
(`MinorDecomp/Rim/Clearing.lean`):

* `Map.graph_connected_of_isClosed`: the underlying graph `M.graph` of any closed map `M` is connected.
* `NodeMap.peel_to_cycle_side`: given a valid sphere `NodeMap` `M`, a cycle `C` (`2 ≤ C.length`),
  and a reference flag `f_keep`, peeling `M` to `SameFaceSide C f_keep ∪ OnCycle C` yields a valid
  sphere `NodeMap` leaving every face on the `f_keep`-side untouched and merging the opposite side
  into a single clean face `f_new` of exact length `C.length` bounded by `C`.
* `Map.crosscut_splits_cycle_side`: in a closed sphere map `M`, a simple crosscut `P` off `C`
  inside `SameFaceSide C f_in` splits `C` into two subcycles, at least one of which still separates
  `f_in` from `f_out` with strictly fewer flags on the `f_in`-side.
* `NodeMap.drawOrdinaryCell`: draws an arbitrary multigraph of non-loop edges on at most three
  terminals appearing around a face `f₀`, placing all new edges strictly inside `f₀` without
  disturbing any other face.
-/

namespace MinorDecomp

/-! ## Connectivity of closed maps -/

public section

/-- The underlying graph `M.graph` of any closed map `M` is connected. -/
theorem Map.graph_connected_of_isClosed {M : Map} (hM : M.IsClosed) : M.graph.Connected := by
  have hne : Nonempty (Quot M.vStep) := ⟨Quot.mk M.vStep ⟨0, hM.1⟩⟩
  refine { preconnected := fun u v => ?_, nonempty := hne }
  induction u using Quot.ind with | _ a =>
  induction v using Quot.ind with | _ b =>
  have hstep : ∀ {x y : Fin M.F}, Relation.EqvGen M.step x y →
      M.graph.Reachable (Quot.mk M.vStep x) (Quot.mk M.vStep y) := by
    intro x y h
    induction h with
    | refl _ => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y hxy =>
      rcases hxy with rfl | rfl | rfl
      · by_cases heq : Quot.mk M.vStep x = Quot.mk M.vStep (M.t0 x)
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, x, Or.inl ⟨rfl, rfl⟩⟩
      · rw [M.sameVertex_t1 x]
      · rw [M.sameVertex_t2 x]
  exact hstep (hM.2.2.2.2 a b)

end

/-! ## Helper lemmas on `SameFaceSide` and `IsCycle` -/

private theorem sfs_symm {M : Map} {C : List (Fin M.F)} {x y : Fin M.F}
    (h : M.SameFaceSide C x y) : M.SameFaceSide C y x :=
  Relation.EqvGen.symm _ _ h

private theorem sfs_trans {M : Map} {C : List (Fin M.F)} {x y z : Fin M.F}
    (h1 : M.SameFaceSide C x y) (h2 : M.SameFaceSide C y z) : M.SameFaceSide C x z :=
  Relation.EqvGen.trans _ _ _ h1 h2

private theorem sameFaceSide_of_sameFace {M : Map} {C : List (Fin M.F)} {x y : Fin M.F}
    (h : M.SameFace x y) : M.SameFaceSide C x y :=
  (Map.sameFace_iff_eqvGen.mp h).mono fun _ _ hf => Or.inl hf

private theorem sameFaceSide_t0 {M : Map} {C : List (Fin M.F)} (x : Fin M.F) :
    M.SameFaceSide C x (M.t0 x) :=
  Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))

private theorem sameFaceSide_t2_of_not_onCycle {M : Map} {C : List (Fin M.F)} {x : Fin M.F}
    (hx : ¬ M.OnCycle C x) : M.SameFaceSide C x (M.t2 x) :=
  Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hx⟩)

private theorem not_sfs_t2_of_onCycle {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {z : Fin M.F} (hz : M.OnCycle C z) :
    ¬ M.SameFaceSide C z (M.t2 z) := by
  intro hself
  have htwo := Map.cycle_two_sides hM hχ hC
  obtain ⟨c, hc, hse⟩ := hz
  rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
  · exact htwo.2.1 z hc hself
  · have h1 : M.SameFaceSide C c (M.t2 c) :=
      sfs_trans (sameFaceSide_t0 c) (sfs_trans hself (by rw [← hM.t0_t2]; exact sfs_symm (sameFaceSide_t0 (M.t2 c))))
    exact htwo.2.1 c hc h1
  · rw [hM.t2_t2] at hself
    exact htwo.2.1 c hc (sfs_symm hself)
  · have ht2_eq : M.t2 (M.t0 (M.t2 c)) = M.t0 c := by rw [hM.t0_t2, hM.t2_t2]
    rw [ht2_eq] at hself
    have h1 : M.SameFaceSide C c (M.t2 c) :=
      sfs_trans (sameFaceSide_t0 c) (sfs_trans (sfs_symm hself) (sfs_symm (sameFaceSide_t0 (M.t2 c))))
    exact htwo.2.1 c hc h1

private theorem sfs_two_sides_of_onCycle {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) {z : Fin M.F} (hz : M.OnCycle C z) (w : Fin M.F) :
    M.SameFaceSide C w z ∨ M.SameFaceSide C w (M.t2 z) := by
  have htwo := Map.cycle_two_sides hM hχ hC
  obtain ⟨c, hc, hse⟩ := hz
  rcases htwo.2.2 c hc w with h | h <;>
  rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
  · exact Or.inl h
  · exact Or.inl (sfs_trans h (sameFaceSide_t0 c))
  · exact Or.inr (by rw [hM.t2_t2]; exact h)
  · exact Or.inr (by rw [hM.t0_t2, hM.t2_t2]; exact sfs_trans h (sameFaceSide_t0 c))
  · exact Or.inr h
  · exact Or.inr (by rw [← hM.t0_t2]; exact sfs_trans h (sameFaceSide_t0 (M.t2 c)))
  · exact Or.inl h
  · exact Or.inl (sfs_trans h (sameFaceSide_t0 (M.t2 c)))

private theorem onCycle_iff_of_sameEdge {M : Map} {C : List (Fin M.F)} {a b : Fin M.F}
    (hab : M.SameEdge a b) : M.OnCycle C a ↔ M.OnCycle C b :=
  ⟨fun ⟨c, hc, hca⟩ => ⟨c, hc, hca.trans hab⟩, fun ⟨c, hc, hcb⟩ => ⟨c, hc, hcb.trans hab.symm⟩⟩

private theorem sameFaceSide_of_sameEdge_not_onCycle {M : Map} (hM : M.IsClosed)
    {C : List (Fin M.F)} {a b : Fin M.F} (ha : ¬ M.OnCycle C a) (hab : M.SameEdge a b) :
    M.SameFaceSide C a b := by
  rcases (M.sameEdge_iff hM).mp hab with rfl | rfl | rfl | rfl
  · exact Relation.EqvGen.refl _
  · exact sameFaceSide_t0 a
  · exact sameFaceSide_t2_of_not_onCycle ha
  · exact Relation.EqvGen.trans _ (M.t2 a) _ (sameFaceSide_t2_of_not_onCycle ha) (sameFaceSide_t0 (M.t2 a))

private theorem onCycle_has_cycle_vertex {M : Map} (hM : M.IsClosed) {C : List (Fin M.F)}
    (hC : M.IsCycle C) {z : Fin M.F} (hz : M.OnCycle C z) :
    ∃ c ∈ C, M.SameVertex c z := by
  obtain ⟨c, hc, hse⟩ := hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
  · exact ⟨C[i], List.getElem_mem hi, M.sameVertex_refl _⟩
  · exact ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1), List.getElem_mem _, (hC.2.2.2 ⟨i, hi⟩).symm⟩
  · exact ⟨C[i], List.getElem_mem hi, M.sameVertex_t2 _⟩
  · refine ⟨C[(i + 1) % C.length]'(Nat.mod_lt _ hC.1), List.getElem_mem _, ?_⟩
    rw [hM.t0_t2]
    exact (hC.2.2.2 ⟨i, hi⟩).symm.trans (M.sameVertex_t2 _)

/-! ## Peeling a sphere `NodeMap` to one side of a cycle -/

public section

/-- Given a valid sphere `NodeMap` `M`, a cycle `C` of length at least `2`, and a reference flag
`f_keep`, peeling `M` to `keep z := M.SameFaceSide C f_keep z ∨ M.OnCycle C z` yields a valid
sphere `NodeMap` `M'` and bijection `e : {z // keep z} ≃ Fin M'.F` preserving `lab`, `t0`, `t2`,
`SameVertex`, `SameEdge`, leaving every face on the `f_keep`-side untouched, and merging the
opposite side into a single clean face `f_new` of exact length `C.length` whose corners lie on
pairwise distinct vertices and pairwise distinct edges of `C`. -/
theorem NodeMap.peel_to_cycle_side {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (hC2 : 2 ≤ C.length) (f_keep : Fin M.F) :
    let keep : Fin M.F → Prop := fun z => M.SameFaceSide C f_keep z ∨ M.OnCycle C z
    ∃ (M' : NodeMap) (e : {z : Fin M.F // keep z} ≃ Fin M'.F) (f_new : Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ z : {z : Fin M.F // keep z}, M'.lab (e z) = M.lab z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t0 (e z))).1 = M.t0 z.1) ∧
      (∀ z : {z : Fin M.F // keep z}, (e.symm (M'.t2 (e z))).1 = M.t2 z.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameVertex (e a) (e b) ↔ M.SameVertex a.1 b.1) ∧
      (∀ a b : {z : Fin M.F // keep z}, M'.SameEdge (e a) (e b) ↔ M.SameEdge a.1 b.1) ∧
      (∀ f : Fin M.F, (hf : M.SameFaceSide C f_keep f) →
        (∀ n : ℕ, (e.symm (M'.faceStep^[n] (e ⟨f, Or.inl hf⟩))).1 = M.faceStep^[n] f) ∧
        M'.faceLength (e ⟨f, Or.inl hf⟩) = M.faceLength f ∧
        (∀ w : {z : Fin M.F // keep z},
          M'.SameFace (e ⟨f, Or.inl hf⟩) (e w) ↔ M.SameFace f w.1) ∧
        (∀ ω : List ℕ, M.AppearsAround f ω → M'.AppearsAround (e ⟨f, Or.inl hf⟩) ω)) ∧
      M'.faceLength f_new = C.length ∧
      (∀ k : Fin C.length, M.OnCycle C (e.symm (M'.faceStep^[k.1] f_new)).1) ∧
      (∀ i j : Fin C.length, i ≠ j →
        ¬ M'.SameVertex (M'.faceStep^[i.1] f_new) (M'.faceStep^[j.1] f_new)) ∧
      (∀ i j : Fin C.length, i ≠ j →
        ¬ M'.SameEdge (M'.faceStep^[i.1] f_new) (M'.faceStep^[j.1] f_new)) ∧
      (∀ f : Fin M.F, (hf : M.SameFaceSide C f_keep f) →
        ¬ M'.SameFace f_new (e ⟨f, Or.inl hf⟩)) := by
  classical
  intro keep
  have hkeep_se : ∀ a b : Fin M.F, M.SameEdge a b → (keep a ↔ keep b) := by
    intro a b hab
    constructor
    · rintro (h | h)
      · by_cases hon : M.OnCycle C a
        · exact Or.inr ((onCycle_iff_of_sameEdge hab).mp hon)
        · exact Or.inl (Relation.EqvGen.trans _ a _ h (sameFaceSide_of_sameEdge_not_onCycle hM.1 hon hab))
      · exact Or.inr ((onCycle_iff_of_sameEdge hab).mp h)
    · rintro (h | h)
      · by_cases hon : M.OnCycle C b
        · exact Or.inr ((onCycle_iff_of_sameEdge hab).mpr hon)
        · exact Or.inl (Relation.EqvGen.trans _ b _ h (sameFaceSide_of_sameEdge_not_onCycle hM.1 hon hab.symm))
      · exact Or.inr ((onCycle_iff_of_sameEdge hab).mpr h)
  have hc0_mem : C[0]'hC.1 ∈ C := List.getElem_mem hC.1
  have hkeep_ne : ∃ z, keep z := ⟨C[0]'hC.1, Or.inr ⟨C[0]'hC.1, hc0_mem, M.sameEdge_refl _⟩⟩
  -- Every kept flag reaches `C[0]` via kept edges.
  have hreach_c0 : ∀ a : Fin M.F, keep a →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep (C[0]'hC.1)),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    have hcycle_to_0 : ∀ k (hk : k < C.length),
        ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep (C[k]'hk)) (Quot.mk M.vStep (C[0]'hC.1)),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨SimpleGraph.Walk.nil, fun _ _ h => by simp at h⟩
      | succ k ih =>
        intro hk
        obtain ⟨w_prev, hw_prev⟩ := ih (by omega)
        have hne : Quot.mk M.vStep (C[k + 1]'hk) ≠ Quot.mk M.vStep (C[k]'(by omega)) :=
          fun h => hC.2.1 ⟨k + 1, hk⟩ ⟨k, by omega⟩ (by simp [Fin.ext_iff]) h
        have hmod : (k + 1) % C.length = k + 1 := Nat.mod_eq_of_lt hk
        have hsv : M.SameVertex (M.t0 (C[k]'(by omega))) (C[k + 1]'hk) := by
          have := hC.2.2.2 ⟨k, by omega⟩; simpa [hmod] using this
        have hadj : M.toMap.graph.Adj (Quot.mk M.vStep (C[k + 1]'hk)) (Quot.mk M.vStep (C[k]'(by omega))) :=
          ⟨hne, C[k]'(by omega), Or.inr ⟨rfl, hsv⟩⟩
        refine ⟨SimpleGraph.Walk.cons hadj w_prev, fun u v huv => ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
        rcases huv with heq | hmem
        · refine ⟨C[k]'(by omega), Or.inr ⟨C[k]'(by omega), List.getElem_mem _, M.sameEdge_refl _⟩, ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, hsv⟩
          · exact Or.inl ⟨rfl, hsv⟩
        · exact hw_prev u v hmem
    intro a ha
    by_cases honV : ∃ c ∈ C, M.SameVertex c a
    · obtain ⟨c, hc, hca⟩ := honV
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨w, hw⟩ := hcycle_to_0 k hk
      have hcopy : ∀ {u₁ u₂ v₁ v₂ : Quot M.vStep} (p : M.toMap.graph.Walk u₁ v₁)
          (h1 : u₁ = u₂) (h2 : v₁ = v₂), (p.copy h1 h2).edges = p.edges := by
        rintro _ _ _ _ p rfl rfl; rfl
      exact ⟨w.copy hca rfl, fun u v huv => hw u v (by rw [hcopy w hca rfl] at huv; exact huv)⟩
    · push Not at honV
      have ha_side : M.SameFaceSide C f_keep a := by
        rcases ha with h | h
        · exact h
        · obtain ⟨c, hc, hca⟩ := onCycle_has_cycle_vertex hM.1 hC h
          exact absurd hca (honV c hc)
      -- Take any walk in `M.graph` from `a` to `C[0]`, and take its prefix until the first vertex on `C`.
      obtain ⟨w₀⟩ := (Map.graph_connected_of_isClosed hM.1).preconnected
        (Quot.mk M.vStep a) (Quot.mk M.vStep (C[0]'hC.1))
      have hprefix : ∀ {u v : Quot M.vStep} (w : M.toMap.graph.Walk u v),
          (∃ c ∈ C, Quot.mk M.vStep c = v) →
          (∀ c ∈ C, Quot.mk M.vStep c ≠ u) →
          ∃ c ∈ C, ∃ p : M.toMap.graph.Walk u (Quot.mk M.vStep c),
            ∀ x ∈ p.support.dropLast, ∀ c' ∈ C, Quot.mk M.vStep c' ≠ x := by
        intro u v w
        induction w with
        | nil => rintro ⟨c, hc, rfl⟩ hu; exact absurd rfl (hu c hc)
        | @cons x y _ hxy rest ih =>
          intro hv hx
          by_cases hy : ∃ c ∈ C, Quot.mk M.vStep c = y
          · obtain ⟨c, hc, rfl⟩ := hy
            exact ⟨c, hc, SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, fun z hz => by
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
                List.mem_singleton] at hz
              subst hz; exact hx⟩
          · push Not at hy
            obtain ⟨c, hc, p, hp⟩ := ih hv hy
            refine ⟨c, hc, SimpleGraph.Walk.cons hxy p, fun z hz => ?_⟩
            have hp_ne : p.support ≠ [] := SimpleGraph.Walk.support_ne_nil p
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hp_ne, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hx
            · exact hp z hz
      obtain ⟨c, hc, p, hp_av⟩ := hprefix w₀ ⟨C[0]'hC.1, hc0_mem, rfl⟩ (fun c hc h => honV c hc h)
      have hp_keep : ∀ u v, s(u, v) ∈ p.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
        have hstep_walk : ∀ {u_s u_t : Quot M.vStep} (q : M.toMap.graph.Walk u_s u_t)
            (fu : Fin M.F), Quot.mk M.vStep fu = u_s → M.SameFaceSide C f_keep fu →
            (∀ x ∈ q.support.dropLast, ∀ c' ∈ C, Quot.mk M.vStep c' ≠ x) →
            ∀ u v, s(u, v) ∈ q.edges → ∃ z : Fin M.F, keep z ∧
              ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
               (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
          intro u_s u_t q
          induction q with
          | nil => intro _ _ _ _ _ _ h; simp at h
          | @cons x y _ hxy rest ih =>
            intro fu hfu hside hav u v huv
            have hrest_ne : rest.support ≠ [] := SimpleGraph.Walk.support_ne_nil rest
            have hx_av : ∀ c' ∈ C, Quot.mk M.vStep c' ≠ x :=
              hav x (by rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hrest_ne]; exact List.mem_cons_self ..)
            obtain ⟨_, z, hz1, hz2⟩ := hM.1.graph_adj_iff.mp hxy
            have hz_side : M.SameFaceSide C f_keep z :=
              Relation.EqvGen.trans _ fu _ hside
                (Map.sameFaceSide_of_sameVertex_not_on_cycle hM.1 hC
                  (fun c' hc' h => hx_av c' hc' (h.trans hfu)) (hfu.trans hz1.symm))
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at huv
            rcases huv with heq | hmem
            · refine ⟨z, Or.inl hz_side, ?_⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hz1, hz2⟩
              · exact Or.inr ⟨hz1, hz2⟩
            · exact ih (M.t0 z) hz2 (Relation.EqvGen.trans _ z _ hz_side (sameFaceSide_t0 z))
                (fun w hw => hav w (by rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hrest_ne]; exact List.mem_cons_of_mem _ hw))
                u v hmem
        exact hstep_walk p a rfl ha_side hp_av
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      obtain ⟨wc, hwc⟩ := hcycle_to_0 k hk
      refine ⟨p.append wc, fun u v huv => ?_⟩
      rw [SimpleGraph.Walk.edges_append, List.mem_append] at huv
      rcases huv with h | h
      · exact hp_keep u v h
      · exact hwc u v h
  have hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    intro a b ha hb
    obtain ⟨wa, hwa⟩ := hreach_c0 a ha
    obtain ⟨wb, hwb⟩ := hreach_c0 b hb
    refine ⟨wa.append wb.reverse, fun u v huv => ?_⟩
    rw [SimpleGraph.Walk.edges_append, List.mem_append, SimpleGraph.Walk.edges_reverse,
      List.mem_reverse] at huv
    rcases huv with h | h
    · exact hwa u v h
    · exact hwb u v h
  obtain ⟨M', e, hM', hχ', hlab', ht0', ht2', hsv', hse', hface'⟩ :=
    M.peelToConnectedSubgraph hM hχ hkeep_se hkeep_ne hkeep_conn
  -- Build the cycle `C'` in `M'`.
  let mkKeep (c : Fin M.F) (hc : c ∈ C) : {z : Fin M.F // keep z} :=
    ⟨c, Or.inr ⟨c, hc, M.sameEdge_refl c⟩⟩
  let C' : List (Fin M'.F) := List.ofFn fun i : Fin C.length => e (mkKeep C[i] (List.getElem_mem i.2))
  have hC'_len : C'.length = C.length := by simp [C']
  have hC'_get : ∀ i : Fin C'.length,
      C'[i] = e (mkKeep (C[i.1]'(by omega)) (List.getElem_mem (by omega))) := fun i => by
    simp [C']
  have hC'_cyc : M'.toMap.IsCycle C' := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i j hij
      rw [hC'_get i, hC'_get j, hsv']
      exact hC.2.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin C.length => x.1) h)))
    · intro i j hij
      rw [hC'_get i, hC'_get j, hse']
      exact hC.2.2.1 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin C.length => x.1) h)))
    · intro i
      have h1 := hC'_get i
      have h2 := hC'_get ⟨(i.1 + 1) % C'.length, Nat.mod_lt _ (by omega)⟩
      simp only [Fin.getElem_fin] at h1 h2 ⊢
      rw [h1, h2]
      have ht0_eq : M'.t0 (e (mkKeep (C[i.1]'(by omega)) (List.getElem_mem (by omega)))) =
          e ⟨M.t0 (C[i.1]'(by omega)),
            (hkeep_se _ _ (M.sameEdge_t0 _)).mp (mkKeep (C[i.1]'(by omega)) (List.getElem_mem (by omega))).2⟩ := by
        apply e.symm.injective; apply Subtype.ext
        rw [Equiv.symm_apply_apply]; exact ht0' _
      rw [ht0_eq, hsv']
      have := hC.2.2.2 ⟨i.1, by omega⟩
      simpa [hC'_len] using this
  have honC'_iff : ∀ z : {z : Fin M.F // keep z}, M'.toMap.OnCycle C' (e z) ↔ M.OnCycle C z.1 := by
    intro z
    constructor
    · rintro ⟨c', hc', hse⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hgi := hC'_get ⟨i, hi⟩
      simp only [Fin.getElem_fin] at hgi
      rw [hgi, hse'] at hse
      exact ⟨C[i]'(by omega), List.getElem_mem _, hse⟩
    · rintro ⟨c, hc, hse⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      refine ⟨C'[i]'(by omega), List.getElem_mem _, ?_⟩
      have hgi := hC'_get ⟨i, by omega⟩
      simp only [Fin.getElem_fin] at hgi
      rw [hgi, hse']; exact hse
  -- Every face in `SameFaceSide C f_keep` is untouched in `M'`.
  have hkeep_face_all : ∀ f : Fin M.F, M.SameFaceSide C f_keep f → ∀ w, M.SameFace f w → keep w :=
    fun f hf w hfw => Or.inl (sfs_trans hf (sameFaceSide_of_sameFace hfw))
  have huntouched : ∀ f : Fin M.F, (hf : M.SameFaceSide C f_keep f) →
      (∀ n : ℕ, (e.symm (M'.faceStep^[n] (e ⟨f, Or.inl hf⟩))).1 = M.faceStep^[n] f) ∧
      M'.faceLength (e ⟨f, Or.inl hf⟩) = M.faceLength f ∧
      (∀ w : {z : Fin M.F // keep z},
        M'.SameFace (e ⟨f, Or.inl hf⟩) (e w) ↔ M.SameFace f w.1) ∧
      (∀ ω : List ℕ, M.AppearsAround f ω → M'.AppearsAround (e ⟨f, Or.inl hf⟩) ω) :=
    fun f hf => hface' ⟨f, Or.inl hf⟩ (hkeep_face_all f hf)
  -- `SameFaceSide C f_keep` transfers to `SameFaceSide C'` in `M'`.
  have hside_transfer : ∀ a b : Fin M.F, (ha : M.SameFaceSide C f_keep a) →
      (hb : M.SameFaceSide C f_keep b) →
      M'.toMap.SameFaceSide C' (e ⟨a, Or.inl ha⟩) (e ⟨b, Or.inl hb⟩) := by
    have hstep_tr : ∀ {x y : Fin M.F} (hxy : M.SameFaceSide C x y)
        (hx : M.SameFaceSide C f_keep x),
        M'.toMap.SameFaceSide C' (e ⟨x, Or.inl hx⟩) (e ⟨y, Or.inl (sfs_trans hx hxy)⟩) := by
      intro x y hxy
      induction hxy with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih =>
        intro hv
        have hu : M.SameFaceSide C f_keep u := sfs_trans hv (sfs_symm huv)
        exact sfs_symm (ih hu)
      | trans u v w huv hvw ih1 ih2 =>
        intro hu
        have hv : M.SameFaceSide C f_keep v := sfs_trans hu huv
        exact sfs_trans (ih1 hu) (ih2 hv)
      | rel u v huv =>
        intro hu
        have hv : M.SameFaceSide C f_keep v := sfs_trans hu (Relation.EqvGen.rel _ _ huv)
        rcases huv with hf | ⟨rfl, hnotC⟩
        · exact sameFaceSide_of_sameFace
            ((huntouched u hu).2.2.1 ⟨v, Or.inl hv⟩ |>.mpr (Quot.sound hf))
        · have ht2_eq : M'.t2 (e ⟨u, Or.inl hu⟩) = e ⟨M.t2 u, Or.inl hv⟩ := by
            apply e.symm.injective; apply Subtype.ext
            rw [Equiv.symm_apply_apply]; exact ht2' _
          rw [← ht2_eq]
          exact sameFaceSide_t2_of_not_onCycle fun hon => hnotC ((honC'_iff ⟨u, Or.inl hu⟩).mp hon)
    intro a b ha hb
    exact hstep_tr (sfs_trans (sfs_symm ha) hb) ha
  -- Pick the outside flag of `C[0]` as `f_new`.
  have htwo_M := Map.cycle_two_sides hM.1 hχ hC
  have hc0_opp : ∃ c_out : Fin M.F, M.SameEdge (C[0]'hC.1) c_out ∧
      ¬ M.SameFaceSide C f_keep c_out ∧ M.SameFaceSide C f_keep (M.t2 c_out) := by
    rcases htwo_M.2.2 (C[0]'hC.1) hc0_mem f_keep with h | h
    · refine ⟨M.t2 (C[0]'hC.1), M.sameEdge_t2 _, fun h2 => htwo_M.2.1 _ hc0_mem (sfs_trans (sfs_symm h) h2), ?_⟩
      rw [hM.1.t2_t2]; exact h
    · exact ⟨C[0]'hC.1, M.sameEdge_refl _, fun h1 => htwo_M.2.1 _ hc0_mem (sfs_trans (sfs_symm h1) h), h⟩
  obtain ⟨c_out, hc_out_se, hc_out_not, hc_in_side⟩ := hc0_opp
  have hc_out_keep : keep c_out := Or.inr ⟨C[0]'hC.1, hc0_mem, hc_out_se⟩
  let f_new : Fin M'.F := e ⟨c_out, hc_out_keep⟩
  let f_in' : Fin M'.F := e ⟨M.t2 c_out, Or.inl hc_in_side⟩
  have hf_new_onC' : M'.toMap.OnCycle C' f_new :=
    (honC'_iff ⟨c_out, hc_out_keep⟩).mpr ⟨C[0]'hC.1, hc0_mem, hc_out_se⟩
  have hf_new_t2 : M'.t2 f_new = f_in' := by
    apply e.symm.injective; apply Subtype.ext; rw [Equiv.symm_apply_apply]; exact ht2' _
  have hf_new_sep : ¬ M'.toMap.SameFaceSide C' f_new f_in' := by
    rw [← hf_new_t2]; exact not_sfs_t2_of_onCycle hM'.1 hχ' hC'_cyc hf_new_onC'
  -- Exact characterization of the `f_new`-side in `M'`.
  have hf_new_side_iff : ∀ z' : Fin M'.F,
      M'.toMap.SameFaceSide C' f_new z' ↔ ¬ M.SameFaceSide C f_keep (e.symm z').1 := by
    intro z'
    have hzeq : z' = e (e.symm z') := (e.apply_symm_apply z').symm
    constructor
    · intro hs hkeep_s
      have hs_in : M'.toMap.SameFaceSide C' f_in' z' := by
        have := hside_transfer (M.t2 c_out) (e.symm z').1 hc_in_side hkeep_s
        rwa [← hzeq] at this
      exact hf_new_sep (sfs_trans hs (sfs_symm hs_in))
    · intro hnot
      rcases sfs_two_sides_of_onCycle hM'.1 hχ' hC'_cyc hf_new_onC' z' with h | h
      · exact sfs_symm h
      · exfalso
        rw [hf_new_t2] at h
        have hon : M.OnCycle C (e.symm z').1 := (e.symm z').2.resolve_left hnot
        have ht2_side : M.SameFaceSide C f_keep (M.t2 (e.symm z').1) := by
          rcases sfs_two_sides_of_onCycle hM.1 hχ hC hon f_keep with hs | hs
          · exact absurd hs hnot
          · exact hs
        have ht2_eq : M'.t2 z' = e ⟨M.t2 (e.symm z').1, Or.inl ht2_side⟩ := by
          apply e.symm.injective; apply Subtype.ext
          rw [Equiv.symm_apply_apply]
          have := ht2' (e.symm z')
          rwa [e.apply_symm_apply] at this
        have hs_t2 : M'.toMap.SameFaceSide C' f_in' (M'.t2 z') := by
          rw [ht2_eq]; exact hside_transfer _ _ hc_in_side ht2_side
        have hon' : M'.toMap.OnCycle C' z' := by
          rw [hzeq]; exact (honC'_iff (e.symm z')).mpr hon
        exact not_sfs_t2_of_onCycle hM'.1 hχ' hC'_cyc hon' (sfs_trans h hs_t2)
  -- Every flag on the `f_new`-side is `OnCycle C'`, so `SameFaceSide C' f_new z' ↔ SameFace f_new z'`!
  have hf_new_face_iff : ∀ z' : Fin M'.F,
      M'.SameFace f_new z' ↔ M'.toMap.SameFaceSide C' f_new z' := by
    intro z'
    refine ⟨sameFaceSide_of_sameFace, fun h => ?_⟩
    have hind : ∀ {a b : Fin M'.F}, M'.toMap.SameFaceSide C' a b →
        M'.toMap.SameFaceSide C' f_new a → M'.SameFace a b := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact M'.sameFace_refl _
      | symm u v huv ih =>
        intro hv; exact (ih (sfs_trans hv (sfs_symm huv))).symm
      | trans u v w huv hvw ih1 ih2 =>
        intro hu; exact (ih1 hu).trans (ih2 (sfs_trans hu huv))
      | rel u v huv =>
        intro hu
        rcases huv with hf | ⟨rfl, hnotC'⟩
        · exact Quot.sound hf
        · exfalso
          have hnot_s := (hf_new_side_iff u).mp hu
          have hon_u : M.OnCycle C (e.symm u).1 := (e.symm u).2.resolve_left hnot_s
          have hu_eq : u = e (e.symm u) := (e.apply_symm_apply u).symm
          exact hnotC' (hu_eq ▸ (honC'_iff (e.symm u)).mpr hon_u)
    exact hind h (Relation.EqvGen.refl _)
  -- Count `{z' // M'.SameFace f_new z'} = 2 * C.length`, hence `M'.faceLength f_new = C.length`!
  have hf_new_card : Nat.card {z' : Fin M'.F // M'.SameFace f_new z'} = 2 * C.length := by
    have hout_i : ∀ i : Fin C.length, ∃ w : Fin M.F,
        (w = C[i] ∨ w = M.t2 C[i]) ∧ ¬ M.SameFaceSide C f_keep w := by
      intro i
      rcases htwo_M.2.2 C[i] (List.getElem_mem i.2) f_keep with h | h
      · exact ⟨M.t2 C[i], Or.inr rfl, fun h2 => htwo_M.2.1 _ (List.getElem_mem i.2) (sfs_trans (sfs_symm h) h2)⟩
      · exact ⟨C[i], Or.inl rfl, fun h1 => htwo_M.2.1 _ (List.getElem_mem i.2) (sfs_trans (sfs_symm h1) h)⟩
    let outFlag (i : Fin C.length) : Fin M.F := (hout_i i).choose
    have hout_eq : ∀ i, outFlag i = C[i] ∨ outFlag i = M.t2 C[i] := fun i => (hout_i i).choose_spec.1
    have hout_not : ∀ i, ¬ M.SameFaceSide C f_keep (outFlag i) := fun i => (hout_i i).choose_spec.2
    have hout_se : ∀ i, M.SameEdge C[i] (outFlag i) := fun i => by
      rcases hout_eq i with h | h <;> rw [h]; exact M.sameEdge_refl _; exact M.sameEdge_t2 _
    let pick (p : Fin C.length × Bool) : Fin M.F := if p.2 then M.t0 (outFlag p.1) else outFlag p.1
    have hpick_se : ∀ p, M.SameEdge C[p.1] (pick p) := fun p => by
      dsimp only [pick]; split_ifs
      · exact (hout_se p.1).trans (M.sameEdge_t0 _)
      · exact hout_se p.1
    have hpick_keep : ∀ p, keep (pick p) := fun p =>
      Or.inr ⟨C[p.1], List.getElem_mem p.1.2, hpick_se p⟩
    have hpick_not : ∀ p, ¬ M.SameFaceSide C f_keep (pick p) := fun p => by
      dsimp only [pick]; split_ifs
      · intro h; exact hout_not p.1 (sfs_trans h (sfs_symm (sameFaceSide_t0 _)))
      · exact hout_not p.1
    let g : Fin C.length × Bool → {z' : Fin M'.F // M'.SameFace f_new z'} := fun p =>
      ⟨e ⟨pick p, hpick_keep p⟩, (hf_new_face_iff _).mpr ((hf_new_side_iff _).mpr (by
        rw [Equiv.symm_apply_apply]; exact hpick_not p))⟩
    have hbij : Function.Bijective g := by
      constructor
      · intro p₁ p₂ hEq
        have hEq' : pick p₁ = pick p₂ := congrArg Subtype.val (e.injective (congrArg Subtype.val hEq))
        have hi : p₁.1 = p₂.1 := by
          by_contra hne
          exact hC.2.2.1 p₁.1 p₂.1 hne ((hpick_se p₁).trans (hEq' ▸ (hpick_se p₂).symm))
        cases p₁ with | mk i₁ b₁ =>
        cases p₂ with | mk i₂ b₂ =>
        dsimp only at hi; subst hi
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd hEq'.symm (hM.1.t0_ne _)
        · exact absurd hEq' (hM.1.t0_ne _)
        · rfl
      · rintro ⟨z', hz'⟩
        have hnot : ¬ M.SameFaceSide C f_keep (e.symm z').1 :=
          (hf_new_side_iff z').mp ((hf_new_face_iff z').mp hz')
        have hon : M.OnCycle C (e.symm z').1 := (e.symm z').2.resolve_left hnot
        obtain ⟨c, hc, hse⟩ := hon
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
        have hse_out : M.SameEdge (outFlag ⟨i, hi⟩) (e.symm z').1 := (hout_se ⟨i, hi⟩).symm.trans hse
        have hout_onC : M.OnCycle C (outFlag ⟨i, hi⟩) := ⟨C[i]'hi, List.getElem_mem hi, hout_se ⟨i, hi⟩⟩
        have ht2_out_side : M.SameFaceSide C f_keep (M.t2 (outFlag ⟨i, hi⟩)) := by
          rcases sfs_two_sides_of_onCycle hM.1 hχ hC hout_onC f_keep with hs | hs
          · exact absurd hs (hout_not ⟨i, hi⟩)
          · exact hs
        rcases (M.sameEdge_iff hM.1).mp hse_out with h | h | h | h
        · refine ⟨(⟨i, hi⟩, false), Subtype.ext ?_⟩
          show e ⟨outFlag ⟨i, hi⟩, _⟩ = z'
          rw [← e.apply_symm_apply z']; congr 1; exact Subtype.ext h.symm
        · refine ⟨(⟨i, hi⟩, true), Subtype.ext ?_⟩
          show e ⟨M.t0 (outFlag ⟨i, hi⟩), _⟩ = z'
          rw [← e.apply_symm_apply z']; congr 1; exact Subtype.ext h.symm
        · exact absurd (h ▸ ht2_out_side) hnot
        · exact absurd (h ▸ sfs_trans ht2_out_side (sameFaceSide_t0 _)) hnot
    rw [← Nat.card_congr (Equiv.ofBijective g hbij), Nat.card_prod, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  have hf_new_len : M'.faceLength f_new = C.length := by
    have h2 : Nat.card {z' : Fin M'.F // M'.SameFace f_new z'} = 2 * M'.faceLength f_new := by
      rw [← Nat.card_congr (Map.faceFlagsEquiv hM'.1 f_new), Nat.card_prod, Nat.card_fin,
        Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]; omega
    omega
  -- Check that `M'.faceStep^[k] f_new` (`k : Fin C.length`) are on `OnCycle C`, have pairwise
  -- distinct edges and pairwise distinct vertices.
  have hcorner_onC : ∀ k : Fin C.length, M.OnCycle C (e.symm (M'.faceStep^[k.1] f_new)).1 := by
    intro k
    have hsf : M'.SameFace f_new (M'.faceStep^[k.1] f_new) := M'.sameFace_faceStep_iterate f_new k.1
    have hnot := (hf_new_side_iff _).mp ((hf_new_face_iff _).mp hsf)
    exact (e.symm (M'.faceStep^[k.1] f_new)).2.resolve_left hnot
  have hcorner_se_inj : ∀ i j : Fin C.length, i ≠ j →
      ¬ M'.SameEdge (M'.faceStep^[i.1] f_new) (M'.faceStep^[j.1] f_new) := by
    intro i j hij hse
    have hi_ne_j : M'.faceStep^[i.1] f_new ≠ M'.faceStep^[j.1] f_new := fun h =>
      hij (Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (show i.1 < M'.faceLength f_new by rw [hf_new_len]; exact i.2)
        (show j.1 < M'.faceLength f_new by rw [hf_new_len]; exact j.2)).mp h))
    have hon_i : M'.toMap.OnCycle C' (M'.faceStep^[i.1] f_new) := by
      rw [← e.apply_symm_apply (M'.faceStep^[i.1] f_new)]
      exact (honC'_iff _).mpr (hcorner_onC i)
    have hs_i : M'.toMap.SameFaceSide C' f_new (M'.faceStep^[i.1] f_new) :=
      sameFaceSide_of_sameFace (M'.sameFace_faceStep_iterate f_new i.1)
    have hs_j : M'.toMap.SameFaceSide C' f_new (M'.faceStep^[j.1] f_new) :=
      sameFaceSide_of_sameFace (M'.sameFace_faceStep_iterate f_new j.1)
    rcases (M'.toMap.sameEdge_iff hM'.1).mp hse with h | h | h | h
    · exact hi_ne_j h.symm
    · exact hM'.1.not_sameFaceOrbit_t0 (M'.faceStep^[i.1] f_new)
        (h ▸ Map.sameFaceOrbit_trans (hM'.1.sameFaceOrbit_symm ⟨i.1, rfl⟩) ⟨j.1, rfl⟩)
    · exact not_sfs_t2_of_onCycle hM'.1 hχ' hC'_cyc hon_i (sfs_trans (sfs_symm hs_i) (h ▸ hs_j))
    · have hself : M'.toMap.SameFaceSide C' (M'.faceStep^[i.1] f_new) (M'.t2 (M'.faceStep^[i.1] f_new)) :=
        sfs_trans (sfs_symm hs_i) (sfs_trans (h ▸ hs_j) (sfs_symm (sameFaceSide_t0 _)))
      exact not_sfs_t2_of_onCycle hM'.1 hχ' hC'_cyc hon_i hself
  -- Vertex injectivity on `M'.faceStep^[k] f_new`.
  have hcorner_sv_inj : ∀ i j : Fin C.length, i ≠ j →
      ¬ M'.SameVertex (M'.faceStep^[i.1] f_new) (M'.faceStep^[j.1] f_new) := by
    intro i j hij hsv
    have hno_loop_C' : ∀ z : Fin M'.F, M'.toMap.OnCycle C' z → ¬ M'.SameVertex z (M'.t0 z) := by
      rintro z ⟨c', hc', hse⟩ hlp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hne_next : (⟨k, hk⟩ : Fin C'.length) ≠ ⟨(k + 1) % C'.length, Nat.mod_lt _ hC'_cyc.1⟩ := by
        intro h
        have hval : k = (k + 1) % C'.length := congrArg Fin.val h
        by_cases hlast : k + 1 < C'.length
        · rw [Nat.mod_eq_of_lt hlast] at hval; omega
        · have : k + 1 = C'.length := by omega
          rw [this, Nat.mod_self] at hval; omega
      have hcv : ¬ M'.SameVertex C'[k] (M'.t0 C'[k]) := fun h =>
        hC'_cyc.2.1 ⟨k, hk⟩ ⟨(k + 1) % C'.length, Nat.mod_lt _ hC'_cyc.1⟩ hne_next
          (h.trans (hC'_cyc.2.2.2 ⟨k, hk⟩))
      rcases (M'.toMap.sameEdge_iff hM'.1).mp hse with rfl | rfl | rfl | rfl
      · exact hcv hlp
      · exact hcv (by rw [hM'.1.t0_t0] at hlp; exact hlp.symm)
      · exact hcv ((M'.toMap.sameVertex_t2 _).trans (hlp.trans (by rw [hM'.1.t0_t2]; exact (M'.toMap.sameVertex_t2 _).symm)))
      · rw [hM'.1.t0_t0] at hlp
        exact hcv ((M'.toMap.sameVertex_t2 _).trans (hlp.symm.trans (by rw [hM'.1.t0_t2]; exact (M'.toMap.sameVertex_t2 _).symm)))
    -- Every `z'` on `C'` shares a vertex with a UNIQUE index `k : Fin C'.length` (either `C'[k]` or `C'[(k+1)%L]`),
    -- so at most 2 edges of `C'` touch any vertex!
    have hdeg2_C' : ∀ a b c : Fin M'.F, M'.toMap.OnCycle C' a → M'.toMap.OnCycle C' b → M'.toMap.OnCycle C' c →
        M'.SameVertex a b → M'.SameVertex a c →
        M'.SameEdge a b ∨ M'.SameEdge a c ∨ M'.SameEdge b c := by
      intro a b c ha hb hc hab hac
      have hidx_of : ∀ z : Fin M'.F, M'.toMap.OnCycle C' z →
          ∃ k : Fin C'.length, M'.SameVertex C'[k] z ∧
            (M'.SameEdge C'[k] z ∨ M'.SameEdge (C'[(k.1 + C'.length - 1) % C'.length]'(Nat.mod_lt _ hC'_cyc.1)) z) := by
        rintro z ⟨c', hc', hse⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
        rcases (M'.toMap.sameEdge_iff hM'.1).mp hse with rfl | rfl | rfl | rfl
        · exact ⟨⟨k, hk⟩, M'.sameVertex_refl _, Or.inl (M'.sameEdge_refl _)⟩
        · refine ⟨⟨(k + 1) % C'.length, Nat.mod_lt _ hC'_cyc.1⟩, (hC'_cyc.2.2.2 ⟨k, hk⟩).symm, Or.inr ?_⟩
          have hprev : ((k + 1) % C'.length + C'.length - 1) % C'.length = k := by
            by_cases hlast : k + 1 < C'.length
            · rw [Nat.mod_eq_of_lt hlast, show k + 1 + C'.length - 1 = k + C'.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · have : k + 1 = C'.length := by omega
              rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hprev]; exact M'.sameEdge_t0 _
        · exact ⟨⟨k, hk⟩, M'.sameVertex_t2 _, Or.inl (M'.sameEdge_t2 _)⟩
        · refine ⟨⟨(k + 1) % C'.length, Nat.mod_lt _ hC'_cyc.1⟩,
            (hC'_cyc.2.2.2 ⟨k, hk⟩).symm.trans (by rw [hM'.1.t0_t2]; exact M'.sameVertex_t2 _), Or.inr ?_⟩
          have hprev : ((k + 1) % C'.length + C'.length - 1) % C'.length = k := by
            by_cases hlast : k + 1 < C'.length
            · rw [Nat.mod_eq_of_lt hlast, show k + 1 + C'.length - 1 = k + C'.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hk]
            · have : k + 1 = C'.length := by omega
              rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hprev]; exact (M'.sameEdge_t2 _).trans (M'.sameEdge_t0 _)
      obtain ⟨ka, hka_v, hka_e⟩ := hidx_of a ha
      obtain ⟨kb, hkb_v, hkb_e⟩ := hidx_of b hb
      obtain ⟨kc, hkc_v, hkc_e⟩ := hidx_of c hc
      have hkab : ka = kb := by
        by_contra hne; exact hC'_cyc.2.1 ka kb hne (hka_v.trans (hab.trans hkb_v.symm))
      have hkac : ka = kc := by
        by_contra hne; exact hC'_cyc.2.1 ka kc hne (hka_v.trans (hac.trans hkc_v.symm))
      subst hkab; subst hkac
      rcases hka_e with ha1 | ha2 <;> rcases hkb_e with hb1 | hb2 <;> rcases hkc_e with hc1 | hc2
      · exact Or.inl (ha1.symm.trans hb1)
      · exact Or.inl (ha1.symm.trans hb1)
      · exact Or.inr (Or.inl (ha1.symm.trans hc1))
      · exact Or.inr (Or.inr (hb2.symm.trans hc2))
      · exact Or.inr (Or.inr (hb1.symm.trans hc1))
      · exact Or.inr (Or.inl (ha2.symm.trans hc2))
      · exact Or.inl (ha2.symm.trans hb2)
      · exact Or.inl (ha2.symm.trans hb2)
    let x := M'.faceStep^[i.1] f_new
    let y := M'.faceStep^[j.1] f_new
    let iprev : Fin C.length := ⟨(i.1 + C.length - 1) % C.length, Nat.mod_lt _ hC.1⟩
    let xp := M'.faceStep^[iprev.1] f_new
    have hstep_xp : M'.faceStep xp = x := by
      dsimp only [xp, x]
      rw [← Function.iterate_succ_apply' M'.faceStep]
      by_cases hi0 : i.1 = 0
      · have hip : iprev.1 = C.length - 1 := by
          dsimp only [iprev]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hip, show (C.length - 1).succ = C.length by omega, hi0, ← hf_new_len,
          M'.toMap.faceStep_iterate_faceLength f_new]
        rfl
      · have hip : iprev.1 = i.1 - 1 := by
          dsimp only [iprev]
          rw [show i.1 + C.length - 1 = (i.1 - 1) + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hip, show (i.1 - 1).succ = i.1 by omega]
    have ht0_xp : M'.t0 xp = M'.t1 x := by
      have : M'.t1 (M'.t0 xp) = x := hstep_xp
      rw [← this, hM'.1.t1_t1]
    have hx_onC' : M'.toMap.OnCycle C' x := by
      rw [← e.apply_symm_apply x]; exact (honC'_iff _).mpr (hcorner_onC i)
    have hy_onC' : M'.toMap.OnCycle C' y := by
      rw [← e.apply_symm_apply y]; exact (honC'_iff _).mpr (hcorner_onC j)
    have hxp_onC' : M'.toMap.OnCycle C' (M'.t1 x) := by
      rw [← ht0_xp]
      have hxp' : M'.toMap.OnCycle C' xp := by
        rw [← e.apply_symm_apply xp]; exact (honC'_iff _).mpr (hcorner_onC iprev)
      exact (onCycle_iff_of_sameEdge (M'.sameEdge_t0 xp)).mp hxp'
    have htri := hdeg2_C' x y (M'.t1 x) hx_onC' hy_onC' hxp_onC' hsv (M'.sameVertex_t1 x)
    rcases htri with hxy | hxxp | hyxp
    · exact hcorner_se_inj i j hij hxy
    · -- `SameEdge x (t1 x)`, hence `SameEdge x xp` -> `i = iprev` impossible since `2 ≤ C.length`!
      have hse_i_ip : M'.SameEdge x xp := hxxp.trans (ht0_xp ▸ (M'.sameEdge_t0 xp).symm)
      have hip_ne : i ≠ iprev := by
        intro h
        have hval : i.1 = (i.1 + C.length - 1) % C.length := congrArg Fin.val h
        by_cases hi0 : i.1 = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
        · rw [show i.1 + C.length - 1 = (i.1 - 1) + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hval; omega
      exact hcorner_se_inj i iprev hip_ne hse_i_ip
    · -- `SameEdge y (t1 x)`, hence `SameEdge y xp` -> `j = iprev`!
      have hse_j_ip : M'.SameEdge y xp := hyxp.trans (ht0_xp ▸ (M'.sameEdge_t0 xp).symm)
      have hj_eq : j = iprev := by
        by_contra hne; exact hcorner_se_inj j iprev hne hse_j_ip
      -- Then `y = xp`, so `t0 y = t1 x` has the same vertex as `x` AND `y`! That's a loop!
      have hy_eq : y = xp := by dsimp only [y, xp]; rw [hj_eq]
      exact hno_loop_C' y hy_onC' (hsv.symm.trans ((M'.sameVertex_t1 x).trans (by rw [← ht0_xp, ← hy_eq])))
  exact ⟨M', e, f_new, hM', hχ', hlab', ht0', ht2', hsv', hse', huntouched,
    hf_new_len, hcorner_onC, hcorner_sv_inj, hcorner_se_inj,
    fun f hf hsf => (hf_new_side_iff (e ⟨f, Or.inl hf⟩)).mp ((hf_new_face_iff _).mp hsf)
      (by rw [Equiv.symm_apply_apply]; exact hf)⟩

end

/-! ## Crosscut splitting a cycle disk on the sphere (Lemma 9.2) -/

private theorem eqvGen_first_exit {α : Type*} {r : α → α → Prop} {P : α → Prop}
    {a b : α} (h : Relation.EqvGen r a b) (ha : P a) (hb : ¬ P b) :
    ∃ x y, P x ∧ ¬ P y ∧ (r x y ∨ r y x) ∧
      Relation.EqvGen (fun u v => P u ∧ P v ∧ r u v) a x := by
  classical
  -- Induct on the path of symmetric steps.
  let sym (u v : α) : Prop := r u v ∨ r v u
  have hsym_rev : ∀ {u v : α}, Relation.ReflTransGen sym u v → Relation.ReflTransGen sym v u := by
    intro u v hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep.symm) ih
  have hrt_all : ∀ {u v : α}, Relation.EqvGen r u v → Relation.ReflTransGen sym u v := by
    intro u v huv
    induction huv with
    | refl _ => exact Relation.ReflTransGen.refl
    | rel _ _ hrel => exact Relation.ReflTransGen.single (Or.inl hrel)
    | symm _ _ _ ih => exact hsym_rev ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.ReflTransGen.trans ih1 ih2
  have hrt : Relation.ReflTransGen sym a b := hrt_all h
  have hwalk : ∀ {u v : α}, Relation.ReflTransGen sym u v → P u → ¬ P v →
      ∃ x y, P x ∧ ¬ P y ∧ sym x y ∧
        Relation.EqvGen (fun s t => P s ∧ P t ∧ r s t) u x := by
    intro u v hp
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => intro hu hnu; exact absurd hu hnu
    | @head u w hstep rest ih =>
      intro hu hnv
      by_cases hw : P w
      · obtain ⟨x, y, hx, hny, hxy, hpath⟩ := ih hw hnv
        have h1 : Relation.EqvGen (fun s t => P s ∧ P t ∧ r s t) u w := by
          rcases hstep with hr | hr
          · exact Relation.EqvGen.rel u w ⟨hu, hw, hr⟩
          · exact (Relation.EqvGen.rel w u ⟨hw, hu, hr⟩).symm
        exact ⟨x, y, hx, hny, hxy, Relation.EqvGen.trans _ w _ h1 hpath⟩
      · exact ⟨u, w, hu, hw, hstep, Relation.EqvGen.refl u⟩
  exact hwalk hrt ha hb

public section

/-- **Crosscut splitting theorem** (Lemma 9.2):
In a closed sphere map `M`, let `C` be a cycle separating `f_in` from `f_out`, and let `P` be a
nonempty simple path of flags off `C` inside `SameFaceSide C f_in` joining two distinct vertices
`C[a]` and `C[b]` of `C`, with all internal vertices off `C`. Then at least one of the two
subcycles formed by `P` and an arc of `C` is a cycle of length `≥ 2` using only edges of `C` and
`P`, still separating `f_in` from `f_out`, with strictly fewer flags on the `f_in`-side. -/
theorem Map.crosscut_splits_cycle_side {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C)
    {f_in f_out : Fin M.F} (hsep : ¬ M.SameFaceSide C f_in f_out)
    {a b : Fin C.length} (hab : a ≠ b)
    {P : List (Fin M.F)} (hP_ne : 0 < P.length)
    (hP_offC : ∀ p ∈ P, ¬ M.OnCycle C p)
    (hP_side : ∀ p ∈ P, M.SameFaceSide C f_in p)
    (hP_start : M.SameVertex (P[0]'hP_ne) C[a])
    (hP_end : M.SameVertex (M.t0 (P[P.length - 1]'(by omega))) C[b])
    (hP_chain : ∀ i : Fin (P.length - 1),
      M.SameVertex (M.t0 (P[i.1]'(by omega))) (P[i.1 + 1]'(by omega)))
    (hP_int_offC : ∀ i : Fin P.length, 0 < i.1 → ∀ c ∈ C, ¬ M.SameVertex P[i] c)
    (hP_vdist : ∀ i j : Fin P.length, i ≠ j → ¬ M.SameVertex P[i] P[j])
    (hP_edist : ∀ i j : Fin P.length, i ≠ j → ¬ M.SameEdge P[i] P[j]) :
    ∃ C' : List (Fin M.F),
      M.IsCycle C' ∧ 2 ≤ C'.length ∧
      (∀ c ∈ C', c ∈ C ∨ c ∈ P ∨ M.t0 c ∈ P) ∧
      ¬ M.SameFaceSide C' f_in f_out ∧
      Nat.card {z : Fin M.F // M.SameFaceSide C' f_in z} <
        Nat.card {z : Fin M.F // M.SameFaceSide C f_in z} := by
  classical
  -- Arcs of `C` from `a` to `b` (`A₁`) and from `b` to `a` (`A₂`).
  have hL_pos : 0 < C.length := hC.1
  have ha_lt : a.1 < C.length := a.2
  have hb_lt : b.1 < C.length := b.2
  have hab_val : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  let d1 : ℕ := (b.1 + C.length - a.1) % C.length
  let d2 : ℕ := (a.1 + C.length - b.1) % C.length
  have hd1_eq : d1 = if a.1 < b.1 then b.1 - a.1 else b.1 + C.length - a.1 := by
    dsimp only [d1]; split_ifs with h
    · rw [show b.1 + C.length - a.1 = (b.1 - a.1) + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hd2_eq : d2 = if b.1 < a.1 then a.1 - b.1 else a.1 + C.length - b.1 := by
    dsimp only [d2]; split_ifs with h
    · rw [show a.1 + C.length - b.1 = (a.1 - b.1) + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hd1_pos : 0 < d1 := by rw [hd1_eq]; split_ifs <;> omega
  have hd2_pos : 0 < d2 := by rw [hd2_eq]; split_ifs <;> omega
  have hd_sum : d1 + d2 = C.length := by rw [hd1_eq, hd2_eq]; split_ifs <;> omega
  have ha_d1 : (a.1 + d1) % C.length = b.1 := by
    rw [hd1_eq]; split_ifs with h
    · rw [show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt hb_lt]
    · rw [show a.1 + (b.1 + C.length - a.1) = b.1 + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hb_lt]
  have hb_d2 : (b.1 + d2) % C.length = a.1 := by
    rw [hd2_eq]; split_ifs with h
    · rw [show b.1 + (a.1 - b.1) = a.1 by omega, Nat.mod_eq_of_lt ha_lt]
    · rw [show b.1 + (a.1 + C.length - b.1) = a.1 + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt ha_lt]
  let L := C.length
  let A₁ : List (Fin M.F) := List.ofFn fun i : Fin d1 => C[(a.1 + i.1) % L]'(Nat.mod_lt _ hL_pos)
  let A₂ : List (Fin M.F) := List.ofFn fun i : Fin d2 => C[(b.1 + i.1) % L]'(Nat.mod_lt _ hL_pos)
  let Prev : List (Fin M.F) := List.ofFn fun i : Fin P.length => M.t0 (P[P.length - 1 - i.1]'(by omega))
  let C₁ : List (Fin M.F) := A₁ ++ Prev
  let C₂ : List (Fin M.F) := P ++ A₂
  have hA₁_len : A₁.length = d1 := by simp [A₁]
  have hA₂_len : A₂.length = d2 := by simp [A₂]
  have hPrev_len : Prev.length = P.length := by simp [Prev]
  have hC₁_len : C₁.length = d1 + P.length := by simp [C₁, hA₁_len, hPrev_len]
  have hC₂_len : C₂.length = P.length + d2 := by simp [C₂, hA₂_len]
  have hA₁_sub : ∀ c ∈ A₁, c ∈ C := by
    intro c hc; simp only [A₁, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; exact List.getElem_mem _
  have hA₂_sub : ∀ c ∈ A₂, c ∈ C := by
    intro c hc; simp only [A₂, List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; exact List.getElem_mem _
  have hA_disj : ∀ i : Fin d1, ∀ j : Fin d2, (a.1 + i.1) % L ≠ (b.1 + j.1) % L := by
    intro i j hEq
    have hi := i.2; have hj := j.2
    have hmod_inv : ∀ t < C.length, ((a.1 + t) % C.length + C.length - a.1) % C.length = t := by
      intro t ht
      by_cases hlt : a.1 + t < C.length
      · rw [Nat.mod_eq_of_lt hlt, show a.1 + t + C.length - a.1 = t + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      · have hm : (a.1 + t) % C.length = a.1 + t - C.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm, show a.1 + t - C.length + C.length - a.1 = t by omega, Nat.mod_eq_of_lt ht]
    have h1 := hmod_inv i.1 (by omega)
    have h2 : ((b.1 + j.1) % C.length + C.length - a.1) % C.length = d1 + j.1 := by
      have hbj : (b.1 + j.1) % C.length = (a.1 + (d1 + j.1)) % C.length := by
        rw [← ha_d1, Nat.mod_add_mod, Nat.add_assoc]
      rw [hbj]; exact hmod_inv (d1 + j.1) (by omega)
    dsimp only [L] at hEq; rw [hEq] at h1; omega
  have hA_cover : ∀ k : Fin L, (∃ i : Fin d1, (a.1 + i.1) % L = k.1) ∨
      (∃ j : Fin d2, (b.1 + j.1) % L = k.1) := by
    intro k
    have hk : k.1 < C.length := k.2
    let dist : ℕ := (k.1 + C.length - a.1) % C.length
    have hdist_eq : dist = if a.1 ≤ k.1 then k.1 - a.1 else k.1 + C.length - a.1 := by
      dsimp only [dist]; split_ifs with h
      · rw [show k.1 + C.length - a.1 = (k.1 - a.1) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    have hdist_lt : dist < C.length := by rw [hdist_eq]; split_ifs <;> omega
    have hka : (a.1 + dist) % C.length = k.1 := by
      rw [hdist_eq]; split_ifs with h
      · rw [show a.1 + (k.1 - a.1) = k.1 by omega, Nat.mod_eq_of_lt hk]
      · rw [show a.1 + (k.1 + C.length - a.1) = k.1 + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk]
    by_cases hd : dist < d1
    · exact Or.inl ⟨⟨dist, hd⟩, hka⟩
    · refine Or.inr ⟨⟨dist - d1, by omega⟩, ?_⟩
      show (b.1 + (dist - d1)) % C.length = k.1
      rw [← ha_d1, Nat.mod_add_mod, show a.1 + d1 + (dist - d1) = a.1 + dist by omega]
      exact hka
  -- Prove `M.IsCycle C₁` and `M.IsCycle C₂`.
  have hPrev_sv : ∀ i : Fin P.length,
      M.SameVertex (Prev[i.1]'(by omega))
        (if h : i.1 = 0 then C[b] else P[P.length - i.1]'(by omega)) := by
    intro i
    simp only [Prev, List.getElem_ofFn]
    split_ifs with h0
    · simpa [h0] using hP_end
    · have := hP_chain ⟨P.length - 1 - i.1, by omega⟩
      simpa [show P.length - 1 - i.1 + 1 = P.length - i.1 by omega] using this
  have hC₁_cyc : M.IsCycle C₁ := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi2 := i.2; have hj2 := j.2
      simp only [C₁, Fin.getElem_fin] at hsv
      by_cases hi : i.1 < d1 <;> by_cases hj : j.1 < d1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hsv
        simp only [A₁, List.getElem_ofFn] at hsv
        have hidx : (a.1 + i.1) % L = (a.1 + j.1) % L := by
          by_contra hne
          exact hC.2.1 ⟨(a.1 + i.1) % L, Nat.mod_lt _ hL_pos⟩ ⟨(a.1 + j.1) % L, Nat.mod_lt _ hL_pos⟩
            (fun h => hne (congrArg Fin.val h)) hsv
        have hlt : i.1 = j.1 := by
          have ha := a.2
          by_cases h1 : a.1 + i.1 < L <;> by_cases h2 : a.1 + j.1 < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
          · rw [Nat.mod_eq_of_lt h1, show a.1 + j.1 = (a.1 + j.1 - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [Nat.mod_eq_of_lt h2, show a.1 + i.1 = (a.1 + i.1 - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [show a.1 + i.1 = (a.1 + i.1 - L) + L by omega, show a.1 + j.1 = (a.1 + j.1 - L) + L by omega,
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
        exact hij (Fin.ext hlt)
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hsv
        simp only [A₁, List.getElem_ofFn, hA₁_len] at hsv
        have hpr := hPrev_sv ⟨j.1 - d1, by omega⟩
        split_ifs at hpr with hj0
        · have hidx : (a.1 + i.1) % L = b.1 := by
            by_contra hne
            exact hC.2.1 ⟨(a.1 + i.1) % L, Nat.mod_lt _ hL_pos⟩ b
              (fun h => hne (congrArg Fin.val h)) (hsv.trans hpr)
          exact hA_disj ⟨i.1, hi⟩ ⟨0, hd2_pos⟩
            (by show (a.1 + i.1) % C.length = (b.1 + 0) % C.length; rw [Nat.add_zero, Nat.mod_eq_of_lt hb_lt]; exact hidx)
        · dsimp only at hj0
          exact hP_int_offC ⟨P.length - (j.1 - d1), by omega⟩ (by dsimp; omega)
            (C[(a.1 + i.1) % L]'(Nat.mod_lt _ hL_pos)) (List.getElem_mem _) (hpr.symm.trans hsv.symm)
      · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hsv
        simp only [A₁, List.getElem_ofFn, hA₁_len] at hsv
        have hpr := hPrev_sv ⟨i.1 - d1, by omega⟩
        split_ifs at hpr with hi0
        · have hidx : (a.1 + j.1) % L = b.1 := by
            by_contra hne
            exact hC.2.1 ⟨(a.1 + j.1) % L, Nat.mod_lt _ hL_pos⟩ b
              (fun h => hne (congrArg Fin.val h)) (hsv.symm.trans hpr)
          exact hA_disj ⟨j.1, hj⟩ ⟨0, hd2_pos⟩
            (by show (a.1 + j.1) % C.length = (b.1 + 0) % C.length; rw [Nat.add_zero, Nat.mod_eq_of_lt hb_lt]; exact hidx)
        · dsimp only at hi0
          exact hP_int_offC ⟨P.length - (i.1 - d1), by omega⟩ (by dsimp; omega)
            (C[(a.1 + j.1) % L]'(Nat.mod_lt _ hL_pos)) (List.getElem_mem _) (hpr.symm.trans hsv)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hsv
        simp only [hA₁_len] at hsv
        have hpi := hPrev_sv ⟨i.1 - d1, by omega⟩
        have hpj := hPrev_sv ⟨j.1 - d1, by omega⟩
        split_ifs at hpi with hi0 <;> split_ifs at hpj with hj0
        · dsimp only at hi0 hj0; exact hij (Fin.ext (by omega))
        · dsimp only at hi0 hj0
          exact hP_int_offC ⟨P.length - (j.1 - d1), by omega⟩ (by dsimp; omega)
            C[b] (List.getElem_mem b.2) (hpj.symm.trans (hsv.symm.trans hpi))
        · dsimp only at hi0 hj0
          exact hP_int_offC ⟨P.length - (i.1 - d1), by omega⟩ (by dsimp; omega)
            C[b] (List.getElem_mem b.2) (hpi.symm.trans (hsv.trans hpj))
        · dsimp only at hi0 hj0
          exact hP_vdist ⟨P.length - (i.1 - d1), by omega⟩ ⟨P.length - (j.1 - d1), by omega⟩
            (by intro h; have := congrArg (fun x : Fin P.length => x.1) h; dsimp at this; exact hij (Fin.ext (by omega)))
            (hpi.symm.trans (hsv.trans hpj))
    · intro i j hij hse
      have hi2 := i.2; have hj2 := j.2
      simp only [C₁, Fin.getElem_fin] at hse
      by_cases hi : i.1 < d1 <;> by_cases hj : j.1 < d1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hse
        simp only [A₁, List.getElem_ofFn] at hse
        have hidx : (a.1 + i.1) % L = (a.1 + j.1) % L := by
          by_contra hne
          exact hC.2.2.1 ⟨(a.1 + i.1) % L, Nat.mod_lt _ hL_pos⟩ ⟨(a.1 + j.1) % L, Nat.mod_lt _ hL_pos⟩
            (fun h => hne (congrArg Fin.val h)) hse
        have ha := a.2
        have hlt : i.1 = j.1 := by
          by_cases h1 : a.1 + i.1 < L <;> by_cases h2 : a.1 + j.1 < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
          · rw [Nat.mod_eq_of_lt h1, show a.1 + j.1 = (a.1 + j.1 - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [Nat.mod_eq_of_lt h2, show a.1 + i.1 = (a.1 + i.1 - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [show a.1 + i.1 = (a.1 + i.1 - L) + L by omega, show a.1 + j.1 = (a.1 + j.1 - L) + L by omega,
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
        exact hij (Fin.ext hlt)
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hse
        simp only [A₁, Prev, List.getElem_ofFn, hA₁_len] at hse
        exact hP_offC _ (List.getElem_mem (by omega))
          ⟨_, List.getElem_mem _, hse.trans (M.sameEdge_t0 _).symm⟩
      · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hse
        simp only [A₁, Prev, List.getElem_ofFn, hA₁_len] at hse
        exact hP_offC _ (List.getElem_mem (by omega))
          ⟨_, List.getElem_mem _, hse.symm.trans (M.sameEdge_t0 _).symm⟩
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hse
        simp only [Prev, List.getElem_ofFn, hA₁_len] at hse
        exact hP_edist ⟨P.length - 1 - (i.1 - d1), by omega⟩ ⟨P.length - 1 - (j.1 - d1), by omega⟩
          (by intro h; have := congrArg (fun x : Fin P.length => x.1) h; dsimp at this; exact hij (Fin.ext (by omega)))
          ((M.sameEdge_t0 _).trans (hse.trans (M.sameEdge_t0 _).symm))
    · intro i
      have hi2 := i.2
      by_cases hi : i.1 < d1
      · have hstep := hC.2.2.2 ⟨(a.1 + i.1) % L, Nat.mod_lt _ hL_pos⟩
        have hnext_mod : ((a.1 + i.1) % C.length + 1) % C.length = (a.1 + (i.1 + 1)) % C.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simp only [Fin.getElem_fin, L, hnext_mod] at hstep
        have hcur : C₁[i] = C[(a.1 + i.1) % L]'(Nat.mod_lt _ hL_pos) := by
          simp only [C₁, Fin.getElem_fin, List.getElem_append_left (by omega : i.1 < A₁.length),
            A₁, List.getElem_ofFn]
        rw [hcur]
        by_cases hlast : i.1 + 1 < d1
        · have hm : (i.1 + 1) % C₁.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hnxt : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (by omega)) =
              C[(a.1 + (i.1 + 1)) % L]'(Nat.mod_lt _ hL_pos) := by
            simp only [hm, C₁, List.getElem_append_left (by omega : i.1 + 1 < A₁.length),
              A₁, List.getElem_ofFn]
          rw [hnxt]; exact hstep
        · have hid : i.1 + 1 = d1 := by omega
          have hm : (i.1 + 1) % C₁.length = d1 := by rw [hid]; exact Nat.mod_eq_of_lt (by omega)
          have hnxt : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (by omega)) =
              M.t0 (P[P.length - 1]'(by omega)) := by
            simp only [hm, C₁, List.getElem_append_right (by omega : A₁.length ≤ d1),
              hA₁_len, Nat.sub_self, Prev, List.getElem_ofFn, Nat.sub_zero]
          rw [hnxt]
          have hstep' : M.SameVertex (M.t0 (C[(a.1 + i.1) % L]'(Nat.mod_lt _ hL_pos))) C[b] := by
            simpa [hid, ha_d1, L] using hstep
          exact hstep'.trans hP_end.symm
      · have hcur : C₁[i] = M.t0 (P[P.length - 1 - (i.1 - d1)]'(by omega)) := by
          simp only [C₁, Fin.getElem_fin, List.getElem_append_right (by omega : A₁.length ≤ i.1),
            hA₁_len, Prev, List.getElem_ofFn]
        rw [hcur, hM.t0_t0]
        by_cases hlast : i.1 + 1 < C₁.length
        · have hm : (i.1 + 1) % C₁.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
          have hnxt : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (by omega)) =
              M.t0 (P[P.length - 1 - (i.1 + 1 - d1)]'(by omega)) := by
            simp only [hm, C₁, List.getElem_append_right (by omega : A₁.length ≤ i.1 + 1),
              hA₁_len, Prev, List.getElem_ofFn]
          rw [hnxt]
          have hch := (hP_chain ⟨P.length - 1 - (i.1 + 1 - d1), by omega⟩).symm
          have hidx_eq : P.length - 1 - (i.1 + 1 - d1) + 1 = P.length - 1 - (i.1 - d1) := by omega
          have hP_eq : P[P.length - 1 - (i.1 + 1 - d1) + 1]'(by omega) =
              P[P.length - 1 - (i.1 - d1)]'(by omega) := by congr 1
          rw [hP_eq] at hch
          exact hch
        · have hm : (i.1 + 1) % C₁.length = 0 := by
            have : i.1 + 1 = C₁.length := by omega
            rw [this, Nat.mod_self]
          have hnxt : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (by omega)) = C[a] := by
            simp only [hm, C₁, List.getElem_append_left (by omega : 0 < A₁.length),
              A₁, List.getElem_ofFn, Nat.add_zero, L, Nat.mod_eq_of_lt a.2, Fin.getElem_fin]
          rw [hnxt]
          have hzero : P.length - 1 - (i.1 - d1) = 0 := by omega
          simpa [hzero] using hP_start
  have hC₂_cyc : M.IsCycle C₂ := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi2 := i.2; have hj2 := j.2
      simp only [C₂, Fin.getElem_fin] at hsv
      by_cases hi : i.1 < P.length <;> by_cases hj : j.1 < P.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj] at hsv
        exact hP_vdist ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin P.length => x.1) h))) hsv
      · rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at hsv
        simp only [A₂, List.getElem_ofFn] at hsv
        by_cases hi0 : i.1 = 0
        · simp only [hi0] at hsv
          have hidx : a.1 = (b.1 + (j.1 - P.length)) % L := by
            by_contra hne
            exact hC.2.1 a ⟨(b.1 + (j.1 - P.length)) % L, Nat.mod_lt _ hL_pos⟩
              (fun h => hne (congrArg Fin.val h)) (hP_start.symm.trans hsv)
          exact hA_disj ⟨0, hd1_pos⟩ ⟨j.1 - P.length, by omega⟩
            (by show (a.1 + 0) % C.length = (b.1 + (j.1 - P.length)) % C.length; rw [Nat.add_zero, Nat.mod_eq_of_lt ha_lt]; exact hidx)
        · exact hP_int_offC ⟨i.1, hi⟩ (by dsimp; omega) _ (List.getElem_mem _) hsv
      · rw [List.getElem_append_right (by omega), List.getElem_append_left hj] at hsv
        simp only [A₂, List.getElem_ofFn] at hsv
        by_cases hj0 : j.1 = 0
        · simp only [hj0] at hsv
          have hidx : a.1 = (b.1 + (i.1 - P.length)) % L := by
            by_contra hne
            exact hC.2.1 a ⟨(b.1 + (i.1 - P.length)) % L, Nat.mod_lt _ hL_pos⟩
              (fun h => hne (congrArg Fin.val h)) (hP_start.symm.trans hsv.symm)
          exact hA_disj ⟨0, hd1_pos⟩ ⟨i.1 - P.length, by omega⟩
            (by show (a.1 + 0) % C.length = (b.1 + (i.1 - P.length)) % C.length; rw [Nat.add_zero, Nat.mod_eq_of_lt ha_lt]; exact hidx)
        · exact hP_int_offC ⟨j.1, hj⟩ (by dsimp; omega) _ (List.getElem_mem _) hsv.symm
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hsv
        simp only [A₂, List.getElem_ofFn] at hsv
        have hidx : (b.1 + (i.1 - P.length)) % L = (b.1 + (j.1 - P.length)) % L := by
          by_contra hne
          exact hC.2.1 ⟨(b.1 + (i.1 - P.length)) % L, Nat.mod_lt _ hL_pos⟩
            ⟨(b.1 + (j.1 - P.length)) % L, Nat.mod_lt _ hL_pos⟩
            (fun h => hne (congrArg Fin.val h)) hsv
        have hb := b.2
        have hlt : i.1 - P.length = j.1 - P.length := by
          by_cases h1 : b.1 + (i.1 - P.length) < L <;> by_cases h2 : b.1 + (j.1 - P.length) < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
          · rw [Nat.mod_eq_of_lt h1, show b.1 + (j.1 - P.length) = (b.1 + (j.1 - P.length) - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [Nat.mod_eq_of_lt h2, show b.1 + (i.1 - P.length) = (b.1 + (i.1 - P.length) - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [show b.1 + (i.1 - P.length) = (b.1 + (i.1 - P.length) - L) + L by omega,
              show b.1 + (j.1 - P.length) = (b.1 + (j.1 - P.length) - L) + L by omega,
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
        exact hij (Fin.ext (by omega))
    · intro i j hij hse
      have hi2 := i.2; have hj2 := j.2
      simp only [C₂, Fin.getElem_fin] at hse
      by_cases hi : i.1 < P.length <;> by_cases hj : j.1 < P.length
      · rw [List.getElem_append_left hi, List.getElem_append_left hj] at hse
        exact hP_edist ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin P.length => x.1) h))) hse
      · rw [List.getElem_append_left hi, List.getElem_append_right (by omega)] at hse
        simp only [A₂, List.getElem_ofFn] at hse
        exact hP_offC _ (List.getElem_mem hi) ⟨_, List.getElem_mem _, hse.symm⟩
      · rw [List.getElem_append_right (by omega), List.getElem_append_left hj] at hse
        simp only [A₂, List.getElem_ofFn] at hse
        exact hP_offC _ (List.getElem_mem hj) ⟨_, List.getElem_mem _, hse⟩
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hse
        simp only [A₂, List.getElem_ofFn] at hse
        have hidx : (b.1 + (i.1 - P.length)) % L = (b.1 + (j.1 - P.length)) % L := by
          by_contra hne
          exact hC.2.2.1 ⟨(b.1 + (i.1 - P.length)) % L, Nat.mod_lt _ hL_pos⟩
            ⟨(b.1 + (j.1 - P.length)) % L, Nat.mod_lt _ hL_pos⟩
            (fun h => hne (congrArg Fin.val h)) hse
        have hb := b.2
        have hlt : i.1 - P.length = j.1 - P.length := by
          by_cases h1 : b.1 + (i.1 - P.length) < L <;> by_cases h2 : b.1 + (j.1 - P.length) < L
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hidx; omega
          · rw [Nat.mod_eq_of_lt h1, show b.1 + (j.1 - P.length) = (b.1 + (j.1 - P.length) - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [Nat.mod_eq_of_lt h2, show b.1 + (i.1 - P.length) = (b.1 + (i.1 - P.length) - L) + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
          · rw [show b.1 + (i.1 - P.length) = (b.1 + (i.1 - P.length) - L) + L by omega,
              show b.1 + (j.1 - P.length) = (b.1 + (j.1 - P.length) - L) + L by omega,
              Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; omega
        exact hij (Fin.ext (by omega))
    · intro i
      have hi2 := i.2
      by_cases hi : i.1 < P.length
      · have hcur : C₂[i] = P[i.1]'hi := by
          simp only [C₂, Fin.getElem_fin, List.getElem_append_left hi]
        rw [hcur]
        by_cases hlast : i.1 + 1 < P.length
        · have hm : (i.1 + 1) % C₂.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hnxt : C₂[(i.1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) = P[i.1 + 1]'hlast := by
            simp only [hm, C₂, List.getElem_append_left hlast]
          rw [hnxt]; exact hP_chain ⟨i.1, by omega⟩
        · have hm : (i.1 + 1) % C₂.length = P.length := by
            rw [show i.1 + 1 = P.length by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hnxt : C₂[(i.1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) = C[b] := by
            simp only [hm, C₂, List.getElem_append_right le_rfl, Nat.sub_self,
              A₂, List.getElem_ofFn, Nat.add_zero, L, Nat.mod_eq_of_lt b.2, Fin.getElem_fin]
          rw [hnxt]
          have hlast_eq : P[i.1]'hi = P[P.length - 1]'(by omega) := by congr 1; omega
          rw [hlast_eq]; exact hP_end
      · have hcur : C₂[i] = C[(b.1 + (i.1 - P.length)) % L]'(Nat.mod_lt _ hL_pos) := by
          simp only [C₂, Fin.getElem_fin, List.getElem_append_right (by omega : P.length ≤ i.1),
            A₂, List.getElem_ofFn]
        rw [hcur]
        have hstep := hC.2.2.2 ⟨(b.1 + (i.1 - P.length)) % L, Nat.mod_lt _ hL_pos⟩
        have hnext_mod : ((b.1 + (i.1 - P.length)) % C.length + 1) % C.length = (b.1 + (i.1 - P.length + 1)) % C.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simp only [Fin.getElem_fin, L, hnext_mod] at hstep
        by_cases hlast : i.1 + 1 < C₂.length
        · have hm : (i.1 + 1) % C₂.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
          have hnxt : C₂[(i.1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) =
              C[(b.1 + (i.1 - P.length + 1)) % L]'(Nat.mod_lt _ hL_pos) := by
            simp only [hm, C₂, List.getElem_append_right (by omega : P.length ≤ i.1 + 1),
              A₂, List.getElem_ofFn, show i.1 + 1 - P.length = i.1 - P.length + 1 by omega]
          rw [hnxt]; exact hstep
        · have hm : (i.1 + 1) % C₂.length = 0 := by
            have : i.1 + 1 = C₂.length := by omega
            rw [this, Nat.mod_self]
          have hnxt : C₂[(i.1 + 1) % C₂.length]'(Nat.mod_lt _ (by omega)) = P[0]'hP_ne := by
            simp only [hm, C₂, List.getElem_append_left hP_ne]
          rw [hnxt]
          have hid : i.1 - P.length + 1 = d2 := by omega
          have hstep' : M.SameVertex (M.t0 (C[(b.1 + (i.1 - P.length)) % L]'(Nat.mod_lt _ hL_pos))) C[a] := by
            simpa [hid, hb_d2, L] using hstep
          exact hstep'.trans hP_start.symm
  -- Helper: `S_out` (`SameFaceSide C f_out`) is completely disjoint from `OnCycle C₁` and `OnCycle C₂`
  -- except on `C` itself, so every `faceStepOff (OnCycle C)` step inside `S_out` is ALSO a
  -- `faceStepOff (OnCycle C₁)` AND `faceStepOff (OnCycle C₂)` step!
  have hP_not_out : ∀ z : Fin M.F, M.SameFaceSide C f_out z →
      (∀ p ∈ P, ¬ M.SameEdge p z) := by
    intro z hz p hp hse
    have hp_z := sameFaceSide_of_sameEdge_not_onCycle hM (hP_offC p hp) hse
    exact hsep (sfs_trans (hP_side p hp) (sfs_trans hp_z (sfs_symm hz)))
  have hS_out_in_C1 : ∀ z : Fin M.F, M.SameFaceSide C f_out z → M.SameFaceSide C₁ f_out z := by
    have hind : ∀ {u v : Fin M.F}, M.SameFaceSide C u v →
        M.SameFaceSide C f_out u → M.SameFaceSide C₁ u v := by
      intro u v huv
      induction huv with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm x y hxy ih => intro hy; exact sfs_symm (ih (sfs_trans hy (sfs_symm hxy)))
      | trans x y z hxy _ ih1 ih2 => intro hx; exact sfs_trans (ih1 hx) (ih2 (sfs_trans hx hxy))
      | rel x y hxy =>
        intro hx
        rcases hxy with hf | ⟨rfl, hnotC⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hf)
        · refine Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => ?_⟩)
          obtain ⟨c, hc, hse⟩ := hon
          rcases List.mem_append.mp hc with hcA | hcP
          · exact hnotC ⟨c, hA₁_sub c hcA, hse⟩
          · simp only [Prev, List.mem_ofFn] at hcP
            obtain ⟨i, rfl⟩ := hcP
            exact hP_not_out x hx _ (List.getElem_mem _) ((M.sameEdge_t0 _).trans hse)
    intro z hz; exact hind hz (Relation.EqvGen.refl _)
  have hS_out_in_C2 : ∀ z : Fin M.F, M.SameFaceSide C f_out z → M.SameFaceSide C₂ f_out z := by
    have hind : ∀ {u v : Fin M.F}, M.SameFaceSide C u v →
        M.SameFaceSide C f_out u → M.SameFaceSide C₂ u v := by
      intro u v huv
      induction huv with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm x y hxy ih => intro hy; exact sfs_symm (ih (sfs_trans hy (sfs_symm hxy)))
      | trans x y z hxy _ ih1 ih2 => intro hx; exact sfs_trans (ih1 hx) (ih2 (sfs_trans hx hxy))
      | rel x y hxy =>
        intro hx
        rcases hxy with hf | ⟨rfl, hnotC⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hf)
        · refine Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hon => ?_⟩)
          obtain ⟨c, hc, hse⟩ := hon
          rcases List.mem_append.mp hc with hcP | hcA
          · exact hP_not_out x hx c hcP hse
          · exact hnotC ⟨c, hA₂_sub c hcA, hse⟩
    intro z hz; exact hind hz (Relation.EqvGen.refl _)
  have hA₁_not_C₂ : ∀ c ∈ A₁, ¬ M.OnCycle C₂ c := by
    rintro c hc ⟨c', hc', hse⟩
    simp only [A₁, List.mem_ofFn] at hc
    obtain ⟨i, rfl⟩ := hc
    rcases List.mem_append.mp hc' with hcP | hcA₂
    · exact hP_offC c' hcP ⟨_, List.getElem_mem _, hse.symm⟩
    · simp only [A₂, List.mem_ofFn] at hcA₂
      obtain ⟨j, rfl⟩ := hcA₂
      exact hA_disj i j (by
        by_contra hne
        exact hC.2.2.1 ⟨(a.1 + i.1) % L, Nat.mod_lt _ hL_pos⟩ ⟨(b.1 + j.1) % L, Nat.mod_lt _ hL_pos⟩
          (fun h => hne (congrArg Fin.val h)) hse.symm)
  have hA₂_not_C₁ : ∀ c ∈ A₂, ¬ M.OnCycle C₁ c := by
    rintro c hc ⟨c', hc', hse⟩
    simp only [A₂, List.mem_ofFn] at hc
    obtain ⟨j, rfl⟩ := hc
    rcases List.mem_append.mp hc' with hcA₁ | hcP
    · simp only [A₁, List.mem_ofFn] at hcA₁
      obtain ⟨i, rfl⟩ := hcA₁
      exact hA_disj i j (by
        by_contra hne
        exact hC.2.2.1 ⟨(a.1 + i.1) % L, Nat.mod_lt _ hL_pos⟩ ⟨(b.1 + j.1) % L, Nat.mod_lt _ hL_pos⟩
          (fun h => hne (congrArg Fin.val h)) hse)
    · simp only [Prev, List.mem_ofFn] at hcP
      obtain ⟨i, rfl⟩ := hcP
      exact hP_offC _ (List.getElem_mem _) ⟨_, List.getElem_mem _, hse.symm.trans (M.sameEdge_t0 _).symm⟩
  -- Key step: `f_in` CANNOT be on the `f_out`-side of BOTH `C₁` and `C₂`!
  have hsfs_other : ∀ {z : Fin M.F}, ¬ M.SameFaceSide C f_in z → M.SameFaceSide C f_out z := by
    intro z hnz
    have htwo_C := Map.cycle_two_sides hM hχ hC
    have hc0 : C[0]'hC.1 ∈ C := List.getElem_mem hC.1
    rcases htwo_C.2.2 (C[0]'hC.1) hc0 f_in with h1 | h1 <;>
    rcases htwo_C.2.2 (C[0]'hC.1) hc0 f_out with h2 | h2 <;>
    rcases htwo_C.2.2 (C[0]'hC.1) hc0 z with h3 | h3
    · exact absurd (sfs_trans h1 (sfs_symm h2)) hsep
    · exact absurd (sfs_trans h1 (sfs_symm h2)) hsep
    · exact absurd (sfs_trans h1 (sfs_symm h3)) hnz
    · exact sfs_trans h2 (sfs_symm h3)
    · exact sfs_trans h2 (sfs_symm h3)
    · exact absurd (sfs_trans h1 (sfs_symm h3)) hnz
    · exact absurd (sfs_trans h1 (sfs_symm h2)) hsep
    · exact absurd (sfs_trans h1 (sfs_symm h2)) hsep
  have hsep_either : ¬ M.SameFaceSide C₁ f_in f_out ∨ ¬ M.SameFaceSide C₂ f_in f_out := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hs1, hs2⟩ := hboth
    obtain ⟨x₁, y₁, hx₁_in, hy₁_out, hstep₁, hpath₁⟩ :=
      eqvGen_first_exit (P := fun z => M.SameFaceSide C f_in z) hs1 (Relation.EqvGen.refl _) hsep
    obtain ⟨x₂, y₂, hx₂_in, hy₂_out, hstep₂, hpath₂⟩ :=
      eqvGen_first_exit (P := fun z => M.SameFaceSide C f_in z) hs2 (Relation.EqvGen.refl _) hsep
    have hcross_out : ∀ {C_i : List (Fin M.F)} {x y : Fin M.F},
        M.SameFaceSide C f_in x → ¬ M.SameFaceSide C f_in y →
        (M.faceStepOff (M.OnCycle C_i) x y ∨ M.faceStepOff (M.OnCycle C_i) y x) →
        y = M.t2 x ∧ M.OnCycle C x ∧ ¬ M.OnCycle C_i x ∧ M.SameFaceSide C f_out y := by
      intro C_i x y hx hny hst
      have hy_t2 : y = M.t2 x ∧ ¬ M.OnCycle C_i x := by
        rcases hst with (hf | ⟨rfl, hn⟩) | (hf | ⟨rfl, hn⟩)
        · exact absurd (sfs_trans hx (sameFaceSide_of_sameFace (Quot.sound hf))) hny
        · exact ⟨rfl, hn⟩
        · exact absurd (sfs_trans hx (sameFaceSide_of_sameFace (Quot.sound hf).symm)) hny
        · exact ⟨(hM.t2_t2 y).symm, fun hon => hn ((onCycle_iff_of_sameEdge (M.sameEdge_t2 y)).mpr hon)⟩
      have hx_onC : M.OnCycle C x := by
        by_contra hnotC; exact hny (sfs_trans hx (hy_t2.1 ▸ sameFaceSide_t2_of_not_onCycle hnotC))
      exact ⟨hy_t2.1, hx_onC, hy_t2.2, hsfs_other hny⟩
    obtain ⟨hy₁_t2, hx₁_onC, hx₁_notC₁, hy₁_s_out⟩ := hcross_out hx₁_in hy₁_out hstep₁
    obtain ⟨hy₂_t2, hx₂_onC, hx₂_notC₂, hy₂_s_out⟩ := hcross_out hx₂_in hy₂_out hstep₂
    have hx₂_onC₁ : M.OnCycle C₁ x₂ := by
      obtain ⟨c, hc, hse⟩ := hx₂_onC
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
      rcases hA_cover ⟨k, hk⟩ with ⟨i, hi⟩ | ⟨j, hj⟩
      · refine ⟨C₁[i.1]'(by omega), List.getElem_mem _, ?_⟩
        rw [show C₁[i.1]'(by omega) = C[(a.1 + i.1) % L]'(Nat.mod_lt _ hL_pos) by
          simp [C₁, A₁, List.getElem_append_left (by omega : i.1 < A₁.length)]]
        simpa [hi] using hse
      · exfalso
        apply hx₂_notC₂
        refine ⟨C₂[P.length + j.1]'(by omega), List.getElem_mem _, ?_⟩
        rw [show C₂[P.length + j.1]'(by omega) = C[(b.1 + j.1) % L]'(Nat.mod_lt _ hL_pos) by
          simp [C₂, A₂, List.getElem_append_right (by omega : P.length ≤ P.length + j.1)]]
        simpa [hj] using hse
    have hpath₂_in_C1 : M.SameFaceSide C₁ f_in x₂ := by
      refine hpath₂.mono fun u v ⟨hu_in, hv_in, huv⟩ => ?_
      rcases huv with hf | ⟨rfl, hnotC₂⟩
      · exact Or.inl hf
      · refine Or.inr ⟨rfl, fun hon₁ => ?_⟩
        obtain ⟨c, hc, hse⟩ := hon₁
        rcases List.mem_append.mp hc with hcA₁ | hcP
        · exact not_sfs_t2_of_onCycle hM hχ hC ⟨c, hA₁_sub c hcA₁, hse⟩
            (sfs_trans (sfs_symm hu_in) hv_in)
        · simp only [Prev, List.mem_ofFn] at hcP
          obtain ⟨i, rfl⟩ := hcP
          exact hnotC₂ ⟨P[P.length - 1 - i.1]'(by omega),
            List.mem_append_left _ (List.getElem_mem _), (M.sameEdge_t0 _).trans hse⟩
    have hpath₁_in_C1 : M.SameFaceSide C₁ f_in x₁ := hpath₁.mono fun _ _ h => h.2.2
    have hstep_x1y1 : M.SameFaceSide C₁ x₁ y₁ :=
      hy₁_t2 ▸ sameFaceSide_t2_of_not_onCycle hx₁_notC₁
    have hbridge : M.SameFaceSide C₁ x₂ (M.t2 x₂) :=
      sfs_trans (sfs_symm hpath₂_in_C1) (sfs_trans hpath₁_in_C1 (sfs_trans hstep_x1y1
        (sfs_trans (sfs_symm (hS_out_in_C1 y₁ hy₁_s_out)) (hy₂_t2 ▸ hS_out_in_C1 y₂ hy₂_s_out))))
    exact not_sfs_t2_of_onCycle hM hχ hC₁_cyc hx₂_onC₁ hbridge
  -- Helper: if `¬ SameFaceSide C_i f_in f_out`, then `SameFaceSide C_i f_in` is a STRICT subset
  -- of `SameFaceSide C f_in`!
  have hstrict : ∀ (C_i : List (Fin M.F))
      (hSout : ∀ z, M.SameFaceSide C f_out z → M.SameFaceSide C_i f_out z)
      (hmiss : ∃ c ∈ C, ¬ M.OnCycle C_i c)
      (hsep_i : ¬ M.SameFaceSide C_i f_in f_out),
      Nat.card {z : Fin M.F // M.SameFaceSide C_i f_in z} <
        Nat.card {z : Fin M.F // M.SameFaceSide C f_in z} := by
    intro C_i hSout ⟨cm, hcm, hcm_not⟩ hsep_i
    have htwo_C := Map.cycle_two_sides hM hχ hC
    have hsub : ∀ z, M.SameFaceSide C_i f_in z → M.SameFaceSide C f_in z := by
      intro z hz
      by_contra hnot
      exact hsep_i (sfs_trans hz (sfs_symm (hSout z (hsfs_other hnot))))
    have hex_wit : ∃ w : Fin M.F, M.SameFaceSide C f_in w ∧ ¬ M.SameFaceSide C_i f_in w := by
      rcases htwo_C.2.2 cm hcm f_in with h1 | h1 <;> rcases htwo_C.2.2 cm hcm f_out with h2 | h2
      · exact absurd (sfs_trans h1 (sfs_symm h2)) hsep
      · refine ⟨cm, h1, fun h => hsep_i (sfs_trans h (sfs_trans (sameFaceSide_t2_of_not_onCycle hcm_not) (sfs_symm (hSout _ h2))))⟩
      · refine ⟨M.t2 cm, h1, fun h => ?_⟩
        have hnot2 : ¬ M.OnCycle C_i (M.t2 cm) := fun hon => hcm_not ((onCycle_iff_of_sameEdge (M.sameEdge_t2 cm)).mpr hon)
        have hstep := sameFaceSide_t2_of_not_onCycle hnot2
        rw [hM.t2_t2] at hstep
        exact hsep_i (sfs_trans h (sfs_trans hstep (sfs_symm (hSout _ h2))))
      · exact absurd (sfs_trans h1 (sfs_symm h2)) hsep
    obtain ⟨w, hw_in, hw_not⟩ := hex_wit
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hsub z hz,
      fun hEq => hw_not ?_⟩
    have hw_mem : w ∈ Finset.univ.filter (fun z => M.SameFaceSide C f_in z) := by
      simp [hw_in]
    rw [← hEq] at hw_mem
    simpa using hw_mem
  rcases hsep_either with hsep1 | hsep2
  · refine ⟨C₁, hC₁_cyc, by omega, fun c hc => ?_, hsep1,
      hstrict C₁ hS_out_in_C1 ⟨C[b], List.getElem_mem b.2, hA₂_not_C₁ C[b] (by
        simp only [A₂, List.mem_ofFn]; exact ⟨⟨0, hd2_pos⟩, by simp [L, Nat.mod_eq_of_lt b.2]⟩)⟩ hsep1⟩
    rcases List.mem_append.mp hc with h | h
    · exact Or.inl (hA₁_sub c h)
    · simp only [Prev, List.mem_ofFn] at h
      obtain ⟨i, rfl⟩ := h
      exact Or.inr (Or.inr (by rw [hM.t0_t0]; exact List.getElem_mem _))
  · refine ⟨C₂, hC₂_cyc, by omega, fun c hc => ?_, hsep2,
      hstrict C₂ hS_out_in_C2 ⟨C[a], List.getElem_mem a.2, hA₁_not_C₂ C[a] (by
        simp only [A₁, List.mem_ofFn]; exact ⟨⟨0, hd1_pos⟩, by simp [L, Nat.mod_eq_of_lt a.2]⟩)⟩ hsep2⟩
    rcases List.mem_append.mp hc with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hA₂_sub c h)

end

/-! ## Drawing an non-vortex cell (`≤ 3` terminals) inside its face -/

private theorem addEdge_step_in_face {M : NodeMap} (hM : M.IsValid) {f₀ x y : Fin M.F}
    (hx_sf : M.SameFace f₀ x) (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    {u v : ℕ} (hu : M.lab x = some u) (hv : M.lab y = some v) :
    let M' := M.addEdge x y
    M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ w, M'.IsNode w ↔ M.IsNode w) ∧
    (∀ z, M'.lab (M.oldFlag z) = M.lab z) ∧
    (∀ z, M'.t0 (M.oldFlag z) = M.oldFlag (M.t0 z)) ∧
    (∀ z, M'.t2 (M.oldFlag z) = M.oldFlag (M.t2 z)) ∧
    (∀ a b, M'.SameVertex (M.oldFlag a) (M.oldFlag b) ↔ M.SameVertex a b) ∧
    (∀ a b, M'.SameEdge (M.oldFlag a) (M.oldFlag b) ↔ M.SameEdge a b) ∧
    (∀ z, ¬ M.SameFace f₀ z →
      M'.faceStep (M.oldFlag z) = M.oldFlag (M.faceStep z) ∧
      M'.faceLength (M.oldFlag z) = M.faceLength z ∧
      (∀ w, M'.SameFace (M.oldFlag z) (M.oldFlag w) ↔ M.SameFace z w) ∧
      (∀ ω, M.AppearsAround z ω → M'.AppearsAround (M.oldFlag z) ω)) ∧
    M'.lab M.newFlag2 = some u ∧
    M'.lab (M'.t0 M.newFlag2) = some v ∧
    (∀ z, ¬ M'.SameEdge M.newFlag2 (M.oldFlag z)) ∧
    (∀ z, ¬ M.SameFace f₀ z →
      ¬ M'.SameFace M.newFlag2 (M.oldFlag z) ∧
      ¬ M'.SameFace (M'.t2 M.newFlag2) (M.oldFlag z)) := by
  intro M'
  have hM' : M'.IsValid := M.addEdge_isValid hM hxy hne
  have hχ' : M'.eulerChar = M.eulerChar := M.addEdge_eulerChar hM hxy hne
  have hnodes' : ∀ w, M'.IsNode w ↔ M.IsNode w := M.addEdge_isNode_iff x y
  have hlab_old : ∀ z, M'.lab (M.oldFlag z) = M.lab z := fun z => by
    simp [M', Map.oldFlag, z.2]
  have ht0_old : ∀ z, M'.t0 (M.oldFlag z) = M.oldFlag (M.t0 z) := fun z => M.toMap.extT0_old z
  have ht2_old : ∀ z, M'.t2 (M.oldFlag z) = M.oldFlag (M.t2 z) := fun z => M.toMap.extT2_old z
  have hsv_old : ∀ a b, M'.SameVertex (M.oldFlag a) (M.oldFlag b) ↔ M.SameVertex a b :=
    fun _ _ => Map.sameVertex_addEdge_old_iff hM.1 hxy hne
  have hse_old : ∀ a b, M'.SameEdge (M.oldFlag a) (M.oldFlag b) ↔ M.SameEdge a b := by
    intro a b
    let cls : Fin M'.F → Option (Quot M.eStep) :=
      fun p => if hp : p.1 < M.F then some (Quot.mk M.eStep ⟨p.1, hp⟩) else none
    constructor
    · intro h
      have hinv : ∀ p q : Fin M'.F, M'.eStep p q → cls p = cls q := by
        intro p q hpq
        rcases hpq with rfl | rfl
        · rcases M.toMap.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [ht0_old w]; simp only [cls, Map.oldFlag, w.2, (M.t0 w).2, ↓reduceDIte]
            exact congrArg some (M.sameEdge_t0 w)
          · change cls M.newFlag0 = cls (M.toMap.extT0 M.newFlag0)
            rw [Map.extT0_new0]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.newFlag1 = cls (M.toMap.extT0 M.newFlag1)
            rw [Map.extT0_new1]; simp [cls, Map.newFlag0, Map.newFlag1]
          · change cls M.newFlag2 = cls (M.toMap.extT0 M.newFlag2)
            rw [Map.extT0_new2]; simp [cls, Map.newFlag2, Map.newFlag3]
          · change cls M.newFlag3 = cls (M.toMap.extT0 M.newFlag3)
            rw [Map.extT0_new3]; simp [cls, Map.newFlag2, Map.newFlag3]
        · rcases M.toMap.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [ht2_old w]; simp only [cls, Map.oldFlag, w.2, (M.t2 w).2, ↓reduceDIte]
            exact congrArg some (M.sameEdge_t2 w)
          · change cls M.newFlag0 = cls (M.toMap.extT2 M.newFlag0)
            rw [Map.extT2_new0]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag1 = cls (M.toMap.extT2 M.newFlag1)
            rw [Map.extT2_new1]; simp [cls, Map.newFlag1, Map.newFlag3]
          · change cls M.newFlag2 = cls (M.toMap.extT2 M.newFlag2)
            rw [Map.extT2_new2]; simp [cls, Map.newFlag0, Map.newFlag2]
          · change cls M.newFlag3 = cls (M.toMap.extT2 M.newFlag3)
            rw [Map.extT2_new3]; simp [cls, Map.newFlag1, Map.newFlag3]
      have hcls : ∀ {p q : Fin M'.F}, Relation.EqvGen M'.eStep p q → cls p = cls q := by
        intro p q hpq
        induction hpq with
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        | rel p q hpq => exact hinv p q hpq
      have heq := hcls (Map.sameEdge_iff_eqvGen.mp h)
      simp only [cls, Map.oldFlag, a.2, b.2, ↓reduceDIte, Option.some.injEq] at heq; exact heq
    · intro h
      have hmap : ∀ {p q : Fin M.F}, Relation.EqvGen M.eStep p q →
          Relation.EqvGen M'.eStep (M.oldFlag p) (M.oldFlag q) := by
        intro p q hpq
        induction hpq with
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
        | rel p q hpq =>
          rcases hpq with rfl | rfl
          · exact Relation.EqvGen.rel _ _ (Or.inl (ht0_old p).symm)
          · exact Relation.EqvGen.rel _ _ (Or.inr (ht2_old p).symm)
      exact Map.sameEdge_iff_eqvGen.mpr (hmap (Map.sameEdge_iff_eqvGen.mp h))
  have hnot_se_new : ∀ z, ¬ M'.SameEdge M.newFlag2 (M.oldFlag z) := by
    intro z h
    have hcls : ∀ {p q : Fin M'.F}, Relation.EqvGen M'.eStep p q →
        decide (p.1 < M.F) = decide (q.1 < M.F) := by
      intro p q hpq
      induction hpq with
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel p q hpq =>
        rcases hpq with rfl | rfl
        · rcases M.toMap.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [ht0_old w]; simp [Map.oldFlag, w.2, (M.t0 w).2]
          · change decide (M.newFlag0.1 < M.F) = decide ((M.toMap.extT0 M.newFlag0).1 < M.F)
            rw [Map.extT0_new0]; simp [Map.newFlag0, Map.newFlag1]
          · change decide (M.newFlag1.1 < M.F) = decide ((M.toMap.extT0 M.newFlag1).1 < M.F)
            rw [Map.extT0_new1]; simp [Map.newFlag0, Map.newFlag1]
          · change decide (M.newFlag2.1 < M.F) = decide ((M.toMap.extT0 M.newFlag2).1 < M.F)
            rw [Map.extT0_new2]; simp [Map.newFlag2, Map.newFlag3]
          · change decide (M.newFlag3.1 < M.F) = decide ((M.toMap.extT0 M.newFlag3).1 < M.F)
            rw [Map.extT0_new3]; simp [Map.newFlag2, Map.newFlag3]
        · rcases M.toMap.cases_add4 p with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
          · rw [ht2_old w]; simp [Map.oldFlag, w.2, (M.t2 w).2]
          · change decide (M.newFlag0.1 < M.F) = decide ((M.toMap.extT2 M.newFlag0).1 < M.F)
            rw [Map.extT2_new0]; simp [Map.newFlag0, Map.newFlag2]
          · change decide (M.newFlag1.1 < M.F) = decide ((M.toMap.extT2 M.newFlag1).1 < M.F)
            rw [Map.extT2_new1]; simp [Map.newFlag1, Map.newFlag3]
          · change decide (M.newFlag2.1 < M.F) = decide ((M.toMap.extT2 M.newFlag2).1 < M.F)
            rw [Map.extT2_new2]; simp [Map.newFlag0, Map.newFlag2]
          · change decide (M.newFlag3.1 < M.F) = decide ((M.toMap.extT2 M.newFlag3).1 < M.F)
            rw [Map.extT2_new3]; simp [Map.newFlag1, Map.newFlag3]
    have heq := hcls (Map.sameEdge_iff_eqvGen.mp h)
    simp [Map.newFlag2, Map.oldFlag, z.2] at heq
  have hunt : ∀ z, ¬ M.SameFace f₀ z →
      M'.faceStep (M.oldFlag z) = M.oldFlag (M.faceStep z) ∧
      M'.faceLength (M.oldFlag z) = M.faceLength z ∧
      (∀ w, M'.SameFace (M.oldFlag z) (M.oldFlag w) ↔ M.SameFace z w) ∧
      (∀ ω, M.AppearsAround z ω → M'.AppearsAround (M.oldFlag z) ω) := by
    intro z hzf
    have hzx : ¬ M.SameFace x z := fun h => hzf (hx_sf.trans h)
    have hiter : ∀ n : ℕ, M'.faceStep^[n] (M.oldFlag z) = M.oldFlag (M.faceStep^[n] z) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih,
          Map.addEdge_faceStep_untouched hM.1 hxy (fun h => hzx (h.trans (M.sameFace_faceStep_iterate z n).symm)),
          Function.iterate_succ_apply']
    refine ⟨Map.addEdge_faceStep_untouched hM.1 hxy hzx,
      Map.addEdge_faceLength_untouched hM.1 hxy hzx, fun w => ?_,
      fun ω hω => M.addEdge_appearsAround_untouched hM.1 hxy hzx hω⟩
    constructor
    · intro hsf
      rcases (hM'.1.sameFace_iff_orbits).mp hsf with ⟨n, hn⟩ | horb
      · rw [hiter n] at hn
        have hw : M.faceStep^[n] z = w := Fin.ext (congrArg (fun q : Fin M'.F => q.1) hn)
        exact hw ▸ M.sameFace_faceStep_iterate z n
      · obtain ⟨n, hn⟩ := hM'.1.sameFaceOrbit_t0_iff.mp horb
        rw [hiter n, ht0_old w] at hn
        have hw : M.faceStep^[n] z = M.t0 w := Fin.ext (congrArg (fun q : Fin M'.F => q.1) hn)
        exact (M.sameFace_faceStep_iterate z n).trans (hw ▸ (M.sameFace_t0 w).symm)
    · intro hsf
      rcases (hM.1.sameFace_iff_orbits).mp hsf with ⟨n, rfl⟩ | horb
      · exact (hiter n) ▸ M'.sameFace_faceStep_iterate (M.oldFlag z) n
      · obtain ⟨n, hn⟩ := hM.1.sameFaceOrbit_t0_iff.mp horb
        have h1 : M'.faceStep^[n] (M.oldFlag z) = M'.t0 (M.oldFlag w) := by rw [hiter n, hn, ht0_old w]
        exact (M'.sameFace_faceStep_iterate (M.oldFlag z) n).trans (h1 ▸ (M'.sameFace_t0 (M.oldFlag w)).symm)
  have hlab_n2 : M'.lab M.newFlag2 = some u := by simp [M', Map.newFlag2, hu]
  have hlab_n3 : M'.lab (M'.t0 M.newFlag2) = some v := by
    change M'.lab (M.toMap.extT0 M.newFlag2) = some v
    rw [Map.extT0_new2]; simp [M', Map.newFlag3, hv]
  have hnew_not_unt : ∀ z, ¬ M.SameFace f₀ z →
      ¬ M'.SameFace M.newFlag2 (M.oldFlag z) ∧ ¬ M'.SameFace (M'.t2 M.newFlag2) (M.oldFlag z) := by
    intro z hzf
    have hzx : ¬ M.SameFace x z := fun h => hzf (hx_sf.trans h)
    have hzy : ¬ M.SameFace y z := fun h => hzx ((Map.IsClosed.sameFace_of_sameFaceOrbit hxy).trans h)
    have hsf_y2 : M'.SameFace (M.oldFlag y) M.newFlag2 :=
      (Map.addEdge_not_sameFace_left_right hM.1 hxy hne).2
    have hsf_x0 : M'.SameFace (M.oldFlag x) M.newFlag0 := by
      have h0 : M'.t1 (M.oldFlag x) = M.newFlag0 := by
        simp [M', NodeMap.addEdge, Map.addEdge, Map.oldFlag, Map.newFlag0, x.2]
      exact h0 ▸ M'.sameFace_t1 (M.oldFlag x)
    have ht2_n2 : M'.t2 M.newFlag2 = M.newFlag0 := M.toMap.extT2_new2
    refine ⟨fun h => hzy (((hunt z hzf).2.2.1 y).mp (hsf_y2.trans h).symm).symm,
      fun h => hzx (((hunt z hzf).2.2.1 x).mp (hsf_x0.trans (ht2_n2 ▸ h)).symm).symm⟩
  exact ⟨hM', hχ', hnodes', hlab_old, ht0_old, ht2_old, hsv_old, hse_old, hunt,
    hlab_n2, hlab_n3, hnot_se_new, hnew_not_unt⟩

public section

/-- **Drawing an non-vortex cell (`≤ 3` terminals) inside its face:**
Given a valid sphere `NodeMap` `M`, a face `f₀`, a nodup list `ports` of length at most `3`
appearing around `f₀`, and a list `es` of non-loop edges with both ends in `ports`, there is a
valid sphere `NodeMap` `M'` extending `M` via `emb : Fin M.F ↪ Fin M'.F` (leaving every face other
than `f₀` completely untouched) together with brand-new flags `fl : Fin es.length → Fin M'.F`
realizing every edge copy of `es` strictly inside `f₀`. -/
theorem NodeMap.drawOrdinaryCell {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {f₀ : Fin M.F} {ports : List ℕ} (hnd : ports.Nodup) (hlen : ports.length ≤ 3)
    (happ : M.AppearsAround f₀ ports)
    (es : List (ℕ × ℕ)) (hes : ∀ e ∈ es, e.1 ∈ ports ∧ e.2 ∈ ports ∧ e.1 ≠ e.2) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F) (fl : Fin es.length → Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = 2 ∧ (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z, M'.lab (emb z) = M.lab z) ∧
      (∀ z, M'.t0 (emb z) = emb (M.t0 z)) ∧
      (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
      (∀ a b, M'.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
      (∀ a b, M'.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
      (∀ z, ¬ M.SameFace f₀ z →
        M'.faceStep (emb z) = emb (M.faceStep z) ∧
        M'.faceLength (emb z) = M.faceLength z ∧
        (∀ w, M'.SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
        (∀ ω, M.AppearsAround z ω → M'.AppearsAround (emb z) ω)) ∧
      (∀ i j : Fin es.length, i ≠ j → ¬ M'.SameEdge (fl i) (fl j)) ∧
      (∀ i : Fin es.length, ∀ z : Fin M.F, ¬ M'.SameEdge (fl i) (emb z)) ∧
      (∀ i : Fin es.length,
        M'.lab (fl i) = some (es[i]).1 ∧ M'.lab (M'.t0 (fl i)) = some (es[i]).2) ∧
      (∀ i : Fin es.length, ∀ z : Fin M.F, ¬ M.SameFace f₀ z →
        ¬ M'.SameFace (fl i) (emb z) ∧ ¬ M'.SameFace (M'.t2 (fl i)) (emb z)) := by
  -- Step 1: Build a base extension `M_base` inside `f₀` containing one edge per distinct pair of `ports`.
  have hbase : ∃ (Mb : NodeMap) (eb : Fin M.F ↪ Fin Mb.F),
      Mb.IsValid ∧ Mb.eulerChar = 2 ∧ (∀ v, Mb.IsNode v ↔ M.IsNode v) ∧
      (∀ z, Mb.lab (eb z) = M.lab z) ∧
      (∀ z, Mb.t0 (eb z) = eb (M.t0 z)) ∧
      (∀ z, Mb.t2 (eb z) = eb (M.t2 z)) ∧
      (∀ a b, Mb.SameVertex (eb a) (eb b) ↔ M.SameVertex a b) ∧
      (∀ a b, Mb.SameEdge (eb a) (eb b) ↔ M.SameEdge a b) ∧
      (∀ z, ¬ M.SameFace f₀ z →
        Mb.faceStep (eb z) = eb (M.faceStep z) ∧
        Mb.faceLength (eb z) = M.faceLength z ∧
        (∀ w, Mb.SameFace (eb z) (eb w) ↔ M.SameFace z w) ∧
        (∀ ω, M.AppearsAround z ω → Mb.AppearsAround (eb z) ω)) ∧
      (∀ u ∈ ports, ∀ v ∈ ports, u ≠ v →
        ∃ q : Fin Mb.F, Mb.lab q = some u ∧ Mb.lab (Mb.t0 q) = some v ∧
          ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ Mb.SameFace q (eb z)) := by
    by_cases h01 : ports.length ≤ 1
    · refine ⟨M, Equiv.refl _ |>.toEmbedding, hM, hχ, fun _ => Iff.rfl, fun _ => rfl,
        fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl,
        fun _ _ => ⟨rfl, rfl, fun _ => Iff.rfl, fun _ h => h⟩, ?_⟩
      intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have : i = j := by omega
      subst this; exact absurd rfl huv
    · obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
      let x0 := M.faceStep^[pos ⟨0, by omega⟩] r
      let x1 := M.faceStep^[pos ⟨1, by omega⟩] r
      have hx0_sf : M.SameFace f₀ x0 := hfr.trans (M.sameFace_faceStep_iterate r _)
      have hpos01 : pos ⟨0, by omega⟩ < pos ⟨1, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (by omega))
      have hx01_orb : M.SameFaceOrbit x0 x1 :=
        ⟨pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩, by
          dsimp only [x0, x1]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hpos01)]⟩
      have hu01_ne : ports[0]'(by omega) ≠ ports[1]'(by omega) := fun h => by
        have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
      have hx01_ne : x0 ≠ x1 := fun h => hu01_ne (Option.some.inj
        ((hlab ⟨0, by omega⟩).symm.trans ((congrArg M.lab h).trans (hlab ⟨1, by omega⟩))))
      have hs1 := addEdge_step_in_face hM hx0_sf hx01_orb hx01_ne (hlab ⟨0, by omega⟩) (hlab ⟨1, by omega⟩)
      let M₁ := M.addEdge x0 x1
      let emb1 : Fin M.F ↪ Fin M₁.F := ⟨M.oldFlag, fun _ _ h => Fin.ext (congrArg (fun z : Fin M₁.F => z.1) h)⟩
      by_cases h2 : ports.length = 2
      · refine ⟨M₁, emb1, hs1.1, hs1.2.1.trans hχ, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2.1,
          hs1.2.2.2.2.2.1, hs1.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.1, ?_⟩
        intro u hu v hv huv
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
        have hij : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
          have : i ≠ j := fun h => huv (by subst h; rfl); omega
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨M.newFlag2, hs1.2.2.2.2.2.2.2.2.2.1, hs1.2.2.2.2.2.2.2.2.2.2.1,
            fun z hzf => (hs1.2.2.2.2.2.2.2.2.2.2.2.2 z hzf).1⟩
        · refine ⟨M₁.t0 M.newFlag2, hs1.2.2.2.2.2.2.2.2.2.2.1,
            by rw [hs1.1.1.t0_t0]; exact hs1.2.2.2.2.2.2.2.2.2.1, fun z hzf hsf => ?_⟩
          exact (hs1.2.2.2.2.2.2.2.2.2.2.2.2 z hzf).1 ((M₁.sameFace_t0 _).trans hsf)
      · have h3 : ports.length = 3 := by omega
        -- Track `x1`, `x2`, and `newFlag2` into the right subface of `M₁` via `addEdge_faceStep_prefix`.
        let x2 := M.faceStep^[pos ⟨2, by omega⟩] r
        have hpos12 : pos ⟨1, by omega⟩ < pos ⟨2, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (by omega))
        have hfl_x0 : M.faceLength x0 = M.faceLength r :=
          hM.1.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate r _)
        have hk1_lt : pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩ < M.faceLength x0 := by
          rw [hfl_x0]; have := hlt ⟨1, by omega⟩; omega
        have hk1_eq : M.faceStep^[pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩] x0 = x1 := by
          dsimp only [x0, x1]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hpos01)]
        have hpref1 := Map.addEdge_faceStep_prefix hM.1 hx01_orb hx01_ne hk1_lt hk1_eq
        let k2 := pos ⟨2, by omega⟩ - pos ⟨1, by omega⟩
        have hk2_le : k2 ≤ M.faceLength x0 - (pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩) - 1 := by
          rw [hfl_x0]; have := hlt ⟨2, by omega⟩; omega
        have hy1_to_x2 : M₁.faceStep^[k2] (M.oldFlag x1) = M.oldFlag x2 := by
          have := hpref1.2.2.2.1 k2 hk2_le
          have hidx : pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩ + k2 + pos ⟨0, by omega⟩ = pos ⟨2, by omega⟩ := by omega
          simpa [x0, x2, ← Function.iterate_add_apply, hidx] using this
        have hy1_to_n2 : M₁.faceStep^[M.faceLength x0 - (pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩)] (M.oldFlag x1) = M.newFlag2 :=
          hpref1.2.2.2.2.1
        have hu12_ne : ports[1]'(by omega) ≠ ports[2]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
        have hx12_ne : M.oldFlag x1 ≠ M.oldFlag x2 := fun h =>
          hu12_ne (Option.some.inj ((hlab ⟨1, by omega⟩).symm.trans
            ((congrArg M.lab (Fin.ext (congrArg (fun z : Fin M₁.F => z.1) h))).trans (hlab ⟨2, by omega⟩))))
        have hx12_orb : M₁.SameFaceOrbit (M.oldFlag x1) (M.oldFlag x2) := ⟨k2, hy1_to_x2⟩
        have hlab1_x1 : M₁.lab (M.oldFlag x1) = some (ports[1]'(by omega)) :=
          (hs1.2.2.2.1 x1).trans (hlab ⟨1, by omega⟩)
        have hlab1_x2 : M₁.lab (M.oldFlag x2) = some (ports[2]'(by omega)) :=
          (hs1.2.2.2.1 x2).trans (hlab ⟨2, by omega⟩)
        have hs2 := addEdge_step_in_face hs1.1 (M₁.sameFace_refl (M.oldFlag x1)) hx12_orb hx12_ne hlab1_x1 hlab1_x2
        let M₂ := M₁.addEdge (M.oldFlag x1) (M.oldFlag x2)
        -- Now track `oldFlag x2` to `newFlag2` into `M₂`!
        have hfl_y1 : M₁.faceLength (M.oldFlag x1) =
            M.faceLength x0 - (pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩) + 1 :=
          (Map.faceLength_addEdge hM.1 hx01_orb hx01_ne hk1_lt hk1_eq).2
        have hk2_lt : k2 < M₁.faceLength (M.oldFlag x1) := by rw [hfl_y1]; omega
        have hpref2 := Map.addEdge_faceStep_prefix hs1.1.1 hx12_orb hx12_ne hk2_lt hy1_to_x2
        let k3 := M.faceLength x0 - (pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩) - k2
        have hk3_le : k3 ≤ M₁.faceLength (M.oldFlag x1) - k2 - 1 := by rw [hfl_y1]; omega
        have hx2_to_n2 : M₂.faceStep^[k3] (M₁.oldFlag (M.oldFlag x2)) = M₁.oldFlag M.newFlag2 := by
          have h1 := hpref2.2.2.2.1 k3 hk3_le
          have hsum : k2 + k3 = M.faceLength x0 - (pos ⟨1, by omega⟩ - pos ⟨0, by omega⟩) := by omega
          rw [hsum, hy1_to_n2] at h1
          exact h1
        have hu20_ne : ports[2]'(by omega) ≠ ports[0]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
        have hlab2_x2 : M₂.lab (M₁.oldFlag (M.oldFlag x2)) = some (ports[2]'(by omega)) :=
          (hs2.2.2.2.1 _).trans hlab1_x2
        have hlab2_n2 : M₂.lab (M₁.oldFlag M.newFlag2) = some (ports[0]'(by omega)) :=
          (hs2.2.2.2.1 _).trans hs1.2.2.2.2.2.2.2.2.2.1
        have hx2n2_ne : M₁.oldFlag (M.oldFlag x2) ≠ M₁.oldFlag M.newFlag2 := fun h =>
          hu20_ne (Option.some.inj (hlab2_x2.symm.trans ((congrArg M₂.lab h).trans hlab2_n2)))
        have hx2n2_orb : M₂.SameFaceOrbit (M₁.oldFlag (M.oldFlag x2)) (M₁.oldFlag M.newFlag2) := ⟨k3, hx2_to_n2⟩
        have hs3 := addEdge_step_in_face hs2.1 (M₂.sameFace_refl _) hx2n2_orb hx2n2_ne hlab2_x2 hlab2_n2
        let M₃ := M₂.addEdge (M₁.oldFlag (M.oldFlag x2)) (M₁.oldFlag M.newFlag2)
        let emb3 : Fin M.F ↪ Fin M₃.F :=
          ⟨fun z => M₂.oldFlag (M₁.oldFlag (M.oldFlag z)),
           fun _ _ h => Fin.ext (congrArg (fun z : Fin M₃.F => z.1) h)⟩
        have hunt_f1 : ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₁.SameFace (M.oldFlag x1) (M.oldFlag z) := by
          intro z hzf hsf
          have hx1_sf : M.SameFace f₀ x1 := hx0_sf.trans (Map.IsClosed.sameFace_of_sameFaceOrbit hx01_orb)
          exact hzf (hx1_sf.trans (((hs1.2.2.2.2.2.2.2.2.1 z hzf).2.2.1 x1).mp hsf.symm).symm)
        have hunt_f2 : ∀ z : Fin M.F, ¬ M.SameFace f₀ z →
            ¬ M₂.SameFace (M₁.oldFlag (M.oldFlag x2)) (M₁.oldFlag (M.oldFlag z)) := by
          intro z hzf hsf
          have h12 : M₁.SameFace (M.oldFlag x1) (M.oldFlag x2) := Map.IsClosed.sameFace_of_sameFaceOrbit hx12_orb
          have hz_unt1 := hunt_f1 z hzf
          exact hz_unt1 (h12.trans (((hs2.2.2.2.2.2.2.2.2.1 (M.oldFlag z) hz_unt1).2.2.1 (M.oldFlag x2)).mp hsf.symm).symm)
        refine ⟨M₃, emb3, hs3.1, hs3.2.1.trans (hs2.2.1.trans (hs1.2.1.trans hχ)),
          fun v => (hs3.2.2.1 v).trans ((hs2.2.2.1 v).trans (hs1.2.2.1 v)),
          fun z => (hs3.2.2.2.1 _).trans ((hs2.2.2.2.1 _).trans (hs1.2.2.2.1 z)),
          fun z => by show M₃.t0 (M₂.oldFlag (M₁.oldFlag (M.oldFlag z))) = M₂.oldFlag (M₁.oldFlag (M.oldFlag (M.t0 z))); rw [hs3.2.2.2.2.1, hs2.2.2.2.2.1, hs1.2.2.2.2.1],
          fun z => by show M₃.t2 (M₂.oldFlag (M₁.oldFlag (M.oldFlag z))) = M₂.oldFlag (M₁.oldFlag (M.oldFlag (M.t2 z))); rw [hs3.2.2.2.2.2.1, hs2.2.2.2.2.2.1, hs1.2.2.2.2.2.1],
          fun a b => (hs3.2.2.2.2.2.2.1 _ _).trans ((hs2.2.2.2.2.2.2.1 _ _).trans (hs1.2.2.2.2.2.2.1 a b)),
          fun a b => (hs3.2.2.2.2.2.2.2.1 _ _).trans ((hs2.2.2.2.2.2.2.2.1 _ _).trans (hs1.2.2.2.2.2.2.2.1 a b)),
          fun z hzf => ?_, ?_⟩
        · have hz1 := hs1.2.2.2.2.2.2.2.2.1 z hzf
          have hz2 := hs2.2.2.2.2.2.2.2.2.1 (M.oldFlag z) (hunt_f1 z hzf)
          have hz3 := hs3.2.2.2.2.2.2.2.2.1 (M₁.oldFlag (M.oldFlag z)) (hunt_f2 z hzf)
          exact ⟨by show M₃.faceStep (M₂.oldFlag (M₁.oldFlag (M.oldFlag z))) = M₂.oldFlag (M₁.oldFlag (M.oldFlag (M.faceStep z))); rw [hz3.1, hz2.1, hz1.1],
            hz3.2.1.trans (hz2.2.1.trans hz1.2.1),
            fun w => (hz3.2.2.1 _).trans ((hz2.2.2.1 _).trans (hz1.2.2.1 w)),
            fun ω hω => hz3.2.2.2 ω (hz2.2.2.2 ω (hz1.2.2.2 ω hω))⟩
        · intro u hu v hv huv
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          have hij : i ≠ j := fun h => huv (by subst h; rfl)
          -- Helper to lift a flag `q` from `M₁` or `M₂` to `M₃`.
          have hlift1 : ∀ q : Fin M₁.F, (∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₁.SameFace q (M.oldFlag z)) →
              ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₃.SameFace (M₂.oldFlag (M₁.oldFlag q)) (emb3 z) := by
            intro q hq z hzf hsf
            have hz2 := (hs3.2.2.2.2.2.2.2.2.1 (M₁.oldFlag (M.oldFlag z)) (hunt_f2 z hzf)).2.2.1 (M₁.oldFlag q)
            have hz1 := (hs2.2.2.2.2.2.2.2.2.1 (M.oldFlag z) (hunt_f1 z hzf)).2.2.1 q
            exact hq z hzf (hz1.mp (hz2.mp hsf.symm)).symm
          have hlift2 : ∀ q : Fin M₂.F,
              (∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₂.SameFace q (M₁.oldFlag (M.oldFlag z))) →
              ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₃.SameFace (M₂.oldFlag q) (emb3 z) := by
            intro q hq z hzf hsf
            have hz2 := (hs3.2.2.2.2.2.2.2.2.1 (M₁.oldFlag (M.oldFlag z)) (hunt_f2 z hzf)).2.2.1 q
            exact hq z hzf (hz2.mp hsf.symm).symm
          -- Three edges: `q01` (terminals 0–1), `q12` (terminals 1–2), `q20` (terminals 2–0).
          have hq01 : ∃ q : Fin M₃.F, M₃.lab q = some (ports[0]'(by omega)) ∧
              M₃.lab (M₃.t0 q) = some (ports[1]'(by omega)) ∧
              ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₃.SameFace q (emb3 z) :=
            ⟨M₂.oldFlag (M₁.oldFlag M.newFlag2),
              (hs3.2.2.2.1 _).trans ((hs2.2.2.2.1 _).trans hs1.2.2.2.2.2.2.2.2.2.1),
              by rw [hs3.2.2.2.2.1, hs2.2.2.2.2.1]; exact (hs3.2.2.2.1 _).trans ((hs2.2.2.2.1 _).trans hs1.2.2.2.2.2.2.2.2.2.2.1),
              hlift1 M.newFlag2 (fun z hzf => (hs1.2.2.2.2.2.2.2.2.2.2.2.2 z hzf).1)⟩
          have hq12 : ∃ q : Fin M₃.F, M₃.lab q = some (ports[1]'(by omega)) ∧
              M₃.lab (M₃.t0 q) = some (ports[2]'(by omega)) ∧
              ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₃.SameFace q (emb3 z) :=
            ⟨M₂.oldFlag M₁.newFlag2,
              (hs3.2.2.2.1 _).trans hs2.2.2.2.2.2.2.2.2.2.1,
              by rw [hs3.2.2.2.2.1]; exact (hs3.2.2.2.1 _).trans hs2.2.2.2.2.2.2.2.2.2.2.1,
              hlift2 M₁.newFlag2 (fun z hzf => (hs2.2.2.2.2.2.2.2.2.2.2.2.2 (M.oldFlag z) (hunt_f1 z hzf)).1)⟩
          have hq20 : ∃ q : Fin M₃.F, M₃.lab q = some (ports[2]'(by omega)) ∧
              M₃.lab (M₃.t0 q) = some (ports[0]'(by omega)) ∧
              ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₃.SameFace q (emb3 z) :=
            ⟨M₂.newFlag2, hs3.2.2.2.2.2.2.2.2.2.1, hs3.2.2.2.2.2.2.2.2.2.2.1,
              fun z hzf => (hs3.2.2.2.2.2.2.2.2.2.2.2.2 (M₁.oldFlag (M.oldFlag z)) (hunt_f2 z hzf)).1⟩
          have hflip : ∀ {a b : ℕ}, (∃ q : Fin M₃.F, M₃.lab q = some a ∧ M₃.lab (M₃.t0 q) = some b ∧
              ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₃.SameFace q (emb3 z)) →
              ∃ q : Fin M₃.F, M₃.lab q = some b ∧ M₃.lab (M₃.t0 q) = some a ∧
              ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M₃.SameFace q (emb3 z) := by
            rintro a b ⟨q, h1, h2, h3⟩
            exact ⟨M₃.t0 q, h2, by rw [hs3.1.1.t0_t0]; exact h1,
              fun z hzf hsf => h3 z hzf ((M₃.sameFace_t0 q).trans hsf)⟩
          have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨
              (i = 2 ∧ j = 1) ∨ (i = 2 ∧ j = 0) ∨ (i = 0 ∧ j = 2) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hq01
          · exact hflip hq01
          · exact hq12
          · exact hflip hq12
          · exact hq20
          · exact hflip hq20
  obtain ⟨Mb, eb, hMb, hχb, hnodes_b, hlab_b, ht0_b, ht2_b, hsv_b, hse_b, hunt_b, hpair_b⟩ := hbase
  -- Step 2: By induction on `k ≤ es.length`, peel one brand-new parallel copy for each edge `es[k]`
  -- via `addEdge_step_in_face` along `(q, Mb.faceStep q)` (a bigon!).
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ es.length),
      ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F) (fl : Fin k → Fin M'.F),
        M'.IsValid ∧ M'.eulerChar = 2 ∧ (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
        (∀ z, M'.lab (emb z) = M.lab z) ∧
        (∀ z, M'.t0 (emb z) = emb (M.t0 z)) ∧
        (∀ z, M'.t2 (emb z) = emb (M.t2 z)) ∧
        (∀ a b, M'.SameVertex (emb a) (emb b) ↔ M.SameVertex a b) ∧
        (∀ a b, M'.SameEdge (emb a) (emb b) ↔ M.SameEdge a b) ∧
        (∀ z, ¬ M.SameFace f₀ z →
          M'.faceStep (emb z) = emb (M.faceStep z) ∧
          M'.faceLength (emb z) = M.faceLength z ∧
          (∀ w, M'.SameFace (emb z) (emb w) ↔ M.SameFace z w) ∧
          (∀ ω, M.AppearsAround z ω → M'.AppearsAround (emb z) ω)) ∧
        (∀ i j : Fin k, i ≠ j → ¬ M'.SameEdge (fl i) (fl j)) ∧
        (∀ i : Fin k, ∀ z : Fin M.F, ¬ M'.SameEdge (fl i) (emb z)) ∧
        (∀ i : Fin k,
          M'.lab (fl i) = some (es[i.1]'(by omega)).1 ∧
          M'.lab (M'.t0 (fl i)) = some (es[i.1]'(by omega)).2) ∧
        (∀ i : Fin k, ∀ z : Fin M.F, ¬ M.SameFace f₀ z →
          ¬ M'.SameFace (fl i) (emb z) ∧ ¬ M'.SameFace (M'.t2 (fl i)) (emb z)) ∧
        (∀ u ∈ ports, ∀ v ∈ ports, u ≠ v →
          ∃ q : Fin M'.F, M'.lab q = some u ∧ M'.lab (M'.t0 q) = some v ∧
            ∀ z : Fin M.F, ¬ M.SameFace f₀ z → ¬ M'.SameFace q (emb z)) by
    obtain ⟨M', emb, fl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _⟩ :=
      hrec es.length le_rfl
    exact ⟨M', emb, fl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨Mb, eb, Fin.elim0, hMb, hχb, hnodes_b, hlab_b, ht0_b, ht2_b, hsv_b, hse_b, hunt_b,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, hpair_b⟩
  | succ k ih =>
    intro hk
    obtain ⟨M', emb, fl, hM', hχ', hnodes', hlab', ht0', ht2', hsv', hse', hunt',
      hfl_inj, hfl_new, hfl_lab, hfl_unt, hpair'⟩ := ih (by omega)
    let e_cur := es[k]'hk
    obtain ⟨he1, he2, hene⟩ := hes e_cur (List.getElem_mem hk)
    obtain ⟨q, hq1, hq2, hq_unt⟩ := hpair' e_cur.1 he1 e_cur.2 he2 hene
    have hq_step_lab : M'.lab (M'.faceStep q) = some e_cur.2 := by
      unfold Map.faceStep; rw [(hM'.2.1 (M'.t0 q)).1]; exact hq2
    have hq_ne : q ≠ M'.faceStep q := fun h =>
      hene (Option.some.inj (hq1.symm.trans ((congrArg M'.lab h).trans hq_step_lab)))
    have hq_orb : M'.SameFaceOrbit q (M'.faceStep q) := ⟨1, rfl⟩
    have hst := addEdge_step_in_face hM' (M'.sameFace_refl q) hq_orb hq_ne hq1 hq_step_lab
    let M'' := M'.addEdge q (M'.faceStep q)
    let emb' : Fin M.F ↪ Fin M''.F :=
      emb.trans ⟨M'.oldFlag, fun _ _ h => Fin.ext (congrArg (fun z : Fin M''.F => z.1) h)⟩
    let fl' (i : Fin (k + 1)) : Fin M''.F :=
      if hi : i.1 < k then M'.oldFlag (fl ⟨i.1, hi⟩) else M'.newFlag2
    refine ⟨M'', emb', fl', hst.1, hst.2.1.trans hχ',
      fun v => (hst.2.2.1 v).trans (hnodes' v),
      fun z => (hst.2.2.2.1 _).trans (hlab' z),
      fun z => by show M''.t0 (M'.oldFlag (emb z)) = _; rw [hst.2.2.2.2.1, ht0' z]; rfl,
      fun z => by show M''.t2 (M'.oldFlag (emb z)) = _; rw [hst.2.2.2.2.2.1, ht2' z]; rfl,
      fun a b => (hst.2.2.2.2.2.2.1 _ _).trans (hsv' a b),
      fun a b => (hst.2.2.2.2.2.2.2.1 _ _).trans (hse' a b), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hzf
      have h1 := hunt' z hzf
      have h2 := hst.2.2.2.2.2.2.2.2.1 (emb z) (hq_unt z hzf)
      exact ⟨by show M''.faceStep (M'.oldFlag (emb z)) = M'.oldFlag (emb (M.faceStep z)); rw [h2.1, h1.1],
        h2.2.1.trans h1.2.1,
        fun w => (h2.2.2.1 (emb w)).trans (h1.2.2.1 w),
        fun ω hω => h2.2.2.2 ω (h1.2.2.2 ω hω)⟩
    · intro i j hij hse
      by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
      · simp only [fl', hi, hj, ↓reduceDIte] at hse
        exact hfl_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (congrArg (fun x : Fin k => x.1) h)))
          ((hst.2.2.2.2.2.2.2.1 _ _).mp hse)
      · simp only [fl', hi, hj, ↓reduceDIte] at hse
        exact hst.2.2.2.2.2.2.2.2.2.2.2.1 _ hse.symm
      · simp only [fl', hi, hj, ↓reduceDIte] at hse
        exact hst.2.2.2.2.2.2.2.2.2.2.2.1 _ hse
      · exact hij (Fin.ext (by omega))
    · intro i z hse
      by_cases hi : i.1 < k
      · simp only [fl', hi, ↓reduceDIte] at hse
        exact hfl_new ⟨i.1, hi⟩ z ((hst.2.2.2.2.2.2.2.1 _ _).mp hse)
      · simp only [fl', hi, ↓reduceDIte] at hse
        exact hst.2.2.2.2.2.2.2.2.2.2.2.1 (emb z) hse
    · intro i
      by_cases hi : i.1 < k
      · simp only [fl', hi, ↓reduceDIte]
        obtain ⟨h1, h2⟩ := hfl_lab ⟨i.1, hi⟩
        exact ⟨(hst.2.2.2.1 _).trans h1, by rw [hst.2.2.2.2.1]; exact (hst.2.2.2.1 _).trans h2⟩
      · have hik : i.1 = k := by omega
        simp only [fl', hi, ↓reduceDIte]
        have heq_es : es[i.1]'(by omega) = e_cur := by simp [e_cur, hik]
        rw [heq_es]
        exact ⟨hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1⟩
    · intro i z hzf
      by_cases hi : i.1 < k
      · simp only [fl', hi, ↓reduceDIte]
        have h2 := (hst.2.2.2.2.2.2.2.2.1 (emb z) (hq_unt z hzf)).2.2.1
        refine ⟨fun h => (hfl_unt ⟨i.1, hi⟩ z hzf).1 ((h2 _).mp h.symm).symm, fun h => ?_⟩
        rw [hst.2.2.2.2.2.1] at h
        exact (hfl_unt ⟨i.1, hi⟩ z hzf).2 ((h2 _).mp h.symm).symm
      · simp only [fl', hi, ↓reduceDIte]
        exact hst.2.2.2.2.2.2.2.2.2.2.2.2 (emb z) (hq_unt z hzf)
    · intro u hu v hv huv
      obtain ⟨p, hp1, hp2, hp_unt⟩ := hpair' u hu v hv huv
      refine ⟨M'.oldFlag p, (hst.2.2.2.1 p).trans hp1,
        by rw [hst.2.2.2.2.1]; exact (hst.2.2.2.1 _).trans hp2, fun z hzf hsf => ?_⟩
      have h2 := (hst.2.2.2.2.2.2.2.2.1 (emb z) (hq_unt z hzf)).2.2.1 p
      exact hp_unt z hzf (h2.mp hsf.symm).symm

end

end MinorDecomp
