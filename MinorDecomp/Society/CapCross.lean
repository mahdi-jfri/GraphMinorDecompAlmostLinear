module

public import MinorDecomp.Statement.Society
public import MinorDecomp.Society.Disk
public import MinorDecomp.Plane.NonAlternating
import MinorDecomp.Society.Peel
import MinorDecomp.Maps.Faces
import MinorDecomp.Maps.KeepSurface
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Cross paths and four disjoint vortex-to-boundary cycle segments (Lemma 8.7)

This file formalizes the cross-path separation step of **Lemma 8.7 (Lifting through terminal
partitions)** of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

> Let `H` be the distinguished cell graph and `C` its cyclic contact list. The contact list
> satisfies `|C| ≥ 4`, because a distinguished cell with at most three contacts could instead be
> treated as a non-vortex cell. … To see this, fix a cross in `J`. Each path uses an edge of `H`:
> a path avoiding `H` tracks a disk arc separating the other path's alternating ends. The open
> vortex lies on one side of that arc. Four disjoint end segments therefore link `C` to `Ω` outside
> `H` and transfer through the exchanges.

## Main results

* `add_chords_chain_in_face`: given any duplicate-free cyclic sublist `S` appearing around a face
  `f` of a valid `NodeMap` `M`, adds non-crossing chords inside `f` so that `M'.labVert {t | t ∈ S}`
  is connected in `M'.toMap.graph`, while preserving `IsValid`, `eulerChar`, nodes, all walks, and
  all other faces.
* `four_le_sites_of_not_hasOrdinaryRendition`: for a valid nonrural society `(J, Ω)` with a
  cylindrical rendition `R_J`, both `4 ≤ Ω.length` and `4 ≤ c_H.ports.length`.
* `cylindrical_cross_path_uses_center_edge`: in a cylindrical rendition `R_J` of a valid society
  `(J, Ω)`, every path of a proper cross must use an edge of the distinguished cell `c_H`.
* `cross_gives_four_disjoint_segments`: from a proper cross in `(J, Ω)` and a cylindrical
  rendition `R_J`, extracts four pairwise vertex-disjoint simple walks in `J` avoiding
  `c_H.edges` and `c_H.verts \ c_H.ports`, each joining a vertex of `c_H.ports` to a vertex of `Ω`.
-/

namespace MinorDecomp

/-! ## Section 1: Adding a chain of chords inside a face (`add_chords_chain_in_face`) -/

private theorem faceStep_iterate_t0' {M : Map} (hM : M.IsClosed) (x : Fin M.F) (n : ℕ) :
    ∃ k < M.faceLength x, M.faceStep^[n] (M.t0 x) = M.t0 (M.faceStep^[k] x) := by
  have hpos : 0 < M.faceLength x := hM.faceLength_pos x
  induction n with
  | zero => exact ⟨0, hpos, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, hjk⟩ := ih
    let j' := (j + M.faceLength x - 1) % M.faceLength x
    have hj' : j' < M.faceLength x := Nat.mod_lt _ hpos
    refine ⟨j', hj', ?_⟩
    rw [Function.iterate_succ_apply', hjk]
    change M.t1 (M.t0 (M.t0 (M.faceStep^[j] x))) = M.t0 (M.faceStep^[j'] x)
    rw [hM.t0_t0]
    have hstep : M.faceStep (M.faceStep^[j'] x) = M.faceStep^[j] x := by
      have hmul : ∀ q, M.faceStep^[M.faceLength x * q] x = x := by
        intro q; induction q with
        | zero => rfl
        | succ q ihq =>
          rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihq]
          exact M.faceStep_iterate_faceLength x
      have hmod : ∀ m, M.faceStep^[m] x = M.faceStep^[m % M.faceLength x] x := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m (M.faceLength x), add_comm]
        rw [Function.iterate_add_apply, hmul]
      rw [← Function.iterate_succ_apply' M.faceStep j' x, hmod (j' + 1)]
      congr 2; dsimp only [j']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show j + M.faceLength x - 1 + 1 = j + M.faceLength x by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    exact hM.t1_injective (by rw [hM.t1_t1]; exact hstep.symm)

private theorem addEdge_sameFace_untouched_iff' {M : Map} (hM : M.IsClosed) {x y f₀ f₁ : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y)
    (hf₀ : ¬ M.SameFace x f₀) :
    (M.addEdge x y).SameFace (M.oldFlag f₀) (M.oldFlag f₁) ↔ M.SameFace f₀ f₁ := by
  have hM' := Map.addEdge_isClosed hM hxy hne
  have hiter : ∀ n, (M.addEdge x y).faceStep^[n] (M.oldFlag f₀) = M.oldFlag (M.faceStep^[n] f₀) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact Map.addEdge_faceStep_untouched hM hxy (u := M.faceStep^[n] f₀)
        (fun h => hf₀ (h.trans (M.sameFace_faceStep_iterate f₀ n).symm))
  constructor
  · intro h
    rcases hM'.sameFace_iff_orbits.mp h with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [hiter n] at hn
      exact M.oldFlag_injective hn ▸ M.sameFace_faceStep_iterate f₀ n
    · obtain ⟨k, _, hk⟩ := faceStep_iterate_t0' hM' (M.oldFlag f₀) n
      rw [hk, hiter k] at hn
      change M.extT0 (M.oldFlag (M.faceStep^[k] f₀)) = M.oldFlag f₁ at hn
      rw [Map.extT0_old] at hn
      exact M.oldFlag_injective hn ▸ (M.sameFace_faceStep_iterate f₀ k).trans (M.sameFace_t0 _)
  · intro h
    rcases hM.sameFace_iff_orbits.mp h with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact hM'.sameFace_iff_orbits.mpr (Or.inl ⟨n, by rw [hiter n, hn]⟩)
    · obtain ⟨k, _, hk⟩ := faceStep_iterate_t0' hM f₀ n
      rw [hk] at hn
      have hsf_k : (M.addEdge x y).SameFace (M.oldFlag f₀) (M.oldFlag (M.faceStep^[k] f₀)) := by
        rw [← hiter k]; exact (M.addEdge x y).sameFace_faceStep_iterate _ k
      have hsf_t0 : (M.addEdge x y).SameFace (M.oldFlag (M.faceStep^[k] f₀)) (M.oldFlag f₁) := by
        rw [← hn, ← Map.extT0_old M]; exact (M.addEdge x y).sameFace_t0 _
      exact hsf_k.trans hsf_t0

private theorem addEdge_not_sameFace_of_untouched' {M : Map} (hM : M.IsClosed) {x y f₀ : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) (hf₀ : ¬ M.SameFace x f₀) :
    ¬ (M.addEdge x y).SameFace (M.oldFlag x) (M.oldFlag f₀) ∧
    ¬ (M.addEdge x y).SameFace (M.oldFlag y) (M.oldFlag f₀) := by
  constructor
  · intro h
    exact hf₀ ((addEdge_sameFace_untouched_iff' hM hxy hne hf₀).mp h.symm).symm
  · intro h
    have hxy_sf : M.SameFace x y := hM.sameFace_iff_orbits.mpr (Or.inl hxy)
    exact hf₀ (hxy_sf.trans ((addEdge_sameFace_untouched_iff' hM hxy hne hf₀).mp h.symm).symm)

private theorem addEdge_lift_walk_and_adj' {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hxy : M.SameFaceOrbit x y) (hne : x ≠ y) :
    let M' := M.addEdge x y
    (∀ u v : Fin M.F, M.toMap.graph.Adj (Quot.mk M.vStep u) (Quot.mk M.vStep v) →
      M'.toMap.graph.Adj (Quot.mk M'.vStep (M.oldFlag u)) (Quot.mk M'.vStep (M.oldFlag v))) ∧
    (∀ T : Set ℕ, ∀ u v : Fin M.F,
      (∃ w : M.toMap.graph.Walk (Quot.mk M.vStep u) (Quot.mk M.vStep v),
        ∀ q ∈ w.support, q ∈ M.labVert T) →
      ∃ w' : M'.toMap.graph.Walk (Quot.mk M'.vStep (M.oldFlag u)) (Quot.mk M'.vStep (M.oldFlag v)),
        ∀ q ∈ w'.support, q ∈ M'.labVert T) ∧
    (¬ M.SameVertex x y →
      M'.toMap.graph.Adj (Quot.mk M'.vStep (M.oldFlag x)) (Quot.mk M'.vStep (M.oldFlag y))) := by
  intro M'
  have hsv : ∀ u v : Fin M.F, M'.SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v :=
    fun u v => Map.sameVertex_addEdge_old_iff hM.1 hxy hne
  have hadj : ∀ u v : Fin M.F, M.toMap.graph.Adj (Quot.mk M.vStep u) (Quot.mk M.vStep v) →
      M'.toMap.graph.Adj (Quot.mk M'.vStep (M.oldFlag u)) (Quot.mk M'.vStep (M.oldFlag v)) := by
    intro u v ⟨hne_uv, e, he⟩
    have hne' : Quot.mk M'.vStep (M.oldFlag u) ≠ Quot.mk M'.vStep (M.oldFlag v) :=
      fun h => hne_uv ((hsv u v).mp h)
    refine ⟨hne', M.oldFlag e, ?_⟩
    have ht0 : M'.t0 (M.oldFlag e) = M.oldFlag (M.t0 e) := Map.extT0_old M.toMap e
    rw [ht0]
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(hsv e u).mpr h1, (hsv (M.t0 e) v).mpr h2⟩
    · exact Or.inr ⟨(hsv e v).mpr h1, (hsv (M.t0 e) u).mpr h2⟩
  refine ⟨hadj, fun T u v ⟨w, hw⟩ => ?_, fun hnsv => ?_⟩
  · let liftMap : Quot M.vStep → Quot M'.vStep :=
      Quot.lift (fun a => Quot.mk M'.vStep (M.oldFlag a)) fun a b hab =>
        (hsv a b).mpr (Quot.sound hab)
    have hhom : ∀ {p q : Quot M.vStep}, M.toMap.graph.Adj p q →
        M'.toMap.graph.Adj (liftMap p) (liftMap q) := by
      intro p q
      refine Quot.inductionOn p (fun a => Quot.inductionOn q (fun b => hadj a b))
    let hom : M.toMap.graph →g M'.toMap.graph := ⟨liftMap, hhom⟩
    refine ⟨w.map hom, fun q hq => ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨z, rfl, t, ht, hlab⟩ := hw p hp
    exact ⟨M.oldFlag z, rfl, t, ht, by simp [M', Map.oldFlag, z.2, hlab]⟩
  · have hne' : Quot.mk M'.vStep (M.oldFlag x) ≠ Quot.mk M'.vStep (M.oldFlag y) :=
      fun h => hnsv ((hsv x y).mp h)
    have h0x : M'.SameVertex M.newFlag0 (M.oldFlag x) := by
      have ht1 : M'.t1 M.newFlag0 = M.oldFlag x := Map.addEdge_t1_new0 M.toMap x y
      exact (M'.sameVertex_t1 M.newFlag0).trans (by rw [ht1])
    have h1y : M'.SameVertex (M'.t0 M.newFlag0) (M.oldFlag y) := by
      have ht0 : M'.t0 M.newFlag0 = M.newFlag1 := Map.extT0_new0 M.toMap
      have ht1 : M'.t1 M.newFlag1 = M.oldFlag (M.t1 y) := Map.addEdge_t1_new1 M.toMap x y
      rw [ht0]
      exact (M'.sameVertex_t1 M.newFlag1).trans (by rw [ht1]; exact (hsv _ _).mpr (M.sameVertex_t1 y).symm)
    exact ⟨hne', M.newFlag0, Or.inl ⟨h0x, h1y⟩⟩

public section

/-- Given a valid `NodeMap` `M` and a duplicate-free list `S` appearing in cyclic order around a
face `f`, adds non-crossing chords inside `f` to produce `M'` (preserving `IsValid`, `eulerChar`,
the node set, all existing walks, and all faces other than `f`) in which `M'.labVert {t | t ∈ S}`
is connected in `M'.toMap.graph`. -/
theorem add_chords_chain_in_face {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {S : List ℕ}
    (hnd : S.Nodup) (happ : M.AppearsAround f S) :
    ∃ (M' : NodeMap) (emb : Fin M.F ↪ Fin M'.F),
      M'.IsValid ∧ M'.eulerChar = M.eulerChar ∧ (∀ v, M'.IsNode v ↔ M.IsNode v) ∧
      (∀ z, M'.lab (emb z) = M.lab z) ∧
      (∀ f₀, ¬ M.SameFace f f₀ →
        (∀ f₁, M'.SameFace (emb f₀) (emb f₁) ↔ M.SameFace f₀ f₁) ∧
        (∀ ω, M.AppearsAround f₀ ω → M'.AppearsAround (emb f₀) ω)) ∧
      (∀ T : Set ℕ, ∀ u v : Fin M.F,
        (∃ w : M.toMap.graph.Walk (Quot.mk M.vStep u) (Quot.mk M.vStep v),
          ∀ q ∈ w.support, q ∈ M.labVert T) →
        ∃ w' : M'.toMap.graph.Walk (Quot.mk M'.vStep (emb u)) (Quot.mk M'.vStep (emb v)),
          ∀ q ∈ w'.support, q ∈ M'.labVert T) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∀ fu fv : Fin M'.F, M'.lab fu = some u → M'.lab fv = some v →
        ∃ w : M'.toMap.graph.Walk (Quot.mk M'.vStep fu) (Quot.mk M'.vStep fv),
          ∀ q ∈ w.support, q ∈ M'.labVert {t | t ∈ S}) := by
  induction S generalizing M f with
  | nil =>
    exact ⟨M, Function.Embedding.refl _, hM, rfl, fun _ => Iff.rfl, fun _ => rfl,
      fun _ _ => ⟨fun _ => Iff.rfl, fun _ h => h⟩, fun _ _ _ h => h, fun _ hu => by cases hu⟩
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨M, Function.Embedding.refl _, hM, rfl, fun _ => Iff.rfl, fun _ => rfl,
        fun _ _ => ⟨fun _ => Iff.rfl, fun _ h => h⟩, fun _ _ _ h => h, ?_⟩
      intro u hu v hv fu fv hfu hfv
      simp only [List.mem_singleton] at hu hv
      rw [hu] at hfu; rw [hv] at hfv
      have heq : Quot.mk M.vStep fu = Quot.mk M.vStep fv := hM.2.2 fu fv a hfu hfv
      rw [heq]
      exact ⟨SimpleGraph.Walk.nil, fun q hq => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
        exact ⟨fv, hq.symm, a, by simp, hfv⟩⟩
    | cons b tail =>
      obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
      have ha_ne_b : a ≠ b := by
        have h0 : a ∉ b :: tail := (List.nodup_cons.mp hnd).1
        exact fun h => h0 (h ▸ List.mem_cons_self)
      have hnd_bt : (b :: tail).Nodup := (List.nodup_cons.mp hnd).2
      let L := M.faceLength r
      let p0 := pos ⟨0, by simp⟩
      let p1 := pos ⟨1, by simp⟩
      have hp01 : p0 < p1 := hsm (Fin.mk_lt_mk.mpr (by omega))
      have hp1L : p1 < L := hlt ⟨1, by simp⟩
      let x := M.faceStep^[p0] r
      let y := M.faceStep^[p1] r
      have hfx : M.SameFace f x := hfr.trans (M.sameFace_faceStep_iterate r p0)
      have hfl_x : M.faceLength x = L := (hM.1.faceLength_eq_of_sameFace (M.sameFace_faceStep_iterate r p0))
      have hx_lab : M.lab x = some a := hlab ⟨0, by simp⟩
      have hy_lab : M.lab y = some b := hlab ⟨1, by simp⟩
      have hk_step : M.faceStep^[p1 - p0] x = y := by
        dsimp only [x, y]; rw [← Function.iterate_add_apply, show p1 - p0 + p0 = p1 by omega]
      have hxy : M.SameFaceOrbit x y := ⟨p1 - p0, hk_step⟩
      have hnsv : ¬ M.SameVertex x y := fun h =>
        ha_ne_b (Option.some.inj (hx_lab.symm.trans ((hM.lab_eq_of_sameVertex h).trans hy_lab)))
      have hne_xy : x ≠ y := fun h => hnsv (h ▸ M.sameVertex_refl x)
      let M₁ := M.addEdge x y
      have hM₁v : M₁.IsValid := M.addEdge_isValid hM hxy hne_xy
      have hM₁χ : M₁.eulerChar = M.eulerChar := M.addEdge_eulerChar hM hxy hne_xy
      have hM₁N : ∀ v, M₁.IsNode v ↔ M.IsNode v := M.addEdge_isNode_iff x y
      obtain ⟨_, hlift1, hadj_xy⟩ := addEdge_lift_walk_and_adj' hM hxy hne_xy
      have hadj_ab : M₁.toMap.graph.Adj (Quot.mk M₁.vStep (M.oldFlag x)) (Quot.mk M₁.vStep (M.oldFlag y)) :=
        hadj_xy hnsv
      have hfl_y1 : M₁.faceLength (M.oldFlag y) = L - (p1 - p0) + 1 := by
        have h := (Map.faceLength_addEdge hM.1 hxy hne_xy (by omega : p1 - p0 < M.faceLength x) hk_step).2
        rw [hfl_x] at h; exact h
      have hprefR := (Map.addEdge_faceStep_prefix hM.1 hxy hne_xy (by omega : p1 - p0 < M.faceLength x) hk_step).2.2.2.1
      have happ_bt : M₁.AppearsAround (M.oldFlag y) (b :: tail) := by
        have hle_p1 : ∀ i : Fin (b :: tail).length, p1 ≤ pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ := by
          intro i
          by_cases hi0 : i.1 = 0
          · have : (⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ : Fin (a :: b :: tail).length) = ⟨1, by simp⟩ :=
              Fin.ext (by simp [hi0])
            rw [this]
          · exact le_of_lt (hsm (Fin.mk_lt_mk.mpr (by omega)))
        refine ⟨M.oldFlag y, M₁.sameFace_refl _,
          fun i => pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ - p1,
          fun i j hij => ?_, fun i => ?_, fun i => ?_⟩
        · have h1 := hle_p1 i
          have h2 : i.1 < j.1 := hij
          have hlt_ij := hsm (show (⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ : Fin (a :: b :: tail).length) <
            ⟨j.1 + 1, by have := j.2; simp at this ⊢; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
          exact Nat.sub_lt_sub_right h1 hlt_ij
        · have hlt_i : pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ < L :=
            hlt ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩
          have h1 := hle_p1 i
          dsimp only; rw [hfl_y1]; omega
        · have h1 := hle_p1 i
          have hlt_i : pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ < L :=
            hlt ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩
          have hj_le : pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ - p1 ≤ M.faceLength x - (p1 - p0) - 1 := by
            rw [hfl_x]; omega
          rw [hprefR _ hj_le]
          have hstep_eq : M.faceStep^[p1 - p0 + (pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩ - p1)] x =
              M.faceStep^[pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩] r := by
            dsimp only [x]; rw [← Function.iterate_add_apply]; congr 2; omega
          rw [hstep_eq]
          simp only [M₁, Map.oldFlag, (M.faceStep^[pos ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩] r).2, ↓reduceDIte]
          exact hlab ⟨i.1 + 1, by have := i.2; simp at this ⊢; omega⟩
      obtain ⟨M₂, emb₂, hM₂v, hM₂χ, hM₂N, hlab₂, hunt₂, hlift₂, hconn₂⟩ :=
        ih hM₁v hnd_bt happ_bt
      let emb : Fin M.F ↪ Fin M₂.F := (⟨M.oldFlag, M.oldFlag_injective⟩ : Fin M.F ↪ Fin M₁.F).trans emb₂
      have hlab_emb : ∀ z, M₂.lab (emb z) = M.lab z := fun z =>
        (hlab₂ (M.oldFlag z)).trans (by simp [M₁, Map.oldFlag, z.2])
      have hlift_all : ∀ T : Set ℕ, ∀ u v : Fin M.F,
          (∃ w : M.toMap.graph.Walk (Quot.mk M.vStep u) (Quot.mk M.vStep v),
            ∀ q ∈ w.support, q ∈ M.labVert T) →
          ∃ w' : M₂.toMap.graph.Walk (Quot.mk M₂.vStep (emb u)) (Quot.mk M₂.vStep (emb v)),
            ∀ q ∈ w'.support, q ∈ M₂.labVert T := fun T u v hw =>
        hlift₂ T (M.oldFlag u) (M.oldFlag v) (hlift1 T u v hw)
      have hwalk_ab : ∃ w : M₂.toMap.graph.Walk (Quot.mk M₂.vStep (emb x)) (Quot.mk M₂.vStep (emb y)),
          ∀ q ∈ w.support, q ∈ M₂.labVert {t | t ∈ a :: b :: tail} := by
        apply hlift₂ {t | t ∈ a :: b :: tail} (M.oldFlag x) (M.oldFlag y)
        refine ⟨SimpleGraph.Walk.cons hadj_ab SimpleGraph.Walk.nil, fun q hq => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hq
        rcases hq with hq | hq
        · exact ⟨M.oldFlag x, hq.symm, a, by simp, by simp [M₁, Map.oldFlag, x.2, hx_lab]⟩
        · exact ⟨M.oldFlag y, hq.symm, b, by simp, by simp [M₁, Map.oldFlag, y.2, hy_lab]⟩
      refine ⟨M₂, emb, hM₂v, hM₂χ.trans hM₁χ, fun v => (hM₂N v).trans (hM₁N v),
        hlab_emb, fun f₀ hf₀ => ?_, hlift_all, fun u hu v hv fu fv hfu hfv => ?_⟩
      · have hnot_x : ¬ M.SameFace x f₀ := fun h => hf₀ (hfx.trans h)
        have hnot_y1 : ¬ M₁.SameFace (M.oldFlag y) (M.oldFlag f₀) :=
          (addEdge_not_sameFace_of_untouched' hM.1 hxy hne_xy hnot_x).2
        obtain ⟨hsf₂, happ₂⟩ := hunt₂ (M.oldFlag f₀) hnot_y1
        exact ⟨fun f₁ => (hsf₂ (M.oldFlag f₁)).trans (addEdge_sameFace_untouched_iff' hM.1 hxy hne_xy hnot_x),
          fun ω hω => happ₂ ω (M.addEdge_appearsAround_untouched hM.1 hxy hnot_x hω)⟩
      · have hsub : ∀ {q : Quot M₂.vStep}, q ∈ M₂.labVert {t | t ∈ b :: tail} →
            q ∈ M₂.labVert {t | t ∈ a :: b :: tail} := by
          rintro q ⟨z, rfl, t, ht, htz⟩
          exact ⟨z, rfl, t, List.mem_cons_of_mem a ht, htz⟩
        have hconn_bt : ∀ u' ∈ b :: tail, ∀ v' ∈ b :: tail, ∀ fu' fv' : Fin M₂.F,
            M₂.lab fu' = some u' → M₂.lab fv' = some v' →
            ∃ w : M₂.toMap.graph.Walk (Quot.mk M₂.vStep fu') (Quot.mk M₂.vStep fv'),
              ∀ q ∈ w.support, q ∈ M₂.labVert {t | t ∈ a :: b :: tail} := by
          intro u' hu' v' hv' fu' fv' hfu' hfv'
          obtain ⟨w, hw⟩ := hconn₂ u' hu' v' hv' fu' fv' hfu' hfv'
          exact ⟨w, fun q hq => hsub (hw q hq)⟩
        have hx_emb : M₂.lab (emb x) = some a := (hlab_emb x).trans hx_lab
        have hy_emb : M₂.lab (emb y) = some b := (hlab_emb y).trans hy_lab
        rcases List.mem_cons.mp hu with hua | hu' <;> rcases List.mem_cons.mp hv with hva | hv'
        · rw [hua] at hfu; rw [hva] at hfv
          have heq : Quot.mk M₂.vStep fu = Quot.mk M₂.vStep fv := hM₂v.2.2 fu fv a hfu hfv
          rw [heq]
          exact ⟨SimpleGraph.Walk.nil, fun q hq => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
            exact ⟨fv, hq.symm, a, by simp, hfv⟩⟩
        · rw [hua] at hfu
          obtain ⟨w1, hw1⟩ := hwalk_ab
          obtain ⟨w2, hw2⟩ := hconn_bt b List.mem_cons_self v hv' (emb y) fv hy_emb hfv
          have hq : Quot.mk M₂.vStep fu = Quot.mk M₂.vStep (emb x) := hM₂v.2.2 fu (emb x) a hfu hx_emb
          rw [hq]
          exact ⟨w1.append w2, fun q hq' => by
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hq'
            rcases hq' with h1 | h2
            · exact hw1 q h1
            · exact hw2 q (List.mem_of_mem_tail h2)⟩
        · rw [hva] at hfv
          obtain ⟨w1, hw1⟩ := hconn_bt u hu' b List.mem_cons_self fu (emb y) hfu hy_emb
          obtain ⟨w2, hw2⟩ := hwalk_ab
          have hq : Quot.mk M₂.vStep fv = Quot.mk M₂.vStep (emb x) := hM₂v.2.2 fv (emb x) a hfv hx_emb
          rw [hq]
          exact ⟨w1.append w2.reverse, fun q hq' => by
            rw [SimpleGraph.Walk.support_append, List.mem_append] at hq'
            rcases hq' with h1 | h2
            · exact hw1 q h1
            · have h2' := List.mem_of_mem_tail h2
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'; exact hw2 q h2'⟩
        · exact hconn_bt u hu' v hv' fu fv hfu hfv

end

/-! ## Section 2: Nonrural cylindrical renditions and cross-path separation -/

private theorem path_first_mem'' {P : Path} (hne : P.verts ≠ []) : P.first ∈ P.verts := by
  cases hv : P.verts with
  | nil => exact (hne hv).elim
  | cons a l => simp [Path.first, hv]

private theorem getLastD_eq_getLast'' (l : List ℕ) (d : ℕ) (hne : l ≠ []) :
    l.getLastD d = l.getLast hne := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => exact ih (List.cons_ne_nil b t')

private theorem path_last_mem'' {P : Path} (hne : P.verts ≠ []) : P.last ∈ P.verts := by
  unfold Path.last; rw [getLastD_eq_getLast'' _ _ hne]; exact List.getLast_mem hne

private theorem path_getElem_zero'' {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  rcases P with ⟨vs, es⟩
  cases vs with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

private theorem path_getElem_last'' {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  unfold Path.last; rw [getLastD_eq_getLast'' _ _ hne, List.getLast_eq_getElem]

/-- Two consecutive nodes along a path `P` (with no internal nodes between them) lie in the
terminals of a common cell `c` of `R` (the cell containing the first edge between them); moreover,
if `P` uses no edge of a given cell `c₀`, then `c` is a cell other than `c₀` (specifically its index
differs from `c₀`'s index). -/
private theorem consecutive_nodes_cell {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m})
    {i j : ℕ} (hij : i < j) (hj : j < P.verts.length)
    (hiN : R.map.IsNode (P.verts[i]'(by omega)))
    (hjN : R.map.IsNode (P.verts[j]'hj))
    (hmid : ∀ k (_ : i < k) (_ : k < j), ¬ R.map.IsNode (P.verts[k]'(by omega))) :
    ∃ idx : Fin R.cells.length,
      (∀ t (_ht : i ≤ t) (_ht' : t < j), P.edges[t]'(by have := hP.2.2.1; omega) ∈ R.cells[idx].edges) ∧
      P.verts[i]'(by omega) ∈ R.cells[idx].ports ∧
      P.verts[j]'hj ∈ R.cells[idx].ports := by
  have he_len : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hi_lt : i < P.edges.length := by omega
  obtain ⟨hei_m, _, hei_joins⟩ := hP.2.2.2.2 ⟨i, hi_lt⟩
  obtain ⟨idx, hidx_e, hidx_uniq⟩ := hR.2.2.2.2.2.2.2.2.1 (P.edges[i]'hi_lt) hei_m
  have hcell_all : ∀ t (ht : i ≤ t) (ht' : t < j),
      P.edges[t]'(by omega) ∈ R.cells[idx].edges ∧
      P.verts[t]'(by omega) ∈ R.cells[idx].verts ∧
      P.verts[t + 1]'(by omega) ∈ R.cells[idx].verts := by
    intro t ht ht'
    induction t with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      obtain ⟨_, he0_u, he0_v⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) _ hidx_e
      have h0d : P.verts.getD 0 0 = P.verts[0]'(by omega) := by simp [List.getD_eq_getElem?_getD, show 0 < P.verts.length by omega]
      have h1d : P.verts.getD 1 0 = P.verts[1]'(by omega) := by simp [List.getD_eq_getElem?_getD, show 1 < P.verts.length by omega]
      rw [h0d, h1d] at hei_joins
      rcases hei_joins with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨hidx_e, h1 ▸ he0_u, h2 ▸ he0_v⟩
      · exact ⟨hidx_e, h2 ▸ he0_v, h1 ▸ he0_u⟩
    | succ t iht =>
      by_cases hti : t + 1 = i
      · subst hti
        obtain ⟨_, hei_u, hei_v⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) _ hidx_e
        have h0d : P.verts.getD (t + 1) 0 = P.verts[t + 1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show t + 1 < P.verts.length by omega]
        have h1d : P.verts.getD (t + 1 + 1) 0 = P.verts[t + 1 + 1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show t + 1 + 1 < P.verts.length by omega]
        rw [h0d, h1d] at hei_joins
        rcases hei_joins with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨hidx_e, h1 ▸ hei_u, h2 ▸ hei_v⟩
        · exact ⟨hidx_e, h2 ▸ hei_v, h1 ▸ hei_u⟩
      · obtain ⟨_, _, hvt1⟩ := iht (by omega) (by omega)
        have ht1_notN : ¬ R.map.IsNode (P.verts[t + 1]'(by omega)) := hmid (t + 1) (by omega) (by omega)
        obtain ⟨het_m, _, het_joins⟩ := hP.2.2.2.2 ⟨t + 1, by omega⟩
        obtain ⟨idx', hidx'_e, _⟩ := hR.2.2.2.2.2.2.2.2.1 (P.edges[t + 1]'(by omega)) het_m
        obtain ⟨_, hu', hv'⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx'.2) _ hidx'_e
        have h0d : P.verts.getD (t + 1) 0 = P.verts[t + 1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show t + 1 < P.verts.length by omega]
        have h1d : P.verts.getD (t + 1 + 1) 0 = P.verts[t + 1 + 1]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, show t + 1 + 1 < P.verts.length by omega]
        rw [h0d, h1d] at het_joins
        have hmem_idx' : P.verts[t + 1]'(by omega) ∈ R.cells[idx'].verts ∧
            P.verts[t + 1 + 1]'(by omega) ∈ R.cells[idx'].verts := by
          rcases het_joins with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ hu', h2 ▸ hv'⟩
          · exact ⟨h2 ▸ hv', h1 ▸ hu'⟩
        have hidx_eq : idx' = idx := by
          by_contra hne
          exact ht1_notN (hR.2.2.2.2.2.2.2.2.2.2.2 idx' idx hne _ hmem_idx'.1 hvt1)
        subst hidx_eq
        exact ⟨hidx'_e, hmem_idx'.1, hmem_idx'.2⟩
  refine ⟨idx, fun t ht ht' => (hcell_all t ht ht').1, ?_, ?_⟩
  · exact hR.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) _ (hcell_all i (le_refl i) hij).2.1 hiN
  · have hlast := (hcell_all (j - 1) (by omega) (by omega)).2.2
    have hj_eq : j - 1 + 1 = j := by omega
    simp only [hj_eq] at hlast
    exact hR.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx.2) _ hlast hjN

/-- Helper: if `M.AppearsAround f l` and `p : ℕ → Bool`, then `M.AppearsAround f (l.filter p)`. -/
private theorem appearsAround_filter {M : NodeMap} {f : Fin M.F} {l : List ℕ}
    (happ : M.AppearsAround f l) (p : ℕ → Bool) :
    M.AppearsAround f (l.filter p) := by
  obtain ⟨r, hfr, pos, hsm, hlt, hlab⟩ := happ
  -- Map each index of `l.filter p` strictly monotonically into an index of `l`.
  have hsub : ∀ (xs : List ℕ), ∃ emb : Fin (xs.filter p).length → Fin xs.length,
      StrictMono emb ∧ ∀ i : Fin (xs.filter p).length, xs[emb i] = (xs.filter p)[i] := by
    intro xs
    induction xs with
    | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | cons x t ih =>
      obtain ⟨emb, hmono, heq⟩ := ih
      by_cases hx : p x = true
      · have hfilt : (x :: t).filter p = x :: t.filter p := by simp [hx]
        have hlen_f : ((x :: t).filter p).length = (t.filter p).length + 1 := by simp [hfilt]
        let emb' : Fin ((x :: t).filter p).length → Fin (x :: t).length := fun i =>
          if h0 : i.1 = 0 then ⟨0, by simp⟩
          else ⟨(emb ⟨i.1 - 1, by have := i.2; omega⟩).1 + 1, by
            have := (emb ⟨i.1 - 1, by have := i.2; omega⟩).2; simp only [List.length_cons]; omega⟩
        refine ⟨emb', fun i j hij => ?_, fun i => ?_⟩
        · dsimp only [emb']
          by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
          · exfalso; exact absurd (Fin.ext (by omega)) (ne_of_lt hij)
          · simp only [hi, hj, ↓reduceDIte]; exact Fin.mk_lt_mk.mpr (by omega)
          · exfalso; have : i.1 < j.1 := hij; omega
          · simp only [hi, hj, ↓reduceDIte]
            have hlt_ij : i.1 < j.1 := hij
            have hlt_e := hmono (show (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (t.filter p).length) <
              ⟨j.1 - 1, by have := j.2; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
            exact Fin.mk_lt_mk.mpr (by change (emb _).1 < (emb _).1 at hlt_e; omega)
        · dsimp only [emb']
          have hget_f : ((x :: t).filter p)[i] = (x :: t.filter p)[i.1]'(by have := i.2; simp only [List.length_cons]; omega) := by
            simp only [Fin.getElem_fin, hfilt]
          rw [hget_f]
          by_cases hi : i.1 = 0
          · simp only [hi, ↓reduceDIte, Fin.getElem_fin, List.getElem_cons_zero]
          · simp only [hi, ↓reduceDIte, Fin.getElem_fin, List.getElem_cons_succ]
            have h1 := heq ⟨i.1 - 1, by have := i.2; omega⟩
            simp only [Fin.getElem_fin] at h1
            rw [h1]
            obtain ⟨m, hm⟩ : ∃ m, i.1 = m + 1 := ⟨i.1 - 1, by omega⟩
            simp only [hm, Nat.add_sub_cancel, List.getElem_cons_succ]
      · have hx' : p x = false := Bool.eq_false_iff.mpr hx
        have hfilt : (x :: t).filter p = t.filter p := by simp [hx']
        have hlen_f : ((x :: t).filter p).length = (t.filter p).length := by simp [hfilt]
        let emb' : Fin ((x :: t).filter p).length → Fin (x :: t).length := fun i =>
          ⟨(emb ⟨i.1, by have := i.2; omega⟩).1 + 1, by
            have := (emb ⟨i.1, by have := i.2; omega⟩).2; simp only [List.length_cons]; omega⟩
        refine ⟨emb', fun i j hij => ?_, fun i => ?_⟩
        · dsimp only [emb']
          have hlt_e := hmono (show (⟨i.1, by have := i.2; omega⟩ : Fin (t.filter p).length) <
            ⟨j.1, by have := j.2; omega⟩ from Fin.mk_lt_mk.mpr hij)
          exact Fin.mk_lt_mk.mpr (by change (emb _).1 < (emb _).1 at hlt_e; omega)
        · dsimp only [emb']
          have hget_f : ((x :: t).filter p)[i] = (t.filter p)[i.1]'(by have := i.2; omega) := by
            simp only [Fin.getElem_fin, hfilt]
          rw [hget_f]
          exact heq ⟨i.1, by have := i.2; omega⟩
  obtain ⟨emb, hmono, heq⟩ := hsub l
  exact ⟨r, hfr, fun i => pos (emb i), fun _ _ hij => hsm (hmono hij),
    fun i => hlt (emb i), fun i => by rw [hlab (emb i), heq i]⟩

public section

/-- **Lemma 8.7:** For a valid nonrural society `(J, Ω)` with a cylindrical rendition
`R_J`, both `4 ≤ Ω.length` and `4 ≤ (R_J.cells[R_J.center]).ports.length`. -/
theorem four_le_sites_of_not_hasOrdinaryRendition {S : Society} (hS : S.IsValid)
    (hnonrural : ¬ S.HasOrdinaryRendition)
    {R : Rendition} (hR : R.IsRendition S) (hcyl : R.IsCylindrical) :
    4 ≤ S.sites.length ∧ 4 ≤ (R.cells[R.center]'hcyl.1).ports.length := by
  constructor
  · have hcr : S.HasProperCross := by
      by_contra hnc; exact hnonrural ((lemma_8_3_iff hS).mpr hnc)
    obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, _⟩ := hcr
    have h4 : ({P₁.first, P₁.last, P₂.first, P₂.last} : Finset ℕ).card = 4 := by
      have h1f := path_first_mem'' hP₁.1.1
      have h1l := path_last_mem'' hP₁.1.1
      have h2f := path_first_mem'' hP₂.1.1
      have h2l := path_last_mem'' hP₂.1.1
      have h13 : P₁.first ≠ P₂.first := fun h => hdisj P₁.first h1f (h ▸ h2f)
      have h14 : P₁.first ≠ P₂.last := fun h => hdisj P₁.first h1f (h ▸ h2l)
      have h23 : P₁.last ≠ P₂.first := fun h => hdisj P₁.last h1l (h ▸ h2f)
      have h24 : P₁.last ≠ P₂.last := fun h => hdisj P₁.last h1l (h ▸ h2l)
      rw [Finset.card_insert_of_notMem (by simp [hne1, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton]
    have hsub : ({P₁.first, P₁.last, P₂.first, P₂.last} : Finset ℕ) ⊆ S.sites.toFinset := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
    have := Finset.card_le_card hsub
    rw [h4, List.toFinset_card_of_nodup hS.2.1] at this
    exact this
  · by_contra hlt
    apply hnonrural
    refine ⟨R, hR, fun c hc => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
    by_cases hcent : idx = R.center
    · subst hcent; omega
    · exact hcyl.2 ⟨idx, hidx⟩ hcent

/-- **Lemma 8.7:** In a cylindrical rendition `R` of a valid society `S`, if
`(P₁, P₂)` is a proper cross of `S`, then `P₁` MUST use an edge of the distinguished cell
`c_H = R.cells[R.center]`. -/
theorem cylindrical_cross_path_uses_center_edge {S : Society} (_hS : S.IsValid)
    {R : Rendition} (hR : R.IsRendition S) (hcyl : R.IsCylindrical)
    {P₁ P₂ : Path}
    (hP₁ : P₁.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m})
    (hP₂ : P₂.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m})
    (hdisj : ∀ v ∈ P₁.verts, v ∉ P₂.verts)
    (hne1 : P₁.first ≠ P₁.last)
    (hf1 : P₁.first ∈ S.sites) (hl1 : P₁.last ∈ S.sites)
    (hf2 : P₂.first ∈ S.sites) (hl2 : P₂.last ∈ S.sites)
    (hcr : Crosses S.sites P₁.first P₁.last P₂.first P₂.last) :
    ∃ e ∈ P₁.edges, e ∈ (R.cells[R.center]'hcyl.1).edges := by
  classical
  by_contra hno_edge
  push Not at hno_edge
  obtain ⟨ho_lt, ho_app⟩ := hR.2.2.2.1
  let N₁ : Set ℕ := {v | v ∈ P₁.verts ∧ R.map.IsNode v}
  let N₂ : Set ℕ := {v | v ∈ P₂.verts ∧ R.map.IsNode v}
  have hN_disj : Disjoint N₁ N₂ := by
    rw [Set.disjoint_left]; intro v hv1 hv2; exact hdisj v hv1.1 hv2.1
  -- For every cell `idx`:
  -- * if `idx ≠ center`, `|ports| ≤ 3`, so at most one of `P₁, P₂` hits `≥ 2` terminals; pick that
  -- one.
  -- * if `idx = center`, `P₁` uses NO edge of `c_H`, so pick `c_H.ports.filter (· ∈ P₂.verts)`.
  let sideOf : Fin R.cells.length → List ℕ := fun idx =>
    if idx.1 = R.center then R.cells[idx].ports.filter (fun v => decide (v ∈ N₂))
    else
      let l1 := R.cells[idx].ports.filter (fun v => decide (v ∈ N₁))
      let l2 := R.cells[idx].ports.filter (fun v => decide (v ∈ N₂))
      if 2 ≤ l1.length then l1 else l2
  have hside_props : ∀ idx : Fin R.cells.length,
      (∀ v ∈ sideOf idx, v ∈ R.cells[idx].ports) ∧
      (sideOf idx).Nodup ∧
      (∀ hfc : R.cells[idx].face < R.map.F,
        R.map.AppearsAround ⟨R.cells[idx].face, hfc⟩ (sideOf idx)) ∧
      ((∀ v ∈ sideOf idx, v ∈ N₁) ∨ (∀ v ∈ sideOf idx, v ∈ N₂)) ∧
      (idx.1 ≠ R.center → ∀ u ∈ R.cells[idx].ports, ∀ v ∈ R.cells[idx].ports, u ≠ v →
        u ∈ N₁ → v ∈ N₁ → u ∈ sideOf idx ∧ v ∈ sideOf idx ∧ ∀ t ∈ sideOf idx, t ∈ N₁) ∧
      (∀ u ∈ R.cells[idx].ports, ∀ v ∈ R.cells[idx].ports, u ≠ v →
        u ∈ N₂ → v ∈ N₂ → u ∈ sideOf idx ∧ v ∈ sideOf idx ∧ ∀ t ∈ sideOf idx, t ∈ N₂) := by
    intro idx
    have hcmem : R.cells[idx] ∈ R.cells := List.getElem_mem idx.2
    obtain ⟨hc_nd, _, _, hfc, hc_app⟩ := hR.2.2.2.2.1 _ hcmem
    let l1 := R.cells[idx].ports.filter (fun v => decide (v ∈ N₁))
    let l2 := R.cells[idx].ports.filter (fun v => decide (v ∈ N₂))
    have hl1_nd : l1.Nodup := hc_nd.filter _
    have hl2_nd : l2.Nodup := hc_nd.filter _
    by_cases hcent : idx.1 = R.center
    · have hs : sideOf idx = l2 := by simp [sideOf, hcent, l2]
      refine ⟨fun v hv => (List.mem_filter.mp (hs ▸ hv)).1, hs ▸ hl2_nd,
        fun hfc' => by
          have : (⟨R.cells[idx].face, hfc'⟩ : Fin R.map.F) = ⟨R.cells[idx].face, hfc⟩ := Fin.ext rfl
          rw [this, hs]; exact appearsAround_filter hc_app _,
        Or.inr (fun v hv => by
          have hv2 : v ∈ l2 := hs ▸ hv
          exact of_decide_eq_true (List.mem_filter.mp hv2).2),
        fun hne => (hne hcent).elim,
        fun u hu v hv _ hu2 hv2 => ⟨hs ▸ List.mem_filter.mpr ⟨hu, decide_eq_true hu2⟩,
          hs ▸ List.mem_filter.mpr ⟨hv, decide_eq_true hv2⟩,
          fun t ht => by
            have ht2 : t ∈ l2 := hs ▸ ht
            exact of_decide_eq_true (List.mem_filter.mp ht2).2⟩⟩
    · have hle3 : R.cells[idx].ports.length ≤ 3 := hcyl.2 idx hcent
      have hnot_both : ¬ (2 ≤ l1.length ∧ 2 ≤ l2.length) := by
        rintro ⟨h1, h2⟩
        have hdisj_l : Disjoint l1.toFinset l2.toFinset := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1' := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv1)).2
          have h2' := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv2)).2
          exact Set.disjoint_left.mp hN_disj h1' h2'
        have hsub : l1.toFinset ∪ l2.toFinset ⊆ R.cells[idx].ports.toFinset := by
          intro v hv; rcases Finset.mem_union.mp hv with hv1 | hv2
          · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hv1)).1
          · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hv2)).1
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_l, List.toFinset_card_of_nodup hl1_nd,
          List.toFinset_card_of_nodup hl2_nd, List.toFinset_card_of_nodup hc_nd] at hcard
        omega
      have hs : sideOf idx = if 2 ≤ l1.length then l1 else l2 := by simp [sideOf, hcent, l1, l2]
      refine ⟨fun v hv => by rw [hs] at hv; split_ifs at hv <;> exact (List.mem_filter.mp hv).1,
        by rw [hs]; split_ifs <;> [exact hl1_nd; exact hl2_nd],
        fun hfc' => by
          have : (⟨R.cells[idx].face, hfc'⟩ : Fin R.map.F) = ⟨R.cells[idx].face, hfc⟩ := Fin.ext rfl
          rw [this, hs]; split_ifs <;> exact appearsAround_filter hc_app _,
        by rw [hs]; split_ifs
           · exact Or.inl (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2)
           · exact Or.inr (fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2),
        fun _ u hu v hv huv hu1 hv1 => ?_,
        fun u hu v hv huv hu2 hv2 => ?_⟩
      · have hul : u ∈ l1 := List.mem_filter.mpr ⟨hu, decide_eq_true hu1⟩
        have hvl : v ∈ l1 := List.mem_filter.mpr ⟨hv, decide_eq_true hv1⟩
        have hge2 : 2 ≤ l1.length := by
          have hsub : ({u, v} : Finset ℕ) ⊆ l1.toFinset := by
            intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
          have := Finset.card_le_card hsub
          rw [Finset.card_pair huv, List.toFinset_card_of_nodup hl1_nd] at this; exact this
        simp only [hs, hge2, ↓reduceIte]
        exact ⟨hul, hvl, fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2⟩
      · have hul : u ∈ l2 := List.mem_filter.mpr ⟨hu, decide_eq_true hu2⟩
        have hvl : v ∈ l2 := List.mem_filter.mpr ⟨hv, decide_eq_true hv2⟩
        have hge2 : 2 ≤ l2.length := by
          have hsub : ({u, v} : Finset ℕ) ⊆ l2.toFinset := by
            intro t ht; simp at ht; rcases ht with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
          have := Finset.card_le_card hsub
          rw [Finset.card_pair huv, List.toFinset_card_of_nodup hl2_nd] at this; exact this
        have hnot1 : ¬ 2 ≤ l1.length := fun h1 => hnot_both ⟨h1, hge2⟩
        simp only [hs, hnot1, ↓reduceIte]
        exact ⟨hul, hvl, fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2⟩
  -- Inductively add chord chains in the first `k` cells of `R.cells`.
  have hind : ∀ k ≤ R.cells.length,
      ∃ (M : NodeMap) (emb : Fin R.map.F ↪ Fin M.F),
        M.IsValid ∧ M.eulerChar = 2 ∧
        (∀ v, M.IsNode v ↔ R.map.IsNode v) ∧
        (∀ z : Fin R.map.F, M.lab (emb z) = R.map.lab z) ∧
        M.AppearsAround (emb ⟨R.outer, ho_lt⟩) S.sites ∧
        (∀ idx : Fin R.cells.length, k ≤ idx.1 →
          ∀ hfc : R.cells[idx].face < R.map.F,
            M.AppearsAround (emb ⟨R.cells[idx].face, hfc⟩) (sideOf idx) ∧
            ¬ M.SameFace (emb ⟨R.cells[idx].face, hfc⟩) (emb ⟨R.outer, ho_lt⟩) ∧
            ∀ idx' : Fin R.cells.length, k ≤ idx'.1 → idx ≠ idx' →
              ∀ hfc' : R.cells[idx'].face < R.map.F,
                ¬ M.SameFace (emb ⟨R.cells[idx].face, hfc⟩) (emb ⟨R.cells[idx'].face, hfc'⟩)) ∧
        (∀ idx : Fin R.cells.length, idx.1 < k →
          ∀ u ∈ sideOf idx, ∀ v ∈ sideOf idx,
            ∀ fu fv : Fin M.F, M.lab fu = some u → M.lab fv = some v →
              ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep fu) (Quot.mk M.vStep fv),
                ∀ q ∈ w.support, q ∈ M.labVert {t | t ∈ sideOf idx}) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨R.map, Function.Embedding.refl _, hR.1, hR.2.1, fun _ => Iff.rfl, fun _ => rfl,
        ho_app, ?_, fun _ h => by omega⟩
      intro idx _ hfc
      exact ⟨(hside_props idx).2.2.1 hfc, hR.2.2.2.2.2.1 _ (List.getElem_mem idx.2) hfc ho_lt,
        fun idx' _ hne hfc' => hR.2.2.2.2.2.2.1 idx idx' hne hfc hfc'⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, emb, hMv, hMχ, hMN, hlab, happ_out, hrem, hdone⟩ := ih (by omega)
      let idxk : Fin R.cells.length := ⟨k, hk⟩
      obtain ⟨_, _, _, hfc_k, _⟩ := hR.2.2.2.2.1 _ (List.getElem_mem idxk.2)
      obtain ⟨happ_k, hnot_out, hdist_k⟩ := hrem idxk le_rfl hfc_k
      obtain ⟨M', emb', hM'v, hM'χ, hM'N, hlab', hunt', hlift', hconn'⟩ :=
        add_chords_chain_in_face hMv (hside_props idxk).2.1 happ_k
      refine ⟨M', emb.trans emb', hM'v, hM'χ.trans hMχ,
        fun v => (hM'N v).trans (hMN v), fun z => (hlab' (emb z)).trans (hlab z),
        (hunt' _ hnot_out).2 _ happ_out, ?_, ?_⟩
      · intro idx hidx hfc
        have hne_ik : idxk ≠ idx := fun h => by subst h; simp [idxk] at hidx
        have hnot_i := hdist_k idx (by omega) hne_ik hfc
        obtain ⟨happ_i, hnot_iout, hdist_i⟩ := hrem idx (by omega) hfc
        refine ⟨(hunt' _ hnot_i).2 _ happ_i,
          fun hsf => hnot_iout (((hunt' _ hnot_i).1 _).mp hsf),
          fun idx' hidx' hne' hfc' hsf => hdist_i idx' (by omega) hne' hfc' (((hunt' _ hnot_i).1 _).mp hsf)⟩
      · intro idx hidx u hu v hv fu fv hfu hfv
        by_cases hik : idx.1 = k
        · have hEq : idx = idxk := Fin.ext hik
          subst hEq; exact hconn' u hu v hv fu fv hfu hfv
        · obtain ⟨fu0, hfu0⟩ := (hM'N u).mp ⟨fu, hfu⟩
          obtain ⟨fv0, hfv0⟩ := (hM'N v).mp ⟨fv, hfv⟩
          obtain ⟨w0, hw0⟩ := hdone idx (by omega) u hu v hv fu0 fv0 hfu0 hfv0
          obtain ⟨w1, hw1⟩ := hlift' {t | t ∈ sideOf idx} fu0 fv0 ⟨w0, hw0⟩
          rw [hM'v.2.2 fu (emb' fu0) u hfu ((hlab' fu0).trans hfu0),
            hM'v.2.2 fv (emb' fv0) v hfv ((hlab' fv0).trans hfv0)]
          exact ⟨w1, hw1⟩
  obtain ⟨M, emb, hMv, hMχ, hMN, _, happ_out, _, hdone⟩ := hind R.cells.length le_rfl
  have hK_disj : Disjoint (M.labVert N₁) (M.labVert N₂) := hMv.disjoint_labVert hN_disj
  have hpath_conn : ∀ (P : Path) (N : Set ℕ),
      P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m} →
      (∀ v, v ∈ N ↔ v ∈ P.verts ∧ R.map.IsNode v) →
      (∀ idx : Fin R.cells.length,
        (∃ e ∈ P.edges, e ∈ R.cells[idx].edges) →
        ∀ u ∈ R.cells[idx].ports, ∀ v ∈ R.cells[idx].ports, u ≠ v → u ∈ N → v ∈ N →
          u ∈ sideOf idx ∧ v ∈ sideOf idx ∧ ∀ t ∈ sideOf idx, t ∈ N) →
      ∀ u ∈ M.labVert N, ∀ v ∈ M.labVert N,
        ∃ w : M.toMap.graph.Walk u v, ∀ q ∈ w.support, q ∈ M.labVert N := by
    intro P N hP hN_iff hside_N
    have hstep_adj : ∀ {i j : ℕ} (hij : i < j) (hj : j < P.verts.length),
        R.map.IsNode (P.verts[i]'(by omega)) → R.map.IsNode (P.verts[j]'hj) →
        (∀ k (_ : i < k) (_ : k < j), ¬ R.map.IsNode (P.verts[k]'(by omega))) →
        ∀ fi fj : Fin M.F,
          M.lab fi = some (P.verts[i]'(by omega)) → M.lab fj = some (P.verts[j]'hj) →
          ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep fi) (Quot.mk M.vStep fj),
            ∀ q ∈ w.support, q ∈ M.labVert N := by
      intro i j hij hj hiN hjN hmid fi fj hfi hfj
      obtain ⟨idx, hedges, hip, hjp⟩ := consecutive_nodes_cell hR hP hij hj hiN hjN hmid
      have he_mem : ∃ e ∈ P.edges, e ∈ R.cells[idx].edges :=
        ⟨P.edges[i]'(by have := hP.2.2.1; omega), List.getElem_mem _, hedges i (le_refl i) hij⟩
      have hne_ij : P.verts[i]'(by omega) ≠ P.verts[j]'hj := fun h => by
        have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
      obtain ⟨his, hjs, hsubN⟩ := hside_N idx he_mem _ hip _ hjp hne_ij
        ((hN_iff _).mpr ⟨List.getElem_mem _, hiN⟩) ((hN_iff _).mpr ⟨List.getElem_mem _, hjN⟩)
      obtain ⟨w, hw⟩ := hdone idx idx.2 _ his _ hjs fi fj hfi hfj
      exact ⟨w, fun q hq => by
        obtain ⟨z, rfl, t, ht, hlt⟩ := hw q hq
        exact ⟨z, rfl, t, hsubN t ht, hlt⟩⟩
    have hreach_le : ∀ (d : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j < P.verts.length),
        j - i ≤ d → R.map.IsNode (P.verts[i]'(by omega)) → R.map.IsNode (P.verts[j]'hj) →
        ∀ fi fj : Fin M.F,
          M.lab fi = some (P.verts[i]'(by omega)) → M.lab fj = some (P.verts[j]'hj) →
          ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep fi) (Quot.mk M.vStep fj),
            ∀ q ∈ w.support, q ∈ M.labVert N := by
      intro d; induction d with
      | zero =>
        intro i j hij hj hd hiN _ fi fj hfi hfj
        have hEq : i = j := by omega
        subst hEq
        rw [hMv.2.2 fi fj _ hfi hfj]
        exact ⟨SimpleGraph.Walk.nil, fun q hq => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
          exact ⟨fj, hq.symm, _, (hN_iff _).mpr ⟨List.getElem_mem _, hiN⟩, hfj⟩⟩
      | succ d ihd =>
        intro i j hij hj hd hiN hjN fi fj hfi hfj
        by_cases hEq : i = j
        · subst hEq; rw [hMv.2.2 fi fj _ hfi hfj]
          exact ⟨SimpleGraph.Walk.nil, fun q hq => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
            exact ⟨fj, hq.symm, _, (hN_iff _).mpr ⟨List.getElem_mem _, hiN⟩, hfj⟩⟩
        · by_cases hmid : ∀ k (_ : i < k) (_ : k < j), ¬ R.map.IsNode (P.verts[k]'(by omega))
          · exact hstep_adj (by omega) hj hiN hjN hmid fi fj hfi hfj
          · push Not at hmid
            obtain ⟨k, hik, hkj, hkN⟩ := hmid
            obtain ⟨fk, hfk⟩ := (hMN _).mpr hkN
            obtain ⟨w1, hw1⟩ := ihd (le_of_lt hik) (by omega) (by omega) hiN hkN fi fk hfi hfk
            obtain ⟨w2, hw2⟩ := ihd (le_of_lt hkj) hj (by omega) hkN hjN fk fj hfk hfj
            exact ⟨w1.append w2, fun q hq => by
              rw [SimpleGraph.Walk.support_append, List.mem_append] at hq
              rcases hq with h1 | h2
              · exact hw1 q h1
              · exact hw2 q (List.mem_of_mem_tail h2)⟩
    rintro _ ⟨fu, rfl, u, hu, hfu⟩ _ ⟨fv, rfl, v, hv, hfv⟩
    obtain ⟨huP, huN⟩ := (hN_iff u).mp hu
    obtain ⟨hvP, hvN⟩ := (hN_iff v).mp hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp huP
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvP
    by_cases hij : i ≤ j
    · exact hreach_le (j - i) hij hj le_rfl huN hvN fu fv hfu hfv
    · obtain ⟨w, hw⟩ := hreach_le (i - j) (by omega) hi le_rfl hvN huN fv fu hfv hfu
      exact ⟨w.reverse, fun q hq => by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hq; exact hw q hq⟩
  have hK₁ : ∀ u ∈ M.labVert N₁, ∀ v ∈ M.labVert N₁,
      ∃ w : M.toMap.graph.Walk u v, ∀ q ∈ w.support, q ∈ M.labVert N₁ :=
    hpath_conn P₁ N₁ hP₁ (fun _ => Iff.rfl) fun idx ⟨e, heP, heC⟩ => by
      have hne_c : idx.1 ≠ R.center := fun h => by
        have hEq : idx = ⟨R.center, hcyl.1⟩ := Fin.ext h
        subst hEq; exact hno_edge e heP heC
      exact (hside_props idx).2.2.2.2.1 hne_c
  have hK₂ : ∀ u ∈ M.labVert N₂, ∀ v ∈ M.labVert N₂,
      ∃ w : M.toMap.graph.Walk u v, ∀ q ∈ w.support, q ∈ M.labVert N₂ :=
    hpath_conn P₂ N₂ hP₂ (fun _ => Iff.rfl) fun idx _ => (hside_props idx).2.2.2.2.2
  have hsite_node : ∀ v ∈ S.sites, R.map.IsNode v := fun v hv => by
    obtain ⟨r, _, pos, _, _, hlab_r⟩ := ho_app
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨R.map.faceStep^[pos ⟨i, hi⟩] r, hlab_r ⟨i, hi⟩⟩
  exact NodeMap.no_alternating_contacts_crosses hMv hMχ happ_out hK_disj hK₁ hK₂
    hf1 hl1 hf2 hl2 hne1
    (fun z hz => ⟨z, rfl, P₁.first, ⟨path_first_mem'' hP₁.1, hsite_node _ hf1⟩, hz⟩)
    (fun z hz => ⟨z, rfl, P₁.last, ⟨path_last_mem'' hP₁.1, hsite_node _ hl1⟩, hz⟩)
    (fun z hz => ⟨z, rfl, P₂.first, ⟨path_first_mem'' hP₂.1, hsite_node _ hf2⟩, hz⟩)
    (fun z hz => ⟨z, rfl, P₂.last, ⟨path_last_mem'' hP₂.1, hsite_node _ hl2⟩, hz⟩)
    hcr

/-- Any path `P` whose endpoints are nodes of `R` and which uses an edge of `c_H` must hit
`c_H.ports` in at least two distinct indices `i < j`, giving a prefix `[0..i]` and suffix `[j..end]`
that are vertex-disjoint and avoid all edges of `c_H` and all vertices of `c_H.verts \ c_H.ports`. -/
private theorem path_using_cell_gives_two_segments {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hcyl : R.IsCylindrical)
    {P : Path} (hP : P.IsPathIn S.graph {v | v < S.graph.n} {j | j < S.graph.m})
    (hfN : R.map.IsNode P.first) (hlN : R.map.IsNode P.last)
    (he_hit : ∃ e ∈ P.edges, e ∈ (R.cells[R.center]'hcyl.1).edges) :
    let c_H := R.cells[R.center]'hcyl.1
    ∃ (i j : ℕ) (hi : i < P.verts.length) (hj : j < P.verts.length),
      i < j ∧
      P.verts[i]'hi ∈ c_H.ports ∧ P.verts[j]'hj ∈ c_H.ports ∧
      (∀ t (ht : t < i), P.verts[t]'(by omega) ∉ c_H.verts ∧
        P.edges[t]'(by have := hP.2.2.1; omega) ∉ c_H.edges) ∧
      (∀ t (_ht : j < t) (ht' : t < P.verts.length), P.verts[t]'ht' ∉ c_H.verts) ∧
      (∀ t (_ht : j ≤ t) (ht' : t < P.edges.length), P.edges[t]'ht' ∉ c_H.edges) := by
  classical
  intro c_H
  have hlen : P.edges.length + 1 = P.verts.length := hP.2.2.1
  have hcmem : c_H ∈ R.cells := List.getElem_mem hcyl.1
  -- Set of vertex indices along `P` that belong to `c_H.verts`.
  let S_idx : Finset (Fin P.verts.length) := Finset.univ.filter (fun t => P.verts[t] ∈ c_H.verts)
  -- Since `P` uses an edge `e ∈ c_H.edges`, its two consecutive vertices lie in `S_idx`.
  obtain ⟨e, heP, heC⟩ := he_hit
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp heP
  obtain ⟨_, _, hjoins⟩ := hP.2.2.2.2 ⟨k, hk⟩
  obtain ⟨_, hu_c, hv_c⟩ := hR.2.2.2.2.2.2.2.1 c_H hcmem _ heC
  have hkd : P.verts.getD k 0 = P.verts[k]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show k < P.verts.length by omega]
  have hk1d : P.verts.getD (k + 1) 0 = P.verts[k + 1]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, show k + 1 < P.verts.length by omega]
  rw [hkd, hk1d] at hjoins
  have hk_in : (⟨k, by omega⟩ : Fin P.verts.length) ∈ S_idx := by
    simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hjoins with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 ▸ hu_c
    · exact h2 ▸ hv_c
  have hk1_in : (⟨k + 1, by omega⟩ : Fin P.verts.length) ∈ S_idx := by
    simp only [S_idx, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hjoins with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 ▸ hv_c
    · exact h1 ▸ hu_c
  have hne_S : S_idx.Nonempty := ⟨⟨k, by omega⟩, hk_in⟩
  let imin := S_idx.min' hne_S
  let imax := S_idx.max' hne_S
  have himin_mem : P.verts[imin] ∈ c_H.verts := (Finset.mem_filter.mp (Finset.min'_mem S_idx hne_S)).2
  have himax_mem : P.verts[imax] ∈ c_H.verts := (Finset.mem_filter.mp (Finset.max'_mem S_idx hne_S)).2
  have hle_min : imin.1 ≤ k := Finset.min'_le S_idx ⟨k, by omega⟩ hk_in
  have hle_max : k + 1 ≤ imax.1 := Finset.le_max' S_idx ⟨k + 1, by omega⟩ hk1_in
  have himin_lt : imin.1 < imax.1 := by omega
  have hnot_before : ∀ t (ht : t < imin.1), P.verts[t]'(by omega) ∉ c_H.verts := by
    intro t ht hmem
    have hle := Finset.min'_le S_idx ⟨t, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    change imin.1 ≤ t at hle; omega
  have hnot_after : ∀ t (ht : imax.1 < t) (ht' : t < P.verts.length), P.verts[t]'ht' ∉ c_H.verts := by
    intro t ht ht' hmem
    have hle := Finset.le_max' S_idx ⟨t, ht'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    change t ≤ imax.1 at hle; omega
  have hedge_not_before : ∀ t (ht : t < imin.1), P.edges[t]'(by omega) ∉ c_H.edges := by
    intro t ht hmem
    obtain ⟨_, _, hjt⟩ := hP.2.2.2.2 ⟨t, by omega⟩
    obtain ⟨_, hu', hv'⟩ := hR.2.2.2.2.2.2.2.1 c_H hcmem _ hmem
    have htd : P.verts.getD t 0 = P.verts[t]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show t < P.verts.length by omega]
    rw [htd] at hjt
    rcases hjt with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hnot_before t ht (h1 ▸ hu')
    · exact hnot_before t ht (h2 ▸ hv')
  have hedge_not_after : ∀ t (ht : imax.1 ≤ t) (ht' : t < P.edges.length), P.edges[t]'ht' ∉ c_H.edges := by
    intro t ht ht' hmem
    obtain ⟨_, _, hjt⟩ := hP.2.2.2.2 ⟨t, ht'⟩
    obtain ⟨_, hu', hv'⟩ := hR.2.2.2.2.2.2.2.1 c_H hcmem _ hmem
    have ht1d : P.verts.getD (t + 1) 0 = P.verts[t + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show t + 1 < P.verts.length by omega]
    rw [ht1d] at hjt
    rcases hjt with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hnot_after (t + 1) (by omega) (by omega) (h2 ▸ hv')
    · exact hnot_after (t + 1) (by omega) (by omega) (h1 ▸ hu')
  have himin_port : P.verts[imin] ∈ c_H.ports := by
    apply hR.2.2.2.2.2.2.2.2.2.2.1 c_H hcmem _ himin_mem
    by_cases h0 : imin.1 = 0
    · have : P.verts[imin] = P.first := by
        simpa [h0] using path_getElem_zero'' hP.1
      rw [this]; exact hfN
    · -- Preceding edge `imin - 1` is NOT in `c_H.edges`, so lies in a cell `idx' ≠ center`!
      obtain ⟨he_m, _, hje⟩ := hP.2.2.2.2 ⟨imin.1 - 1, by omega⟩
      obtain ⟨idx', hidx'_e, _⟩ := hR.2.2.2.2.2.2.2.2.1 _ he_m
      have hne_idx : idx' ≠ ⟨R.center, hcyl.1⟩ := fun h => by
        subst h; exact hedge_not_before (imin.1 - 1) (by omega) hidx'_e
      obtain ⟨_, hu', hv'⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx'.2) _ hidx'_e
      have h1d : P.verts.getD (imin.1 - 1 + 1) 0 = P.verts[imin] := by
        have heq : imin.1 - 1 + 1 = imin.1 := by omega
        rw [heq]; simp [List.getD_eq_getElem?_getD, imin.2]
      rw [h1d] at hje
      have hmem' : P.verts[imin] ∈ R.cells[idx'].verts := by
        rcases hje with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2 ▸ hv'
        · exact h1 ▸ hu'
      exact hR.2.2.2.2.2.2.2.2.2.2.2 idx' ⟨R.center, hcyl.1⟩ hne_idx _ hmem' himin_mem
  have himax_port : P.verts[imax] ∈ c_H.ports := by
    apply hR.2.2.2.2.2.2.2.2.2.2.1 c_H hcmem _ himax_mem
    by_cases hlast : imax.1 = P.verts.length - 1
    · have : P.verts[imax] = P.last := by
        simpa [hlast] using path_getElem_last'' hP.1
      rw [this]; exact hlN
    · obtain ⟨he_m, _, hje⟩ := hP.2.2.2.2 ⟨imax.1, by omega⟩
      obtain ⟨idx', hidx'_e, _⟩ := hR.2.2.2.2.2.2.2.2.1 _ he_m
      have hne_idx : idx' ≠ ⟨R.center, hcyl.1⟩ := fun h => by
        subst h; exact hedge_not_after imax.1 (le_refl _) (by omega) hidx'_e
      obtain ⟨_, hu', hv'⟩ := hR.2.2.2.2.2.2.2.1 _ (List.getElem_mem idx'.2) _ hidx'_e
      have h0d : P.verts.getD imax.1 0 = P.verts[imax] := by
        simp [List.getD_eq_getElem?_getD, imax.2]
      rw [h0d] at hje
      have hmem' : P.verts[imax] ∈ R.cells[idx'].verts := by
        rcases hje with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ hu'
        · exact h2 ▸ hv'
      exact hR.2.2.2.2.2.2.2.2.2.2.2 idx' ⟨R.center, hcyl.1⟩ hne_idx _ hmem' himax_mem
  exact ⟨imin.1, imax.1, imin.2, imax.2, himin_lt, himin_port, himax_port,
    fun t ht => ⟨hnot_before t ht, hedge_not_before t ht⟩, hnot_after, hedge_not_after⟩

/-- **Lemma 8.7:** In a valid nonrural society `(J, Ω)` with cylindrical rendition
`R_J`, there exist four pairwise vertex-disjoint simple paths in `J` avoiding `c_H.edges` and
`c_H.verts \ c_H.ports`, each starting in `c_H.ports` and ending in `Ω`. -/
theorem cross_gives_four_disjoint_segments {S : Society} (hS : S.IsValid)
    (hnonrural : ¬ S.HasOrdinaryRendition)
    {R : Rendition} (hR : R.IsRendition S) (hcyl : R.IsCylindrical) :
    let c_H := R.cells[R.center]'hcyl.1
    ∃ segs : Fin 4 → Path,
      (∀ t : Fin 4,
        (segs t).IsPathIn S.graph {v | v < S.graph.n ∧ (v ∈ c_H.verts → v ∈ c_H.ports)}
          {e | e < S.graph.m ∧ e ∉ c_H.edges} ∧
        (segs t).first ∈ c_H.ports ∧ (segs t).last ∈ S.sites) ∧
      (∀ t₁ t₂ : Fin 4, t₁ ≠ t₂ → ∀ v ∈ (segs t₁).verts, v ∉ (segs t₂).verts) := by
  intro c_H
  have hcr : S.HasProperCross := by
    by_contra hnc; exact hnonrural ((lemma_8_3_iff hS).mpr hnc)
  obtain ⟨P₁, P₂, hP₁, hP₂, hdisj, hne1, hne2, hf1, hl1, hf2, hl2, hcross⟩ := hcr
  obtain ⟨ho_lt, ho_app⟩ := hR.2.2.2.1
  have hsite_node : ∀ v ∈ S.sites, R.map.IsNode v := fun v hv => by
    obtain ⟨r, _, pos, _, _, hlab_r⟩ := ho_app
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨R.map.faceStep^[pos ⟨i, hi⟩] r, hlab_r ⟨i, hi⟩⟩
  have he1 := cylindrical_cross_path_uses_center_edge hS hR hcyl hP₁.1 hP₂.1 hdisj hne1
    hf1 hl1 hf2 hl2 hcross
  have hcross_sym : Crosses S.sites P₂.first P₂.last P₁.first P₁.last := by
    have idx_ne : ∀ {x y : ℕ}, x ∈ S.sites → y ∈ S.sites → x ≠ y → S.sites.idxOf x ≠ S.sites.idxOf y :=
      fun hx hy hxy h => hxy (by
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
        rw [← h1, ← h2]; simp [h])
    have h12 := idx_ne hf1 hl1 hne1
    have h34 := idx_ne hf2 hl2 hne2
    have h13 := idx_ne hf1 hf2 (fun h => hdisj _ (path_first_mem'' hP₁.1.1) (h ▸ path_first_mem'' hP₂.1.1))
    have h14 := idx_ne hf1 hl2 (fun h => hdisj _ (path_first_mem'' hP₁.1.1) (h ▸ path_last_mem'' hP₂.1.1))
    have h23 := idx_ne hl1 hf2 (fun h => hdisj _ (path_last_mem'' hP₁.1.1) (h ▸ path_first_mem'' hP₂.1.1))
    have h24 := idx_ne hl1 hl2 (fun h => hdisj _ (path_last_mem'' hP₁.1.1) (h ▸ path_last_mem'' hP₂.1.1))
    unfold Crosses CyclicBetween at hcross ⊢
    rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; split_ifs at h1 h2 ⊢ <;> omega
    · left; split_ifs at h1 h2 ⊢ <;> omega
  have he2 := cylindrical_cross_path_uses_center_edge hS hR hcyl hP₂.1 hP₁.1
    (fun v hv2 hv1 => hdisj v hv1 hv2) hne2 hf2 hl2 hf1 hl1 hcross_sym
  obtain ⟨i₁, j₁, hi₁, hj₁, hij₁, hi₁_C, hj₁_C, hbef₁, haft₁, heaft₁⟩ :=
    path_using_cell_gives_two_segments hR hcyl hP₁.1 (hsite_node _ hf1) (hsite_node _ hl1) he1
  obtain ⟨i₂, j₂, hi₂, hj₂, hij₂, hi₂_C, hj₂_C, hbef₂, haft₂, heaft₂⟩ :=
    path_using_cell_gives_two_segments hR hcyl hP₂.1 (hsite_node _ hf2) (hsite_node _ hl2) he2
  -- Helper: build reversed prefix `[i, i-1, …, 0]` and suffix `[j, j+1, …, len-1]` of a path `P`.
  have mkPrefix : ∀ (P : Path) (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
      (i : ℕ) (hi : i < P.verts.length)
      (hiC : P.verts[i]'hi ∈ c_H.ports) (hfΩ : P.first ∈ S.sites)
      (hbef : ∀ t (ht : t < i), P.verts[t]'(by omega) ∉ c_H.verts ∧
        P.edges[t]'(by have := hP.2.2.1; omega) ∉ c_H.edges),
      ∃ Q : Path,
        Q.IsPathIn S.graph {v | v < S.graph.n ∧ (v ∈ c_H.verts → v ∈ c_H.ports)}
          {e | e < S.graph.m ∧ e ∉ c_H.edges} ∧
        Q.first ∈ c_H.ports ∧ Q.last ∈ S.sites ∧
        (∀ v ∈ Q.verts, ∃ t ≤ i, ∃ ht : t < P.verts.length, P.verts[t]'ht = v) := by
    intro P hP i hi hiC hfΩ hbef
    let vs := (P.verts.take (i + 1)).reverse
    let es := (P.edges.take i).reverse
    have hvs_len : vs.length = i + 1 := by simp [vs]; omega
    have hes_len : es.length = i := by simp [es]; have := hP.2.2.1; omega
    have hvs_ne : vs ≠ [] := fun h => by have := congrArg List.length h; rw [hvs_len] at this; simp at this
    have hvs_get : ∀ k (hk : k < i + 1), vs[k]'(by omega) = P.verts[i - k]'(by omega) := by
      intro k hk
      simp only [vs, List.getElem_reverse, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ P.verts.length),
        List.getElem_take, Nat.add_sub_cancel]
    have hes_get : ∀ k (hk : k < i), es[k]'(by omega) = P.edges[i - 1 - k]'(by have := hP.2.2.1; omega) := by
      intro k hk
      simp only [es, List.getElem_reverse, List.length_take,
        Nat.min_eq_left (by have := hP.2.2.1; omega : i ≤ P.edges.length), List.getElem_take]
    refine ⟨⟨vs, es⟩, ⟨hvs_ne, List.nodup_reverse.mpr (hP.2.1.sublist (List.take_sublist _ _)),
      by change es.length + 1 = vs.length; omega, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < i + 1 := by rw [← hvs_len]; exact hk
      rw [hvs_get k hk']
      refine ⟨hP.2.2.2.1 _ (List.getElem_mem _), fun hvc => ?_⟩
      by_cases hk0 : k = 0
      · simpa [hk0] using hiC
      · exact ((hbef (i - k) (by omega)).1 hvc).elim
    · intro ⟨k, hk⟩
      have hki : k < i := by change k < es.length at hk; omega
      have he_eq : es[k]'hk = P.edges[i - 1 - k]'(by have := hP.2.2.1; omega) := hes_get k hki
      obtain ⟨hm, _, hj⟩ := hP.2.2.2.2 ⟨i - 1 - k, by have := hP.2.2.1; omega⟩
      refine ⟨he_eq ▸ hm, ⟨he_eq ▸ hm, he_eq ▸ (hbef (i - 1 - k) (by omega)).2⟩, ?_⟩
      have hget0 : vs.getD k 0 = P.verts[i - k]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show k < vs.length by omega, hvs_get k (by omega)]
      have hget1 : vs.getD (k + 1) 0 = P.verts[i - (k + 1)]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show k + 1 < vs.length by omega, hvs_get (k + 1) (by omega)]
      have hp0 : P.verts.getD (i - 1 - k) 0 = P.verts[i - (k + 1)]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show i - 1 - k < P.verts.length by omega]
        congr 1; omega
      have hp1 : P.verts.getD (i - 1 - k + 1) 0 = P.verts[i - k]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, show i - 1 - k + 1 < P.verts.length by omega]
        congr 1; omega
      rw [hp0, hp1] at hj
      change Joins (S.graph.edge ⟨es[k]'hk, he_eq ▸ hm⟩) (vs.getD k 0) (vs.getD (k + 1) 0)
      rw [hget0, hget1]
      have hedge_eq : S.graph.edge ⟨es[k]'hk, he_eq ▸ hm⟩ =
          S.graph.edge ⟨P.edges[i - 1 - k]'(by have := hP.2.2.1; omega), hm⟩ := by
        congr 1; exact Fin.ext he_eq
      rw [hedge_eq]
      exact hj.symm
    · have h0 : (Path.mk vs es).first = vs[0]'(by omega) := (path_getElem_zero'' hvs_ne).symm
      rw [h0, hvs_get 0 (by omega)]; simpa using hiC
    · have hl : (Path.mk vs es).last = vs[vs.length - 1]'(by omega) := (path_getElem_last'' hvs_ne).symm
      have hsub : vs[vs.length - 1]'(by omega) = vs[i]'(by omega) := by congr 1; omega
      rw [hl, hsub, hvs_get i (by omega)]
      simpa [Nat.sub_self, path_getElem_zero'' hP.1] using hfΩ
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < i + 1 := by rw [← hvs_len]; exact hk
      exact ⟨i - k, by omega, by omega, (hvs_get k hk').symm⟩
  have mkSuffix : ∀ (P : Path) (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
      (j : ℕ) (hj : j < P.verts.length)
      (hjC : P.verts[j]'hj ∈ c_H.ports) (hlΩ : P.last ∈ S.sites)
      (haft : ∀ t (ht : j < t) (ht' : t < P.verts.length), P.verts[t]'ht' ∉ c_H.verts)
      (heaft : ∀ t (ht : j ≤ t) (ht' : t < P.edges.length), P.edges[t]'ht' ∉ c_H.edges),
      ∃ Q : Path,
        Q.IsPathIn S.graph {v | v < S.graph.n ∧ (v ∈ c_H.verts → v ∈ c_H.ports)}
          {e | e < S.graph.m ∧ e ∉ c_H.edges} ∧
        Q.first ∈ c_H.ports ∧ Q.last ∈ S.sites ∧
        (∀ v ∈ Q.verts, ∃ t ≥ j, ∃ ht : t < P.verts.length, P.verts[t]'ht = v) := by
    intro P hP j hj hjC hlΩ haft heaft
    let vs := P.verts.drop j
    let es := P.edges.drop j
    have hvs_len : vs.length = P.verts.length - j := List.length_drop
    have hes_len : es.length = P.edges.length - j := List.length_drop
    have hvs_ne : vs ≠ [] := fun h => by have := congrArg List.length h; rw [hvs_len] at this; simp at this; omega
    have hvs_get : ∀ k (hk : k < vs.length), vs[k]'hk = P.verts[j + k]'(by omega) := fun k hk =>
      List.getElem_drop
    have hes_get : ∀ k (hk : k < es.length), es[k]'hk = P.edges[j + k]'(by have := hP.2.2.1; omega) := fun k hk =>
      List.getElem_drop
    refine ⟨⟨vs, es⟩, ⟨hvs_ne, hP.2.1.sublist (List.drop_sublist _ _),
      by change es.length + 1 = vs.length; have := hP.2.2.1; omega, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < vs.length := hk
      rw [hvs_get k hk']
      refine ⟨hP.2.2.2.1 _ (List.getElem_mem _), fun hvc => ?_⟩
      by_cases hk0 : k = 0
      · simpa [hk0] using hjC
      · exact (haft (j + k) (by omega) (by omega) hvc).elim
    · intro ⟨k, hk⟩
      have hk' : k < es.length := hk
      have he_eq : es[k]'hk' = P.edges[j + k]'(by have := hP.2.2.1; omega) := hes_get k hk'
      obtain ⟨hm, _, hjk⟩ := hP.2.2.2.2 ⟨j + k, by have := hP.2.2.1; omega⟩
      refine ⟨he_eq ▸ hm, ⟨he_eq ▸ hm, he_eq ▸ heaft (j + k) (by omega) (by have := hP.2.2.1; omega)⟩, ?_⟩
      have hget0 : vs.getD k 0 = P.verts[j + k]'(by have := hP.2.2.1; omega) := by
        simp [List.getD_eq_getElem?_getD, show k < vs.length by have := hP.2.2.1; omega]
        exact hvs_get k (by have := hP.2.2.1; omega)
      have hget1 : vs.getD (k + 1) 0 = P.verts[j + k + 1]'(by have := hP.2.2.1; omega) := by
        simp [List.getD_eq_getElem?_getD, show k + 1 < vs.length by have := hP.2.2.1; omega]
        rw [hvs_get (k + 1) (by have := hP.2.2.1; omega)]; simp only [Nat.add_assoc]
      have hp0 : P.verts.getD (j + k) 0 = P.verts[j + k]'(by have := hP.2.2.1; omega) := by
        simp [List.getD_eq_getElem?_getD, show j + k < P.verts.length by have := hP.2.2.1; omega]
      have hp1 : P.verts.getD (j + k + 1) 0 = P.verts[j + k + 1]'(by have := hP.2.2.1; omega) := by
        simp [List.getD_eq_getElem?_getD, show j + k + 1 < P.verts.length by have := hP.2.2.1; omega]
      rw [hp0, hp1] at hjk
      change Joins (S.graph.edge ⟨es[k]'hk', he_eq ▸ hm⟩) (vs.getD k 0) (vs.getD (k + 1) 0)
      rw [hget0, hget1]
      have hedge_eq : S.graph.edge ⟨es[k]'hk', he_eq ▸ hm⟩ =
          S.graph.edge ⟨P.edges[j + k]'(by have := hP.2.2.1; omega), hm⟩ := by
        congr 1; exact Fin.ext he_eq
      rw [hedge_eq]; exact hjk
    · have h0 : (Path.mk vs es).first = vs[0]'(by omega) := (path_getElem_zero'' hvs_ne).symm
      rw [h0, hvs_get 0 (by omega)]; simpa using hjC
    · have hl : (Path.mk vs es).last = vs[vs.length - 1]'(by omega) := (path_getElem_last'' hvs_ne).symm
      rw [hl, hvs_get (vs.length - 1) (by omega)]
      have heq : j + (vs.length - 1) = P.verts.length - 1 := by omega
      simp only [heq, path_getElem_last'' hP.1]; exact hlΩ
    · intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hk' : k < vs.length := hk
      exact ⟨j + k, by omega, by omega, (hvs_get k hk').symm⟩
  obtain ⟨Q0, hQ0p, hQ0f, hQ0l, hQ0v⟩ := mkPrefix P₁ hP₁.1 i₁ hi₁ hi₁_C hf1 hbef₁
  obtain ⟨Q1, hQ1p, hQ1f, hQ1l, hQ1v⟩ := mkSuffix P₁ hP₁.1 j₁ hj₁ hj₁_C hl1 haft₁ heaft₁
  obtain ⟨Q2, hQ2p, hQ2f, hQ2l, hQ2v⟩ := mkPrefix P₂ hP₂.1 i₂ hi₂ hi₂_C hf2 hbef₂
  obtain ⟨Q3, hQ3p, hQ3f, hQ3l, hQ3v⟩ := mkSuffix P₂ hP₂.1 j₂ hj₂ hj₂_C hl2 haft₂ heaft₂
  let segs : Fin 4 → Path := fun t => match t.1 with | 0 => Q0 | 1 => Q1 | 2 => Q2 | _ => Q3
  refine ⟨segs, fun t => ?_, fun t₁ t₂ hne v hv1 hv2 => ?_⟩
  · fin_cases t
    · exact ⟨hQ0p, hQ0f, hQ0l⟩
    · exact ⟨hQ1p, hQ1f, hQ1l⟩
    · exact ⟨hQ2p, hQ2f, hQ2l⟩
    · exact ⟨hQ3p, hQ3f, hQ3l⟩
  · have inP1_0 : ∀ w ∈ Q0.verts, w ∈ P₁.verts := fun w hw => by
      obtain ⟨t, _, ht, rfl⟩ := hQ0v w hw; exact List.getElem_mem ht
    have inP1_1 : ∀ w ∈ Q1.verts, w ∈ P₁.verts := fun w hw => by
      obtain ⟨t, _, ht, rfl⟩ := hQ1v w hw; exact List.getElem_mem ht
    have inP2_2 : ∀ w ∈ Q2.verts, w ∈ P₂.verts := fun w hw => by
      obtain ⟨t, _, ht, rfl⟩ := hQ2v w hw; exact List.getElem_mem ht
    have inP2_3 : ∀ w ∈ Q3.verts, w ∈ P₂.verts := fun w hw => by
      obtain ⟨t, _, ht, rfl⟩ := hQ3v w hw; exact List.getElem_mem ht
    have h01 : ∀ w ∈ Q0.verts, w ∉ Q1.verts := fun w hw0 hw1 => by
      obtain ⟨a, ha_le, ha_lt, rfl⟩ := hQ0v w hw0
      obtain ⟨b, hb_ge, hb_lt, heq⟩ := hQ1v _ hw1
      have := (List.Nodup.getElem_inj_iff hP₁.1.2.1).mp heq; omega
    have h23 : ∀ w ∈ Q2.verts, w ∉ Q3.verts := fun w hw2 hw3 => by
      obtain ⟨a, ha_le, ha_lt, rfl⟩ := hQ2v w hw2
      obtain ⟨b, hb_ge, hb_lt, heq⟩ := hQ3v _ hw3
      have := (List.Nodup.getElem_inj_iff hP₂.1.2.1).mp heq; omega
    fin_cases t₁ <;> fin_cases t₂
    · exact hne rfl
    · exact h01 v hv1 hv2
    · exact hdisj v (inP1_0 v hv1) (inP2_2 v hv2)
    · exact hdisj v (inP1_0 v hv1) (inP2_3 v hv2)
    · exact h01 v hv2 hv1
    · exact hne rfl
    · exact hdisj v (inP1_1 v hv1) (inP2_2 v hv2)
    · exact hdisj v (inP1_1 v hv1) (inP2_3 v hv2)
    · exact hdisj v (inP1_0 v hv2) (inP2_2 v hv1)
    · exact hdisj v (inP1_1 v hv2) (inP2_2 v hv1)
    · exact hne rfl
    · exact h23 v hv1 hv2
    · exact hdisj v (inP1_0 v hv2) (inP2_3 v hv1)
    · exact hdisj v (inP1_1 v hv2) (inP2_3 v hv1)
    · exact h23 v hv2 hv1
    · exact hne rfl

end

end MinorDecomp
