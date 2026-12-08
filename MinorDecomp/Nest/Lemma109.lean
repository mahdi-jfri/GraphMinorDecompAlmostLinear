module

public import MinorDecomp.Nest.DiskMesh
public import Mathlib.Computability.Partrec
import MinorDecomp.Maps.Rotation
import MinorDecomp.Maps.Surfaces
import MinorDecomp.Plane.EdgeOps
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 10.9: Cylindrical grids with prescribed pairings

This file formalizes **Lemma 10.9** ("Cylindrical grids with prescribed pairings",
`\label{lem:surface-constants}`, Section 10) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

> For a fixed nonplanar simple graph `H`, define `α = C(|V(H)|, 2)`, the number of unordered pairs
> of vertices and hence an upper bound on its number of edges. Every word of length `α` has a
> surface admitting `H`. Compute an integer grid order `M` with `M ≥ 4`, the starting order of the
> finite search in the proof, such that the cylindrical grid of order `M`, augmented by the
> prescribed edge pairings of each word of length at most `α` whose surface admits `H`, contains
> `H` as a minor. This graph has `M` cycles, `M` columns per end block, and the edges of the
> displayed path pairing on its first cycle.

## Structure
1. **Surface embeddings of simple graphs:** edgeless graphs embed in the sphere; every nonplanar
   simple graph `H` has `1 ≤ H.m ≤ Nat.choose H.n 2` and `2 ≤ H.n`; adding handles or crosscaps
   preserves `Graph.EmbedsIn`; an untwisted rotation system embeds `H` in an orientable surface of
   Euler genus `< H.m ≤ α`, proving that every length-`α` surface word admits `H`.
2. **Bounded-size witness for `Graph.EmbedsIn`:** contracting non-real edges (`Map.contractEdge`)
   and deleting non-real edges separating two faces (`Map.deleteEdge`) shows that `H.EmbedsIn χ o`
   is witnessed by a closed map with at most `4 * (H.n + H.m + (2 - χ).toNat + 1)` flags.
3. **Primitive-recursive decision procedures:** bounded checkers for `Graph.IsSimple`,
   `Graph.EmbedsIn` on a surface word's `(eulerGenus, isOrientable)`, and
   `Graph.HasMinor (surfaceMesh W M)`, all proved `Primrec`.
4. **Computable bound and Lemma 10.9:** `surfaceMeshBound : List ℕ → ℕ` searches `M = 4, 5, …` via
   `Nat.rfind`, proved total via `exists_surfaceWord_cutData` and `cutData_hasMinor_surfaceMesh`,
   and proved `Computable` via `Partrec.rfind`.
-/

namespace MinorDecomp

/-! ## 1. Surface embeddings of simple graphs and length-`α` realization -/

private lemma eqvGen_cls_eq' {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hinv : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | rel u v huv => exact hinv u v huv
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma eqvGen_map_eqvGen' {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (hf : ∀ a b, r a b → Relation.EqvGen s (f a) (f b)) {a b : α} (h : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction h with
  | refl _ => exact Relation.EqvGen.refl _
  | rel u v huv => exact hf u v huv
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma sphere_not_sameVertex_01 :
    ¬ Map.sphere.SameVertex ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro h
  have hcls : ∀ a b : Fin Map.sphere.F, Map.sphere.vStep a b → a.1 % 2 = b.1 % 2 := by
    rintro a _ (rfl | rfl) <;> fin_cases a <;> decide
  have heq := eqvGen_cls_eq' (fun z : Fin Map.sphere.F => z.1 % 2) hcls (Map.sameVertex_iff_eqvGen.mp h)
  norm_num at heq

private lemma embedsIn_sphere_of_m_eq_zero {H : Graph} (hm : H.m = 0) :
    H.EmbedsIn 2 True := by
  by_cases hn : H.n ≤ 2
  · refine ⟨Map.sphere, Map.sphere_isClosed, Map.eulerChar_sphere,
      ⟨fun _ => trivial, fun _ => Map.isOrientable_sphere⟩,
      fun u => if u = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
      fun j => Fin.elim0 (hm ▸ j), ?_, fun i => Fin.elim0 (hm ▸ i), fun j => Fin.elim0 (hm ▸ j)⟩
    intro u hu v hv hsame
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
    · omega
    · simp only [hu0, hv0, ↓reduceIte] at hsame
      exact absurd hsame sphere_not_sameVertex_01
    · simp only [hu0, hv0, ↓reduceIte] at hsame
      exact absurd hsame.symm sphere_not_sameVertex_01
    · omega
  · push Not at hn
    let k := H.n - 1
    have hk : 2 ≤ k := by omega
    let rotPerm : Equiv.Perm (Fin k × Bool) :=
      { toFun := fun p => if p.2 then p else (⟨(p.1.1 + 1) % k, Nat.mod_lt _ (by omega)⟩, false)
        invFun := fun p => if p.2 then p else (⟨(p.1.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩, false)
        left_inv := by
          rintro ⟨⟨i, hi⟩, b⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; dsimp only
            by_cases h1 : i + 1 < k
            · rw [Nat.mod_eq_of_lt h1, show i + 1 + k - 1 = i + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hi]
            · have hi' : i = k - 1 := by omega
              rw [hi', Nat.sub_add_cancel (by omega), Nat.mod_self, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega)]
          · simp
        right_inv := by
          rintro ⟨⟨i, hi⟩, b⟩
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; dsimp only
            by_cases h0 : i = 0
            · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                Nat.sub_add_cancel (by omega), Nat.mod_self]
            · rw [show i + k - 1 = (i - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : i - 1 < k), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt hi]
          · simp }
    let S : SignedRotation :=
      { n := H.n
        m := k
        vert := fun p => if p.2 then ⟨p.1.1 + 1, by omega⟩ else ⟨0, by omega⟩
        rot := rotPerm
        sign := fun _ => true }
    have hSn : S.n = H.n := rfl
    have hSm : S.m = k := rfl
    have hV : S.IsValid := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨e, b⟩; cases b <;> simp [S, rotPerm]
      · rintro ⟨v, hv⟩
        by_cases hv0 : v = 0
        · exact ⟨(⟨0, by rw [hSm]; omega⟩, false), by simp [S, hv0]⟩
        · exact ⟨(⟨v - 1, by rw [hSm]; omega⟩, true), Fin.ext (by simp [S]; omega)⟩
      · rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ hEq
        cases b₁ <;> cases b₂
        · have hiter : ∀ t : ℕ, S.rot^[t] (e₁, false) = (⟨(e₁.1 + t) % k, by have := Nat.mod_lt (e₁.1 + t) (show 0 < k by omega); omega⟩, false) := by
            intro t; induction t with
            | zero =>
              simp only [Function.iterate_zero_apply, Nat.add_zero, Prod.mk.injEq, and_true]
              exact Fin.ext (Nat.mod_eq_of_lt (hSm ▸ e₁.2)).symm
            | succ t ih =>
              rw [Function.iterate_succ_apply', ih]
              simp only [S, rotPerm, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
              apply Fin.ext; dsimp only
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          refine ⟨(e₂.1 + k - e₁.1) % k, ?_⟩
          rw [hiter]
          simp only [Prod.mk.injEq, and_true]
          apply Fin.ext; dsimp only
          have he1 : e₁.1 < k := hSm ▸ e₁.2
          have he2 : e₂.1 < k := hSm ▸ e₂.2
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show e₁.1 + (e₂.1 + k - e₁.1) = e₂.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt he2]
        · simp [S] at hEq
        · simp [S] at hEq
        · simp [S] at hEq
          have he : e₁ = e₂ := Fin.ext hEq
          exact ⟨0, by simp [he]⟩
    have hC : S.IsConnected := by
      refine ⟨by dsimp [S]; omega, ?_⟩
      have h0 : ∀ v : Fin S.n, S.adj.Reachable ⟨0, by rw [hSn]; omega⟩ v := by
        intro v
        have hv_lt : v.1 < H.n := hSn ▸ v.2
        by_cases hv0 : v.1 = 0
        · rw [show v = ⟨0, by rw [hSn]; omega⟩ from Fin.ext hv0]
        · refine SimpleGraph.Adj.reachable ⟨fun h => hv0 (congrArg Fin.val h).symm, ⟨v.1 - 1, by rw [hSm]; omega⟩, Or.inl ⟨rfl, Fin.ext ?_⟩⟩
          simp [S]; omega
      have : Nonempty (Fin S.n) := ⟨⟨0, by rw [hSn]; omega⟩⟩
      exact SimpleGraph.Connected.mk fun u v => (h0 u).symm.trans (h0 v)
    have hcl : S.toMap.IsClosed := SignedRotation.toMap_isClosed hV hC
    have hori : S.toMap.IsOrientable :=
      (SignedRotation.toMap_isOrientable_iff hV).mpr ⟨fun _ => true, fun _ => by simp [SignedRotation.switchSign, S]⟩
    have hF_pos : 0 < Nat.card (Quot S.toMap.fStep) := by
      have : Nonempty (Quot S.toMap.fStep) := ⟨Quot.mk _ ⟨0, hcl.F_pos⟩⟩
      exact Nat.card_pos
    have hle2 := Map.eulerChar_le_two hcl
    have hV_c : Nat.card (Quot S.toMap.vStep) = H.n := SignedRotation.card_vStep_toMap hV
    have hE_c : Nat.card (Quot S.toMap.eStep) = k := SignedRotation.card_eStep_toMap S
    have hχ : S.toMap.eulerChar = 2 := by
      unfold Map.eulerChar at hle2 ⊢; rw [hV_c, hE_c] at hle2 ⊢; omega
    let φ : ℕ → Fin S.toMap.F := fun u =>
      if u = 0 then S.toMapEquiv.symm ((⟨0, by rw [hSm]; omega⟩, false), false)
      else if hu : u < H.n then S.toMapEquiv.symm ((⟨u - 1, by rw [hSm]; omega⟩, true), false)
      else S.toMapEquiv.symm ((⟨0, by rw [hSm]; omega⟩, false), false)
    have hφ_vert : ∀ u < H.n, (S.vert (S.toMapEquiv (φ u)).1).1 = u := by
      intro u hu
      by_cases hu0 : u = 0
      · simp [φ, hu0, S]
      · simp [φ, hu0, hu, S]; omega
    refine ⟨S.toMap, hcl, hχ, ⟨fun _ => trivial, fun _ => hori⟩,
      φ, fun j => Fin.elim0 (hm ▸ j), ?_, fun i => Fin.elim0 (hm ▸ i), fun j => Fin.elim0 (hm ▸ j)⟩
    intro u hu v hv hsv
    have h1 := (SignedRotation.sameVertex_toMap_iff hV).mp hsv
    have h2 := congrArg Fin.val h1
    rw [hφ_vert u hu, hφ_vert v hv] at h2
    exact h2

/-- Every nonplanar simple graph `H` has at least one edge, at least two vertices, and at most
`Nat.choose H.n 2` edges. -/
public theorem nonplanar_simple_bounds {H : Graph} (hS : H.IsSimple) (hnp : ¬ H.EmbedsIn 2 True) :
    1 ≤ H.m ∧ 2 ≤ H.n ∧ H.m ≤ Nat.choose H.n 2 := by
  have hm_pos : 1 ≤ H.m := by
    by_contra h0; push Not at h0
    exact hnp (embedsIn_sphere_of_m_eq_zero (by omega))
  have hm_len : 0 < H.edges.length := hm_pos
  have hn_ge2 : 2 ≤ H.n := by
    have hmem : H.edges[0]'hm_len ∈ H.edges := List.getElem_mem hm_len
    have hv := hS.1 _ hmem
    have hne := hS.2.1 _ hmem
    omega
  have hm_le : H.m ≤ Nat.choose H.n 2 := by
    let f : Fin H.m → Finset ℕ := fun j => {(H.edge j).1, (H.edge j).2}
    have hf_inj : Function.Injective f := by
      intro i j hEq
      have hsym : s((H.edge i).1, (H.edge i).2) = s((H.edge j).1, (H.edge j).2) := by
        have h1 : (H.edge i).1 ∈ f j := hEq ▸ Finset.mem_insert_self (H.edge i).1 _
        have h2 : (H.edge i).2 ∈ f j := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        have hne_i : (H.edge i).1 ≠ (H.edge i).2 := hS.2.1 _ (List.getElem_mem i.2)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_i
        · rw [h1, h2]
        · rw [h1, h2]; exact Sym2.eq_swap
        · exact absurd (h1.trans h2.symm) hne_i
      have hnd := List.nodup_iff_injective_getElem.mp hS.2.2
      have hi' : i.1 < (H.edges.map fun e => s(e.1, e.2)).length := by simp [Graph.m] at i ⊢
      have hj' : j.1 < (H.edges.map fun e => s(e.1, e.2)).length := by simp [Graph.m] at j ⊢
      have hmap_eq : (H.edges.map fun e => s(e.1, e.2))[i.1]'hi' = (H.edges.map fun e => s(e.1, e.2))[j.1]'hj' := by
        simp only [List.getElem_map]; exact hsym
      have hfin := hnd (a₁ := ⟨i.1, hi'⟩) (a₂ := ⟨j.1, hj'⟩) hmap_eq
      exact Fin.ext (Fin.mk.inj hfin)
    have hf_mem : ∀ j : Fin H.m, f j ∈ (Finset.range H.n).powersetCard 2 := by
      intro j
      rw [Finset.mem_powersetCard]
      have hv := hS.1 _ (List.getElem_mem j.2)
      have hne := hS.2.1 _ (List.getElem_mem j.2)
      refine ⟨?_, Finset.card_pair hne⟩
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      rcases hx with rfl | rfl <;> [exact hv.1; exact hv.2]
    have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f (fun j _ => hf_mem j) (fun _ _ _ _ h => hf_inj h)
    simpa [Finset.card_powersetCard, Finset.card_range] using hcard
  exact ⟨hm_pos, hn_ge2, hm_le⟩

/-! ### Preserving `Graph.EmbedsIn` under `addCrosscap` and `addHandle` -/

private lemma addCrosscap_sameVertex_old_iff {M : Map} (hM : M.IsClosed) (x u v : Fin M.F) :
    (M.addCrosscap x).SameVertex (M.oldFlag u) (M.oldFlag v) ↔ M.SameVertex u v := by
  have hcc_t1_x : (M.addCrosscap x).t1 (M.oldFlag x) = M.newFlag0 := by simp [Map.addCrosscap, Map.oldFlag, x.2]
  have hcc_t1_t1x : (M.addCrosscap x).t1 (M.oldFlag (M.t1 x)) = M.newFlag3 := by
    simp [Map.addCrosscap, Map.oldFlag, (M.t1 x).2, hM.t1_ne x]
  have hcc_t1_other : ∀ w : Fin M.F, w ≠ x → w ≠ M.t1 x →
      (M.addCrosscap x).t1 (M.oldFlag w) = M.oldFlag (M.t1 w) := fun w h1 h2 => by
    simp [Map.addCrosscap, Map.oldFlag, w.2, h1, h2]
  constructor
  · intro h
    let cls : Fin (M.addCrosscap x).F → Quot M.vStep := fun z =>
      if hz : z.1 < M.F then Quot.mk M.vStep ⟨z.1, hz⟩ else Quot.mk M.vStep x
    have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = Quot.mk M.vStep w := fun w => by
      simp [cls, Map.oldFlag, w.2]
    have hinv : ∀ a b, (M.addCrosscap x).vStep a b → cls a = cls b := by
      rintro a _ (rfl | rfl)
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · by_cases h1 : w = x
          · subst h1; rw [hcc_t1_x, hcls_old]; simp [cls, Map.newFlag0]
          · by_cases h2 : w = M.t1 x
            · subst h2; rw [hcc_t1_t1x, hcls_old]; simp [cls, Map.newFlag3]; exact (M.sameVertex_t1 x).symm
            · rw [hcc_t1_other w h1 h2, hcls_old, hcls_old]; exact M.sameVertex_t1 w
        · simp [Map.addCrosscap, cls, Map.oldFlag, Map.newFlag0, x.2]
        · simp [Map.addCrosscap, cls, Map.newFlag1, Map.newFlag2]
        · simp [Map.addCrosscap, cls, Map.newFlag1, Map.newFlag2]
        · simp [Map.addCrosscap, cls, Map.oldFlag, Map.newFlag3, (M.t1 x).2]; exact M.sameVertex_t1 x
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
          rw [M.extT2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 w
        all_goals change cls _ = cls (M.extT2 _); simp [cls, Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
    have hEq := eqvGen_cls_eq' cls hinv (Map.sameVertex_iff_eqvGen.mp h)
    rwa [hcls_old u, hcls_old v] at hEq
  · intro h
    have hx_to_t1x : Relation.EqvGen (M.addCrosscap x).vStep (M.oldFlag x) (M.oldFlag (M.t1 x)) :=
      Relation.EqvGen.trans _ M.newFlag0 _ (Relation.EqvGen.rel _ _ (Or.inl hcc_t1_x.symm))
        (Relation.EqvGen.trans _ M.newFlag2 _ (Relation.EqvGen.rel _ _ (Or.inr M.extT2_new0.symm))
          (Relation.EqvGen.trans _ M.newFlag1 _
            (Relation.EqvGen.rel _ _ (Or.inl (by simp [Map.addCrosscap, Map.newFlag1, Map.newFlag2])))
            (Relation.EqvGen.trans _ M.newFlag3 _ (Relation.EqvGen.rel _ _ (Or.inr M.extT2_new1.symm))
              (Relation.EqvGen.rel _ _ (Or.inl (by simp [Map.addCrosscap, Map.newFlag3]))))))
    have hstep : ∀ a b : Fin M.F, M.vStep a b →
        Relation.EqvGen (M.addCrosscap x).vStep (M.oldFlag a) (M.oldFlag b) := by
      rintro a _ (rfl | rfl)
      · by_cases h1 : a = x
        · subst h1; exact hx_to_t1x
        · by_cases h2 : a = M.t1 x
          · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
          · exact Relation.EqvGen.rel _ _ (Or.inl (hcc_t1_other a h1 h2).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old a).symm)
    exact Map.sameVertex_iff_eqvGen.mpr (eqvGen_map_eqvGen' M.oldFlag hstep (Map.sameVertex_iff_eqvGen.mp h))

private lemma addCrosscap_sameEdge_old_iff {M : Map} (x u v : Fin M.F) :
    (M.addCrosscap x).SameEdge (M.oldFlag u) (M.oldFlag v) ↔ M.SameEdge u v := by
  constructor
  · intro h
    let cls : Fin (M.addCrosscap x).F → Option (Quot M.eStep) := fun z =>
      if hz : z.1 < M.F then some (Quot.mk M.eStep ⟨z.1, hz⟩) else none
    have hcls_old : ∀ w : Fin M.F, cls (M.oldFlag w) = some (Quot.mk M.eStep w) := fun w => by
      simp [cls, Map.oldFlag, w.2]
    have hinv : ∀ a b, (M.addCrosscap x).eStep a b → cls a = cls b := by
      rintro a _ (rfl | rfl)
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT0 (M.oldFlag w))
          rw [M.extT0_old, hcls_old, hcls_old]; exact congrArg some (M.sameEdge_t0 w)
        all_goals change cls _ = cls (M.extT0 _); simp [cls, Map.extT0, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
      · rcases M.cases_add4 a with ⟨w, rfl⟩ | rfl | rfl | rfl | rfl
        · change cls (M.oldFlag w) = cls (M.extT2 (M.oldFlag w))
          rw [M.extT2_old, hcls_old, hcls_old]; exact congrArg some (M.sameEdge_t2 w)
        all_goals change cls _ = cls (M.extT2 _); simp [cls, Map.extT2, Map.newFlag0, Map.newFlag1, Map.newFlag2, Map.newFlag3]
    have hEq := eqvGen_cls_eq' cls hinv (Map.sameEdge_iff_eqvGen.mp h)
    rw [hcls_old u, hcls_old v] at hEq
    exact Option.some.inj hEq
  · intro h
    refine Map.sameEdge_iff_eqvGen.mpr (eqvGen_map_eqvGen' M.oldFlag ?_ (Map.sameEdge_iff_eqvGen.mp h))
    rintro a _ (rfl | rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inl (M.extT0_old a).symm)
    · exact Relation.EqvGen.rel _ _ (Or.inr (M.extT2_old a).symm)

private def handleOld (M : Map) (x : Fin M.F) (u : Fin M.F) : Fin (M.addHandle x).F :=
  ⟨u.1, by dsimp [Map.addHandle]; omega⟩

private lemma addHandle_sameVertex_old_iff {M : Map} (hM : M.IsClosed) (x u v : Fin M.F) :
    (M.addHandle x).SameVertex (handleOld M x u) (handleOld M x v) ↔ M.SameVertex u v := by
  have hF8 : (M.addHandle x).F = M.F + 8 := rfl
  let hN : Fin 8 → Fin (M.addHandle x).F := fun k => ⟨M.F + k.1, by rw [hF8]; omega⟩
  have hcases : ∀ z : Fin (M.addHandle x).F, (∃ w : Fin M.F, z = handleOld M x w) ∨ ∃ k : Fin 8, z = hN k := by
    intro z
    have hzF : z.1 < M.F + 8 := hF8 ▸ z.2
    by_cases h : z.1 < M.F
    · exact Or.inl ⟨⟨z.1, h⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨z.1 - M.F, by omega⟩, Fin.ext (by dsimp [hN]; omega)⟩
  have ht1_x : (M.addHandle x).t1 (handleOld M x x) = hN 0 := by simp [Map.addHandle, handleOld, hN, x.2]
  have ht1_t1x : (M.addHandle x).t1 (handleOld M x (M.t1 x)) = hN 5 := by
    simp [Map.addHandle, handleOld, hN, (M.t1 x).2, hM.t1_ne x]
  have ht1_other : ∀ w : Fin M.F, w ≠ x → w ≠ M.t1 x →
      (M.addHandle x).t1 (handleOld M x w) = handleOld M x (M.t1 w) := fun w h1 h2 => by
    simp [Map.addHandle, handleOld, w.2, h1, h2]
  have ht2_old : ∀ w : Fin M.F, (M.addHandle x).t2 (handleOld M x w) = handleOld M x (M.t2 w) := fun w => by
    simp [Map.addHandle, handleOld, w.2]
  constructor
  · intro h
    let cls : Fin (M.addHandle x).F → Quot M.vStep := fun z =>
      if hz : z.1 < M.F then Quot.mk M.vStep ⟨z.1, hz⟩ else Quot.mk M.vStep x
    have hcls_old : ∀ w : Fin M.F, cls (handleOld M x w) = Quot.mk M.vStep w := fun w => by
      simp [cls, handleOld, w.2]
    have hcls_new : ∀ k : Fin 8, cls (hN k) = Quot.mk M.vStep x := fun k => by
      simp [cls, hN, show ¬ M.F + k.1 < M.F by omega]
    have hinv : ∀ a b, (M.addHandle x).vStep a b → cls a = cls b := by
      rintro a _ (rfl | rfl)
      · rcases hcases a with ⟨w, rfl⟩ | ⟨k, rfl⟩
        · by_cases h1 : w = x
          · subst h1; rw [ht1_x, hcls_old, hcls_new]
          · by_cases h2 : w = M.t1 x
            · subst h2; rw [ht1_t1x, hcls_old, hcls_new]; exact (M.sameVertex_t1 x).symm
            · rw [ht1_other w h1 h2, hcls_old, hcls_old]; exact M.sameVertex_t1 w
        · fin_cases k
          · change cls (hN 0) = cls ((M.addHandle x).t1 (hN 0))
            rw [show (M.addHandle x).t1 (hN 0) = handleOld M x x by simp [Map.addHandle, hN, handleOld],
              hcls_old, hcls_new]
          · simp [Map.addHandle, cls, hN]
          · simp [Map.addHandle, cls, hN]
          · simp [Map.addHandle, cls, hN]
          · simp [Map.addHandle, cls, hN]
          · change cls (hN 5) = cls ((M.addHandle x).t1 (hN 5))
            rw [show (M.addHandle x).t1 (hN 5) = handleOld M x (M.t1 x) by simp [Map.addHandle, hN, handleOld],
              hcls_old, hcls_new]; exact M.sameVertex_t1 x
          · simp [Map.addHandle, cls, hN]
          · simp [Map.addHandle, cls, hN]
      · rcases hcases a with ⟨w, rfl⟩ | ⟨k, rfl⟩
        · rw [ht2_old, hcls_old, hcls_old]; exact M.sameVertex_t2 w
        · fin_cases k <;> simp [Map.addHandle, cls, hN]
    have hEq := eqvGen_cls_eq' cls hinv (Map.sameVertex_iff_eqvGen.mp h)
    rwa [hcls_old u, hcls_old v] at hEq
  · intro h
    have hx_to_t1x : Relation.EqvGen (M.addHandle x).vStep (handleOld M x x) (handleOld M x (M.t1 x)) := by
      refine Relation.EqvGen.trans _ (hN 0) _ (Relation.EqvGen.rel _ _ (Or.inl ht1_x.symm)) ?_
      refine Relation.EqvGen.trans _ (hN 2) _ (Relation.EqvGen.rel _ _ (Or.inr (by simp [Map.addHandle, hN]))) ?_
      refine Relation.EqvGen.trans _ (hN 4) _ (Relation.EqvGen.rel _ _ (Or.inl (by simp [Map.addHandle, hN]))) ?_
      refine Relation.EqvGen.trans _ (hN 6) _ (Relation.EqvGen.rel _ _ (Or.inr (by simp [Map.addHandle, hN]))) ?_
      refine Relation.EqvGen.trans _ (hN 3) _ (Relation.EqvGen.rel _ _ (Or.inl (by simp [Map.addHandle, hN]))) ?_
      refine Relation.EqvGen.trans _ (hN 1) _ (Relation.EqvGen.rel _ _ (Or.inr (by simp [Map.addHandle, hN]))) ?_
      refine Relation.EqvGen.trans _ (hN 7) _ (Relation.EqvGen.rel _ _ (Or.inl (by simp [Map.addHandle, hN]))) ?_
      refine Relation.EqvGen.trans _ (hN 5) _ (Relation.EqvGen.rel _ _ (Or.inr (by simp [Map.addHandle, hN]))) ?_
      exact Relation.EqvGen.rel _ _ (Or.inl (by simp [Map.addHandle, hN, handleOld]))
    have hstep : ∀ a b : Fin M.F, M.vStep a b →
        Relation.EqvGen (M.addHandle x).vStep (handleOld M x a) (handleOld M x b) := by
      rintro a _ (rfl | rfl)
      · by_cases h1 : a = x
        · subst h1; exact hx_to_t1x
        · by_cases h2 : a = M.t1 x
          · subst h2; rw [hM.t1_t1]; exact hx_to_t1x.symm
          · exact Relation.EqvGen.rel _ _ (Or.inl (ht1_other a h1 h2).symm)
      · exact Relation.EqvGen.rel _ _ (Or.inr (ht2_old a).symm)
    exact Map.sameVertex_iff_eqvGen.mpr (eqvGen_map_eqvGen' (handleOld M x) hstep (Map.sameVertex_iff_eqvGen.mp h))

private lemma addHandle_sameEdge_old_iff {M : Map} (x u v : Fin M.F) :
    (M.addHandle x).SameEdge (handleOld M x u) (handleOld M x v) ↔ M.SameEdge u v := by
  have hF8 : (M.addHandle x).F = M.F + 8 := rfl
  have ht0_old : ∀ w : Fin M.F, (M.addHandle x).t0 (handleOld M x w) = handleOld M x (M.t0 w) := fun w => by
    simp [Map.addHandle, handleOld, w.2]
  have ht2_old : ∀ w : Fin M.F, (M.addHandle x).t2 (handleOld M x w) = handleOld M x (M.t2 w) := fun w => by
    simp [Map.addHandle, handleOld, w.2]
  constructor
  · intro h
    let cls : Fin (M.addHandle x).F → Option (Quot M.eStep) := fun z =>
      if hz : z.1 < M.F then some (Quot.mk M.eStep ⟨z.1, hz⟩) else none
    have hcls_old : ∀ w : Fin M.F, cls (handleOld M x w) = some (Quot.mk M.eStep w) := fun w => by
      simp [cls, handleOld, w.2]
    let hN : Fin 8 → Fin (M.addHandle x).F := fun k => ⟨M.F + k.1, by rw [hF8]; omega⟩
    have hcases : ∀ z : Fin (M.addHandle x).F, (∃ w : Fin M.F, z = handleOld M x w) ∨ ∃ k : Fin 8, z = hN k := by
      intro z
      have hzF : z.1 < M.F + 8 := hF8 ▸ z.2
      by_cases hz : z.1 < M.F
      · exact Or.inl ⟨⟨z.1, hz⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨z.1 - M.F, by omega⟩, Fin.ext (by dsimp [hN]; omega)⟩
    have hinv : ∀ a b, (M.addHandle x).eStep a b → cls a = cls b := by
      rintro a _ (rfl | rfl)
      · rcases hcases a with ⟨w, rfl⟩ | ⟨k, rfl⟩
        · rw [ht0_old, hcls_old, hcls_old]; exact congrArg some (M.sameEdge_t0 w)
        · fin_cases k <;> simp [Map.addHandle, cls, hN]
      · rcases hcases a with ⟨w, rfl⟩ | ⟨k, rfl⟩
        · rw [ht2_old, hcls_old, hcls_old]; exact congrArg some (M.sameEdge_t2 w)
        · fin_cases k <;> simp [Map.addHandle, cls, hN]
    have hEq := eqvGen_cls_eq' cls hinv (Map.sameEdge_iff_eqvGen.mp h)
    rw [hcls_old u, hcls_old v] at hEq
    exact Option.some.inj hEq
  · intro h
    refine Map.sameEdge_iff_eqvGen.mpr (eqvGen_map_eqvGen' (handleOld M x) ?_ (Map.sameEdge_iff_eqvGen.mp h))
    rintro a _ (rfl | rfl)
    · exact Relation.EqvGen.rel _ _ (Or.inl (ht0_old a).symm)
    · exact Relation.EqvGen.rel _ _ (Or.inr (ht2_old a).symm)

private lemma embedsIn_addCrosscap {H : Graph} {χ : ℤ} {o : Prop}
    (hemb : H.EmbedsIn χ o) : H.EmbedsIn (χ - 1) False := by
  obtain ⟨M, hM, hχ, _, φ, ψ, hφ, hψ, hends⟩ := hemb
  let x : Fin M.F := ⟨0, hM.F_pos⟩
  refine ⟨M.addCrosscap x, Map.addCrosscap_isClosed hM x,
    by rw [Map.eulerChar_addCrosscap hM x, hχ],
    ⟨fun h => Map.not_isOrientable_addCrosscap M x h, False.elim⟩,
    fun u => M.oldFlag (φ u), fun j => M.oldFlag (ψ j), ?_, ?_, ?_⟩
  · intro u hu v hv hsv
    exact hφ u hu v hv ((addCrosscap_sameVertex_old_iff hM x _ _).mp hsv)
  · intro i j hse
    exact hψ i j ((addCrosscap_sameEdge_old_iff x _ _).mp hse)
  · intro j
    refine ⟨(addCrosscap_sameVertex_old_iff hM x _ _).mpr (hends j).1, ?_⟩
    change (M.addCrosscap x).SameVertex (M.extT0 (M.oldFlag (ψ j))) (M.oldFlag (φ (H.edge j).2))
    rw [M.extT0_old]
    exact (addCrosscap_sameVertex_old_iff hM x _ _).mpr (hends j).2

private lemma embedsIn_addHandle {H : Graph} {χ : ℤ} {o : Prop}
    (hemb : H.EmbedsIn χ o) : H.EmbedsIn (χ - 2) o := by
  obtain ⟨M, hM, hχ, ho, φ, ψ, hφ, hψ, hends⟩ := hemb
  let x : Fin M.F := ⟨0, hM.F_pos⟩
  refine ⟨M.addHandle x, Map.addHandle_isClosed hM x,
    by rw [Map.eulerChar_addHandle hM x, hχ],
    (Map.isOrientable_addHandle_iff hM x).trans ho,
    fun u => handleOld M x (φ u), fun j => handleOld M x (ψ j), ?_, ?_, ?_⟩
  · intro u hu v hv hsv
    exact hφ u hu v hv ((addHandle_sameVertex_old_iff hM x _ _).mp hsv)
  · intro i j hse
    exact hψ i j ((addHandle_sameEdge_old_iff x _ _).mp hse)
  · intro j
    refine ⟨(addHandle_sameVertex_old_iff hM x _ _).mpr (hends j).1, ?_⟩
    have ht0 : (M.addHandle x).t0 (handleOld M x (ψ j)) = handleOld M x (M.t0 (ψ j)) := by
      simp [Map.addHandle, handleOld, (ψ j).2]
    rw [ht0]
    exact (addHandle_sameVertex_old_iff hM x _ _).mpr (hends j).2

private lemma embedsIn_sub_two_mul {H : Graph} {χ : ℤ} {o : Prop}
    (hemb : H.EmbedsIn χ o) : ∀ k : ℕ, H.EmbedsIn (χ - 2 * (k : ℤ)) o := by
  intro k; induction k with
  | zero => simpa using hemb
  | succ k ih =>
    have := embedsIn_addHandle ih
    rwa [show χ - 2 * (k : ℤ) - 2 = χ - 2 * ((k + 1 : ℕ) : ℤ) by omega] at this

private lemma embedsIn_nonorientable_sub {H : Graph} {χ : ℤ} {o : Prop}
    (hemb : H.EmbedsIn χ o) : ∀ k : ℕ, 1 ≤ k → H.EmbedsIn (χ - (k : ℤ)) False := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using embedsIn_addCrosscap hemb
    · have := embedsIn_addCrosscap (ih hkpos)
      rwa [show χ - (k : ℤ) - 1 = χ - ((k + 1 : ℕ) : ℤ) by omega] at this

/-! ### Connecting a simple graph with `m ≥ 1` edges into a connected untwisted rotation system -/

private def graphOfEdgeList (n : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ∃ e ∈ es, (e.1 = u.1 ∧ e.2 = v.1) ∨ (e.1 = v.1 ∧ e.2 = u.1)
  symm := ⟨fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma exists_connected_extension (n : ℕ) (es₀ : List (ℕ × ℕ))
    (hvalid : ∀ e ∈ es₀, e.1 < n ∧ e.2 < n)
    (hnonloop : ∃ e ∈ es₀, e.1 ≠ e.2) :
    ∃ extra : List (ℕ × ℕ),
      (∀ e ∈ extra, e.1 < n ∧ e.2 < n) ∧
      extra.length + 2 ≤ n ∧
      (graphOfEdgeList n (es₀ ++ extra)).Connected := by
  classical
  have hn2 : 2 ≤ n := by
    obtain ⟨e, he, hne⟩ := hnonloop
    have hv := hvalid e he; omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hstep_gen : ∀ (k : ℕ) (es : List (ℕ × ℕ)),
      (∀ e ∈ es, e.1 < n ∧ e.2 < n) →
      Nat.card (graphOfEdgeList n es).ConnectedComponent ≤ k + 1 →
      ∃ extra : List (ℕ × ℕ),
        (∀ e ∈ extra, e.1 < n ∧ e.2 < n) ∧
        extra.length ≤ k ∧
        (graphOfEdgeList n (es ++ extra)).Connected := by
    intro k
    induction k with
    | zero =>
      intro es _ hcard
      refine ⟨[], fun _ h => by simp at h, le_rfl, ?_⟩
      rw [List.append_nil]
      refine SimpleGraph.Connected.mk fun u v => ?_
      have : Nonempty (graphOfEdgeList n es).ConnectedComponent :=
        ⟨(graphOfEdgeList n es).connectedComponentMk u⟩
      have hsub : Subsingleton (graphOfEdgeList n es).ConnectedComponent :=
        Finite.card_le_one_iff_subsingleton.mp (by simpa using hcard)
      exact SimpleGraph.ConnectedComponent.exact (hsub.elim _ _)
    | succ k ih =>
      intro es hval hcard
      by_cases hconn : (graphOfEdgeList n es).Connected
      · exact ⟨[], fun _ h => by simp at h, Nat.zero_le _, by simpa using hconn⟩
      · have hnot_all : ∃ u v : Fin n, ¬ (graphOfEdgeList n es).Reachable u v := by
          by_contra hall; push Not at hall
          exact hconn (SimpleGraph.Connected.mk hall)
        obtain ⟨u, v, hnr⟩ := hnot_all
        let es' := es ++ [(u.1, v.1)]
        have hval' : ∀ e ∈ es', e.1 < n ∧ e.2 < n := by
          intro e he; simp only [es', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with he | rfl
          · exact hval e he
          · exact ⟨u.2, v.2⟩
        have hcard_lt : Nat.card (graphOfEdgeList n es').ConnectedComponent <
            Nat.card (graphOfEdgeList n es).ConnectedComponent := by
          let f : (graphOfEdgeList n es).ConnectedComponent → (graphOfEdgeList n es').ConnectedComponent :=
            SimpleGraph.ConnectedComponent.lift
              (fun w => (graphOfEdgeList n es').connectedComponentMk w)
              (fun a b walk => by
                induction walk with
                | nil => intro _; rfl
                | @cons x y _ hxy _ ihw =>
                  intro hp
                  refine (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ?_)).trans (ihw hp.of_cons)
                  exact ⟨hxy.1, by obtain ⟨e, he, h⟩ := hxy.2; exact ⟨e, List.mem_append_left _ he, h⟩⟩)
          have hsurj : Function.Surjective f := fun c => by
            induction c using SimpleGraph.ConnectedComponent.ind with
            | _ w => exact ⟨(graphOfEdgeList n es).connectedComponentMk w, rfl⟩
          have hnot_inj : ¬ Function.Injective f := fun hinj => by
            have hEq : f ((graphOfEdgeList n es).connectedComponentMk u) =
                f ((graphOfEdgeList n es).connectedComponentMk v) := by
              apply SimpleGraph.ConnectedComponent.sound
              exact SimpleGraph.Adj.reachable ⟨fun h => hnr (h ▸ SimpleGraph.Reachable.refl _),
                (u.1, v.1), List.mem_append_right _ (by simp), Or.inl ⟨rfl, rfl⟩⟩
            exact hnr (SimpleGraph.ConnectedComponent.exact (hinj hEq))
          have hle := Nat.card_le_card_of_surjective f hsurj
          by_contra hge; push Not at hge
          have heq_card : Nat.card (graphOfEdgeList n es').ConnectedComponent =
              Nat.card (graphOfEdgeList n es).ConnectedComponent := le_antisymm hle hge
          have := Fintype.ofFinite (graphOfEdgeList n es).ConnectedComponent
          have := Fintype.ofFinite (graphOfEdgeList n es').ConnectedComponent
          have hcard_fin : Fintype.card (graphOfEdgeList n es).ConnectedComponent =
              Fintype.card (graphOfEdgeList n es').ConnectedComponent := by
            simpa [Nat.card_eq_fintype_card] using heq_card.symm
          have hinj : Function.Injective f :=
            (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_fin⟩ |>.1
          exact hnot_inj hinj
        obtain ⟨extra', hex_val, hex_len, hex_conn⟩ := ih es' hval' (by omega)
        refine ⟨(u.1, v.1) :: extra', ?_, by simp; omega, ?_⟩
        · intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨u.2, v.2⟩
          · exact hex_val e he'
        · simpa [es', List.append_assoc] using hex_conn
  -- Initially `Nat.card ConnectedComponent ≤ n - 1` because `hnonloop` merges 2 distinct vertices!
  have hcard0 : Nat.card (graphOfEdgeList n es₀).ConnectedComponent ≤ (n - 2) + 1 := by
    obtain ⟨e, he, hne⟩ := hnonloop
    have hv := hvalid e he
    let u : Fin n := ⟨e.1, hv.1⟩
    let v : Fin n := ⟨e.2, hv.2⟩
    have huv : u ≠ v := fun h => hne (congrArg Fin.val h)
    let g : { w : Fin n // w ≠ v } → (graphOfEdgeList n es₀).ConnectedComponent :=
      fun w => (graphOfEdgeList n es₀).connectedComponentMk w.1
    have hsurj : Function.Surjective g := fun c => by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ w =>
        by_cases hw : w = v
        · subst hw
          refine ⟨⟨u, huv⟩, SimpleGraph.ConnectedComponent.sound ?_⟩
          exact SimpleGraph.Adj.reachable ⟨huv, e, he, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨w, hw⟩, rfl⟩
    have hle := Nat.card_le_card_of_surjective g hsurj
    have hsub_card : Nat.card { w : Fin n // w ≠ v } = n - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_subtype_eq]
    omega
  obtain ⟨extra, hval, hlen, hconn⟩ := hstep_gen (n - 2) es₀ hvalid hcard0
  exact ⟨extra, hval, by omega, hconn⟩

/-- Given a connected multigraph on `Fin n` with `m ≥ 1` edges, build a valid connected untwisted
`SignedRotation` on those exact vertices and edges. -/
private lemma exists_untwisted_rotation (n : ℕ) (es : List (ℕ × ℕ))
    (hvalid : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hm_pos : 0 < es.length)
    (hconn : (graphOfEdgeList n es).Connected) :
    ∃ S : SignedRotation,
      ∃ (hSn : S.n = n) (hSm : S.m = es.length), S.IsValid ∧ S.IsConnected ∧
      (∀ e : Fin S.m, S.sign e = true) ∧
      (∀ (j : Fin es.length),
        (S.vert (⟨j.1, hSm.symm ▸ j.2⟩, false)).1 = (es[j.1]'j.2).1 ∧
        (S.vert (⟨j.1, hSm.symm ▸ j.2⟩, true)).1 = (es[j.1]'j.2).2) := by
  classical
  let m := es.length
  let vertFn : Fin m × Bool → Fin n := fun p =>
    if p.2 then ⟨(es[p.1.1]'p.1.2).2, (hvalid _ (List.getElem_mem p.1.2)).2⟩
    else ⟨(es[p.1.1]'p.1.2).1, (hvalid _ (List.getElem_mem p.1.2)).1⟩
  let dartEquiv : Fin (2 * m) ≃ Fin m × Bool :=
    { toFun := fun i => (⟨i.1 / 2, by omega⟩, i.1 % 2 == 1)
      invFun := fun p => ⟨2 * p.1.1 + p.2.toNat, by cases p.2 <;> simp <;> omega⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext; dsimp only
        have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
        rcases h with h | h <;> simp [h] <;> omega
      right_inv := fun ⟨⟨e, he⟩, b⟩ => by cases b <;> simp <;> omega }
  let fiber (v : Fin n) : List (Fin m × Bool) :=
    ((List.finRange (2 * m)).map dartEquiv).filter fun d => decide (vertFn d = v)
  have hfiber_nd : ∀ v : Fin n, (fiber v).Nodup := fun v =>
    ((List.nodup_finRange (2 * m)).map dartEquiv.injective).sublist List.filter_sublist
  have hmem_fiber : ∀ (v : Fin n) (d : Fin m × Bool), d ∈ fiber v ↔ vertFn d = v := by
    intro v d
    simp only [fiber, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨dartEquiv.symm d, by simp⟩, h⟩⟩
  have hfiber_ne : ∀ v : Fin n, 0 < (fiber v).length := by
    intro v
    by_cases hn1 : n ≤ 1
    · have hv0 : vertFn (⟨0, hm_pos⟩, false) = v := Fin.ext (by have := (vertFn (⟨0, hm_pos⟩, false)).2; have := v.2; omega)
      exact List.length_pos_of_mem ((hmem_fiber v _).mpr hv0)
    · push Not at hn1
      let w : Fin n := if v.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hvw : v ≠ w := by
        intro h; have hval := congrArg Fin.val h; dsimp only [w] at hval
        by_cases hv0 : v.1 = 0
        · rw [if_pos hv0] at hval; dsimp at hval; omega
        · rw [if_neg hv0] at hval; dsimp at hval; omega
      obtain ⟨p⟩ := hconn v w
      match p with
      | .nil => exact absurd rfl hvw
      | .cons hadj _ =>
        obtain ⟨_, e, he, h1 | h2⟩ := hadj
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp he
          have hEq : vertFn (⟨j, hj⟩, false) = v := Fin.ext (by simp [vertFn, hj_eq, h1.1])
          exact List.length_pos_of_mem ((hmem_fiber v _).mpr hEq)
        · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp he
          have hEq : vertFn (⟨j, hj⟩, true) = v := Fin.ext (by simp [vertFn, hj_eq, h2.2])
          exact List.length_pos_of_mem ((hmem_fiber v _).mpr hEq)
  -- Cyclic shift permutation on each fiber!
  let nextIn (d : Fin m × Bool) : Fin m × Bool :=
    let L := fiber (vertFn d)
    have hL : 0 < L.length := hfiber_ne (vertFn d)
    L[(L.idxOf d + 1) % L.length]'(Nat.mod_lt _ hL)
  let prevIn (d : Fin m × Bool) : Fin m × Bool :=
    let L := fiber (vertFn d)
    have hL : 0 < L.length := hfiber_ne (vertFn d)
    L[(L.idxOf d + L.length - 1) % L.length]'(Nat.mod_lt _ hL)
  have hnext_vert : ∀ d, vertFn (nextIn d) = vertFn d := fun d =>
    (hmem_fiber _ _).mp (List.getElem_mem _)
  have hprev_vert : ∀ d, vertFn (prevIn d) = vertFn d := fun d =>
    (hmem_fiber _ _).mp (List.getElem_mem _)
  have hnext_idx : ∀ d, (fiber (vertFn d)).idxOf (nextIn d) =
      ((fiber (vertFn d)).idxOf d + 1) % (fiber (vertFn d)).length := by
    intro d
    exact List.Nodup.idxOf_getElem (hfiber_nd (vertFn d)) _ _
  have hprev_idx : ∀ d, (fiber (vertFn d)).idxOf (prevIn d) =
      ((fiber (vertFn d)).idxOf d + (fiber (vertFn d)).length - 1) % (fiber (vertFn d)).length := by
    intro d
    exact List.Nodup.idxOf_getElem (hfiber_nd (vertFn d)) _ _
  let rotPerm : Equiv.Perm (Fin m × Bool) :=
    { toFun := nextIn
      invFun := prevIn
      left_inv := fun d => by
        have hv : vertFn (nextIn d) = vertFn d := hnext_vert d
        have hmem := (hmem_fiber (vertFn d) d).mpr rfl
        have hidx_lt : (fiber (vertFn d)).idxOf d < (fiber (vertFn d)).length := List.idxOf_lt_length_of_mem hmem
        have hL_pos := hfiber_ne (vertFn d)
        dsimp only [prevIn]
        rw [hv, hnext_idx d]
        set L := fiber (vertFn d)
        set i := L.idxOf d
        have hmod : ((i + 1) % L.length + L.length - 1) % L.length = i := by
          by_cases h1 : i + 1 < L.length
          · rw [Nat.mod_eq_of_lt h1, show i + 1 + L.length - 1 = i + L.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hidx_lt]
          · have hi' : i = L.length - 1 := by omega
            rw [hi', Nat.sub_add_cancel hL_pos, Nat.mod_self, Nat.zero_add,
              Nat.mod_eq_of_lt (by omega)]
        rw [show L[((i + 1) % L.length + L.length - 1) % L.length]'(Nat.mod_lt _ hL_pos) = L[i]'hidx_lt from by
          congr 1]
        exact List.getElem_idxOf hidx_lt
      right_inv := fun d => by
        have hv : vertFn (prevIn d) = vertFn d := hprev_vert d
        have hmem := (hmem_fiber (vertFn d) d).mpr rfl
        have hidx_lt : (fiber (vertFn d)).idxOf d < (fiber (vertFn d)).length := List.idxOf_lt_length_of_mem hmem
        have hL_pos := hfiber_ne (vertFn d)
        dsimp only [nextIn]
        rw [hv, hprev_idx d]
        set L := fiber (vertFn d)
        set i := L.idxOf d
        have hmod : ((i + L.length - 1) % L.length + 1) % L.length = i := by
          by_cases h0 : i = 0
          · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
              Nat.sub_add_cancel hL_pos, Nat.mod_self]
          · rw [show i + L.length - 1 = (i - 1) + L.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i - 1 < L.length), Nat.sub_add_cancel (by omega),
              Nat.mod_eq_of_lt hidx_lt]
        rw [show L[((i + L.length - 1) % L.length + 1) % L.length]'(Nat.mod_lt _ hL_pos) = L[i]'hidx_lt from by
          congr 1]
        exact List.getElem_idxOf hidx_lt }
  let S : SignedRotation :=
    { n := n
      m := m
      vert := vertFn
      rot := rotPerm
      sign := fun _ => true }
  have hV : S.IsValid := by
    refine ⟨hnext_vert, ?_, ?_⟩
    · intro v
      have hpos := hfiber_ne v
      exact ⟨(fiber v)[0]'hpos, (hmem_fiber v _).mp (List.getElem_mem hpos)⟩
    · intro d₁ d₂ hv
      have hmem1 := (hmem_fiber (vertFn d₁) d₁).mpr rfl
      have hmem2 := (hmem_fiber (vertFn d₁) d₂).mpr hv.symm
      set L := fiber (vertFn d₁)
      have hL_pos := hfiber_ne (vertFn d₁)
      have hiter : ∀ t : ℕ, S.rot^[t] d₁ = L[(L.idxOf d₁ + t) % L.length]'(Nat.mod_lt _ hL_pos) := by
        intro t; induction t with
        | zero =>
          simp only [Function.iterate_zero_apply, Nat.add_zero]
          have hlt := List.idxOf_lt_length_of_mem hmem1
          rw [show L[L.idxOf d₁ % L.length]'(Nat.mod_lt _ hL_pos) = L[L.idxOf d₁]'hlt from by
            congr 1; exact Nat.mod_eq_of_lt hlt]
          exact (List.getElem_idxOf hlt).symm
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          set d' := L[(L.idxOf d₁ + t) % L.length]'(Nat.mod_lt _ hL_pos)
          have hvd' : vertFn d' = vertFn d₁ := (hmem_fiber (vertFn d₁) d').mp (List.getElem_mem _)
          change nextIn d' = _
          dsimp only [nextIn]
          have hidx' : L.idxOf d' = (L.idxOf d₁ + t) % L.length := List.Nodup.idxOf_getElem (hfiber_nd _) _ _
          have hstep_eq : ((L.idxOf d' + 1) % L.length) = (L.idxOf d₁ + (t + 1)) % L.length := by
            rw [hidx', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hget_eq : ∀ (L₁ L₂ : List (Fin m × Bool)) (hL : L₁ = L₂) (i₁ i₂ : ℕ) (hi₁ : i₁ < L₁.length) (hi₂ : i₂ < L₂.length),
              i₁ = i₂ → L₁[i₁]'hi₁ = L₂[i₂]'hi₂ := by
            intro L₁ L₂ hL i₁ i₂ hi₁ hi₂ hi; subst hL; subst hi; rfl
          have hidx_eq : (fiber (vertFn d')).idxOf d' = L.idxOf d' := by rw [hvd']
          have hlen_eq : (fiber (vertFn d')).length = L.length := by rw [hvd']
          exact hget_eq (fiber (vertFn d')) L (congrArg fiber hvd') _ _ _ _ (by rw [hidx_eq, hlen_eq]; exact hstep_eq)
      have hi1 := List.idxOf_lt_length_of_mem hmem1
      have hi2 := List.idxOf_lt_length_of_mem hmem2
      refine ⟨(L.idxOf d₂ + L.length - L.idxOf d₁) % L.length, ?_⟩
      rw [hiter]
      have hmod : (L.idxOf d₁ + (L.idxOf d₂ + L.length - L.idxOf d₁) % L.length) % L.length = L.idxOf d₂ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show L.idxOf d₁ + (L.idxOf d₂ + L.length - L.idxOf d₁) = L.idxOf d₂ + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi2]
      rw [show L[(L.idxOf d₁ + (L.idxOf d₂ + L.length - L.idxOf d₁) % L.length) % L.length]'(Nat.mod_lt _ hL_pos) =
        L[L.idxOf d₂]'hi2 from by congr 1]
      exact List.getElem_idxOf hi2
  have hC : S.IsConnected := by
    have : Nonempty (Fin S.n) := ⟨⟨0, by have := hvalid _ (List.getElem_mem hm_pos); dsimp [S]; omega⟩⟩
    refine ⟨hm_pos, SimpleGraph.Connected.mk fun u v => ?_⟩
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b _ hab _ ih =>
      obtain ⟨hne, e, he, h1 | h2⟩ := hab
      · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp he
        have hadj : S.adj.Adj a b := ⟨hne, ⟨j, hj⟩, Or.inl ⟨Fin.ext (by simp [S, vertFn, hj_eq, h1.1]),
          Fin.ext (by simp [S, vertFn, hj_eq, h1.2])⟩⟩
        exact (SimpleGraph.Adj.reachable hadj).trans ih
      · obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp he
        have hadj : S.adj.Adj a b := ⟨hne, ⟨j, hj⟩, Or.inr ⟨Fin.ext (by simp [S, vertFn, hj_eq, h2.1]),
          Fin.ext (by simp [S, vertFn, hj_eq, h2.2])⟩⟩
        exact (SimpleGraph.Adj.reachable hadj).trans ih
  refine ⟨S, rfl, rfl, hV, hC, fun _ => rfl, fun j => ?_⟩
  simp [S, vertFn]

/-- **Lemma 10.9 (Part 1, surface admissibility of length-`α` words):**
For every nonplanar simple graph `H` with `α = Nat.choose H.n 2`, every surface word `W` of length
`α` describes a closed surface admitting an embedding of `H`. -/
public theorem surfaceWord_admits_of_length_alpha {H : Graph} (hS : H.IsSimple)
    (hnp : ¬ H.EmbedsIn 2 True) (W : SurfaceWord) (hW : W.length = Nat.choose H.n 2) :
    H.EmbedsIn W.eulerChar (W.isOrientable = true) := by
  have ⟨hm_pos, hn_ge2, hm_le⟩ := nonplanar_simple_bounds hS hnp
  have hm_len : 0 < H.edges.length := hm_pos
  have hnonloop : ∃ e ∈ H.edges, e.1 ≠ e.2 :=
    ⟨H.edges[0]'hm_len, List.getElem_mem hm_len, hS.2.1 _ (List.getElem_mem hm_len)⟩
  obtain ⟨extra, hex_val, hex_len, hconn⟩ := exists_connected_extension H.n H.edges hS.1 hnonloop
  let es := H.edges ++ extra
  have hes_val : ∀ e ∈ es, e.1 < H.n ∧ e.2 < H.n := fun e he => by
    rcases List.mem_append.mp he with h1 | h2
    · exact hS.1 e h1
    · exact hex_val e h2
  obtain ⟨S, hSn, hSm, hSV, hSC, hSsign, hSends⟩ :=
    exists_untwisted_rotation H.n es hes_val (by simp [es]; omega) hconn
  have hcl : S.toMap.IsClosed := SignedRotation.toMap_isClosed hSV hSC
  have hori : S.toMap.IsOrientable :=
    (SignedRotation.toMap_isOrientable_iff hSV).mpr ⟨fun _ => true, fun e => by
      simp [SignedRotation.switchSign, hSsign e]⟩
  have hF_pos : 0 < Nat.card (Quot S.toMap.fStep) := by
    have : Nonempty (Quot S.toMap.fStep) := ⟨Quot.mk _ ⟨0, hcl.F_pos⟩⟩
    exact Nat.card_pos
  have hV_c : Nat.card (Quot S.toMap.vStep) = H.n := by rw [SignedRotation.card_vStep_toMap hSV, hSn]
  have hE_c : Nat.card (Quot S.toMap.eStep) = H.m + extra.length := by
    rw [SignedRotation.card_eStep_toMap, hSm]; simp [es, Graph.m]
  have hchi_ge : (2 : ℤ) - ((H.m - 1 : ℕ) : ℤ) ≤ S.toMap.eulerChar := by
    unfold Map.eulerChar; rw [hV_c, hE_c]; omega
  have hchi_le2 := Map.eulerChar_le_two hcl
  have heven := Map.even_eulerChar_of_isOrientable hcl hori
  -- `H` embeds in `S.toMap`!
  have hemb0 : H.EmbedsIn S.toMap.eulerChar True := by
    let φ : ℕ → Fin S.toMap.F := fun u =>
      if hu : u < H.n then
        let v : Fin S.n := ⟨u, hSn.symm ▸ hu⟩
        S.toMapEquiv.symm ((hSV.2.1 v).choose, false)
      else ⟨0, hcl.F_pos⟩
    let ψ : Fin H.m → Fin S.toMap.F := fun j =>
      S.toMapEquiv.symm ((⟨j.1, by rw [hSm]; simp [es, Graph.m] at j ⊢; omega⟩, false), false)
    have hφ_vert : ∀ u (hu : u < H.n), (S.vert (S.toMapEquiv (φ u)).1).1 = u := by
      intro u hu
      simp only [φ, hu, ↓reduceDIte, Equiv.apply_symm_apply]
      exact congrArg Fin.val (hSV.2.1 ⟨u, hSn.symm ▸ hu⟩).choose_spec
    refine ⟨S.toMap, hcl, rfl, ⟨fun _ => trivial, fun _ => hori⟩, φ, ψ, ?_, ?_, ?_⟩
    · intro u hu v hv hsv
      have h := congrArg Fin.val ((SignedRotation.sameVertex_toMap_iff hSV).mp hsv)
      rwa [hφ_vert u hu, hφ_vert v hv] at h
    · intro i j hse
      have h := congrArg Fin.val (SignedRotation.sameEdge_toMap_iff.mp hse)
      simp only [ψ, Equiv.apply_symm_apply] at h
      exact Fin.ext h
    · intro j
      have hj_es : j.1 < es.length := by simp [es, Graph.m] at j ⊢; omega
      have hes_j : es[j.1]'hj_es = H.edge j := by simp [es, Graph.edge, List.getElem_append_left j.2]
      have hend := hSends ⟨j.1, hj_es⟩
      rw [hes_j] at hend
      have hv_e : (H.edge j).1 < H.n ∧ (H.edge j).2 < H.n := hS.1 _ (List.getElem_mem j.2)
      refine ⟨(SignedRotation.sameVertex_toMap_iff hSV).mpr (Fin.ext ?_),
              (SignedRotation.sameVertex_toMap_iff hSV).mpr (Fin.ext ?_)⟩
      · simp only [ψ, Equiv.apply_symm_apply]; rw [hφ_vert _ hv_e.1]; exact hend.1
      · simp only [ψ, SignedRotation.toMapEquiv_t0, Equiv.apply_symm_apply, Bool.not_false]
        rw [hφ_vert _ hv_e.2]; exact hend.2
  -- Now lift from `(S.toMap.eulerChar, True)` to `(W.eulerChar, W.isOrientable = true)`!
  let g0 : ℕ := (2 - S.toMap.eulerChar).toNat
  have hg0_eq : S.toMap.eulerChar = 2 - (g0 : ℤ) := by omega
  have hg0_lt : g0 < W.eulerGenus := by
    have hlen : W.numHandles + W.numCrosscaps = W.length := by
      have hcount : ∀ l : SurfaceWord, l.count .handle + l.count .crosscap = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih => cases a <;> simp [List.count_cons] <;> omega
      exact hcount W
    have hWg : W.length ≤ W.eulerGenus := by
      dsimp only [SurfaceWord.eulerGenus]; omega
    omega
  cases hWo : W.isOrientable
  · -- Nonorientable: `W.eulerGenus - g0 ≥ 1` crosscaps!
    have h1 := embedsIn_nonorientable_sub hemb0 (W.eulerGenus - g0) (by omega)
    have hEq : S.toMap.eulerChar - ((W.eulerGenus - g0 : ℕ) : ℤ) = W.eulerChar := by
      unfold SurfaceWord.eulerChar; omega
    rw [hEq] at h1
    simpa [hWo] using h1
  · -- Orientable: `W.numCrosscaps = 0`, so `W.eulerGenus = 2 * W.numHandles` is even and `> g0` (also even)!
    have hnc : W.numCrosscaps = 0 := by
      unfold SurfaceWord.isOrientable at hWo; simpa using hWo
    have hg_even : 2 ∣ W.eulerGenus := by
      unfold SurfaceWord.eulerGenus; rw [hnc, Nat.add_zero]; exact ⟨W.numHandles, rfl⟩
    have hg0_even : 2 ∣ g0 := by
      obtain ⟨t, ht⟩ := heven; omega
    have h1 := embedsIn_sub_two_mul hemb0 ((W.eulerGenus - g0) / 2)
    have hEq : S.toMap.eulerChar - 2 * (((W.eulerGenus - g0) / 2 : ℕ) : ℤ) = W.eulerChar := by
      unfold SurfaceWord.eulerChar; omega
    rw [hEq] at h1
    simpa [hWo] using h1

/-! ## 2. Bounded-size map witness for `Graph.EmbedsIn` -/

/-- A closed map `M` with `E(M) ≥ 2` and a set `S` of flags that is `vStep`-invariant and nonempty
but not all flags must contain a `t0`-edge leaving `S`. -/
private lemma exists_t0_crossing {M : Map} (hM : M.IsClosed) (P : Fin M.F → Prop)
    (hv : ∀ a b, M.vStep a b → (P a ↔ P b))
    (h1 : ∃ a, P a) (h2 : ∃ b, ¬ P b) :
    ∃ x : Fin M.F, P x ∧ ¬ P (M.t0 x) := by
  by_contra hnone; push Not at hnone
  have hstep : ∀ a b, M.step a b → (P a ↔ P b) := by
    rintro a _ (rfl | rfl | rfl)
    · exact ⟨hnone a, fun h => by
        by_contra hna
        have h' := hnone (M.t0 a) h
        rw [hM.t0_t0] at h'
        exact hna h'⟩
    · exact hv a (M.t1 a) (Or.inl rfl)
    · exact hv a (M.t2 a) (Or.inr rfl)
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hnb⟩ := h2
  have heqv : ∀ x y, Relation.EqvGen M.step x y → (P x ↔ P y) := by
    intro x y h; induction h with
    | refl _ => exact Iff.rfl
    | rel u v huv => exact hstep u v huv
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact hnb ((heqv a b (hM.connected a b)).mp ha)

/-- Adding `k` pairs to the discrete equivalence relation on a finite type `α` yields a quotient
with at least `Nat.card α - k` classes; equivalently, if `k` pairs connect all of `α`, then
`Nat.card α ≤ k + 1`. -/
private lemma card_le_add_one_of_connected_pairs {α : Type*} [Finite α]
    (pairs : List (α × α))
    (hconn : ∀ x y : α, Relation.EqvGen (fun a b => (a, b) ∈ pairs ∨ (b, a) ∈ pairs) x y) :
    Nat.card α ≤ pairs.length + 1 := by
  classical
  have haux : ∀ (ps : List (α × α)),
      Nat.card α ≤ ps.length + Nat.card (Quot (fun a b : α => (a, b) ∈ ps ∨ (b, a) ∈ ps)) := by
    intro ps; induction ps with
    | nil =>
      have hbi : Function.Bijective (Quot.mk (fun a b : α => (a, b) ∈ ([] : List (α × α)) ∨ (b, a) ∈ ([] : List (α × α)))) := by
        refine ⟨fun a b h => eqvGen_cls_eq' id (fun _ _ hr => by simp at hr) (Quot.eq.mp h), Quot.exists_rep⟩
      rw [List.length_nil, Nat.zero_add, Nat.card_congr (Equiv.ofBijective _ hbi)]
    | cons p rest ih =>
      let r1 : α → α → Prop := fun a b => (a, b) ∈ rest ∨ (b, a) ∈ rest
      let r2 : α → α → Prop := fun a b => (a, b) ∈ p :: rest ∨ (b, a) ∈ p :: rest
      -- Every `r2`-class is either an `r1`-class or the merged class of `p.1` and `p.2`!
      let q1 := Quot.mk r1 p.1
      let q2 := Quot.mk r1 p.2
      let proj : Quot r1 → Quot r2 :=
        Quot.lift (Quot.mk r2) (fun a b hab => Quot.sound (by
          rcases hab with h | h
          · exact Or.inl (List.mem_cons_of_mem p h)
          · exact Or.inr (List.mem_cons_of_mem p h)))
      have hproj_eq : proj q1 = proj q2 := Quot.sound (Or.inl (List.mem_cons_self ..))
      -- Show `Nat.card (Quot r1) ≤ Nat.card (Quot r2) + 1`: map `{q : Quot r1 // q ≠ q2}` injectively into `Quot r2`!
      have hstep : Nat.card (Quot r1) ≤ Nat.card (Quot r2) + 1 := by
        let g : { q : Quot r1 // q ≠ q2 } → Quot r2 := fun q => proj q.1
        have hginj : Function.Injective g := by
          rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
          apply Subtype.ext
          induction a using Quot.ind with
          | _ x =>
            induction b using Quot.ind with
            | _ y =>
              -- If `proj [x] = proj [y]`, then `Relation.EqvGen r2 x y`, so either `[x] = [y]` in `r1`,
              -- or both lie in `{q1, q2}`!
              have h2 : Relation.EqvGen r2 x y := Quot.eq.mp hab
              have hcases : ∀ u v : α, Relation.EqvGen r2 u v →
                  Quot.mk r1 u = Quot.mk r1 v ∨
                  ((Quot.mk r1 u = q1 ∨ Quot.mk r1 u = q2) ∧ (Quot.mk r1 v = q1 ∨ Quot.mk r1 v = q2)) := by
                intro u v h; induction h with
                | refl _ => exact Or.inl rfl
                | rel u' v' hr =>
                  rcases hr with hr | hr
                  · rcases List.mem_cons.mp hr with hEq | hmem
                    · cases hEq; exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
                    · exact Or.inl (Quot.sound (Or.inl hmem))
                  · rcases List.mem_cons.mp hr with hEq | hmem
                    · cases hEq; exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
                    · exact Or.inl (Quot.sound (Or.inr hmem))
                | symm _ _ _ ih' =>
                  rcases ih' with hEq | ⟨h1, h2⟩
                  · exact Or.inl hEq.symm
                  · exact Or.inr ⟨h2, h1⟩
                | trans _ _ _ _ _ ih1 ih2 =>
                  rcases ih1 with h1 | ⟨h1a, h1b⟩
                  · rcases ih2 with h2 | ⟨h2a, h2b⟩
                    · exact Or.inl (h1.trans h2)
                    · exact Or.inr ⟨h1.symm ▸ h2a, h2b⟩
                  · rcases ih2 with h2 | ⟨h2a, h2b⟩
                    · exact Or.inr ⟨h1a, h2 ▸ h1b⟩
                    · exact Or.inr ⟨h1a, h2b⟩
              rcases hcases x y h2 with hEq | ⟨hx, hy⟩
              · exact hEq
              · rcases hx with hx | hx
                · rcases hy with hy | hy
                  · exact hx.trans hy.symm
                  · exact absurd hy hb
                · exact absurd hx ha
        have hle := Nat.card_le_card_of_injective g hginj
        have := Fintype.ofFinite (Quot r1)
        have hsub : Nat.card { q : Quot r1 // q ≠ q2 } + 1 = Nat.card (Quot r1) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Fintype.card_subtype_compl, Fintype.card_subtype_eq]
          have : 0 < Fintype.card (Quot r1) := Fintype.card_pos_iff.mpr ⟨q2⟩
          omega
        omega
      change Nat.card α ≤ rest.length + Nat.card (Quot r1) at ih
      change Nat.card α ≤ (p :: rest).length + Nat.card (Quot r2)
      simp only [List.length_cons]
      omega
  have h1 := haux pairs
  have hcard1 : Nat.card (Quot (fun a b : α => (a, b) ∈ pairs ∨ (b, a) ∈ pairs)) ≤ 1 := by
    have hsub : Subsingleton (Quot (fun a b : α => (a, b) ∈ pairs ∨ (b, a) ∈ pairs)) :=
      ⟨fun a b => by
        induction a using Quot.ind with
        | _ x =>
          induction b using Quot.ind with
          | _ y => exact Quot.eq.mpr (hconn x y)⟩
    exact Finite.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- Every embedding of a valid graph `H` in a surface `(χ, o)` (`χ ≤ 2`) is witnessed by a closed
map with at most `4 * (H.n + H.m + (2 - χ).toNat + 1)` flags. -/
public theorem embedsIn_iff_exists_bounded {H : Graph} (hV : H.IsValid) {χ : ℤ} (hχ : χ ≤ 2)
    (o : Bool) :
    H.EmbedsIn χ (o = true) ↔
      ∃ M : Map, M.F ≤ 4 * (H.n + H.m + (2 - χ).toNat + 1) ∧
        M.IsClosed ∧ M.eulerChar = χ ∧ (M.IsOrientable ↔ o = true) ∧
        ∃ (φ : ℕ → Fin M.F) (ψ : Fin H.m → Fin M.F),
          (∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v) ∧
          (∀ i j, M.SameEdge (ψ i) (ψ j) → i = j) ∧
          ∀ j, M.SameVertex (ψ j) (φ (H.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2) := by
  classical
  constructor
  · intro hemb
    by_cases hn0 : H.n = 0
    · have hm0 : H.m = 0 := by
        by_contra hne; have hv := hV _ (List.getElem_mem (show 0 < H.edges.length by unfold Graph.m at hne; omega))
        omega
      obtain ⟨M₀, hM₀, hχ₀, ho₀, _, _, _, _, _⟩ := hemb
      -- Build a small map of `(χ, o)` from `Map.sphere` + handles or crosscaps!
      let g := (2 - χ).toNat
      have hg : χ = 2 - (g : ℤ) := by omega
      cases o
      · -- Nonorientable (`g ≥ 1` since `χ = 2` is orientable!)
        have hg1 : 1 ≤ g := by
          by_contra h0; push Not at h0
          have hχ2 : M₀.eulerChar = 2 := by omega
          exact (ho₀.mp (Map.isOrientable_of_eulerChar_eq_two hM₀ hχ2)) |> Bool.false_ne_true
        have hex : ∀ k : ℕ, 1 ≤ k → ∃ M : Map, M.F = 4 + 4 * k ∧ M.IsClosed ∧
            M.eulerChar = 2 - (k : ℤ) ∧ ¬ M.IsOrientable := by
          intro k hk; induction k with
          | zero => omega
          | succ k ih =>
            rcases Nat.eq_zero_or_pos k with rfl | hkpos
            · let x : Fin Map.sphere.F := ⟨0, Map.sphere_isClosed.F_pos⟩
              exact ⟨Map.sphere.addCrosscap x, rfl, Map.addCrosscap_isClosed Map.sphere_isClosed x,
                by rw [Map.eulerChar_addCrosscap Map.sphere_isClosed, Map.eulerChar_sphere]; omega,
                Map.not_isOrientable_addCrosscap _ _⟩
            · obtain ⟨M, hF, hcl, hchi, _⟩ := ih hkpos
              let x : Fin M.F := ⟨0, hcl.F_pos⟩
              exact ⟨M.addCrosscap x, by dsimp [Map.addCrosscap]; omega,
                Map.addCrosscap_isClosed hcl x,
                by rw [Map.eulerChar_addCrosscap hcl, hchi]; push_cast; omega,
                Map.not_isOrientable_addCrosscap _ _⟩
        obtain ⟨M, hF, hcl, hchi, hno⟩ := hex g hg1
        refine ⟨M, by omega, hcl, by omega, ⟨fun h => absurd h hno, by simp⟩,
          fun _ => ⟨0, hcl.F_pos⟩, fun j => Fin.elim0 (hm0 ▸ j),
          fun u hu => by omega, fun i => Fin.elim0 (hm0 ▸ i), fun j => Fin.elim0 (hm0 ▸ j)⟩
      · -- Orientable (`g = 2 * h`)
        have hge : 2 ∣ g := by
          obtain ⟨t, ht⟩ := Map.even_eulerChar_of_isOrientable hM₀ (ho₀.mpr rfl); omega
        have hex : ∀ h : ℕ, ∃ M : Map, M.F = 4 + 8 * h ∧ M.IsClosed ∧
            M.eulerChar = 2 - 2 * (h : ℤ) ∧ M.IsOrientable := by
          intro h; induction h with
          | zero => exact ⟨Map.sphere, rfl, Map.sphere_isClosed, by simp [Map.eulerChar_sphere], Map.isOrientable_sphere⟩
          | succ h ih =>
            obtain ⟨M, hF, hcl, hchi, hor⟩ := ih
            let x : Fin M.F := ⟨0, hcl.F_pos⟩
            exact ⟨M.addHandle x, by dsimp [Map.addHandle]; omega,
              Map.addHandle_isClosed hcl x,
              by rw [Map.eulerChar_addHandle hcl, hchi]; push_cast; omega,
              (Map.isOrientable_addHandle_iff hcl x).mpr hor⟩
        obtain ⟨M, hF, hcl, hchi, hor⟩ := hex (g / 2)
        refine ⟨M, by omega, hcl, by omega, ⟨fun _ => rfl, fun _ => hor⟩,
          fun _ => ⟨0, hcl.F_pos⟩, fun j => Fin.elim0 (hm0 ▸ j),
          fun u hu => by omega, fun i => Fin.elim0 (hm0 ▸ i), fun j => Fin.elim0 (hm0 ▸ j)⟩
    · -- `1 ≤ H.n`: pick an embedding witness `(M, φ, ψ)` minimizing `M.F`!
      have hn1 : 1 ≤ H.n := Nat.pos_of_ne_zero hn0
      let P (f : ℕ) : Prop :=
        ∃ M : Map, M.F = f ∧ M.IsClosed ∧ M.eulerChar = χ ∧ (M.IsOrientable ↔ o = true) ∧
          ∃ (φ : ℕ → Fin M.F) (ψ : Fin H.m → Fin M.F),
            (∀ u < H.n, ∀ v < H.n, M.SameVertex (φ u) (φ v) → u = v) ∧
            (∀ i j, M.SameEdge (ψ i) (ψ j) → i = j) ∧
            ∀ j, M.SameVertex (ψ j) (φ (H.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (H.edge j).2)
      have hexP : ∃ f, P f := by
        obtain ⟨M, hM, hchi, ho, φ, ψ, hφ, hψ, hends⟩ := hemb
        exact ⟨M.F, M, rfl, hM, hchi, ho, φ, ψ, hφ, hψ, hends⟩
      let fmin := Nat.find hexP
      obtain ⟨M, hMF, hM, hchi, ho, φ, ψ, hφ, hψ, hends⟩ := Nat.find_spec hexP
      have hmin : ∀ f < M.F, ¬ P f := fun f hf => Nat.find_min hexP (hMF ▸ hf)
      have hF4 := M.F_eq_four_mul_edges hM
      by_cases hE1 : Nat.card (Quot M.eStep) ≤ 1
      · refine ⟨M, by omega, hM, hchi, ho, φ, ψ, hφ, hψ, hends⟩
      · have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by omega
        -- Claim 1: every flag of `M` is at a real vertex (`∃ u < H.n, M.SameVertex z (φ u)`), so `V(M) ≤ H.n`.
        have hall_real_V : ∀ z : Fin M.F, ∃ u < H.n, M.SameVertex z (φ u) := by
          by_contra hnot; push Not at hnot
          let isRealV (z : Fin M.F) : Prop := ∃ u < H.n, M.SameVertex z (φ u)
          have hisReal_v : ∀ a b, M.vStep a b → (isRealV a ↔ isRealV b) := fun a b hab => by
            have hsv : M.SameVertex a b := Quot.sound hab
            exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, hsv.symm.trans h⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, hsv.trans h⟩⟩
          obtain ⟨x, hxR, htxNR⟩ := exists_t0_crossing hM isRealV hisReal_v
            ⟨φ 0, ⟨0, hn1, M.sameVertex_refl _⟩⟩ (let ⟨z, hz⟩ := hnot; ⟨z, fun ⟨u, hu, h⟩ => hz u hu h⟩)
          have hnl : ¬ M.SameVertex x (M.t0 x) := fun h => by
            obtain ⟨u, hu, hux⟩ := hxR
            exact htxNR ⟨u, hu, h.symm.trans hux⟩
          have hnot_real_e : ∀ j : Fin H.m, ¬ M.SameEdge x (ψ j) := fun j hse => by
            have hv := hV _ (List.getElem_mem j.2)
            rcases (M.sameEdge_iff hM).mp hse.symm with h | h | h | h
            · exact htxNR ⟨(H.edge j).2, hv.2, by rw [h]; exact (hends j).2⟩
            · exact htxNR ⟨(H.edge j).1, hv.1, by rw [h, hM.t0_t0]; exact (hends j).1⟩
            · exact htxNR ⟨(H.edge j).2, hv.2, by rw [h, hM.t0_t2]; exact (M.sameVertex_t2 _).symm.trans (hends j).2⟩
            · exact htxNR ⟨(H.edge j).1, hv.1,
                by rw [h, hM.t0_t0]; exact (M.sameVertex_t2 _).symm.trans (hends j).1⟩
          -- There exists a flag `y_x` not on edge `x` at either vertex `x` or `M.t0 x` (since `M` is connected and `E ≥ 2`).
          have hex_yx : ∃ y : Fin M.F, ¬ M.SameEdge x y ∧ (M.SameVertex x y ∨ M.SameVertex (M.t0 x) y) := by
            by_contra hno; push Not at hno
            have hclosed_x : ∀ z : Fin M.F, M.SameEdge x z := by
              have hinv : ∀ a b, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
                rintro a _ (rfl | rfl | rfl)
                · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
                · constructor
                  · intro ha
                    by_contra hb
                    rcases (M.sameEdge_iff hM).mp ha with h | h | h | h
                    · exact (hno (M.t1 a) hb).1 (by rw [h]; exact M.sameVertex_t1 x)
                    · exact (hno (M.t1 a) hb).2 (by rw [h]; exact M.sameVertex_t1 (M.t0 x))
                    · exact (hno (M.t1 a) hb).1 (by rw [h]; exact (M.sameVertex_t2 x).trans (M.sameVertex_t1 _))
                    · exact (hno (M.t1 a) hb).2 (by rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).trans (M.sameVertex_t1 _))
                  · intro hb
                    by_contra ha
                    rcases (M.sameEdge_iff hM).mp hb with h | h | h | h
                    · exact (hno a ha).1 (by rw [← h]; exact (M.sameVertex_t1 a).symm)
                    · exact (hno a ha).2 (by rw [← h]; exact (M.sameVertex_t1 a).symm)
                    · exact (hno a ha).1 ((M.sameVertex_t2 x).trans (by rw [← h]; exact (M.sameVertex_t1 a).symm))
                    · exact (hno a ha).2 ((M.sameVertex_t2 (M.t0 x)).trans (by rw [← hM.t0_t2, ← h]; exact (M.sameVertex_t1 a).symm))
                · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
              intro z
              have hg := hM.connected x z
              have heqv : ∀ a b, Relation.EqvGen M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
                intro a b h; induction h with
                | refl _ => exact Iff.rfl
                | rel u v huv => exact hinv u v huv
                | symm _ _ _ ih => exact ih.symm
                | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
              exact (heqv x z hg).mp (M.sameEdge_refl x)
            have hE_le1 : Nat.card (Quot M.eStep) ≤ 1 := by
              have hsub : Subsingleton (Quot M.eStep) := ⟨fun a b => by
                induction a using Quot.ind with
                | _ u => induction b using Quot.ind with
                  | _ v => exact (hclosed_x u).symm.trans (hclosed_x v)⟩
              exact Finite.card_le_one_iff_subsingleton.mpr hsub
            omega
          obtain ⟨y_x, hyx_nse, hyx_sv⟩ := hex_yx
          obtain ⟨hc', _, hsv', _, hchi', ho'⟩ := Map.contractEdge_of_nonLoop hM x hE2 hnl
          let e := M.contractEdgeEquiv x
          let φ' : ℕ → Fin (M.contractEdge x).F := fun u =>
            if h : ¬ M.SameEdge x (φ u) then e.symm ⟨φ u, h⟩ else e.symm ⟨y_x, hyx_nse⟩
          let ψ' : Fin H.m → Fin (M.contractEdge x).F := fun j => e.symm ⟨ψ j, hnot_real_e j⟩
          have hφ'_sv : ∀ u < H.n,
              M.SameVertex (e (φ' u)).1 (φ u) ∨
              (M.SameVertex x (φ u) ∧ (M.SameVertex x (e (φ' u)).1 ∨ M.SameVertex (M.t0 x) (e (φ' u)).1)) := by
            intro u hu
            by_cases hse : ¬ M.SameEdge x (φ u)
            · left; dsimp only [φ']; rw [dif_pos hse, Equiv.apply_symm_apply]; exact M.sameVertex_refl _
            · push Not at hse
              right
              have heq_y : (e (φ' u)).1 = y_x := by
                dsimp only [φ']; rw [dif_neg (not_not.mpr hse), Equiv.apply_symm_apply]
              rw [heq_y]
              refine ⟨?_, hyx_sv⟩
              rcases (M.sameEdge_iff hM).mp hse with h | h | h | h
              · rw [h]; exact M.sameVertex_refl _
              · exact absurd ⟨u, hu, by rw [h]; exact M.sameVertex_refl _⟩ htxNR
              · rw [h]; exact M.sameVertex_t2 x
              · exact absurd ⟨u, hu, by rw [h, hM.t0_t2]; exact M.sameVertex_t2 (M.t0 x)⟩ htxNR
          have hP_lt : P (M.contractEdge x).F := by
            refine ⟨M.contractEdge x, rfl, hc', hchi'.trans hchi, ho'.trans ho, φ', ψ', ?_, ?_, ?_⟩
            · intro u hu v hv hsv_uv
              rw [hsv'] at hsv_uv
              have hA := hφ'_sv u hu; have hB := hφ'_sv v hv
              have hnot_t0 : ∀ w < H.n, ¬ M.SameVertex (M.t0 x) (φ w) := fun w hw h => htxNR ⟨w, hw, h⟩
              have hEq : M.SameVertex (φ u) (φ v) := by
                rcases hA with ha | ⟨hux, ha⟩ <;> rcases hB with hb | ⟨hvx, hb⟩
                · rcases hsv_uv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact ha.symm.trans (h.trans hb)
                  · exact absurd (h2.trans hb) (hnot_t0 v hv)
                  · exact absurd (h1.trans ha) (hnot_t0 u hu)
                · rcases hsv_uv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rcases hb with hb | hb
                    · exact ha.symm.trans (h.trans (hb.symm.trans hvx))
                    · exact absurd (hb.trans (h.symm.trans ha)) (hnot_t0 u hu)
                  · exact ha.symm.trans (h1.symm.trans hvx)
                  · exact absurd (h1.trans ha) (hnot_t0 u hu)
                · rcases hsv_uv with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rcases ha with ha | ha
                    · exact hux.symm.trans (ha.trans (h.trans hb))
                    · exact absurd (ha.trans (h.trans hb)) (hnot_t0 v hv)
                  · exact absurd (h2.trans hb) (hnot_t0 v hv)
                  · exact hux.symm.trans (h2.trans hb)
                · exact hux.symm.trans hvx
              exact hφ u hu v hv hEq
            · intro i j hse
              rw [Map.contractEdge_sameEdge_iff hM x] at hse
              simpa [ψ', e] using hψ i j (by simpa [ψ', e] using hse)
            · intro j
              have hv_e := hV _ (List.getElem_mem j.2)
              have hmatch : ∀ (z : Fin (M.contractEdge x).F) (u : ℕ), u < H.n →
                  M.SameVertex (e z).1 (φ u) → (M.contractEdge x).SameVertex z (φ' u) := by
                intro z u hu hz
                rw [hsv']
                rcases hφ'_sv u hu with h1 | ⟨hux, h1 | h1⟩
                · exact Or.inl (hz.trans h1.symm)
                · exact Or.inl (hz.trans (hux.symm.trans h1))
                · exact Or.inr (Or.inl ⟨hux.trans hz.symm, h1⟩)
              refine ⟨hmatch (ψ' j) _ hv_e.1 (by simpa [ψ', e] using (hends j).1),
                      hmatch ((M.contractEdge x).t0 (ψ' j)) _ hv_e.2 ?_⟩
              rw [Map.contractEdgeEquiv_t0]
              simpa [ψ', e] using (hends j).2
          have hltF : (M.contractEdge x).F < M.F := by
            have := Map.contractEdge_F_add_four hM x; omega
          exact hmin _ hltF hP_lt
        -- Deduce `V(M) ≤ H.n`!
        have hV_le : Nat.card (Quot M.vStep) ≤ H.n := by
          let g : Fin H.n → Quot M.vStep := fun u => Quot.mk M.vStep (φ u.1)
          have hsurj : Function.Surjective g := fun q => by
            obtain ⟨z, rfl⟩ := Quot.exists_rep q
            obtain ⟨u, hu, hsv⟩ := hall_real_V z
            exact ⟨⟨u, hu⟩, hsv.symm⟩
          have := Nat.card_le_card_of_surjective g hsurj
          simpa [Nat.card_fin] using this
        -- Claim 2: every non-real edge `x` has `M.SameFace x (M.t2 x)`!
        have hnonreal_sf : ∀ x : Fin M.F, (∀ j : Fin H.m, ¬ M.SameEdge x (ψ j)) → M.SameFace x (M.t2 x) := by
          intro x hnot_real_e
          by_contra hnf
          obtain ⟨hc', _, _, _, hchi', ho'⟩ := Map.deleteEdge_of_not_sameFace hM x hE2 hnf
          -- Every vertex has a flag not on edge `x` (since `¬ M.SameFace x (M.t2 x)` prevents pendant ends!).
          have hex_avoid : ∀ z : Fin M.F, ∃ y : Fin M.F, M.SameVertex z y ∧ ¬ M.SameEdge x y := by
            intro z
            by_cases hz : ¬ M.SameEdge x z
            · exact ⟨z, M.sameVertex_refl z, hz⟩
            · push Not at hz
              by_contra hno; push Not at hno
              -- Every flag at vertex `z` lies on edge `x`. In particular `M.t1 z` lies on edge `x`!
              have hnot_v_all : ∀ w : Fin M.F, M.SameVertex z w → M.SameEdge x w := hno
              have hsf_contra : M.SameFace x (M.t2 x) := by
                -- If `x` is a loop (`SameVertex x (t0 x)`), all 4 flags of `x` are at vertex `z`,
                -- so vertex `z` has no other edges, contradicting `M.IsClosed` and `E ≥ 2`!
                by_cases hloop : M.SameVertex x (M.t0 x)
                · exfalso
                  have hse_all : ∀ w : Fin M.F, M.SameEdge x w := by
                    have hinv : ∀ a b, M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
                      rintro a _ (rfl | rfl | rfl)
                      · exact ⟨fun h => h.trans (M.sameEdge_t0 a), fun h => h.trans (M.sameEdge_t0 a).symm⟩
                      · have hav : ∀ u, M.SameEdge x u → M.SameVertex z u := fun u hu => by
                          have hzx : M.SameVertex z x := by
                            rcases (M.sameEdge_iff hM).mp hz with h | h | h | h
                            · rw [h]; exact M.sameVertex_refl _
                            · rw [h]; exact hloop.symm
                            · rw [h]; exact (M.sameVertex_t2 x).symm
                            · rw [h, hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm.trans hloop.symm
                          rcases (M.sameEdge_iff hM).mp hu with h | h | h | h
                          · rw [h]; exact hzx
                          · rw [h]; exact hzx.trans hloop
                          · rw [h]; exact hzx.trans (M.sameVertex_t2 x)
                          · rw [h, hM.t0_t2]; exact hzx.trans (hloop.trans (M.sameVertex_t2 (M.t0 x)))
                        exact ⟨fun ha => hnot_v_all (M.t1 a) ((hav a ha).trans (M.sameVertex_t1 a)),
                               fun hb => hnot_v_all a ((hav (M.t1 a) hb).trans (M.sameVertex_t1 a).symm)⟩
                      · exact ⟨fun h => h.trans (M.sameEdge_t2 a), fun h => h.trans (M.sameEdge_t2 a).symm⟩
                    intro w
                    have hg := hM.connected x w
                    have heqv : ∀ a b, Relation.EqvGen M.step a b → (M.SameEdge x a ↔ M.SameEdge x b) := by
                      intro a b h; induction h with
                      | refl _ => exact Iff.rfl
                      | rel u v huv => exact hinv u v huv
                      | symm _ _ _ ih => exact ih.symm
                      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
                    exact (heqv x w hg).mp (M.sameEdge_refl x)
                  have hE_le1 : Nat.card (Quot M.eStep) ≤ 1 := by
                    have hsub : Subsingleton (Quot M.eStep) := ⟨fun a b => by
                      induction a using Quot.ind with
                      | _ u => induction b using Quot.ind with
                        | _ v => exact (hse_all u).symm.trans (hse_all v)⟩
                    exact Finite.card_le_one_iff_subsingleton.mpr hsub
                  omega
                · -- Non-loop: `z` is at either `x` (so `t1 x = t2 x`) or `t0 x` (so `t1 (t0 x) = t0 (t2 x)`).
                  rcases (M.sameEdge_iff hM).mp hz with h | h | h | h
                  · have h1 := hnot_v_all (M.t1 x) (h ▸ M.sameVertex_t1 x)
                    rcases (M.sameEdge_iff hM).mp h1 with ht | ht | ht | ht
                    · exact absurd ht (hM.t1_ne x)
                    · exact absurd (ht ▸ M.sameVertex_t1 x) hloop
                    · exact ht ▸ M.sameFace_t1 x
                    · exact absurd ((ht ▸ M.sameVertex_t1 x).trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)) hloop
                  · have h1 := hnot_v_all (M.t1 (M.t0 x)) (by rw [h]; exact M.sameVertex_t1 (M.t0 x))
                    rcases (M.sameEdge_iff hM).mp h1 with ht | ht | ht | ht
                    · have hEq : M.SameVertex (M.t0 x) x := (M.sameVertex_t1 (M.t0 x)).trans (by rw [ht])
                      exact absurd hEq.symm hloop
                    · exact absurd ht (hM.t1_ne (M.t0 x))
                    · have hEq : M.SameVertex (M.t0 x) (M.t2 x) := (M.sameVertex_t1 (M.t0 x)).trans (by rw [ht])
                      exact absurd ((M.sameVertex_t2 x).trans hEq.symm) hloop
                    · have hEq : M.SameFace (M.t0 x) (M.t0 (M.t2 x)) := (M.sameFace_t1 (M.t0 x)).trans (by rw [ht])
                      exact (M.sameFace_t0 x).trans (hEq.trans (M.sameFace_t0 (M.t2 x)).symm)
                  · have h1 := hnot_v_all (M.t1 (M.t2 x)) (h ▸ M.sameVertex_t1 (M.t2 x))
                    rcases (M.sameEdge_iff hM).mp h1 with ht | ht | ht | ht
                    · exact (ht ▸ M.sameFace_t1 (M.t2 x)).symm
                    · exact absurd ((M.sameVertex_t2 x).trans (ht ▸ M.sameVertex_t1 (M.t2 x))) hloop
                    · exact absurd ht (hM.t1_ne (M.t2 x))
                    · exact absurd ((M.sameVertex_t2 x).trans ((ht ▸ M.sameVertex_t1 (M.t2 x)).trans
                        (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm))) hloop
                  · have h1 := hnot_v_all (M.t1 (M.t0 (M.t2 x))) (h ▸ M.sameVertex_t1 _)
                    rcases (M.sameEdge_iff hM).mp h1 with ht | ht | ht | ht
                    · exact absurd ((ht ▸ (M.sameVertex_t1 _).symm).trans (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm)) hloop
                    · exact (M.sameFace_t0 x).trans ((ht ▸ M.sameFace_t1 _).symm.trans (M.sameFace_t0 (M.t2 x)).symm)
                    · exact absurd ((M.sameVertex_t2 x).trans ((ht ▸ (M.sameVertex_t1 _).symm).trans
                        (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 x)).symm))) hloop
                    · exact absurd ht (hM.t1_ne _)
              exact hnf hsf_contra
          let e := M.deleteEdgeEquiv x
          let φ' : ℕ → Fin (M.deleteEdge x).F := fun u =>
            e.symm ⟨(hex_avoid (φ u)).choose, (hex_avoid (φ u)).choose_spec.2⟩
          let ψ' : Fin H.m → Fin (M.deleteEdge x).F := fun j => e.symm ⟨ψ j, hnot_real_e j⟩
          have hP_lt : P (M.deleteEdge x).F := by
            refine ⟨M.deleteEdge x, rfl, hc', hchi'.trans hchi, ho'.trans ho, φ', ψ', ?_, ?_, ?_⟩
            · intro u hu v hv hsv
              rw [Map.deleteEdge_sameVertex_iff hM x] at hsv
              simp only [φ', e, Equiv.apply_symm_apply] at hsv
              exact hφ u hu v hv (((hex_avoid (φ u)).choose_spec.1).trans
                (hsv.trans (hex_avoid (φ v)).choose_spec.1.symm))
            · intro i j hse
              rw [Map.deleteEdge_sameEdge_iff hM x] at hse
              exact hψ i j (by simpa [ψ', e] using hse)
            · intro j
              refine ⟨?_, ?_⟩
              · rw [Map.deleteEdge_sameVertex_iff hM x]
                simp only [ψ', φ', e, Equiv.apply_symm_apply]
                exact (hends j).1.trans (hex_avoid (φ (H.edge j).1)).choose_spec.1
              · rw [Map.deleteEdge_sameVertex_iff hM x, Map.deleteEdgeEquiv_t0]
                simp only [ψ', φ', e, Equiv.apply_symm_apply]
                exact (hends j).2.trans (hex_avoid (φ (H.edge j).2)).choose_spec.1
          have hltF : (M.deleteEdge x).F < M.F := by
            have := Map.deleteEdge_F_add_four hM x; omega
          exact hmin _ hltF hP_lt
        -- Deduce `F(M) ≤ H.m + 1` via `card_le_add_one_of_connected_pairs` on `Quot M.fStep`!
        have hF_le : Nat.card (Quot M.fStep) ≤ H.m + 1 := by
          let pairs : List (Quot M.fStep × Quot M.fStep) :=
            (List.finRange H.m).map fun j => (Quot.mk M.fStep (ψ j), Quot.mk M.fStep (M.t2 (ψ j)))
          have hconn_f : ∀ a b : Quot M.fStep,
              Relation.EqvGen (fun u v => (u, v) ∈ pairs ∨ (v, u) ∈ pairs) a b := by
            intro a b
            induction a using Quot.ind with
            | _ x =>
              induction b using Quot.ind with
              | _ y =>
                have hg := hM.connected x y
                induction hg with
                | refl _ => exact Relation.EqvGen.refl _
                | symm _ _ _ ih => exact ih.symm
                | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
                | rel u v huv =>
                  rcases huv with rfl | rfl | rfl
                  · rw [M.sameFace_t0 u]; exact Relation.EqvGen.refl _
                  · rw [M.sameFace_t1 u]; exact Relation.EqvGen.refl _
                  · by_cases hreal : ∃ j : Fin H.m, M.SameEdge u (ψ j)
                    · obtain ⟨j, hj⟩ := hreal
                      have hmem : (Quot.mk M.fStep (ψ j), Quot.mk M.fStep (M.t2 (ψ j))) ∈ pairs :=
                        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
                      rcases (M.sameEdge_iff hM).mp hj.symm with h | h | h | h
                      · rw [h]; exact Relation.EqvGen.rel _ _ (Or.inl hmem)
                      · rw [h, ← M.sameFace_t0 (ψ j), ← hM.t0_t2, ← M.sameFace_t0 (M.t2 (ψ j))]
                        exact Relation.EqvGen.rel _ _ (Or.inl hmem)
                      · rw [h, hM.t2_t2]; exact Relation.EqvGen.rel _ _ (Or.inr hmem)
                      · rw [h, ← M.sameFace_t0 (M.t2 (ψ j)), ← hM.t0_t2, hM.t2_t2, ← M.sameFace_t0 (ψ j)]
                        exact Relation.EqvGen.rel _ _ (Or.inr hmem)
                    · push Not at hreal
                      rw [hnonreal_sf u hreal]; exact Relation.EqvGen.refl _
          have h := card_le_add_one_of_connected_pairs pairs hconn_f
          simpa [pairs, List.length_map, List.length_finRange] using h
        -- Combine `V(M) ≤ H.n`, `F(M) ≤ H.m + 1`, and Euler's formula `V - E + F = χ`!
        have hMF_le : M.F ≤ 4 * (H.n + H.m + (2 - χ).toNat + 1) := by
          unfold Map.eulerChar at hchi; omega
        exact ⟨M, hMF_le, hM, hchi, ho, φ, ψ, hφ, hψ, hends⟩
  · rintro ⟨M, _, hM, hchi, ho, φ, ψ, hφ, hψ, hends⟩
    exact ⟨M, hM, hchi, ho, φ, ψ, hφ, hψ, hends⟩

/-! ## 3. Primitive-recursive checkers for embeddings and surface-mesh minors -/

private def allLtBool (n : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range n).foldl (fun acc i => acc && p i) true

private def anyLtBool (n : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range n).foldl (fun acc i => acc || p i) false

private def digit (b code i : ℕ) : ℕ :=
  (code / b ^ i) % b

private lemma allLtBool_eq_true (n : ℕ) (p : ℕ → Bool) :
    allLtBool n p = true ↔ ∀ i < n, p i = true := by
  have haux : ∀ (l : List ℕ) (init : Bool),
      l.foldl (fun acc i => acc && p i) init = true ↔ init = true ∧ ∀ i ∈ l, p i = true := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init; simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa [allLtBool, List.mem_range] using haux (List.range n) true

private lemma anyLtBool_eq_true (n : ℕ) (p : ℕ → Bool) :
    anyLtBool n p = true ↔ ∃ i < n, p i = true := by
  have haux : ∀ (l : List ℕ) (init : Bool),
      l.foldl (fun acc i => acc || p i) init = true ↔ init = true ∨ ∃ i ∈ l, p i = true := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init; simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨i, hi, hp⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, h⟩
        · exact Or.inr ⟨i, Or.inr hi, hp⟩
      · rintro (h | ⟨i, rfl | hi, hp⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hp)
        · exact Or.inr ⟨i, hi, hp⟩
  simpa [anyLtBool, List.mem_range] using haux (List.range n) false

private lemma primrec_and : Primrec₂ (fun a b : Bool => a && b) :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq fun p => by cases p.1 <;> cases p.2 <;> rfl

private lemma primrec_or : Primrec₂ (fun a b : Bool => a || b) :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).of_eq fun p => by cases p.1 <;> cases p.2 <;> rfl

private lemma primrec_not : Primrec (fun a : Bool => !a) :=
  (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq fun a => by cases a <;> rfl

private lemma primrec_beq_nat : Primrec₂ (fun a b : ℕ => a == b) :=
  (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)).of_eq
    fun p => by by_cases h : p.1 = p.2 <;> simp [h]

private lemma primrec_ble_nat : Primrec₂ (fun a b : ℕ => decide (a ≤ b)) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)).of_eq
    fun p => by by_cases h : p.1 ≤ p.2 <;> simp [h]

private lemma primrec_blt_nat : Primrec₂ (fun a b : ℕ => decide (a < b)) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.fst Primrec.snd) (Primrec.const true) (Primrec.const false)).of_eq
    fun p => by by_cases h : p.1 < p.2 <;> simp [h]

private lemma primrec_beq_bool : Primrec₂ (fun a b : Bool => a == b) :=
  (Primrec.cond Primrec.fst Primrec.snd (primrec_not.comp Primrec.snd)).of_eq fun p => by cases p.1 <;> cases p.2 <;> rfl

private lemma primrec_if_bool {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {t f : α → β} (hc : Primrec c) (ht : Primrec t) (hf : Primrec f) :
    Primrec (fun a => if c a then t a else f a) :=
  (Primrec.cond hc ht hf).of_eq fun a => by cases c a <;> rfl

private lemma primrec_allLtBool {α : Type*} [Primcodable α] {f : α → ℕ} {p : α → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec (fun q : α × ℕ => p q.1 q.2)) :
    Primrec (fun a => allLtBool (f a) (p a)) :=
  Primrec.list_foldl (Primrec.list_range.comp hf) (Primrec.const true)
    (Primrec.to₂ (primrec_and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))))

private lemma primrec_anyLtBool {α : Type*} [Primcodable α] {f : α → ℕ} {p : α → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec (fun q : α × ℕ => p q.1 q.2)) :
    Primrec (fun a => anyLtBool (f a) (p a)) :=
  Primrec.list_foldl (Primrec.list_range.comp hf) (Primrec.const false)
    (Primrec.to₂ (primrec_or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))))

private lemma primrec_pow : Primrec₂ (fun a b : ℕ => a ^ b) := by
  have h : Primrec (fun p : ℕ × ℕ => (fun x => x * p.1)^[p.2] 1) :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.to₂ (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))
  refine h.of_eq fun p => ?_
  dsimp only
  induction p.2 with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ]

private lemma primrec_digit {α : Type*} [Primcodable α] {b c i : α → ℕ}
    (hb : Primrec b) (hc : Primrec c) (hi : Primrec i) :
    Primrec (fun a => digit (b a) (c a) (i a)) :=
  Primrec.nat_mod.comp (Primrec.nat_div.comp hc (primrec_pow.comp hb hi)) hb

private lemma digit_lt {b code i : ℕ} (hb : 0 < b) : digit b code i < b :=
  Nat.mod_lt _ hb

private lemma exists_code_of_fn {b k : ℕ} (hb : 0 < b) (f : Fin k → Fin b) :
    ∃ code < b ^ k, ∀ i : Fin k, digit b code i.1 = (f i).1 := by
  induction k with
  | zero => exact ⟨0, by simp, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨c, hc, hdig⟩ := ih (fun i => f ⟨i.1, by omega⟩)
    refine ⟨c + (f ⟨k, by omega⟩).1 * b ^ k, ?_, ?_⟩
    · have hfk : (f ⟨k, by omega⟩).1 + 1 ≤ b := (f ⟨k, by omega⟩).2
      have hmul : ((f ⟨k, by omega⟩).1 + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ hfk
      rw [Nat.add_one_mul] at hmul
      rw [pow_succ']; omega
    · intro i
      by_cases hik : i.1 < k
      · unfold digit
        have hpow : b ^ k = b ^ i.1 * b ^ (k - i.1) := by rw [← pow_add, Nat.add_sub_of_le hik.le]
        have hpos_i : 0 < b ^ i.1 := pow_pos hb i.1
        have hdiv : (c + (f ⟨k, by omega⟩).1 * b ^ k) / b ^ i.1 =
            c / b ^ i.1 + (f ⟨k, by omega⟩).1 * b ^ (k - i.1) := by
          rw [hpow, show (f ⟨k, by omega⟩).1 * (b ^ i.1 * b ^ (k - i.1)) =
            b ^ i.1 * ((f ⟨k, by omega⟩).1 * b ^ (k - i.1)) by
              rw [← mul_assoc, mul_comm (f ⟨k, by omega⟩).1, mul_assoc],
            Nat.add_mul_div_left _ _ hpos_i]
        have hmul : b ∣ (f ⟨k, by omega⟩).1 * b ^ (k - i.1) := by
          rw [show k - i.1 = (k - i.1 - 1) + 1 by omega, pow_succ]
          exact dvd_mul_of_dvd_right (dvd_mul_left b _) _
        obtain ⟨q, hq⟩ := hmul
        rw [hdiv, hq, Nat.add_mul_mod_self_left]
        exact hdig ⟨i.1, hik⟩
      · have hik' : i.1 = k := by omega
        have hi_eq : i = ⟨k, by omega⟩ := Fin.ext hik'
        rw [hi_eq]; unfold digit
        have hpos_k : 0 < b ^ k := pow_pos hb k
        rw [Nat.add_mul_div_right _ _ hpos_k, Nat.div_eq_of_lt hc, Nat.zero_add,
          Nat.mod_eq_of_lt (f ⟨k, by omega⟩).2]

/-! ### Bounded BFS reachability and orbit counting in `Primrec` -/

private def reachStep (n : ℕ) (adj : ℕ → ℕ → Bool) (vis : List Bool) : List Bool :=
  (List.range n).map fun y => vis.getD y false || anyLtBool n fun z => vis.getD z false && adj z y

private def reachList (n : ℕ) (adj : ℕ → ℕ → Bool) (x : ℕ) : List Bool :=
  (reachStep n adj)^[n] ((List.range n).map fun y => y == x)

private lemma primrec_reachList {α : Type*} [Primcodable α] {n x : α → ℕ} {adj : α → ℕ → ℕ → Bool}
    (hn : Primrec n) (hx : Primrec x)
    (hadj : Primrec (fun p : α × ℕ × ℕ => adj p.1 p.2.1 p.2.2)) :
    Primrec (fun a => reachList (n a) (adj a) (x a)) := by
  have hinit : Primrec (fun a => (List.range (n a)).map fun y => y == x a) :=
    Primrec.list_map (Primrec.list_range.comp hn)
      (primrec_beq_nat.comp Primrec.snd (hx.comp Primrec.fst))
  have hstep : Primrec₂ (fun (a : α) (vis : List Bool) => reachStep (n a) (adj a) vis) := by
    unfold reachStep
    refine Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst)) ?_
    have hgety : Primrec (fun p : (α × List Bool) × ℕ => p.1.2.getD p.2 false) :=
      (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hany : Primrec (fun p : (α × List Bool) × ℕ =>
        anyLtBool (n p.1.1) fun z => p.1.2.getD z false && adj p.1.1 z p.2) :=
      primrec_anyLtBool (hn.comp (Primrec.fst.comp Primrec.fst))
        (primrec_and.comp
          ((Primrec.list_getD false).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
          (hadj.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))))
    exact primrec_or.comp hgety hany
  exact Primrec.nat_iterate hn hinit hstep

private lemma reachStep_getD (n : ℕ) (adj : ℕ → ℕ → Bool) (vis : List Bool) {y : ℕ} (hy : y < n) :
    (reachStep n adj vis).getD y false = true ↔
      vis.getD y false = true ∨ ∃ z < n, vis.getD z false = true ∧ adj z y = true := by
  have hlen : (reachStep n adj vis).length = n := by simp [reachStep]
  rw [List.getD_eq_getElem _ _ (by omega)]
  simp only [reachStep, List.getElem_map, List.getElem_range, Bool.or_eq_true, anyLtBool_eq_true,
    Bool.and_eq_true]

private lemma reachList_spec {n : ℕ} {adj : ℕ → ℕ → Bool}
    (hsym : ∀ a < n, ∀ b < n, adj a b = true → adj b a = true)
    {x y : ℕ} (hx : x < n) (hy : y < n) :
    (reachList n adj x).getD y false = true ↔
      Relation.EqvGen (fun a b : Fin n => adj a.1 b.1 = true) ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical
  let R (a b : Fin n) : Prop := adj a.1 b.1 = true
  let vis (k : ℕ) : List Bool := (reachStep n adj)^[k] ((List.range n).map fun z => z == x)
  have hvis0 : ∀ z < n, (vis 0).getD z false = true ↔ z = x := by
    intro z hz
    rw [List.getD_eq_getElem _ _ (by simp [vis]; omega)]
    simp [vis]
  have hvis_step : ∀ k (z : ℕ), z < n →
      ((vis (k + 1)).getD z false = true ↔
        (vis k).getD z false = true ∨ ∃ w < n, (vis k).getD w false = true ∧ adj w z = true) := by
    intro k z hz
    rw [show vis (k + 1) = reachStep n adj (vis k) from Function.iterate_succ_apply' _ k _]
    exact reachStep_getD n adj (vis k) hz
  constructor
  · suffices ∀ k (z : ℕ) (hz : z < n), (vis k).getD z false = true →
        Relation.EqvGen R ⟨x, hx⟩ ⟨z, hz⟩ from this n y hy
    intro k; induction k with
    | zero =>
      intro z hz h; rw [hvis0 z hz] at h; subst h; exact Relation.EqvGen.refl _
    | succ k ih =>
      intro z hz h
      rcases (hvis_step k z hz).mp h with h1 | ⟨w, hw, hwv, hadj⟩
      · exact ih z hz h1
      · exact Relation.EqvGen.trans _ ⟨w, hw⟩ _ (ih w hw hwv) (Relation.EqvGen.rel _ _ hadj)
  · intro hrel
    -- By induction on `EqvGen`, build a walk list of length `≤ n` (removing any repeated vertex).
    have hwalk : ∀ a b : Fin n, Relation.EqvGen R a b →
        ∃ l : List (Fin n), l ≠ [] ∧ l.head? = some a ∧ l.getLast? = some b ∧
          ∀ i (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi) := by
      intro a b h; induction h with
      | refl u => exact ⟨[u], by simp, rfl, rfl, fun i hi => by simp at hi⟩
      | rel u v huv =>
        refine ⟨[u, v], by simp, rfl, rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact huv
      | symm u v _ ih =>
        obtain ⟨l, hne, hhd, hlt, hst⟩ := ih
        refine ⟨l.reverse, by simp [hne], by rw [List.head?_reverse, hlt], by rw [List.getLast?_reverse, hhd], ?_⟩
        intro i hi
        have hlen : l.reverse.length = l.length := List.length_reverse
        simp only [List.getElem_reverse]
        have hj : l.length - 1 - (i + 1) + 1 < l.length := by omega
        have h1 := hst (l.length - 1 - (i + 1)) hj
        have hidx : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
        have hstep' : R (l[l.length - 1 - (i + 1)]'(by omega)) (l[l.length - 1 - i]'(by omega)) := by
          simpa [hidx] using h1
        exact hsym _ (l[l.length - 1 - (i + 1)]'(by omega)).2 _ (l[l.length - 1 - i]'(by omega)).2 hstep'
      | trans u v w _ _ ih1 ih2 =>
        obtain ⟨l1, hne1, hhd1, hlt1, hst1⟩ := ih1
        obtain ⟨l2, hne2, hhd2, hlt2, hst2⟩ := ih2
        cases l2 with
        | nil => exact absurd rfl hne2
        | cons b tl2 =>
          simp only [List.head?_cons, Option.some.injEq] at hhd2
          subst hhd2
          refine ⟨l1 ++ tl2, by simp [hne1], by cases l1 with | nil => exact absurd rfl hne1 | cons _ _ => exact hhd1, ?_, ?_⟩
          · cases tl2 with
            | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlt2
              subst hlt2; simpa using hlt1
            | cons c tl2' => simp at hlt2 ⊢; exact hlt2
          · intro i hi
            by_cases h1 : i + 1 < l1.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
              exact hst1 i h1
            · by_cases h2 : i + 1 = l1.length
              · have hlast : l1[i]'(by omega) = b := by
                  have := @List.getLast?_eq_getElem? _ l1
                  rw [hlt1, List.getElem?_eq_getElem (by omega)] at this
                  have heq := Option.some.inj this
                  have hidx : i = l1.length - 1 := by omega
                  simp only [hidx]; exact heq.symm
                rw [List.getElem_append_left (by omega), hlast,
                  List.getElem_append_right (by omega)]
                have h0 := hst2 0 (by simp at hi ⊢; omega)
                simpa [show i + 1 - l1.length = 0 by omega] using h0
              · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have hst' := hst2 (i - l1.length + 1) (by simp at hi ⊢; omega)
                simp only [List.getElem_cons_succ] at hst'
                have hidx1 : i - l1.length + 1 = i + 1 - l1.length := by omega
                simp only [hidx1] at hst'
                exact hst'
    -- Take a shortest walk (hence `Nodup`, so length `≤ n`, so reaches in `≤ n - 1 < n` steps)!
    have hex_w : ∃ len, ∃ l : List (Fin n), l.length = len ∧ l ≠ [] ∧
        l.head? = some ⟨x, hx⟩ ∧ l.getLast? = some ⟨y, hy⟩ ∧
        ∀ i (hi : i + 1 < l.length), R (l[i]'(by omega)) (l[i + 1]'hi) := by
      obtain ⟨l, h1, h2, h3, h4⟩ := hwalk ⟨x, hx⟩ ⟨y, hy⟩ hrel
      exact ⟨l.length, l, rfl, h1, h2, h3, h4⟩
    obtain ⟨l, hlen, hne, hhd, hlt, hst⟩ := Nat.find_spec hex_w
    have hnd : l.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      by_contra hne_ij
      have hlt_or : i < j ∨ j < i := lt_or_gt_of_ne (fun h => hne_ij (Fin.ext h))
      suffices hcut : ∀ a b (ha : a < l.length) (hb : b < l.length), a < b → l[a]'ha = l[b]'hb → False by
        rcases hlt_or with h | h
        · exact hcut i j hi hj h hEq
        · exact hcut j i hj hi h hEq.symm
      intro a b ha hb hab heq_ab
      let l' := l.take (a + 1) ++ l.drop (b + 1)
      have htake_len : (l.take (a + 1)).length = a + 1 := by rw [List.length_take]; omega
      have hdrop_len : (l.drop (b + 1)).length = l.length - (b + 1) := List.length_drop
      have hl'_len_eq : l'.length = (a + 1) + (l.length - (b + 1)) := by
        dsimp only [l']; rw [List.length_append, htake_len, hdrop_len]
      have hl'_len : l'.length < l.length := by omega
      have hl'_ne : l' ≠ [] := by intro h; rw [h, List.length_nil] at hl'_len_eq; omega
      have htake_ne : l.take (a + 1) ≠ [] := by intro h; rw [h, List.length_nil] at htake_len; omega
      have hl'_hd : l'.head? = some ⟨x, hx⟩ := by
        cases l with
        | nil => simp at ha
        | cons u tl => simp [l'] at hhd ⊢; exact hhd
      have hl'_lt : l'.getLast? = some ⟨y, hy⟩ := by
        by_cases hlast_b : b + 1 = l.length
        · have hdrop : l.drop (b + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp only [l', hdrop, List.append_nil]
          rw [List.getLast?_eq_getElem?, htake_len,
            List.getElem?_eq_getElem (by rw [htake_len]; omega), List.getElem_take]
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlt
          simpa [show a + 1 - 1 = a by omega, show l.length - 1 = b by omega, heq_ab] using hlt
        · have hdrop_ne : l.drop (b + 1) ≠ [] := by intro h; rw [h, List.length_nil] at hdrop_len; omega
          dsimp only [l']
          rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_drop, if_neg (by omega)]
          exact hlt
      have hl'_st : ∀ k (hk : k + 1 < l'.length), R (l'[k]'(by omega)) (l'[k + 1]'hk) := by
        intro k hk
        by_cases hk1 : k + 1 < a + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
            List.getElem_take, List.getElem_take]
          exact hst k (by omega)
        · by_cases hk2 : k = a
          · subst hk2
            rw [List.getElem_append_left (by omega), List.getElem_take,
              List.getElem_append_right (by omega), List.getElem_drop, heq_ab]
            have hidx : b + 1 + (k + 1 - (l.take (k + 1)).length) = b + 1 := by rw [htake_len]; omega
            simp only [hidx]
            exact hst b (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
            have hst' := hst (b + 1 + (k - (a + 1))) (by omega)
            have hidx1 : b + 1 + (k - (l.take (a + 1)).length) = b + 1 + (k - (a + 1)) := by rw [htake_len]
            have hidx2 : b + 1 + (k + 1 - (l.take (a + 1)).length) = b + 1 + (k - (a + 1)) + 1 := by
              rw [htake_len]; omega
            simp only [hidx1, hidx2]
            exact hst'
      exact Nat.find_min hex_w (hlen ▸ hl'_len) ⟨l', rfl, hl'_ne, hl'_hd, hl'_lt, hl'_st⟩
    have hl_le : l.length ≤ n := by
      have := List.Nodup.length_le_card hnd; simpa using this
    have hvis_mono : ∀ k₁ k₂, k₁ ≤ k₂ → ∀ z < n, (vis k₁).getD z false = true → (vis k₂).getD z false = true := by
      intro k₁ k₂ hle; induction hle with
      | refl => intro _ _ h; exact h
      | @step m _ ih => intro z hz h; exact (hvis_step m z hz).mpr (Or.inl (ih z hz h))
    have hreach_i : ∀ i (hi : i < l.length), (vis i).getD (l[i]'hi).1 false = true := by
      intro i; induction i with
      | zero =>
        intro hi
        have h0 : l[0]'hi = ⟨x, hx⟩ := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhd; exact Option.some.inj hhd
        rw [h0]; exact (hvis0 x hx).mpr rfl
      | succ i ih =>
        intro hi
        exact (hvis_step i _ (l[i + 1]'hi).2).mpr
          (Or.inr ⟨(l[i]'(by omega)).1, (l[i]'(by omega)).2, ih (by omega), hst i hi⟩)
    have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hne
    have hlast_eq : l[l.length - 1]'(by omega) = ⟨y, hy⟩ := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlt
      exact Option.some.inj hlt
    have h1 := hreach_i (l.length - 1) (by omega)
    rw [hlast_eq] at h1
    exact hvis_mono (l.length - 1) n (by omega) y hy h1

private def numClassesBool (n : ℕ) (adj : ℕ → ℕ → Bool) : ℕ :=
  (List.range n).foldl (fun acc x =>
    if anyLtBool x (fun y => (reachList n adj x).getD y false) then acc else acc + 1) 0

private lemma primrec_numClassesBool_of_reach {α : Type*} [Primcodable α] {n : α → ℕ} {adj : α → ℕ → ℕ → Bool}
    (hn : Primrec n) (hreach : Primrec (fun p : α × ℕ => reachList (n p.1) (adj p.1) p.2)) :
    Primrec (fun a => numClassesBool (n a) (adj a)) := by
  have hcond : Primrec (fun p : α × ℕ × ℕ =>
      anyLtBool p.2.2 fun y => (reachList (n p.1) (adj p.1) p.2.2).getD y false) :=
    (primrec_anyLtBool (Primrec.snd.comp Primrec.snd)
      (((Primrec.list_getD false).comp
        (hreach.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        Primrec.snd).of_eq fun _ => rfl)).of_eq fun _ => rfl
  have hstep : Primrec (fun p : α × ℕ × ℕ =>
      if anyLtBool p.2.2 (fun y => (reachList (n p.1) (adj p.1) p.2.2).getD y false) then p.2.1 else p.2.1 + 1) :=
    (primrec_if_bool hcond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))).of_eq fun _ => rfl
  exact (Primrec.list_foldl (Primrec.list_range.comp hn) (Primrec.const 0) (Primrec.to₂ hstep)).of_eq fun _ => rfl

private lemma numClassesBool_eq_card_quot {n : ℕ} {adj : ℕ → ℕ → Bool} {r : Fin n → Fin n → Prop}
    (hsym : ∀ a < n, ∀ b < n, adj a b = true → adj b a = true)
    (hiff : ∀ a b : Fin n, Relation.EqvGen r a b ↔ Relation.EqvGen (fun u v : Fin n => adj u.1 v.1 = true) a b) :
    numClassesBool n adj = Nat.card (Quot r) := by
  classical
  let isMin (x : Fin n) : Prop := ∀ y : Fin n, y.1 < x.1 → ¬ Relation.EqvGen r x y
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc x =>
        if anyLtBool x (fun y => (reachList n adj x).getD y false) then acc else acc + 1) init =
      init + (l.filter fun x => !anyLtBool x (fun y => (reachList n adj x).getD y false)).length := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init; simp only [List.foldl_cons, List.filter_cons]
      cases h : anyLtBool a (fun y => (reachList n adj a).getD y false)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
        rw [ih (init + 1)]; omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        rw [ih init]
  have hnum : numClassesBool n adj =
      Nat.card { x : Fin n // isMin x } := by
    rw [numClassesBool, hfold, Nat.zero_add, Nat.card_eq_fintype_card]
    let f : Fin ((List.range n).filter fun x => !anyLtBool x (fun y => (reachList n adj x).getD y false)).length →
        { x : Fin n // isMin x } := fun i =>
      have hmem := List.getElem_mem i.2
      have ⟨h1, h2⟩ := List.mem_filter.mp hmem
      have hlt : ((List.range n).filter _)[i.1]'i.2 < n := List.mem_range.mp h1
      ⟨⟨_, hlt⟩, fun y hy hrel => by
        rw [Bool.not_eq_true'] at h2
        have htrue : anyLtBool _ (fun z => (reachList n adj _).getD z false) = true :=
          (anyLtBool_eq_true _ _).mpr ⟨y.1, hy, (reachList_spec hsym hlt y.2).mpr ((hiff _ _).mp hrel)⟩
        rw [h2] at htrue; cases htrue⟩
    have hbij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro i j hEq
        have hval := congrArg (fun p : { x : Fin n // isMin x } => p.1.1) hEq
        have hnd : ((List.range n).filter fun x => !anyLtBool x (fun y => (reachList n adj x).getD y false)).Nodup :=
          List.nodup_range.sublist List.filter_sublist
        exact (List.nodup_iff_injective_getElem.mp hnd) hval
      · rintro ⟨x, hx⟩
        have hmem : x.1 ∈ (List.range n).filter fun z => !anyLtBool z (fun y => (reachList n adj z).getD y false) := by
          rw [List.mem_filter, List.mem_range]
          refine ⟨x.2, ?_⟩
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro htrue
          obtain ⟨y, hyx, hry⟩ := (anyLtBool_eq_true _ _).mp htrue
          exact hx ⟨y, by omega⟩ hyx ((hiff _ _).mpr ((reachList_spec hsym x.2 (by omega)).mp hry))
        obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨⟨i, hi⟩, Subtype.ext (Fin.ext hi_eq)⟩
    have hc := Fintype.card_of_bijective hbij
    rwa [Fintype.card_fin] at hc
  rw [hnum]
  let g : { x : Fin n // isMin x } → Quot r := fun x => Quot.mk r x.1
  have hbij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hEq
      have hrel : Relation.EqvGen r x y := Quot.eq.mp hEq
      apply Subtype.ext; apply Fin.ext
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · exact absurd hrel.symm (hy x h)
      · exact h
      · exact absurd hrel (hx y h)
    · intro q
      obtain ⟨z, rfl⟩ := Quot.exists_rep q
      have hex : ∃ m : ℕ, ∃ hm : m < n, Relation.EqvGen r z ⟨m, hm⟩ := ⟨z.1, z.2, Relation.EqvGen.refl _⟩
      let m := Nat.find hex
      obtain ⟨hm, hrm⟩ := Nat.find_spec hex
      refine ⟨⟨⟨m, hm⟩, fun y hy hmy => Nat.find_min hex hy ⟨y.2, Relation.EqvGen.trans _ _ _ hrm hmy⟩⟩,
        Quot.eq.mpr hrm.symm⟩
  exact Nat.card_congr (Equiv.ofBijective g hbij)

/-! ### Bounded `Graph.EmbedsIn` checker (`embedsInWordBool`) -/

private def mapT0 (F t0 x : ℕ) : ℕ := digit F t0 x
private def mapT1 (F t1 x : ℕ) : ℕ := digit F t1 x
private def mapT2 (F t2 x : ℕ) : ℕ := digit F t2 x

private def mapStepAdj (F t0 t1 t2 a b : ℕ) : Bool :=
  (b == mapT0 F t0 a) || (b == mapT1 F t1 a) || (b == mapT2 F t2 a) ||
  (a == mapT0 F t0 b) || (a == mapT1 F t1 b) || (a == mapT2 F t2 b)

private def mapVAdj (F t1 t2 a b : ℕ) : Bool :=
  (b == mapT1 F t1 a) || (b == mapT2 F t2 a) || (a == mapT1 F t1 b) || (a == mapT2 F t2 b)

private def mapEAdj (F t0 t2 a b : ℕ) : Bool :=
  (b == mapT0 F t0 a) || (b == mapT2 F t2 a) || (a == mapT0 F t0 b) || (a == mapT2 F t2 b)

private def mapFAdj (F t0 t1 a b : ℕ) : Bool :=
  (b == mapT0 F t0 a) || (b == mapT1 F t1 a) || (a == mapT0 F t0 b) || (a == mapT1 F t1 b)

private def isClosedMapBool (F t0 t1 t2 : ℕ) : Bool :=
  decide (0 < F) &&
  allLtBool F (fun x =>
    (mapT0 F t0 (mapT0 F t0 x) == x) &&
    (mapT1 F t1 (mapT1 F t1 x) == x) &&
    (mapT2 F t2 (mapT2 F t2 x) == x) &&
    !(mapT0 F t0 x == x) &&
    !(mapT1 F t1 x == x) &&
    !(mapT2 F t2 x == x) &&
    (mapT0 F t0 (mapT2 F t2 x) == mapT2 F t2 (mapT0 F t0 x)) &&
    !(mapT0 F t0 x == mapT2 F t2 x)) &&
  allLtBool F (fun x => (reachList F (mapStepAdj F t0 t1 t2) 0).getD x false)

private def isOrientableMapBool (F t0 t1 t2 : ℕ) : Bool :=
  anyLtBool (2 ^ F) fun c =>
    allLtBool F fun x =>
      !(digit 2 c (mapT0 F t0 x) == digit 2 c x) &&
      !(digit 2 c (mapT1 F t1 x) == digit 2 c x) &&
      !(digit 2 c (mapT2 F t2 x) == digit 2 c x)

private def mapEulerGenusMatchBool (F t0 t1 t2 g : ℕ) : Bool :=
  let V := numClassesBool F (mapVAdj F t1 t2)
  let E := numClassesBool F (mapEAdj F t0 t2)
  let Fc := numClassesBool F (mapFAdj F t0 t1)
  V + Fc + g == E + 2

private def embedsInMapBool (hEnc : List ℕ) (F t0 t1 t2 : ℕ) : Bool :=
  let n := hEnc.getD 0 0
  let m := hEnc.getD 1 0
  anyLtBool (F ^ n) fun phi =>
    anyLtBool (F ^ m) fun psi =>
      allLtBool n (fun u => allLtBool n (fun v =>
        !(reachList F (mapVAdj F t1 t2) (digit F phi u)).getD (digit F phi v) false || (u == v))) &&
      allLtBool m (fun i => allLtBool m (fun j =>
        !(reachList F (mapEAdj F t0 t2) (digit F psi i)).getD (digit F psi j) false || (i == j))) &&
      allLtBool m (fun j =>
        let u := hEnc.getD (2 + 2 * j) 0
        let v := hEnc.getD (2 + 2 * j + 1) 0
        (reachList F (mapVAdj F t1 t2) (digit F psi j)).getD (digit F phi u) false &&
        (reachList F (mapVAdj F t1 t2) (mapT0 F t0 (digit F psi j))).getD (digit F phi v) false)

private def embedsInWordBool (hEnc : List ℕ) (g : ℕ) (ori : Bool) : Bool :=
  let n := hEnc.getD 0 0
  let m := hEnc.getD 1 0
  let B := 4 * (n + m + g + 1)
  anyLtBool (B + 1) fun F =>
    decide (0 < F) &&
    anyLtBool (F ^ F) fun t0 =>
      anyLtBool (F ^ F) fun t1 =>
        anyLtBool (F ^ F) fun t2 =>
          isClosedMapBool F t0 t1 t2 &&
          mapEulerGenusMatchBool F t0 t1 t2 g &&
          (isOrientableMapBool F t0 t1 t2 == ori) &&
          embedsInMapBool hEnc F t0 t1 t2

private def mapOfCodes (F t0 t1 t2 : ℕ) (hF : 0 < F) : Map where
  F := F
  t0 x := ⟨digit F t0 x.1, digit_lt hF⟩
  t1 x := ⟨digit F t1 x.1, digit_lt hF⟩
  t2 x := ⟨digit F t2 x.1, digit_lt hF⟩

private lemma mapStepAdj_symm (F t0 t1 t2 a b : ℕ) :
    mapStepAdj F t0 t1 t2 a b = true → mapStepAdj F t0 t1 t2 b a = true := by
  simp only [mapStepAdj, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma mapVAdj_symm (F t1 t2 a b : ℕ) :
    mapVAdj F t1 t2 a b = true → mapVAdj F t1 t2 b a = true := by
  simp only [mapVAdj, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma mapEAdj_symm (F t0 t2 a b : ℕ) :
    mapEAdj F t0 t2 a b = true → mapEAdj F t0 t2 b a = true := by
  simp only [mapEAdj, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma mapFAdj_symm (F t0 t1 a b : ℕ) :
    mapFAdj F t0 t1 a b = true → mapFAdj F t0 t1 b a = true := by
  simp only [mapFAdj, Bool.or_eq_true, beq_iff_eq]; tauto

private lemma isClosedMapBool_iff {F t0 t1 t2 : ℕ} (hF : 0 < F) :
    isClosedMapBool F t0 t1 t2 = true ↔ (mapOfCodes F t0 t1 t2 hF).IsClosed := by
  let M := mapOfCodes F t0 t1 t2 hF
  have hstep_eqv : ∀ a b : Fin F,
      Relation.EqvGen M.step a b ↔ Relation.EqvGen (fun u v : Fin F => mapStepAdj F t0 t1 t2 u.1 v.1 = true) a b := by
    intro a b; constructor
    · intro h; induction h with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel u v huv =>
        refine Relation.EqvGen.rel _ _ ?_
        simp only [mapStepAdj, mapT0, mapT1, mapT2, Bool.or_eq_true, beq_iff_eq]
        rcases huv with rfl | rfl | rfl <;> simp [M, mapOfCodes]
    · intro h; induction h with
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      | rel u v huv =>
        simp only [mapStepAdj, mapT0, mapT1, mapT2, Bool.or_eq_true, beq_iff_eq] at huv
        rcases huv with (((((h | h) | h) | h) | h) | h)
        · exact Relation.EqvGen.rel _ _ (Or.inl (Fin.ext h : v = M.t0 u))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl (Fin.ext h : v = M.t1 u)))
        · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Fin.ext h : v = M.t2 u)))
        · exact (Relation.EqvGen.rel (r := M.step) _ _ (Or.inl (Fin.ext h : u = M.t0 v))).symm
        · exact (Relation.EqvGen.rel (r := M.step) _ _ (Or.inr (Or.inl (Fin.ext h : u = M.t1 v)))).symm
        · exact (Relation.EqvGen.rel (r := M.step) _ _ (Or.inr (Or.inr (Fin.ext h : u = M.t2 v)))).symm
  simp only [isClosedMapBool, hF, decide_true, Bool.true_and, Bool.and_eq_true, allLtBool_eq_true,
    Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨hloc, hconn⟩
    refine ⟨hF, fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
    · have h := (hloc x.1 x.2).1.1.1.1.1
      exact ⟨Fin.ext h.1.1, Fin.ext h.1.2, Fin.ext h.2⟩
    · have h := (hloc x.1 x.2).1.1
      exact ⟨fun heq => h.1.1.2 (congrArg Fin.val heq),
             fun heq => h.1.2 (congrArg Fin.val heq),
             fun heq => h.2 (congrArg Fin.val heq)⟩
    · have h := hloc x.1 x.2
      exact ⟨Fin.ext h.1.2, fun heq => h.2 (congrArg Fin.val heq)⟩
    · have hx := (hstep_eqv ⟨0, hF⟩ x).mpr ((reachList_spec (fun a _ b _ => mapStepAdj_symm F t0 t1 t2 a b) hF x.2).mp (hconn x.1 x.2))
      have hy := (hstep_eqv ⟨0, hF⟩ y).mpr ((reachList_spec (fun a _ b _ => mapStepAdj_symm F t0 t1 t2 a b) hF y.2).mp (hconn y.1 y.2))
      exact Relation.EqvGen.trans _ _ _ hx.symm hy
  · intro hcl
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · let fx : Fin F := ⟨x, hx⟩
      exact ⟨⟨⟨⟨⟨⟨⟨congrArg Fin.val (hcl.t0_t0 fx), congrArg Fin.val (hcl.t1_t1 fx)⟩,
        congrArg Fin.val (hcl.t2_t2 fx)⟩,
        fun h => hcl.t0_ne fx (Fin.ext h)⟩,
        fun h => hcl.t1_ne fx (Fin.ext h)⟩,
        fun h => hcl.t2_ne fx (Fin.ext h)⟩,
        congrArg Fin.val (hcl.t0_t2 fx)⟩,
        fun h => hcl.t0_ne_t2 fx (Fin.ext h)⟩
    · exact (reachList_spec (fun a _ b _ => mapStepAdj_symm F t0 t1 t2 a b) hF hx).mpr
        ((hstep_eqv ⟨0, hF⟩ ⟨x, hx⟩).mp (hcl.connected ⟨0, hF⟩ ⟨x, hx⟩))

private lemma mapVAdj_eqv {F t0 t1 t2 : ℕ} (hF : 0 < F) (a b : Fin F) :
    Relation.EqvGen (mapOfCodes F t0 t1 t2 hF).vStep a b ↔
      Relation.EqvGen (fun u v : Fin F => mapVAdj F t1 t2 u.1 v.1 = true) a b := by
  constructor
  · intro h; induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      refine Relation.EqvGen.rel _ _ ?_
      simp only [mapVAdj, mapT1, mapT2, Bool.or_eq_true, beq_iff_eq]
      rcases huv with rfl | rfl <;> simp [mapOfCodes]
  · intro h; induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      simp only [mapVAdj, mapT1, mapT2, Bool.or_eq_true, beq_iff_eq] at huv
      rcases huv with (((h | h) | h) | h)
      · exact Relation.EqvGen.rel _ _ (Or.inl (Fin.ext h : v = (mapOfCodes F t0 t1 t2 hF).t1 u))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Fin.ext h : v = (mapOfCodes F t0 t1 t2 hF).t2 u))
      · exact (Relation.EqvGen.rel (r := (mapOfCodes F t0 t1 t2 hF).vStep) _ _ (Or.inl (Fin.ext h : u = (mapOfCodes F t0 t1 t2 hF).t1 v))).symm
      · exact (Relation.EqvGen.rel (r := (mapOfCodes F t0 t1 t2 hF).vStep) _ _ (Or.inr (Fin.ext h : u = (mapOfCodes F t0 t1 t2 hF).t2 v))).symm

private lemma mapEAdj_eqv {F t0 t1 t2 : ℕ} (hF : 0 < F) (a b : Fin F) :
    Relation.EqvGen (mapOfCodes F t0 t1 t2 hF).eStep a b ↔
      Relation.EqvGen (fun u v : Fin F => mapEAdj F t0 t2 u.1 v.1 = true) a b := by
  constructor
  · intro h; induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      refine Relation.EqvGen.rel _ _ ?_
      simp only [mapEAdj, mapT0, mapT2, Bool.or_eq_true, beq_iff_eq]
      rcases huv with rfl | rfl <;> simp [mapOfCodes]
  · intro h; induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      simp only [mapEAdj, mapT0, mapT2, Bool.or_eq_true, beq_iff_eq] at huv
      rcases huv with (((h | h) | h) | h)
      · exact Relation.EqvGen.rel _ _ (Or.inl (Fin.ext h : v = (mapOfCodes F t0 t1 t2 hF).t0 u))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Fin.ext h : v = (mapOfCodes F t0 t1 t2 hF).t2 u))
      · exact (Relation.EqvGen.rel (r := (mapOfCodes F t0 t1 t2 hF).eStep) _ _ (Or.inl (Fin.ext h : u = (mapOfCodes F t0 t1 t2 hF).t0 v))).symm
      · exact (Relation.EqvGen.rel (r := (mapOfCodes F t0 t1 t2 hF).eStep) _ _ (Or.inr (Fin.ext h : u = (mapOfCodes F t0 t1 t2 hF).t2 v))).symm

private lemma mapFAdj_eqv {F t0 t1 t2 : ℕ} (hF : 0 < F) (a b : Fin F) :
    Relation.EqvGen (mapOfCodes F t0 t1 t2 hF).fStep a b ↔
      Relation.EqvGen (fun u v : Fin F => mapFAdj F t0 t1 u.1 v.1 = true) a b := by
  constructor
  · intro h; induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      refine Relation.EqvGen.rel _ _ ?_
      simp only [mapFAdj, mapT0, mapT1, Bool.or_eq_true, beq_iff_eq]
      rcases huv with rfl | rfl <;> simp [mapOfCodes]
  · intro h; induction h with
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    | rel u v huv =>
      simp only [mapFAdj, mapT0, mapT1, Bool.or_eq_true, beq_iff_eq] at huv
      rcases huv with (((h | h) | h) | h)
      · exact Relation.EqvGen.rel _ _ (Or.inl (Fin.ext h : v = (mapOfCodes F t0 t1 t2 hF).t0 u))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Fin.ext h : v = (mapOfCodes F t0 t1 t2 hF).t1 u))
      · exact (Relation.EqvGen.rel (r := (mapOfCodes F t0 t1 t2 hF).fStep) _ _ (Or.inl (Fin.ext h : u = (mapOfCodes F t0 t1 t2 hF).t0 v))).symm
      · exact (Relation.EqvGen.rel (r := (mapOfCodes F t0 t1 t2 hF).fStep) _ _ (Or.inr (Fin.ext h : u = (mapOfCodes F t0 t1 t2 hF).t1 v))).symm

private lemma isOrientableMapBool_iff {F t0 t1 t2 : ℕ} (hF : 0 < F) :
    isOrientableMapBool F t0 t1 t2 = true ↔ (mapOfCodes F t0 t1 t2 hF).IsOrientable := by
  simp only [isOrientableMapBool, anyLtBool_eq_true, allLtBool_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨c, _, hc⟩
    refine ⟨fun x => digit 2 c x.1 == 1, fun x => ?_⟩
    have hx := hc x.1 x.2
    have h0 := digit_lt (b := 2) (code := c) (i := x.1) (by omega)
    have h1 := digit_lt (b := 2) (code := c) (i := mapT0 F t0 x.1) (by omega)
    have h2 := digit_lt (b := 2) (code := c) (i := mapT1 F t1 x.1) (by omega)
    have h3 := digit_lt (b := 2) (code := c) (i := mapT2 F t2 x.1) (by omega)
    dsimp only [mapT0, mapT1, mapT2] at hx h1 h2 h3
    have hne : ∀ a b : ℕ, a < 2 → b < 2 → a ≠ b → (a == 1) ≠ (b == 1) := by
      intro a b ha hb h
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b => cases b with | zero => decide | succ _ => omega
      | succ a =>
        cases a with
        | zero =>
          cases b with
          | zero => decide
          | succ b => cases b with | zero => omega | succ _ => omega
        | succ _ => omega
    exact ⟨hne _ _ h1 h0 hx.1.1, hne _ _ h2 h0 hx.1.2, hne _ _ h3 h0 hx.2⟩
  · rintro ⟨col, hcol⟩
    obtain ⟨c, hc, hdig⟩ := exists_code_of_fn (b := 2) (k := F) (by omega) (fun x => ⟨(col x).toNat, by cases col x <;> simp⟩)
    refine ⟨c, hc, fun x hx => ?_⟩
    have h := hcol ⟨x, hx⟩
    have hx0 := hdig ⟨x, hx⟩
    have ht0 := hdig ⟨mapT0 F t0 x, digit_lt hF⟩
    have ht1 := hdig ⟨mapT1 F t1 x, digit_lt hF⟩
    have ht2 := hdig ⟨mapT2 F t2 x, digit_lt hF⟩
    have hne_toNat : ∀ a b : Bool, a ≠ b → a.toNat ≠ b.toNat := by decide
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [ht0, hx0]; exact hne_toNat _ _ h.1
    · rw [ht1, hx0]; exact hne_toNat _ _ h.2.1
    · rw [ht2, hx0]; exact hne_toNat _ _ h.2.2

private lemma mapEulerGenusMatchBool_iff {F t0 t1 t2 g : ℕ} (hF : 0 < F) :
    mapEulerGenusMatchBool F t0 t1 t2 g = true ↔ (mapOfCodes F t0 t1 t2 hF).eulerChar = 2 - (g : ℤ) := by
  let M := mapOfCodes F t0 t1 t2 hF
  have hMF : M.F = F := rfl
  change (numClassesBool F (mapVAdj F t1 t2) + numClassesBool F (mapFAdj F t0 t1) + g ==
      numClassesBool F (mapEAdj F t0 t2) + 2) = true ↔
    ((Nat.card (Quot M.vStep) : ℤ) - (Nat.card (Quot M.eStep) : ℤ) + (Nat.card (Quot M.fStep) : ℤ)) = 2 - (g : ℤ)
  have hV : numClassesBool F (mapVAdj F t1 t2) = Nat.card (Quot M.vStep) :=
    numClassesBool_eq_card_quot (n := F) (r := M.vStep)
      (fun a _ b _ => mapVAdj_symm F t1 t2 a b) (mapVAdj_eqv hF)
  have hE : numClassesBool F (mapEAdj F t0 t2) = Nat.card (Quot M.eStep) :=
    numClassesBool_eq_card_quot (n := F) (r := M.eStep)
      (fun a _ b _ => mapEAdj_symm F t0 t2 a b) (mapEAdj_eqv hF)
  have hFc : numClassesBool F (mapFAdj F t0 t1) = Nat.card (Quot M.fStep) :=
    numClassesBool_eq_card_quot (n := F) (r := M.fStep)
      (fun a _ b _ => mapFAdj_symm F t0 t1 a b) (mapFAdj_eqv hF)
  rw [hV, hE, hFc, beq_iff_eq]; omega

private lemma graph_encode_getD (H : Graph) :
    H.encode.getD 0 0 = H.n ∧
    H.encode.getD 1 0 = H.m ∧
    H.encode.length = 2 + 2 * H.m ∧
    (∀ j : Fin H.m, H.encode.getD (2 + 2 * j.1) 0 = (H.edge j).1 ∧
      H.encode.getD (2 + 2 * j.1 + 1) 0 = (H.edge j).2) := by
  have hflat : ∀ (ps : List (ℕ × ℕ)),
      (ps.flatMap fun p => [p.1, p.2]).length = 2 * ps.length ∧
      ∀ (j : Fin ps.length),
        (ps.flatMap fun p => [p.1, p.2]).getD (2 * j.1) 0 = (ps[j.1]'j.2).1 ∧
        (ps.flatMap fun p => [p.1, p.2]).getD (2 * j.1 + 1) 0 = (ps[j.1]'j.2).2 := by
    intro ps; induction ps with
    | nil => exact ⟨rfl, fun j => Fin.elim0 j⟩
    | cons p tl ih =>
      refine ⟨by simp [List.flatMap_cons, ih.1]; omega, fun ⟨j, hj⟩ => ?_⟩
      cases j with
      | zero => simp [List.flatMap_cons]
      | succ j =>
        have hj' : j < tl.length := by simp at hj; omega
        have h := ih.2 ⟨j, hj'⟩
        simpa [List.flatMap_cons, show 2 * (j + 1) = (2 * j) + 2 by omega,
          show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega] using h
  have hf := hflat H.edges
  refine ⟨rfl, rfl, by simp [Graph.encode, encPairs, Graph.m, hf.1]; omega, fun j => ?_⟩
  have h := hf.2 j
  have h1 : H.encode.getD (2 + 2 * j.1) 0 = (H.edges.flatMap fun p => [p.1, p.2]).getD (2 * j.1) 0 := by
    simp only [Graph.encode, encPairs, show 2 + 2 * j.1 = (2 * j.1) + 2 by omega]; rfl
  have h2 : H.encode.getD (2 + 2 * j.1 + 1) 0 = (H.edges.flatMap fun p => [p.1, p.2]).getD (2 * j.1 + 1) 0 := by
    simp only [Graph.encode, encPairs, show 2 + 2 * j.1 + 1 = (2 * j.1 + 1) + 2 by omega]; rfl
  exact ⟨h1.trans h.1, h2.trans h.2⟩

private lemma embedsInWordBool_iff {H : Graph} (hV : H.IsValid) (g : ℕ) (ori : Bool) :
    embedsInWordBool H.encode g ori = true ↔ H.EmbedsIn (2 - (g : ℤ)) (ori = true) := by
  have ⟨hgn, hgm, _, hge⟩ := graph_encode_getD H
  rw [embedsIn_iff_exists_bounded hV (by omega : 2 - (g : ℤ) ≤ 2) ori]
  have htoNat : (2 - (2 - (g : ℤ))).toNat = g := by omega
  rw [htoNat]
  simp only [embedsInWordBool, hgn, hgm, anyLtBool_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro ⟨F, hFB, hFpos, t0, _, t1, _, t2, _, ⟨⟨⟨hclB, hchiB⟩, horiB⟩, hembB⟩⟩
    let M := mapOfCodes F t0 t1 t2 hFpos
    have hcl := (isClosedMapBool_iff hFpos).mp hclB
    have hchi := (mapEulerGenusMatchBool_iff hFpos).mp hchiB
    have hori : M.IsOrientable ↔ ori = true := by
      rw [← isOrientableMapBool_iff hFpos, horiB]
    simp only [embedsInMapBool, hgn, hgm, anyLtBool_eq_true, Bool.and_eq_true, allLtBool_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hembB
    obtain ⟨phi, _, psi, _, ⟨hφB, hψB⟩, hendsB⟩ := hembB
    refine ⟨M, show F ≤ 4 * (H.n + H.m + g + 1) by omega, hcl, hchi, hori,
      fun u => ⟨digit F phi u, digit_lt hFpos⟩, fun j => ⟨digit F psi j.1, digit_lt hFpos⟩, ?_, ?_, ?_⟩
    · intro u hu v hv hsv
      have hreach := (reachList_spec (fun a _ b _ => mapVAdj_symm F t1 t2 a b)
        (digit_lt (b := F) (code := phi) (i := u) hFpos)
        (digit_lt (b := F) (code := phi) (i := v) hFpos)).mpr
        ((mapVAdj_eqv hFpos _ _).mp (Map.sameVertex_iff_eqvGen.mp hsv))
      rcases hφB u hu v hv with hfalse | heq
      · rw [hreach] at hfalse; cases hfalse
      · exact heq
    · intro i j hse
      have hreach := (reachList_spec (fun a _ b _ => mapEAdj_symm F t0 t2 a b)
        (digit_lt (b := F) (code := psi) (i := i.1) hFpos)
        (digit_lt (b := F) (code := psi) (i := j.1) hFpos)).mpr
        ((mapEAdj_eqv hFpos _ _).mp (Map.sameEdge_iff_eqvGen.mp hse))
      rcases hψB i.1 i.2 j.1 j.2 with hfalse | heq
      · rw [hreach] at hfalse; cases hfalse
      · exact Fin.ext heq
    · intro j
      have hj := hendsB j.1 j.2
      rw [(hge j).1, (hge j).2] at hj
      refine ⟨Map.sameVertex_iff_eqvGen.mpr ((mapVAdj_eqv hFpos _ _).mpr
        ((reachList_spec (fun a _ b _ => mapVAdj_symm F t1 t2 a b) (digit_lt hFpos) (digit_lt hFpos)).mp hj.1)),
        Map.sameVertex_iff_eqvGen.mpr ((mapVAdj_eqv hFpos _ _).mpr
        ((reachList_spec (fun a _ b _ => mapVAdj_symm F t1 t2 a b) (digit_lt hFpos) (digit_lt hFpos)).mp hj.2))⟩
  · rintro ⟨M, hMF, hcl, hchi, hori, φ, ψ, hφ, hψ, hends⟩
    have hFpos : 0 < M.F := hcl.F_pos
    obtain ⟨t0, ht0_lt, ht0⟩ := exists_code_of_fn hFpos M.t0
    obtain ⟨t1, ht1_lt, ht1⟩ := exists_code_of_fn hFpos M.t1
    obtain ⟨t2, ht2_lt, ht2⟩ := exists_code_of_fn hFpos M.t2
    have hM_eq : mapOfCodes M.F t0 t1 t2 hFpos = M := by
      cases M; simp only [mapOfCodes, Map.mk.injEq, heq_eq_eq, true_and]
      exact ⟨funext fun x => Fin.ext (ht0 x), funext fun x => Fin.ext (ht1 x), funext fun x => Fin.ext (ht2 x)⟩
    obtain ⟨phi, hphi_lt, hphi⟩ := exists_code_of_fn hFpos (fun u : Fin H.n => φ u.1)
    obtain ⟨psi, hpsi_lt, hpsi⟩ := exists_code_of_fn hFpos ψ
    refine ⟨M.F, by omega, hFpos, t0, ht0_lt, t1, ht1_lt, t2, ht2_lt, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · exact (isClosedMapBool_iff hFpos).mpr (hM_eq.symm ▸ hcl)
    · exact (mapEulerGenusMatchBool_iff hFpos).mpr (hM_eq.symm ▸ hchi)
    · cases ori
      · simp only [Bool.false_eq_true, iff_false] at hori
        exact Bool.eq_false_iff.mpr fun h => hori (hM_eq ▸ (isOrientableMapBool_iff hFpos).mp h)
      · exact (isOrientableMapBool_iff hFpos).mpr (hM_eq.symm ▸ hori.mpr rfl)
    have hvStep_eq : (mapOfCodes M.F t0 t1 t2 hFpos).vStep = M.vStep := by
      funext (a : Fin M.F) (b : Fin M.F)
      simp only [Map.vStep, mapOfCodes]
      have h1 : (⟨digit M.F t1 a.1, digit_lt hFpos⟩ : Fin M.F) = M.t1 a := Fin.ext (ht1 a)
      have h2 : (⟨digit M.F t2 a.1, digit_lt hFpos⟩ : Fin M.F) = M.t2 a := Fin.ext (ht2 a)
      rw [h1, h2]
    have heStep_eq : (mapOfCodes M.F t0 t1 t2 hFpos).eStep = M.eStep := by
      funext (a : Fin M.F) (b : Fin M.F)
      simp only [Map.eStep, mapOfCodes]
      have h0 : (⟨digit M.F t0 a.1, digit_lt hFpos⟩ : Fin M.F) = M.t0 a := Fin.ext (ht0 a)
      have h2 : (⟨digit M.F t2 a.1, digit_lt hFpos⟩ : Fin M.F) = M.t2 a := Fin.ext (ht2 a)
      rw [h0, h2]
    · simp only [embedsInMapBool, hgn, hgm, anyLtBool_eq_true, Bool.and_eq_true, allLtBool_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨phi, hphi_lt, psi, hpsi_lt, ⟨?_, ?_⟩, ?_⟩
      · intro u hu v hv
        by_cases hreach : (reachList M.F (mapVAdj M.F t1 t2) (digit M.F phi u)).getD (digit M.F phi v) false = true
        · right
          have h1 := (mapVAdj_eqv (t0 := t0) hFpos ⟨digit M.F phi u, digit_lt hFpos⟩ ⟨digit M.F phi v, digit_lt hFpos⟩).mpr
            ((reachList_spec (fun a _ b _ => mapVAdj_symm M.F t1 t2 a b) (digit_lt hFpos) (digit_lt hFpos)).mp hreach)
          rw [hvStep_eq] at h1
          have hu' : (⟨digit M.F phi u, digit_lt hFpos⟩ : Fin M.F) = φ u := Fin.ext (hphi ⟨u, hu⟩)
          have hv' : (⟨digit M.F phi v, digit_lt hFpos⟩ : Fin M.F) = φ v := Fin.ext (hphi ⟨v, hv⟩)
          rw [hu', hv'] at h1
          exact hφ u hu v hv (Map.sameVertex_iff_eqvGen.mpr h1)
        · left; exact Bool.eq_false_iff.mpr hreach
      · intro i hi j hj
        by_cases hreach : (reachList M.F (mapEAdj M.F t0 t2) (digit M.F psi i)).getD (digit M.F psi j) false = true
        · right
          have h1 := (mapEAdj_eqv (t1 := t1) hFpos ⟨digit M.F psi i, digit_lt hFpos⟩ ⟨digit M.F psi j, digit_lt hFpos⟩).mpr
            ((reachList_spec (fun a _ b _ => mapEAdj_symm M.F t0 t2 a b) (digit_lt hFpos) (digit_lt hFpos)).mp hreach)
          rw [heStep_eq] at h1
          have hi' : (⟨digit M.F psi i, digit_lt hFpos⟩ : Fin M.F) = ψ ⟨i, hi⟩ := Fin.ext (hpsi ⟨i, hi⟩)
          have hj' : (⟨digit M.F psi j, digit_lt hFpos⟩ : Fin M.F) = ψ ⟨j, hj⟩ := Fin.ext (hpsi ⟨j, hj⟩)
          rw [hi', hj'] at h1
          exact congrArg Fin.val (hψ ⟨i, hi⟩ ⟨j, hj⟩ (Map.sameEdge_iff_eqvGen.mpr h1))
        · left; exact Bool.eq_false_iff.mpr hreach
      · intro j hj
        rw [(hge ⟨j, hj⟩).1, (hge ⟨j, hj⟩).2]
        have hv_e := hV _ (List.getElem_mem hj)
        have hpsi_j : (⟨digit M.F psi j, digit_lt hFpos⟩ : Fin M.F) = ψ ⟨j, hj⟩ := Fin.ext (hpsi ⟨j, hj⟩)
        have hphi_1 : (⟨digit M.F phi (H.edge ⟨j, hj⟩).1, digit_lt hFpos⟩ : Fin M.F) = φ (H.edge ⟨j, hj⟩).1 :=
          Fin.ext (hphi ⟨(H.edge ⟨j, hj⟩).1, hv_e.1⟩)
        have hphi_2 : (⟨digit M.F phi (H.edge ⟨j, hj⟩).2, digit_lt hFpos⟩ : Fin M.F) = φ (H.edge ⟨j, hj⟩).2 :=
          Fin.ext (hphi ⟨(H.edge ⟨j, hj⟩).2, hv_e.2⟩)
        have ht0_j : (⟨digit M.F t0 (digit M.F psi j), digit_lt hFpos⟩ : Fin M.F) = M.t0 (ψ ⟨j, hj⟩) := by
          apply Fin.ext
          change digit M.F t0 (digit M.F psi j) = (M.t0 (ψ ⟨j, hj⟩)).1
          rw [hpsi ⟨j, hj⟩, ht0]
        refine ⟨(reachList_spec (fun a _ b _ => mapVAdj_symm M.F t1 t2 a b) (digit_lt hFpos) (digit_lt hFpos)).mpr
            ((mapVAdj_eqv (t0 := t0) hFpos _ _).mp ?_),
          (reachList_spec (fun a _ b _ => mapVAdj_symm M.F t1 t2 a b) (digit_lt hFpos) (digit_lt hFpos)).mpr
            ((mapVAdj_eqv (t0 := t0) hFpos _ _).mp ?_)⟩
        · rw [hvStep_eq, hpsi_j, hphi_1]; exact Map.sameVertex_iff_eqvGen.mp (hends ⟨j, hj⟩).1
        · rw [hvStep_eq, ht0_j, hphi_2]; exact Map.sameVertex_iff_eqvGen.mp (hends ⟨j, hj⟩).2

/-! ### Surface-word encoding, mesh adjacency, and minor checker (`hasMinorMeshBool`) -/

private def decodeWord (wLen wCode : ℕ) : SurfaceWord :=
  (List.range wLen).map fun i => if digit 2 wCode i == 1 then .handle else .crosscap

private def wordGenusBool (wLen wCode : ℕ) : ℕ :=
  (List.range wLen).foldl (fun acc i => acc + if digit 2 wCode i == 1 then 2 else 1) 0

private def wordOriBool (wLen wCode : ℕ) : Bool :=
  allLtBool wLen fun i => digit 2 wCode i == 1

private def wordBlockCountBool (wLen wCode : ℕ) : ℕ :=
  (List.range wLen).foldl (fun acc i => acc + if digit 2 wCode i == 1 then 4 else 2) 0

private lemma decodeWord_length (wLen wCode : ℕ) : (decodeWord wLen wCode).length = wLen := by
  simp [decodeWord]

private lemma exists_wordCode (W : SurfaceWord) :
    ∃ wCode < 2 ^ W.length, decodeWord W.length wCode = W := by
  obtain ⟨c, hc, hdig⟩ := exists_code_of_fn (b := 2) (k := W.length) (by omega)
    (fun i => match W[i.1]'i.2 with | .handle => ⟨1, by omega⟩ | .crosscap => ⟨0, by omega⟩)
  refine ⟨c, hc, List.ext_getElem (by simp [decodeWord]) fun i h1 h2 => ?_⟩
  simp only [decodeWord, List.getElem_map, List.getElem_range]
  have hd := hdig ⟨i, h2⟩
  cases hWi : W[i]'h2 <;> simp [hWi] at hd ⊢ <;> simp [hd]

private lemma wordInvariants_eq (wLen wCode : ℕ) :
    wordGenusBool wLen wCode = (decodeWord wLen wCode).eulerGenus ∧
    wordOriBool wLen wCode = (decodeWord wLen wCode).isOrientable ∧
    wordBlockCountBool wLen wCode = (decodeWord wLen wCode).blockCount := by
  have hgen : ∀ l : List ℕ,
      l.foldl (fun acc i => acc + if digit 2 wCode i == 1 then 2 else 1) 0 =
        SurfaceWord.eulerGenus (l.map fun i => if digit 2 wCode i == 1 then SurfaceLetter.handle else .crosscap) ∧
      l.foldl (fun acc i => acc + if digit 2 wCode i == 1 then 4 else 2) 0 =
        SurfaceWord.blockCount (l.map fun i => if digit 2 wCode i == 1 then SurfaceLetter.handle else .crosscap) := by
    have hshift : ∀ (f : ℕ → ℕ) (l : List ℕ) (a : ℕ),
        l.foldl (fun acc i => acc + f i) a = a + l.foldl (fun acc i => acc + f i) 0 := by
      intro f l; induction l with
      | nil => intro a; simp
      | cons x tl ih => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih, ih (f x)]; omega
    intro l; induction l with
    | nil => simp [SurfaceWord.eulerGenus, SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps]
    | cons x tl ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.map_cons]
      rw [hshift (fun i => if digit 2 wCode i == 1 then 2 else 1) tl,
          hshift (fun i => if digit 2 wCode i == 1 then 4 else 2) tl, ih.1, ih.2]
      cases h : (digit 2 wCode x == 1) <;>
        simp [SurfaceWord.eulerGenus, SurfaceWord.blockCount, SurfaceWord.numHandles,
          SurfaceWord.numCrosscaps] <;> omega
  have hori : wordOriBool wLen wCode = (decodeWord wLen wCode).isOrientable := by
    apply Bool.eq_iff_iff.mpr
    simp only [wordOriBool, allLtBool_eq_true, SurfaceWord.isOrientable, SurfaceWord.numCrosscaps,
      beq_iff_eq, List.count_eq_zero, decodeWord, List.mem_map, List.mem_range, not_exists, not_and]
    constructor
    · intro h i hi; rw [h i hi]; decide
    · intro h i hi
      have hne := h i hi
      by_cases h1 : digit 2 wCode i = 1
      · exact h1
      · exfalso; exact hne (by simp [h1])
  exact ⟨(hgen _).1, hori, (hgen _).2⟩

private def meshPairsBool (wLen wCode M_ord : ℕ) : List (ℕ × ℕ) :=
  ((List.range wLen).foldl (fun (st : ℕ × List (ℕ × ℕ)) i =>
    if digit 2 wCode i == 1 then
      (st.1 + 4 * M_ord,
        st.2 ++ ((List.range M_ord).map fun j => (st.1 + j, st.1 + 3 * M_ord - 1 - j)) ++
                ((List.range M_ord).map fun j => (st.1 + M_ord + j, st.1 + 4 * M_ord - 1 - j)))
    else
      (st.1 + 2 * M_ord,
        st.2 ++ ((List.range M_ord).map fun j => (st.1 + j, st.1 + M_ord + j)))) (0, [])).2

private lemma meshPairsBool_eq (wLen wCode M_ord : ℕ) :
    meshPairsBool wLen wCode M_ord = surfaceWordPairs (decodeWord wLen wCode) M_ord := by
  have haux : ∀ (l : List ℕ) (off : ℕ) (acc : List (ℕ × ℕ)),
      l.foldl (fun (st : ℕ × List (ℕ × ℕ)) i =>
        if digit 2 wCode i == 1 then
          (st.1 + 4 * M_ord,
            st.2 ++ ((List.range M_ord).map fun j => (st.1 + j, st.1 + 3 * M_ord - 1 - j)) ++
                    ((List.range M_ord).map fun j => (st.1 + M_ord + j, st.1 + 4 * M_ord - 1 - j)))
        else
          (st.1 + 2 * M_ord,
            st.2 ++ ((List.range M_ord).map fun j => (st.1 + j, st.1 + M_ord + j)))) (off, acc) =
      (off + SurfaceWord.blockCount (l.map fun i => if digit 2 wCode i == 1 then SurfaceLetter.handle else .crosscap) * M_ord,
       acc ++ surfaceWordPairsAux (l.map fun i => if digit 2 wCode i == 1 then .handle else .crosscap) M_ord off) := by
    intro l; induction l with
    | nil =>
      intro off acc
      simp [SurfaceWord.blockCount, SurfaceWord.numHandles, SurfaceWord.numCrosscaps, surfaceWordPairsAux]
    | cons x tl ih =>
      intro off acc
      simp only [List.foldl_cons, List.map_cons]
      cases h : (digit 2 wCode x == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        simp only [surfaceWordPairsAux, SurfaceWord.blockCount, SurfaceWord.numHandles,
          SurfaceWord.numCrosscaps, List.count_cons, List.append_assoc]
        refine Prod.ext ?_ rfl
        have : (SurfaceLetter.crosscap == SurfaceLetter.handle) = false := rfl
        simp only [this, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.add_mul]
        omega
      · simp only [↓reduceIte]
        rw [ih]
        simp only [surfaceWordPairsAux, SurfaceWord.blockCount, SurfaceWord.numHandles,
          SurfaceWord.numCrosscaps, List.count_cons, List.append_assoc]
        refine Prod.ext ?_ rfl
        have : (SurfaceLetter.handle == SurfaceLetter.crosscap) = false := rfl
        simp only [this, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.add_mul]
        omega
  simpa [meshPairsBool, surfaceWordPairs, decodeWord] using congrArg Prod.snd (haux (List.range wLen) 0 [])

private def meshEdgesList (wLen wCode M_ord : ℕ) : List (ℕ × ℕ) :=
  let K := wordBlockCountBool wLen wCode * M_ord
  ((List.range M_ord).flatMap fun r =>
    (List.range K).map fun c => (r * K + c, r * K + (c + 1) % K)) ++
  ((List.range (M_ord - 1)).flatMap fun r =>
    (List.range K).map fun c => (r * K + c, (r + 1) * K + c)) ++
  ((meshPairsBool wLen wCode M_ord).map fun pr => (pr.1, pr.2))

private lemma meshEdgesList_eq (wLen wCode M_ord : ℕ) :
    meshEdgesList wLen wCode M_ord = (surfaceMesh (decodeWord wLen wCode) M_ord).edges := by
  have hbc := (wordInvariants_eq wLen wCode).2.2
  have hpr := meshPairsBool_eq wLen wCode M_ord
  simp only [meshEdgesList, surfaceMesh, cylGridWithMatching, cylGrid, gridVertex, hbc, hpr,
    Nat.zero_mul, Nat.zero_add, List.append_assoc]

private def meshAdjBool (edges : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  !(u == v) &&
  edges.foldl (fun acc e => acc || ((e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))) false

private lemma meshAdjBool_iff (G : Graph) (u v : ℕ) :
    meshAdjBool G.edges u v = true ↔ G.adj.Adj u v := by
  have hfold : ∀ (es : List (ℕ × ℕ)) (init : Bool),
      es.foldl (fun acc e => acc || ((e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))) init = true ↔
      init = true ∨ ∃ e ∈ es, Joins e u v := by
    intro es; induction es with
    | nil => intro init; simp
    | cons e tl ih =>
      intro init
      simp only [List.foldl_cons, ih, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_cons, Joins]
      constructor
      · rintro ((h | h) | ⟨e', he', hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨e, Or.inl rfl, h⟩
        · exact Or.inr ⟨e', Or.inr he', hj⟩
      · rintro (h | ⟨e', rfl | he', hj⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hj)
        · exact Or.inr ⟨e', he', hj⟩
  simp only [meshAdjBool, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, hfold,
    Bool.false_eq_true, false_or, Graph.adj]

private def hasMinorMeshBool (hEnc : List ℕ) (wLen wCode M_ord : ℕ) : Bool :=
  let n := hEnc.getD 0 0
  let m := hEnc.getD 1 0
  let K := wordBlockCountBool wLen wCode * M_ord
  let V := M_ord * K
  let edges := meshEdgesList wLen wCode M_ord
  anyLtBool ((n + 1) ^ V) fun lbl =>
    allLtBool n (fun x =>
      anyLtBool V (fun u => digit (n + 1) lbl u == x) &&
      allLtBool V (fun u => allLtBool V (fun v =>
        !(digit (n + 1) lbl u == x && digit (n + 1) lbl v == x) ||
        (reachList V (fun a b => digit (n + 1) lbl a == x && digit (n + 1) lbl b == x && meshAdjBool edges a b) u).getD v false))) &&
    allLtBool m (fun j =>
      let a := hEnc.getD (2 + 2 * j) 0
      let b := hEnc.getD (2 + 2 * j + 1) 0
      anyLtBool V fun u => anyLtBool V fun v =>
        (digit (n + 1) lbl u == a) && (digit (n + 1) lbl v == b) && meshAdjBool edges u v)

private lemma hasMinorMeshBool_iff {H : Graph} (hS : H.IsSimple) (wLen wCode M_ord : ℕ) :
    hasMinorMeshBool H.encode wLen wCode M_ord = true ↔
      H.HasMinor (surfaceMesh (decodeWord wLen wCode) M_ord) := by
  have hV : H.IsValid := hS.1
  have ⟨hgn, hgm, _, hge⟩ := graph_encode_getD H
  let W := decodeWord wLen wCode
  let G := surfaceMesh W M_ord
  have hbc := (wordInvariants_eq wLen wCode).2.2
  have hedges : meshEdgesList wLen wCode M_ord = G.edges := meshEdgesList_eq wLen wCode M_ord
  have hGn : M_ord * (wordBlockCountBool wLen wCode * M_ord) = G.n := by
    dsimp only [G, surfaceMesh, cylGridWithMatching, cylGrid, W]; rw [hbc]
  have hind_symm : ∀ (lbl x a b : ℕ),
      (digit (H.n + 1) lbl a == x && digit (H.n + 1) lbl b == x && meshAdjBool G.edges a b) = true →
      (digit (H.n + 1) lbl b == x && digit (H.n + 1) lbl a == x && meshAdjBool G.edges b a) = true := by
    intro lbl x a b h
    simp only [Bool.and_eq_true, beq_iff_eq, meshAdjBool_iff] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  simp only [hasMinorMeshBool, hgn, hgm, hedges, hGn, anyLtBool_eq_true, Bool.and_eq_true,
    allLtBool_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨lbl, _, hbr, hedg⟩
    let B (x : Fin H.n) : List ℕ := (List.range G.n).filter fun u => digit (H.n + 1) lbl u == x.1
    have hmemB : ∀ (x : Fin H.n) (u : ℕ), u ∈ B x ↔ u < G.n ∧ digit (H.n + 1) lbl u = x.1 := by
      intro x u; simp [B]
    obtain ⟨mod, hmod, _⟩ := exists_minorModel_of_branches (G := G) hV B
      (fun x u hu => ((hmemB x u).mp hu).1)
      (fun x => by
        obtain ⟨⟨u₀, hu₀, hlu₀⟩, hconn⟩ := hbr x.1 x.2
        refine { nonempty := ⟨⟨u₀, (hmemB x u₀).mpr ⟨hu₀, hlu₀⟩⟩⟩, preconnected := ?_ }
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        obtain ⟨huG, hlu⟩ := (hmemB x u).mp hu
        obtain ⟨hvG, hlv⟩ := (hmemB x v).mp hv
        have hr : (reachList G.n (fun a b => digit (H.n + 1) lbl a == x.1 && digit (H.n + 1) lbl b == x.1 && meshAdjBool G.edges a b) u).getD v false = true := by
          rcases hconn u huG v hvG with hfalse | htrue
          · simp [hlu, hlv] at hfalse
          · exact htrue
        have heqv := (reachList_spec (fun a _ b _ => hind_symm lbl x.1 a b) huG hvG).mp hr
        have hpres : ∀ s t : Fin G.n,
            Relation.EqvGen (fun p q : Fin G.n =>
              (digit (H.n + 1) lbl p.1 == x.1 && digit (H.n + 1) lbl q.1 == x.1 && meshAdjBool G.edges p.1 q.1) = true) s t →
            (s.1 ∈ B x ↔ t.1 ∈ B x) := by
          intro s t hst; induction hst with
          | refl _ => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
          | rel p q hpq =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hpq
            exact ⟨fun _ => (hmemB x q.1).mpr ⟨q.2, hpq.1.2⟩, fun _ => (hmemB x p.1).mpr ⟨p.2, hpq.1.1⟩⟩
        suffices ∀ (a b : Fin G.n),
            Relation.EqvGen (fun p q : Fin G.n =>
              (digit (H.n + 1) lbl p.1 == x.1 && digit (H.n + 1) lbl q.1 == x.1 && meshAdjBool G.edges p.1 q.1) = true) a b →
            ∀ (ha : a.1 ∈ B x) (hb : b.1 ∈ B x),
            (G.adj.induce { w | w ∈ B x }).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ from
          this ⟨u, huG⟩ ⟨v, hvG⟩ heqv hu hv
        intro a b h; induction h with
        | refl _ => intro _ _; exact SimpleGraph.Reachable.refl _
        | symm _ _ _ ih => intro ha hb; exact (ih hb ha).symm
        | trans a' b' c' h1 _ ih1 ih2 =>
          intro ha hc
          have hb_mem : b'.1 ∈ B x := (hpres a' b' h1).mp ha
          exact (ih1 ha hb_mem).trans (ih2 hb_mem hc)
        | rel p q hpq =>
          intro hp hq
          simp only [Bool.and_eq_true, beq_iff_eq, meshAdjBool_iff] at hpq
          exact SimpleGraph.Adj.reachable hpq.2)
      (fun x y hne => by
        rw [Set.disjoint_left]; intro u hu hv
        exact hne (Fin.ext (((hmemB x u).mp hu).2.symm.trans ((hmemB y u).mp hv).2)))
      (fun j => by
        have hv_e := hV _ (List.getElem_mem j.2)
        refine ⟨hv_e.1, hv_e.2, ?_⟩
        obtain ⟨u, huG, v, hvG, ⟨hlu, hlv⟩, hadj⟩ := hedg j.1 j.2
        rw [(hge j).1] at hlu; rw [(hge j).2] at hlv
        exact ⟨u, (hmemB _ u).mpr ⟨huG, hlu⟩, v, (hmemB _ v).mpr ⟨hvG, hlv⟩, (meshAdjBool_iff G u v).mp hadj⟩)
    exact ⟨mod, hmod⟩
  · rintro ⟨mod, hlen_b, hlen_e, hbound, hconn, hdisj, hedg⟩
    classical
    let f : Fin G.n → Fin (H.n + 1) := fun u =>
      if h : ∃ x < H.n, u.1 ∈ mod.branchSet x then ⟨h.choose, by have := h.choose_spec.1; omega⟩
      else ⟨H.n, by omega⟩
    have hf_eq : ∀ (u : Fin G.n) (x : ℕ), x < H.n → ((f u).1 = x ↔ u.1 ∈ mod.branchSet x) := by
      intro u x hx
      dsimp only [f]
      split_ifs with h
      · constructor
        · intro hEq; dsimp only at hEq; rw [← hEq]; exact h.choose_spec.2
        · intro hum
          by_contra hne
          exact Set.disjoint_left.mp (hdisj h.choose h.choose_spec.1 x hx hne) h.choose_spec.2 hum
      · constructor
        · intro hEq; dsimp only at hEq; omega
        · intro hum; exact absurd ⟨x, hx, hum⟩ h
    obtain ⟨lbl, hlbl_lt, hdig⟩ := exists_code_of_fn (b := H.n + 1) (k := G.n) (by omega) f
    refine ⟨lbl, hlbl_lt, ⟨fun x hx => ⟨?_, ?_⟩, fun j hj => ?_⟩⟩
    · obtain ⟨⟨u, hu⟩⟩ := (hconn x hx).nonempty
      have huG := hbound x hx u hu
      exact ⟨u, huG, (hdig ⟨u, huG⟩).trans ((hf_eq ⟨u, huG⟩ x hx).mpr hu)⟩
    · intro u huG v hvG
      by_cases hboth : digit (H.n + 1) lbl u = x ∧ digit (H.n + 1) lbl v = x
      · right
        have hu : u ∈ mod.branchSet x := (hf_eq ⟨u, huG⟩ x hx).mp ((hdig ⟨u, huG⟩).symm.trans hboth.1)
        have hv : v ∈ mod.branchSet x := (hf_eq ⟨v, hvG⟩ x hx).mp ((hdig ⟨v, hvG⟩).symm.trans hboth.2)
        obtain ⟨w⟩ := (hconn x hx).preconnected ⟨u, hu⟩ ⟨v, hv⟩
        rw [reachList_spec (fun a _ b _ => hind_symm lbl x a b) huG hvG]
        suffices ∀ (p q : mod.branchSet x),
            (G.adj.induce (mod.branchSet x)).Walk p q →
            Relation.EqvGen (fun a b : Fin G.n =>
              (digit (H.n + 1) lbl a.1 == x && digit (H.n + 1) lbl b.1 == x && meshAdjBool G.edges a.1 b.1) = true)
              ⟨p.1, hbound x hx p.1 p.2⟩ ⟨q.1, hbound x hx q.1 q.2⟩ from this ⟨u, hu⟩ ⟨v, hv⟩ w
        intro p q walk; induction walk with
        | nil => exact Relation.EqvGen.refl _
        | @cons p' q' _ hpq _ ihw =>
          have hstep : (digit (H.n + 1) lbl p'.1 == x && digit (H.n + 1) lbl q'.1 == x && meshAdjBool G.edges p'.1 q'.1) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, meshAdjBool_iff]
            exact ⟨⟨(hdig ⟨p'.1, hbound x hx p'.1 p'.2⟩).trans ((hf_eq ⟨p'.1, _⟩ x hx).mpr p'.2),
                    (hdig ⟨q'.1, hbound x hx q'.1 q'.2⟩).trans ((hf_eq ⟨q'.1, _⟩ x hx).mpr q'.2)⟩, hpq⟩
          exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep) ihw
      · left
        rw [Bool.and_eq_false_iff]; simp only [beq_eq_false_iff_ne]
        tauto
    · obtain ⟨he_lt, u, hu, v, hv, hjoin⟩ := hedg ⟨j, hj⟩
      have hv_e := hV _ (List.getElem_mem hj)
      have hne_e := hS.2.1 _ (List.getElem_mem hj)
      have huG := hbound _ hv_e.1 u hu
      have hvG := hbound _ hv_e.2 v hv
      have hne_uv : u ≠ v := fun hEq =>
        Set.disjoint_left.mp (hdisj _ hv_e.1 _ hv_e.2 hne_e) hu (hEq ▸ hv)
      refine ⟨u, huG, v, hvG, ⟨?_, ?_⟩, (meshAdjBool_iff G u v).mpr ⟨hne_uv, G.edge ⟨_, he_lt⟩, List.getElem_mem he_lt, hjoin⟩⟩
      · rw [(hge ⟨j, hj⟩).1]; exact (hdig ⟨u, huG⟩).trans ((hf_eq ⟨u, huG⟩ _ hv_e.1).mpr hu)
      · rw [(hge ⟨j, hj⟩).2]; exact (hdig ⟨v, hvG⟩).trans ((hf_eq ⟨v, hvG⟩ _ hv_e.2).mpr hv)

/-! ### `isSimpleEncBool` and `goodOrderBool`, and their `Primrec` proofs -/

private def isSimpleEncBool (hEnc : List ℕ) : Bool :=
  let n := hEnc.getD 0 0
  let m := hEnc.getD 1 0
  (hEnc.length == 2 + 2 * m) &&
  allLtBool m (fun j =>
    let u := hEnc.getD (2 + 2 * j) 0
    let v := hEnc.getD (2 + 2 * j + 1) 0
    decide (u < n) && decide (v < n) && !(u == v)) &&
  allLtBool m (fun i => allLtBool m (fun j =>
    let ui := hEnc.getD (2 + 2 * i) 0
    let vi := hEnc.getD (2 + 2 * i + 1) 0
    let uj := hEnc.getD (2 + 2 * j) 0
    let vj := hEnc.getD (2 + 2 * j + 1) 0
    !(((ui == uj) && (vi == vj)) || ((ui == vj) && (vi == uj))) || (i == j)))

private def decodeGraph (hEnc : List ℕ) : Graph where
  n := hEnc.getD 0 0
  edges := (List.range (hEnc.getD 1 0)).map fun j =>
    (hEnc.getD (2 + 2 * j) 0, hEnc.getD (2 + 2 * j + 1) 0)

private lemma decodeGraph_encode (H : Graph) : decodeGraph H.encode = H := by
  have ⟨hgn, hgm, _, hge⟩ := graph_encode_getD H
  cases H with
  | mk n edges =>
    simp only [decodeGraph, Graph.mk.injEq] at hgn hgm ⊢
    refine ⟨hgn, List.ext_getElem (by simp only [List.length_map, List.length_range]; exact hgm) fun i h1 h2 => ?_⟩
    simp only [List.getElem_map, List.getElem_range]
    have h := hge ⟨i, h2⟩
    exact Prod.ext h.1 h.2

private lemma encode_decodeGraph {hEnc : List ℕ} (hlen : hEnc.length = 2 + 2 * hEnc.getD 1 0) :
    (decodeGraph hEnc).encode = hEnc := by
  have hflat : ∀ k, ((List.range k).map fun j =>
      (hEnc.getD (2 + 2 * j) 0, hEnc.getD (2 + 2 * j + 1) 0)).flatMap (fun p => [p.1, p.2]) =
      (List.range (2 * k)).map fun idx => hEnc.getD (2 + idx) 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatMap_append, ih,
        show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.range_succ, List.range_succ,
        List.map_append, List.map_append]
      simp [List.append_assoc, show 2 + (2 * k + 1) = 2 + 2 * k + 1 by omega]
  have hlen_e : (decodeGraph hEnc).encode.length = hEnc.length := by
    simp only [Graph.encode, encPairs, decodeGraph, List.length_cons, List.length_map, List.length_range, hflat]
    omega
  apply List.ext_getElem hlen_e
  intro i h1 h2
  cases i with
  | zero =>
    simp only [Graph.encode, decodeGraph, List.getElem_cons_zero]
    rw [List.getD_eq_getElem _ _ (by omega)]
  | succ i =>
    cases i with
    | zero =>
      simp only [Graph.encode, encPairs, decodeGraph, List.getElem_cons_succ, List.getElem_cons_zero,
        List.length_map, List.length_range]
      rw [List.getD_eq_getElem _ _ (by omega)]
    | succ i =>
      simp only [Graph.encode, encPairs, decodeGraph, List.getElem_cons_succ, hflat,
        List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by omega)]
      congr 1; omega

private lemma isSimpleEncBool_iff (hEnc : List ℕ) :
    isSimpleEncBool hEnc = true ↔
      hEnc.length = 2 + 2 * hEnc.getD 1 0 ∧ (decodeGraph hEnc).IsSimple := by
  simp only [isSimpleEncBool, Bool.and_eq_true, beq_iff_eq, allLtBool_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.or_eq_true, beq_eq_false_iff_ne]
  constructor
  · rintro ⟨⟨hlen, hval_ne⟩, hnd_bool⟩
    refine ⟨hlen, ⟨?_, ?_, ?_⟩⟩
    · intro e he
      simp only [decodeGraph, List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact ⟨(hval_ne j hj).1.1, (hval_ne j hj).1.2⟩
    · intro e he
      simp only [decodeGraph, List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact (hval_ne j hj).2
    · rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hEq
      have hi' : i < hEnc.getD 1 0 := by simp [decodeGraph] at hi; exact hi
      have hj' : j < hEnc.getD 1 0 := by simp [decodeGraph] at hj; exact hj
      simp only [decodeGraph, List.getElem_map, List.getElem_range] at hEq
      have hsym := Sym2.eq_iff.mp hEq
      rcases hnd_bool i hi' j hj' with hfalse | heq
      · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hfalse
        rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hfalse.1 with h | h <;> exact absurd (by assumption) h
        · rcases hfalse.2 with h | h <;> exact absurd (by assumption) h
      · exact Fin.ext heq
  · rintro ⟨hlen, hval, hne, hnd⟩
    refine ⟨⟨hlen, fun j hj => ?_⟩, fun i hi j hj => ?_⟩
    · have hmem : (hEnc.getD (2 + 2 * j) 0, hEnc.getD (2 + 2 * j + 1) 0) ∈ (decodeGraph hEnc).edges :=
        List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      exact ⟨⟨(hval _ hmem).1, (hval _ hmem).2⟩, hne _ hmem⟩
    · by_cases hsym : (hEnc.getD (2 + 2 * i) 0 = hEnc.getD (2 + 2 * j) 0 ∧
          hEnc.getD (2 + 2 * i + 1) 0 = hEnc.getD (2 + 2 * j + 1) 0) ∨
         (hEnc.getD (2 + 2 * i) 0 = hEnc.getD (2 + 2 * j + 1) 0 ∧
          hEnc.getD (2 + 2 * i + 1) 0 = hEnc.getD (2 + 2 * j) 0)
      · right
        have hEq : s(hEnc.getD (2 + 2 * i) 0, hEnc.getD (2 + 2 * i + 1) 0) =
            s(hEnc.getD (2 + 2 * j) 0, hEnc.getD (2 + 2 * j + 1) 0) := Sym2.eq_iff.mpr hsym
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hfin := hinj (a₁ := ⟨i, by simp [decodeGraph]; exact hi⟩)
          (a₂ := ⟨j, by simp [decodeGraph]; exact hj⟩) (by simpa [decodeGraph] using hEq)
        exact congrArg Fin.val hfin
      · left
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        push Not at hsym
        exact ⟨(by
            by_cases h : hEnc.getD (2 + 2 * i) 0 = hEnc.getD (2 + 2 * j) 0
            · exact Or.inr (hsym.1 h)
            · exact Or.inl h),
          (by
            by_cases h : hEnc.getD (2 + 2 * i) 0 = hEnc.getD (2 + 2 * j + 1) 0
            · exact Or.inr (hsym.2 h)
            · exact Or.inl h)⟩

private def goodOrderBool (hEnc : List ℕ) (M_ord : ℕ) : Bool :=
  if !(isSimpleEncBool hEnc && !embedsInWordBool hEnc 0 true) then
    decide (4 ≤ M_ord)
  else
    let n := hEnc.getD 0 0
    let alpha := n * (n - 1) / 2
    decide (4 ≤ M_ord) &&
    allLtBool (alpha + 1) fun wLen =>
      allLtBool (2 ^ wLen) fun wCode =>
        !embedsInWordBool hEnc (wordGenusBool wLen wCode) (wordOriBool wLen wCode) ||
        hasMinorMeshBool hEnc wLen wCode M_ord

/-! ### `Primrec` proofs for `embedsInWordBool`, `hasMinorMeshBool`, `isSimpleEncBool`, `goodOrderBool` -/

private lemma primrec_isClosedMapBool :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => isClosedMapBool p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hF : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht0 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht1 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have ht2 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) := Primrec.snd
  have h1 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => decide (0 < p.1.1.1)) :=
    primrec_blt_nat.comp (Primrec.const 0) hF
  have hloc : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      allLtBool p.1.1.1 fun x =>
        (mapT0 p.1.1.1 p.1.1.2 (mapT0 p.1.1.1 p.1.1.2 x) == x) &&
        (mapT1 p.1.1.1 p.1.2 (mapT1 p.1.1.1 p.1.2 x) == x) &&
        (mapT2 p.1.1.1 p.2 (mapT2 p.1.1.1 p.2 x) == x) &&
        !(mapT0 p.1.1.1 p.1.1.2 x == x) &&
        !(mapT1 p.1.1.1 p.1.2 x == x) &&
        !(mapT2 p.1.1.1 p.2 x == x) &&
        (mapT0 p.1.1.1 p.1.1.2 (mapT2 p.1.1.1 p.2 x) == mapT2 p.1.1.1 p.2 (mapT0 p.1.1.1 p.1.1.2 x)) &&
        !(mapT0 p.1.1.1 p.1.1.2 x == mapT2 p.1.1.1 p.2 x)) := by
    refine primrec_allLtBool hF ?_
    have hF' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1) := hF.comp Primrec.fst
    have ht0' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2) := ht0.comp Primrec.fst
    have ht1' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2) := ht1.comp Primrec.fst
    have ht2' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.1.2) := ht2.comp Primrec.fst
    have hx : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => q.2) := Primrec.snd
    have d0 := primrec_digit hF' ht0' hx
    have d1 := primrec_digit hF' ht1' hx
    have d2 := primrec_digit hF' ht2' hx
    exact primrec_and.comp
      (primrec_and.comp
        (primrec_and.comp
          (primrec_and.comp
            (primrec_and.comp
              (primrec_and.comp
                (primrec_and.comp
                  (primrec_beq_nat.comp (primrec_digit hF' ht0' d0) hx)
                  (primrec_beq_nat.comp (primrec_digit hF' ht1' d1) hx))
                (primrec_beq_nat.comp (primrec_digit hF' ht2' d2) hx))
              (primrec_not.comp (primrec_beq_nat.comp d0 hx)))
            (primrec_not.comp (primrec_beq_nat.comp d1 hx)))
          (primrec_not.comp (primrec_beq_nat.comp d2 hx)))
        (primrec_beq_nat.comp (primrec_digit hF' ht0' d2) (primrec_digit hF' ht2' d0)))
      (primrec_not.comp (primrec_beq_nat.comp d0 d2))
  have hstepAdj : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ =>
      mapStepAdj q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2) := by
    have hF' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ => q.1.1.1.1) := hF.comp Primrec.fst
    have ht0' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ => q.1.1.1.2) := ht0.comp Primrec.fst
    have ht1' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ => q.1.1.2) := ht1.comp Primrec.fst
    have ht2' : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ => q.1.2) := ht2.comp Primrec.fst
    have ha : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
    have hb : Primrec (fun q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
    exact primrec_or.comp
      (primrec_or.comp
        (primrec_or.comp
          (primrec_or.comp
            (primrec_or.comp
              (primrec_beq_nat.comp hb (primrec_digit hF' ht0' ha))
              (primrec_beq_nat.comp hb (primrec_digit hF' ht1' ha)))
            (primrec_beq_nat.comp hb (primrec_digit hF' ht2' ha)))
          (primrec_beq_nat.comp ha (primrec_digit hF' ht0' hb)))
        (primrec_beq_nat.comp ha (primrec_digit hF' ht1' hb)))
      (primrec_beq_nat.comp ha (primrec_digit hF' ht2' hb))
  have hreach := primrec_reachList (adj := fun p a b => mapStepAdj p.1.1.1 p.1.1.2 p.1.2 p.2 a b)
    hF (Primrec.const 0) hstepAdj
  have hconn : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ =>
      allLtBool p.1.1.1 fun x => (reachList p.1.1.1 (mapStepAdj p.1.1.1 p.1.1.2 p.1.2 p.2) 0).getD x false) :=
    primrec_allLtBool hF ((Primrec.list_getD false).comp (hreach.comp Primrec.fst) Primrec.snd)
  exact primrec_and.comp (primrec_and.comp h1 hloc) hconn

private lemma primrec_mapVAdj {α : Type*} [Primcodable α] {F t1 t2 : α → ℕ}
    (hF : Primrec F) (ht1 : Primrec t1) (ht2 : Primrec t2) :
    Primrec (fun q : α × ℕ × ℕ => mapVAdj (F q.1) (t1 q.1) (t2 q.1) q.2.1 q.2.2) := by
  have hF' : Primrec (fun q : α × ℕ × ℕ => F q.1) := hF.comp Primrec.fst
  have ht1' : Primrec (fun q : α × ℕ × ℕ => t1 q.1) := ht1.comp Primrec.fst
  have ht2' : Primrec (fun q : α × ℕ × ℕ => t2 q.1) := ht2.comp Primrec.fst
  have ha : Primrec (fun q : α × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : α × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  exact primrec_or.comp
    (primrec_or.comp
      (primrec_or.comp
        (primrec_beq_nat.comp hb (primrec_digit hF' ht1' ha))
        (primrec_beq_nat.comp hb (primrec_digit hF' ht2' ha)))
      (primrec_beq_nat.comp ha (primrec_digit hF' ht1' hb)))
    (primrec_beq_nat.comp ha (primrec_digit hF' ht2' hb))

private lemma primrec_mapEAdj {α : Type*} [Primcodable α] {F t0 t2 : α → ℕ}
    (hF : Primrec F) (ht0 : Primrec t0) (ht2 : Primrec t2) :
    Primrec (fun q : α × ℕ × ℕ => mapEAdj (F q.1) (t0 q.1) (t2 q.1) q.2.1 q.2.2) := by
  have hF' : Primrec (fun q : α × ℕ × ℕ => F q.1) := hF.comp Primrec.fst
  have ht0' : Primrec (fun q : α × ℕ × ℕ => t0 q.1) := ht0.comp Primrec.fst
  have ht2' : Primrec (fun q : α × ℕ × ℕ => t2 q.1) := ht2.comp Primrec.fst
  have ha : Primrec (fun q : α × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : α × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  exact primrec_or.comp
    (primrec_or.comp
      (primrec_or.comp
        (primrec_beq_nat.comp hb (primrec_digit hF' ht0' ha))
        (primrec_beq_nat.comp hb (primrec_digit hF' ht2' ha)))
      (primrec_beq_nat.comp ha (primrec_digit hF' ht0' hb)))
    (primrec_beq_nat.comp ha (primrec_digit hF' ht2' hb))

private lemma primrec_mapFAdj {α : Type*} [Primcodable α] {F t0 t1 : α → ℕ}
    (hF : Primrec F) (ht0 : Primrec t0) (ht1 : Primrec t1) :
    Primrec (fun q : α × ℕ × ℕ => mapFAdj (F q.1) (t0 q.1) (t1 q.1) q.2.1 q.2.2) := by
  have hF' : Primrec (fun q : α × ℕ × ℕ => F q.1) := hF.comp Primrec.fst
  have ht0' : Primrec (fun q : α × ℕ × ℕ => t0 q.1) := ht0.comp Primrec.fst
  have ht1' : Primrec (fun q : α × ℕ × ℕ => t1 q.1) := ht1.comp Primrec.fst
  have ha : Primrec (fun q : α × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun q : α × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  exact primrec_or.comp
    (primrec_or.comp
      (primrec_or.comp
        (primrec_beq_nat.comp hb (primrec_digit hF' ht0' ha))
        (primrec_beq_nat.comp hb (primrec_digit hF' ht1' ha)))
      (primrec_beq_nat.comp ha (primrec_digit hF' ht0' hb)))
    (primrec_beq_nat.comp ha (primrec_digit hF' ht1' hb))

private lemma primrec_isOrientableMapBool :
    Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => isOrientableMapBool p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hF : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have ht0 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht1 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have ht2 : Primrec (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) := Primrec.snd
  refine primrec_anyLtBool (primrec_pow.comp (Primrec.const 2) hF) ?_
  refine primrec_allLtBool (hF.comp Primrec.fst) ?_
  have hF' : Primrec (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.1) := hF.comp (Primrec.fst.comp Primrec.fst)
  have ht0' : Primrec (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2) := ht0.comp (Primrec.fst.comp Primrec.fst)
  have ht1' : Primrec (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2) := ht1.comp (Primrec.fst.comp Primrec.fst)
  have ht2' : Primrec (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.1.2) := ht2.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.1.2) := Primrec.snd.comp Primrec.fst
  have hx : Primrec (fun r : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => r.2) := Primrec.snd
  have cx := primrec_digit (Primrec.const 2) hc hx
  exact primrec_and.comp
    (primrec_and.comp
      (primrec_not.comp (primrec_beq_nat.comp (primrec_digit (Primrec.const 2) hc (primrec_digit hF' ht0' hx)) cx))
      (primrec_not.comp (primrec_beq_nat.comp (primrec_digit (Primrec.const 2) hc (primrec_digit hF' ht1' hx)) cx)))
    (primrec_not.comp (primrec_beq_nat.comp (primrec_digit (Primrec.const 2) hc (primrec_digit hF' ht2' hx)) cx))

private lemma primrec_mapVReach :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => reachList p.1.1 (mapVAdj p.1.1 p.1.2 p.2.1) p.2.2) := by
  have hF : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht1 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have ht2 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hadj : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ => mapVAdj q.1.1.1 q.1.1.2 q.1.2.1 q.2.1 q.2.2) :=
    (primrec_mapVAdj hF ht1 ht2).of_eq fun _ => rfl
  exact (primrec_reachList (adj := fun p => mapVAdj p.1.1 p.1.2 p.2.1) hF hx (hadj.of_eq fun _ => rfl)).of_eq fun _ => rfl

private lemma primrec_mapEReach :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => reachList p.1.1 (mapEAdj p.1.1 p.1.2 p.2.1) p.2.2) := by
  have hF : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht0 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have ht2 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hadj : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ => mapEAdj q.1.1.1 q.1.1.2 q.1.2.1 q.2.1 q.2.2) :=
    (primrec_mapEAdj hF ht0 ht2).of_eq fun _ => rfl
  exact (primrec_reachList (adj := fun p => mapEAdj p.1.1 p.1.2 p.2.1) hF hx (hadj.of_eq fun _ => rfl)).of_eq fun _ => rfl

private lemma primrec_mapFReach :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => reachList p.1.1 (mapFAdj p.1.1 p.1.2 p.2.1) p.2.2) := by
  have hF : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have ht0 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have ht1 : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hadj : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ × ℕ => mapFAdj q.1.1.1 q.1.1.2 q.1.2.1 q.2.1 q.2.2) :=
    (primrec_mapFAdj hF ht0 ht1).of_eq fun _ => rfl
  exact (primrec_reachList (adj := fun p => mapFAdj p.1.1 p.1.2 p.2.1) hF hx (hadj.of_eq fun _ => rfl)).of_eq fun _ => rfl

private lemma primrec_mapVCount :
    Primrec (fun p : (ℕ × ℕ) × ℕ => numClassesBool p.1.1 (mapVAdj p.1.1 p.1.2 p.2)) := by
  have hF : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ => reachList q.1.1.1 (mapVAdj q.1.1.1 q.1.1.2 q.1.2) q.2) :=
    (primrec_mapVReach.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq fun _ => rfl
  exact primrec_numClassesBool_of_reach (n := fun p : (ℕ × ℕ) × ℕ => p.1.1) (adj := fun p => mapVAdj p.1.1 p.1.2 p.2) hF hr

private lemma primrec_mapECount :
    Primrec (fun p : (ℕ × ℕ) × ℕ => numClassesBool p.1.1 (mapEAdj p.1.1 p.1.2 p.2)) := by
  have hF : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ => reachList q.1.1.1 (mapEAdj q.1.1.1 q.1.1.2 q.1.2) q.2) :=
    (primrec_mapEReach.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq fun _ => rfl
  exact primrec_numClassesBool_of_reach (n := fun p : (ℕ × ℕ) × ℕ => p.1.1) (adj := fun p => mapEAdj p.1.1 p.1.2 p.2) hF hr

private lemma primrec_mapFCount :
    Primrec (fun p : (ℕ × ℕ) × ℕ => numClassesBool p.1.1 (mapFAdj p.1.1 p.1.2 p.2)) := by
  have hF : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ => reachList q.1.1.1 (mapFAdj q.1.1.1 q.1.1.2 q.1.2) q.2) :=
    (primrec_mapFReach.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq fun _ => rfl
  exact primrec_numClassesBool_of_reach (n := fun p : (ℕ × ℕ) × ℕ => p.1.1) (adj := fun p => mapFAdj p.1.1 p.1.2 p.2) hF hr

private lemma primrec_mapEulerGenusMatchBool :
    Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => mapEulerGenusMatchBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  have hF : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ht0 : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ht1 : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have ht2 : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hg : Primrec (fun p : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => p.2) := Primrec.snd
  have hV := primrec_mapVCount.comp (Primrec.pair (Primrec.pair hF ht1) ht2)
  have hE := primrec_mapECount.comp (Primrec.pair (Primrec.pair hF ht0) ht2)
  have hFc := primrec_mapFCount.comp (Primrec.pair (Primrec.pair hF ht0) ht1)
  exact (primrec_beq_nat.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hV hFc) hg)
    (Primrec.nat_add.comp hE (Primrec.const 2))).of_eq fun _ => rfl

private lemma primrec_embedsInMap_vInj :
    Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      allLtBool q.1.1.1 fun u => allLtBool q.1.1.1 fun v =>
        !(reachList q.1.1.2 (mapVAdj q.1.1.2 q.1.2.1 q.1.2.2)
          (digit q.1.1.2 q.2 u)).getD (digit q.1.1.2 q.2 v) false || (u == v)) := by
  have qn : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qF : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qt1 : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have qt2 : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have qphi : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2) := Primrec.snd
  refine (primrec_allLtBool qn (primrec_allLtBool (qn.comp Primrec.fst) ?_)).of_eq fun _ => rfl
  have rF : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2) := qF.comp (Primrec.fst.comp Primrec.fst)
  have rt1 : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.2.1) := qt1.comp (Primrec.fst.comp Primrec.fst)
  have rt2 : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.2.2) := qt2.comp (Primrec.fst.comp Primrec.fst)
  have rphi : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.2) := qphi.comp (Primrec.fst.comp Primrec.fst)
  have ru : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.2) := Primrec.snd.comp Primrec.fst
  have rv : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.2) := Primrec.snd
  have hrl := primrec_mapVReach.comp (Primrec.pair (Primrec.pair rF rt1) (Primrec.pair rt2 (primrec_digit rF rphi ru)))
  exact (primrec_or.comp
    (primrec_not.comp ((Primrec.list_getD false).comp hrl (primrec_digit rF rphi rv)))
    (primrec_beq_nat.comp ru rv)).of_eq fun _ => rfl

private lemma primrec_embedsInMap_eInj :
    Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      allLtBool q.1.1.1 fun i => allLtBool q.1.1.1 fun j =>
        !(reachList q.1.1.2 (mapEAdj q.1.1.2 q.1.2.1 q.1.2.2)
          (digit q.1.1.2 q.2 i)).getD (digit q.1.1.2 q.2 j) false || (i == j)) := by
  have qm : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qF : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qt0 : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have qt2 : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have qpsi : Primrec (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => q.2) := Primrec.snd
  refine (primrec_allLtBool qm (primrec_allLtBool (qm.comp Primrec.fst) ?_)).of_eq fun _ => rfl
  have rF : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.1.2) := qF.comp (Primrec.fst.comp Primrec.fst)
  have rt0 : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.2.1) := qt0.comp (Primrec.fst.comp Primrec.fst)
  have rt2 : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.1.2.2) := qt2.comp (Primrec.fst.comp Primrec.fst)
  have rpsi : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.1.2) := qpsi.comp (Primrec.fst.comp Primrec.fst)
  have ri : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.1.2) := Primrec.snd.comp Primrec.fst
  have rj : Primrec (fun r : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => r.2) := Primrec.snd
  have hrl := primrec_mapEReach.comp (Primrec.pair (Primrec.pair rF rt0) (Primrec.pair rt2 (primrec_digit rF rpsi ri)))
  exact (primrec_or.comp
    (primrec_not.comp ((Primrec.list_getD false).comp hrl (primrec_digit rF rpsi rj)))
    (primrec_beq_nat.comp ri rj)).of_eq fun _ => rfl

private lemma primrec_embedsInMap_ends :
    Primrec (fun q : ((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
      allLtBool (q.1.1.1.getD 1 0) fun j =>
        let u := q.1.1.1.getD (2 + 2 * j) 0
        let v := q.1.1.1.getD (2 + 2 * j + 1) 0
        (reachList q.1.1.2.1 (mapVAdj q.1.1.2.1 q.1.2.1 q.1.2.2)
          (digit q.1.1.2.1 q.2.2 j)).getD (digit q.1.1.2.1 q.2.1 u) false &&
        (reachList q.1.1.2.1 (mapVAdj q.1.1.2.1 q.1.2.1 q.1.2.2)
          (mapT0 q.1.1.2.1 q.1.1.2.2 (digit q.1.1.2.1 q.2.2 j))).getD (digit q.1.1.2.1 q.2.1 v) false) := by
  have qE : Primrec (fun q : ((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qm : Primrec (fun q : ((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1.getD 1 0) :=
    (Primrec.list_getD 0).comp qE (Primrec.const 1)
  refine (primrec_allLtBool qm ?_).of_eq fun _ => rfl
  have rE : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.1.1) := qE.comp Primrec.fst
  have rF : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have rt0 : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have rt1 : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have rt2 : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have rphi : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have rpsi : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have rj : Primrec (fun r : (((List ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => r.2) := Primrec.snd
  have h2j := Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) rj)
  have ru := (Primrec.list_getD 0).comp rE h2j
  have rv := (Primrec.list_getD 0).comp rE (Primrec.nat_add.comp h2j (Primrec.const 1))
  have hrl1 := primrec_mapVReach.comp (Primrec.pair (Primrec.pair rF rt1) (Primrec.pair rt2 (primrec_digit rF rpsi rj)))
  have hrl2 := primrec_mapVReach.comp
    (Primrec.pair (Primrec.pair rF rt1) (Primrec.pair rt2 (primrec_digit rF rt0 (primrec_digit rF rpsi rj))))
  exact (primrec_and.comp
    ((Primrec.list_getD false).comp hrl1 (primrec_digit rF rphi ru))
    ((Primrec.list_getD false).comp hrl2 (primrec_digit rF rphi rv))).of_eq fun _ => rfl

private lemma primrec_embedsInMapBool :
    Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => embedsInMapBool p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2) := by
  have hE : Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => p.1) := Primrec.fst
  have hF : Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => p.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have ht0 : Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => p.2.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have ht1 : Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => p.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ht2 : Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hn : Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => p.1.getD 0 0) :=
    (Primrec.list_getD 0).comp hE (Primrec.const 0)
  have hm : Primrec (fun p : List ℕ × (((ℕ × ℕ) × ℕ) × ℕ) => p.1.getD 1 0) :=
    (Primrec.list_getD 0).comp hE (Primrec.const 1)
  refine (primrec_anyLtBool (primrec_pow.comp hF hn) ?_).of_eq fun _ => rfl
  refine (primrec_anyLtBool (primrec_pow.comp (hF.comp Primrec.fst) (hm.comp Primrec.fst)) ?_).of_eq fun _ => rfl
  have qE : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.1.1) :=
    hE.comp (Primrec.fst.comp Primrec.fst)
  have qF : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.1.2.1.1.1) :=
    hF.comp (Primrec.fst.comp Primrec.fst)
  have qt0 : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.1.2.1.1.2) :=
    ht0.comp (Primrec.fst.comp Primrec.fst)
  have qt1 : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.1.2.1.2) :=
    ht1.comp (Primrec.fst.comp Primrec.fst)
  have qt2 : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.1.2.2) :=
    ht2.comp (Primrec.fst.comp Primrec.fst)
  have qn : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.1.1.getD 0 0) :=
    hn.comp (Primrec.fst.comp Primrec.fst)
  have qm : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.1.1.getD 1 0) :=
    hm.comp (Primrec.fst.comp Primrec.fst)
  have qphi : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have qpsi : Primrec (fun q : ((List ℕ × (((ℕ × ℕ) × ℕ) × ℕ)) × ℕ) × ℕ => q.2) := Primrec.snd
  have h1 := primrec_embedsInMap_vInj.comp (Primrec.pair (Primrec.pair (Primrec.pair qn qF) (Primrec.pair qt1 qt2)) qphi)
  have h2 := primrec_embedsInMap_eInj.comp (Primrec.pair (Primrec.pair (Primrec.pair qm qF) (Primrec.pair qt0 qt2)) qpsi)
  have h3 := primrec_embedsInMap_ends.comp
    (Primrec.pair (Primrec.pair (Primrec.pair qE (Primrec.pair qF qt0)) (Primrec.pair qt1 qt2)) (Primrec.pair qphi qpsi))
  exact (primrec_and.comp (primrec_and.comp h1 h2) h3).of_eq fun _ => rfl

private lemma primrec_embedsInWordBool :
    Primrec (fun p : (List ℕ × ℕ) × Bool => embedsInWordBool p.1.1 p.1.2 p.2) := by
  have hE : Primrec (fun p : (List ℕ × ℕ) × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have hg : Primrec (fun p : (List ℕ × ℕ) × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
  have hori : Primrec (fun p : (List ℕ × ℕ) × Bool => p.2) := Primrec.snd
  have hB : Primrec (fun p : (List ℕ × ℕ) × Bool =>
      4 * (p.1.1.getD 0 0 + p.1.1.getD 1 0 + p.1.2 + 1) + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp ((Primrec.list_getD 0).comp hE (Primrec.const 0))
              ((Primrec.list_getD 0).comp hE (Primrec.const 1))) hg)
          (Primrec.const 1)))
      (Primrec.const 1)
  refine (primrec_anyLtBool hB ?_).of_eq fun _ => rfl
  have hF0 : Primrec (fun q : ((List ℕ × ℕ) × Bool) × ℕ => q.2) := Primrec.snd
  refine (primrec_and.comp (primrec_blt_nat.comp (Primrec.const 0) hF0) ?_).of_eq fun _ => rfl
  refine (primrec_anyLtBool (primrec_pow.comp hF0 hF0) ?_).of_eq fun _ => rfl
  have hF1 : Primrec (fun q : (((List ℕ × ℕ) × Bool) × ℕ) × ℕ => q.1.2) := hF0.comp Primrec.fst
  refine (primrec_anyLtBool (primrec_pow.comp hF1 hF1) ?_).of_eq fun _ => rfl
  have hF2 : Primrec (fun q : ((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ => q.1.1.2) := hF1.comp Primrec.fst
  refine (primrec_anyLtBool (primrec_pow.comp hF2 hF2) ?_).of_eq fun _ => rfl
  have sF : Primrec (fun s : (((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2) := hF2.comp Primrec.fst
  have st0 : Primrec (fun s : (((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have st1 : Primrec (fun s : (((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
  have st2 : Primrec (fun s : (((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
  have sE : Primrec (fun s : (((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.1.1) :=
    hE.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have sg : Primrec (fun s : (((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.1.2) :=
    hg.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have sori : Primrec (fun s : (((((List ℕ × ℕ) × Bool) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.2) :=
    hori.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have smap := Primrec.pair (Primrec.pair (Primrec.pair sF st0) st1) st2
  exact (primrec_and.comp
    (primrec_and.comp
      (primrec_and.comp
        (primrec_isClosedMapBool.comp smap)
        (primrec_mapEulerGenusMatchBool.comp (Primrec.pair smap sg)))
      (primrec_beq_bool.comp (primrec_isOrientableMapBool.comp smap) sori))
    (primrec_embedsInMapBool.comp (Primrec.pair sE smap))).of_eq fun _ => rfl

private lemma primrec_wordGenusBool : Primrec₂ wordGenusBool := by
  have hwLen : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hwCode : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hstep : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ =>
      q.2.1 + if digit 2 q.1.2 q.2.2 == 1 then 2 else 1) :=
    (Primrec.nat_add.comp hacc
      (primrec_if_bool (primrec_beq_nat.comp (primrec_digit (Primrec.const 2) hwCode hi) (Primrec.const 1))
        (Primrec.const 2) (Primrec.const 1))).of_eq fun _ => rfl
  exact (Primrec.list_foldl (Primrec.list_range.comp hwLen) (Primrec.const 0) (Primrec.to₂ hstep)).of_eq fun _ => rfl

private lemma primrec_wordOriBool : Primrec₂ wordOriBool := by
  refine (primrec_allLtBool (Primrec.fst : Primrec (fun p : ℕ × ℕ => p.1)) ?_).of_eq fun _ => rfl
  have hwCode : Primrec (fun q : (ℕ × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun q : (ℕ × ℕ) × ℕ => q.2) := Primrec.snd
  exact (primrec_beq_nat.comp (primrec_digit (Primrec.const 2) hwCode hi) (Primrec.const 1)).of_eq fun _ => rfl

private lemma primrec_wordBlockCountBool : Primrec₂ wordBlockCountBool := by
  have hwLen : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hwCode : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hstep : Primrec (fun q : (ℕ × ℕ) × ℕ × ℕ =>
      q.2.1 + if digit 2 q.1.2 q.2.2 == 1 then 4 else 2) :=
    (Primrec.nat_add.comp hacc
      (primrec_if_bool (primrec_beq_nat.comp (primrec_digit (Primrec.const 2) hwCode hi) (Primrec.const 1))
        (Primrec.const 4) (Primrec.const 2))).of_eq fun _ => rfl
  exact (Primrec.list_foldl (Primrec.list_range.comp hwLen) (Primrec.const 0) (Primrec.to₂ hstep)).of_eq fun _ => rfl

private lemma primrec_meshPairsBool :
    Primrec (fun p : (ℕ × ℕ) × ℕ => meshPairsBool p.1.1 p.1.2 p.2) := by
  have hwLen : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hwCode : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hM : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
  have qCode : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ => q.1.1.2) := hwCode.comp Primrec.fst
  have qM : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ => q.1.2) := hM.comp Primrec.fst
  have qoff : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ => q.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have qacc : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ => q.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have qi : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ => q.2.2) := Primrec.snd.comp Primrec.snd
  have hcond : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ => digit 2 q.1.1.2 q.2.2 == 1) :=
    (primrec_beq_nat.comp (primrec_digit (Primrec.const 2) qCode qi) (Primrec.const 1)).of_eq fun _ => rfl
  have hH1body : Primrec (fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
      (r.1.2.1.1 + r.2, r.1.2.1.1 + 3 * r.1.1.2 - 1 - r.2)) :=
    (Primrec.pair (Primrec.nat_add.comp (qoff.comp Primrec.fst) Primrec.snd)
      (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (qoff.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 3) (qM.comp Primrec.fst)))
          (Primrec.const 1))
        Primrec.snd)).of_eq fun _ => rfl
  have hH1 : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range q.1.2).map fun j => (q.2.1.1 + j, q.2.1.1 + 3 * q.1.2 - 1 - j)) :=
    (Primrec.list_map (Primrec.list_range.comp qM) (Primrec.to₂ hH1body)).of_eq fun _ => rfl
  have hH2body : Primrec (fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
      (r.1.2.1.1 + r.1.1.2 + r.2, r.1.2.1.1 + 4 * r.1.1.2 - 1 - r.2)) :=
    (Primrec.pair
      (Primrec.nat_add.comp (Primrec.nat_add.comp (qoff.comp Primrec.fst) (qM.comp Primrec.fst)) Primrec.snd)
      (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp
          (Primrec.nat_add.comp (qoff.comp Primrec.fst) (Primrec.nat_mul.comp (Primrec.const 4) (qM.comp Primrec.fst)))
          (Primrec.const 1))
        Primrec.snd)).of_eq fun _ => rfl
  have hH2 : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range q.1.2).map fun j => (q.2.1.1 + q.1.2 + j, q.2.1.1 + 4 * q.1.2 - 1 - j)) :=
    (Primrec.list_map (Primrec.list_range.comp qM) (Primrec.to₂ hH2body)).of_eq fun _ => rfl
  have hC1body : Primrec (fun r : (((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
      (r.1.2.1.1 + r.2, r.1.2.1.1 + r.1.1.2 + r.2)) :=
    (Primrec.pair (Primrec.nat_add.comp (qoff.comp Primrec.fst) Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (qoff.comp Primrec.fst) (qM.comp Primrec.fst)) Primrec.snd)).of_eq
      fun _ => rfl
  have hC1 : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range q.1.2).map fun j => (q.2.1.1 + j, q.2.1.1 + q.1.2 + j)) :=
    (Primrec.list_map (Primrec.list_range.comp qM) (Primrec.to₂ hC1body)).of_eq fun _ => rfl
  have hstep : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × List (ℕ × ℕ)) × ℕ =>
      if digit 2 q.1.1.2 q.2.2 == 1 then
        (q.2.1.1 + 4 * q.1.2,
          q.2.1.2 ++ ((List.range q.1.2).map fun j => (q.2.1.1 + j, q.2.1.1 + 3 * q.1.2 - 1 - j)) ++
                     ((List.range q.1.2).map fun j => (q.2.1.1 + q.1.2 + j, q.2.1.1 + 4 * q.1.2 - 1 - j)))
      else
        (q.2.1.1 + 2 * q.1.2,
          q.2.1.2 ++ ((List.range q.1.2).map fun j => (q.2.1.1 + j, q.2.1.1 + q.1.2 + j)))) :=
    (primrec_if_bool hcond
      (Primrec.pair (Primrec.nat_add.comp qoff (Primrec.nat_mul.comp (Primrec.const 4) qM))
        (Primrec.list_append.comp (Primrec.list_append.comp qacc hH1) hH2))
      (Primrec.pair (Primrec.nat_add.comp qoff (Primrec.nat_mul.comp (Primrec.const 2) qM))
        (Primrec.list_append.comp qacc hC1))).of_eq fun _ => rfl
  exact (Primrec.snd.comp
    (Primrec.list_foldl (Primrec.list_range.comp hwLen) (Primrec.const (0, [])) (Primrec.to₂ hstep))).of_eq
    fun _ => rfl

private lemma primrec_meshEdgesList :
    Primrec (fun p : (ℕ × ℕ) × ℕ => meshEdgesList p.1.1 p.1.2 p.2) := by
  have hwLen : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hwCode : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hM : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
  have hK : Primrec (fun p : (ℕ × ℕ) × ℕ => wordBlockCountBool p.1.1 p.1.2 * p.2) :=
    Primrec.nat_mul.comp (primrec_wordBlockCountBool.comp hwLen hwCode) hM
  have hhoriz : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      (List.range p.2).flatMap fun r =>
        (List.range (wordBlockCountBool p.1.1 p.1.2 * p.2)).map fun c =>
          (r * (wordBlockCountBool p.1.1 p.1.2 * p.2) + c,
           r * (wordBlockCountBool p.1.1 p.1.2 * p.2) + (c + 1) % (wordBlockCountBool p.1.1 p.1.2 * p.2))) := by
    refine (Primrec.list_flatMap (Primrec.list_range.comp hM) ?_).of_eq fun _ => rfl
    refine (Primrec.list_map (Primrec.list_range.comp (hK.comp Primrec.fst)) ?_).of_eq fun _ => rfl
    have rK : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => wordBlockCountBool s.1.1.1.1 s.1.1.1.2 * s.1.1.2) :=
      hK.comp (Primrec.fst.comp Primrec.fst)
    have rr : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have rc : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
    have rbase := Primrec.nat_mul.comp rr rK
    exact (Primrec.pair (Primrec.nat_add.comp rbase rc)
      (Primrec.nat_add.comp rbase (Primrec.nat_mod.comp (Primrec.nat_add.comp rc (Primrec.const 1)) rK))).of_eq fun _ => rfl
  have hvert : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      (List.range (p.2 - 1)).flatMap fun r =>
        (List.range (wordBlockCountBool p.1.1 p.1.2 * p.2)).map fun c =>
          (r * (wordBlockCountBool p.1.1 p.1.2 * p.2) + c,
           (r + 1) * (wordBlockCountBool p.1.1 p.1.2 * p.2) + c)) := by
    refine (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_sub.comp hM (Primrec.const 1))) ?_).of_eq fun _ => rfl
    refine (Primrec.list_map (Primrec.list_range.comp (hK.comp Primrec.fst)) ?_).of_eq fun _ => rfl
    have rK : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => wordBlockCountBool s.1.1.1.1 s.1.1.1.2 * s.1.1.2) :=
      hK.comp (Primrec.fst.comp Primrec.fst)
    have rr : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have rc : Primrec (fun s : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
    exact (Primrec.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp rr rK) rc)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp rr (Primrec.const 1)) rK) rc)).of_eq fun _ => rfl
  have hpairs' : Primrec (fun p : (ℕ × ℕ) × ℕ => (meshPairsBool p.1.1 p.1.2 p.2).map fun pr => (pr.1, pr.2)) :=
    primrec_meshPairsBool.of_eq fun p => by simp
  exact (Primrec.list_append.comp (Primrec.list_append.comp hhoriz hvert) hpairs').of_eq fun _ => rfl

private lemma primrec_meshAdjBool :
    Primrec (fun p : List (ℕ × ℕ) × ℕ × ℕ => meshAdjBool p.1 p.2.1 p.2.2) := by
  have hes : Primrec (fun p : List (ℕ × ℕ) × ℕ × ℕ => p.1) := Primrec.fst
  have hu : Primrec (fun p : List (ℕ × ℕ) × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hv : Primrec (fun p : List (ℕ × ℕ) × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have qu : Primrec (fun q : (List (ℕ × ℕ) × ℕ × ℕ) × Bool × ℕ × ℕ => q.1.2.1) := hu.comp Primrec.fst
  have qv : Primrec (fun q : (List (ℕ × ℕ) × ℕ × ℕ) × Bool × ℕ × ℕ => q.1.2.2) := hv.comp Primrec.fst
  have qacc : Primrec (fun q : (List (ℕ × ℕ) × ℕ × ℕ) × Bool × ℕ × ℕ => q.2.1) := Primrec.fst.comp Primrec.snd
  have qe1 : Primrec (fun q : (List (ℕ × ℕ) × ℕ × ℕ) × Bool × ℕ × ℕ => q.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have qe2 : Primrec (fun q : (List (ℕ × ℕ) × ℕ × ℕ) × Bool × ℕ × ℕ => q.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec (fun q : (List (ℕ × ℕ) × ℕ × ℕ) × Bool × ℕ × ℕ =>
      q.2.1 || ((q.2.2.1 == q.1.2.1 && q.2.2.2 == q.1.2.2) || (q.2.2.1 == q.1.2.2 && q.2.2.2 == q.1.2.1))) :=
    (primrec_or.comp qacc
      (primrec_or.comp
        (primrec_and.comp (primrec_beq_nat.comp qe1 qu) (primrec_beq_nat.comp qe2 qv))
        (primrec_and.comp (primrec_beq_nat.comp qe1 qv) (primrec_beq_nat.comp qe2 qu)))).of_eq fun _ => rfl
  have hfold : Primrec (fun p : List (ℕ × ℕ) × ℕ × ℕ =>
      p.1.foldl (fun acc e => acc || ((e.1 == p.2.1 && e.2 == p.2.2) || (e.1 == p.2.2 && e.2 == p.2.1))) false) :=
    (Primrec.list_foldl hes (Primrec.const false) (Primrec.to₂ hstep)).of_eq fun _ => rfl
  exact (primrec_and.comp (primrec_not.comp (primrec_beq_nat.comp hu hv)) hfold).of_eq fun _ => rfl

private lemma primrec_branchReach :
    Primrec (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      reachList p.1.1.2
        (fun a b => digit p.1.1.1 p.2.1.1 a == p.2.1.2 && digit p.1.1.1 p.2.1.1 b == p.2.1.2 &&
          meshAdjBool p.1.2 a b) p.2.2) := by
  have hV : Primrec (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => p.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hadj : Primrec (fun t : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ × ℕ =>
      digit t.1.1.1.1 t.1.2.1.1 t.2.1 == t.1.2.1.2 &&
      digit t.1.1.1.1 t.1.2.1.1 t.2.2 == t.1.2.1.2 &&
      meshAdjBool t.1.1.2 t.2.1 t.2.2) := by
    have tn1 : Primrec (fun t : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ × ℕ => t.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have tedges : Primrec (fun t : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ × ℕ => t.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have tlbl : Primrec (fun t : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ × ℕ => t.1.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have tx : Primrec (fun t : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ × ℕ => t.1.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have ta : Primrec (fun t : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ × ℕ => t.2.1) :=
      Primrec.fst.comp Primrec.snd
    have tb : Primrec (fun t : (((ℕ × ℕ) × List (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ × ℕ => t.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact (primrec_and.comp
      (primrec_and.comp
        (primrec_beq_nat.comp (primrec_digit tn1 tlbl ta) tx)
        (primrec_beq_nat.comp (primrec_digit tn1 tlbl tb) tx))
      (primrec_meshAdjBool.comp (Primrec.pair tedges (Primrec.pair ta tb)))).of_eq fun _ => rfl
  exact (primrec_reachList (adj := fun p a b =>
      digit p.1.1.1 p.2.1.1 a == p.2.1.2 && digit p.1.1.1 p.2.1.1 b == p.2.1.2 &&
      meshAdjBool p.1.2 a b) hV hu (hadj.of_eq fun _ => rfl)).of_eq fun _ => rfl

private lemma primrec_hasMinor_branchPair :
    Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      !(digit (s.1.1.1.1.1.1 + 1) s.1.1.1.2 s.1.2 == s.1.1.2 &&
        digit (s.1.1.1.1.1.1 + 1) s.1.1.1.2 s.2 == s.1.1.2) ||
      (reachList s.1.1.1.1.1.2
        (fun a b => digit (s.1.1.1.1.1.1 + 1) s.1.1.1.2 a == s.1.1.2 &&
          digit (s.1.1.1.1.1.1 + 1) s.1.1.1.2 b == s.1.1.2 &&
          meshAdjBool s.1.1.1.1.2 a b) s.1.2).getD s.2 false) := by
  have sV : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have sn1 : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.1.1 + 1) :=
    Primrec.nat_add.comp
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
      (Primrec.const 1)
  have slbl : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have sedges : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have sx : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have su : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) :=
    Primrec.snd.comp Primrec.fst
  have sv : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
  have hrl : Primrec (fun s : (((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ =>
      reachList s.1.1.1.1.1.2
        (fun a b => digit (s.1.1.1.1.1.1 + 1) s.1.1.1.2 a == s.1.1.2 &&
          digit (s.1.1.1.1.1.1 + 1) s.1.1.1.2 b == s.1.1.2 &&
          meshAdjBool s.1.1.1.1.2 a b) s.1.2) :=
    (primrec_branchReach.comp
      (Primrec.pair (Primrec.pair (Primrec.pair sn1 sV) sedges) (Primrec.pair (Primrec.pair slbl sx) su))).of_eq
      fun _ => rfl
  exact (primrec_or.comp
    (primrec_not.comp (primrec_and.comp
      (primrec_beq_nat.comp (primrec_digit sn1 slbl su) sx)
      (primrec_beq_nat.comp (primrec_digit sn1 slbl sv) sx)))
    ((Primrec.list_getD false).comp hrl sv)).of_eq fun _ => rfl

private lemma primrec_hasMinor_branchMid :
    Primrec (fun t : ((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
      allLtBool t.1.1.1.1.2 fun v =>
        !(digit (t.1.1.1.1.1 + 1) t.1.1.2 t.2 == t.1.2 && digit (t.1.1.1.1.1 + 1) t.1.1.2 v == t.1.2) ||
        (reachList t.1.1.1.1.2
          (fun a b => digit (t.1.1.1.1.1 + 1) t.1.1.2 a == t.1.2 && digit (t.1.1.1.1.1 + 1) t.1.1.2 b == t.1.2 &&
            meshAdjBool t.1.1.1.2 a b) t.2).getD v false) := by
  have tV : Primrec (fun t : ((((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ => t.1.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact (primrec_allLtBool tV (primrec_hasMinor_branchPair.of_eq fun _ => rfl)).of_eq fun _ => rfl

private lemma primrec_hasMinor_branchConn :
    Primrec (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
      allLtBool r.1.1.1.2 fun u => allLtBool r.1.1.1.2 fun v =>
        !(digit (r.1.1.1.1 + 1) r.1.2 u == r.2 && digit (r.1.1.1.1 + 1) r.1.2 v == r.2) ||
        (reachList r.1.1.1.2
          (fun a b => digit (r.1.1.1.1 + 1) r.1.2 a == r.2 && digit (r.1.1.1.1 + 1) r.1.2 b == r.2 &&
            meshAdjBool r.1.1.2 a b) u).getD v false) := by
  have rV : Primrec (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact (primrec_allLtBool rV (primrec_hasMinor_branchMid.of_eq fun _ => rfl)).of_eq fun _ => rfl

private lemma primrec_hasMinor_branches :
    Primrec (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
      allLtBool q.1.1.1 fun x =>
        anyLtBool q.1.1.2 (fun u => digit (q.1.1.1 + 1) q.2 u == x) &&
        allLtBool q.1.1.2 (fun u => allLtBool q.1.1.2 (fun v =>
          !(digit (q.1.1.1 + 1) q.2 u == x && digit (q.1.1.1 + 1) q.2 v == x) ||
          (reachList q.1.1.2
            (fun a b => digit (q.1.1.1 + 1) q.2 a == x && digit (q.1.1.1 + 1) q.2 b == x &&
              meshAdjBool q.1.2 a b) u).getD v false))) := by
  have qn : Primrec (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qV : Primrec (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qlbl : Primrec (fun q : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.2) := Primrec.snd
  refine (primrec_allLtBool qn ?_).of_eq fun _ => rfl
  have rV : Primrec (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1.2) := qV.comp Primrec.fst
  have rn1 : Primrec (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1.1 + 1) :=
    Primrec.nat_add.comp (qn.comp Primrec.fst) (Primrec.const 1)
  have rlbl : Primrec (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.2) := qlbl.comp Primrec.fst
  have rx : Primrec (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => r.2) := Primrec.snd
  have hne : Primrec (fun r : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ =>
      anyLtBool r.1.1.1.2 fun u => digit (r.1.1.1.1 + 1) r.1.2 u == r.2) :=
    (primrec_anyLtBool rV
      ((primrec_beq_nat.comp (primrec_digit (rn1.comp Primrec.fst) (rlbl.comp Primrec.fst) Primrec.snd)
        (rx.comp Primrec.fst)).of_eq fun _ => rfl)).of_eq fun _ => rfl
  exact (primrec_and.comp hne primrec_hasMinor_branchConn).of_eq fun _ => rfl

private lemma primrec_hasMinor_edges :
    Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
      allLtBool (q.1.1.1.getD 1 0) fun j =>
        let a := q.1.1.1.getD (2 + 2 * j) 0
        let b := q.1.1.1.getD (2 + 2 * j + 1) 0
        anyLtBool q.1.1.2 fun u => anyLtBool q.1.1.2 fun v =>
          (digit (q.1.1.1.getD 0 0 + 1) q.2 u == a) &&
          (digit (q.1.1.1.getD 0 0 + 1) q.2 v == b) &&
          meshAdjBool q.1.2 u v) := by
  have qE : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have qV : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have qedges : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
  have qlbl : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.2) := Primrec.snd
  have qm : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.1.getD 1 0) :=
    (Primrec.list_getD 0).comp qE (Primrec.const 1)
  have qn1 : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.1.getD 0 0 + 1) :=
    Primrec.nat_add.comp ((Primrec.list_getD 0).comp qE (Primrec.const 0)) (Primrec.const 1)
  refine (primrec_allLtBool qm ?_).of_eq fun _ => rfl
  have rV : Primrec (fun r : (((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => r.1.1.1.2) := qV.comp Primrec.fst
  refine (primrec_anyLtBool rV ?_).of_eq fun _ => rfl
  refine (primrec_anyLtBool (rV.comp Primrec.fst) ?_).of_eq fun _ => rfl
  have sE : Primrec (fun s : (((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.1.1) :=
    qE.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have sn1 : Primrec (fun s : (((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.1.1.getD 0 0 + 1) :=
    qn1.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have slbl : Primrec (fun s : (((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2) :=
    qlbl.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have sedges : Primrec (fun s : (((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.1.2) :=
    qedges.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have sj : Primrec (fun s : (((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have su : Primrec (fun s : (((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.1.2) :=
    Primrec.snd.comp Primrec.fst
  have sv : Primrec (fun s : (((((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
  have h2j := Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) sj)
  have ha := (Primrec.list_getD 0).comp sE h2j
  have hb := (Primrec.list_getD 0).comp sE (Primrec.nat_add.comp h2j (Primrec.const 1))
  exact (primrec_and.comp
    (primrec_and.comp
      (primrec_beq_nat.comp (primrec_digit sn1 slbl su) ha)
      (primrec_beq_nat.comp (primrec_digit sn1 slbl sv) hb))
    (primrec_meshAdjBool.comp (Primrec.pair sedges (Primrec.pair su sv)))).of_eq fun _ => rfl

private lemma primrec_hasMinor_inner :
    Primrec (fun p : (List ℕ × ℕ) × List (ℕ × ℕ) =>
      anyLtBool ((p.1.1.getD 0 0 + 1) ^ p.1.2) fun lbl =>
        (allLtBool (p.1.1.getD 0 0) fun x =>
          anyLtBool p.1.2 (fun u => digit (p.1.1.getD 0 0 + 1) lbl u == x) &&
          allLtBool p.1.2 (fun u => allLtBool p.1.2 (fun v =>
            !(digit (p.1.1.getD 0 0 + 1) lbl u == x && digit (p.1.1.getD 0 0 + 1) lbl v == x) ||
            (reachList p.1.2
              (fun a b => digit (p.1.1.getD 0 0 + 1) lbl a == x && digit (p.1.1.getD 0 0 + 1) lbl b == x &&
                meshAdjBool p.2 a b) u).getD v false))) &&
        (allLtBool (p.1.1.getD 1 0) fun j =>
          let a := p.1.1.getD (2 + 2 * j) 0
          let b := p.1.1.getD (2 + 2 * j + 1) 0
          anyLtBool p.1.2 fun u => anyLtBool p.1.2 fun v =>
            (digit (p.1.1.getD 0 0 + 1) lbl u == a) &&
            (digit (p.1.1.getD 0 0 + 1) lbl v == b) &&
            meshAdjBool p.2 u v)) := by
  have pE : Primrec (fun p : (List ℕ × ℕ) × List (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have pV : Primrec (fun p : (List ℕ × ℕ) × List (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have pedges : Primrec (fun p : (List ℕ × ℕ) × List (ℕ × ℕ) => p.2) := Primrec.snd
  have pn : Primrec (fun p : (List ℕ × ℕ) × List (ℕ × ℕ) => p.1.1.getD 0 0) :=
    (Primrec.list_getD 0).comp pE (Primrec.const 0)
  have hlim : Primrec (fun p : (List ℕ × ℕ) × List (ℕ × ℕ) => (p.1.1.getD 0 0 + 1) ^ p.1.2) :=
    (primrec_pow.comp (Primrec.nat_add.comp pn (Primrec.const 1)) pV).of_eq fun _ => rfl
  refine (primrec_anyLtBool hlim ?_).of_eq fun _ => rfl
  have qE : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.1) := pE.comp Primrec.fst
  have qn : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.1.getD 0 0) := pn.comp Primrec.fst
  have qV : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.1.2) := pV.comp Primrec.fst
  have qedges : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.1.2) := pedges.comp Primrec.fst
  have qlbl : Primrec (fun q : ((List ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => q.2) := Primrec.snd
  have hb := (primrec_hasMinor_branches.comp (Primrec.pair (Primrec.pair (Primrec.pair qn qV) qedges) qlbl)).of_eq
    fun _ => rfl
  have he := (primrec_hasMinor_edges.comp (Primrec.pair (Primrec.pair (Primrec.pair qE qV) qedges) qlbl)).of_eq
    fun _ => rfl
  exact (primrec_and.comp hb he).of_eq fun _ => rfl

private lemma primrec_hasMinorMeshBool :
    Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => hasMinorMeshBool p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hE : Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hwLen : Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hwCode : Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hM : Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.2) := Primrec.snd
  have hV : Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => p.2 * (wordBlockCountBool p.1.1.2 p.1.2 * p.2)) :=
    (Primrec.nat_mul.comp hM (Primrec.nat_mul.comp (primrec_wordBlockCountBool.comp hwLen hwCode) hM)).of_eq fun _ => rfl
  have hedges : Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => meshEdgesList p.1.1.2 p.1.2 p.2) :=
    (primrec_meshEdgesList.comp (Primrec.pair (Primrec.pair hwLen hwCode) hM)).of_eq fun _ => rfl
  exact (primrec_hasMinor_inner.comp (Primrec.pair (Primrec.pair hE hV) hedges)).of_eq fun _ => rfl

private lemma primrec_isSimpleEncBool : Primrec isSimpleEncBool := by
  have hn : Primrec (fun l : List ℕ => l.getD 0 0) := (Primrec.list_getD 0).comp Primrec.id (Primrec.const 0)
  have hm : Primrec (fun l : List ℕ => l.getD 1 0) := (Primrec.list_getD 0).comp Primrec.id (Primrec.const 1)
  have h1 : Primrec (fun l : List ℕ => l.length == 2 + 2 * l.getD 1 0) :=
    primrec_beq_nat.comp Primrec.list_length
      (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) hm))
  have h2 : Primrec (fun l : List ℕ =>
      allLtBool (l.getD 1 0) fun j =>
        let u := l.getD (2 + 2 * j) 0
        let v := l.getD (2 + 2 * j + 1) 0
        decide (u < l.getD 0 0) && decide (v < l.getD 0 0) && !(u == v)) := by
    refine (primrec_allLtBool hm ?_).of_eq fun _ => rfl
    have h2j : Primrec (fun q : List ℕ × ℕ => 2 + 2 * q.2) :=
      Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    have hu := (Primrec.list_getD 0).comp Primrec.fst h2j
    have hv := (Primrec.list_getD 0).comp Primrec.fst (Primrec.nat_add.comp h2j (Primrec.const 1))
    exact (primrec_and.comp
      (primrec_and.comp (primrec_blt_nat.comp hu (hn.comp Primrec.fst))
        (primrec_blt_nat.comp hv (hn.comp Primrec.fst)))
      (primrec_not.comp (primrec_beq_nat.comp hu hv))).of_eq fun _ => rfl
  have h3 : Primrec (fun l : List ℕ =>
      allLtBool (l.getD 1 0) fun i => allLtBool (l.getD 1 0) fun j =>
        let ui := l.getD (2 + 2 * i) 0
        let vi := l.getD (2 + 2 * i + 1) 0
        let uj := l.getD (2 + 2 * j) 0
        let vj := l.getD (2 + 2 * j + 1) 0
        !(((ui == uj) && (vi == vj)) || ((ui == vj) && (vi == uj))) || (i == j)) := by
    refine (primrec_allLtBool hm (primrec_allLtBool (hm.comp Primrec.fst) ?_)).of_eq fun _ => rfl
    have rE : Primrec (fun r : (List ℕ × ℕ) × ℕ => r.1.1) := Primrec.fst.comp Primrec.fst
    have ri : Primrec (fun r : (List ℕ × ℕ) × ℕ => r.1.2) := Primrec.snd.comp Primrec.fst
    have rj : Primrec (fun r : (List ℕ × ℕ) × ℕ => r.2) := Primrec.snd
    have h2i := Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) ri)
    have h2j := Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) rj)
    have hui := (Primrec.list_getD 0).comp rE h2i
    have hvi := (Primrec.list_getD 0).comp rE (Primrec.nat_add.comp h2i (Primrec.const 1))
    have huj := (Primrec.list_getD 0).comp rE h2j
    have hvj := (Primrec.list_getD 0).comp rE (Primrec.nat_add.comp h2j (Primrec.const 1))
    exact (primrec_or.comp
      (primrec_not.comp (primrec_or.comp
        (primrec_and.comp (primrec_beq_nat.comp hui huj) (primrec_beq_nat.comp hvi hvj))
        (primrec_and.comp (primrec_beq_nat.comp hui hvj) (primrec_beq_nat.comp hvi huj))))
      (primrec_beq_nat.comp ri rj)).of_eq fun _ => rfl
  exact (primrec_and.comp (primrec_and.comp h1 h2) h3).of_eq fun _ => rfl

private lemma primrec_goodOrderBool : Primrec₂ goodOrderBool := by
  have hE : Primrec (fun p : List ℕ × ℕ => p.1) := Primrec.fst
  have hM : Primrec (fun p : List ℕ × ℕ => p.2) := Primrec.snd
  have hcond : Primrec (fun p : List ℕ × ℕ => !(isSimpleEncBool p.1 && !embedsInWordBool p.1 0 true)) :=
    (primrec_not.comp (primrec_and.comp (primrec_isSimpleEncBool.comp hE)
      (primrec_not.comp (primrec_embedsInWordBool.comp
        (Primrec.pair (Primrec.pair hE (Primrec.const 0)) (Primrec.const true)))))).of_eq fun _ => rfl
  have hge4 : Primrec (fun p : List ℕ × ℕ => decide (4 ≤ p.2)) :=
    (primrec_ble_nat.comp (Primrec.const 4) hM).of_eq fun _ => rfl
  have hn : Primrec (fun p : List ℕ × ℕ => p.1.getD 0 0) := (Primrec.list_getD 0).comp hE (Primrec.const 0)
  have halpha1 : Primrec (fun p : List ℕ × ℕ => p.1.getD 0 0 * (p.1.getD 0 0 - 1) / 2 + 1) :=
    (Primrec.nat_add.comp
      (Primrec.nat_div.comp (Primrec.nat_mul.comp hn (Primrec.nat_sub.comp hn (Primrec.const 1))) (Primrec.const 2))
      (Primrec.const 1)).of_eq fun _ => rfl
  have hall : Primrec (fun p : List ℕ × ℕ =>
      allLtBool (p.1.getD 0 0 * (p.1.getD 0 0 - 1) / 2 + 1) fun wLen =>
        allLtBool (2 ^ wLen) fun wCode =>
          !embedsInWordBool p.1 (wordGenusBool wLen wCode) (wordOriBool wLen wCode) ||
          hasMinorMeshBool p.1 wLen wCode p.2) := by
    refine (primrec_allLtBool halpha1 (primrec_allLtBool (primrec_pow.comp (Primrec.const 2) Primrec.snd) ?_)).of_eq fun _ => rfl
    have sE : Primrec (fun s : ((List ℕ × ℕ) × ℕ) × ℕ => s.1.1.1) := hE.comp (Primrec.fst.comp Primrec.fst)
    have sM : Primrec (fun s : ((List ℕ × ℕ) × ℕ) × ℕ => s.1.1.2) := hM.comp (Primrec.fst.comp Primrec.fst)
    have swLen : Primrec (fun s : ((List ℕ × ℕ) × ℕ) × ℕ => s.1.2) := Primrec.snd.comp Primrec.fst
    have swCode : Primrec (fun s : ((List ℕ × ℕ) × ℕ) × ℕ => s.2) := Primrec.snd
    exact (primrec_or.comp
      (primrec_not.comp (primrec_embedsInWordBool.comp
        (Primrec.pair (Primrec.pair sE (primrec_wordGenusBool.comp swLen swCode))
          (primrec_wordOriBool.comp swLen swCode))))
      (primrec_hasMinorMeshBool.comp (Primrec.pair (Primrec.pair (Primrec.pair sE swLen) swCode) sM))).of_eq fun _ => rfl
  exact (primrec_if_bool hcond hge4 (primrec_and.comp hge4 hall)).of_eq fun _ => rfl

/-! ## 4. Totality, `Computable surfaceMeshBound`, and Lemma 10.9 -/

/-- For every nonplanar simple graph `H` and every surface word `W` whose surface admits `H`,
there exists a threshold `M₀ ≥ 4` such that `H` is a minor of `surfaceMesh W M_ord` for all
`M_ord ≥ M₀`. -/
private lemma exists_meshOrder_for_word {H : Graph} (hS : H.IsSimple) (hnp : ¬ H.EmbedsIn 2 True)
    (W : SurfaceWord) (hadm : H.EmbedsIn W.eulerChar (W.isOrientable = true)) :
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M_ord ≥ M₀, H.HasMinor (surfaceMesh W M_ord) := by
  have hWne : W ≠ [] := by
    rintro rfl
    have : H.EmbedsIn 2 True := by simpa [SurfaceWord.eulerChar, SurfaceWord.eulerGenus,
      SurfaceWord.numHandles, SurfaceWord.numCrosscaps, SurfaceWord.isOrientable] using hadm
    exact hnp this
  obtain ⟨M, hM, hchi, ho, hH_M⟩ := embedsIn_implies_hasMinor_graphOfMap hS hadm
  have hW_g1 : 1 ≤ W.eulerGenus := by
    cases W with
    | nil => exact absurd rfl hWne
    | cons a rest =>
      cases a <;> simp [SurfaceWord.eulerGenus, SurfaceWord.numHandles, SurfaceWord.numCrosscaps,
        List.count_cons] <;> omega
  have hM_le1 : M.eulerChar ≤ 1 := by
    have : W.eulerChar = 2 - (W.eulerGenus : ℤ) := rfl; omega
  obtain ⟨M', _, hM_M', ⟨C⟩⟩ := exists_surfaceWord_cutData hM hM_le1 W hchi.symm ho.symm
  obtain ⟨M₀, hM₀4, hmesh⟩ := cutData_hasMinor_surfaceMesh hWne C
  refine ⟨M₀, hM₀4, fun M_ord hge => ?_⟩
  exact Graph.HasMinor.trans hS.1 (Graph.HasMinor.trans hS.1 hH_M hM_M') (hmesh M_ord hge)

private lemma exists_goodOrderBool (hEnc : List ℕ) :
    ∃ M_ord : ℕ, goodOrderBool hEnc M_ord = true := by
  by_cases hcond : isSimpleEncBool hEnc && !embedsInWordBool hEnc 0 true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨hlen, hS⟩ := (isSimpleEncBool_iff hEnc).mp hcond.1
    let H := decodeGraph hEnc
    have hH_enc : H.encode = hEnc := encode_decodeGraph hlen
    have hnp : ¬ H.EmbedsIn 2 True := fun hemb => by
      have htrue : embedsInWordBool H.encode 0 true = true :=
        (embedsInWordBool_iff hS.1 0 true).mpr (by simpa using hemb)
      rw [hH_enc, hcond.2] at htrue; cases htrue
    have hgn : hEnc.getD 0 0 = H.n := rfl
    let α := H.n * (H.n - 1) / 2
    have hmax_len : ∀ k : ℕ, ∃ M₀ : ℕ, 4 ≤ M₀ ∧
        ∀ wLen < k, ∀ wCode < 2 ^ wLen,
          embedsInWordBool hEnc (wordGenusBool wLen wCode) (wordOriBool wLen wCode) = true →
          ∀ M_ord ≥ M₀, hasMinorMeshBool hEnc wLen wCode M_ord = true := by
      intro k; induction k with
      | zero => exact ⟨4, le_rfl, fun _ h => by omega⟩
      | succ k ih =>
        obtain ⟨M₁, hM₁4, h1⟩ := ih
        have hmax_code : ∀ c : ℕ, ∃ M₂ : ℕ, 4 ≤ M₂ ∧
            ∀ wCode < c,
              embedsInWordBool hEnc (wordGenusBool k wCode) (wordOriBool k wCode) = true →
              ∀ M_ord ≥ M₂, hasMinorMeshBool hEnc k wCode M_ord = true := by
          intro c; induction c with
          | zero => exact ⟨4, le_rfl, fun _ h => by omega⟩
          | succ c ihc =>
            obtain ⟨M₂, hM₂4, h2⟩ := ihc
            by_cases hadmB : embedsInWordBool hEnc (wordGenusBool k c) (wordOriBool k c) = true
            · let W := decodeWord k c
              have ⟨hWg, hWo, _⟩ := wordInvariants_eq k c
              have hadm : H.EmbedsIn W.eulerChar (W.isOrientable = true) := by
                have := (embedsInWordBool_iff hS.1 (wordGenusBool k c) (wordOriBool k c)).mp (hH_enc.symm ▸ hadmB)
                rwa [hWg, hWo] at this
              obtain ⟨M₃, hM₃4, h3⟩ := exists_meshOrder_for_word hS hnp W hadm
              refine ⟨max M₂ M₃, le_trans hM₂4 (le_max_left _ _), fun wCode hw hadm' M_ord hM => ?_⟩
              by_cases hlt : wCode < c
              · exact h2 wCode hlt hadm' M_ord (le_trans (le_max_left _ _) hM)
              · have hEq : wCode = c := by omega
                subst hEq
                rw [← hH_enc]
                exact (hasMinorMeshBool_iff hS k wCode M_ord).mpr (h3 M_ord (le_trans (le_max_right _ _) hM))
            · refine ⟨M₂, hM₂4, fun wCode hw hadm' M_ord hM => ?_⟩
              by_cases hlt : wCode < c
              · exact h2 wCode hlt hadm' M_ord hM
              · have hEq : wCode = c := by omega
                subst hEq; exact absurd hadm' hadmB
        obtain ⟨M₂, hM₂4, h2⟩ := hmax_code (2 ^ k)
        refine ⟨max M₁ M₂, le_trans hM₁4 (le_max_left _ _), fun wLen hw wCode hc hadm' M_ord hM => ?_⟩
        by_cases hlt : wLen < k
        · exact h1 wLen hlt wCode hc hadm' M_ord (le_trans (le_max_left _ _) hM)
        · have hEq : wLen = k := by omega
          subst hEq
          exact h2 wCode hc hadm' M_ord (le_trans (le_max_right _ _) hM)
    obtain ⟨M₀, hM₀4, hM₀⟩ := hmax_len (α + 1)
    refine ⟨M₀, ?_⟩
    unfold goodOrderBool
    rw [hcond.1, hcond.2]
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, allLtBool_eq_true, Bool.or_eq_true, Bool.not_eq_true', hgn]
    refine ⟨hM₀4, fun wLen hw wCode hc => ?_⟩
    by_cases hadmB : embedsInWordBool hEnc (wordGenusBool wLen wCode) (wordOriBool wLen wCode) = true
    · exact Or.inr (hM₀ wLen hw wCode hc hadmB M₀ le_rfl)
    · exact Or.inl (Bool.eq_false_iff.mpr hadmB)
  · refine ⟨4, ?_⟩
    unfold goodOrderBool
    rw [Bool.eq_false_iff.mpr hcond]
    simp

public section

/-- **Lemma 10.9 computable mesh order `M(H)`:** given the encoding `H.encode : List ℕ` of a graph,
returns the least `M ≥ 4` such that the cylindrical mesh `surfaceMesh W M` of every surface word
`W` of length at most `Nat.choose H.n 2` whose surface admits `H` contains `H` as a minor (and `4`
if the input does not encode a nonplanar simple graph). -/
def surfaceMeshBound (hEnc : List ℕ) : ℕ :=
  (Nat.rfind fun M_ord => Part.some (goodOrderBool hEnc M_ord)).get
    (Nat.rfind_dom.mpr <| by
      obtain ⟨M₀, hM₀⟩ := exists_goodOrderBool hEnc
      exact ⟨M₀, ⟨trivial, hM₀⟩, fun _ => trivial⟩)

/-- `surfaceMeshBound` is computable (`Computable`). -/
theorem computable_surfaceMeshBound : Computable surfaceMeshBound := by
  have hpart : Partrec (fun hEnc : List ℕ => Nat.rfind fun M_ord => Part.some (goodOrderBool hEnc M_ord)) :=
    Partrec.rfind primrec_goodOrderBool.to_comp.partrec
  exact hpart.of_eq fun hEnc => Part.eq_some_iff.mpr (Part.get_mem _)

/-- **Lemma 10.9** (*Cylindrical grids with prescribed pairings*, `\label{lem:surface-constants}`,
Section 10): for every nonplanar simple graph `H`, putting `α = Nat.choose H.n 2`:
1. every surface word `W` of length `α` has a surface admitting `H`;
2. `surfaceMeshBound H.encode ≥ 4` (with `Computable surfaceMeshBound`);
3. for every surface word `W` of length at most `α` whose surface admits `H`, the cylindrical
   mesh `surfaceMesh W (surfaceMeshBound H.encode)` contains `H` as a minor. -/
theorem lemma_10_9 :
    Computable surfaceMeshBound ∧
    ∀ H : Graph, H.IsSimple → ¬ H.EmbedsIn 2 True →
      let α := Nat.choose H.n 2
      (∀ W : SurfaceWord, W.length = α → H.EmbedsIn W.eulerChar (W.isOrientable = true)) ∧
      4 ≤ surfaceMeshBound H.encode ∧
      (∀ W : SurfaceWord, W.length ≤ α → H.EmbedsIn W.eulerChar (W.isOrientable = true) →
        H.HasMinor (surfaceMesh W (surfaceMeshBound H.encode))) := by
  refine ⟨computable_surfaceMeshBound, fun H hS hnp => ?_⟩
  refine ⟨fun W hW => surfaceWord_admits_of_length_alpha hS hnp W hW, ?_⟩
  have hspec : goodOrderBool H.encode (surfaceMeshBound H.encode) = true := by
    have hmem : surfaceMeshBound H.encode ∈ Nat.rfind fun M_ord => Part.some (goodOrderBool H.encode M_ord) :=
      Part.get_mem _
    exact (Part.mem_some_iff.mp (Nat.rfind_spec hmem)).symm
  have ⟨hgn, hgm, hglen, _⟩ := graph_encode_getD H
  have hsimp : isSimpleEncBool H.encode = true :=
    (isSimpleEncBool_iff H.encode).mpr ⟨by rw [hgm]; exact hglen, by rwa [decodeGraph_encode]⟩
  have hnot_pl : embedsInWordBool H.encode 0 true = false :=
    Bool.eq_false_iff.mpr fun h => hnp (by simpa using (embedsInWordBool_iff hS.1 0 true).mp h)
  unfold goodOrderBool at hspec
  rw [hsimp, hnot_pl] at hspec
  simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, allLtBool_eq_true, Bool.or_eq_true, Bool.not_eq_true', hgn] at hspec
  refine ⟨hspec.1, fun W hWlen hadm => ?_⟩
  obtain ⟨wCode, hwCode, hdec⟩ := exists_wordCode W
  have hchoose : Nat.choose H.n 2 = H.n * (H.n - 1) / 2 := Nat.choose_two_right H.n
  have hW_lt : W.length < H.n * (H.n - 1) / 2 + 1 := by omega
  have hcase := hspec.2 W.length hW_lt wCode hwCode
  have ⟨hWg, hWo, _⟩ := wordInvariants_eq W.length wCode
  rw [hdec] at hWg hWo
  have hadmB : embedsInWordBool H.encode (wordGenusBool W.length wCode) (wordOriBool W.length wCode) = true := by
    rw [hWg, hWo]
    exact (embedsInWordBool_iff hS.1 W.eulerGenus W.isOrientable).mpr hadm
  rcases hcase with hfalse | hminB
  · rw [hadmB] at hfalse; cases hfalse
  · have hmin := (hasMinorMeshBool_iff hS W.length wCode (surfaceMeshBound H.encode)).mp hminB
    rwa [hdec] at hmin

/-- `M` is a *mesh order* of `H` (Lemma 10.9): `M ≥ 4`, and for every surface
word `W` of length at most `Nat.choose H.n 2` whose surface admits `H`, the cylindrical mesh
`surfaceMesh W M` contains `H` as a minor. -/
@[expose] def IsMeshOrder (H : Graph) (M : ℕ) : Prop :=
  4 ≤ M ∧ ∀ W : SurfaceWord, W.length ≤ Nat.choose H.n 2 →
    H.EmbedsIn W.eulerChar (W.isOrientable = true) → H.HasMinor (surfaceMesh W M)

end

/-- For a nonplanar simple graph `H`, the search of `surfaceMeshBound` accepts `M` exactly when
`M` is a mesh order of `H`. -/
private lemma goodOrderBool_iff {H : Graph} (hS : H.IsSimple) (hnp : ¬ H.EmbedsIn 2 True)
    (M : ℕ) : goodOrderBool H.encode M = true ↔ IsMeshOrder H M := by
  have ⟨hgn, hgm, hglen, _⟩ := graph_encode_getD H
  have hsimp : isSimpleEncBool H.encode = true :=
    (isSimpleEncBool_iff H.encode).mpr ⟨by rw [hgm]; exact hglen, by rwa [decodeGraph_encode]⟩
  have hnot_pl : embedsInWordBool H.encode 0 true = false :=
    Bool.eq_false_iff.mpr fun h => hnp (by simpa using (embedsInWordBool_iff hS.1 0 true).mp h)
  have hchoose : Nat.choose H.n 2 = H.n * (H.n - 1) / 2 := Nat.choose_two_right H.n
  unfold goodOrderBool
  rw [hsimp, hnot_pl]
  simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq, allLtBool_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    hgn]
  constructor
  · rintro ⟨h4, hall⟩
    refine ⟨h4, fun W hWlen hadm => ?_⟩
    obtain ⟨wCode, hwCode, hdec⟩ := exists_wordCode W
    have ⟨hWg, hWo, _⟩ := wordInvariants_eq W.length wCode
    rw [hdec] at hWg hWo
    have hadmB : embedsInWordBool H.encode (wordGenusBool W.length wCode)
        (wordOriBool W.length wCode) = true := by
      rw [hWg, hWo]
      exact (embedsInWordBool_iff hS.1 W.eulerGenus W.isOrientable).mpr hadm
    rcases hall W.length (by omega) wCode hwCode with hfalse | hminB
    · rw [hadmB] at hfalse; cases hfalse
    · have hmin := (hasMinorMeshBool_iff hS W.length wCode M).mp hminB
      rwa [hdec] at hmin
  · rintro ⟨h4, hall⟩
    refine ⟨h4, fun wLen hw wCode _ => ?_⟩
    by_cases hadmB : embedsInWordBool H.encode (wordGenusBool wLen wCode)
        (wordOriBool wLen wCode) = true
    · right
      have ⟨hWg, hWo, _⟩ := wordInvariants_eq wLen wCode
      rw [hWg, hWo] at hadmB
      have hadm := (embedsInWordBool_iff hS.1 _ _).mp hadmB
      refine (hasMinorMeshBool_iff hS wLen wCode M).mpr (hall _ ?_ hadm)
      rw [decodeWord_length]
      omega
    · left
      exact Bool.eq_false_iff.mpr hadmB

public section

/-- **What `surfaceMeshBound` is** (Lemma 10.9): for a nonplanar simple graph `H`,
`surfaceMeshBound H.encode` is the least mesh order of `H`. -/
theorem surfaceMeshBound_isLeast {H : Graph} (hS : H.IsSimple) (hnp : ¬ H.EmbedsIn 2 True) :
    IsLeast {M | IsMeshOrder H M} (surfaceMeshBound H.encode) := by
  have hmem : surfaceMeshBound H.encode ∈
      Nat.rfind fun M_ord => Part.some (goodOrderBool H.encode M_ord) := Part.get_mem _
  refine ⟨(goodOrderBool_iff hS hnp _).mp
    (Part.mem_some_iff.mp (Nat.rfind_spec hmem)).symm, fun M hM => ?_⟩
  by_contra hlt
  have hfalse := Part.mem_some_iff.mp (Nat.rfind_min hmem (Nat.lt_of_not_le hlt))
  have htrue := (goodOrderBool_iff hS hnp M).mpr hM
  rw [← hfalse] at htrue
  exact Bool.false_ne_true htrue

/-- For a planar simple graph `H`, `surfaceMeshBound H.encode = 4`. -/
theorem surfaceMeshBound_of_planar {H : Graph} (hS : H.IsSimple) (hpl : H.EmbedsIn 2 True) :
    surfaceMeshBound H.encode = 4 := by
  have hpl' : embedsInWordBool H.encode 0 true = true :=
    (embedsInWordBool_iff hS.1 0 true).mpr (by simpa using hpl)
  have hgood : ∀ M, goodOrderBool H.encode M = decide (4 ≤ M) := by
    intro M
    unfold goodOrderBool
    rw [hpl']
    simp
  have hmem : surfaceMeshBound H.encode ∈
      Nat.rfind fun M_ord => Part.some (goodOrderBool H.encode M_ord) := Part.get_mem _
  have hspec := (Part.mem_some_iff.mp (Nat.rfind_spec hmem)).symm
  rw [hgood, decide_eq_true_eq] at hspec
  by_contra hne
  have hfalse := Part.mem_some_iff.mp (Nat.rfind_min hmem (m := 4) (by omega))
  rw [hgood] at hfalse
  simp at hfalse

end

end MinorDecomp
