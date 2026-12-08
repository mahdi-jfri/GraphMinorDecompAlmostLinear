module

public import MinorDecomp.Dyn.Linkedness
import MinorDecomp.Wram.FastArithHook

/-!
# Closure exploration, exploration graph, collected components, and home bags (`[Dyn2023, §4.3]`)

This file formalizes the remaining definitions and lemmas of Section 4.3 of `[Dyn2023]`
(`arXiv:2304.01744v1`), building on `IsBlockage`, `lemma_4_12`, and `lemma_4_13` (`Closure.lean`)
and `lemma_4_7` (`Linkedness.lean`):

* `blockages`, `exploration`, `exploredVertices`: the prefix `Exploration(T_pref, X)` whose
  appendices are `Blockages(T_pref, X)`, with `|Blockages| ≤ |Exploration| + 1` for binary trees.
* `explorationGraph`, `explorationGraphVerts`, `compression` (`ξ`): the exploration graph `H`
  (explored vertices `Sum.inl v` and blockage vertices `Sum.inr t`) and compression map `ξ`.
* **Lemma 4.14** (`lemma_4_14`, `lem:compression-edge-mapping`): every edge `uv` of `G` maps
  under `ξ` to equal endpoints or an edge of `H`.
* `IsCollectedComp`, `IsUnblocked`, `IsBlocked`: collected components (nonempty preimages under
  `ξ` of connected components of `H - X`).
* **Lemma 4.15** (`lemma_4_15`, `lem:collected-is-union-of-connected`): each collected component
  is a union of connected components of `G - X`.
* **Claims 4.17–4.19** and **Lemma 4.16** (`lemma_4_16_unblocked`, `lemma_4_16_blocked`,
  `lem:collected-types-description`): structural characterization of unblocked and blocked
  collected components and their open neighbourhoods.
* **Lemma 4.20** (`lemma_4_20`, `lem:collected-neigh-clique`): `N_G(C_col)` is a clique in
  `torso_G(X)` for every collected component `C_col`.
* `IsHomeBag`, `exists_unique_homeBag`, **Lemma 4.21** (`lemma_4_21`, `lem:unblocked-home-bags`),
  and **Lemma 4.22** (`lem:blocked-home-bags`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

/-- Helper: propagating a predicate along a walk whose support satisfies a side condition. -/
private lemma mem_of_walk_closed {G : SimpleGraph ℕ} {P Q : ℕ → Prop}
    (hstep : ∀ a b, P a → Q a → Q b → G.Adj a b → P b) {u v : ℕ}
    (q : G.Walk u v) (hu : P u) (hq : ∀ z ∈ q.support, Q z) : P v := by
  induction q with
  | nil => exact hu
  | @cons a b _ hab rest ih =>
    have ha : Q a := hq a (SimpleGraph.Walk.start_mem_support _)
    have hb : Q b := hq b (List.mem_cons_of_mem a rest.start_mem_support)
    exact ih (hstep a b hu ha hb hab) (fun z hz => hq z (List.mem_cons_of_mem a hz))

section Exploration

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Blockages, exploration, and explored vertices (`[Dyn2023, §4.3]`) -/

/-- The set `Blockages(T_pref, X)` of all blockages in `T` with respect to `T_pref` and `X`. -/
noncomputable def blockages (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) : Finset V :=
  letI := Classical.decPred (fun t : V => IsBlockage G VG D W_pref X t)
  Finset.univ.filter fun t => IsBlockage G VG D W_pref X t

omit [DecidableEq V] in
lemma mem_blockages_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {W_pref : Finset V} {X : Finset ℕ} {t : V} :
    t ∈ blockages G VG D W_pref X ↔ IsBlockage G VG D W_pref X t := by
  classical
  simp [blockages]

/-- The **exploration** `Exploration(T_pref, X)`: the prefix of `T` consisting of all nodes having
no blockage ancestor (`[Dyn2023, §4.3]`). -/
noncomputable def exploration (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) : Finset V :=
  letI := Classical.decPred (fun t : V => ∀ a : V, D.tree.Ancestor a t → ¬ IsBlockage G VG D W_pref X a)
  Finset.univ.filter fun t => ∀ a : V, D.tree.Ancestor a t → ¬ IsBlockage G VG D W_pref X a

omit [DecidableEq V] in
lemma mem_exploration_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {W_pref : Finset V} {X : Finset ℕ} {t : V} :
    t ∈ exploration G VG D W_pref X ↔
      ∀ a : V, D.tree.Ancestor a t → ¬ IsBlockage G VG D W_pref X a := by
  classical
  simp [exploration]

omit [DecidableEq V] in
/-- `Exploration(T_pref, X)` is a prefix of `D.tree`. -/
lemma exploration_isPrefix (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) :
    D.tree.IsPrefix (exploration G VG D W_pref X) := by
  intro t ht p htp
  rw [mem_exploration_iff] at ht ⊢
  intro a hap
  exact ht a (D.tree.ancestor_trans hap (D.tree.ancestor_of_parent htp))

omit [DecidableEq V] in
/-- `T_pref ⊆ Exploration(T_pref, X)` (`[Dyn2023, §4.3]`). -/
lemma pref_subset_exploration {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref) (X : Finset ℕ) :
    W_pref ⊆ exploration G VG D W_pref X := by
  intro t ht
  rw [mem_exploration_iff]
  intro a hat hblk
  exact hblk.1.1 (D.tree.ancestor_mem_of_isPrefix hpref ht hat)

/-- The appendices of `Exploration(T_pref, X)` are precisely `Blockages(T_pref, X)`
(`[Dyn2023, §4.3]`). -/
theorem appendices_exploration_eq_blockages (G : SimpleGraph ℕ) (VG : Finset ℕ) {D : RootedTD V}
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref) (hne : W_pref.Nonempty) (X : Finset ℕ) :
    D.tree.appendices (exploration G VG D W_pref X) = blockages G VG D W_pref X := by
  ext t
  rw [D.tree.mem_appendices_iff, mem_blockages_iff]
  constructor
  · rintro ⟨htNotE, p, hpE, htp⟩
    rw [mem_exploration_iff] at htNotE hpE
    push Not at htNotE
    obtain ⟨a, hat, hablk⟩ := htNotE
    by_cases ha_eq : a = t
    · exact ha_eq ▸ hablk
    · exact absurd hablk (hpE a (D.tree.ancestor_parent_of_ne hat ha_eq htp))
  · intro hblk
    have htNotE : t ∉ exploration G VG D W_pref X := fun htE =>
      (mem_exploration_iff.mp htE) t (D.tree.ancestor_refl t) hblk
    have htNotRoot : t ≠ D.tree.root := fun h =>
      hblk.1.1 (h ▸ D.tree.root_mem_of_isPrefix_nonempty hpref hne)
    cases htp : D.tree.parent t with
    | none => exact absurd (D.tree.parent_eq_none_iff.mp htp) htNotRoot
    | some p =>
      refine ⟨htNotE, p, ?_, rfl⟩
      rw [mem_exploration_iff]
      intro a hap hablk
      have hat : D.tree.Ancestor a t := D.tree.ancestor_trans hap (D.tree.ancestor_of_parent htp)
      have hne_at : a ≠ t := fun h => by
        have h1 := D.tree.depth_le_of_ancestor hap
        have h2 := D.tree.depth_eq_succ_of_parent htp
        rw [h] at h1
        omega
      exact hblk.2 a hne_at hat hablk.1

/-- For a binary tree decomposition, `|Blockages(T_pref, X)| ≤ |Exploration(T_pref, X)| + 1`
(`[Dyn2023, §4.3]`, via Fact 3.1). -/
theorem card_blockages_le {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hbin : D.tree.IsBinary) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) (X : Finset ℕ) :
    (blockages G VG D W_pref X).card ≤ (exploration G VG D W_pref X).card + 1 := by
  rw [← appendices_exploration_eq_blockages G VG hpref hne X]
  exact D.tree.card_appendices_le hbin (exploration_isPrefix G VG D W_pref X)

/-- The set of **explored vertices** `⋃_{t ∈ Exploration(T_pref, X)} bag(t)`
(`[Dyn2023, §4.3]`). -/
noncomputable def exploredVertices (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) : Finset ℕ :=
  D.bags (exploration G VG D W_pref X)

/-- A vertex `v ∈ VG` is unexplored iff it belongs to `cmp(t)` for some blockage `t`
(`[Dyn2023, §4.3]`). -/
theorem not_mem_exploredVertices_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) (X : Finset ℕ) {v : ℕ} (hv : v ∈ VG) :
    v ∉ exploredVertices G VG D W_pref X ↔
      ∃ t ∈ blockages G VG D W_pref X, v ∈ D.component t := by
  have hEpref := exploration_isPrefix G VG D W_pref X
  have hEne : (exploration G VG D W_pref X).Nonempty := hne.mono (pref_subset_exploration hpref X)
  have hApp := appendices_exploration_eq_blockages G VG hpref hne X
  constructor
  · intro hvNotE
    obtain ⟨s, hvs⟩ := hD.2.1 v hv
    have hsNotE : s ∉ exploration G VG D W_pref X := fun hsE =>
      hvNotE ((D.mem_bags_iff).mpr ⟨s, hsE, hvs⟩)
    obtain ⟨t, ⟨htA, hts⟩, _⟩ := D.tree.exists_unique_appendix_ancestor hEpref hEne hsNotE
    have hvNotAdh : v ∉ D.adhesion t := by
      intro hvAdh
      obtain ⟨_, p, hpE, htp⟩ := (D.tree.mem_appendices_iff).mp htA
      unfold RootedTD.adhesion at hvAdh
      rw [htp] at hvAdh
      exact hvNotE ((D.mem_bags_iff).mpr ⟨p, hpE, (Finset.mem_inter.mp hvAdh).2⟩)
    exact ⟨t, hApp ▸ htA, (D.mem_component_iff).mpr ⟨⟨s, hts, hvs⟩, hvNotAdh⟩⟩
  · rintro ⟨t, htB, hvComp⟩
    have htA : t ∈ D.tree.appendices (exploration G VG D W_pref X) := hApp.symm ▸ htB
    exact Finset.disjoint_left.mp (D.disjoint_component_bags_prefix hD hEpref htA) hvComp

/-- Unexplored vertices belong to `cmp(t)` for a **unique** blockage `t`. -/
lemma unique_blockage_of_mem_component {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) (X : Finset ℕ) {t₁ t₂ : V}
    (h₁ : t₁ ∈ blockages G VG D W_pref X) (h₂ : t₂ ∈ blockages G VG D W_pref X)
    {v : ℕ} (hv₁ : v ∈ D.component t₁) (hv₂ : v ∈ D.component t₂) :
    t₁ = t₂ := by
  by_contra hne'
  have hApp := appendices_exploration_eq_blockages G VG hpref hne X
  exact Finset.disjoint_left.mp
    (D.disjoint_component_appendices hD (exploration_isPrefix G VG D W_pref X)
      (hApp.symm ▸ h₁) (hApp.symm ▸ h₂) hne') hv₁ hv₂

/-- Every vertex in `adhesion t` of a blockage `t` is explored. -/
lemma adhesion_subset_exploredVertices {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref) (hne : W_pref.Nonempty) (X : Finset ℕ)
    {t : V} (ht : t ∈ blockages G VG D W_pref X) :
    D.adhesion t ⊆ exploredVertices G VG D W_pref X := by
  have htA : t ∈ D.tree.appendices (exploration G VG D W_pref X) :=
    (appendices_exploration_eq_blockages G VG hpref hne X).symm ▸ ht
  obtain ⟨_, p, hpE, htp⟩ := (D.tree.mem_appendices_iff).mp htA
  intro v hv
  unfold RootedTD.adhesion at hv
  rw [htp] at hv
  exact (D.mem_bags_iff).mpr ⟨p, hpE, (Finset.mem_inter.mp hv).2⟩

/-- By Lemma 4.13, every vertex of an `ω`-minimal `c`-small `k`-closure `X` is explored
(`[Dyn2023, §4.3]`). -/
theorem closure_subset_exploredVertices {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X) :
    X ⊆ exploredVertices G VG D W_pref X := by
  intro v hvX
  by_contra hvNotE
  obtain ⟨t, htB, hvComp⟩ :=
    (not_mem_exploredVertices_iff hD hpref hne X (hmin.1.2.1 hvX)).mp hvNotE
  exact Finset.disjoint_left.mp (lemma_4_13 hD hpref hmin (mem_blockages_iff.mp htB)) hvComp hvX

/-! ## Exploration graph `H` and compression mapping `ξ` (`[Dyn2023, §4.3]`) -/

/-- Vertex set `V(H)` of the exploration graph: explored vertices (`Sum.inl v`) and blockage
vertices (`Sum.inr t`) (`[Dyn2023, §4.3]`). -/
noncomputable def explorationGraphVerts (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) : Finset (ℕ ⊕ V) :=
  (exploredVertices G VG D W_pref X).image Sum.inl ∪
  (blockages G VG D W_pref X).image Sum.inr

/-- The **exploration graph** `H = ExplorationGraph(T_pref, X)` (`[Dyn2023, §4.3]`):
induced subgraph of `G` on explored vertices, plus edges between each blockage `t` and every
`v ∈ adhesion t`. -/
def explorationGraph (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) : SimpleGraph (ℕ ⊕ V) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v =>
        u ∈ exploredVertices G VG D W_pref X ∧ v ∈ exploredVertices G VG D W_pref X ∧ G.Adj u v
    | Sum.inl v, Sum.inr t => t ∈ blockages G VG D W_pref X ∧ v ∈ D.adhesion t
    | Sum.inr t, Sum.inl v => t ∈ blockages G VG D W_pref X ∧ v ∈ D.adhesion t
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact ⟨h.2.1, h.1, h.2.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h => by
    cases a
    · exact G.loopless.irrefl _ h.2.2
    · exact h⟩

/-- The **compression mapping** `ξ : V(G) → V(H)` (`[Dyn2023, §4.3]`): identity on
explored vertices (`Sum.inl v`), and maps `cmp(t)` to `Sum.inr t` for each blockage `t`. -/
noncomputable def compression (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) (v : ℕ) : ℕ ⊕ V :=
  letI := Classical.dec (∃ t ∈ blockages G VG D W_pref X, v ∈ D.component t)
  if v ∈ exploredVertices G VG D W_pref X then Sum.inl v
  else if h : ∃ t ∈ blockages G VG D W_pref X, v ∈ D.component t then Sum.inr (Classical.choose h)
  else Sum.inl v

omit [DecidableEq V] in
lemma compression_of_explored {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    {W_pref : Finset V} {X : Finset ℕ} {v : ℕ}
    (hv : v ∈ exploredVertices G VG D W_pref X) :
    compression G VG D W_pref X v = Sum.inl v := by
  classical
  simp [compression, hv]

lemma compression_of_mem_component {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {X : Finset ℕ} {t : V}
    (ht : t ∈ blockages G VG D W_pref X) {v : ℕ} (hv : v ∈ D.component t) :
    compression G VG D W_pref X v = Sum.inr t := by
  classical
  have hvVG : v ∈ VG := by
    obtain ⟨⟨s, _, hvs⟩, _⟩ := (D.mem_component_iff).mp hv
    exact hD.1 s hvs
  have hvNotE : v ∉ exploredVertices G VG D W_pref X :=
    (not_mem_exploredVertices_iff hD hpref hne X hvVG).mpr ⟨t, ht, hv⟩
  have hex : ∃ t' ∈ blockages G VG D W_pref X, v ∈ D.component t' := ⟨t, ht, hv⟩
  unfold compression
  simp only [hvNotE, ↓reduceIte, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  exact congrArg Sum.inr (unique_blockage_of_mem_component hD hpref hne X hspec.1 ht hspec.2 hv)

lemma compression_mem_verts {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) (X : Finset ℕ) {v : ℕ} (hv : v ∈ VG) :
    compression G VG D W_pref X v ∈ explorationGraphVerts G VG D W_pref X := by
  by_cases hvE : v ∈ exploredVertices G VG D W_pref X
  · rw [compression_of_explored hvE]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, hvE, rfl⟩)
  · obtain ⟨t, htB, hvComp⟩ := (not_mem_exploredVertices_iff hD hpref hne X hv).mp hvE
    rw [compression_of_mem_component hD hpref hne htB hvComp]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, htB, rfl⟩)

lemma compression_eq_inl_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) (X : Finset ℕ) {v w : ℕ} (hv : v ∈ VG) :
    compression G VG D W_pref X v = Sum.inl w ↔ v ∈ exploredVertices G VG D W_pref X ∧ v = w := by
  constructor
  · intro h
    by_cases hvE : v ∈ exploredVertices G VG D W_pref X
    · rw [compression_of_explored hvE] at h
      exact ⟨hvE, Sum.inl.inj h⟩
    · obtain ⟨t, htB, hvComp⟩ := (not_mem_exploredVertices_iff hD hpref hne X hv).mp hvE
      rw [compression_of_mem_component hD hpref hne htB hvComp] at h
      cases h
  · rintro ⟨hvE, rfl⟩
    exact compression_of_explored hvE

lemma compression_eq_inr_iff {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) (X : Finset ℕ) {v : ℕ} (hv : v ∈ VG) {t : V} :
    compression G VG D W_pref X v = Sum.inr t ↔
      t ∈ blockages G VG D W_pref X ∧ v ∈ D.component t := by
  constructor
  · intro h
    by_cases hvE : v ∈ exploredVertices G VG D W_pref X
    · rw [compression_of_explored hvE] at h; cases h
    · obtain ⟨t', ht'B, hvComp⟩ := (not_mem_exploredVertices_iff hD hpref hne X hv).mp hvE
      rw [compression_of_mem_component hD hpref hne ht'B hvComp] at h
      have : t' = t := Sum.inr.inj h
      exact this ▸ ⟨ht'B, hvComp⟩
  · rintro ⟨htB, hvComp⟩
    exact compression_of_mem_component hD hpref hne htB hvComp

/-- **Lemma 4.14** (`[Dyn2023, §4.3]`, `lem:compression-edge-mapping`):
if `uv ∈ E(G)` (`u, v ∈ VG`), then `ξ(u) = ξ(v)` or `ξ(u)ξ(v) ∈ E(H)`. -/
theorem lemma_4_14 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) (X : Finset ℕ) {u v : ℕ} (hu : u ∈ VG) (hv : v ∈ VG)
    (hadj : G.Adj u v) :
    compression G VG D W_pref X u = compression G VG D W_pref X v ∨
    (explorationGraph G VG D W_pref X).Adj
      (compression G VG D W_pref X u) (compression G VG D W_pref X v) := by
  by_cases huE : u ∈ exploredVertices G VG D W_pref X
  · by_cases hvE : v ∈ exploredVertices G VG D W_pref X
    · right
      rw [compression_of_explored huE, compression_of_explored hvE]
      exact ⟨huE, hvE, hadj⟩
    · obtain ⟨t, htB, hvComp⟩ := (not_mem_exploredVertices_iff hD hpref hne X hv).mp hvE
      have huIn : u ∈ D.component t ∪ D.adhesion t := by
        by_contra hnot
        exact D.component_separation hD t v hvComp u (Finset.mem_sdiff.mpr ⟨hu, hnot⟩) hadj.symm
      rcases Finset.mem_union.mp huIn with huComp | huAdh
      · left
        rw [compression_of_mem_component hD hpref hne htB huComp,
            compression_of_mem_component hD hpref hne htB hvComp]
      · right
        rw [compression_of_explored huE, compression_of_mem_component hD hpref hne htB hvComp]
        exact ⟨htB, huAdh⟩
  · obtain ⟨t, htB, huComp⟩ := (not_mem_exploredVertices_iff hD hpref hne X hu).mp huE
    have hvIn : v ∈ D.component t ∪ D.adhesion t := by
      by_contra hnot
      exact D.component_separation hD t u huComp v (Finset.mem_sdiff.mpr ⟨hv, hnot⟩) hadj
    rcases Finset.mem_union.mp hvIn with hvComp | hvAdh
    · left
      rw [compression_of_mem_component hD hpref hne htB huComp,
          compression_of_mem_component hD hpref hne htB hvComp]
    · right
      have hvE : v ∈ exploredVertices G VG D W_pref X :=
        adhesion_subset_exploredVertices hpref hne X htB hvAdh
      rw [compression_of_mem_component hD hpref hne htB huComp, compression_of_explored hvE]
      exact ⟨htB, hvAdh⟩

/-! ## Collected components (`[Dyn2023, §4.3]`) -/

/-- Vertex set of `H - X`: explored vertices outside `X` together with all blockage vertices. -/
noncomputable def explorationMinusX (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X : Finset ℕ) : Finset (ℕ ⊕ V) :=
  explorationGraphVerts G VG D W_pref X \ X.image Sum.inl

/-- `C_col` is a **collected component** (`C_col ∈ CollectedComps(T_pref, X)`,
`[Dyn2023, §4.3]`): nonempty preimage `ξ⁻¹(K)` of a connected component `K` of
`H - X`. -/
def IsCollectedComp (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X C_col : Finset ℕ) : Prop :=
  C_col.Nonempty ∧
  ∃ K : Finset (ℕ ⊕ V),
    K ⊆ explorationMinusX G VG D W_pref X ∧ K.Nonempty ∧
    ((explorationGraph G VG D W_pref X).induce (K : Set (ℕ ⊕ V))).Connected ∧
    (∀ a ∈ K, ∀ b ∈ explorationMinusX G VG D W_pref X,
      (explorationGraph G VG D W_pref X).Adj a b → b ∈ K) ∧
    (∀ v : ℕ, v ∈ C_col ↔ v ∈ VG ∧ compression G VG D W_pref X v ∈ K)

/-- A collected component is **unblocked** if it contains an explored vertex (`[Dyn2023, §4.3]`). -/
def IsUnblocked (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X C_col : Finset ℕ) : Prop :=
  ∃ v ∈ C_col, v ∈ exploredVertices G VG D W_pref X

/-- A collected component is **blocked** if it contains no explored vertex (equivalently
`ξ(C_col)` contains only blockage vertices, `[Dyn2023, §4.3]`). -/
def IsBlocked (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X C_col : Finset ℕ) : Prop :=
  ∀ v ∈ C_col, v ∉ exploredVertices G VG D W_pref X

lemma IsCollectedComp.subset_vg_sdiff_X {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col) :
    C_col ⊆ VG \ X := by
  rcases hcol with ⟨_, K, hKsub, _, _, _, hKpre⟩
  intro v hv
  obtain ⟨hvVG, hξK⟩ := (hKpre v).mp hv
  refine Finset.mem_sdiff.mpr ⟨hvVG, fun hvX => ?_⟩
  have hvE : v ∈ exploredVertices G VG D W_pref X :=
    closure_subset_exploredVertices hD hpref hne hmin hvX
  rw [compression_of_explored hvE] at hξK
  exact (Finset.mem_sdiff.mp (hKsub hξK)).2 (Finset.mem_image.mpr ⟨v, hvX, rfl⟩)

/-- **Lemma 4.15** (`[Dyn2023, §4.3]`, `lem:collected-is-union-of-connected`):
each collected component `C_col` is closed under adjacency in `G[VG \ X]`, and therefore is a union
of connected components of `G - X` (every `C ∈ cc(G - X)` meeting `C_col` satisfies `C ⊆ C_col`). -/
theorem lemma_4_15 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (_hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col) :
    (∀ u ∈ C_col, ∀ v ∈ VG \ X, G.Adj u v → v ∈ C_col) ∧
    (∀ C : Finset ℕ, IsConnComp G VG X C → (C ∩ C_col).Nonempty → C ⊆ C_col) := by
  have hclosed : ∀ u ∈ C_col, ∀ v ∈ VG \ X, G.Adj u v → v ∈ C_col := by
    rcases hcol with ⟨_, K, _, _, _, hKmax, hKpre⟩
    intro u hu v hv hadj
    obtain ⟨huVG, huK⟩ := (hKpre u).mp hu
    obtain ⟨hvVG, hvNotX⟩ := Finset.mem_sdiff.mp hv
    have hξv_in : compression G VG D W_pref X v ∈ explorationMinusX G VG D W_pref X := by
      refine Finset.mem_sdiff.mpr ⟨compression_mem_verts hD hpref hne X hvVG, ?_⟩
      intro hmem
      obtain ⟨x, hxX, hxEq⟩ := Finset.mem_image.mp hmem
      have hvx := (compression_eq_inl_iff hD hpref hne X hvVG).mp hxEq.symm
      exact hvNotX (hvx.2 ▸ hxX)
    rw [hKpre]
    refine ⟨hvVG, ?_⟩
    rcases lemma_4_14 hD hpref hne X huVG hvVG hadj with heq | hadjH
    · exact heq ▸ huK
    · exact hKmax _ huK _ hξv_in hadjH
  refine ⟨hclosed, fun C hC hne_inter => ?_⟩
  obtain ⟨u₀, hu₀⟩ := hne_inter
  obtain ⟨hu₀C, hu₀col⟩ := Finset.mem_inter.mp hu₀
  intro v hvC
  obtain ⟨p⟩ := hC.2.2.1.preconnected ⟨u₀, hu₀C⟩ ⟨v, hvC⟩
  exact mem_of_walk_closed (P := (· ∈ C_col)) (Q := (· ∈ C))
    (fun a b haCol _ hbC hab => hclosed a haCol b (hC.1 hbC) hab)
    (p.map (SimpleGraph.Embedding.induce _).toHom) hu₀col
    (fun w hw => RootedTD.mem_pred_of_mem_support_induce p hw)

/-- Helper: build the connected component of `G[VG \ X]` containing a vertex `u ∈ VG \ X`. -/
noncomputable def connCompOf (G : SimpleGraph ℕ) (VG X : Finset ℕ) (u : ℕ) : Finset ℕ :=
  letI := Classical.decPred (fun v : ℕ =>
    ∃ (hu : u ∈ VG \ X) (hv : v ∈ VG \ X),
      (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩)
  (VG \ X).filter fun v =>
    ∃ (hu : u ∈ VG \ X) (hv : v ∈ VG \ X),
      (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

lemma mem_connCompOf_iff {G : SimpleGraph ℕ} {VG X : Finset ℕ} {u v : ℕ} :
    v ∈ connCompOf G VG X u ↔
      ∃ (hu : u ∈ VG \ X) (hv : v ∈ VG \ X),
        (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [connCompOf, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩

lemma connCompOf_isConnComp {G : SimpleGraph ℕ} {VG X : Finset ℕ} {u : ℕ}
    (hu : u ∈ VG \ X) : IsConnComp G VG X (connCompOf G VG X u) := by
  have hu_mem : u ∈ connCompOf G VG X u :=
    mem_connCompOf_iff.mpr ⟨hu, hu, SimpleGraph.Reachable.refl _⟩
  refine ⟨fun v hv => (mem_connCompOf_iff.mp hv).2.1, ⟨u, hu_mem⟩, ?_, ?_⟩
  · -- Connectedness of `G[connCompOf u]`.
    have hreach : ∀ v : {w : ℕ // w ∈ connCompOf G VG X u},
        (G.induce (connCompOf G VG X u : Set ℕ)).Reachable ⟨u, hu_mem⟩ v := by
      rintro ⟨v, hv⟩
      obtain ⟨_, hvVS, ⟨p⟩⟩ := mem_connCompOf_iff.mp hv
      -- Every vertex along `p` is reachable from `u` in `G[VG \ X]`, hence lies in `connCompOf u`!
      have hlift : ∀ {a b : {w : ℕ // w ∈ VG \ X}}
          (q : (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Walk a b)
          (hra : (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable ⟨u, hu⟩ a),
          (G.induce (connCompOf G VG X u : Set ℕ)).Reachable
            ⟨a.1, mem_connCompOf_iff.mpr ⟨hu, a.2, hra⟩⟩
            ⟨b.1, mem_connCompOf_iff.mpr ⟨hu, b.2, hra.trans ⟨q⟩⟩⟩ := by
        intro a b q hra
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy rest ih =>
          have hstep : (G.induce (connCompOf G VG X u : Set ℕ)).Adj
              ⟨x.1, mem_connCompOf_iff.mpr ⟨hu, x.2, hra⟩⟩
              ⟨y.1, mem_connCompOf_iff.mpr ⟨hu, y.2, hra.trans hxy.reachable⟩⟩ := hxy
          exact hstep.reachable.trans (ih (hra.trans hxy.reachable))
      exact hlift p (SimpleGraph.Reachable.refl _)
    refine { preconnected := fun x y => (hreach x).symm.trans (hreach y),
             nonempty := ⟨⟨u, hu_mem⟩⟩ }
  · intro a ha b hb hadj
    obtain ⟨_, haVS, hra⟩ := mem_connCompOf_iff.mp ha
    have hab : (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Adj ⟨a, haVS⟩ ⟨b, hb⟩ := hadj
    exact mem_connCompOf_iff.mpr ⟨hu, hb, hra.trans hab.reachable⟩

/-- **Claim 4.17** (`[Dyn2023, §4.3]`, `clm:explored-vertices-in-same-component`):
if `u, v ∈ C_col` are both explored, then `u` and `v` are reachable from each other in `G[VG \ X]`
(and hence belong to the same connected component of `G - X`). -/
theorem claim_4_17 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col)
    {u v : ℕ} (hu : u ∈ C_col) (hv : v ∈ C_col)
    (huE : u ∈ exploredVertices G VG D W_pref X)
    (hvE : v ∈ exploredVertices G VG D W_pref X) :
    (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable
      ⟨u, hcol.subset_vg_sdiff_X hD hpref hne hmin hu⟩
      ⟨v, hcol.subset_vg_sdiff_X hD hpref hne hmin hv⟩ := by
  rcases hcol with ⟨_, K, hKsub, _, hKconn, _, hKpre⟩
  have huK : Sum.inl u ∈ K := by
    rw [← compression_of_explored huE]; exact ((hKpre u).mp hu).2
  have hvK : Sum.inl v ∈ K := by
    rw [← compression_of_explored hvE]; exact ((hKpre v).mp hv).2
  obtain ⟨p⟩ := hKconn.preconnected ⟨Sum.inl u, huK⟩ ⟨Sum.inl v, hvK⟩
  have hinl_mem : ∀ x, Sum.inl x ∈ K → x ∈ VG \ X := by
    intro x hxK
    obtain ⟨hxV, hxNotX⟩ := Finset.mem_sdiff.mp (hKsub hxK)
    have hxE : x ∈ exploredVertices G VG D W_pref X := by
      rcases Finset.mem_union.mp hxV with h | h
      · obtain ⟨y, hyE, hy⟩ := Finset.mem_image.mp h; exact Sum.inl.inj hy ▸ hyE
      · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; cases h
    have hxVG : x ∈ VG := by
      obtain ⟨s, _, hxs⟩ := (D.mem_bags_iff).mp hxE; exact hD.1 s hxs
    exact Finset.mem_sdiff.mpr ⟨hxVG, fun hxX => hxNotX (Finset.mem_image.mpr ⟨x, hxX, rfl⟩)⟩
  suffices h : ∀ n : ℕ, ∀ (a b : {z : ℕ ⊕ V // z ∈ K})
      (q : ((explorationGraph G VG D W_pref X).induce (K : Set (ℕ ⊕ V))).Walk a b),
      q.length ≤ n → ∀ (x y : ℕ) (ha : a.1 = Sum.inl x) (hb : b.1 = Sum.inl y),
      (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable
        ⟨x, hinl_mem x (ha ▸ a.2)⟩ ⟨y, hinl_mem y (hb ▸ b.2)⟩ from
    h p.length ⟨Sum.inl u, huK⟩ ⟨Sum.inl v, hvK⟩ p le_rfl u v rfl rfl
  intro n
  induction n with
  | zero =>
    intro a b q hlen x y ha hb
    cases q with
    | nil =>
      have : x = y := Sum.inl.inj (ha.symm.trans hb)
      subst this
      exact SimpleGraph.Reachable.refl _
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro a b q hlen x y ha hb
    cases q with
    | nil =>
      have : x = y := Sum.inl.inj (ha.symm.trans hb)
      subst this
      exact SimpleGraph.Reachable.refl _
    | @cons _ a2 _ h12 rest =>
      have hrest_le : rest.length ≤ n := by simp at hlen; omega
      cases ha2 : a2.1 with
      | inl z =>
        have hadj : G.Adj x z := by
          have h : (explorationGraph G VG D W_pref X).Adj (Sum.inl x) (Sum.inl z) := by
            rw [← ha, ← ha2]; exact h12
          exact h.2.2
        have hstep : (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Adj
            ⟨x, hinl_mem x (ha ▸ a.2)⟩ ⟨z, hinl_mem z (ha2 ▸ a2.2)⟩ := hadj
        exact hstep.reachable.trans (ih a2 b rest hrest_le z y ha2 hb)
      | inr t =>
        cases rest with
        | nil => rw [ha2] at hb; cases hb
        | @cons _ a2' _ h22' rest' =>
          have hrest'_le : rest'.length ≤ n := by simp at hrest_le; omega
          cases ha2' : a2'.1 with
          | inr t' =>
            exfalso
            have h : (explorationGraph G VG D W_pref X).Adj (Sum.inr t) (Sum.inr t') := by
              rw [← ha2, ← ha2']; exact h22'
            exact h
          | inl z =>
            have hxAdh : t ∈ blockages G VG D W_pref X ∧ x ∈ D.adhesion t := by
              have h : (explorationGraph G VG D W_pref X).Adj (Sum.inl x) (Sum.inr t) := by
                rw [← ha, ← ha2]; exact h12
              exact h
            have hzAdh : t ∈ blockages G VG D W_pref X ∧ z ∈ D.adhesion t := by
              have h : (explorationGraph G VG D W_pref X).Adj (Sum.inr t) (Sum.inl z) := by
                rw [← ha2, ← ha2']; exact h22'
              exact h
            have hxVS := hinl_mem x (ha ▸ a.2)
            have hzVS := hinl_mem z (ha2' ▸ a2'.2)
            have hblk : IsBlockage G VG D W_pref X t := mem_blockages_iff.mp hxAdh.1
            rcases hblk.1.2 with ⟨C₀, hC₀VS, hC₀conn, _, hbagSub⟩ | ⟨hbagX, _⟩
            · have hreachC₀ : ∀ w (hwVS : w ∈ VG \ X), w ∈ closedNeigh G VG C₀ →
                  ∃ c₀ : ↥C₀, (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Reachable
                    ⟨w, hwVS⟩ ⟨c₀.1, hC₀VS c₀.2⟩ := by
                intro w hwVS hwCl
                rcases Finset.mem_union.mp hwCl with hwC₀ | hwN
                · exact ⟨⟨w, hwC₀⟩, SimpleGraph.Reachable.refl _⟩
                · obtain ⟨_, _, c₀, hc₀C₀, hwc₀⟩ := mem_openNeigh_iff.mp hwN
                  have hadj_w : (G.induce ((VG \ X : Finset ℕ) : Set ℕ)).Adj
                      ⟨w, hwVS⟩ ⟨c₀, hC₀VS hc₀C₀⟩ := hwc₀.symm
                  exact ⟨⟨c₀, hc₀C₀⟩, hadj_w.reachable⟩
              obtain ⟨cx, hrx⟩ := hreachC₀ x hxVS (hbagSub (D.adhesion_subset_bag t hxAdh.2))
              obtain ⟨cz, hrz⟩ := hreachC₀ z hzVS (hbagSub (D.adhesion_subset_bag t hzAdh.2))
              let embC₀ : G.induce (C₀ : Set ℕ) →g G.induce ((VG \ X : Finset ℕ) : Set ℕ) :=
                ⟨fun w => ⟨w.1, hC₀VS w.2⟩, fun h => h⟩
              have hrcxcz := (hC₀conn.preconnected cx cz).map embC₀
              have hrxz := (hrx.trans hrcxcz).trans hrz.symm
              exact hrxz.trans (ih a2' b rest' hrest'_le z y ha2' hb)
            · exact absurd (hbagX (D.adhesion_subset_bag t hxAdh.2)) (Finset.mem_sdiff.mp hxVS).2

/-- **Claim 4.18** (`[Dyn2023, §4.3]`, `clm:small-neighborhood-of-blocked-component`):
if `D₀` is a connected component of `G - X` with `D₀ ⊆ cmp(t)` for a blockage `t`, then
`N_G(D₀) ⊆ adhesion(t) ∩ X`. -/
theorem claim_4_18 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    {k c : ℕ} {ω : ℕ → ℤ} {X D₀ : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hD₀ : IsConnComp G VG X D₀) {t : V} (ht : t ∈ blockages G VG D W_pref X)
    (hsub : D₀ ⊆ D.component t) :
    openNeigh G VG D₀ ⊆ D.adhesion t ∩ X := by
  intro v hv
  have hvX : v ∈ X := hD₀.openNeigh_subset_X hv
  obtain ⟨hvVG, _, u, huD₀, huv⟩ := mem_openNeigh_iff.mp hv
  have hvNotComp : v ∉ D.component t := fun hvComp =>
    Finset.disjoint_left.mp (lemma_4_13 hD hpref hmin (mem_blockages_iff.mp ht)) hvComp hvX
  have hvAdh : v ∈ D.adhesion t := by
    by_contra hvNotAdh
    have hvout : v ∈ VG \ (D.component t ∪ D.adhesion t) :=
      Finset.mem_sdiff.mpr ⟨hvVG, fun h => by
        rcases Finset.mem_union.mp h with h | h
        · exact hvNotComp h
        · exact hvNotAdh h⟩
    exact D.component_separation hD t u (hsub huD₀) v hvout huv
  exact Finset.mem_inter.mpr ⟨hvAdh, hvX⟩

/-- **Claim 4.19** (`[Dyn2023, §4.3]`, `clm:neighborhoods-contained-in-unblocked`):
if `C_col` is unblocked, `C` is the connected component of `G - X` containing all explored vertices
of `C_col`, and `D₀ ∈ cc(G - X)` with `D₀ ⊆ C_col`, then `N_G(D₀) ⊆ N_G(C)`. -/
theorem claim_4_19 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col C D₀ : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col)
    (hunb : IsUnblocked G VG D W_pref X C_col)
    (hC : IsConnComp G VG X C)
    (hC_expl : ∀ v ∈ C_col, v ∈ exploredVertices G VG D W_pref X → v ∈ C)
    (hD₀ : IsConnComp G VG X D₀) (hD₀sub : D₀ ⊆ C_col) :
    openNeigh G VG D₀ ⊆ openNeigh G VG C := by
  by_cases hEq : D₀ = C
  · rw [hEq]
  · -- First show `D₀` contains no explored vertex (else `D₀ = C`!).
    have hD₀_noE : ∀ x ∈ D₀, x ∉ exploredVertices G VG D W_pref X := by
      intro x hxD₀ hxE
      have hxC : x ∈ C := hC_expl x (hD₀sub hxD₀) hxE
      apply hEq
      ext y
      constructor
      · intro hyD₀
        obtain ⟨p⟩ := hD₀.2.2.1.preconnected ⟨x, hxD₀⟩ ⟨y, hyD₀⟩
        exact mem_of_walk_closed (P := (· ∈ C)) (Q := (· ∈ D₀))
          (fun a b haC _ hbD₀ hab => hC.2.2.2 a haC b (hD₀.1 hbD₀) hab)
          (p.map (SimpleGraph.Embedding.induce _).toHom) hxC
          (fun z hz => RootedTD.mem_pred_of_mem_support_induce p hz)
      · intro hyC
        obtain ⟨p⟩ := hC.2.2.1.preconnected ⟨x, hxC⟩ ⟨y, hyC⟩
        exact mem_of_walk_closed (P := (· ∈ D₀)) (Q := (· ∈ C))
          (fun a b haD₀ _ hbC hab => hD₀.2.2.2 a haD₀ b (hC.1 hbC) hab)
          (p.map (SimpleGraph.Embedding.induce _).toHom) hxD₀
          (fun z hz => RootedTD.mem_pred_of_mem_support_induce p hz)
    -- Pick `d₀ ∈ D₀`; since `d₀` is unexplored, `ξ(d₀) = Sum.inr t` for some blockage `t`,
    -- and connectedness of `D₀` + Lemma 4.14 forces `D₀ ⊆ cmp(t)`!
    obtain ⟨d₀, hd₀D₀⟩ := hD₀.2.1
    obtain ⟨t, htB, hd₀Comp⟩ :=
      (not_mem_exploredVertices_iff hD hpref hne X (hD₀.subset_vg hd₀D₀)).mp (hD₀_noE d₀ hd₀D₀)
    have hD₀_sub_t : D₀ ⊆ D.component t := by
      intro y hyD₀
      obtain ⟨p⟩ := hD₀.2.2.1.preconnected ⟨d₀, hd₀D₀⟩ ⟨y, hyD₀⟩
      have hd₀ξ : compression G VG D W_pref X d₀ = Sum.inr t :=
        compression_of_mem_component hD hpref hne htB hd₀Comp
      have hyξ : compression G VG D W_pref X y = Sum.inr t :=
        mem_of_walk_closed
          (P := fun w => compression G VG D W_pref X w = Sum.inr t)
          (Q := (· ∈ D₀))
          (fun a b haξ haD₀ hbD₀ hab => by
            rcases lemma_4_14 hD hpref hne X (hD₀.subset_vg haD₀) (hD₀.subset_vg hbD₀) hab with heq | hadjH
            · exact heq.symm.trans haξ
            · exfalso
              obtain ⟨t', ht'B, hbComp⟩ :=
                (not_mem_exploredVertices_iff hD hpref hne X (hD₀.subset_vg hbD₀)).mp (hD₀_noE b hbD₀)
              rw [haξ, compression_of_mem_component hD hpref hne ht'B hbComp] at hadjH
              exact hadjH)
          (p.map (SimpleGraph.Embedding.induce _).toHom) hd₀ξ
          (fun z hz => RootedTD.mem_pred_of_mem_support_induce p hz)
      exact ((compression_eq_inr_iff hD hpref hne X (hD₀.subset_vg hyD₀)).mp hyξ).2
    -- By Claim 4.18, `N_G(D₀) ⊆ adhesion(t) ∩ X`.
    have hND₀ : openNeigh G VG D₀ ⊆ D.adhesion t ∩ X := claim_4_18 hD hpref hmin hD₀ htB hD₀_sub_t
    -- Now take a path in `H[K]` from `Sum.inr t` to `Sum.inl u` (for an explored `u ∈ C_col`).
    obtain ⟨u, hucol, huE⟩ := hunb
    rcases hcol with ⟨_, K, hKsub, _, hKconn, _, hKpre⟩
    have htK : Sum.inr t ∈ K := by
      have := ((hKpre d₀).mp (hD₀sub hd₀D₀)).2
      rwa [compression_of_mem_component hD hpref hne htB hd₀Comp] at this
    have huK : Sum.inl u ∈ K := by
      have := ((hKpre u).mp hucol).2
      rwa [compression_of_explored huE] at this
    obtain ⟨p⟩ := hKconn.preconnected ⟨Sum.inr t, htK⟩ ⟨Sum.inl u, huK⟩
    -- The first vertex after `Sum.inr t` along `p` must be `Sum.inl v` with `v ∈ adhesion t ∩ C`!
    have hex_v : ∃ v ∈ D.adhesion t, v ∈ C := by
      cases p with
      | @cons _ w _ htw _ =>
        cases hw : w.1 with
        | inr t' =>
          exfalso
          have h : (explorationGraph G VG D W_pref X).Adj (Sum.inr t) (Sum.inr t') := by
            rw [← hw]; exact htw
          exact h
        | inl v =>
          have hvAdh : v ∈ D.adhesion t := by
            have h : (explorationGraph G VG D W_pref X).Adj (Sum.inr t) (Sum.inl v) := by
              rw [← hw]; exact htw
            exact h.2
          have hvE : v ∈ exploredVertices G VG D W_pref X :=
            adhesion_subset_exploredVertices hpref hne X htB hvAdh
          have hvVG : v ∈ VG := hD.1 t (D.adhesion_subset_bag t hvAdh)
          have hvcol : v ∈ C_col := (hKpre v).mpr ⟨hvVG, by rw [compression_of_explored hvE]; exact hw ▸ w.2⟩
          exact ⟨v, hvAdh, hC_expl v hvcol hvE⟩
    obtain ⟨v, hvAdh, hvC⟩ := hex_v
    -- Since `v ∈ bag t` and `v ∈ C ⊆ VG \ X`, `t` is a component blockage for some connected `C₀ ⊆ VG \ X`
    -- with `bag t ⊆ closedNeigh C₀`. Since `v ∈ closedNeigh C₀` and `v ∈ C`, we get `C₀ ⊆ C`!
    have hblk := mem_blockages_iff.mp htB
    rcases hblk.1.2 with ⟨C₀, hC₀VS, hC₀conn, _, hbagSub⟩ | ⟨hbagX, _⟩
    · have hvCl : v ∈ closedNeigh G VG C₀ := hbagSub (D.adhesion_subset_bag t hvAdh)
      have hex_c₀ : ∃ c₀ ∈ C₀, c₀ ∈ C := by
        rcases Finset.mem_union.mp hvCl with hvC₀ | hvN
        · exact ⟨v, hvC₀, hvC⟩
        · obtain ⟨_, _, c₀, hc₀C₀, hvc₀⟩ := mem_openNeigh_iff.mp hvN
          exact ⟨c₀, hc₀C₀, hC.2.2.2 v hvC c₀ (hC₀VS hc₀C₀) hvc₀.symm⟩
      obtain ⟨c₀, hc₀C₀, hc₀C⟩ := hex_c₀
      have hC₀subC : C₀ ⊆ C := by
        intro z hzC₀
        obtain ⟨pz⟩ := hC₀conn.preconnected ⟨c₀, hc₀C₀⟩ ⟨z, hzC₀⟩
        exact mem_of_walk_closed (P := (· ∈ C)) (Q := (· ∈ C₀))
          (fun a b haC _ hbC₀ hab => hC.2.2.2 a haC b (hC₀VS hbC₀) hab)
          (pz.map (SimpleGraph.Embedding.induce _).toHom) hc₀C
          (fun w hw => RootedTD.mem_pred_of_mem_support_induce pz hw)
      -- Therefore `adhesion(t) ∩ X ⊆ openNeigh C₀ ⊆ openNeigh C`!
      intro x hxND₀
      obtain ⟨hxAdh, hxX⟩ := Finset.mem_inter.mp (hND₀ hxND₀)
      have hxCl : x ∈ closedNeigh G VG C₀ := hbagSub (D.adhesion_subset_bag t hxAdh)
      rcases Finset.mem_union.mp hxCl with hxC₀ | hxNC₀
      · exact absurd hxX (Finset.mem_sdiff.mp (hC₀VS hxC₀)).2
      · obtain ⟨hxVG, _, a, haC₀, hax⟩ := mem_openNeigh_iff.mp hxNC₀
        exact mem_openNeigh_iff.mpr ⟨hxVG, fun hxC => Finset.disjoint_left.mp hC.disjoint_X hxC hxX,
          a, hC₀subC haC₀, hax⟩
    · exact absurd (hbagX (D.adhesion_subset_bag t hvAdh)) (Finset.mem_sdiff.mp (hC.1 hvC)).2

/-- **Lemma 4.16 (unblocked case)** (`[Dyn2023, §4.3]`, `lem:collected-types-description`): if
`C_col` is unblocked, then there exists a connected component `C` of `G - X` containing all explored
vertices of `C_col`, with `C ⊆ C_col` and `N_G(C_col) = N_G(C)`. -/
theorem lemma_4_16_unblocked {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col)
    (hunb : IsUnblocked G VG D W_pref X C_col) :
    ∃ C : Finset ℕ, IsConnComp G VG X C ∧ C ⊆ C_col ∧
      (∀ v ∈ C_col, v ∈ exploredVertices G VG D W_pref X → v ∈ C) ∧
      openNeigh G VG C_col = openNeigh G VG C := by
  obtain ⟨u₀, hu₀col, hu₀E⟩ := hunb
  have hu₀VS : u₀ ∈ VG \ X := hcol.subset_vg_sdiff_X hD hpref hne hmin hu₀col
  let C := connCompOf G VG X u₀
  have hC : IsConnComp G VG X C := connCompOf_isConnComp hu₀VS
  have hu₀C : u₀ ∈ C := mem_connCompOf_iff.mpr ⟨hu₀VS, hu₀VS, SimpleGraph.Reachable.refl _⟩
  have hCsub : C ⊆ C_col := (lemma_4_15 hD hpref hne hmin hcol).2 C hC
    ⟨u₀, Finset.mem_inter.mpr ⟨hu₀C, hu₀col⟩⟩
  have hC_expl : ∀ v ∈ C_col, v ∈ exploredVertices G VG D W_pref X → v ∈ C := fun v hvcol hvE =>
    mem_connCompOf_iff.mpr ⟨hu₀VS, hcol.subset_vg_sdiff_X hD hpref hne hmin hvcol,
      claim_4_17 hD hpref hne hmin hcol hu₀col hvcol hu₀E hvE⟩
  refine ⟨C, hC, hCsub, hC_expl, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxVG, hxNotCol, d, hdCol, hdx⟩ := mem_openNeigh_iff.mp hx
    have hdVS : d ∈ VG \ X := hcol.subset_vg_sdiff_X hD hpref hne hmin hdCol
    let D₀ := connCompOf G VG X d
    have hD₀ : IsConnComp G VG X D₀ := connCompOf_isConnComp hdVS
    have hdD₀ : d ∈ D₀ := mem_connCompOf_iff.mpr ⟨hdVS, hdVS, SimpleGraph.Reachable.refl _⟩
    have hD₀sub : D₀ ⊆ C_col := (lemma_4_15 hD hpref hne hmin hcol).2 D₀ hD₀
      ⟨d, Finset.mem_inter.mpr ⟨hdD₀, hdCol⟩⟩
    have hxND₀ : x ∈ openNeigh G VG D₀ :=
      mem_openNeigh_iff.mpr ⟨hxVG, fun hxD₀ => hxNotCol (hD₀sub hxD₀), d, hdD₀, hdx⟩
    exact claim_4_19 hD hpref hne hmin hcol ⟨u₀, hu₀col, hu₀E⟩ hC hC_expl hD₀ hD₀sub hxND₀
  · intro hx
    obtain ⟨hxVG, _, c₀, hc₀C, hc₀x⟩ := mem_openNeigh_iff.mp hx
    have hxX : x ∈ X := hC.openNeigh_subset_X hx
    have hxNotCol : x ∉ C_col := fun h =>
      (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hD hpref hne hmin h)).2 hxX
    exact mem_openNeigh_iff.mpr ⟨hxVG, hxNotCol, c₀, hCsub hc₀C, hc₀x⟩

/-- **Lemma 4.16 (blocked case)** (`[Dyn2023, §4.3]`, `lem:collected-types-description`): if `C_col`
is blocked, then there exists a unique blockage `t` such that `ξ(v) = Sum.inr t` for all `v ∈ C_col`
(hence `C_col ⊆ cmp(t)`), and `N_G(C_col) ⊆ adhesion(t) ∩ X`. -/
theorem lemma_4_16_blocked {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col)
    (hblk_col : IsBlocked G VG D W_pref X C_col) :
    ∃! t : V, t ∈ blockages G VG D W_pref X ∧
      (∀ v ∈ C_col, compression G VG D W_pref X v = Sum.inr t) ∧
      C_col ⊆ D.component t ∧
      openNeigh G VG C_col ⊆ D.adhesion t ∩ X := by
  have hcolSub := hcol.subset_vg_sdiff_X hD hpref hne hmin
  have hcol415 := (lemma_4_15 hD hpref hne hmin hcol).2
  obtain ⟨u₀, hu₀col⟩ := hcol.1
  have hu₀VG : u₀ ∈ VG := (Finset.mem_sdiff.mp (hcolSub hu₀col)).1
  obtain ⟨t, htB, hu₀Comp⟩ :=
    (not_mem_exploredVertices_iff hD hpref hne X hu₀VG).mp (hblk_col u₀ hu₀col)
  rcases hcol with ⟨_, K, hKsub, _, hKconn, _, hKpre⟩
  -- Every vertex of `K` must be `Sum.inr t`: since `C_col` is blocked, `K` cannot contain any
  -- `Sum.inl v` (otherwise `v ∈ C_col` would be explored!), and `Sum.inr` vertices are independent!
  have hK_eq : ∀ z ∈ K, z = Sum.inr t := by
    have htK : Sum.inr t ∈ K := by
      have := ((hKpre u₀).mp hu₀col).2
      rwa [compression_of_mem_component hD hpref hne htB hu₀Comp] at this
    intro z hzK
    obtain ⟨p⟩ := hKconn.preconnected ⟨Sum.inr t, htK⟩ ⟨z, hzK⟩
    cases p with
    | nil => rfl
    | @cons _ w _ htw _ =>
      exfalso
      cases hw : w.1 with
      | inr t' =>
        have h : (explorationGraph G VG D W_pref X).Adj (Sum.inr t) (Sum.inr t') := by
          rw [← hw]; exact htw
        exact h
      | inl v =>
        have hvAdh : v ∈ D.adhesion t := by
          have h : (explorationGraph G VG D W_pref X).Adj (Sum.inr t) (Sum.inl v) := by
            rw [← hw]; exact htw
          exact h.2
        have hvE : v ∈ exploredVertices G VG D W_pref X :=
          adhesion_subset_exploredVertices hpref hne X htB hvAdh
        have hvVG : v ∈ VG := hD.1 t (D.adhesion_subset_bag t hvAdh)
        have hvcol : v ∈ C_col := (hKpre v).mpr ⟨hvVG, by rw [compression_of_explored hvE]; exact hw ▸ w.2⟩
        exact hblk_col v hvcol hvE
  have hall_ξ : ∀ v ∈ C_col, compression G VG D W_pref X v = Sum.inr t := fun v hv =>
    hK_eq _ ((hKpre v).mp hv).2
  have hsub_comp : C_col ⊆ D.component t := fun v hv =>
    ((compression_eq_inr_iff hD hpref hne X ((hKpre v).mp hv).1).mp (hall_ξ v hv)).2
  have hNsub : openNeigh G VG C_col ⊆ D.adhesion t ∩ X := by
    intro x hx
    obtain ⟨hxVG, hxNotCol, d, hdCol, hdx⟩ := mem_openNeigh_iff.mp hx
    have hdVS : d ∈ VG \ X := hcolSub hdCol
    let D₀ := connCompOf G VG X d
    have hD₀ : IsConnComp G VG X D₀ := connCompOf_isConnComp hdVS
    have hdD₀ : d ∈ D₀ := mem_connCompOf_iff.mpr ⟨hdVS, hdVS, SimpleGraph.Reachable.refl _⟩
    have hD₀sub : D₀ ⊆ C_col := hcol415 D₀ hD₀
      ⟨d, Finset.mem_inter.mpr ⟨hdD₀, hdCol⟩⟩
    have hxND₀ : x ∈ openNeigh G VG D₀ :=
      mem_openNeigh_iff.mpr ⟨hxVG, fun hxD₀ => hxNotCol (hD₀sub hxD₀), d, hdD₀, hdx⟩
    exact claim_4_18 hD hpref hmin hD₀ htB (hD₀sub.trans hsub_comp) hxND₀
  refine ⟨t, ⟨htB, hall_ξ, hsub_comp, hNsub⟩, fun t' ⟨_, hall', _, _⟩ => ?_⟩
  exact (Sum.inr.inj ((hall_ξ u₀ hu₀col).symm.trans (hall' u₀ hu₀col))).symm

/-- **Lemma 4.20** (`[Dyn2023, §4.3]`, `lem:collected-neigh-clique`):
for every collected component `C_col`, `N_G(C_col)` is a clique in `torso_G(X)`. -/
theorem lemma_4_20 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col)
    {u v : ℕ} (hu : u ∈ openNeigh G VG C_col) (hv : v ∈ openNeigh G VG C_col) (hne_uv : u ≠ v) :
    (torso G VG X).Adj u v := by
  by_cases hunb : IsUnblocked G VG D W_pref X C_col
  · obtain ⟨C, hC, _, _, hNeq⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
    rw [hNeq] at hu hv
    exact lemma_4_9 hC.subset_vg hC.disjoint_X hC.2.2.1 hu hv
      (hC.openNeigh_subset_X hu) (hC.openNeigh_subset_X hv) hne_uv
  · have hblk_col : IsBlocked G VG D W_pref X C_col := fun w hw hwE => hunb ⟨w, hw, hwE⟩
    obtain ⟨t, ⟨htB, _, _, hNsub⟩, _⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
    obtain ⟨huAdh, huX⟩ := Finset.mem_inter.mp (hNsub hu)
    obtain ⟨hvAdh, hvX⟩ := Finset.mem_inter.mp (hNsub hv)
    obtain ⟨p, hp⟩ := lemma_4_12 hD (mem_blockages_iff.mp htB)
      (D.adhesion_subset_bag t huAdh) (D.adhesion_subset_bag t hvAdh)
    exact ⟨hne_uv, huX, hvX, p, hp⟩

/-! ## Home bags and Lemmas 4.21–4.22 (`[Dyn2023, §4.3]`) -/

/-- `t` is the **home bag** of a collected component `C_col` (`[Dyn2023, §4.3]`):
* if `C_col` is unblocked: `D.bag t` contains an explored vertex in `C_col`, and `t` is an ancestor
  of every node whose bag contains an explored vertex in `C_col` (equivalently, the unique
  shallowest such node);
* if `C_col` is blocked: `t` is the unique blockage with `ξ(C_col) = {t}`. -/
def IsHomeBag (G : SimpleGraph ℕ) (VG : Finset ℕ) (D : RootedTD V)
    (W_pref : Finset V) (X C_col : Finset ℕ) (t : V) : Prop :=
  (IsUnblocked G VG D W_pref X C_col ∧
    (∃ v ∈ C_col, v ∈ exploredVertices G VG D W_pref X ∧ v ∈ D.bag t) ∧
    (∀ s : V, (∃ v ∈ C_col, v ∈ exploredVertices G VG D W_pref X ∧ v ∈ D.bag s) →
      D.tree.Ancestor t s)) ∨
  (IsBlocked G VG D W_pref X C_col ∧
    t ∈ blockages G VG D W_pref X ∧
    ∀ v ∈ C_col, compression G VG D W_pref X v = Sum.inr t)

/-- Helper: for any nonempty connected `C ⊆ VG`, the nodes of `D` whose bag meets `C` have a
unique shallowest node `t` (which is an ancestor of every node whose bag meets `C`). -/
private lemma exists_shallowest_bag_meeting_connected
    {G : SimpleGraph ℕ} {VG C : Finset ℕ} {D : RootedTD V} (hD : D.IsRootedTD G VG)
    (hCVG : C ⊆ VG) (hCne : C.Nonempty) (hCconn : (G.induce (C : Set ℕ)).Connected) :
    ∃ t : V, (∃ v ∈ C, v ∈ D.bag t) ∧
      ∀ s : V, (∃ v ∈ C, v ∈ D.bag s) → D.tree.Ancestor t s := by
  classical
  let M : Finset V := Finset.univ.filter fun s : V => ∃ v ∈ C, v ∈ D.bag s
  have hMne : M.Nonempty := by
    obtain ⟨v, hvC⟩ := hCne
    obtain ⟨s, hvs⟩ := hD.2.1 v (hCVG hvC)
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, v, hvC, hvs⟩⟩
  obtain ⟨t, htM, htmin⟩ := Finset.exists_min_image M D.tree.depth hMne
  obtain ⟨u, huC, hut⟩ := (Finset.mem_filter.mp htM).2
  refine ⟨t, ⟨u, huC, hut⟩, fun s ⟨v, hvC, hvs⟩ => ?_⟩
  -- `lca t s` meets the walk in `C` from `u` to `v` (by `walk_meets_bag_lca`), so `lca t s ∈ M`!
  obtain ⟨p⟩ := hCconn.preconnected ⟨u, huC⟩ ⟨v, hvC⟩
  let q : G.Walk u v := p.map (SimpleGraph.Embedding.induce _).toHom
  have hqVG : ∀ w ∈ q.support, w ∈ VG := fun w hw => hCVG (RootedTD.mem_pred_of_mem_support_induce p hw)
  obtain ⟨w, hwq, hwlca⟩ := walk_meets_bag_lca hD q hqVG hut hvs
  have hlcaM : D.tree.lca t s ∈ M :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, RootedTD.mem_pred_of_mem_support_induce p hwq, hwlca⟩
  have hd_le : D.tree.depth t ≤ D.tree.depth (D.tree.lca t s) := htmin _ hlcaM
  have hanc_t : D.tree.Ancestor (D.tree.lca t s) t := D.tree.lca_ancestor_left t s
  have hd_ge : D.tree.depth (D.tree.lca t s) ≤ D.tree.depth t := D.tree.depth_le_of_ancestor hanc_t
  have heq : D.tree.lca t s = t := D.tree.eq_of_ancestor_of_depth_eq hanc_t (by omega)
  exact heq ▸ D.tree.lca_ancestor_right t s

/-- Every collected component has a **unique** home bag (`[Dyn2023, §4.3]`). -/
theorem exists_unique_homeBag {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col) :
    ∃! t : V, IsHomeBag G VG D W_pref X C_col t := by
  by_cases hunb : IsUnblocked G VG D W_pref X C_col
  · obtain ⟨C, hC, hCsub, hC_expl, _⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
    obtain ⟨t, ⟨u, huC, hut⟩, ht_anc⟩ :=
      exists_shallowest_bag_meeting_connected hD hC.subset_vg hC.2.1 hC.2.2.1
    -- Since `C_col` is unblocked, pick an explored `v₀ ∈ C_col`; then `v₀ ∈ C`, so `t` is an
    -- ancestor of some explored node `s₀`, hence `t ∈ exploration`, hence `u ∈ D.bag t` is explored!
    obtain ⟨v₀, hv₀col, hv₀E⟩ := hunb
    obtain ⟨s₀, hs₀E, hv₀s₀⟩ := (D.mem_bags_iff).mp hv₀E
    have hts₀ : D.tree.Ancestor t s₀ := ht_anc s₀ ⟨v₀, hC_expl v₀ hv₀col hv₀E, hv₀s₀⟩
    have htE : t ∈ exploration G VG D W_pref X :=
      D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D W_pref X) hs₀E hts₀
    have huE : u ∈ exploredVertices G VG D W_pref X := (D.mem_bags_iff).mpr ⟨t, htE, hut⟩
    have htHome : IsHomeBag G VG D W_pref X C_col t := Or.inl
      ⟨⟨v₀, hv₀col, hv₀E⟩, ⟨u, hCsub huC, huE, hut⟩, fun s ⟨v, hvcol, hvE, hvs⟩ =>
        ht_anc s ⟨v, hC_expl v hvcol hvE, hvs⟩⟩
    refine ⟨t, htHome, fun t' ht' => ?_⟩
    rcases ht' with ⟨_, hex', hall'⟩ | ⟨hblk', _, _⟩
    · exact D.tree.ancestor_antisymm (hall' t ⟨u, hCsub huC, huE, hut⟩)
        (ht_anc t' (let ⟨v, hvcol, hvE, hvt'⟩ := hex'; ⟨v, hC_expl v hvcol hvE, hvt'⟩))
    · exact absurd hv₀E (hblk' v₀ hv₀col)
  · have hblk_col : IsBlocked G VG D W_pref X C_col := fun w hw hwE => hunb ⟨w, hw, hwE⟩
    obtain ⟨t, ⟨htB, hall_ξ, _, _⟩, huniq⟩ := lemma_4_16_blocked hD hpref hne hmin hcol hblk_col
    refine ⟨t, Or.inr ⟨hblk_col, htB, hall_ξ⟩, fun t' ht' => ?_⟩
    rcases ht' with ⟨hunb', _, _⟩ | ⟨_, ht'B, hall'⟩
    · exact absurd hunb' hunb
    · obtain ⟨u₀, hu₀col⟩ := hcol.1
      exact (Sum.inr.inj ((hall_ξ u₀ hu₀col).symm.trans (hall' u₀ hu₀col))).symm

/-- **Lemma 4.21** (`[Dyn2023, §4.3]`, `lem:unblocked-home-bags`):
if `C_col` is unblocked and `t` is its home bag, then `t ∈ Exploration(T_pref, X) \ T_pref` and
`|N_G(C_col)| < |bag(t)|`. -/
theorem lemma_4_21 {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : RootedTD V}
    (hD : D.IsRootedTD G VG) {W_pref : Finset V} (hpref : D.tree.IsPrefix W_pref)
    (hne : W_pref.Nonempty) {k c : ℕ} {ω : ℕ → ℤ} {X C_col : Finset ℕ}
    (hmin : IsWeightMinimal G VG D W_pref k c ω X)
    (hcol : IsCollectedComp G VG D W_pref X C_col)
    (hunb : IsUnblocked G VG D W_pref X C_col) {t : V}
    (ht : IsHomeBag G VG D W_pref X C_col t) :
    t ∈ exploration G VG D W_pref X \ W_pref ∧
    (openNeigh G VG C_col).card < (D.bag t).card := by
  rcases ht with ⟨_, ⟨u, hucol, huE, hut⟩, ht_anc⟩ | ⟨hblk_col, _, _⟩
  · -- Part 1: `t ∈ exploration \ W_pref`.
    obtain ⟨s₀, hs₀E, hus₀⟩ := (D.mem_bags_iff).mp huE
    have hts₀ : D.tree.Ancestor t s₀ := ht_anc s₀ ⟨u, hucol, huE, hus₀⟩
    have htE : t ∈ exploration G VG D W_pref X :=
      D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D W_pref X) hs₀E hts₀
    have htNotW : t ∉ W_pref := fun htW => by
      have huW : u ∈ D.bags W_pref := (D.mem_bags_iff).mpr ⟨t, htW, hut⟩
      have huX : u ∈ X := hmin.1.1 huW
      exact (Finset.mem_sdiff.mp (hcol.subset_vg_sdiff_X hD hpref hne hmin hucol)).2 huX
    refine ⟨Finset.mem_sdiff.mpr ⟨htE, htNotW⟩, ?_⟩
    -- Part 2: `|N_G(C_col)| < |D.bag t|` via Lemma 4.16 + Lemma 4.7.
    obtain ⟨C, hC, hCsub, hC_expl, hNeq⟩ := lemma_4_16_unblocked hD hpref hne hmin hcol hunb
    rw [hNeq]
    -- Show `t` is an ancestor of EVERY node `s` whose bag meets `C` (`C ⊆ cmp(t)`!).
    have huC : u ∈ C := hC_expl u hucol huE
    have ht_anc_C : ∀ s : V, ∀ v ∈ C, v ∈ D.bag s → D.tree.Ancestor t s := by
      intro s v hvC hvs
      -- `lca t s` meets `C` (by `walk_meets_bag_lca`), and `lca t s ∈ exploration` (ancestor of `t`)!
      obtain ⟨p⟩ := hC.2.2.1.preconnected ⟨u, huC⟩ ⟨v, hvC⟩
      let q : G.Walk u v := p.map (SimpleGraph.Embedding.induce _).toHom
      have hqVG : ∀ w ∈ q.support, w ∈ VG := fun w hw =>
        hC.subset_vg (RootedTD.mem_pred_of_mem_support_induce p hw)
      obtain ⟨w, hwq, hwlca⟩ := walk_meets_bag_lca hD q hqVG hut hvs
      have hlcaE : D.tree.lca t s ∈ exploration G VG D W_pref X :=
        D.tree.ancestor_mem_of_isPrefix (exploration_isPrefix G VG D W_pref X) htE
          (D.tree.lca_ancestor_left t s)
      have hwC : w ∈ C := RootedTD.mem_pred_of_mem_support_induce p hwq
      have hwE : w ∈ exploredVertices G VG D W_pref X := (D.mem_bags_iff).mpr ⟨_, hlcaE, hwlca⟩
      have htlca : D.tree.Ancestor t (D.tree.lca t s) := ht_anc _ ⟨w, hCsub hwC, hwE, hwlca⟩
      exact D.tree.ancestor_trans htlca (D.tree.lca_ancestor_right t s)
    -- Therefore `C ∩ D.adhesion t = ∅` (if `v ∈ C ∩ adhesion t`, then `v ∈ bag(parent t)`,
    -- giving `Ancestor t (parent t)`, impossible!).
    have hdisj_C_adh : Disjoint C (D.adhesion t) := by
      rw [Finset.disjoint_left]
      intro v hvC hvAdh
      cases htp : D.tree.parent t with
      | none => unfold RootedTD.adhesion at hvAdh; rw [htp] at hvAdh; exact Finset.notMem_empty v hvAdh
      | some p =>
        unfold RootedTD.adhesion at hvAdh
        rw [htp] at hvAdh
        have hvp : v ∈ D.bag p := (Finset.mem_inter.mp hvAdh).2
        have htp_anc := ht_anc_C p v hvC hvp
        have h1 := D.tree.depth_le_of_ancestor htp_anc
        have h2 := D.tree.depth_eq_succ_of_parent htp
        omega
    -- Hence `C ⊆ D.component t`, and `N_G(C) ⊆ D.component t ∪ D.adhesion t`!
    have hC_sub_comp : C ⊆ D.component t := fun v hvC => by
      obtain ⟨s, hvs⟩ := hD.2.1 v (hC.subset_vg hvC)
      exact (D.mem_component_iff).mpr
        ⟨⟨s, ht_anc_C s v hvC hvs, hvs⟩, Finset.disjoint_left.mp hdisj_C_adh hvC⟩
    have hNC_sub : openNeigh G VG C ⊆ D.component t ∪ D.adhesion t := by
      intro x hx
      obtain ⟨hxVG, _, a, haC, hax⟩ := mem_openNeigh_iff.mp hx
      by_contra hnot
      exact D.component_separation hD t a (hC_sub_comp haC) x (Finset.mem_sdiff.mpr ⟨hxVG, hnot⟩) hax
    -- And `D.bags W_pref` is disjoint from `D.component t` (since `t ∉ W_pref` and `W_pref` is a prefix!).
    have hW_disj_comp : Disjoint (D.bags W_pref) (D.component t) := by
      rw [Finset.disjoint_left]
      intro v hvW hvComp
      obtain ⟨s, hsW, hvs⟩ := (D.mem_bags_iff).mp hvW
      have hts : D.tree.Ancestor t s := D.ancestor_of_mem_component hD hvComp hvs
      exact htNotW (D.tree.ancestor_mem_of_isPrefix hpref hsW hts)
    -- Therefore `D.adhesion t` is an `(N_G(C), D.bags W_pref)`-separator in `G[VG]`!
    have hadh_sep : ∀ a ∈ openNeigh G VG C, ∀ b ∈ D.bags W_pref, ∀ p : G.Walk a b,
        (∀ w ∈ p.support, w ∈ VG) → ∃ w ∈ p.support, w ∈ D.adhesion t := by
      intro a ha b hb p hpVG
      rcases Finset.mem_union.mp (hNC_sub ha) with haComp | haAdh
      · exact walk_meets_adhesion_of_mem_component_and_out hD t p hpVG haComp
          (Finset.disjoint_left.mp hW_disj_comp hb)
      · exact ⟨a, p.start_mem_support, haAdh⟩
    have hadh_VG : D.adhesion t ⊆ VG := (D.adhesion_subset_bag t).trans (hD.1 t)
    -- By Closure Linkedness Lemma (Lemma 4.7), `|N_G(C)| ≤ |D.adhesion t|`!
    have hlinked := lemma_4_7 hD hpref hmin hC (D.adhesion t) hadh_VG hadh_sep
    have hle_adh : (openNeigh G VG C).card ≤ (D.adhesion t).card := by
      rcases hlinked with h | ⟨h, _⟩ <;> omega
    -- Since `u ∈ D.bag t` and `u ∈ C` (`u ∉ D.adhesion t`), `D.adhesion t ⊂ D.bag t` strictly!
    have hssub : D.adhesion t ⊂ D.bag t :=
      Finset.ssubset_iff_of_subset (D.adhesion_subset_bag t) |>.mpr
        ⟨u, hut, Finset.disjoint_left.mp hdisj_C_adh huC⟩
    have hlt := Finset.card_lt_card hssub
    omega
  · obtain ⟨u, hucol, huE⟩ := hunb
    exact absurd huE (hblk_col u hucol)

end Exploration

end MinorDecomp.Dyn
