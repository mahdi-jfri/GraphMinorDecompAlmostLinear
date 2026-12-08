module

public import MinorDecomp.Flpsz.Section9Basic
import MinorDecomp.Flpsz.Section9Flat
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import MinorDecomp.Wram.FastArithHook

/-!
# Section 10 of `[FLPSZ]`: Workspaces, Grid Partitions, and Planar Separation

This file formalizes Section 10 of `[FLPSZ]` (Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi,
*Hitting Topological Minors is FPT*, `arXiv:1904.02944v2`, Definitions 10.1–10.2 and Observation
10.1, pp. 48–49), together with the planar cycle-separation engine on `PlaneGraph` used throughout
Sections 10–11:

* **Planar separation engine**:
  - `PlaneGraph.realCycle_of_cycleVerts`: lifting a simple vertex cycle (`3 ≤ L.length`) in `Γ.adj`
    to a real flag cycle `C` (`Γ.IsRealCycle C`).
  - `PlaneGraph.faceStep_along_boundsOuterFace`: when `Γ.BoundsOuterFace C` (`3 ≤ C.length`), the
    outer face boundary walk `(τ₁τ₀)^k z₀` tracks `C` with `C.length ≤ faceLength z₀`.
  - `PlaneGraph.no_alternating_boundsOuterFace`: no two disjoint connected subsets of `Γ` alternate
    along the boundary cycle of the outer face.
  - `PlaneGraph.not_both_inStrictInner_of_alternating` and
    `PlaneGraph.not_both_inStrictOuter_of_alternating`: two disjoint connected subgraphs avoiding a
    real cycle `C` and attaching to `C` in alternating cyclic order `i₁ < j₁ < i₂ < j₂` cannot lie
    on the same side of `C`.
* **Grid partitions and workspaces (Definitions 10.1–10.2)**:
  - `GridPartition Γ a b`: combinatorial `a × b`-noose grid in a `PlaneGraph` `Γ` (pairwise
    disjoint, nonempty, connected cells with grid adjacencies, corner `(0, 0)` on `Γ.outerFace`,
    and unassigned vertices reaching `Γ.outerFace` outside the interior `(a - 2) × (b - 2)` block).
  - `GridPartition.exists_rectCycle_separates`: every interior rectangle `[r₁, r₂] × [c₁, c₂]`
    (`r₁ + 2 ≤ r₂`, `c₁ + 2 ≤ c₂`) has a real perimeter cycle `C` placing all strictly interior
    cells in `Γ.InStrictInner C` and all exterior cells and unassigned vertices outside
    `Γ.InClosedInner C`.
  - `Workspace Γ q`: a `q`-workspace defined as
    the interior `q × q` sub-block of an ambient `(q + 4) × (q + 4)` `GridPartition` (a 2-cell
    collar, which rules out outer chords between boundary cells in Observation 10.1, as in
    the apex-or-folio step of Lemma 14.1 of the main paper).
* **Observation 10.1 and workspace separation**:
  - `observation_10_1`: every edge of `Γ` incident to a vertex in `W.cell i j` goes either to a
    cell `(i', j')` with `|i - i'| ≤ 1` and `|j - j'| ≤ 1`, or (when `i ∈ {0, q - 1}` or
    `j ∈ {0, q - 1}`) to a vertex outside `W.verts`.
  - `Workspace.exists_concentric_of_nested_rects`: nested sub-rectangles yield a `Γ.IsConcentric`
    sequence of real cycles.
  - `Workspace.exists_orientedColumn`, `Workspace.exists_orientedRow`: existence of oriented
    column/row paths.
  - `Workspace.column_separates`, `Workspace.row_separates`: any path through column `c` from row
    `0` to row `q - 1` intersects every walk staying in `W.verts` and rows `0 < r < q - 1` from a
    column `< c` to a column `> c` (and dually for rows).
-/

namespace MinorDecomp

private theorem walk_mem_support_append_iff {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) {x : V} :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · cases q with
      | nil =>
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h
        exact Or.inl (h ▸ SimpleGraph.Walk.end_mem_support p)
      | cons _ _ =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inl (SimpleGraph.Walk.end_mem_support p)
        · exact Or.inr (by simpa using h)

/-! ## Part 1: Universal planar separation engine on `PlaneGraph` -/

namespace PlaneGraph

/-- Lift a simple vertex cycle `L` (`3 ≤ L.length`, `L.Nodup`, cyclic edges in `Γ.adj`) to a real
flag cycle `C` in `Γ` with matching length and vertex labels. -/
public theorem realCycle_of_cycleVerts (Γ : PlaneGraph) (L : List ℕ)
    (hlen : 3 ≤ L.length) (hnodup : L.Nodup)
    (hadj : ∀ i : Fin L.length,
      Γ.adj.Adj (L[i.1]'i.2) (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ C : List (Fin Γ.map.F),
      Γ.IsRealCycle C ∧
      ∃ hClen : C.length = L.length,
        (∀ (i : ℕ) (hi : i < L.length),
          Γ.map.lab (C[i]'(hClen.symm ▸ hi)) = some (L[i]'hi)) ∧
        (∀ v, Γ.OnCycleVert C v ↔ v ∈ L) := by
  classical
  have hpick : ∀ i : Fin L.length, ∃ z : Fin Γ.map.F,
      Γ.map.real z = true ∧
      Γ.map.lab z = some (L[i.1]'i.2) ∧
      Γ.map.lab (Γ.map.t0 z) = some (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))) :=
    fun i => hadj i
  let f : Fin L.length → Fin Γ.map.F := fun i => Classical.choose (hpick i)
  have hf_spec : ∀ i : Fin L.length,
      Γ.map.real (f i) = true ∧
      Γ.map.lab (f i) = some (L[i.1]'i.2) ∧
      Γ.map.lab (Γ.map.t0 (f i)) = some (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))) :=
    fun i => Classical.choose_spec (hpick i)
  let C : List (Fin Γ.map.F) := (List.finRange L.length).map f
  have hClen : C.length = L.length := by simp [C]
  have hCget : ∀ (i : ℕ) (hi : i < L.length),
      C[i]'(hClen.symm ▸ hi) = f ⟨i, hi⟩ := by
    intro i hi
    simp [C]
  have hnodup_inj := List.nodup_iff_injective_getElem.mp hnodup
  have hC_cyc : Γ.map.toMap.IsCycle C := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i j hij hsame
      have hi : i.1 < L.length := hClen ▸ i.2
      have hj : j.1 < L.length := hClen ▸ j.2
      have hlab := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hsame
      change Γ.map.lab (C[i.1]'i.2) = Γ.map.lab (C[j.1]'j.2) at hlab
      rw [hCget i.1 hi, hCget j.1 hj, (hf_spec ⟨i.1, hi⟩).2.1, (hf_spec ⟨j.1, hj⟩).2.1] at hlab
      have hval : L[i.1]'hi = L[j.1]'hj := Option.some.inj hlab
      have hfin : (⟨i.1, hi⟩ : Fin L.length) = ⟨j.1, hj⟩ := hnodup_inj hval
      exact hij (Fin.ext (Fin.mk.inj hfin))
    · intro i j hij hse
      have hi : i.1 < L.length := hClen ▸ i.2
      have hj : j.1 < L.length := hClen ▸ j.2
      have hM := Γ.map_valid.1.1
      change Γ.map.toMap.SameEdge (C[i.1]'i.2) (C[j.1]'j.2) at hse
      rw [hCget i.1 hi, hCget j.1 hj] at hse
      have hlab_t2 : ∀ z : Fin Γ.map.F, Γ.map.lab (Γ.map.t2 z) = Γ.map.lab z :=
        fun z => (Γ.map_valid.1.2.1 z).2
      have hlab_t02 : ∀ z : Fin Γ.map.F, Γ.map.lab (Γ.map.t0 (Γ.map.t2 z)) = Γ.map.lab (Γ.map.t0 z) := by
        intro z; rw [hM.t0_t2]; exact hlab_t2 (Γ.map.t0 z)
      have hi_mod : (i.1 + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
      have hj_mod : (j.1 + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
      rcases (Γ.map.toMap.sameEdge_iff hM).mp hse with h | h | h | h
      · have hlab : Γ.map.lab (f ⟨j.1, hj⟩) = Γ.map.lab (f ⟨i.1, hi⟩) := congrArg Γ.map.lab h
        rw [(hf_spec ⟨j.1, hj⟩).2.1, (hf_spec ⟨i.1, hi⟩).2.1] at hlab
        have hfin : (⟨j.1, hj⟩ : Fin L.length) = ⟨i.1, hi⟩ := hnodup_inj (Option.some.inj hlab)
        exact hij (Fin.ext (Fin.mk.inj hfin).symm)
      · have h1 : Γ.map.lab (f ⟨j.1, hj⟩) = Γ.map.lab (Γ.map.t0 (f ⟨i.1, hi⟩)) := congrArg Γ.map.lab h
        have h2 : Γ.map.lab (Γ.map.t0 (f ⟨j.1, hj⟩)) = Γ.map.lab (f ⟨i.1, hi⟩) := by
          rw [h, hM.t0_t0]
        rw [(hf_spec ⟨j.1, hj⟩).2.1, (hf_spec ⟨i.1, hi⟩).2.2] at h1
        rw [(hf_spec ⟨j.1, hj⟩).2.2, (hf_spec ⟨i.1, hi⟩).2.1] at h2
        have heq1 : j.1 = (i.1 + 1) % L.length :=
          Fin.mk.inj (hnodup_inj (a₁ := ⟨j.1, hj⟩) (a₂ := ⟨(i.1 + 1) % L.length, hi_mod⟩) (Option.some.inj h1))
        have heq2 : (j.1 + 1) % L.length = i.1 :=
          Fin.mk.inj (hnodup_inj (a₁ := ⟨(j.1 + 1) % L.length, hj_mod⟩) (a₂ := ⟨i.1, hi⟩) (Option.some.inj h2))
        by_cases hi1 : i.1 + 1 < L.length <;> by_cases hj1 : j.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hi1] at heq1; rw [Nat.mod_eq_of_lt hj1] at heq2; omega
        · have hj_eq : j.1 + 1 = L.length := by omega
          rw [Nat.mod_eq_of_lt hi1] at heq1; rw [hj_eq, Nat.mod_self] at heq2; omega
        · have hi_eq : i.1 + 1 = L.length := by omega
          rw [hi_eq, Nat.mod_self] at heq1; rw [Nat.mod_eq_of_lt hj1] at heq2; omega
        · have hi_eq : i.1 + 1 = L.length := by omega
          have hj_eq : j.1 + 1 = L.length := by omega
          rw [hi_eq, Nat.mod_self] at heq1; rw [hj_eq, Nat.mod_self] at heq2; omega
      · have hlab : Γ.map.lab (f ⟨j.1, hj⟩) = Γ.map.lab (f ⟨i.1, hi⟩) := by
          rw [h, hlab_t2]
        rw [(hf_spec ⟨j.1, hj⟩).2.1, (hf_spec ⟨i.1, hi⟩).2.1] at hlab
        have hfin : (⟨j.1, hj⟩ : Fin L.length) = ⟨i.1, hi⟩ := hnodup_inj (Option.some.inj hlab)
        exact hij (Fin.ext (Fin.mk.inj hfin).symm)
      · have h1 : Γ.map.lab (f ⟨j.1, hj⟩) = Γ.map.lab (Γ.map.t0 (f ⟨i.1, hi⟩)) := by
          rw [h, hlab_t02]
        have h2 : Γ.map.lab (Γ.map.t0 (f ⟨j.1, hj⟩)) = Γ.map.lab (f ⟨i.1, hi⟩) := by
          rw [h, hM.t0_t0, hlab_t2]
        rw [(hf_spec ⟨j.1, hj⟩).2.1, (hf_spec ⟨i.1, hi⟩).2.2] at h1
        rw [(hf_spec ⟨j.1, hj⟩).2.2, (hf_spec ⟨i.1, hi⟩).2.1] at h2
        have heq1 : j.1 = (i.1 + 1) % L.length :=
          Fin.mk.inj (hnodup_inj (a₁ := ⟨j.1, hj⟩) (a₂ := ⟨(i.1 + 1) % L.length, hi_mod⟩) (Option.some.inj h1))
        have heq2 : (j.1 + 1) % L.length = i.1 :=
          Fin.mk.inj (hnodup_inj (a₁ := ⟨(j.1 + 1) % L.length, hj_mod⟩) (a₂ := ⟨i.1, hi⟩) (Option.some.inj h2))
        by_cases hi1 : i.1 + 1 < L.length <;> by_cases hj1 : j.1 + 1 < L.length
        · rw [Nat.mod_eq_of_lt hi1] at heq1; rw [Nat.mod_eq_of_lt hj1] at heq2; omega
        · have hj_eq : j.1 + 1 = L.length := by omega
          rw [Nat.mod_eq_of_lt hi1] at heq1; rw [hj_eq, Nat.mod_self] at heq2; omega
        · have hi_eq : i.1 + 1 = L.length := by omega
          rw [hi_eq, Nat.mod_self] at heq1; rw [Nat.mod_eq_of_lt hj1] at heq2; omega
        · have hi_eq : i.1 + 1 = L.length := by omega
          have hj_eq : j.1 + 1 = L.length := by omega
          rw [hi_eq, Nat.mod_self] at heq1; rw [hj_eq, Nat.mod_self] at heq2; omega
    · intro i
      have hi : i.1 < L.length := hClen ▸ i.2
      have hmod : (i.1 + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
      change Γ.map.toMap.SameVertex (Γ.map.t0 (C[i.1]'i.2))
        (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)))
      rw [hCget i.1 hi]
      have hget' : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos i)) = f ⟨(i.1 + 1) % L.length, hmod⟩ := by
        simpa only [hClen] using hCget ((i.1 + 1) % L.length) hmod
      rw [hget']
      exact Γ.map_valid.1.2.2 _ _ (L[(i.1 + 1) % L.length]'hmod)
        (hf_spec ⟨i.1, hi⟩).2.2 (hf_spec ⟨(i.1 + 1) % L.length, hmod⟩).2.1
  refine ⟨C, ⟨hC_cyc, fun c hc => ?_⟩, hClen, fun i hi => ?_, fun v => ?_⟩
  · rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
    exact (hf_spec i).1
  · rw [hCget i hi]; exact (hf_spec ⟨i, hi⟩).2.1
  · constructor
    · rintro ⟨c, hc, hlab⟩
      rcases List.mem_map.mp hc with ⟨i, _, rfl⟩
      have heq := Option.some.inj ((hf_spec i).2.1.symm.trans hlab)
      rw [← heq]
      exact List.getElem_mem i.2
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
      exact ⟨C[i]'(hClen.symm ▸ hi), List.getElem_mem _, by rw [hCget i hi]; exact (hf_spec ⟨i, hi⟩).2.1⟩

/-- If `Γ.BoundsOuterFace C` with `3 ≤ C.length`, there is a flag `z₀` of `Γ.outerFace` whose
`faceStep`-orbit tracks `C` forward (`Γ.map.lab (faceStep^[k] z₀) = Γ.map.lab (C[k % C.length])`)
and has `C.length ≤ faceLength z₀`. -/
public theorem faceStep_along_boundsOuterFace (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hb : Γ.BoundsOuterFace C) (h3 : 3 ≤ C.length) :
    ∃ z₀ : Fin Γ.map.F,
      Γ.map.toMap.SameFace Γ.outerFace z₀ ∧
      C.length ≤ Γ.map.toMap.faceLength z₀ ∧
      ∀ k : ℕ, Γ.map.lab (Γ.map.toMap.faceStep^[k] z₀) =
        Γ.map.lab (C[k % C.length]'(Nat.mod_lt _ (by omega))) := by
  let M := Γ.map.toMap
  have hM : M.IsClosed := Γ.map_valid.1.1
  have hC := hb.1.1
  have hpos : 0 < C.length := by omega
  -- Helper: if `z` is forward on `C[i]` (`z = C[i] ∨ z = t2 C[i]`) and in `Γ.outerFace`,
  -- then `faceStep z` is forward on `C[(i + 1) % C.length]`.
  have hstep_fwd : ∀ (i : ℕ) (hi : i < C.length) (z : Fin Γ.map.F),
      M.SameFace Γ.outerFace z →
      (z = C[i]'hi ∨ z = M.t2 (C[i]'hi)) →
      M.faceStep z = C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) ∨
      M.faceStep z = M.t2 (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)) := by
    intro i hi z hsf hfwd
    let y := M.faceStep z
    have hsf_y : M.SameFace Γ.outerFace y := hsf.trans (M.sameFace_faceStep_iterate z 1)
    have hon_y : M.OnCycle C y := hb.2 y hsf_y
    have ht0z_sv : M.SameVertex (M.t0 z) (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)) := by
      rcases hfwd with rfl | rfl
      · exact hC.2.2.2 ⟨i, hi⟩
      · have ht02 : M.SameVertex (M.t0 (M.t2 (C[i]'hi))) (M.t0 (C[i]'hi)) := by
          rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm
        exact ht02.trans (hC.2.2.2 ⟨i, hi⟩)
    have hy_sv : M.SameVertex y (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)) :=
      (M.sameVertex_t1 (M.t0 z)).symm.trans ht0z_sv
    -- `y` cannot lie on edge `C[i]`: otherwise `t1 (t0 z) = t2 (t0 z)` (pendant vertex),
    -- contradicting that `C[(i+1)%L]` is at the same vertex on a distinct edge!
    have hy_not_ei : ¬ M.SameEdge (C[i]'hi) y := by
      intro hse_i
      have hse_z : M.SameEdge (C[i]'hi) z := by
        rcases hfwd with rfl | rfl
        · exact M.sameEdge_refl _
        · exact M.sameEdge_t2 _
      have hse_t0z_y : M.SameEdge (M.t0 z) y :=
        (M.sameEdge_t0 z).symm.trans (hse_z.symm.trans hse_i)
      have hne_end : ¬ M.SameVertex z (M.t0 z) := by
        intro hsv
        have hsv_c : M.SameVertex (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)) := by
          have hz_c : M.SameVertex (C[i]'hi) z := by
            rcases hfwd with rfl | rfl
            · exact M.sameVertex_refl _
            · exact M.sameVertex_t2 _
          exact hz_c.trans (hsv.trans ht0z_sv)
        have hne_idx : (⟨i, hi⟩ : Fin C.length) ≠ ⟨(i + 1) % C.length, Nat.mod_lt _ hpos⟩ := by
          intro h; have hv : i = (i + 1) % C.length := Fin.mk.inj h
          by_cases hlt : i + 1 < C.length
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have : i + 1 = C.length := by omega
            rw [this, Nat.mod_self] at hv; omega
        exact hC.2.1 ⟨i, hi⟩ ⟨(i + 1) % C.length, Nat.mod_lt _ hpos⟩ hne_idx hsv_c
      have ht1_eq_t2 : M.t1 (M.t0 z) = M.t2 (M.t0 z) := by
        rcases (M.sameEdge_iff hM).mp hse_t0z_y with h | h | h | h
        · exact absurd h (hM.t1_ne (M.t0 z))
        · exfalso; rw [hM.t0_t0] at h; dsimp only [y, Map.faceStep] at h
          exact hne_end ((M.sameVertex_t1 (M.t0 z)).trans (by rw [h])).symm
        · exact h
        · exfalso; rw [hM.t0_t2, hM.t0_t0] at h; dsimp only [y, Map.faceStep] at h
          have h1 : M.SameVertex (M.t0 z) (M.t2 z) := (M.sameVertex_t1 (M.t0 z)).trans (by rw [h])
          exact hne_end ((M.sameVertex_t2 z).trans h1.symm)
      -- Every flag at vertex `t0 z` is `t0 z` or `t2 (t0 z)`, so `C[(i+1)%L]` has `SameEdge (t0 z)`!
      have hc_next_mem : C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) = M.t0 z ∨
          C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) = M.t2 (M.t0 z) :=
        Map.sameVertex_of_t1_eq_t2 hM ht1_eq_t2 ht0z_sv
      have hse_next : M.SameEdge (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)) := by
        rcases hc_next_mem with h | h
        · rw [h]; exact hse_z.trans (M.sameEdge_t0 z)
        · rw [h]; exact hse_z.trans ((M.sameEdge_t0 z).trans (M.sameEdge_t2 (M.t0 z)))
      have hne_idx : (⟨i, hi⟩ : Fin C.length) ≠ ⟨(i + 1) % C.length, Nat.mod_lt _ hpos⟩ := by
        intro h; have hv : i = (i + 1) % C.length := Fin.mk.inj h
        by_cases hlt : i + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : i + 1 = C.length := by omega
          rw [this, Nat.mod_self] at hv; omega
      exact hC.2.2.1 ⟨i, hi⟩ ⟨(i + 1) % C.length, Nat.mod_lt _ hpos⟩ hne_idx hse_next
    -- Since `OnCycle C y`, `y` lies on some edge `C[j]` with `j ≠ i`.
    rcases hon_y with ⟨c, hc, hse_cy⟩
    rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
    have hij : j ≠ i := fun h => hy_not_ei (h ▸ hse_cy)
    let next := (i + 1) % C.length
    have hnext : next < C.length := Nat.mod_lt _ hpos
    have hmod_inj : (j + 1) % C.length = (i + 1) % C.length → j = i := by
      intro hmod
      by_cases hj1 : j + 1 < C.length <;> by_cases hi1 : i + 1 < C.length
      · rw [Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hi1] at hmod; omega
      · have hi_eq : i + 1 = C.length := by omega
        rw [Nat.mod_eq_of_lt hj1, hi_eq, Nat.mod_self] at hmod; omega
      · have hj_eq : j + 1 = C.length := by omega
        rw [hj_eq, Nat.mod_self, Nat.mod_eq_of_lt hi1] at hmod; omega
      · omega
    rcases (M.sameEdge_iff hM).mp hse_cy with h | h | h | h
    · have hsv_jn : M.SameVertex (C[j]'hj) (C[next]'hnext) := h ▸ hy_sv
      have hjn : j = next := by
        by_contra hne
        exact hC.2.1 ⟨j, hj⟩ ⟨next, hnext⟩ (fun h => hne (Fin.mk.inj h)) hsv_jn
      left; subst hjn; exact h
    · have hsv_j1n : M.SameVertex (C[(j + 1) % C.length]'(Nat.mod_lt _ hpos)) (C[next]'hnext) :=
        (hC.2.2.2 ⟨j, hj⟩).symm.trans (h ▸ hy_sv)
      have hj1n : (j + 1) % C.length = next := by
        by_contra hne
        exact hC.2.1 ⟨(j + 1) % C.length, Nat.mod_lt _ hpos⟩ ⟨next, hnext⟩
          (fun h => hne (Fin.mk.inj h)) hsv_j1n
      exact absurd (hmod_inj hj1n) hij
    · have hsv_jn : M.SameVertex (C[j]'hj) (C[next]'hnext) :=
        (M.sameVertex_t2 _).trans (h ▸ hy_sv)
      have hjn : j = next := by
        by_contra hne
        exact hC.2.1 ⟨j, hj⟩ ⟨next, hnext⟩ (fun h => hne (Fin.mk.inj h)) hsv_jn
      right; subst hjn; exact h
    · have ht02 : M.SameVertex (M.t0 (M.t2 (C[j]'hj))) (M.t0 (C[j]'hj)) := by
        rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm
      have hsv_j1n : M.SameVertex (C[(j + 1) % C.length]'(Nat.mod_lt _ hpos)) (C[next]'hnext) :=
        (hC.2.2.2 ⟨j, hj⟩).symm.trans (ht02.symm.trans (h ▸ hy_sv))
      have hj1n : (j + 1) % C.length = next := by
        by_contra hne
        exact hC.2.1 ⟨(j + 1) % C.length, Nat.mod_lt _ hpos⟩ ⟨next, hnext⟩
          (fun h => hne (Fin.mk.inj h)) hsv_j1n
      exact absurd (hmod_inj hj1n) hij
  -- Start from `Γ.outerFace`, find `i₀` with `SameEdge (C[i₀]) Γ.outerFace`, and orient forward via `t0` if needed.
  rcases hb.2 Γ.outerFace (M.sameFace_refl _) with ⟨c₀, hc₀, hse₀⟩
  rcases List.mem_iff_getElem.mp hc₀ with ⟨i₀, hi₀, rfl⟩
  have hex_z1 : ∃ z₁ : Fin Γ.map.F, M.SameFace Γ.outerFace z₁ ∧
      (z₁ = C[i₀]'hi₀ ∨ z₁ = M.t2 (C[i₀]'hi₀)) := by
    rcases (M.sameEdge_iff hM).mp hse₀ with h | h | h | h
    · exact ⟨Γ.outerFace, M.sameFace_refl _, Or.inl h⟩
    · exact ⟨M.t0 Γ.outerFace, M.sameFace_t0 _, Or.inl (by rw [h, hM.t0_t0])⟩
    · exact ⟨Γ.outerFace, M.sameFace_refl _, Or.inr h⟩
    · exact ⟨M.t0 Γ.outerFace, M.sameFace_t0 _, Or.inr (by rw [h, hM.t0_t0])⟩
  obtain ⟨z₁, hsf₁, hfwd₁⟩ := hex_z1
  -- By induction, `faceStep^[k] z₁` is forward on `C[(i₀ + k) % C.length]`.
  have htrack : ∀ k : ℕ,
      M.faceStep^[k] z₁ = C[(i₀ + k) % C.length]'(Nat.mod_lt _ hpos) ∨
      M.faceStep^[k] z₁ = M.t2 (C[(i₀ + k) % C.length]'(Nat.mod_lt _ hpos)) := by
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.add_zero]
      have hm : i₀ % C.length = i₀ := Nat.mod_eq_of_lt hi₀
      simpa only [hm] using hfwd₁
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hsf_k : M.SameFace Γ.outerFace (M.faceStep^[k] z₁) :=
        hsf₁.trans (M.sameFace_faceStep_iterate z₁ k)
      have hnxt := hstep_fwd ((i₀ + k) % C.length) (Nat.mod_lt _ hpos) (M.faceStep^[k] z₁) hsf_k ih
      have hmod : ((i₀ + k) % C.length + 1) % C.length = (i₀ + (k + 1)) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      simpa only [hmod] using hnxt
  -- Shift by `s = (C.length - i₀) % C.length` so we start at `C[0]`.
  let s := (C.length - i₀) % C.length
  let z₀ := M.faceStep^[s] z₁
  have hsf₀ : M.SameFace Γ.outerFace z₀ := hsf₁.trans (M.sameFace_faceStep_iterate z₁ s)
  have htrack₀ : ∀ k : ℕ,
      M.faceStep^[k] z₀ = C[k % C.length]'(Nat.mod_lt _ hpos) ∨
      M.faceStep^[k] z₀ = M.t2 (C[k % C.length]'(Nat.mod_lt _ hpos)) := by
    intro k
    dsimp only [z₀]
    rw [← Function.iterate_add_apply]
    have hmod : (i₀ + (k + s)) % C.length = k % C.length := by
      have h1 : (i₀ + s) % C.length = 0 := by
        dsimp only [s]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (le_of_lt hi₀), Nat.mod_self]
      rw [show i₀ + (k + s) = k + (i₀ + s) by omega, Nat.add_mod, h1, Nat.add_zero, Nat.mod_mod]
    simpa only [hmod] using htrack (k + s)
  have hlab₀ : ∀ k : ℕ, Γ.map.lab (M.faceStep^[k] z₀) =
      Γ.map.lab (C[k % C.length]'(Nat.mod_lt _ hpos)) := by
    intro k
    rcases htrack₀ k with h | h
    · rw [h]
    · rw [h]; exact (Γ.map_valid.1.2.1 _).2
  have hfl_ge : C.length ≤ M.faceLength z₀ := by
    by_contra hlt
    push Not at hlt
    have hfl_pos : 0 < M.faceLength z₀ := hM.faceLength_pos z₀
    have hper : M.faceStep^[M.faceLength z₀] z₀ = z₀ := M.faceStep_iterate_faceLength z₀
    have hsv_per : M.SameVertex (C[M.faceLength z₀ % C.length]'(Nat.mod_lt _ hpos)) (C[0]'hpos) := by
      have hz0_c0 : M.SameVertex z₀ (C[0]'hpos) := by
        rcases htrack₀ 0 with h | h
        · rw [Function.iterate_zero, id_eq] at h
          have : 0 % C.length = 0 := Nat.zero_mod _
          simpa only [this] using (h ▸ M.sameVertex_refl _)
        · rw [Function.iterate_zero, id_eq] at h
          have : 0 % C.length = 0 := Nat.zero_mod _
          have h' : z₀ = M.t2 (C[0]'hpos) := by simpa only [this] using h
          rw [h']; exact (M.sameVertex_t2 _).symm
      rcases htrack₀ (M.faceLength z₀) with h | h
      · rw [hper] at h; rw [← h]; exact hz0_c0
      · rw [hper] at h; exact (M.sameVertex_t2 _).trans (h ▸ hz0_c0)
    have hmod_fl : M.faceLength z₀ % C.length = M.faceLength z₀ := Nat.mod_eq_of_lt hlt
    have hne : (⟨M.faceLength z₀ % C.length, Nat.mod_lt _ hpos⟩ : Fin C.length) ≠ ⟨0, hpos⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    exact hC.2.1 _ _ hne hsv_per
  exact ⟨z₀, hsf₀, hfl_ge, hlab₀⟩

/-- No alternating contacts along the outer face boundary cycle of a `PlaneGraph`. -/
public theorem no_alternating_boundsOuterFace (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hb : Γ.BoundsOuterFace C) (h3 : 3 ≤ C.length)
    {S₁ S₂ : Set ℕ} (hdisj : Disjoint S₁ S₂)
    (hS₁ : ∀ u ∈ S₁, ∀ v ∈ S₁, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ S₁)
    (hS₂ : ∀ u ∈ S₂, ∀ v ∈ S₂, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ S₂)
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : j₁ < i₂) (h3' : i₂ < j₂) (h4 : j₂ < C.length)
    {v₁ w₁ v₂ w₂ : ℕ}
    (hv₁ : Γ.map.lab (C[i₁]'(by omega)) = some v₁) (hv₁S : v₁ ∈ S₁)
    (hw₁ : Γ.map.lab (C[j₁]'(by omega)) = some w₁) (hw₁S : w₁ ∈ S₂)
    (hv₂ : Γ.map.lab (C[i₂]'(by omega)) = some v₂) (hv₂S : v₂ ∈ S₁)
    (hw₂ : Γ.map.lab (C[j₂]'(by omega)) = some w₂) (hw₂S : w₂ ∈ S₂) : False := by
  let M := Γ.map.toMap
  have hM : M.IsClosed := Γ.map_valid.1.1
  obtain ⟨z₀, _, hfl_ge, hlab₀⟩ := Γ.faceStep_along_boundsOuterFace hb h3
  -- Lift `S₁, S₂` to vertex sets of `Quot M.vStep`.
  let K₁ : Set (Quot M.vStep) := {q | ∃ u ∈ S₁, ∃ f : Fin Γ.map.F, Quot.mk M.vStep f = q ∧ Γ.map.lab f = some u}
  let K₂ : Set (Quot M.vStep) := {q | ∃ u ∈ S₂, ∃ f : Fin Γ.map.F, Quot.mk M.vStep f = q ∧ Γ.map.lab f = some u}
  have hKdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    rintro q ⟨u₁, hu₁, f₁, rfl, hlab₁⟩ ⟨u₂, hu₂, f₂, hq, hlab₂⟩
    have heq_lab := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 hq
    have hu_eq : u₁ = u₂ := Option.some.inj (hlab₁.symm.trans (heq_lab.symm.trans hlab₂))
    exact Set.disjoint_left.mp hdisj hu₁ (hu_eq ▸ hu₂)
  have hlift_walk : ∀ (S : Set ℕ) {a b : ℕ} (w : Γ.adj.Walk a b),
      (∀ x ∈ w.support, x ∈ S) →
      ∀ (fa fb : Fin Γ.map.F), Γ.map.lab fa = some a → Γ.map.lab fb = some b →
      ∃ wm : M.graph.Walk (Quot.mk M.vStep fa) (Quot.mk M.vStep fb),
        ∀ q ∈ wm.support, ∃ u ∈ S, ∃ f : Fin Γ.map.F, Quot.mk M.vStep f = q ∧ Γ.map.lab f = some u := by
    intro S a b w
    induction w with
    | @nil a₀ =>
      intro hS fa fb hfa hfb
      have hq : Quot.mk M.vStep fa = Quot.mk M.vStep fb := Γ.map_valid.1.2.2 fa fb a₀ hfa hfb
      refine ⟨SimpleGraph.Walk.nil.copy rfl hq, fun q hqm => ?_⟩
      rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil, List.mem_singleton] at hqm
      exact ⟨a₀, hS a₀ (SimpleGraph.Walk.start_mem_support _), fa, hqm.symm, hfa⟩
    | @cons p r t hpr rest ih =>
      intro hS fa ft hfa hft
      have hne_adj : p ≠ r := Γ.adj.ne_of_adj hpr
      rcases hpr with ⟨e, _, hep, her⟩
      have hq_pe : Quot.mk M.vStep fa = Quot.mk M.vStep e := Γ.map_valid.1.2.2 fa e p hfa hep
      have hne_pr : Quot.mk M.vStep fa ≠ Quot.mk M.vStep (M.t0 e) := by
        intro heq
        have hlab := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 heq
        rw [hfa, her] at hlab
        exact hne_adj (Option.some.inj hlab)
      have hadj_m : M.graph.Adj (Quot.mk M.vStep fa) (Quot.mk M.vStep (M.t0 e)) :=
        ⟨hne_pr, e, Or.inl ⟨hq_pe.symm, rfl⟩⟩
      obtain ⟨wm, hwm⟩ := ih (fun x hx => hS x (List.mem_cons_of_mem p hx)) (M.t0 e) ft her hft
      refine ⟨SimpleGraph.Walk.cons hadj_m wm, fun q hq => ?_⟩
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨p, hS p (SimpleGraph.Walk.start_mem_support _), fa, rfl, hfa⟩
      · exact hwm q hq
  have hKconn : ∀ (S : Set ℕ),
      (∀ u ∈ S, ∀ v ∈ S, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ S) →
      ∀ q₁ ∈ {q | ∃ u ∈ S, ∃ f : Fin Γ.map.F, Quot.mk M.vStep f = q ∧ Γ.map.lab f = some u},
      ∀ q₂ ∈ {q | ∃ u ∈ S, ∃ f : Fin Γ.map.F, Quot.mk M.vStep f = q ∧ Γ.map.lab f = some u},
      ∃ wm : M.graph.Walk q₁ q₂,
        ∀ q ∈ wm.support, q ∈ {q | ∃ u ∈ S, ∃ f : Fin Γ.map.F, Quot.mk M.vStep f = q ∧ Γ.map.lab f = some u} := by
    rintro S hS _ ⟨u₁, hu₁, f₁, rfl, hf₁⟩ _ ⟨u₂, hu₂, f₂, rfl, hf₂⟩
    obtain ⟨w, hw⟩ := hS u₁ hu₁ u₂ hu₂
    exact hlift_walk S w hw f₁ f₂ hf₁ hf₂
  have hmk_mem : ∀ (k : ℕ) (hk : k < C.length) (v : ℕ) (S : Set ℕ),
      Γ.map.lab (C[k]'hk) = some v → v ∈ S →
      Quot.mk M.vStep (M.faceStep^[k] z₀) ∈
        {q | ∃ u ∈ S, ∃ f : Fin Γ.map.F, Quot.mk M.vStep f = q ∧ Γ.map.lab f = some u} := by
    intro k hk v S hlab hvS
    refine ⟨v, hvS, M.faceStep^[k] z₀, rfl, ?_⟩
    rw [hlab₀ k]
    have hmod : k % C.length = k := Nat.mod_eq_of_lt hk
    simpa only [hmod] using hlab
  have hj₂_lt : j₂ < M.faceLength z₀ := lt_of_lt_of_le h4 hfl_ge
  exact Map.no_alternating_contacts hM Γ.map_sphere z₀ hKdisj
    (hKconn S₁ hS₁) (hKconn S₂ hS₂) h1 h2 h3' hj₂_lt
    (hmk_mem i₁ (by omega) v₁ S₁ hv₁ hv₁S)
    (hmk_mem j₁ (by omega) w₁ S₂ hw₁ hw₁S)
    (hmk_mem i₂ (by omega) v₂ S₁ hv₂ hv₂S)
    (hmk_mem j₂ (by omega) w₂ S₂ hw₂ hw₂S)

/-- A walk in `Γ.adj` avoiding the vertices of a cycle `C` preserves `InStrictInner C`. -/
public theorem inStrictInner_iff_of_walk_avoiding (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.map.toMap.IsCycle C) {u v : ℕ} (w : Γ.adj.Walk u v)
    (havoid : ∀ x ∈ w.support, ¬ Γ.OnCycleVert C x) :
    Γ.InStrictInner C u ↔ Γ.InStrictInner C v := by
  induction w with
  | nil => exact Iff.rfl
  | @cons a b c hab rest ih =>
    have hstep : Γ.InStrictInner C a ↔ Γ.InStrictInner C b := by
      constructor
      · intro ha
        rcases Γ.adj_closedInner_of_strictInner hC ha hab with hbC | hbIn
        · exact absurd hbC (havoid b (List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support _)))
        · exact hbIn
      · intro hb
        rcases Γ.adj_closedInner_of_strictInner hC hb hab.symm with haC | haIn
        · exact absurd haC (havoid a (SimpleGraph.Walk.start_mem_support _))
        · exact haIn
    exact hstep.trans (ih fun x hx => havoid x (List.mem_cons_of_mem a hx))

/-- Two disjoint connected sets avoiding a real cycle `C` (`3 ≤ C.length`) and attaching to `C` at
indices `i₁ < j₁ < i₂ < j₂ < C.length` cannot both lie in `Γ.InStrictInner C`. -/
public theorem not_both_inStrictInner_of_alternating (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) (h3 : 3 ≤ C.length)
    {K₁ K₂ : Set ℕ} (hdisj : Disjoint K₁ K₂)
    (hav₁ : ∀ x ∈ K₁, ¬ Γ.OnCycleVert C x)
    (hav₂ : ∀ x ∈ K₂, ¬ Γ.OnCycleVert C x)
    (hK₁ : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ K₁)
    (hK₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ K₂)
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : j₁ < i₂) (h3' : i₂ < j₂) (h4 : j₂ < C.length)
    {v₁ w₁ v₂ w₂ : ℕ}
    (hv₁ : Γ.map.lab (C[i₁]'(by omega)) = some v₁)
    (hw₁ : Γ.map.lab (C[j₁]'(by omega)) = some w₁)
    (hv₂ : Γ.map.lab (C[i₂]'(by omega)) = some v₂)
    (hw₂ : Γ.map.lab (C[j₂]'(by omega)) = some w₂)
    (ha₁ : ∃ u ∈ K₁, Γ.adj.Adj u v₁)
    (ha₂ : ∃ u ∈ K₁, Γ.adj.Adj u v₂)
    (hb₁ : ∃ u ∈ K₂, Γ.adj.Adj u w₁)
    (hb₂ : ∃ u ∈ K₂, Γ.adj.Adj u w₂)
    (hin₁ : ∃ u ∈ K₁, Γ.InStrictInner C u)
    (hin₂ : ∃ u ∈ K₂, Γ.InStrictInner C u) : False := by
  -- Every vertex of `K₁` and `K₂` lies in `Γ.InStrictInner C`.
  have hall₁ : ∀ x ∈ K₁, Γ.InStrictInner C x := by
    rcases hin₁ with ⟨u₀, hu₀, hin₀⟩
    intro x hx
    obtain ⟨w, hw⟩ := hK₁ u₀ hu₀ x hx
    exact (Γ.inStrictInner_iff_of_walk_avoiding hC.1 w (fun z hz => hav₁ z (hw z hz))).mp hin₀
  have hall₂ : ∀ x ∈ K₂, Γ.InStrictInner C x := by
    rcases hin₂ with ⟨u₀, hu₀, hin₀⟩
    intro x hx
    obtain ⟨w, hw⟩ := hK₂ u₀ hu₀ x hx
    exact (Γ.inStrictInner_iff_of_walk_avoiding hC.1 w (fun z hz => hav₂ z (hw z hz))).mp hin₀
  -- Restrict `Γ` to the closed inner face of `C`.
  obtain ⟨Γ', C', _, _, hadj_in, _, _, _, _, _, _, hbounds', hC'len, hC'lab⟩ :=
    Γ.restrictToCycle_full hC
  -- Build `S₁ = K₁ ∪ {v₁, v₂}` and `S₂ = K₂ ∪ {w₁, w₂}`.
  let S₁ : Set ℕ := K₁ ∪ {v₁, v₂}
  let S₂ : Set ℕ := K₂ ∪ {w₁, w₂}
  have honC : ∀ (k : ℕ) (hk : k < C.length) (x : ℕ), Γ.map.lab (C[k]'hk) = some x → Γ.OnCycleVert C x :=
    fun k hk x hx => ⟨C[k]'hk, List.getElem_mem hk, hx⟩
  have hne_idx : ∀ (a b : ℕ) (ha : a < C.length) (hb : b < C.length) (x : ℕ),
      a ≠ b → Γ.map.lab (C[a]'ha) = some x → Γ.map.lab (C[b]'hb) = some x → False := by
    intro a b ha hb x hab hla hlb
    have hsv := Γ.map_valid.1.2.2 (C[a]'ha) (C[b]'hb) x hla hlb
    exact hC.1.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Fin.val h)) hsv
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases hx1 with hx1 | (hx1 | hx1)
    · rcases hx2 with hx2 | (hx2 | hx2)
      · exact Set.disjoint_left.mp hdisj hx1 hx2
      · exact hav₁ _ hx1 (hx2 ▸ honC j₁ (by omega) _ hw₁)
      · exact hav₁ _ hx1 (hx2 ▸ honC j₂ (by omega) _ hw₂)
    · rcases hx2 with hx2 | (hx2 | hx2)
      · exact hav₂ _ hx2 (hx1 ▸ honC i₁ (by omega) _ hv₁)
      · exact hne_idx i₁ j₁ (by omega) (by omega) v₁ (by omega) hv₁ ((hx1.symm.trans hx2) ▸ hw₁)
      · exact hne_idx i₁ j₂ (by omega) (by omega) v₁ (by omega) hv₁ ((hx1.symm.trans hx2) ▸ hw₂)
    · rcases hx2 with hx2 | (hx2 | hx2)
      · exact hav₂ _ hx2 (hx1 ▸ honC i₂ (by omega) _ hv₂)
      · exact hne_idx i₂ j₁ (by omega) (by omega) v₂ (by omega) hv₂ ((hx1.symm.trans hx2) ▸ hw₁)
      · exact hne_idx i₂ j₂ (by omega) (by omega) v₂ (by omega) hv₂ ((hx1.symm.trans hx2) ▸ hw₂)
  -- Helper: lift any walk in `Γ.adj` staying in `K` (where `K ⊆ InStrictInner C`) into `Γ'.adj`.
  have hlift_K : ∀ (K : Set ℕ), (∀ x ∈ K, Γ.InStrictInner C x) →
      ∀ {a b : ℕ} (w : Γ.adj.Walk a b), (∀ x ∈ w.support, x ∈ K) →
      ∃ w' : Γ'.adj.Walk a b, w'.support = w.support := by
    intro K hKin a b w
    induction w with
    | nil => intro _; exact ⟨.nil, rfl⟩
    | @cons p r t hpr rest ih =>
      intro hw
      have hpK : p ∈ K := hw p (SimpleGraph.Walk.start_mem_support _)
      have hpr' : Γ'.adj.Adj p r := hadj_in p r hpr (Or.inl (hKin p hpK))
      obtain ⟨w', hw'⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem p hx))
      exact ⟨.cons hpr' w', by simp [hw']⟩
  -- Prove connectivity of `S₁` and `S₂` in `Γ'.adj`.
  have hconn_ext : ∀ (K : Set ℕ) (p q : ℕ),
      (∀ x ∈ K, Γ.InStrictInner C x) →
      (∀ u ∈ K, ∀ v ∈ K, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ K) →
      (∃ u ∈ K, Γ.adj.Adj u p) → (∃ u ∈ K, Γ.adj.Adj u q) →
      ∀ x ∈ K ∪ {p, q}, ∀ y ∈ K ∪ {p, q},
        ∃ w' : Γ'.adj.Walk x y, ∀ z ∈ w'.support, z ∈ K ∪ {p, q} := by
    intro K p q hKin hKconn ⟨up, hup, hadj_p⟩ ⟨uq, huq, hadj_q⟩
    have hto : ∀ x ∈ K ∪ {p, q},
        ∃ w' : Γ'.adj.Walk x up, ∀ z ∈ w'.support, z ∈ K ∪ {p, q} := by
      intro x hx
      rcases hx with hxK | (hx | hx)
      · obtain ⟨w, hw⟩ := hKconn x hxK up hup
        obtain ⟨w', hw'⟩ := hlift_K K hKin w hw
        exact ⟨w', fun z hz => Or.inl (hw z (hw' ▸ hz))⟩
      · have hp' : Γ'.adj.Adj p up := hadj_in p up hadj_p.symm (Or.inr (hKin up hup))
        have hpx : x = p := hx
        subst hpx
        refine ⟨.cons hp' .nil, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hup
      · have hq' : Γ'.adj.Adj q uq := hadj_in q uq hadj_q.symm (Or.inr (hKin uq huq))
        have hqx : x = q := hx
        subst hqx
        obtain ⟨w, hw⟩ := hKconn uq huq up hup
        obtain ⟨w', hw'⟩ := hlift_K K hKin w hw
        refine ⟨.cons hq' w', fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (hw z (hw' ▸ hz))
    intro x hx y hy
    obtain ⟨wx, hwx⟩ := hto x hx
    obtain ⟨wy, hwy⟩ := hto y hy
    refine ⟨wx.append wy.reverse, fun z hz => ?_⟩
    rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
    · exact hwx z h1
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
      exact hwy z h2
  exact Γ'.no_alternating_boundsOuterFace hbounds' (by omega) hSdisj
    (hconn_ext K₁ v₁ v₂ hall₁ hK₁ ha₁ ha₂)
    (hconn_ext K₂ w₁ w₂ hall₂ hK₂ hb₁ hb₂)
    h1 h2 h3' (by omega)
    ((hC'lab i₁ (by omega)).trans hv₁) (Or.inr (Or.inl rfl))
    ((hC'lab j₁ (by omega)).trans hw₁) (Or.inr (Or.inl rfl))
    ((hC'lab i₂ (by omega)).trans hv₂) (Or.inr (Or.inr rfl))
    ((hC'lab j₂ (by omega)).trans hw₂) (Or.inr (Or.inr rfl))

/-- Dual of `not_both_inStrictInner_of_alternating`: two disjoint connected sets avoiding a real
cycle `C` (`3 ≤ C.length`) and attaching to `C` in alternating order cannot both lie in the strict
exterior of `C` (`v ∈ Γ.verts ∧ ¬ Γ.InClosedInner C v`). -/
public theorem not_both_inStrictOuter_of_alternating (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.IsRealCycle C) (h3 : 3 ≤ C.length)
    {K₁ K₂ : Set ℕ} (hdisj : Disjoint K₁ K₂)
    (hav₁ : ∀ x ∈ K₁, ¬ Γ.OnCycleVert C x)
    (hav₂ : ∀ x ∈ K₂, ¬ Γ.OnCycleVert C x)
    (hK₁ : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ K₁)
    (hK₂ : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ K₂)
    {i₁ j₁ i₂ j₂ : ℕ} (h1 : i₁ < j₁) (h2 : j₁ < i₂) (h3' : i₂ < j₂) (h4 : j₂ < C.length)
    {v₁ w₁ v₂ w₂ : ℕ}
    (hv₁ : Γ.map.lab (C[i₁]'(by omega)) = some v₁)
    (hw₁ : Γ.map.lab (C[j₁]'(by omega)) = some w₁)
    (hv₂ : Γ.map.lab (C[i₂]'(by omega)) = some v₂)
    (hw₂ : Γ.map.lab (C[j₂]'(by omega)) = some w₂)
    (ha₁ : ∃ u ∈ K₁, Γ.adj.Adj u v₁)
    (ha₂ : ∃ u ∈ K₁, Γ.adj.Adj u v₂)
    (hb₁ : ∃ u ∈ K₂, Γ.adj.Adj u w₁)
    (hb₂ : ∃ u ∈ K₂, Γ.adj.Adj u w₂)
    (hout₁ : ∃ u ∈ K₁, u ∈ Γ.verts ∧ ¬ Γ.InClosedInner C u)
    (hout₂ : ∃ u ∈ K₂, u ∈ Γ.verts ∧ ¬ Γ.InClosedInner C u) : False := by
  classical
  let M := Γ.map.toMap
  have hM : M.IsClosed := Γ.map_valid.1.1
  let c₀ : Fin Γ.map.F := C[0]'(by omega)
  have hc₀_mem : c₀ ∈ C := List.getElem_mem (by omega)
  have htwo := Map.cycle_two_sides hM Γ.map_sphere hC.1
  let f_in : Fin Γ.map.F := if M.SameFaceSide C Γ.outerFace c₀ then M.t2 c₀ else c₀
  have hf_opp : ¬ M.SameFaceSide C Γ.outerFace f_in := by
    dsimp only [f_in]; split_ifs with h
    · intro h2; exact htwo.2.1 c₀ hc₀_mem (Relation.EqvGen.trans _ _ _ h.symm h2)
    · exact h
  -- Flip the outer face of `Γ` to `f_in`.
  let Γ_flip : PlaneGraph :=
    { map := Γ.map
      outerFace := f_in
      map_valid := Γ.map_valid
      map_sphere := Γ.map_sphere }
  have hflip_in : ∀ u, u ∈ Γ.verts → ¬ Γ.InClosedInner C u → Γ_flip.InStrictInner C u := by
    intro u huV hout
    have hu_node : Γ.HasVert u := (Γ.mem_verts_iff u).mp huV
    have hu_notC : ¬ Γ.OnCycleVert C u := fun h => hout (Or.inl h)
    rcases hu_node with ⟨x, hlab⟩
    have hx_side : M.SameFaceSide C Γ.outerFace x := by
      by_contra hns
      exact hout (Or.inr ⟨⟨x, hlab⟩, hu_notC, x, hlab, hns⟩)
    refine ⟨⟨x, hlab⟩, hu_notC, x, hlab, fun hside_f => ?_⟩
    exact hf_opp (Relation.EqvGen.trans _ _ _ hx_side hside_f.symm)
  rcases hout₁ with ⟨u₁, hu₁K, hu₁V, hu₁Out⟩
  rcases hout₂ with ⟨u₂, hu₂K, hu₂V, hu₂Out⟩
  exact Γ_flip.not_both_inStrictInner_of_alternating hC h3 hdisj hav₁ hav₂ hK₁ hK₂
    h1 h2 h3' h4 hv₁ hw₁ hv₂ hw₂ ha₁ ha₂ hb₁ hb₂
    ⟨u₁, hu₁K, hflip_in u₁ hu₁V hu₁Out⟩ ⟨u₂, hu₂K, hflip_in u₂ hu₂V hu₂Out⟩

/-- Any two vertices in `Γ.verts` avoiding `C` that are connected by a walk avoiding `C` either
both lie in `InStrictInner C` or neither lies in `InClosedInner C`. -/
public theorem not_inClosedInner_iff_of_walk_avoiding (Γ : PlaneGraph) {C : List (Fin Γ.map.F)}
    (hC : Γ.map.toMap.IsCycle C) {u v : ℕ} (w : Γ.adj.Walk u v)
    (havoid : ∀ x ∈ w.support, ¬ Γ.OnCycleVert C x) :
    ¬ Γ.InClosedInner C u ↔ ¬ Γ.InClosedInner C v := by
  have hu : ¬ Γ.OnCycleVert C u := havoid u (SimpleGraph.Walk.start_mem_support w)
  have hv : ¬ Γ.OnCycleVert C v := havoid v (SimpleGraph.Walk.end_mem_support w)
  have hiff := Γ.inStrictInner_iff_of_walk_avoiding hC w havoid
  constructor
  · intro h hcl; exact h (Or.inr (hiff.mpr (hcl.resolve_left hv)))
  · intro h hcl; exact h (Or.inr (hiff.mp (hcl.resolve_left hu)))

end PlaneGraph

/-! ## Part 2: `GridPartition` (Definition 10.1) and `rectCycle_separates` -/

@[expose] public section

/-- Grid adjacency of two pairs `(r₁, c₁)` and `(r₂, c₂)`: Manhattan distance `1`. -/
def CellGridAdj {a b : ℕ} (p₁ p₂ : Fin a × Fin b) : Prop :=
  Int.natAbs ((p₁.1.1 : ℤ) - p₂.1.1) + Int.natAbs ((p₁.2.1 : ℤ) - p₂.2.1) = 1

/-- An `a × b`-grid partition (`[FLPSZ, Definition 10.1]`, p. 48) in a `PlaneGraph` `Γ`:
pairwise disjoint, nonempty, connected cells with grid adjacencies, corner `(0, 0)` touching
`Γ.outerFace`, and any unassigned vertex of `Γ` reaching `Γ.outerFace` without entering the
interior `(a - 2) × (b - 2)` block. -/
structure GridPartition (Γ : PlaneGraph) (a b : ℕ) where
  /-- Positive row count. -/
  a_pos : 0 < a
  /-- Positive column count. -/
  b_pos : 0 < b
  /-- The vertex set `in(N_{r, c}) ∩ V(Γ)` of cell `(r, c)`. -/
  cell : Fin a → Fin b → Finset ℕ
  /-- Every cell lies in `V(Γ)`. -/
  cell_sub : ∀ r c, cell r c ⊆ Γ.verts
  /-- Every cell is nonempty. -/
  cell_nonempty : ∀ r c, (cell r c).Nonempty
  /-- Distinct cells are pairwise disjoint (`Definition 10.1(a)`). -/
  cell_disj : ∀ r₁ c₁ r₂ c₂, (r₁, c₁) ≠ (r₂, c₂) → Disjoint (cell r₁ c₁) (cell r₂ c₂)
  /-- Every cell induces a connected subgraph of `Γ` (`Definition 10.1(c)`). -/
  cell_conn : ∀ r c, ∀ u ∈ cell r c, ∀ v ∈ cell r c,
    ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ cell r c
  /-- Grid-adjacent cells have a joining edge in `Γ` (`Definition 10.1(d)`). -/
  cell_adj : ∀ p₁ p₂ : Fin a × Fin b, CellGridAdj p₁ p₂ →
    ∃ u ∈ cell p₁.1 p₁.2, ∃ v ∈ cell p₂.1 p₂.2, Γ.adj.Adj u v
  /-- The outer corner `(0, 0)` touches `Γ.outerFace` (fixes the outside of the grid). -/
  outer_cell : ∃ v ∈ cell ⟨0, a_pos⟩ ⟨0, b_pos⟩, Γ.OnOuterFace v
  /-- Any vertex of `Γ` not assigned to any cell reaches `Γ.outerFace` avoiding the interior
  `(a - 2) × (b - 2)` block (vacuously true when cells partition `V(Γ)`, and satisfied in
  the apex-or-folio step of Lemma 14.1 where `Γ \ D` is connected and meets the outer boundary). -/
  outer_outside : ∀ v ∈ Γ.verts, (∀ r c, v ∉ cell r c) →
    ∃ w_v ∈ Γ.verts, Γ.OnOuterFace w_v ∧
      ∃ w : Γ.adj.Walk v w_v, ∀ x ∈ w.support,
        ∀ r c, 0 < r.1 → r.1 + 1 < a → 0 < c.1 → c.1 + 1 < b → x ∉ cell r c

/-- The perimeter cell list of rectangle `[r₁, r₂] × [c₁, c₂]` in clockwise order:
Top `(r₁, c₁..c₂-1)`, Right `(r₁..r₂-1, c₂)`, Bottom `(r₂, c₂..c₁+1)`, Left `(r₂..r₁+1, c₁)`. -/
def rectPerim {a b : ℕ} (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr : r₁.1 < r₂.1) (hc : c₁.1 < c₂.1) : List (Fin a × Fin b) :=
  let top : List (Fin a × Fin b) :=
    (List.range (c₂.1 - c₁.1)).attach.map fun ⟨k, hk⟩ =>
      (r₁, ⟨c₁.1 + k, by have := List.mem_range.mp hk; omega⟩)
  let right : List (Fin a × Fin b) :=
    (List.range (r₂.1 - r₁.1)).attach.map fun ⟨k, hk⟩ =>
      (⟨r₁.1 + k, by have := List.mem_range.mp hk; omega⟩, c₂)
  let bottom : List (Fin a × Fin b) :=
    (List.range (c₂.1 - c₁.1)).attach.map fun ⟨k, hk⟩ =>
      (r₂, ⟨c₂.1 - k, by have := List.mem_range.mp hk; omega⟩)
  let left : List (Fin a × Fin b) :=
    (List.range (r₂.1 - r₁.1)).attach.map fun ⟨k, hk⟩ =>
      (⟨r₂.1 - k, by have := List.mem_range.mp hk; omega⟩, c₁)
  top ++ right ++ bottom ++ left

end

namespace GridPartition

/-- Helper: concatenate a list of simple walks through a `Nodup` list of pairwise-disjoint
connected cells with cyclic edges into a simple vertex cycle with monotonic cell-block indices. -/
public theorem exists_cycle_of_cellLoop {Γ : PlaneGraph} {a b : ℕ} (G : GridPartition Γ a b)
    (cells : List (Fin a × Fin b)) (hlen : 3 ≤ cells.length) (hnodup : cells.Nodup)
    (hstep : ∀ i : Fin cells.length,
      CellGridAdj (cells[i.1]'i.2) (cells[(i.1 + 1) % cells.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ C : List (Fin Γ.map.F),
      Γ.IsRealCycle C ∧
      3 ≤ C.length ∧
      (∀ v, Γ.OnCycleVert C v → ∃ p ∈ cells, v ∈ G.cell p.1 p.2) ∧
      (∀ p ∈ cells, ∃ v ∈ G.cell p.1 p.2, Γ.OnCycleVert C v) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < cells.length) (hk₂ : k₂ < cells.length), k₁ < k₂ →
        ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length) (v₁ v₂ : ℕ),
          Γ.map.lab (C[i₁]'hi₁) = some v₁ → v₁ ∈ G.cell (cells[k₁]'hk₁).1 (cells[k₁]'hk₁).2 →
          Γ.map.lab (C[i₂]'hi₂) = some v₂ → v₂ ∈ G.cell (cells[k₂]'hk₂).1 (cells[k₂]'hk₂).2 →
          i₁ < i₂) := by
  classical
  have hpos : 0 < cells.length := by omega
  -- For each step `i`, pick an edge `(outV i, inV ((i + 1) % L))` between consecutive cells.
  have hedge : ∀ i : Fin cells.length,
      ∃ u ∈ G.cell (cells[i.1]'i.2).1 (cells[i.1]'i.2).2,
      ∃ v ∈ G.cell (cells[(i.1 + 1) % cells.length]'(Nat.mod_lt _ hpos)).1
                   (cells[(i.1 + 1) % cells.length]'(Nat.mod_lt _ hpos)).2,
      Γ.adj.Adj u v :=
    fun i => G.cell_adj _ _ (hstep i)
  let outV : Fin cells.length → ℕ := fun i => Classical.choose (hedge i)
  let inV_next : Fin cells.length → ℕ := fun i => Classical.choose (Classical.choose_spec (hedge i)).2
  have hout_mem : ∀ i : Fin cells.length, outV i ∈ G.cell (cells[i.1]'i.2).1 (cells[i.1]'i.2).2 :=
    fun i => (Classical.choose_spec (hedge i)).1
  have hin_mem : ∀ i : Fin cells.length,
      inV_next i ∈ G.cell (cells[(i.1 + 1) % cells.length]'(Nat.mod_lt _ hpos)).1
                          (cells[(i.1 + 1) % cells.length]'(Nat.mod_lt _ hpos)).2 :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hedge i)).2).1
  have hadj_step : ∀ i : Fin cells.length, Γ.adj.Adj (outV i) (inV_next i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (hedge i)).2).2
  -- Predecessor index `(i + L - 1) % L`
  let predIdx : Fin cells.length → Fin cells.length :=
    fun i => ⟨(i.1 + cells.length - 1) % cells.length, Nat.mod_lt _ hpos⟩
  have hpred_succ : ∀ i : Fin cells.length, ((predIdx i).1 + 1) % cells.length = i.1 := by
    intro i; dsimp only [predIdx]
    have hi := i.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.1 + cells.length - 1 + 1 = i.1 + cells.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  -- Entry vertex into cell `i` is `inV_next (predIdx i)`.
  let entV : Fin cells.length → ℕ := fun i => inV_next (predIdx i)
  have hent_mem : ∀ i : Fin cells.length, entV i ∈ G.cell (cells[i.1]'i.2).1 (cells[i.1]'i.2).2 := by
    intro i
    have h := hin_mem (predIdx i)
    simpa only [hpred_succ i] using h
  -- Inside each cell `i`, pick a simple path `seg i` from `entV i` to `outV i` staying in cell `i`.
  have hseg : ∀ i : Fin cells.length,
      ∃ p : Γ.adj.Walk (entV i) (outV i),
        p.IsPath ∧ ∀ x ∈ p.support, x ∈ G.cell (cells[i.1]'i.2).1 (cells[i.1]'i.2).2 := by
    intro i
    obtain ⟨w, hw⟩ := G.cell_conn _ _ (entV i) (hent_mem i) (outV i) (hout_mem i)
    exact ⟨w.toPath.1, w.toPath.2, fun x hx => hw x (SimpleGraph.Walk.support_toPath_subset_support w hx)⟩
  let seg : ∀ i : Fin cells.length, Γ.adj.Walk (entV i) (outV i) :=
    fun i => Classical.choose (hseg i)
  have hseg_path : ∀ i, (seg i).IsPath := fun i => (Classical.choose_spec (hseg i)).1
  have hseg_cell : ∀ i, ∀ x ∈ (seg i).support, x ∈ G.cell (cells[i.1]'i.2).1 (cells[i.1]'i.2).2 :=
    fun i => (Classical.choose_spec (hseg i)).2
  -- Concatenate the supports `blocks = (finRange L).map fun i => (seg i).support`.
  let blocks : List (List ℕ) := (List.finRange cells.length).map fun i => (seg i).support
  let V : List ℕ := blocks.flatten
  have hnodup_inj := List.nodup_iff_injective_getElem.mp hnodup
  -- Disjointness of distinct blocks.
  have hblock_disj : ∀ (i j : Fin cells.length), i ≠ j →
      ∀ x ∈ (seg i).support, x ∉ (seg j).support := by
    intro i j hij x hxi hxj
    have hci := hseg_cell i x hxi
    have hcj := hseg_cell j x hxj
    have hne_cell : cells[i.1]'i.2 ≠ cells[j.1]'j.2 := fun heq => hij (hnodup_inj heq)
    exact Finset.disjoint_left.mp (G.cell_disj _ _ _ _ hne_cell) hci hcj
  have hV_nodup : V.Nodup := by
    dsimp only [V, blocks]
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      exact (hseg_path i).support_nodup
    · rw [List.pairwise_map]
      exact (List.nodup_finRange cells.length).imp_of_mem fun {i j} _ _ hij =>
        List.disjoint_left.mpr (hblock_disj i j hij)
  -- Track block index for every position in `V` by pairing each element with its block index `i`.
  let tagged : List (Fin cells.length × ℕ) :=
    ((List.finRange cells.length).map fun i => (seg i).support.map (i, ·)).flatten
  have htagged_map : tagged.map Prod.snd = V := by
    dsimp only [tagged, V, blocks]
    rw [List.map_flatten, List.map_map]
    congr 1; apply List.map_congr_left
    intro i _; simp [Function.comp]
  have htagged_len : tagged.length = V.length := by rw [← htagged_map, List.length_map]
  have htagged_mem : ∀ p ∈ tagged, p.2 ∈ (seg p.1).support := by
    intro p hp
    simp only [tagged, List.mem_flatten, List.mem_map] at hp
    rcases hp with ⟨l, ⟨i, _, rfl⟩, hmem⟩
    rcases List.mem_map.mp hmem with ⟨x, hx, rfl⟩
    exact hx
  have htagged_fst_mono : tagged.Pairwise (fun p q => p.1.1 ≤ q.1.1) := by
    dsimp only [tagged]
    rw [List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      rw [List.pairwise_map]
      exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => le_rfl
    · rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange cells.length).imp fun {i j} hij p hp q hq => ?_
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hq with ⟨_, _, rfl⟩
      exact le_of_lt hij
  -- Length `V.length ≥ cells.length ≥ 3` because every block has length ≥ 1.
  have hV_len_ge : cells.length ≤ V.length := by
    have hge : ∀ (ls : List (Fin cells.length)),
        ls.length ≤ (ls.map fun i => (seg i).support).flatten.length := by
      intro ls
      induction ls with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_cons, List.length_append]
        have hpos_a : 1 ≤ (seg a).support.length := by
          have := (seg a).support_ne_nil
          exact List.length_pos_iff_ne_nil.mpr this
        omega
    simpa [V, blocks, List.length_finRange] using hge (List.finRange cells.length)
  -- Cyclic adjacency in `V`: prove consecutive elements in `V` are adjacent in `Γ.adj`.
  have hwalk_chain : ∀ {a b : ℕ} (w : Γ.adj.Walk a b),
      w.support.IsChain Γ.adj.Adj := by
    intro a b w
    induction w with
    | nil => simp
    | @cons p r t hpr rest ih =>
      rw [SimpleGraph.Walk.support_cons]
      cases rest with
      | nil => simp [hpr]
      | cons _ _ =>
        rw [SimpleGraph.Walk.support_cons] at ih ⊢
        exact List.IsChain.cons_cons hpr ih
  have hV_chain_aux : ∀ (n : ℕ) (hn : n ≤ cells.length),
      let pref := ((List.finRange cells.length).take n).map fun i => (seg i).support
      pref.flatten.IsChain Γ.adj.Adj ∧
      (∀ (hn0 : 0 < n), pref.flatten.head? = some (entV ⟨0, hpos⟩) ∧
        pref.flatten.getLast? = some (outV ⟨n - 1, by omega⟩)) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simp, fun h => by omega⟩
    | succ n ih =>
      intro hn
      have hlt : n < cells.length := by omega
      have htake : (List.finRange cells.length).take (n + 1) =
          (List.finRange cells.length).take n ++ [⟨n, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
        simp
      have hflat : (((List.finRange cells.length).take (n + 1)).map fun i => (seg i).support).flatten =
          (((List.finRange cells.length).take n).map fun i => (seg i).support).flatten ++
            (seg ⟨n, hlt⟩).support := by
        rw [htake, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
      have hseg_head : (seg ⟨n, hlt⟩).support.head? = some (entV ⟨n, hlt⟩) := by
        simp [List.head?_eq_some_head (seg ⟨n, hlt⟩).support_ne_nil]
      have hseg_last : (seg ⟨n, hlt⟩).support.getLast? = some (outV ⟨n, hlt⟩) := by
        simp [List.getLast?_eq_some_getLast (seg ⟨n, hlt⟩).support_ne_nil]
      dsimp only
      rw [hflat]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [List.take_zero, List.map_nil, List.flatten_nil, List.nil_append,
          Nat.add_sub_cancel]
        exact ⟨hwalk_chain (seg ⟨0, hlt⟩), fun _ => ⟨hseg_head, hseg_last⟩⟩
      · obtain ⟨hc_prev, hhl_prev⟩ := ih (by omega)
        obtain ⟨hh_prev, hl_prev⟩ := hhl_prev (by omega)
        have hprev_ne : (((List.finRange cells.length).take n).map fun i => (seg i).support).flatten ≠ [] := by
          intro h; rw [h] at hh_prev; simp at hh_prev
        have hpred_eq : predIdx ⟨n, hlt⟩ = ⟨n - 1, by omega⟩ := by
          apply Fin.ext; dsimp only [predIdx]
          have : n + cells.length - 1 = (n - 1) + cells.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hbridge : Γ.adj.Adj (outV ⟨n - 1, by omega⟩) (entV ⟨n, hlt⟩) := by
          dsimp only [entV]; rw [hpred_eq]; exact hadj_step ⟨n - 1, by omega⟩
        refine ⟨?_, fun _ => ?_⟩
        · exact List.IsChain.append hc_prev (hwalk_chain (seg ⟨n, hlt⟩)) fun x hx y hy => by
            rw [hl_prev, Option.mem_some_iff] at hx
            rw [hseg_head, Option.mem_some_iff] at hy
            rw [← hx, ← hy]; exact hbridge
        · refine ⟨?_, ?_⟩
          · rw [List.head?_append_of_ne_nil _ hprev_ne]; exact hh_prev
          · rw [List.getLast?_append_of_ne_nil _ (seg ⟨n, hlt⟩).support_ne_nil]
            simpa using hseg_last
  obtain ⟨hV_chain, hV_hl⟩ := hV_chain_aux cells.length (le_refl _)
  have htake_all : (List.finRange cells.length).take cells.length = List.finRange cells.length := by
    rw [List.take_of_length_le]; simp
  rw [htake_all] at hV_chain hV_hl
  obtain ⟨hV_head, hV_last⟩ := hV_hl hpos
  have hV_adj : ∀ i : Fin V.length,
      Γ.adj.Adj (V[i.1]'i.2) (V[(i.1 + 1) % V.length]'(Nat.mod_lt _ (by omega))) := by
    intro i
    by_cases hlast : i.1 + 1 < V.length
    · have hmod : (i.1 + 1) % V.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
      simpa only [hmod] using (List.isChain_iff_getElem.mp hV_chain) i.1 hlast
    · have hi_eq : i.1 = V.length - 1 := by omega
      have hmod : (i.1 + 1) % V.length = 0 := by
        have : i.1 + 1 = V.length := by omega
        rw [this, Nat.mod_self]
      have hV_ne : V ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hv_end : V[i.1]'i.2 = outV ⟨cells.length - 1, by omega⟩ := by
        have h1 : V.getLast? = some (V[V.length - 1]'(by omega)) := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        have h2 := Option.some.inj (h1.symm.trans hV_last)
        simpa only [hi_eq] using h2
      have hv_start : V[0]'(by omega) = entV ⟨0, hpos⟩ := by
        have h1 : V.head? = some (V[0]'(by omega)) := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        exact Option.some.inj (h1.symm.trans hV_head)
      have hpred0 : predIdx ⟨0, hpos⟩ = ⟨cells.length - 1, by omega⟩ := by
        apply Fin.ext; dsimp only [predIdx]
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod, hv_end, hv_start]
      dsimp only [entV]; rw [hpred0]
      exact hadj_step ⟨cells.length - 1, by omega⟩
  -- Build the real cycle `C` from `V`.
  obtain ⟨C, hC_real, hClen, hClab, hConC⟩ :=
    Γ.realCycle_of_cycleVerts V (by omega) hV_nodup hV_adj
  refine ⟨C, hC_real, by omega, ?_, ?_, ?_⟩
  · intro v hv
    have hvV : v ∈ V := (hConC v).mp hv
    simp only [V, blocks, List.mem_flatten, List.mem_map] at hvV
    rcases hvV with ⟨_, ⟨i, _, rfl⟩, hv_seg⟩
    exact ⟨cells[i.1]'i.2, List.getElem_mem i.2, hseg_cell i v hv_seg⟩
  · intro p hp
    rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
    refine ⟨entV ⟨k, hk⟩, hent_mem ⟨k, hk⟩, (hConC _).mpr ?_⟩
    simp only [V, blocks, List.mem_flatten, List.mem_map]
    exact ⟨(seg ⟨k, hk⟩).support, ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩,
      SimpleGraph.Walk.start_mem_support _⟩
  · intro k₁ k₂ hk₁ hk₂ hklt i₁ i₂ hi₁ hi₂ v₁ v₂ hlab₁ hv₁ hlab₂ hv₂
    have hi₁V : i₁ < V.length := hClen ▸ hi₁
    have hi₂V : i₂ < V.length := hClen ▸ hi₂
    have hv₁_eq : V[i₁]'hi₁V = v₁ := Option.some.inj ((hClab i₁ hi₁V).symm.trans hlab₁)
    have hv₂_eq : V[i₂]'hi₂V = v₂ := Option.some.inj ((hClab i₂ hi₂V).symm.trans hlab₂)
    have ht₁_snd : (tagged[i₁]'(htagged_len.symm ▸ hi₁V)).2 = v₁ := by
      have hi1t : i₁ < tagged.length := htagged_len.symm ▸ hi₁V
      have h1 : (tagged.map Prod.snd)[i₁]'(by rw [List.length_map]; exact hi1t) = (tagged[i₁]'hi1t).2 :=
        List.getElem_map _
      rw [← h1]
      simpa only [htagged_map] using hv₁_eq
    have ht₂_snd : (tagged[i₂]'(htagged_len.symm ▸ hi₂V)).2 = v₂ := by
      have hi2t : i₂ < tagged.length := htagged_len.symm ▸ hi₂V
      have h2 : (tagged.map Prod.snd)[i₂]'(by rw [List.length_map]; exact hi2t) = (tagged[i₂]'hi2t).2 :=
        List.getElem_map _
      rw [← h2]
      simpa only [htagged_map] using hv₂_eq
    have ht₁_fst : (tagged[i₁]'(htagged_len.symm ▸ hi₁V)).1.1 = k₁ := by
      have hmem := htagged_mem _ (List.getElem_mem (htagged_len.symm ▸ hi₁V))
      rw [ht₁_snd] at hmem
      have hcell := hseg_cell _ v₁ hmem
      by_contra hne
      let idx₁ : Fin cells.length := (tagged[i₁]'(htagged_len.symm ▸ hi₁V)).1
      have hne_c : cells[idx₁.1]'idx₁.2 ≠ cells[k₁]'hk₁ :=
        fun h => hne (Fin.mk.inj (hnodup_inj (a₁ := idx₁) (a₂ := ⟨k₁, hk₁⟩) h))
      exact Finset.disjoint_left.mp (G.cell_disj _ _ _ _ hne_c) hcell hv₁
    have ht₂_fst : (tagged[i₂]'(htagged_len.symm ▸ hi₂V)).1.1 = k₂ := by
      have hmem := htagged_mem _ (List.getElem_mem (htagged_len.symm ▸ hi₂V))
      rw [ht₂_snd] at hmem
      have hcell := hseg_cell _ v₂ hmem
      by_contra hne
      let idx₂ : Fin cells.length := (tagged[i₂]'(htagged_len.symm ▸ hi₂V)).1
      have hne_c : cells[idx₂.1]'idx₂.2 ≠ cells[k₂]'hk₂ :=
        fun h => hne (Fin.mk.inj (hnodup_inj (a₁ := idx₂) (a₂ := ⟨k₂, hk₂⟩) h))
      exact Finset.disjoint_left.mp (G.cell_disj _ _ _ _ hne_c) hcell hv₂
    by_contra hge
    have hle : i₂ ≤ i₁ := by omega
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt21
    · omega
    · have hmono := (List.pairwise_iff_getElem.mp htagged_fst_mono) i₂ i₁
        (htagged_len.symm ▸ hi₂V) (htagged_len.symm ▸ hi₁V) hlt21
      omega

/-- Helper: given a cycle `C` meeting cell `p₀` and a grid-adjacent cell `p₁` disjoint from `C`,
there is a connected set `B ⊆ cell p₁ ∪ cell p₀` containing any given `u ∈ cell p₁`, avoiding `C`,
and having a vertex adjacent to some `v_C ∈ cell p₀` with `Γ.OnCycleVert C v_C`. -/
public theorem exists_bridge_to_cycle {Γ : PlaneGraph} {a b : ℕ} (G : GridPartition Γ a b)
    {C : List (Fin Γ.map.F)} {p₀ p₁ : Fin a × Fin b} (hadj : CellGridAdj p₁ p₀)
    (hC_p₀ : ∃ v ∈ G.cell p₀.1 p₀.2, Γ.OnCycleVert C v)
    (hdisj_p₁ : ∀ v ∈ G.cell p₁.1 p₁.2, ¬ Γ.OnCycleVert C v)
    {u : ℕ} (hu : u ∈ G.cell p₁.1 p₁.2) :
    ∃ (B : Set ℕ) (v_C : ℕ),
      u ∈ B ∧
      (∀ x ∈ B, x ∈ G.cell p₁.1 p₁.2 ∨ x ∈ G.cell p₀.1 p₀.2) ∧
      (∀ x ∈ B, ¬ Γ.OnCycleVert C x) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∃ w : Γ.adj.Walk x y, ∀ z ∈ w.support, z ∈ B) ∧
      v_C ∈ G.cell p₀.1 p₀.2 ∧ Γ.OnCycleVert C v_C ∧
      (∃ b_v ∈ B, Γ.adj.Adj b_v v_C) := by
  classical
  obtain ⟨v₀, hv₀_cell, hv₀_C⟩ := hC_p₀
  obtain ⟨x₁, hx₁, x₀, hx₀, hxadj⟩ := G.cell_adj p₁ p₀ hadj
  obtain ⟨w₁, hw₁⟩ := G.cell_conn p₁.1 p₁.2 u hu x₁ hx₁
  obtain ⟨w₀, hw₀⟩ := G.cell_conn p₀.1 p₀.2 x₀ hx₀ v₀ hv₀_cell
  let w : Γ.adj.Walk u v₀ := w₁.append (.cons hxadj w₀)
  have hw_cells : ∀ x ∈ w.support, x ∈ G.cell p₁.1 p₁.2 ∨ x ∈ G.cell p₀.1 p₀.2 := by
    intro x hx
    rcases (walk_mem_support_append_iff _ _).mp hx with h1 | h2
    · exact Or.inl (hw₁ x h1)
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2
      · exact Or.inl hx₁
      · exact Or.inr (hw₀ x h2)
  let S_C : Finset ℕ := Γ.verts.filter fun x => decide (Γ.OnCycleVert C x)
  have hv₀_S : v₀ ∈ S_C :=
    Finset.mem_filter.mpr ⟨G.cell_sub p₀.1 p₀.2 hv₀_cell, decide_eq_true hv₀_C⟩
  have hex_S : ∃ x ∈ w.support, x ∈ S_C := ⟨v₀, SimpleGraph.Walk.end_mem_support w, hv₀_S⟩
  obtain ⟨v_C, hv_C_S, p, r, hwr, hp_av⟩ :=
    walk_first_mem (G := Γ.toFinSimpleGraph) S_C w hex_S
  change Γ.adj.Walk u v_C at p
  change Γ.adj.Walk v_C v₀ at r
  change w = p.append r at hwr
  have hv_C_on : Γ.OnCycleVert C v_C := of_decide_eq_true (Finset.mem_filter.mp hv_C_S).2
  have hp_sub : ∀ x ∈ p.support, x ∈ w.support := fun x hx => by
    rw [hwr]; exact (walk_mem_support_append_iff _ _).mpr (Or.inl hx)
  have hv_C_p₀ : v_C ∈ G.cell p₀.1 p₀.2 := by
    rcases hw_cells v_C (hp_sub v_C (SimpleGraph.Walk.end_mem_support p)) with h1 | h2
    · exact absurd hv_C_on (hdisj_p₁ v_C h1)
    · exact h2
  -- Since `u ∉ C`, `p` has length ≥ 1, so `p.support.dropLast` is nonempty and connected,
  -- with its last vertex adjacent to `v_C`!
  have hu_ne : u ≠ v_C := fun h => hdisj_p₁ u hu (h ▸ hv_C_on)
  -- Helper: extract connected `dropLast` and its last-step edge to endpoint for any nontrivial walk.
  have hdrop : ∀ {s t : ℕ} (q : Γ.adj.Walk s t), s ≠ t →
      (s ∈ q.support.dropLast) ∧
      (∀ x ∈ q.support.dropLast, ∀ y ∈ q.support.dropLast,
        ∃ wk : Γ.adj.Walk x y, ∀ z ∈ wk.support, z ∈ q.support.dropLast) ∧
      (∃ b_v ∈ q.support.dropLast, Γ.adj.Adj b_v t) := by
    intro s t q
    induction q with
    | nil => intro h; exact absurd rfl h
    | @cons a b c hab rest ih =>
      intro _
      rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil rest.support_ne_nil]
      cases rest with
      | nil =>
        refine ⟨List.mem_cons_self, ?_, ⟨a, List.mem_cons_self, hab⟩⟩
        intro x hx y hy
        simp only [SimpleGraph.Walk.support_nil, List.dropLast_singleton, List.mem_singleton] at hx hy
        subst hx; subst hy
        exact ⟨.nil, fun z hz => by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact List.mem_cons_self⟩
      | cons hbd rest2 =>
        have hreach_b : ∀ {s' t' : ℕ} (q' : Γ.adj.Walk s' t'),
            (∀ x ∈ q'.support.dropLast, ∃ wk : Γ.adj.Walk x s',
              ∀ z ∈ wk.support, z ∈ q'.support.dropLast) ∧
            (∀ (hl : 0 < q'.length), ∃ b_v ∈ q'.support.dropLast, Γ.adj.Adj b_v t') := by
          intro s' t' q'
          induction q' with
          | nil =>
            exact ⟨fun x hx => by simp at hx, fun h => by simp at h⟩
          | @cons u₁ u₂ u₃ hu₁₂ r' ih' =>
            rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil r'.support_ne_nil]
            refine ⟨fun x hx => ?_, fun _ => ?_⟩
            · rw [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact ⟨.nil, fun z hz => by
                  simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                  exact hz ▸ List.mem_cons_self⟩
              · obtain ⟨wk, hwk⟩ := ih'.1 x hx
                refine ⟨wk.append (.cons hu₁₂.symm .nil), fun z hz => ?_⟩
                rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
                · exact List.mem_cons_of_mem u₁ (hwk z h1)
                · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl
                  · cases r' with
                    | nil => simp at hx
                    | cons _ _ =>
                      exact List.mem_cons_of_mem u₁ (by
                        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                        exact List.mem_cons_self)
                  · exact List.mem_cons_self
            · cases r' with
              | nil => exact ⟨u₁, List.mem_cons_self, hu₁₂⟩
              | cons h23 r'' =>
                obtain ⟨bv, hbv, hadj_bv⟩ := ih'.2 (by simp)
                exact ⟨bv, List.mem_cons_of_mem u₁ hbv, hadj_bv⟩
        obtain ⟨hreach_all, hlast_adj⟩ := hreach_b (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbd rest2))
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)] at hreach_all hlast_adj
        refine ⟨List.mem_cons_self, fun x hx y hy => ?_, hlast_adj (by simp)⟩
        obtain ⟨wx, hwx⟩ := hreach_all x hx
        obtain ⟨wy, hwy⟩ := hreach_all y hy
        refine ⟨wx.append wy.reverse, fun z hz => ?_⟩
        rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
        · exact hwx z h1
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
          exact hwy z h2
  obtain ⟨huB, hBconn, hb_adj⟩ := hdrop p hu_ne
  refine ⟨{x | x ∈ p.support.dropLast}, v_C, huB, ?_, ?_, hBconn, hv_C_p₀, hv_C_on, hb_adj⟩
  · intro x hx
    exact hw_cells x (hp_sub x (List.dropLast_subset _ hx))
  · intro x hx hC_x
    have hxV : x ∈ Γ.verts := by
      rcases hw_cells x (hp_sub x (List.dropLast_subset _ hx)) with h1 | h2
      · exact G.cell_sub p₁.1 p₁.2 h1
      · exact G.cell_sub p₀.1 p₀.2 h2
    exact hp_av x hx (Finset.mem_filter.mpr ⟨hxV, decide_eq_true hC_x⟩)

/-- Helper: connectivity of the union of cells over a grid-connected predicate `P : Fin a × Fin b → Prop`. -/
public theorem cellUnion_connected {Γ : PlaneGraph} {a b : ℕ} (G : GridPartition Γ a b)
    (P : Fin a × Fin b → Prop)
    (hP_conn : ∀ p q : Fin a × Fin b, P p → P q →
      Relation.ReflTransGen (fun x y => P x ∧ P y ∧ CellGridAdj x y) p q) :
    ∀ u ∈ {v | ∃ p, P p ∧ v ∈ G.cell p.1 p.2},
    ∀ v ∈ {v | ∃ p, P p ∧ v ∈ G.cell p.1 p.2},
      ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, ∃ p, P p ∧ x ∈ G.cell p.1 p.2 := by
  rintro u ⟨pu, hPu, hu⟩ v ⟨pv, hPv, hv⟩
  have hchain := hP_conn pu pv hPu hPv
  suffices ∀ (p q : Fin a × Fin b),
      Relation.ReflTransGen (fun x y => P x ∧ P y ∧ CellGridAdj x y) p q →
      P p → ∀ x ∈ G.cell p.1 p.2, ∀ y ∈ G.cell q.1 q.2,
        ∃ w : Γ.adj.Walk x y, ∀ z ∈ w.support, ∃ r, P r ∧ z ∈ G.cell r.1 r.2 from
    this pu pv hchain hPu u hu v hv
  intro p q hrel
  induction hrel with
  | refl =>
    intro hPp x hx y hy
    obtain ⟨w, hw⟩ := G.cell_conn p.1 p.2 x hx y hy
    exact ⟨w, fun z hz => ⟨p, hPp, hw z hz⟩⟩
  | @tail q₁ q₂ _ hstep ih =>
    intro hPp x hx y hy
    rcases hstep with ⟨hPq₁, hPq₂, hadj⟩
    obtain ⟨a₁, ha₁, a₂, ha₂, ha_adj⟩ := G.cell_adj q₁ q₂ hadj
    obtain ⟨w₁, hw₁⟩ := ih hPp x hx a₁ ha₁
    obtain ⟨w₂, hw₂⟩ := G.cell_conn q₂.1 q₂.2 a₂ ha₂ y hy
    refine ⟨w₁.append (.cons ha_adj w₂), fun z hz => ?_⟩
    rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
    · exact hw₁ z h1
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
      rcases h2 with rfl | h2
      · exact ⟨q₁, hPq₁, ha₁⟩
      · exact ⟨q₂, hPq₂, hw₂ z h2⟩

/-- Helper: horizontal/vertical move in a grid satisfies `CellGridAdj`. -/
private theorem gridAdj_row_step {a b : ℕ} {r₁ r₂ : Fin a} {c : Fin b}
    (h : r₂.1 = r₁.1 + 1 ∨ r₁.1 = r₂.1 + 1) : CellGridAdj (r₁, c) (r₂, c) := by
  dsimp only [CellGridAdj]; omega

private theorem gridAdj_col_step {a b : ℕ} {r : Fin a} {c₁ c₂ : Fin b}
    (h : c₂.1 = c₁.1 + 1 ∨ c₁.1 = c₂.1 + 1) : CellGridAdj (r, c₁) (r, c₂) := by
  dsimp only [CellGridAdj]; omega

/-- Helper: straight-line walk in `ReflTransGen` along a fixed row or column. -/
private theorem grid_walk_row {a b : ℕ} (P : Fin a × Fin b → Prop)
    (r : Fin a) (c₁ c₂ : Fin b)
    (hseg : ∀ c : Fin b, min c₁.1 c₂.1 ≤ c.1 → c.1 ≤ max c₁.1 c₂.1 → P (r, c)) :
    Relation.ReflTransGen (fun x y => P x ∧ P y ∧ CellGridAdj x y) (r, c₁) (r, c₂) := by
  suffices ∀ (d : ℕ) (x y : Fin b), Int.natAbs ((x.1 : ℤ) - y.1) = d →
      (∀ c : Fin b, min x.1 y.1 ≤ c.1 → c.1 ≤ max x.1 y.1 → P (r, c)) →
      Relation.ReflTransGen (fun p q => P p ∧ P q ∧ CellGridAdj p q) (r, x) (r, y) from
    this _ c₁ c₂ rfl hseg
  intro d
  induction d with
  | zero =>
    intro x y hd _
    have hxy : x = y := Fin.ext (by omega)
    subst hxy; exact .refl
  | succ d ih =>
    intro x y hd hP
    by_cases hlt : x.1 < y.1
    · let x' : Fin b := ⟨x.1 + 1, by omega⟩
      have h1 : Relation.ReflTransGen (fun p q => P p ∧ P q ∧ CellGridAdj p q) (r, x) (r, x') :=
        Relation.ReflTransGen.single
          ⟨hP x (by omega) (by omega), hP x' (by dsimp only [x']; omega) (by dsimp only [x']; omega),
            gridAdj_col_step (Or.inl rfl)⟩
      exact h1.trans (ih x' y (by dsimp only [x']; omega) fun c hc1 hc2 =>
        hP c (by dsimp only [x'] at hc1; omega) (by dsimp only [x'] at hc2; omega))
    · let x' : Fin b := ⟨x.1 - 1, by omega⟩
      have h1 : Relation.ReflTransGen (fun p q => P p ∧ P q ∧ CellGridAdj p q) (r, x) (r, x') :=
        Relation.ReflTransGen.single
          ⟨hP x (by omega) (by omega), hP x' (by dsimp only [x']; omega) (by dsimp only [x']; omega),
            gridAdj_col_step (Or.inr (by dsimp only [x']; omega))⟩
      exact h1.trans (ih x' y (by dsimp only [x']; omega) fun c hc1 hc2 =>
        hP c (by dsimp only [x'] at hc1; omega) (by dsimp only [x'] at hc2; omega))

private theorem grid_walk_col {a b : ℕ} (P : Fin a × Fin b → Prop)
    (r₁ r₂ : Fin a) (c : Fin b)
    (hseg : ∀ r : Fin a, min r₁.1 r₂.1 ≤ r.1 → r.1 ≤ max r₁.1 r₂.1 → P (r, c)) :
    Relation.ReflTransGen (fun x y => P x ∧ P y ∧ CellGridAdj x y) (r₁, c) (r₂, c) := by
  suffices ∀ (d : ℕ) (x y : Fin a), Int.natAbs ((x.1 : ℤ) - y.1) = d →
      (∀ r : Fin a, min x.1 y.1 ≤ r.1 → r.1 ≤ max x.1 y.1 → P (r, c)) →
      Relation.ReflTransGen (fun p q => P p ∧ P q ∧ CellGridAdj p q) (x, c) (y, c) from
    this _ r₁ r₂ rfl hseg
  intro d
  induction d with
  | zero =>
    intro x y hd _
    have hxy : x = y := Fin.ext (by omega)
    subst hxy; exact .refl
  | succ d ih =>
    intro x y hd hP
    by_cases hlt : x.1 < y.1
    · let x' : Fin a := ⟨x.1 + 1, by omega⟩
      have h1 : Relation.ReflTransGen (fun p q => P p ∧ P q ∧ CellGridAdj p q) (x, c) (x', c) :=
        Relation.ReflTransGen.single
          ⟨hP x (by omega) (by omega), hP x' (by dsimp only [x']; omega) (by dsimp only [x']; omega),
            gridAdj_row_step (Or.inl rfl)⟩
      exact h1.trans (ih x' y (by dsimp only [x']; omega) fun r hr1 hr2 =>
        hP r (by dsimp only [x'] at hr1; omega) (by dsimp only [x'] at hr2; omega))
    · let x' : Fin a := ⟨x.1 - 1, by omega⟩
      have h1 : Relation.ReflTransGen (fun p q => P p ∧ P q ∧ CellGridAdj p q) (x, c) (x', c) :=
        Relation.ReflTransGen.single
          ⟨hP x (by omega) (by omega), hP x' (by dsimp only [x']; omega) (by dsimp only [x']; omega),
            gridAdj_row_step (Or.inr (by dsimp only [x']; omega))⟩
      exact h1.trans (ih x' y (by dsimp only [x']; omega) fun r hr1 hr2 =>
        hP r (by dsimp only [x'] at hr1; omega) (by dsimp only [x'] at hr2; omega))

private theorem rectPerim_length {a b : ℕ} (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr : r₁.1 < r₂.1) (hc : c₁.1 < c₂.1) :
    (rectPerim r₁ r₂ c₁ c₂ hr hc).length = 2 * (c₂.1 - c₁.1) + 2 * (r₂.1 - r₁.1) := by
  simp [rectPerim]; omega

private theorem rectPerim_getElem {a b : ℕ} (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr : r₁.1 < r₂.1) (hc : c₁.1 < c₂.1)
    (i : ℕ) (hi : i < (rectPerim r₁ r₂ c₁ c₂ hr hc).length) :
    let p := (rectPerim r₁ r₂ c₁ c₂ hr hc)[i]'hi
    let w := c₂.1 - c₁.1
    let h := r₂.1 - r₁.1
    (i < w → p.1.1 = r₁.1 ∧ p.2.1 = c₁.1 + i) ∧
    (w ≤ i → i < w + h → p.1.1 = r₁.1 + (i - w) ∧ p.2.1 = c₂.1) ∧
    (w + h ≤ i → i < 2 * w + h → p.1.1 = r₂.1 ∧ p.2.1 = c₂.1 - (i - (w + h))) ∧
    (2 * w + h ≤ i → p.1.1 = r₂.1 - (i - (2 * w + h)) ∧ p.2.1 = c₁.1) := by
  let w := c₂.1 - c₁.1
  let h := r₂.1 - r₁.1
  let top : List (Fin a × Fin b) :=
    (List.range w).attach.map fun ⟨k, hk⟩ => (r₁, ⟨c₁.1 + k, by have := List.mem_range.mp hk; omega⟩)
  let right : List (Fin a × Fin b) :=
    (List.range h).attach.map fun ⟨k, hk⟩ => (⟨r₁.1 + k, by have := List.mem_range.mp hk; omega⟩, c₂)
  let bottom : List (Fin a × Fin b) :=
    (List.range w).attach.map fun ⟨k, hk⟩ => (r₂, ⟨c₂.1 - k, by have := List.mem_range.mp hk; omega⟩)
  let left : List (Fin a × Fin b) :=
    (List.range h).attach.map fun ⟨k, hk⟩ => (⟨r₂.1 - k, by have := List.mem_range.mp hk; omega⟩, c₁)
  have hlen_t : top.length = w := by simp [top]
  have hlen_r : right.length = h := by simp [right]
  have hlen_b : bottom.length = w := by simp [bottom]
  have hi' : i < (top ++ right ++ bottom ++ left).length := hi
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · have h1' : i < (top ++ right ++ bottom).length := by simp [hlen_t, hlen_r, hlen_b]; omega
    have h1'' : i < (top ++ right).length := by simp [hlen_t, hlen_r]; omega
    have h1''' : i < top.length := by rw [hlen_t]; exact h1
    show ((top ++ right ++ bottom ++ left)[i]'hi').1.1 = r₁.1 ∧
         ((top ++ right ++ bottom ++ left)[i]'hi').2.1 = c₁.1 + i
    rw [List.getElem_append_left h1', List.getElem_append_left h1'', List.getElem_append_left h1''']
    simp [top]
  · have h1' : i < (top ++ right ++ bottom).length := by simp [hlen_t, hlen_r, hlen_b]; omega
    have h1'' : i < (top ++ right).length := by simp [hlen_t, hlen_r]; omega
    have hle : top.length ≤ i := by rw [hlen_t]; exact h1
    show ((top ++ right ++ bottom ++ left)[i]'hi').1.1 = r₁.1 + (i - w) ∧
         ((top ++ right ++ bottom ++ left)[i]'hi').2.1 = c₂.1
    rw [List.getElem_append_left h1', List.getElem_append_left h1'', List.getElem_append_right hle]
    simp [right, hlen_t]
  · have h1' : i < (top ++ right ++ bottom).length := by simp [hlen_t, hlen_r, hlen_b]; omega
    have hle : (top ++ right).length ≤ i := by simp [hlen_t, hlen_r]; exact h1
    show ((top ++ right ++ bottom ++ left)[i]'hi').1.1 = r₂.1 ∧
         ((top ++ right ++ bottom ++ left)[i]'hi').2.1 = c₂.1 - (i - (w + h))
    rw [List.getElem_append_left h1', List.getElem_append_right hle]
    simp [bottom, hlen_t, hlen_r]
  · have hle : (top ++ right ++ bottom).length ≤ i := by simp [hlen_t, hlen_r, hlen_b]; omega
    show ((top ++ right ++ bottom ++ left)[i]'hi').1.1 = r₂.1 - (i - (2 * w + h)) ∧
         ((top ++ right ++ bottom ++ left)[i]'hi').2.1 = c₁.1
    rw [List.getElem_append_right hle]
    simp only [left, List.getElem_map, List.getElem_attach, List.getElem_range,
      List.length_append, hlen_t, hlen_r, hlen_b]
    exact ⟨by omega, trivial⟩

private theorem rectPerim_nodup {a b : ℕ} (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr : r₁.1 < r₂.1) (hc : c₁.1 < c₂.1) :
    (rectPerim r₁ r₂ c₁ c₂ hr hc).Nodup := by
  let w := c₂.1 - c₁.1
  let h := r₂.1 - r₁.1
  have hlenP := rectPerim_length r₁ r₂ c₁ c₂ hr hc
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  have hi := rectPerim_getElem r₁ r₂ c₁ c₂ hr hc i.1 i.2
  have hj := rectPerim_getElem r₁ r₂ c₁ c₂ hr hc j.1 j.2
  have hr_eq : ((rectPerim r₁ r₂ c₁ c₂ hr hc)[i.1]'i.2).1.1 =
               ((rectPerim r₁ r₂ c₁ c₂ hr hc)[j.1]'j.2).1.1 := congrArg (fun p => p.1.1) hij
  have hc_eq : ((rectPerim r₁ r₂ c₁ c₂ hr hc)[i.1]'i.2).2.1 =
               ((rectPerim r₁ r₂ c₁ c₂ hr hc)[j.1]'j.2).2.1 := congrArg (fun p => p.2.1) hij
  apply Fin.ext
  by_cases hi1 : i.1 < w <;> by_cases hj1 : j.1 < w
  · have := hi.1 hi1; have := hj.1 hj1; omega
  · by_cases hj2 : j.1 < w + h
    · have := hi.1 hi1; have := hj.2.1 (by omega) hj2; omega
    · by_cases hj3 : j.1 < 2 * w + h
      · have := hi.1 hi1; have := hj.2.2.1 (by omega) hj3; omega
      · have := hi.1 hi1; have := hj.2.2.2 (by omega); have := j.2; omega
  · by_cases hi2 : i.1 < w + h
    · have := hi.2.1 (by omega) hi2; have := hj.1 hj1; omega
    · by_cases hi3 : i.1 < 2 * w + h
      · have := hi.2.2.1 (by omega) hi3; have := hj.1 hj1; omega
      · have := hi.2.2.2 (by omega); have := hj.1 hj1; have := i.2; omega
  · by_cases hi2 : i.1 < w + h <;> by_cases hj2 : j.1 < w + h
    · have := hi.2.1 (by omega) hi2; have := hj.2.1 (by omega) hj2; omega
    · by_cases hj3 : j.1 < 2 * w + h
      · have := hi.2.1 (by omega) hi2; have := hj.2.2.1 (by omega) hj3; omega
      · have := hi.2.1 (by omega) hi2; have := hj.2.2.2 (by omega); have := j.2; omega
    · by_cases hi3 : i.1 < 2 * w + h
      · have := hi.2.2.1 (by omega) hi3; have := hj.2.1 (by omega) hj2; omega
      · have := hi.2.2.2 (by omega); have := hj.2.1 (by omega) hj2; have := i.2; omega
    · by_cases hi3 : i.1 < 2 * w + h <;> by_cases hj3 : j.1 < 2 * w + h
      · have := hi.2.2.1 (by omega) hi3; have := hj.2.2.1 (by omega) hj3; omega
      · have := hi.2.2.1 (by omega) hi3; have := hj.2.2.2 (by omega); have := j.2; omega
      · have := hi.2.2.2 (by omega); have := hj.2.2.1 (by omega) hj3; have := i.2; omega
      · have := hi.2.2.2 (by omega); have := hj.2.2.2 (by omega); omega

private theorem rectPerim_mem {a b : ℕ} (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr : r₁.1 < r₂.1) (hc : c₁.1 < c₂.1) (p : Fin a × Fin b) :
    p ∈ rectPerim r₁ r₂ c₁ c₂ hr hc ↔
      (p.1 = r₁ ∧ c₁.1 ≤ p.2.1 ∧ p.2.1 ≤ c₂.1) ∨
      (p.1 = r₂ ∧ c₁.1 ≤ p.2.1 ∧ p.2.1 ≤ c₂.1) ∨
      (p.2 = c₁ ∧ r₁.1 ≤ p.1.1 ∧ p.1.1 ≤ r₂.1) ∨
      (p.2 = c₂ ∧ r₁.1 ≤ p.1.1 ∧ p.1.1 ≤ r₂.1) := by
  let w := c₂.1 - c₁.1
  let h := r₂.1 - r₁.1
  have hlenP := rectPerim_length r₁ r₂ c₁ c₂ hr hc
  constructor
  · intro hp
    rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
    have hgi := rectPerim_getElem r₁ r₂ c₁ c₂ hr hc i hi
    by_cases h1 : i < w
    · left; obtain ⟨h1a, h1b⟩ := hgi.1 h1; exact ⟨Fin.ext h1a, by omega, by omega⟩
    · by_cases h2 : i < w + h
      · right; right; right; obtain ⟨h2a, h2b⟩ := hgi.2.1 (by omega) h2
        exact ⟨Fin.ext h2b, by omega, by omega⟩
      · by_cases h3 : i < 2 * w + h
        · right; left; obtain ⟨h3a, h3b⟩ := hgi.2.2.1 (by omega) h3
          exact ⟨Fin.ext h3a, by omega, by omega⟩
        · right; right; left; obtain ⟨h4a, h4b⟩ := hgi.2.2.2 (by omega)
          exact ⟨Fin.ext h4b, by omega, by omega⟩
  · rintro (⟨hrp, hc1, hc2⟩ | ⟨hrp, hc1, hc2⟩ | ⟨hcp, hr1, hr2⟩ | ⟨hcp, hr1, hr2⟩)
    · by_cases hlt : p.2.1 < c₂.1
      · rw [List.mem_iff_getElem]
        refine ⟨p.2.1 - c₁.1, by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc (p.2.1 - c₁.1) (by rw [hlenP]; omega)).1 (by omega)
        exact Prod.ext (Fin.ext (hgi.1.trans (congrArg Fin.val hrp).symm)) (Fin.ext (by omega))
      · rw [List.mem_iff_getElem]
        refine ⟨w, by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc w (by rw [hlenP]; omega)).2.1 (le_refl _) (by omega)
        exact Prod.ext (Fin.ext (by have := congrArg Fin.val hrp; omega)) (Fin.ext (by omega))
    · by_cases hgt : c₁.1 < p.2.1
      · rw [List.mem_iff_getElem]
        refine ⟨w + h + (c₂.1 - p.2.1), by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc (w + h + (c₂.1 - p.2.1)) (by rw [hlenP]; omega)).2.2.1
          (by omega) (by omega)
        exact Prod.ext (Fin.ext (hgi.1.trans (congrArg Fin.val hrp).symm)) (Fin.ext (by omega))
      · rw [List.mem_iff_getElem]
        refine ⟨2 * w + h, by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc (2 * w + h) (by rw [hlenP]; omega)).2.2.2 (le_refl _)
        exact Prod.ext (Fin.ext (by have := congrArg Fin.val hrp; omega)) (Fin.ext (by omega))
    · by_cases hgt : r₁.1 < p.1.1
      · rw [List.mem_iff_getElem]
        refine ⟨2 * w + h + (r₂.1 - p.1.1), by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc (2 * w + h + (r₂.1 - p.1.1)) (by rw [hlenP]; omega)).2.2.2
          (by omega)
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (hgi.2.trans (congrArg Fin.val hcp).symm))
      · rw [List.mem_iff_getElem]
        refine ⟨0, by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc 0 (by rw [hlenP]; omega)).1 (by omega)
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by have := congrArg Fin.val hcp; omega))
    · by_cases hlt : p.1.1 < r₂.1
      · rw [List.mem_iff_getElem]
        refine ⟨w + (p.1.1 - r₁.1), by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc (w + (p.1.1 - r₁.1)) (by rw [hlenP]; omega)).2.1
          (by omega) (by omega)
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (hgi.2.trans (congrArg Fin.val hcp).symm))
      · rw [List.mem_iff_getElem]
        refine ⟨w + h, by rw [hlenP]; omega, ?_⟩
        have hgi := (rectPerim_getElem r₁ r₂ c₁ c₂ hr hc (w + h) (by rw [hlenP]; omega)).2.2.1 (le_refl _) (by omega)
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by have := congrArg Fin.val hcp; omega))

private theorem rectPerim_adj {a b : ℕ} (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr : r₁.1 < r₂.1) (hc : c₁.1 < c₂.1) (i : Fin (rectPerim r₁ r₂ c₁ c₂ hr hc).length) :
    CellGridAdj ((rectPerim r₁ r₂ c₁ c₂ hr hc)[i.1]'i.2)
      ((rectPerim r₁ r₂ c₁ c₂ hr hc)[(i.1 + 1) % (rectPerim r₁ r₂ c₁ c₂ hr hc).length]'(Nat.mod_lt _ (by
        have := rectPerim_length r₁ r₂ c₁ c₂ hr hc; omega))) := by
  let w := c₂.1 - c₁.1
  let h := r₂.1 - r₁.1
  have hlenP : (rectPerim r₁ r₂ c₁ c₂ hr hc).length = 2 * w + 2 * h :=
    rectPerim_length r₁ r₂ c₁ c₂ hr hc
  have hnext_lt : (i.1 + 1) % (rectPerim r₁ r₂ c₁ c₂ hr hc).length < (rectPerim r₁ r₂ c₁ c₂ hr hc).length :=
    Nat.mod_lt _ (by omega)
  have hgi := rectPerim_getElem r₁ r₂ c₁ c₂ hr hc i.1 i.2
  have hgj := rectPerim_getElem r₁ r₂ c₁ c₂ hr hc _ hnext_lt
  dsimp only [CellGridAdj]
  generalize (rectPerim r₁ r₂ c₁ c₂ hr hc)[i.1]'i.2 = p at hgi ⊢
  generalize (rectPerim r₁ r₂ c₁ c₂ hr hc)[(i.1 + 1) % (rectPerim r₁ r₂ c₁ c₂ hr hc).length]'hnext_lt = q at hgj ⊢
  by_cases hlast : i.1 + 1 = (rectPerim r₁ r₂ c₁ c₂ hr hc).length
  · have hmod0 : (i.1 + 1) % (rectPerim r₁ r₂ c₁ c₂ hr hc).length = 0 := by rw [hlast, Nat.mod_self]
    have ha := hgi.2.2.2 (by omega)
    have hb := hgj.1 (by rw [hmod0]; omega)
    rw [hmod0] at hb; omega
  · have hmod : (i.1 + 1) % (rectPerim r₁ r₂ c₁ c₂ hr hc).length = i.1 + 1 :=
      Nat.mod_eq_of_lt (by have := i.2; omega)
    by_cases h1 : i.1 + 1 < w
    · have ha := hgi.1 (by omega); have hb := hgj.1 (by rw [hmod]; omega); rw [hmod] at hb; omega
    · by_cases h1e : i.1 + 1 = w
      · have ha := hgi.1 (by omega)
        have hb := hgj.2.1 (by rw [hmod]; omega) (by rw [hmod]; omega)
        rw [hmod] at hb; omega
      · by_cases h2 : i.1 + 1 < w + h
        · have ha := hgi.2.1 (by omega) (by omega)
          have hb := hgj.2.1 (by rw [hmod]; omega) (by rw [hmod]; omega)
          rw [hmod] at hb; omega
        · by_cases h2e : i.1 + 1 = w + h
          · have ha := hgi.2.1 (by omega) (by omega)
            have hb := hgj.2.2.1 (by rw [hmod]; omega) (by rw [hmod]; omega)
            rw [hmod] at hb; omega
          · by_cases h3 : i.1 + 1 < 2 * w + h
            · have ha := hgi.2.2.1 (by omega) (by omega)
              have hb := hgj.2.2.1 (by rw [hmod]; omega) (by rw [hmod]; omega)
              rw [hmod] at hb; omega
            · by_cases h3e : i.1 + 1 = 2 * w + h
              · have ha := hgi.2.2.1 (by omega) (by omega)
                have hb := hgj.2.2.2 (by rw [hmod]; omega)
                rw [hmod] at hb; omega
              · have ha := hgi.2.2.2 (by omega)
                have hb := hgj.2.2.2 (by rw [hmod]; omega)
                rw [hmod] at hb; omega

/-- Basic structural properties of `rectPerim`: membership, length, `Nodup`, cyclic `CellGridAdj`,
and exact positions of the 4 sides. -/
public theorem rectPerim_props {a b : ℕ} (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr : r₁.1 < r₂.1) (hc : c₁.1 < c₂.1) :
    let P := rectPerim r₁ r₂ c₁ c₂ hr hc
    P.length = 2 * (c₂.1 - c₁.1) + 2 * (r₂.1 - r₁.1) ∧
    P.Nodup ∧
    (∀ p, p ∈ P ↔
      (p.1 = r₁ ∧ c₁.1 ≤ p.2.1 ∧ p.2.1 ≤ c₂.1) ∨
      (p.1 = r₂ ∧ c₁.1 ≤ p.2.1 ∧ p.2.1 ≤ c₂.1) ∨
      (p.2 = c₁ ∧ r₁.1 ≤ p.1.1 ∧ p.1.1 ≤ r₂.1) ∨
      (p.2 = c₂ ∧ r₁.1 ≤ p.1.1 ∧ p.1.1 ≤ r₂.1)) ∧
    (∀ i : Fin P.length,
      CellGridAdj (P[i.1]'i.2) (P[(i.1 + 1) % P.length]'(Nat.mod_lt _ (by
        have : P.length = 2 * (c₂.1 - c₁.1) + 2 * (r₂.1 - r₁.1) := by simp [P, rectPerim]; omega
        omega)))) ∧
    (∀ (i : ℕ) (hi : i < P.length),
      let p := P[i]'hi
      let w := c₂.1 - c₁.1
      let h := r₂.1 - r₁.1
      (i < w → p.1.1 = r₁.1 ∧ p.2.1 = c₁.1 + i) ∧
      (w ≤ i → i < w + h → p.1.1 = r₁.1 + (i - w) ∧ p.2.1 = c₂.1) ∧
      (w + h ≤ i → i < 2 * w + h → p.1.1 = r₂.1 ∧ p.2.1 = c₂.1 - (i - (w + h))) ∧
      (2 * w + h ≤ i → p.1.1 = r₂.1 - (i - (2 * w + h)) ∧ p.2.1 = c₁.1)) :=
  ⟨rectPerim_length r₁ r₂ c₁ c₂ hr hc, rectPerim_nodup r₁ r₂ c₁ c₂ hr hc,
   rectPerim_mem r₁ r₂ c₁ c₂ hr hc, rectPerim_adj r₁ r₂ c₁ c₂ hr hc,
   rectPerim_getElem r₁ r₂ c₁ c₂ hr hc⟩

/-- **Rectangle separation theorem** for `GridPartition`: for any interior rectangle
`[r₁, r₂] × [c₁, c₂]` (`0 < r₁`, `r₁ + 2 ≤ r₂`, `r₂ + 1 < a`, `0 < c₁`, `c₁ + 2 ≤ c₂`, `c₂ + 1 < b`),
there exists a real cycle `C` in `Γ` supported on the perimeter cells `rectPerim r₁ r₂ c₁ c₂` that
places every strictly interior cell in `Γ.InStrictInner C` and every exterior cell (and every
unassigned vertex of `Γ`) outside `Γ.InClosedInner C`. -/
public theorem exists_rectCycle_separates {Γ : PlaneGraph} {a b : ℕ} (G : GridPartition Γ a b)
    (r₁ r₂ : Fin a) (c₁ c₂ : Fin b)
    (hr₁ : 0 < r₁.1) (hr : r₁.1 + 2 ≤ r₂.1) (hr₂ : r₂.1 + 1 < a)
    (hc₁ : 0 < c₁.1) (hc : c₁.1 + 2 ≤ c₂.1) (hc₂ : c₂.1 + 1 < b) :
    let P := rectPerim r₁ r₂ c₁ c₂ (by omega) (by omega)
    ∃ C : List (Fin Γ.map.F),
      Γ.IsRealCycle C ∧
      3 ≤ C.length ∧
      (∀ v, Γ.OnCycleVert C v → ∃ p ∈ P, v ∈ G.cell p.1 p.2) ∧
      (∀ p ∈ P, ∃ v ∈ G.cell p.1 p.2, Γ.OnCycleVert C v) ∧
      (∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < P.length) (hk₂ : k₂ < P.length), k₁ < k₂ →
        ∀ (i₁ i₂ : ℕ) (hi₁ : i₁ < C.length) (hi₂ : i₂ < C.length) (v₁ v₂ : ℕ),
          Γ.map.lab (C[i₁]'hi₁) = some v₁ → v₁ ∈ G.cell (P[k₁]'hk₁).1 (P[k₁]'hk₁).2 →
          Γ.map.lab (C[i₂]'hi₂) = some v₂ → v₂ ∈ G.cell (P[k₂]'hk₂).1 (P[k₂]'hk₂).2 →
          i₁ < i₂) ∧
      (∀ r c, r₁.1 < r.1 → r.1 < r₂.1 → c₁.1 < c.1 → c.1 < c₂.1 →
        ∀ v ∈ G.cell r c, Γ.InStrictInner C v) ∧
      (∀ r c, (r.1 < r₁.1 ∨ r₂.1 < r.1 ∨ c.1 < c₁.1 ∨ c₂.1 < c.1) →
        ∀ v ∈ G.cell r c, ¬ Γ.InClosedInner C v) ∧
      (∀ v ∈ Γ.verts, (∀ r c, v ∉ G.cell r c) → ¬ Γ.InClosedInner C v) := by
  intro P
  obtain ⟨hPlen, hPnodup, hPmem, hPadj, hPget⟩ := rectPerim_props r₁ r₂ c₁ c₂ (by omega) (by omega)
  have hP3 : 3 ≤ P.length := by
    have : P.length = 2 * (c₂.1 - c₁.1) + 2 * (r₂.1 - r₁.1) := hPlen
    omega
  obtain ⟨C, hC_real, hC3, hC_sub, hC_hit, hC_mono⟩ :=
    G.exists_cycle_of_cellLoop P hP3 hPnodup hPadj
  -- Define interior and exterior cell predicates.
  let InP : Fin a × Fin b → Prop := fun p => r₁.1 < p.1.1 ∧ p.1.1 < r₂.1 ∧ c₁.1 < p.2.1 ∧ p.2.1 < c₂.1
  let OutP : Fin a × Fin b → Prop := fun p => p.1.1 < r₁.1 ∨ r₂.1 < p.1.1 ∨ p.2.1 < c₁.1 ∨ c₂.1 < p.2.1
  -- Neither `InP` nor `OutP` intersects `P`.
  have hIn_notP : ∀ p, InP p → p ∉ P := fun p hp hmem => by
    rw [hPmem] at hmem
    rcases hp with ⟨h1, h2, h3, h4⟩
    rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ <;>
      [have := congrArg Fin.val heq; have := congrArg Fin.val heq;
       have := congrArg Fin.val heq; have := congrArg Fin.val heq] <;> omega
  have hOut_notP : ∀ p, OutP p → p ∉ P := fun p hp hmem => by
    rw [hPmem] at hmem
    rcases hmem with ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩
    · have := congrArg Fin.val heq; omega
    · have := congrArg Fin.val heq; omega
    · have := congrArg Fin.val heq; omega
    · have := congrArg Fin.val heq; omega
  have hcell_notC : ∀ p, p ∉ P → ∀ v ∈ G.cell p.1 p.2, ¬ Γ.OnCycleVert C v := by
    intro ⟨pr, pc⟩ hp v hv hCv
    rcases hC_sub v hCv with ⟨⟨qr, qc⟩, hqP, hqv⟩
    exact Finset.disjoint_left.mp (G.cell_disj pr pc qr qc (fun h => hp (h ▸ hqP))) hv hqv
  -- Connectivity of `InP` (rectangle interior) and `OutP` (hollow frame around `R`).
  have hIn_conn : ∀ p q : Fin a × Fin b, InP p → InP q →
      Relation.ReflTransGen (fun x y => InP x ∧ InP y ∧ CellGridAdj x y) p q := by
    intro p q hp hq
    exact (grid_walk_row InP p.1 p.2 q.2 fun c hc1 hc2 =>
      ⟨hp.1, hp.2.1, by dsimp only; omega, by dsimp only; omega⟩).trans
      (grid_walk_col InP p.1 q.1 q.2 fun r hr1 hr2 =>
        ⟨by dsimp only; omega, by dsimp only; omega, hq.2.2.1, hq.2.2.2⟩)
  have hOut_conn : ∀ p q : Fin a × Fin b, OutP p → OutP q →
      Relation.ReflTransGen (fun x y => OutP x ∧ OutP y ∧ CellGridAdj x y) p q := by
    let p0 : Fin a × Fin b := (⟨0, G.a_pos⟩, ⟨0, G.b_pos⟩)
    have hto0 : ∀ p : Fin a × Fin b, OutP p →
        Relation.ReflTransGen (fun x y => OutP x ∧ OutP y ∧ CellGridAdj x y) p p0 := by
      intro p hp
      rcases hp with hlt_r | hgt_r | hlt_c | hgt_c
      · exact (grid_walk_row OutP p.1 p.2 ⟨0, G.b_pos⟩ fun _ _ _ => Or.inl hlt_r).trans
          (grid_walk_col OutP p.1 ⟨0, G.a_pos⟩ ⟨0, G.b_pos⟩ fun _ _ _ => Or.inr (Or.inr (Or.inl hc₁)))
      · exact (grid_walk_row OutP p.1 p.2 ⟨0, G.b_pos⟩ fun _ _ _ => Or.inr (Or.inl hgt_r)).trans
          (grid_walk_col OutP p.1 ⟨0, G.a_pos⟩ ⟨0, G.b_pos⟩ fun _ _ _ => Or.inr (Or.inr (Or.inl hc₁)))
      · exact (grid_walk_col OutP p.1 ⟨0, G.a_pos⟩ p.2 fun _ _ _ => Or.inr (Or.inr (Or.inl hlt_c))).trans
          (grid_walk_row OutP ⟨0, G.a_pos⟩ p.2 ⟨0, G.b_pos⟩ fun _ _ _ => Or.inl hr₁)
      · exact (grid_walk_col OutP p.1 ⟨0, G.a_pos⟩ p.2 fun _ _ _ => Or.inr (Or.inr (Or.inr hgt_c))).trans
          (grid_walk_row OutP ⟨0, G.a_pos⟩ p.2 ⟨0, G.b_pos⟩ fun _ _ _ => Or.inl hr₁)
    have hrev : ∀ x y, Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) x y →
        Relation.ReflTransGen (fun u v => OutP u ∧ OutP v ∧ CellGridAdj u v) y x := by
      intro x y h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        exact (Relation.ReflTransGen.single
          ⟨hstep.2.1, hstep.1, by dsimp only [CellGridAdj] at hstep ⊢; omega⟩).trans ih
    intro p q hp hq
    exact (hto0 p hp).trans (hrev q p0 (hto0 q hq))
  -- Define `I_set` and `E_set` as vertex sets.
  let I_set : Set ℕ := {v | ∃ p, InP p ∧ v ∈ G.cell p.1 p.2}
  let E_set : Set ℕ := {v | ∃ p, OutP p ∧ v ∈ G.cell p.1 p.2}
  have hI_conn := G.cellUnion_connected InP hIn_conn
  have hE_conn := G.cellUnion_connected OutP hOut_conn
  -- Every vertex of `E_set` is outside `Γ.InClosedInner C` because `(0, 0) ∈ OutP` has a vertex on `Γ.outerFace`.
  obtain ⟨v₀, hv₀_cell, hv₀_outer⟩ := G.outer_cell
  have hv₀_E : v₀ ∈ E_set := ⟨(⟨0, G.a_pos⟩, ⟨0, G.b_pos⟩), Or.inl hr₁, hv₀_cell⟩
  have hE_out : ∀ v ∈ E_set, ¬ Γ.InClosedInner C v := by
    intro v hv
    obtain ⟨w, hw⟩ := hE_conn v hv v₀ hv₀_E
    have hnotC : ∀ x ∈ w.support, ¬ Γ.OnCycleVert C x := by
      intro x hx; rcases hw x hx with ⟨p, hOp, hxp⟩
      exact hcell_notC p (hOut_notP p hOp) x hxp
    rw [Γ.not_inClosedInner_iff_of_walk_avoiding hC_real.1 w hnotC]
    rintro (hC0 | hIn0)
    · exact hcell_notC (⟨0, G.a_pos⟩, ⟨0, G.b_pos⟩) (hOut_notP _ (Or.inl hr₁)) v₀ hv₀_cell hC0
    · exact Γ.not_inStrictInner_of_onOuterFace hC_real.1 hv₀_outer hIn0
  -- Now prove `∀ v ∈ I_set, Γ.InStrictInner C v` using alternating bridges to Top, Right, Bottom, Left!
  let p_top : Fin a × Fin b := (r₁, ⟨c₁.1 + 1, by omega⟩)
  let p_right : Fin a × Fin b := (⟨r₁.1 + 1, by omega⟩, c₂)
  let p_bot : Fin a × Fin b := (r₂, ⟨c₁.1 + 1, by omega⟩)
  let p_left : Fin a × Fin b := (⟨r₁.1 + 1, by omega⟩, c₁)
  -- Interior neighbors of `p_top` and `p_bot`.
  let q_top : Fin a × Fin b := (⟨r₁.1 + 1, by omega⟩, ⟨c₁.1 + 1, by omega⟩)
  let q_bot : Fin a × Fin b := (⟨r₂.1 - 1, by omega⟩, ⟨c₁.1 + 1, by omega⟩)
  -- Exterior neighbors of `p_right` and `p_left`.
  let q_right : Fin a × Fin b := (⟨r₁.1 + 1, by omega⟩, ⟨c₂.1 + 1, by omega⟩)
  let q_left : Fin a × Fin b := (⟨r₁.1 + 1, by omega⟩, ⟨c₁.1 - 1, by omega⟩)
  have hp_top_mem : p_top ∈ P := (hPmem p_top).mpr (Or.inl ⟨rfl, by dsimp only [p_top]; omega, by dsimp only [p_top]; omega⟩)
  have hp_right_mem : p_right ∈ P := (hPmem p_right).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only [p_right]; omega, by dsimp only [p_right]; omega⟩)))
  have hp_bot_mem : p_bot ∈ P := (hPmem p_bot).mpr (Or.inr (Or.inl ⟨rfl, by dsimp only [p_bot]; omega, by dsimp only [p_bot]; omega⟩))
  have hp_left_mem : p_left ∈ P := (hPmem p_left).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [p_left]; omega, by dsimp only [p_left]; omega⟩)))
  have hq_top_in : InP q_top := ⟨by dsimp only [q_top]; omega, by dsimp only [q_top]; omega, by dsimp only [q_top]; omega, by dsimp only [q_top]; omega⟩
  have hq_bot_in : InP q_bot := ⟨by dsimp only [q_bot]; omega, by dsimp only [q_bot]; omega, by dsimp only [q_bot]; omega, by dsimp only [q_bot]; omega⟩
  have hq_right_out : OutP q_right := Or.inr (Or.inr (Or.inr (by dsimp only [q_right]; omega)))
  have hq_left_out : OutP q_left := Or.inr (Or.inr (Or.inl (by dsimp only [q_left]; omega)))
  obtain ⟨ut, hut⟩ := G.cell_nonempty q_top.1 q_top.2
  obtain ⟨ub, hub⟩ := G.cell_nonempty q_bot.1 q_bot.2
  obtain ⟨ur, hur⟩ := G.cell_nonempty q_right.1 q_right.2
  obtain ⟨ul, hul⟩ := G.cell_nonempty q_left.1 q_left.2
  obtain ⟨B_top, v_top, hut_B, hB_top_sub, hB_top_av, hB_top_conn, hv_top_cell, hv_top_C, hb_top⟩ :=
    G.exists_bridge_to_cycle (p₀ := p_top) (p₁ := q_top) (by dsimp only [CellGridAdj, p_top, q_top]; omega)
      (hC_hit p_top hp_top_mem) (hcell_notC q_top (hIn_notP q_top hq_top_in)) hut
  obtain ⟨B_bot, v_bot, hub_B, hB_bot_sub, hB_bot_av, hB_bot_conn, hv_bot_cell, hv_bot_C, hb_bot⟩ :=
    G.exists_bridge_to_cycle (p₀ := p_bot) (p₁ := q_bot) (by dsimp only [CellGridAdj, p_bot, q_bot]; omega)
      (hC_hit p_bot hp_bot_mem) (hcell_notC q_bot (hIn_notP q_bot hq_bot_in)) hub
  obtain ⟨B_right, v_right, hur_B, hB_right_sub, hB_right_av, hB_right_conn, hv_right_cell, hv_right_C, hb_right⟩ :=
    G.exists_bridge_to_cycle (p₀ := p_right) (p₁ := q_right) (by dsimp only [CellGridAdj, p_right, q_right]; omega)
      (hC_hit p_right hp_right_mem) (hcell_notC q_right (hOut_notP q_right hq_right_out)) hur
  obtain ⟨B_left, v_left, hul_B, hB_left_sub, hB_left_av, hB_left_conn, hv_left_cell, hv_left_C, hb_left⟩ :=
    G.exists_bridge_to_cycle (p₀ := p_left) (p₁ := q_left) (by dsimp only [CellGridAdj, p_left, q_left]; omega)
      (hC_hit p_left hp_left_mem) (hcell_notC q_left (hOut_notP q_left hq_left_out)) hul
  -- Build `K₁ = I_set ∪ B_top ∪ B_bot` and `K₂ = E_set ∪ B_right ∪ B_left`.
  let K₁ : Set ℕ := I_set ∪ B_top ∪ B_bot
  let K₂ : Set ℕ := E_set ∪ B_right ∪ B_left
  have hK₁_cells : ∀ x ∈ K₁, ∃ p, (InP p ∨ p = p_top ∨ p = p_bot) ∧ x ∈ G.cell p.1 p.2 := by
    rintro x ((⟨p, hp, hx⟩ | hx) | hx)
    · exact ⟨p, Or.inl hp, hx⟩
    · rcases hB_top_sub x hx with h1 | h2
      · exact ⟨q_top, Or.inl hq_top_in, h1⟩
      · exact ⟨p_top, Or.inr (Or.inl rfl), h2⟩
    · rcases hB_bot_sub x hx with h1 | h2
      · exact ⟨q_bot, Or.inl hq_bot_in, h1⟩
      · exact ⟨p_bot, Or.inr (Or.inr rfl), h2⟩
  have hK₂_cells : ∀ x ∈ K₂, ∃ p, (OutP p ∨ p = p_right ∨ p = p_left) ∧ x ∈ G.cell p.1 p.2 := by
    rintro x ((⟨p, hp, hx⟩ | hx) | hx)
    · exact ⟨p, Or.inl hp, hx⟩
    · rcases hB_right_sub x hx with h1 | h2
      · exact ⟨q_right, Or.inl hq_right_out, h1⟩
      · exact ⟨p_right, Or.inr (Or.inl rfl), h2⟩
    · rcases hB_left_sub x hx with h1 | h2
      · exact ⟨q_left, Or.inl hq_left_out, h1⟩
      · exact ⟨p_left, Or.inr (Or.inr rfl), h2⟩
  have hKdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p₁, hp₁, hxp₁⟩ := hK₁_cells x hx1
    obtain ⟨p₂, hp₂, hxp₂⟩ := hK₂_cells x hx2
    have hne : p₁ ≠ p₂ := by
      intro heq; subst heq
      rcases hp₁ with hI | rfl | rfl <;> rcases hp₂ with hO | h2 | h2
      · rcases hI with ⟨a1, a2, a3, a4⟩; rcases hO with h | h | h | h <;> omega
      · subst h2; rcases hI with ⟨_, _, _, a4⟩; dsimp only [p_right] at a4; omega
      · subst h2; rcases hI with ⟨_, _, a3, _⟩; dsimp only [p_left] at a3; omega
      · rcases hO with h | h | h | h <;> dsimp only [p_top] at h <;> omega
      · have := congrArg (fun p => p.1.1) h2; dsimp only [p_top, p_right] at this; omega
      · have := congrArg (fun p => p.1.1) h2; dsimp only [p_top, p_left] at this; omega
      · rcases hO with h | h | h | h <;> dsimp only [p_bot] at h <;> omega
      · have := congrArg (fun p => p.1.1) h2; dsimp only [p_bot, p_right] at this; omega
      · have := congrArg (fun p => p.1.1) h2; dsimp only [p_bot, p_left] at this; omega
    exact Finset.disjoint_left.mp (G.cell_disj p₁.1 p₁.2 p₂.1 p₂.2 hne) hxp₁ hxp₂
  have hK₁_av : ∀ x ∈ K₁, ¬ Γ.OnCycleVert C x := by
    rintro x ((⟨p, hp, hx⟩ | hx) | hx)
    · exact hcell_notC p (hIn_notP p hp) x hx
    · exact hB_top_av x hx
    · exact hB_bot_av x hx
  have hK₂_av : ∀ x ∈ K₂, ¬ Γ.OnCycleVert C x := by
    rintro x ((⟨p, hp, hx⟩ | hx) | hx)
    · exact hcell_notC p (hOut_notP p hp) x hx
    · exact hB_right_av x hx
    · exact hB_left_av x hx
  -- Helper for union of a connected base and two attached connected bridges.
  have hunion_conn : ∀ (A B₁ B₂ : Set ℕ) (a₁ a₂ : ℕ),
      a₁ ∈ A → a₁ ∈ B₁ → a₂ ∈ A → a₂ ∈ B₂ →
      (∀ u ∈ A, ∀ v ∈ A, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ A) →
      (∀ u ∈ B₁, ∀ v ∈ B₁, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ B₁) →
      (∀ u ∈ B₂, ∀ v ∈ B₂, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ B₂) →
      ∀ u ∈ A ∪ B₁ ∪ B₂, ∀ v ∈ A ∪ B₁ ∪ B₂,
        ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ A ∪ B₁ ∪ B₂ := by
    intro A B₁ B₂ a₁ a₂ ha₁A ha₁B ha₂A ha₂B hA hB₁ hB₂
    have hto : ∀ u ∈ A ∪ B₁ ∪ B₂, ∃ w : Γ.adj.Walk u a₁, ∀ z ∈ w.support, z ∈ A ∪ B₁ ∪ B₂ := by
      rintro u ((hu | hu) | hu)
      · obtain ⟨w, hw⟩ := hA u hu a₁ ha₁A
        exact ⟨w, fun z hz => Or.inl (Or.inl (hw z hz))⟩
      · obtain ⟨w, hw⟩ := hB₁ u hu a₁ ha₁B
        exact ⟨w, fun z hz => Or.inl (Or.inr (hw z hz))⟩
      · obtain ⟨w₁, hw₁⟩ := hB₂ u hu a₂ ha₂B
        obtain ⟨w₂, hw₂⟩ := hA a₂ ha₂A a₁ ha₁A
        refine ⟨w₁.append w₂, fun z hz => ?_⟩
        rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
        · exact Or.inr (hw₁ z h1)
        · exact Or.inl (Or.inl (hw₂ z h2))
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto u hu
    obtain ⟨wv, hwv⟩ := hto v hv
    refine ⟨wu.append wv.reverse, fun z hz => ?_⟩
    rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
    · exact hwu z h1
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
      exact hwv z h2
  have hK₁_conn := hunion_conn I_set B_top B_bot ut ub
    ⟨q_top, hq_top_in, hut⟩ hut_B ⟨q_bot, hq_bot_in, hub⟩ hub_B hI_conn hB_top_conn hB_bot_conn
  have hK₂_conn := hunion_conn E_set B_right B_left ur ul
    ⟨q_right, hq_right_out, hur⟩ hur_B ⟨q_left, hq_left_out, hul⟩ hul_B hE_conn hB_right_conn hB_left_conn
  -- Locate the 4 attachment vertices in `C` and show their indices satisfy `i_top < i_right < i_bot < i_left`.
  have hfind_C : ∀ {v : ℕ}, Γ.OnCycleVert C v →
      ∃ (i : ℕ) (hi : i < C.length), Γ.map.lab (C[i]'hi) = some v := by
    rintro v ⟨c, hc, hlab⟩
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    exact ⟨i, hi, hlab⟩
  obtain ⟨i_top, hi_top, hl_top⟩ := hfind_C hv_top_C
  obtain ⟨i_right, hi_right, hl_right⟩ := hfind_C hv_right_C
  obtain ⟨i_bot, hi_bot, hl_bot⟩ := hfind_C hv_bot_C
  obtain ⟨i_left, hi_left, hl_left⟩ := hfind_C hv_left_C
  -- Explicit indices of `p_top, p_right, p_bot, p_left` in `P = rectPerim`.
  let w := c₂.1 - c₁.1
  let h := r₂.1 - r₁.1
  have hPlen' : P.length = 2 * w + 2 * h := hPlen
  have hP_top_idx : 1 < P.length ∧ P[1]'(by omega) = p_top := by
    have hlt : 1 < P.length := by omega
    refine ⟨hlt, ?_⟩
    have hg := (hPget 1 hlt).1 (by omega)
    change (P[1]'hlt).1.1 = r₁.1 ∧ (P[1]'hlt).2.1 = c₁.1 + 1 at hg
    exact Prod.ext (Fin.ext hg.1) (Fin.ext hg.2)
  have hP_right_idx : w + 1 < P.length ∧ P[w + 1]'(by omega) = p_right := by
    have hlt : w + 1 < P.length := by omega
    refine ⟨hlt, ?_⟩
    have hg := (hPget (w + 1) hlt).2.1 (by dsimp only [w]; omega) (by dsimp only [w, h]; omega)
    change (P[w + 1]'hlt).1.1 = r₁.1 + (w + 1 - (c₂.1 - c₁.1)) ∧ (P[w + 1]'hlt).2.1 = c₂.1 at hg
    exact Prod.ext (Fin.ext (by rw [hg.1]; dsimp only [w, p_right]; omega)) (Fin.ext hg.2)
  have hP_bot_idx : w + h + (c₂.1 - (c₁.1 + 1)) < P.length ∧
      P[w + h + (c₂.1 - (c₁.1 + 1))]'(by omega) = p_bot := by
    have hlt : w + h + (c₂.1 - (c₁.1 + 1)) < P.length := by omega
    refine ⟨hlt, ?_⟩
    have hg := (hPget (w + h + (c₂.1 - (c₁.1 + 1))) hlt).2.2.1 (by dsimp only [w, h]; omega)
      (by dsimp only [w, h]; omega)
    change (P[w + h + (c₂.1 - (c₁.1 + 1))]'hlt).1.1 = r₂.1 ∧
           (P[w + h + (c₂.1 - (c₁.1 + 1))]'hlt).2.1 = c₂.1 - (w + h + (c₂.1 - (c₁.1 + 1)) - ((c₂.1 - c₁.1) + (r₂.1 - r₁.1))) at hg
    exact Prod.ext (Fin.ext hg.1) (Fin.ext (by rw [hg.2]; dsimp only [w, h, p_bot]; omega))
  have hP_left_idx : 2 * w + h + (r₂.1 - (r₁.1 + 1)) < P.length ∧
      P[2 * w + h + (r₂.1 - (r₁.1 + 1))]'(by omega) = p_left := by
    have hlt : 2 * w + h + (r₂.1 - (r₁.1 + 1)) < P.length := by omega
    refine ⟨hlt, ?_⟩
    have hg := (hPget (2 * w + h + (r₂.1 - (r₁.1 + 1))) hlt).2.2.2 (by dsimp only [w, h]; omega)
    change (P[2 * w + h + (r₂.1 - (r₁.1 + 1))]'hlt).1.1 = r₂.1 - (2 * w + h + (r₂.1 - (r₁.1 + 1)) - (2 * (c₂.1 - c₁.1) + (r₂.1 - r₁.1))) ∧
           (P[2 * w + h + (r₂.1 - (r₁.1 + 1))]'hlt).2.1 = c₁.1 at hg
    exact Prod.ext (Fin.ext (by rw [hg.1]; dsimp only [w, h, p_left]; omega)) (Fin.ext hg.2)
  have hi_12 : i_top < i_right :=
    hC_mono 1 (w + 1) hP_top_idx.1 hP_right_idx.1 (by omega)
      i_top i_right hi_top hi_right v_top v_right hl_top
      (by convert hv_top_cell using 2 <;> [exact congrArg Prod.fst hP_top_idx.2; exact congrArg Prod.snd hP_top_idx.2])
      hl_right
      (by convert hv_right_cell using 2 <;> [exact congrArg Prod.fst hP_right_idx.2; exact congrArg Prod.snd hP_right_idx.2])
  have hi_23 : i_right < i_bot :=
    hC_mono (w + 1) (w + h + (c₂.1 - (c₁.1 + 1))) hP_right_idx.1 hP_bot_idx.1 (by omega)
      i_right i_bot hi_right hi_bot v_right v_bot hl_right
      (by convert hv_right_cell using 2 <;> [exact congrArg Prod.fst hP_right_idx.2; exact congrArg Prod.snd hP_right_idx.2])
      hl_bot
      (by convert hv_bot_cell using 2 <;> [exact congrArg Prod.fst hP_bot_idx.2; exact congrArg Prod.snd hP_bot_idx.2])
  have hi_34 : i_bot < i_left :=
    hC_mono (w + h + (c₂.1 - (c₁.1 + 1))) (2 * w + h + (r₂.1 - (r₁.1 + 1))) hP_bot_idx.1 hP_left_idx.1
      (by omega) i_bot i_left hi_bot hi_left v_bot v_left hl_bot
      (by convert hv_bot_cell using 2 <;> [exact congrArg Prod.fst hP_bot_idx.2; exact congrArg Prod.snd hP_bot_idx.2])
      hl_left
      (by convert hv_left_cell using 2 <;> [exact congrArg Prod.fst hP_left_idx.2; exact congrArg Prod.snd hP_left_idx.2])
  -- Therefore `ut ∈ I_set` MUST lie in `Γ.InStrictInner C`!
  have hut_in : Γ.InStrictInner C ut := by
    by_contra hnot_in
    have hut_notCl : ¬ Γ.InClosedInner C ut := by
      rintro (hC_ut | hIn_ut)
      · exact hcell_notC q_top (hIn_notP q_top hq_top_in) ut hut hC_ut
      · exact hnot_in hIn_ut
    exact Γ.not_both_inStrictOuter_of_alternating hC_real hC3 hKdisj hK₁_av hK₂_av hK₁_conn hK₂_conn
      hi_12 hi_23 hi_34 hi_left hl_top hl_right hl_bot hl_left
      (let ⟨b, hb, ha⟩ := hb_top; ⟨b, Or.inl (Or.inr hb), ha⟩)
      (let ⟨b, hb, ha⟩ := hb_bot; ⟨b, Or.inr hb, ha⟩)
      (let ⟨b, hb, ha⟩ := hb_right; ⟨b, Or.inl (Or.inr hb), ha⟩)
      (let ⟨b, hb, ha⟩ := hb_left; ⟨b, Or.inr hb, ha⟩)
      ⟨ut, Or.inl (Or.inl ⟨q_top, hq_top_in, hut⟩), G.cell_sub _ _ hut, hut_notCl⟩
      ⟨v₀, Or.inl (Or.inl hv₀_E), G.cell_sub _ _ hv₀_cell, hE_out v₀ hv₀_E⟩
  -- Propagate `InStrictInner C` across all of `I_set`, and verify unassigned vertices.
  refine ⟨C, hC_real, hC3, hC_sub, hC_hit, hC_mono, ?_, ?_, ?_⟩
  · intro r c hr1 hr2 hc1 hc2 v hv
    obtain ⟨wk, hwk⟩ := hI_conn ut ⟨q_top, hq_top_in, hut⟩ v ⟨(r, c), ⟨hr1, hr2, hc1, hc2⟩, hv⟩
    have hav : ∀ x ∈ wk.support, ¬ Γ.OnCycleVert C x := by
      intro x hx; rcases hwk x hx with ⟨p, hIp, hxp⟩
      exact hcell_notC p (hIn_notP p hIp) x hxp
    exact (Γ.inStrictInner_iff_of_walk_avoiding hC_real.1 wk hav).mp hut_in
  · intro r c hOut v hv
    exact hE_out v ⟨(r, c), hOut, hv⟩
  · intro v hvV hnotcell
    obtain ⟨w_v, _, hw_outer, wk, hwk⟩ := G.outer_outside v hvV hnotcell
    have hav : ∀ x ∈ wk.support, ¬ Γ.OnCycleVert C x := by
      intro x hx hCx
      rcases hC_sub x hCx with ⟨p, hpP, hxp⟩
      have hp_int : 0 < p.1.1 ∧ p.1.1 + 1 < a ∧ 0 < p.2.1 ∧ p.2.1 + 1 < b := by
        rw [hPmem] at hpP
        rcases hpP with ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ <;>
          [have := congrArg Fin.val heq; have := congrArg Fin.val heq;
           have := congrArg Fin.val heq; have := congrArg Fin.val heq] <;> omega
      exact hwk x hx p.1 p.2 hp_int.1 hp_int.2.1 hp_int.2.2.1 hp_int.2.2.2 hxp
    rw [Γ.not_inClosedInner_iff_of_walk_avoiding hC_real.1 wk hav]
    rintro (hCw | hInw)
    · exact hav w_v (SimpleGraph.Walk.end_mem_support wk) hCw
    · exact Γ.not_inStrictInner_of_onOuterFace hC_real.1 hw_outer hInw

end GridPartition

/-! ## Part 3: `Workspace`, Observation 10.1, Concentric Rectangles, Separation -/

@[expose] public section

/-- A `q`-workspace (`[FLPSZ, Definition 10.2]`, p. 48) in a plane graph `Γ`: realized as the
interior `q × q` sub-block of an ambient `(q + 4) × (q + 4)` `GridPartition` (2-cell collar,
matching the apex-or-folio step of Lemma 14.1 and ensuring Observation 10.1 holds unconditionally
without outer chords). -/
structure Workspace (Γ : PlaneGraph) (q : ℕ) where
  /-- The ambient `(q + 4) × (q + 4)` grid partition enclosing the workspace with a 2-cell collar. -/
  ambient : GridPartition Γ (q + 4) (q + 4)

/-- The `(i, j)` cell `in(N_{i, j}) ∩ V(Γ)` of a `q`-workspace (`i, j : Fin q`). -/
def Workspace.cell {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (i j : Fin q) : Finset ℕ :=
  W.ambient.cell ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩

/-- The vertex set `in(M) ∩ V(Γ) = ⋃_{i, j} cell i j` of a `q`-workspace. -/
def Workspace.verts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) : Finset ℕ :=
  Finset.univ.biUnion fun p : Fin q × Fin q => W.cell p.1 p.2

end

namespace Workspace

public theorem cell_sub {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (i j : Fin q) :
    W.cell i j ⊆ Γ.verts :=
  W.ambient.cell_sub ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩

public theorem cell_sub_verts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (i j : Fin q) :
    W.cell i j ⊆ W.verts := by
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, hv⟩

public theorem verts_sub {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) : W.verts ⊆ Γ.verts := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨⟨i, j⟩, _, hvij⟩
  exact W.cell_sub i j hvij

public theorem mem_verts_iff {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (v : ℕ) :
    v ∈ W.verts ↔ ∃ i j : Fin q, v ∈ W.cell i j := by
  simp only [Workspace.verts, Finset.mem_biUnion, Finset.mem_univ, true_and, Prod.exists]

public theorem cell_nonempty {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (i j : Fin q) :
    (W.cell i j).Nonempty :=
  W.ambient.cell_nonempty ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩

public theorem cell_disj {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (i₁ j₁ i₂ j₂ : Fin q) (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (W.cell i₁ j₁) (W.cell i₂ j₂) := by
  apply W.ambient.cell_disj
  intro heq; apply hne
  have h1 := congrArg (fun p => p.1.1) heq
  have h2 := congrArg (fun p => p.2.1) heq
  exact Prod.ext (Fin.ext (by dsimp only at h1 ⊢; omega)) (Fin.ext (by dsimp only at h2 ⊢; omega))

public theorem cell_conn {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) (i j : Fin q)
    {u v : ℕ} (hu : u ∈ W.cell i j) (hv : v ∈ W.cell i j) :
    ∃ w : Γ.adj.Walk u v, ∀ x ∈ w.support, x ∈ W.cell i j :=
  W.ambient.cell_conn ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩ u hu v hv

public theorem cell_adj {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    {p₁ p₂ : Fin q × Fin q} (h : CellGridAdj p₁ p₂) :
    ∃ u ∈ W.cell p₁.1 p₁.2, ∃ v ∈ W.cell p₂.1 p₂.2, Γ.adj.Adj u v := by
  apply W.ambient.cell_adj (⟨p₁.1.1 + 2, by omega⟩, ⟨p₁.2.1 + 2, by omega⟩)
    (⟨p₂.1.1 + 2, by omega⟩, ⟨p₂.2.1 + 2, by omega⟩)
  dsimp only [CellGridAdj] at h ⊢; omega

/-- **Observation 10.1** (`[FLPSZ, Observation 10.1]`, p. 49): for every edge `{u, v} ∈ E(Γ)` with
`u ∈ W.cell i j`, either `v ∈ W.cell i' j'` with `|i - i'| ≤ 1` and `|j - j'| ≤ 1`, or
`(i ∈ {0, q - 1} ∨ j ∈ {0, q - 1})` and `v ∉ W.verts`. -/
public theorem observation_10_1 {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (i j : Fin q) {u v : ℕ} (hu : u ∈ W.cell i j) (hadj : Γ.adj.Adj u v) :
    (∃ i' j' : Fin q, v ∈ W.cell i' j' ∧
      Int.natAbs ((i.1 : ℤ) - i'.1) ≤ 1 ∧ Int.natAbs ((j.1 : ℤ) - j'.1) ≤ 1) ∨
    ((i.1 = 0 ∨ i.1 + 1 = q ∨ j.1 = 0 ∨ j.1 + 1 = q) ∧ v ∉ W.verts) := by
  let r₁ : Fin (q + 4) := ⟨i.1 + 1, by omega⟩
  let r₂ : Fin (q + 4) := ⟨i.1 + 3, by omega⟩
  let c₁ : Fin (q + 4) := ⟨j.1 + 1, by omega⟩
  let c₂ : Fin (q + 4) := ⟨j.1 + 3, by omega⟩
  obtain ⟨C, hC_real, _, _, _, _, hIn, hOut, hUn⟩ :=
    W.ambient.exists_rectCycle_separates r₁ r₂ c₁ c₂
      (by dsimp only [r₁]; omega) (by dsimp only [r₁, r₂]; omega) (by dsimp only [r₂]; omega)
      (by dsimp only [c₁]; omega) (by dsimp only [c₁, c₂]; omega) (by dsimp only [c₂]; omega)
  have hu_in : Γ.InStrictInner C u :=
    hIn ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
      (by dsimp only [r₁]; omega) (by dsimp only [r₂]; omega)
      (by dsimp only [c₁]; omega) (by dsimp only [c₂]; omega) u hu
  have hv_cl : Γ.InClosedInner C v := Γ.adj_closedInner_of_strictInner hC_real.1 hu_in hadj
  have hv_verts : v ∈ Γ.verts := (Γ.toFinSimpleGraph.adj_verts u v hadj).2
  -- `v` must belong to some ambient cell `(r, c)`.
  have hex_rc : ∃ r c : Fin (q + 4), v ∈ W.ambient.cell r c := by
    by_contra hnone
    push Not at hnone
    exact hUn v hv_verts hnone hv_cl
  obtain ⟨r, c, hvr⟩ := hex_rc
  -- `(r, c)` cannot be outside `[r₁, r₂] × [c₁, c₂]`.
  have hrc_in : r₁.1 ≤ r.1 ∧ r.1 ≤ r₂.1 ∧ c₁.1 ≤ c.1 ∧ c.1 ≤ c₂.1 := by
    by_contra hnot
    have hO : r.1 < r₁.1 ∨ r₂.1 < r.1 ∨ c.1 < c₁.1 ∨ c₂.1 < c.1 := by omega
    exact hOut r c hO v hvr hv_cl
  by_cases hW : 2 ≤ r.1 ∧ r.1 < q + 2 ∧ 2 ≤ c.1 ∧ c.1 < q + 2
  · left
    refine ⟨⟨r.1 - 2, by omega⟩, ⟨c.1 - 2, by omega⟩, ?_,
      by dsimp only [r₁, r₂] at hrc_in ⊢; omega,
      by dsimp only [c₁, c₂] at hrc_in ⊢; omega⟩
    dsimp only [Workspace.cell]
    have hr_eq : (⟨r.1 - 2 + 2, by omega⟩ : Fin (q + 4)) = r := Fin.ext (by dsimp only; omega)
    have hc_eq : (⟨c.1 - 2 + 2, by omega⟩ : Fin (q + 4)) = c := Fin.ext (by dsimp only; omega)
    rwa [hr_eq, hc_eq]
  · right
    refine ⟨by dsimp only [r₁, r₂, c₁, c₂] at hrc_in; omega, fun hvW => ?_⟩
    rcases (W.mem_verts_iff v).mp hvW with ⟨i', j', hvi'⟩
    have hne : (r, c) ≠ (⟨i'.1 + 2, by omega⟩, ⟨j'.1 + 2, by omega⟩) := by
      intro heq
      have h1 := congrArg (fun p => p.1.1) heq
      have h2 := congrArg (fun p => p.2.1) heq
      dsimp only at h1 h2; omega
    exact Finset.disjoint_left.mp (W.ambient.cell_disj r c _ _ hne) hvr hvi'

/-- Convenience wrapper: for any sub-rectangle `[r₁, r₂] × [c₁, c₂]` inside `W` (`r₁ + 2 ≤ r₂`,
`c₁ + 2 ≤ c₂`), there is a real cycle `C` supported on its perimeter cells separating strictly
interior workspace cells from exterior workspace cells and all vertices outside `W.verts`. -/
public theorem exists_rectCycle_separates {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (r₁ r₂ c₁ c₂ : Fin q) (hr : r₁.1 + 2 ≤ r₂.1) (hc : c₁.1 + 2 ≤ c₂.1) :
    ∃ C : List (Fin Γ.map.F),
      Γ.IsRealCycle C ∧
      3 ≤ C.length ∧
      (∀ v, Γ.OnCycleVert C v → ∃ i j : Fin q,
        ((i = r₁ ∧ c₁.1 ≤ j.1 ∧ j.1 ≤ c₂.1) ∨ (i = r₂ ∧ c₁.1 ≤ j.1 ∧ j.1 ≤ c₂.1) ∨
         (j = c₁ ∧ r₁.1 ≤ i.1 ∧ i.1 ≤ r₂.1) ∨ (j = c₂ ∧ r₁.1 ≤ i.1 ∧ i.1 ≤ r₂.1)) ∧
        v ∈ W.cell i j) ∧
      (∀ i j : Fin q, r₁.1 < i.1 → i.1 < r₂.1 → c₁.1 < j.1 → j.1 < c₂.1 →
        ∀ v ∈ W.cell i j, Γ.InStrictInner C v) ∧
      (∀ i j : Fin q, (i.1 < r₁.1 ∨ r₂.1 < i.1 ∨ j.1 < c₁.1 ∨ c₂.1 < j.1) →
        ∀ v ∈ W.cell i j, ¬ Γ.InClosedInner C v) ∧
      (∀ v ∈ Γ.verts, v ∉ W.verts → ¬ Γ.InClosedInner C v) := by
  let ar₁ : Fin (q + 4) := ⟨r₁.1 + 2, by omega⟩
  let ar₂ : Fin (q + 4) := ⟨r₂.1 + 2, by omega⟩
  let ac₁ : Fin (q + 4) := ⟨c₁.1 + 2, by omega⟩
  let ac₂ : Fin (q + 4) := ⟨c₂.1 + 2, by omega⟩
  obtain ⟨_, _, hPmem, _, _⟩ := GridPartition.rectPerim_props ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega)
    (by dsimp only [ac₁, ac₂]; omega)
  obtain ⟨C, hC_real, hC3, hC_sub, _, _, hIn, hOut, hUn⟩ :=
    W.ambient.exists_rectCycle_separates ar₁ ar₂ ac₁ ac₂
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ac₁]; omega) (by dsimp only [ac₁, ac₂]; omega) (by dsimp only [ac₂]; omega)
  refine ⟨C, hC_real, hC3, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases hC_sub v hv with ⟨⟨r, c⟩, hp, hvr⟩
    rw [hPmem] at hp
    have hbounds : 2 ≤ r.1 ∧ r.1 < q + 2 ∧ 2 ≤ c.1 ∧ c.1 < q + 2 := by
      rcases hp with ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ <;>
        [have := congrArg Fin.val heq; have := congrArg Fin.val heq;
         have := congrArg Fin.val heq; have := congrArg Fin.val heq] <;>
        dsimp only [ar₁, ar₂, ac₁, ac₂] at * <;> omega
    let i : Fin q := ⟨r.1 - 2, by omega⟩
    let j : Fin q := ⟨c.1 - 2, by omega⟩
    have hr_eq : (⟨i.1 + 2, by omega⟩ : Fin (q + 4)) = r := Fin.ext (by dsimp only [i]; omega)
    have hc_eq : (⟨j.1 + 2, by omega⟩ : Fin (q + 4)) = c := Fin.ext (by dsimp only [j]; omega)
    refine ⟨i, j, ?_, by dsimp only [Workspace.cell]; rwa [hr_eq, hc_eq]⟩
    rcases hp with ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩ | ⟨heq, h1, h2⟩
    · left; have := congrArg Fin.val heq; dsimp only [ar₁, ac₁, ac₂] at *; exact ⟨Fin.ext (by dsimp only [i]; omega), by dsimp only [j]; omega, by dsimp only [j]; omega⟩
    · right; left; have := congrArg Fin.val heq; dsimp only [ar₂, ac₁, ac₂] at *; exact ⟨Fin.ext (by dsimp only [i]; omega), by dsimp only [j]; omega, by dsimp only [j]; omega⟩
    · right; right; left; have := congrArg Fin.val heq; dsimp only [ar₁, ar₂, ac₁] at *; exact ⟨Fin.ext (by dsimp only [j]; omega), by dsimp only [i]; omega, by dsimp only [i]; omega⟩
    · right; right; right; have := congrArg Fin.val heq; dsimp only [ar₁, ar₂, ac₂] at *; exact ⟨Fin.ext (by dsimp only [j]; omega), by dsimp only [i]; omega, by dsimp only [i]; omega⟩
  · intro i j hi1 hi2 hj1 hj2 v hv
    exact hIn ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ac₁]; omega) (by dsimp only [ac₂]; omega) v hv
  · intro i j hO v hv
    exact hOut ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
      (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega) v hv
  · intro v hvV hvNotW
    by_cases hex : ∃ r c : Fin (q + 4), v ∈ W.ambient.cell r c
    · rcases hex with ⟨r, c, hvr⟩
      have hO : r.1 < ar₁.1 ∨ ar₂.1 < r.1 ∨ c.1 < ac₁.1 ∨ ac₂.1 < c.1 := by
        by_contra hnot
        have hb : 2 ≤ r.1 ∧ r.1 < q + 2 ∧ 2 ≤ c.1 ∧ c.1 < q + 2 := by
          dsimp only [ar₁, ar₂, ac₁, ac₂] at hnot; omega
        apply hvNotW
        rw [W.mem_verts_iff]
        refine ⟨⟨r.1 - 2, by omega⟩, ⟨c.1 - 2, by omega⟩, ?_⟩
        dsimp only [Workspace.cell]
        have hr_eq : (⟨r.1 - 2 + 2, by omega⟩ : Fin (q + 4)) = r := Fin.ext (by dsimp only; omega)
        have hc_eq : (⟨c.1 - 2 + 2, by omega⟩ : Fin (q + 4)) = c := Fin.ext (by dsimp only; omega)
        rwa [hr_eq, hc_eq]
      exact hOut r c hO v hvr
    · push Not at hex
      exact hUn v hvV hex

/-- Strictly nested rectangles in a workspace produce a `Γ.IsConcentric` sequence of real cycles.
Used directly to wrap `𝒜₁, 𝒜₂, 𝒜₃, 𝒜₄` in Lemma 11.3. -/
public theorem exists_concentric_of_nested_rects {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (s : ℕ) (r₁ r₂ c₁ c₂ : Fin (s + 1) → Fin q)
    (h0r : (r₁ ⟨0, Nat.zero_lt_succ s⟩).1 + 2 ≤ (r₂ ⟨0, Nat.zero_lt_succ s⟩).1)
    (h0c : (c₁ ⟨0, Nat.zero_lt_succ s⟩).1 + 2 ≤ (c₂ ⟨0, Nat.zero_lt_succ s⟩).1)
    (hnest : ∀ (k : ℕ) (hk : k < s),
      (r₁ ⟨k + 1, by omega⟩).1 < (r₁ ⟨k, by omega⟩).1 ∧
      (r₂ ⟨k, by omega⟩).1 < (r₂ ⟨k + 1, by omega⟩).1 ∧
      (c₁ ⟨k + 1, by omega⟩).1 < (c₁ ⟨k, by omega⟩).1 ∧
      (c₂ ⟨k, by omega⟩).1 < (c₂ ⟨k + 1, by omega⟩).1) :
    ∃ C : Fin (s + 1) → List (Fin Γ.map.F),
      Γ.IsConcentric s C ∧
      (∀ k : Fin (s + 1), ∀ v, Γ.OnCycleVert (C k) v →
        ∃ i j : Fin q,
          (r₁ k).1 ≤ i.1 ∧ i.1 ≤ (r₂ k).1 ∧ (c₁ k).1 ≤ j.1 ∧ j.1 ≤ (c₂ k).1 ∧
          v ∈ W.cell i j) ∧
      (∀ i j : Fin q,
        (r₁ ⟨0, Nat.zero_lt_succ s⟩).1 < i.1 → i.1 < (r₂ ⟨0, Nat.zero_lt_succ s⟩).1 →
        (c₁ ⟨0, Nat.zero_lt_succ s⟩).1 < j.1 → j.1 < (c₂ ⟨0, Nat.zero_lt_succ s⟩).1 →
        ∀ v ∈ W.cell i j, Γ.InStrictInner (C ⟨0, Nat.zero_lt_succ s⟩) v) ∧
      (∀ i j : Fin q,
        (i.1 < (r₁ ⟨s, by omega⟩).1 ∨ (r₂ ⟨s, by omega⟩).1 < i.1 ∨
         j.1 < (c₁ ⟨s, by omega⟩).1 ∨ (c₂ ⟨s, by omega⟩).1 < j.1) →
        ∀ v ∈ W.cell i j, ¬ Γ.InClosedInner (C ⟨s, by omega⟩) v) ∧
      (∀ v ∈ Γ.verts, v ∉ W.verts → ¬ Γ.InClosedInner (C ⟨s, by omega⟩) v) := by
  classical
  -- Inductively check `r₁ k + 2 ≤ r₂ k` and `c₁ k + 2 ≤ c₂ k` for all `k`.
  have hwide : ∀ k : Fin (s + 1), (r₁ k).1 + 2 ≤ (r₂ k).1 ∧ (c₁ k).1 + 2 ≤ (c₂ k).1 := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact ⟨h0r, h0c⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := hnest k (by omega)
      exact ⟨by omega, by omega⟩
  have hmono_lt : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < k₂) (hk₂ : k₂ ≤ s),
      (r₁ ⟨k₂, by omega⟩).1 < (r₁ ⟨k₁, by omega⟩).1 ∧
      (r₂ ⟨k₁, by omega⟩).1 < (r₂ ⟨k₂, by omega⟩).1 ∧
      (c₁ ⟨k₂, by omega⟩).1 < (c₁ ⟨k₁, by omega⟩).1 ∧
      (c₂ ⟨k₁, by omega⟩).1 < (c₂ ⟨k₂, by omega⟩).1 := by
    intro k₁ k₂ hk₁ hk₂
    induction k₂ with
    | zero => omega
    | succ k₂ ih =>
      obtain ⟨a1, a2, a3, a4⟩ := hnest k₂ (by omega)
      by_cases heq : k₁ = k₂
      · subst heq; exact ⟨a1, a2, a3, a4⟩
      · obtain ⟨b1, b2, b3, b4⟩ := ih (by omega) (by omega)
        exact ⟨by omega, by omega, by omega, by omega⟩
  have hpick : ∀ k : Fin (s + 1), _ := fun k =>
    W.exists_rectCycle_separates (r₁ k) (r₂ k) (c₁ k) (c₂ k) (hwide k).1 (hwide k).2
  let C : Fin (s + 1) → List (Fin Γ.map.F) := fun k => Classical.choose (hpick k)
  have hspec : ∀ k : Fin (s + 1),
      Γ.IsRealCycle (C k) ∧ 3 ≤ (C k).length ∧
      (∀ v, Γ.OnCycleVert (C k) v → ∃ i j : Fin q,
        ((i = r₁ k ∧ (c₁ k).1 ≤ j.1 ∧ j.1 ≤ (c₂ k).1) ∨ (i = r₂ k ∧ (c₁ k).1 ≤ j.1 ∧ j.1 ≤ (c₂ k).1) ∨
         (j = c₁ k ∧ (r₁ k).1 ≤ i.1 ∧ i.1 ≤ (r₂ k).1) ∨ (j = c₂ k ∧ (r₁ k).1 ≤ i.1 ∧ i.1 ≤ (r₂ k).1)) ∧
        v ∈ W.cell i j) ∧
      (∀ i j : Fin q, (r₁ k).1 < i.1 → i.1 < (r₂ k).1 → (c₁ k).1 < j.1 → j.1 < (c₂ k).1 →
        ∀ v ∈ W.cell i j, Γ.InStrictInner (C k) v) ∧
      (∀ i j : Fin q, (i.1 < (r₁ k).1 ∨ (r₂ k).1 < i.1 ∨ j.1 < (c₁ k).1 ∨ (c₂ k).1 < j.1) →
        ∀ v ∈ W.cell i j, ¬ Γ.InClosedInner (C k) v) ∧
      (∀ v ∈ Γ.verts, v ∉ W.verts → ¬ Γ.InClosedInner (C k) v) :=
    fun k => Classical.choose_spec (hpick k)
  have hbox : ∀ k : Fin (s + 1), ∀ v, Γ.OnCycleVert (C k) v →
      ∃ i j : Fin q, (r₁ k).1 ≤ i.1 ∧ i.1 ≤ (r₂ k).1 ∧ (c₁ k).1 ≤ j.1 ∧ j.1 ≤ (c₂ k).1 ∧
        v ∈ W.cell i j := by
    intro k v hv
    rcases (hspec k).2.2.1 v hv with ⟨i, j, hper, hvij⟩
    rcases hper with ⟨hi, h1, h2⟩ | ⟨hi, h1, h2⟩ | ⟨hj, h1, h2⟩ | ⟨hj, h1, h2⟩
    · exact ⟨i, j, by rw [hi], by rw [hi]; have := (hwide k).1; omega, h1, h2, hvij⟩
    · exact ⟨i, j, by rw [hi]; have := (hwide k).1; omega, by rw [hi], h1, h2, hvij⟩
    · exact ⟨i, j, h1, h2, by rw [hj], by rw [hj]; have := (hwide k).2; omega, hvij⟩
    · exact ⟨i, j, h1, h2, by rw [hj]; have := (hwide k).2; omega, by rw [hj], hvij⟩
  have hstep_in : ∀ (k : ℕ) (hk : k < s), ∀ v,
      Γ.OnCycleVert (C ⟨k, by omega⟩) v → Γ.InStrictInner (C ⟨k + 1, by omega⟩) v := by
    intro k hk v hv
    rcases hbox ⟨k, by omega⟩ v hv with ⟨i, j, h1, h2, h3, h4, hvij⟩
    obtain ⟨n1, n2, n3, n4⟩ := hnest k hk
    exact (hspec ⟨k + 1, by omega⟩).2.2.2.1 i j (by omega) (by omega) (by omega) (by omega) v hvij
  have hdisj_C : ∀ k₁ k₂ : Fin (s + 1), k₁ ≠ k₂ →
      ∀ v, ¬ (Γ.OnCycleVert (C k₁) v ∧ Γ.OnCycleVert (C k₂) v) := by
    intro k₁ k₂ hne v ⟨h1, h2⟩
    have hlt_aux : ∀ (a b : Fin (s + 1)), a.1 < b.1 →
        Γ.OnCycleVert (C a) v → Γ.OnCycleVert (C b) v → False := by
      intro a b hab ha hb
      rcases hbox a v ha with ⟨i, j, r1a, r2a, c1a, c2a, hvij⟩
      obtain ⟨m1, m2, m3, m4⟩ := hmono_lt a.1 b.1 hab (by omega)
      simp only [Fin.eta] at m1 m2 m3 m4
      have hstr : Γ.InStrictInner (C b) v :=
        (hspec b).2.2.2.1 i j (by omega) (by omega) (by omega) (by omega) v hvij
      exact hstr.2.1 hb
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_aux k₁ k₂ hlt h1 h2
    · exact hlt_aux k₂ k₁ hgt h2 h1
  exact ⟨C, ⟨fun k => (hspec k).1, hdisj_C, hstep_in⟩, hbox,
    (hspec ⟨0, Nat.zero_lt_succ s⟩).2.2.2.1,
    (hspec ⟨s, by omega⟩).2.2.2.2.1,
    (hspec ⟨s, by omega⟩).2.2.2.2.2⟩

/-- Existence of a `c`-oriented column in a `q`-workspace (`0 < q`): a simple path in `Γ` starting
in `W.cell 0 c`, ending in `W.cell (q - 1) c`, visiting only column `c`, with exact transition
edges from row `i` to row `i + 1`. -/
public theorem exists_orientedColumn {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (c : Fin q) :
    ∃ (u v : ℕ) (P : Γ.adj.Walk u v),
      u ∈ W.cell ⟨0, hq⟩ c ∧
      v ∈ W.cell ⟨q - 1, by omega⟩ c ∧
      P.IsPath ∧
      (∀ x ∈ P.support, ∃ i : Fin q, x ∈ W.cell i c) ∧
      (∀ (i : ℕ) (hi : i + 1 < q),
        ∃! e : Sym2 ℕ, e ∈ P.edges ∧
          ∃ a b : ℕ, e = s(a, b) ∧ a ∈ W.cell ⟨i, by omega⟩ c ∧ b ∈ W.cell ⟨i + 1, hi⟩ c) := by
  classical
  -- Induct on `k` (`1 ≤ k ≤ q`) to build a simple path from `W.cell 0 c` to any vertex in `W.cell (k - 1) c`
  -- visiting only rows `0 .. k - 1` of column `c` with unique transitions between consecutive rows.
  have hbuild : ∀ (k : ℕ) (hk : 0 < k) (hkq : k ≤ q),
      ∃ (u v : ℕ) (P : Γ.adj.Walk u v),
        u ∈ W.cell ⟨0, hq⟩ c ∧
        v ∈ W.cell ⟨k - 1, by omega⟩ c ∧
        P.IsPath ∧
        (∀ x ∈ P.support, ∃ i : Fin q, i.1 < k ∧ x ∈ W.cell i c) ∧
        (∀ (i : ℕ) (hi : i + 1 < k),
          ∃! e : Sym2 ℕ, e ∈ P.edges ∧
            ∃ a b : ℕ, e = s(a, b) ∧ a ∈ W.cell ⟨i, by omega⟩ c ∧ b ∈ W.cell ⟨i + 1, by omega⟩ c) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hkq
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨u, hu⟩ := W.cell_nonempty ⟨0, hq⟩ c
        refine ⟨u, u, .nil, hu, hu, SimpleGraph.Walk.IsPath.nil, ?_, fun i hi => by omega⟩
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact ⟨⟨0, hq⟩, by omega, hx ▸ hu⟩
      · obtain ⟨u, v, P, hu, hv, hPpath, hPsupp, hPtrans⟩ := ih (by omega) (by omega)
        -- Step from row `k - 1` to row `k` inside column `c`.
        obtain ⟨a, ha, b, hb, hab⟩ :=
          W.cell_adj (p₁ := (⟨k - 1, by omega⟩, c)) (p₂ := (⟨k, by omega⟩, c))
            (by dsimp only [CellGridAdj]; omega)
        -- Connect `v` to `a` inside `W.cell (k - 1) c` and take a shortest/simple path!
        obtain ⟨w_va, hw_va⟩ := W.cell_conn ⟨k - 1, by omega⟩ c hv ha
        let S_last : Finset ℕ := W.cell ⟨k - 1, by omega⟩ c
        have hex_last : ∃ x ∈ P.support, x ∈ S_last := ⟨v, SimpleGraph.Walk.end_mem_support P, hv⟩
        obtain ⟨v₁, hv₁S, P₁, P₂, hPeq, hP₁_av⟩ :=
          walk_first_mem (G := Γ.toFinSimpleGraph) S_last P hex_last
        change Γ.adj.Walk u v₁ at P₁
        change Γ.adj.Walk v₁ v at P₂
        change P = P₁.append P₂ at hPeq
        have hP₁_path : P₁.IsPath := by
          have := hPpath.support_nodup
          rw [hPeq, SimpleGraph.Walk.support_append] at this
          rw [SimpleGraph.Walk.isPath_def]
          exact this.sublist (List.sublist_append_left _ _)
        obtain ⟨w₁, hw₁⟩ := W.cell_conn ⟨k - 1, by omega⟩ c hv₁S ha
        let q₁ := w₁.toPath.1
        have hq₁_path : q₁.IsPath := w₁.toPath.2
        have hq₁_cell : ∀ x ∈ q₁.support, x ∈ W.cell ⟨k - 1, by omega⟩ c :=
          fun x hx => hw₁ x (SimpleGraph.Walk.support_toPath_subset_support w₁ hx)
        -- `P₁` and `q₁` meet ONLY at `v₁` (because `P₁.support.dropLast` avoids `W.cell (k - 1) c`).
        let P' : Γ.adj.Walk u b := (P₁.append q₁).append (.cons hab .nil)
        have hP'_supp : ∀ x ∈ P'.support, ∃ i : Fin q, i.1 < k + 1 ∧ x ∈ W.cell i c := by
          intro x hx
          rcases (walk_mem_support_append_iff _ _).mp hx with h12 | h3
          · rcases (walk_mem_support_append_iff _ _).mp h12 with h1 | h2
            · have hxP : x ∈ P.support := by
                rw [hPeq]; exact (walk_mem_support_append_iff _ _).mpr (Or.inl h1)
              rcases hPsupp x hxP with ⟨i, hi, hxi⟩
              exact ⟨i, by omega, hxi⟩
            · exact ⟨⟨k - 1, by omega⟩, by dsimp only; omega, hq₁_cell x h2⟩
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h3
            rcases h3 with rfl | rfl
            · exact ⟨⟨k - 1, by omega⟩, by dsimp only; omega, ha⟩
            · exact ⟨⟨k, by omega⟩, by dsimp only; omega, hb⟩
        have hP₁q₁_nodup : (P₁.append q₁).support.Nodup := by
          rw [SimpleGraph.Walk.support_append, List.nodup_append]
          refine ⟨hP₁_path.support_nodup, hq₁_path.support_nodup.tail, fun x hx1 y hy2 hxy => ?_⟩
          subst hxy
          have hx_cell : x ∈ W.cell ⟨k - 1, by omega⟩ c :=
            hq₁_cell x (List.mem_of_mem_tail hy2)
          have hne_v1 : x ≠ v₁ := by
            intro hxv
            have hnd := hq₁_path.support_nodup
            have hcons : q₁.support = v₁ :: q₁.support.tail := by
              cases hq : q₁ with
              | nil => rw [hq] at hy2; simp at hy2
              | cons _ _ => simp
            rw [hcons, List.nodup_cons] at hnd
            exact hnd.1 (hxv ▸ hy2)
          have hx_dl : x ∈ P₁.support.dropLast := by
            have hcons := List.dropLast_append_getLast P₁.support_ne_nil
            have hlast : P₁.support.getLast P₁.support_ne_nil = v₁ := SimpleGraph.Walk.getLast_support P₁
            rw [← hcons, hlast, List.mem_append, List.mem_singleton] at hx1
            exact hx1.resolve_right hne_v1
          exact hP₁_av x hx_dl hx_cell
        have hb_not_P₁q₁ : b ∉ (P₁.append q₁).support := by
          intro hb_in
          rcases (walk_mem_support_append_iff _ _).mp hb_in with h1 | h2
          · have hbP : b ∈ P.support := by
              rw [hPeq]; exact (walk_mem_support_append_iff _ _).mpr (Or.inl h1)
            rcases hPsupp b hbP with ⟨i, hi, hbi⟩
            exact Finset.disjoint_left.mp (W.cell_disj i c ⟨k, by omega⟩ c
              (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) hbi hb
          · exact Finset.disjoint_left.mp (W.cell_disj ⟨k - 1, by omega⟩ c ⟨k, by omega⟩ c
              (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) (hq₁_cell b h2) hb
        have hP'_path : P'.IsPath := by
          rw [SimpleGraph.Walk.isPath_def]
          dsimp only [P']
          rw [SimpleGraph.Walk.support_append]
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
          rw [List.nodup_append]
          refine ⟨hP₁q₁_nodup, List.nodup_singleton b, fun x hx1 y hy2 hxy => ?_⟩
          rw [List.mem_singleton] at hy2; subst hy2; subst hxy; exact hb_not_P₁q₁ hx1
        -- Verify unique transition edges for all `i + 1 < k + 1`.
        have hP'_edges : ∀ e, e ∈ P'.edges ↔
            e ∈ P₁.edges ∨ e ∈ q₁.edges ∨ e = s(a, b) := by
          intro e
          simp only [P', SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
            SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton, or_assoc]
        have hP₂_all_last : ∀ x ∈ P₂.support, x ∈ W.cell ⟨k - 1, by omega⟩ c := by
          intro x hx
          by_cases hk1 : k = 1
          · have hxP : x ∈ P.support := by
              rw [hPeq]; exact (walk_mem_support_append_iff _ _).mpr (Or.inr hx)
            rcases hPsupp x hxP with ⟨i, hi, hxi⟩
            have hi0 : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [← hi0]
          · -- `k ≥ 2`: `P₁` starts at `u ∈ row 0` and ends at `v₁ ∈ row (k - 1)`, so `P₁` crosses
            -- every boundary `j → j + 1` (`j + 1 < k`) at least once!
            -- Specifically, `P₁` uses an edge from row `k - 2` to row `k - 1`:
            have hP₁_cross : ∃ e ∈ P₁.edges, ∃ x₁ y₁, e = s(x₁, y₁) ∧
                x₁ ∈ W.cell ⟨k - 2, by omega⟩ c ∧ y₁ ∈ W.cell ⟨k - 1, by omega⟩ c := by
              have hu_ne : u ≠ v₁ := by
                intro heq; subst heq
                exact Finset.disjoint_left.mp (W.cell_disj ⟨0, hq⟩ c ⟨k - 1, by omega⟩ c
                  (fun h => by have := congrArg (fun p => p.1.1) h; dsimp only at this; omega)) hu hv₁S
              -- Take the last edge `(x₁, v₁)` of `P₁`! Since `P₁.support.dropLast` avoids row `k - 1`,
              -- `x₁` is in some row `j < k - 1`, and by `observation_10_1` `|j - (k - 1)| ≤ 1`, so `j = k - 2`!
              have hlast_e : ∀ {s t : ℕ} (w : Γ.adj.Walk s t), s ≠ t →
                  ∃ x₁, x₁ ∈ w.support.dropLast ∧ s(x₁, t) ∈ w.edges ∧ Γ.adj.Adj x₁ t := by
                intro s t w
                induction w with
                | nil => intro h; exact absurd rfl h
                | @cons p r m hpr rest ih =>
                  intro _
                  cases rest with
                  | nil => exact ⟨p, by simp, by simp, hpr⟩
                  | cons hrm rest2 =>
                    suffices ∀ {s' t' : ℕ} (w' : Γ.adj.Walk s' t'), 0 < w'.length →
                        ∃ x₁ ∈ w'.support.dropLast, s(x₁, t') ∈ w'.edges ∧ Γ.adj.Adj x₁ t' from
                      this (.cons hpr (.cons hrm rest2)) (by simp)
                    intro s' t' w'
                    induction w' with
                    | nil => intro h; simp at h
                    | @cons p' r' m' hp' rest' ih' =>
                      intro _
                      cases rest' with
                      | nil => exact ⟨p', by simp, by simp, hp'⟩
                      | cons hr' rest'' =>
                        obtain ⟨x₁, hx₁, he₁, ha₁⟩ := ih' (by simp)
                        refine ⟨x₁, ?_, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he₁, ha₁⟩
                        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil _)]
                        exact List.mem_cons_of_mem p' hx₁
              obtain ⟨x₁, hx₁_dl, hx₁_e, hx₁_adj⟩ := hlast_e P₁ hu_ne
              have hx₁P : x₁ ∈ P.support := by
                rw [hPeq]; exact (walk_mem_support_append_iff _ _).mpr (Or.inl (List.dropLast_subset _ hx₁_dl))
              rcases hPsupp x₁ hx₁P with ⟨j, hj_lt, hx₁_cell⟩
              have hj_ne : j.1 ≠ k - 1 := fun h =>
                hP₁_av x₁ hx₁_dl (show x₁ ∈ W.cell ⟨k - 1, by omega⟩ c by
                  have : j = ⟨k - 1, by omega⟩ := Fin.ext h; rwa [← this])
              have hobs := W.observation_10_1 j c hx₁_cell hx₁_adj
              have hj_eq : j = ⟨k - 2, by omega⟩ := by
                rcases hobs with ⟨i', j', hvi', hdi, _⟩ | ⟨_, hvNot⟩
                · have hi' : i' = ⟨k - 1, by omega⟩ := by
                    by_contra hne
                    exact Finset.disjoint_left.mp (W.cell_disj i' j' ⟨k - 1, by omega⟩ c
                      (fun h => hne (Prod.mk.inj h).1)) hvi' hv₁S
                  rw [hi'] at hdi; apply Fin.ext; dsimp only at hdi ⊢; omega
                · exact absurd (W.cell_sub_verts _ _ hv₁S) hvNot
              exact ⟨s(x₁, v₁), hx₁_e, x₁, v₁, rfl, hj_eq ▸ hx₁_cell, hv₁S⟩
            have hP₂_no_leave : ∀ y z, s(y, z) ∈ P₂.edges →
                y ∈ W.cell ⟨k - 1, by omega⟩ c → z ∈ W.cell ⟨k - 1, by omega⟩ c := by
              intro y z hyz hy_cell
              have hzP : z ∈ P.support := by
                rw [hPeq]; exact (walk_mem_support_append_iff _ _).mpr
                  (Or.inr (P₂.snd_mem_support_of_mem_edges hyz))
              rcases hPsupp z hzP with ⟨j, hj_lt, hz_cell⟩
              by_cases hj_last : j.1 = k - 1
              · have : j = ⟨k - 1, by omega⟩ := Fin.ext hj_last; rwa [← this]
              · have hadj_yz : Γ.adj.Adj y z := P₂.adj_of_mem_edges hyz
                have hobs := W.observation_10_1 ⟨k - 1, by omega⟩ c hy_cell hadj_yz
                have hj_eq : j = ⟨k - 2, by omega⟩ := by
                  rcases hobs with ⟨i', j', hzi', hdi, _⟩ | ⟨_, hzNot⟩
                  · have hi' : i' = j := by
                      by_contra hne
                      exact Finset.disjoint_left.mp (W.cell_disj i' j' j c
                        (fun h => hne (Prod.mk.inj h).1)) hzi' hz_cell
                    rw [hi'] at hdi; apply Fin.ext; dsimp only at hdi ⊢; omega
                  · exact absurd (W.cell_sub_verts _ _ hz_cell) hzNot
                -- So `s(z, y) = s(y, z)` is a transition edge from `k - 2` to `k - 1` in `P₂.edges ⊆ P.edges`!
                obtain ⟨e₁, he₁_P₁, x₁, y₁, rfl, hx₁_c, hy₁_c⟩ := hP₁_cross
                obtain ⟨e₀, _, huniq⟩ := hPtrans (k - 2) (by omega)
                have hk2 : k - 2 + 1 = k - 1 := by omega
                have hP_e1 : s(x₁, y₁) ∈ P.edges := by
                  rw [hPeq, SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inl he₁_P₁
                have hP_e2 : s(y, z) ∈ P.edges := by
                  rw [hPeq, SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inr hyz
                have heq1 : s(x₁, y₁) = e₀ :=
                  huniq _ ⟨hP_e1, x₁, y₁, rfl, hx₁_c, by simpa only [hk2] using hy₁_c⟩
                have heq2 : s(y, z) = e₀ :=
                  huniq _ ⟨hP_e2, z, y, Sym2.eq_swap, hj_eq ▸ hz_cell, by simpa only [hk2] using hy_cell⟩
                have heq12 : s(y, z) = s(x₁, y₁) := heq2.trans heq1.symm
                -- So `P.edges` contains `e₀` twice (once in `P₁.edges`, once in `P₂.edges`), contradicting `P.IsPath.edges_nodup`!
                have hnodup_e := hPpath.edges_nodup
                rw [hPeq, SimpleGraph.Walk.edges_append, List.nodup_append] at hnodup_e
                exact absurd rfl (hnodup_e.2.2 _ he₁_P₁ _ (heq12 ▸ hyz))
            -- Induct along `P₂` starting from `v₁ ∈ W.cell (k - 1) c`.
            have hwalk_stay : ∀ {s t : ℕ} (w : Γ.adj.Walk s t),
                s ∈ W.cell ⟨k - 1, by omega⟩ c →
                (∀ y z, s(y, z) ∈ w.edges → y ∈ W.cell ⟨k - 1, by omega⟩ c → z ∈ W.cell ⟨k - 1, by omega⟩ c) →
                ∀ z ∈ w.support, z ∈ W.cell ⟨k - 1, by omega⟩ c := by
              intro s t w
              induction w with
              | nil =>
                intro hs _ z hz
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                exact hz ▸ hs
              | @cons p r m hpr rest ih =>
                intro hp hstep z hz
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
                rcases hz with rfl | hz
                · exact hp
                · have hr : r ∈ W.cell ⟨k - 1, by omega⟩ c :=
                    hstep p r (by simp [SimpleGraph.Walk.edges_cons]) hp
                  exact ih hr (fun y y' hy => hstep y y' (by simp [SimpleGraph.Walk.edges_cons, hy])) z hz
            exact hwalk_stay P₂ hv₁S hP₂_no_leave x hx
        refine ⟨u, b, P', hu, hb, hP'_path, hP'_supp, fun i hi => ?_⟩
        by_cases hik : i + 1 < k
        · obtain ⟨e₀, ⟨he₀P, x₀, y₀, rfl, hx₀, hy₀⟩, huniq⟩ := hPtrans i hik
          -- `s(x₀, y₀)` must lie in `P₁.edges` (since `P₂` stays entirely in row `k - 1`, and `i < k - 1`).
          have he₀_P₁ : s(x₀, y₀) ∈ P₁.edges := by
            rw [hPeq, SimpleGraph.Walk.edges_append, List.mem_append] at he₀P
            rcases he₀P with h1 | h2
            · exact h1
            · exfalso
              have hx₀_last := hP₂_all_last x₀ (P₂.fst_mem_support_of_mem_edges h2)
              exact Finset.disjoint_left.mp (W.cell_disj ⟨i, by omega⟩ c ⟨k - 1, by omega⟩ c
                (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) hx₀ hx₀_last
          refine ⟨s(x₀, y₀), ⟨(hP'_edges _).mpr (Or.inl he₀_P₁), x₀, y₀, rfl, hx₀, hy₀⟩, ?_⟩
          rintro e ⟨heP', x₁, y₁, rfl, hx₁, hy₁⟩
          rcases (hP'_edges _).mp heP' with h1 | h2 | h3
          · exact huniq _ ⟨by rw [hPeq, SimpleGraph.Walk.edges_append, List.mem_append]; exact Or.inl h1,
              x₁, y₁, rfl, hx₁, hy₁⟩
          · exfalso
            have hx₁_last := hq₁_cell x₁ (q₁.fst_mem_support_of_mem_edges h2)
            exact Finset.disjoint_left.mp (W.cell_disj ⟨i, by omega⟩ c ⟨k - 1, by omega⟩ c
              (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) hx₁ hx₁_last
          · exfalso
            rw [Sym2.eq_iff] at h3
            rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Finset.disjoint_left.mp (W.cell_disj ⟨i, by omega⟩ c ⟨k - 1, by omega⟩ c
                (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) hx₁ ha
            · exact Finset.disjoint_left.mp (W.cell_disj ⟨i, by omega⟩ c ⟨k, by omega⟩ c
                (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) hx₁ hb
        · have hi_eq : i = k - 1 := by omega
          subst hi_eq
          have hk_eq : k - 1 + 1 = k := by omega
          refine ⟨s(a, b), ⟨(hP'_edges _).mpr (Or.inr (Or.inr rfl)), a, b, rfl, ha,
            by simpa only [hk_eq] using hb⟩, ?_⟩
          rintro e ⟨heP', x₁, y₁, rfl, hx₁, hy₁⟩
          have hy₁k : y₁ ∈ W.cell ⟨k, by omega⟩ c := by simpa only [hk_eq] using hy₁
          rcases (hP'_edges _).mp heP' with h1 | h2 | h3
          · exfalso
            have hy₁P : y₁ ∈ P.support := by
              rw [hPeq]; exact (walk_mem_support_append_iff _ _).mpr
                (Or.inl (P₁.snd_mem_support_of_mem_edges h1))
            rcases hPsupp y₁ hy₁P with ⟨j, hj, hy₁j⟩
            exact Finset.disjoint_left.mp (W.cell_disj j c ⟨k, by omega⟩ c
              (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) hy₁j hy₁k
          · exfalso
            have hy₁q := hq₁_cell y₁ (q₁.snd_mem_support_of_mem_edges h2)
            exact Finset.disjoint_left.mp (W.cell_disj ⟨k - 1, by omega⟩ c ⟨k, by omega⟩ c
              (fun h => by have h1 := congrArg (fun p => p.1.1) h; dsimp only at h1; omega)) hy₁q hy₁k
          · exact h3
  obtain ⟨u, v, P, hu, hv, hPpath, hPsupp, hPtrans⟩ := hbuild q hq (le_refl q)
  exact ⟨u, v, P, hu, hv, hPpath, fun x hx => let ⟨i, _, hi⟩ := hPsupp x hx; ⟨i, hi⟩, hPtrans⟩

/-- **Column separation theorem**: in a `q`-workspace `W`, any path `P` staying in column `c` from
row `0` to row `q - 1` intersects every walk `Q` staying in `W.verts` and rows `0 < r < q - 1`
whose start lies in a column `< c` and whose end lies in a column `> c`. -/
public theorem column_separates {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (c : Fin q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP)
    (huP : uP ∈ W.cell ⟨0, hq⟩ c) (hvP : vP ∈ W.cell ⟨q - 1, by omega⟩ c)
    (hP_col : ∀ x ∈ P.support, ∃ i : Fin q, x ∈ W.cell i c)
    {uQ vQ : ℕ} (Q : Γ.adj.Walk uQ vQ)
    {r₁ r₂ c₁ c₂ : Fin q}
    (huQ : uQ ∈ W.cell r₁ c₁) (hvQ : vQ ∈ W.cell r₂ c₂)
    (hc₁ : c₁.1 < c.1) (hc₂ : c.1 < c₂.1)
    (hQ_rows : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < i.1 ∧ i.1 + 1 < q ∧ x ∈ W.cell i j) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
  by_contra hdisj_PQ
  push Not at hdisj_PQ
  have hr₁_int : 0 < r₁.1 ∧ r₁.1 + 1 < q := by
    rcases hQ_rows uQ (SimpleGraph.Walk.start_mem_support Q) with ⟨i, j, h1, h2, huij⟩
    have heq : (i, j) = (r₁, c₁) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj i j r₁ c₁ hne) huij huQ
    have hri := congrArg (fun p => p.1.1) heq; dsimp only at hri; omega
  have hr₂_int : 0 < r₂.1 ∧ r₂.1 + 1 < q := by
    rcases hQ_rows vQ (SimpleGraph.Walk.end_mem_support Q) with ⟨i, j, h1, h2, hvij⟩
    have heq : (i, j) = (r₂, c₂) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj i j r₂ c₂ hne) hvij hvQ
    have hri := congrArg (fun p => p.1.1) heq; dsimp only at hri; omega
  -- Take the surrounding perimeter cycle `C` of `[1, q + 2] × [1, q + 2]` in `W.ambient`.
  let ar₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ar₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let ac₁ : Fin (q + 4) := ⟨1, by omega⟩
  let ac₂ : Fin (q + 4) := ⟨q + 2, by omega⟩
  let per := rectPerim ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  obtain ⟨hper_len, _, hper_mem, _, hper_get⟩ :=
    GridPartition.rectPerim_props ar₁ ar₂ ac₁ ac₂ (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ac₁, ac₂]; omega)
  obtain ⟨C, hC_real, hC3, hC_sub, hC_hit, hC_mono, hC_in, _, _⟩ :=
    W.ambient.exists_rectCycle_separates ar₁ ar₂ ac₁ ac₂
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₁, ar₂]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ac₁]; omega) (by dsimp only [ac₁, ac₂]; omega) (by dsimp only [ac₂]; omega)
  -- Helper: any workspace vertex lies in `Γ.InStrictInner C` and avoids `C`.
  have hW_inC : ∀ i j : Fin q, ∀ v ∈ W.cell i j, Γ.InStrictInner C v := fun i j v hv =>
    hC_in ⟨i.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
      (by dsimp only [ar₁]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ac₁]; omega) (by dsimp only [ac₂]; omega) v hv
  have hcell_notC : ∀ r c' : Fin (q + 4), 1 < r.1 → r.1 < q + 2 → 1 < c'.1 → c'.1 < q + 2 →
      ∀ v ∈ W.ambient.cell r c', ¬ Γ.OnCycleVert C v := fun r c' h1 h2 h3 h4 v hv =>
    (hC_in r c' (by dsimp only [ar₁]; omega) (by dsimp only [ar₂]; omega)
      (by dsimp only [ac₁]; omega) (by dsimp only [ac₂]; omega) v hv).2.1
  -- Four perimeter attachment cells (Top, Right, Bottom, Left).
  let p_top : Fin (q + 4) × Fin (q + 4) := (ar₁, ⟨c.1 + 2, by omega⟩)
  let p_right : Fin (q + 4) × Fin (q + 4) := (⟨r₂.1 + 2, by omega⟩, ac₂)
  let p_bot : Fin (q + 4) × Fin (q + 4) := (ar₂, ⟨c.1 + 2, by omega⟩)
  let p_left : Fin (q + 4) × Fin (q + 4) := (⟨r₁.1 + 2, by omega⟩, ac₁)
  have hp_top_mem : p_top ∈ per := (hper_mem p_top).mpr (Or.inl ⟨rfl, by dsimp only [p_top, ac₁]; omega, by dsimp only [p_top, ac₂]; omega⟩)
  have hp_right_mem : p_right ∈ per := (hper_mem p_right).mpr (Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp only [p_right, ar₁]; omega, by dsimp only [p_right, ar₂]; omega⟩)))
  have hp_bot_mem : p_bot ∈ per := (hper_mem p_bot).mpr (Or.inr (Or.inl ⟨rfl, by dsimp only [p_bot, ac₁]; omega, by dsimp only [p_bot, ac₂]; omega⟩))
  have hp_left_mem : p_left ∈ per := (hper_mem p_left).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp only [p_left, ar₁]; omega, by dsimp only [p_left, ar₂]; omega⟩)))
  -- Bridges for `P`: top from `uP ∈ (2, c + 2)` to `p_top = (1, c + 2)`,
  -- bottom from `vP ∈ (q + 1, c + 2)` to `p_bot = (q + 2, c + 2)`.
  obtain ⟨B_top, v_top, huP_B, hB_top_sub, hB_top_av, hB_top_conn, hv_top_cell, hv_top_C, hb_top⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_top) (p₁ := (⟨2, by omega⟩, ⟨c.1 + 2, by omega⟩))
      (by dsimp only [CellGridAdj, p_top, ar₁]; omega) (hC_hit p_top hp_top_mem)
      (hcell_notC _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) huP
  obtain ⟨B_bot, v_bot, hvP_B, hB_bot_sub, hB_bot_av, hB_bot_conn, hv_bot_cell, hv_bot_C, hb_bot⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_bot) (p₁ := (⟨q + 1, by omega⟩, ⟨c.1 + 2, by omega⟩))
      (by dsimp only [CellGridAdj, p_bot, ar₂]; omega) (hC_hit p_bot hp_bot_mem)
      (hcell_notC _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega))
      (by
        have hq_eq : (⟨q - 1 + 2, by omega⟩ : Fin (q + 4)) = ⟨q + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only [Workspace.cell] at hvP; rwa [hq_eq] at hvP)
  -- Horizontal strips for `Q`:
  -- Left strip: `L_cells` = row `r₁ + 2`, cols `2 .. c₁ + 2`, plus bridge from `(r₁ + 2, 2)` to `p_left = (r₁ + 2, 1)`.
  -- Right strip: `R_cells` = row `r₂ + 2`, cols `c₂ + 2 .. q + 1`, plus bridge from `(r₂ + 2, q + 1)` to `p_right = (r₂ + 2, q + 2)`.
  let LP : Fin (q + 4) × Fin (q + 4) → Prop := fun p => p.1.1 = r₁.1 + 2 ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ c₁.1 + 2
  let RP : Fin (q + 4) × Fin (q + 4) → Prop := fun p => p.1.1 = r₂.1 + 2 ∧ c₂.1 + 2 ≤ p.2.1 ∧ p.2.1 ≤ q + 1
  let L_set : Set ℕ := {v | ∃ p, LP p ∧ v ∈ W.ambient.cell p.1 p.2}
  let R_set : Set ℕ := {v | ∃ p, RP p ∧ v ∈ W.ambient.cell p.1 p.2}
  have hL_conn := W.ambient.cellUnion_connected LP fun ⟨pr, pc⟩ ⟨qr, qc⟩ hp hq' => by
    have hr_eq : pr = qr := Fin.ext (by dsimp only [LP] at hp hq'; omega)
    subst hr_eq
    exact GridPartition.grid_walk_row LP pr pc qc fun c' hc'1 hc'2 =>
      ⟨hq'.1, by dsimp only [LP] at hp hq' ⊢; omega, by dsimp only [LP] at hp hq' ⊢; omega⟩
  have hR_conn := W.ambient.cellUnion_connected RP fun ⟨pr, pc⟩ ⟨qr, qc⟩ hp hq' => by
    have hr_eq : pr = qr := Fin.ext (by dsimp only [RP] at hp hq'; omega)
    subst hr_eq
    exact GridPartition.grid_walk_row RP pr pc qc fun c' hc'1 hc'2 =>
      ⟨hq'.1, by dsimp only [RP] at hp hq' ⊢; omega, by dsimp only [RP] at hp hq' ⊢; omega⟩
  obtain ⟨uL, huL⟩ := W.ambient.cell_nonempty ⟨r₁.1 + 2, by omega⟩ ⟨2, by omega⟩
  obtain ⟨uR, huR⟩ := W.ambient.cell_nonempty ⟨r₂.1 + 2, by omega⟩ ⟨q + 1, by omega⟩
  obtain ⟨B_left, v_left, huL_B, hB_left_sub, hB_left_av, hB_left_conn, hv_left_cell, hv_left_C, hb_left⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_left) (p₁ := (⟨r₁.1 + 2, by omega⟩, ⟨2, by omega⟩))
      (by dsimp only [CellGridAdj, p_left, ac₁]; omega) (hC_hit p_left hp_left_mem)
      (hcell_notC _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) huL
  obtain ⟨B_right, v_right, huR_B, hB_right_sub, hB_right_av, hB_right_conn, hv_right_cell, hv_right_C, hb_right⟩ :=
    W.ambient.exists_bridge_to_cycle (p₀ := p_right) (p₁ := (⟨r₂.1 + 2, by omega⟩, ⟨q + 1, by omega⟩))
      (by dsimp only [CellGridAdj, p_right, ac₂]; omega) (hC_hit p_right hp_right_mem)
      (hcell_notC _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) huR
  -- Walk connectivity helper for a walk's support.
  have hwalk_supp_conn : ∀ {s t : ℕ} (w : Γ.adj.Walk s t),
      ∀ x ∈ w.support, ∀ y ∈ w.support,
        ∃ wk : Γ.adj.Walk x y, ∀ z ∈ wk.support, z ∈ w.support := by
    intro s t w
    have hto : ∀ x ∈ w.support, ∃ wk : Γ.adj.Walk x s, ∀ z ∈ wk.support, z ∈ w.support := by
      induction w with
      | nil =>
        intro x hx
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        exact ⟨.nil, fun z hz => by simpa using hz⟩
      | @cons a b m hab rest ih =>
        intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨.nil, fun z hz => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            subst hz; exact SimpleGraph.Walk.start_mem_support _⟩
        · obtain ⟨wk, hwk⟩ := ih x hx
          refine ⟨wk.append (.cons hab.symm .nil), fun z hz => ?_⟩
          rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
          · exact List.mem_cons_of_mem a (hwk z h1)
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl
            · exact List.mem_cons_of_mem a (SimpleGraph.Walk.start_mem_support rest)
            · exact SimpleGraph.Walk.start_mem_support _
    intro x hx y hy
    obtain ⟨wx, hwx⟩ := hto x hx
    obtain ⟨wy, hwy⟩ := hto y hy
    refine ⟨wx.append wy.reverse, fun z hz => ?_⟩
    rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
    · exact hwx z h1
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
      exact hwy z h2
  -- Build `K₁ = P.support ∪ B_top ∪ B_bot` and `K₂ = Q.support ∪ (L_set ∪ B_left) ∪ (R_set ∪ B_right)`.
  let K₁ : Set ℕ := {x | x ∈ P.support} ∪ B_top ∪ B_bot
  let K₂ : Set ℕ := {x | x ∈ Q.support} ∪ (L_set ∪ B_left) ∪ (R_set ∪ B_right)
  -- Prove `Disjoint K₁ K₂` using cell coordinates and `hdisj_PQ`!
  have hKdisj : Disjoint K₁ K₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    -- Classify `x ∈ K₁`: either `x ∈ P.support` (col `c + 2`), or in `(2, c+2)/(1, c+2)/(q+1, c+2)/(q+2, c+2)`.
    -- In ALL cases, `x` lies in `W.ambient.cell r c'` with `c' = c + 2`!
    have hx1_col : ∃ r : Fin (q + 4), x ∈ W.ambient.cell r ⟨c.1 + 2, by omega⟩ ∧
        (x ∈ P.support ∨ r.1 = 1 ∨ r.1 = 2 ∨ r.1 = q + 1 ∨ r.1 = q + 2) := by
      rcases hx1 with (hxP | hxT) | hxB
      · rcases hP_col x hxP with ⟨i, hxi⟩
        exact ⟨⟨i.1 + 2, by omega⟩, hxi, Or.inl hxP⟩
      · rcases hB_top_sub x hxT with h1 | h2
        · exact ⟨⟨2, by omega⟩, h1, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨ar₁, h2, Or.inr (Or.inl rfl)⟩
      · rcases hB_bot_sub x hxB with h1 | h2
        · exact ⟨⟨q + 1, by omega⟩, h1, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨ar₂, h2, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    rcases hx1_col with ⟨r, hxr, hx_cases⟩
    rcases hx2 with (hxQ | (⟨p, hpL, hxp⟩ | hxBL)) | (⟨p, hpR, hxp⟩ | hxBR)
    · rcases hx_cases with hxP | hr_bd
      · exact hdisj_PQ x hxP hxQ
      · rcases hQ_rows x hxQ with ⟨i, j, hi1, hi2, hxij⟩
        have hne : (r, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ (⟨i.1 + 2, by omega⟩, ⟨j.1 + 2, by omega⟩) := by
          intro h; have := congrArg (fun p => p.1.1) h; dsimp only at this; omega
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hxr hxij
    · have hne : (r, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ p := by
        intro h; have := congrArg (fun p => p.2.1) h; dsimp only [LP] at hpL; dsimp only at this; omega
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hxr hxp
    · rcases hB_left_sub x hxBL with h1 | h2
      · have hne : (r, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ (⟨r₁.1 + 2, by omega⟩, ⟨2, by omega⟩) := by
          intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hxr h1
      · have hne : (r, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ p_left := by
          intro h; have := congrArg (fun p => p.2.1) h; dsimp only [p_left, ac₁] at this; omega
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hxr h2
    · have hne : (r, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ p := by
        intro h; have := congrArg (fun p => p.2.1) h; dsimp only [RP] at hpR; dsimp only at this; omega
      exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hxr hxp
    · rcases hB_right_sub x hxBR with h1 | h2
      · have hne : (r, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ (⟨r₂.1 + 2, by omega⟩, ⟨q + 1, by omega⟩) := by
          intro h; have := congrArg (fun p => p.2.1) h; dsimp only at this; omega
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hxr h1
      · have hne : (r, (⟨c.1 + 2, by omega⟩ : Fin (q + 4))) ≠ p_right := by
          intro h; have := congrArg (fun p => p.2.1) h; dsimp only [p_right, ac₂] at this; omega
        exact Finset.disjoint_left.mp (W.ambient.cell_disj _ _ _ _ hne) hxr h2
  -- Avoid `C`.
  have hK₁_av : ∀ x ∈ K₁, ¬ Γ.OnCycleVert C x := by
    rintro x ((hxP | hxT) | hxB)
    · rcases hP_col x hxP with ⟨i, hxi⟩; exact (hW_inC i c x hxi).2.1
    · exact hB_top_av x hxT
    · exact hB_bot_av x hxB
  have hK₂_av : ∀ x ∈ K₂, ¬ Γ.OnCycleVert C x := by
    rintro x ((hxQ | (⟨p, hpL, hxp⟩ | hxBL)) | (⟨p, hpR, hxp⟩ | hxBR))
    · rcases hQ_rows x hxQ with ⟨i, j, _, _, hxij⟩; exact (hW_inC i j x hxij).2.1
    · dsimp only [LP] at hpL
      exact hcell_notC p.1 p.2 (by omega) (by omega) (by omega) (by omega) x hxp
    · exact hB_left_av x hxBL
    · dsimp only [RP] at hpR
      exact hcell_notC p.1 p.2 (by omega) (by omega) (by omega) (by omega) x hxp
    · exact hB_right_av x hxBR
  -- Connectivity of `K₁` and `K₂`.
  have hunion2 : ∀ (A B : Set ℕ) (a : ℕ), a ∈ A → a ∈ B →
      (∀ u ∈ A, ∀ v ∈ A, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ A) →
      (∀ u ∈ B, ∀ v ∈ B, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ B) →
      ∀ u ∈ A ∪ B, ∀ v ∈ A ∪ B, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ A ∪ B := by
    intro A B a haA haB hA hB
    have hto : ∀ u ∈ A ∪ B, ∃ w : Γ.adj.Walk u a, ∀ z ∈ w.support, z ∈ A ∪ B := by
      rintro u (hu | hu)
      · obtain ⟨w, hw⟩ := hA u hu a haA; exact ⟨w, fun z hz => Or.inl (hw z hz)⟩
      · obtain ⟨w, hw⟩ := hB u hu a haB; exact ⟨w, fun z hz => Or.inr (hw z hz)⟩
    intro u hu v hv
    obtain ⟨wu, hwu⟩ := hto u hu; obtain ⟨wv, hwv⟩ := hto v hv
    refine ⟨wu.append wv.reverse, fun z hz => ?_⟩
    rcases (walk_mem_support_append_iff _ _).mp hz with h1 | h2
    · exact hwu z h1
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2; exact hwv z h2
  have hK₁_conn : ∀ u ∈ K₁, ∀ v ∈ K₁, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ K₁ :=
    hunion2 ({x | x ∈ P.support} ∪ B_top) B_bot vP
      (Or.inl (SimpleGraph.Walk.end_mem_support P)) hvP_B
      (hunion2 {x | x ∈ P.support} B_top uP (SimpleGraph.Walk.start_mem_support P) huP_B
        (hwalk_supp_conn P) hB_top_conn)
      hB_bot_conn
  have hLB_conn := hunion2 L_set B_left uL
    ⟨(⟨r₁.1 + 2, by omega⟩, ⟨2, by omega⟩), ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, huL⟩ huL_B
    hL_conn hB_left_conn
  have hRB_conn := hunion2 R_set B_right uR
    ⟨(⟨r₂.1 + 2, by omega⟩, ⟨q + 1, by omega⟩), ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, huR⟩ huR_B
    hR_conn hB_right_conn
  have hK₂_conn : ∀ u ∈ K₂, ∀ v ∈ K₂, ∃ w : Γ.adj.Walk u v, ∀ z ∈ w.support, z ∈ K₂ :=
    hunion2 ({x | x ∈ Q.support} ∪ (L_set ∪ B_left)) (R_set ∪ B_right) vQ
      (Or.inl (SimpleGraph.Walk.end_mem_support Q))
      (Or.inl ⟨(⟨r₂.1 + 2, by omega⟩, ⟨c₂.1 + 2, by omega⟩), ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, hvQ⟩)
      (hunion2 {x | x ∈ Q.support} (L_set ∪ B_left) uQ
        (SimpleGraph.Walk.start_mem_support Q)
        (Or.inl ⟨(⟨r₁.1 + 2, by omega⟩, ⟨c₁.1 + 2, by omega⟩), ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, huQ⟩)
        (hwalk_supp_conn Q) hLB_conn)
      hRB_conn
  -- Locate the 4 attachment indices on `C` and check `i_top < i_right < i_bot < i_left`.
  have hfind_C : ∀ {v : ℕ}, Γ.OnCycleVert C v →
      ∃ (i : ℕ) (hi : i < C.length), Γ.map.lab (C[i]'hi) = some v := by
    rintro v ⟨f, hf, hlab⟩
    rcases List.mem_iff_getElem.mp hf with ⟨i, hi, rfl⟩
    exact ⟨i, hi, hlab⟩
  obtain ⟨i_top, hi_top, hl_top⟩ := hfind_C hv_top_C
  obtain ⟨i_right, hi_right, hl_right⟩ := hfind_C hv_right_C
  obtain ⟨i_bot, hi_bot, hl_bot⟩ := hfind_C hv_bot_C
  obtain ⟨i_left, hi_left, hl_left⟩ := hfind_C hv_left_C
  let w := ac₂.1 - ac₁.1
  let h := ar₂.1 - ar₁.1
  have hper_len' : per.length = 2 * w + 2 * h := hper_len
  have hP_top_idx : c.1 + 1 < per.length ∧ per[c.1 + 1]'(by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega) = p_top := by
    have hlt : c.1 + 1 < per.length := by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega
    refine ⟨hlt, ?_⟩
    have hg := (hper_get (c.1 + 1) hlt).1 (by dsimp only [ar₁, ar₂, ac₁, ac₂]; omega)
    change (per[c.1 + 1]'hlt).1.1 = ar₁.1 ∧ (per[c.1 + 1]'hlt).2.1 = ac₁.1 + (c.1 + 1) at hg
    exact Prod.ext (Fin.ext hg.1) (Fin.ext (by rw [hg.2]; dsimp only [p_top, ac₁]; omega))
  have hP_right_idx : w + (r₂.1 + 1) < per.length ∧ per[w + (r₂.1 + 1)]'(by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega) = p_right := by
    have hlt : w + (r₂.1 + 1) < per.length := by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega
    refine ⟨hlt, ?_⟩
    have hg := (hper_get (w + (r₂.1 + 1)) hlt).2.1 (by dsimp only [w]; omega) (by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂]; omega)
    change (per[w + (r₂.1 + 1)]'hlt).1.1 = ar₁.1 + (w + (r₂.1 + 1) - (ac₂.1 - ac₁.1)) ∧
           (per[w + (r₂.1 + 1)]'hlt).2.1 = ac₂.1 at hg
    exact Prod.ext (Fin.ext (by rw [hg.1]; dsimp only [w, p_right, ar₁, ac₁, ac₂]; omega)) (Fin.ext hg.2)
  have hP_bot_idx : w + h + (q - c.1) < per.length ∧ per[w + h + (q - c.1)]'(by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega) = p_bot := by
    have hlt : w + h + (q - c.1) < per.length := by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega
    refine ⟨hlt, ?_⟩
    have hg := (hper_get (w + h + (q - c.1)) hlt).2.2.1 (by dsimp only [w, h]; omega) (by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂]; omega)
    change (per[w + h + (q - c.1)]'hlt).1.1 = ar₂.1 ∧
           (per[w + h + (q - c.1)]'hlt).2.1 = ac₂.1 - (w + h + (q - c.1) - ((ac₂.1 - ac₁.1) + (ar₂.1 - ar₁.1))) at hg
    exact Prod.ext (Fin.ext hg.1) (Fin.ext (by rw [hg.2]; dsimp only [w, h, p_bot, ar₁, ar₂, ac₁, ac₂]; omega))
  have hP_left_idx : 2 * w + h + (q - r₁.1) < per.length ∧ per[2 * w + h + (q - r₁.1)]'(by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega) = p_left := by
    have hlt : 2 * w + h + (q - r₁.1) < per.length := by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂] at hper_len' ⊢; omega
    refine ⟨hlt, ?_⟩
    have hg := (hper_get (2 * w + h + (q - r₁.1)) hlt).2.2.2 (by dsimp only [w, h]; omega)
    change (per[2 * w + h + (q - r₁.1)]'hlt).1.1 = ar₂.1 - (2 * w + h + (q - r₁.1) - (2 * (ac₂.1 - ac₁.1) + (ar₂.1 - ar₁.1))) ∧
           (per[2 * w + h + (q - r₁.1)]'hlt).2.1 = ac₁.1 at hg
    exact Prod.ext (Fin.ext (by rw [hg.1]; dsimp only [w, h, p_left, ar₁, ar₂, ac₁, ac₂]; omega)) (Fin.ext hg.2)
  have hi_12 : i_top < i_right :=
    hC_mono (c.1 + 1) (w + (r₂.1 + 1)) hP_top_idx.1 hP_right_idx.1
      (by dsimp only [w, ac₁, ac₂]; omega) i_top i_right hi_top hi_right v_top v_right hl_top
      (by convert hv_top_cell using 2 <;> [exact congrArg Prod.fst hP_top_idx.2; exact congrArg Prod.snd hP_top_idx.2])
      hl_right
      (by convert hv_right_cell using 2 <;> [exact congrArg Prod.fst hP_right_idx.2; exact congrArg Prod.snd hP_right_idx.2])
  have hi_23 : i_right < i_bot :=
    hC_mono (w + (r₂.1 + 1)) (w + h + (q - c.1)) hP_right_idx.1 hP_bot_idx.1
      (by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂]; omega) i_right i_bot hi_right hi_bot v_right v_bot hl_right
      (by convert hv_right_cell using 2 <;> [exact congrArg Prod.fst hP_right_idx.2; exact congrArg Prod.snd hP_right_idx.2])
      hl_bot
      (by convert hv_bot_cell using 2 <;> [exact congrArg Prod.fst hP_bot_idx.2; exact congrArg Prod.snd hP_bot_idx.2])
  have hi_34 : i_bot < i_left :=
    hC_mono (w + h + (q - c.1)) (2 * w + h + (q - r₁.1)) hP_bot_idx.1 hP_left_idx.1
      (by dsimp only [w, h, ar₁, ar₂, ac₁, ac₂]; omega) i_bot i_left hi_bot hi_left v_bot v_left hl_bot
      (by convert hv_bot_cell using 2 <;> [exact congrArg Prod.fst hP_bot_idx.2; exact congrArg Prod.snd hP_bot_idx.2])
      hl_left
      (by convert hv_left_cell using 2 <;> [exact congrArg Prod.fst hP_left_idx.2; exact congrArg Prod.snd hP_left_idx.2])
  exact Γ.not_both_inStrictInner_of_alternating hC_real hC3 hKdisj hK₁_av hK₂_av hK₁_conn hK₂_conn
    hi_12 hi_23 hi_34 hi_left hl_top hl_right hl_bot hl_left
    (let ⟨b, hb, ha⟩ := hb_top; ⟨b, Or.inl (Or.inr hb), ha⟩)
    (let ⟨b, hb, ha⟩ := hb_bot; ⟨b, Or.inr hb, ha⟩)
    (let ⟨b, hb, ha⟩ := hb_right; ⟨b, Or.inr (Or.inr hb), ha⟩)
    (let ⟨b, hb, ha⟩ := hb_left; ⟨b, Or.inl (Or.inr (Or.inr hb)), ha⟩)
    ⟨uP, Or.inl (Or.inl (SimpleGraph.Walk.start_mem_support P)), hW_inC ⟨0, hq⟩ c uP huP⟩
    ⟨uQ, Or.inl (Or.inl (SimpleGraph.Walk.start_mem_support Q)), hW_inC r₁ c₁ uQ huQ⟩

/-- Transpose a `GridPartition Γ a b` to a `GridPartition Γ b a` (swapping rows and columns). -/
public def transpose {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q) : Workspace Γ q where
  ambient :=
    { a_pos := W.ambient.b_pos
      b_pos := W.ambient.a_pos
      cell := fun r c => W.ambient.cell c r
      cell_sub := fun r c => W.ambient.cell_sub c r
      cell_nonempty := fun r c => W.ambient.cell_nonempty c r
      cell_disj := fun r₁ c₁ r₂ c₂ hne =>
        W.ambient.cell_disj c₁ r₁ c₂ r₂ fun h => hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      cell_conn := fun r c => W.ambient.cell_conn c r
      cell_adj := fun p₁ p₂ hadj =>
        W.ambient.cell_adj (p₁.2, p₁.1) (p₂.2, p₂.1) (by dsimp only [CellGridAdj] at hadj ⊢; omega)
      outer_cell := W.ambient.outer_cell
      outer_outside := fun v hvV hnot => by
        obtain ⟨w_v, hwV, hwO, w, hw⟩ := W.ambient.outer_outside v hvV (fun r c => hnot c r)
        exact ⟨w_v, hwV, hwO, w, fun x hx r c h1 h2 h3 h4 => hw x hx c r h3 h4 h1 h2⟩ }

/-- Existence of an `r`-oriented row in a `q`-workspace (`0 < q`), obtained by transposing
`exists_orientedColumn`. -/
public theorem exists_orientedRow {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (r : Fin q) :
    ∃ (u v : ℕ) (P : Γ.adj.Walk u v),
      u ∈ W.cell r ⟨0, hq⟩ ∧
      v ∈ W.cell r ⟨q - 1, by omega⟩ ∧
      P.IsPath ∧
      (∀ x ∈ P.support, ∃ j : Fin q, x ∈ W.cell r j) ∧
      (∀ (j : ℕ) (hj : j + 1 < q),
        ∃! e : Sym2 ℕ, e ∈ P.edges ∧
          ∃ a b : ℕ, e = s(a, b) ∧ a ∈ W.cell r ⟨j, by omega⟩ ∧ b ∈ W.cell r ⟨j + 1, hj⟩) :=
  W.transpose.exists_orientedColumn hq r

/-- **Row separation theorem**: transpose of `column_separates`. -/
public theorem row_separates {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (r : Fin q)
    {uP vP : ℕ} (P : Γ.adj.Walk uP vP)
    (huP : uP ∈ W.cell r ⟨0, hq⟩) (hvP : vP ∈ W.cell r ⟨q - 1, by omega⟩)
    (hP_row : ∀ x ∈ P.support, ∃ j : Fin q, x ∈ W.cell r j)
    {uQ vQ : ℕ} (Q : Γ.adj.Walk uQ vQ)
    {r₁ r₂ c₁ c₂ : Fin q}
    (huQ : uQ ∈ W.cell r₁ c₁) (hvQ : vQ ∈ W.cell r₂ c₂)
    (hr₁ : r₁.1 < r.1) (hr₂ : r.1 < r₂.1)
    (hQ_cols : ∀ x ∈ Q.support, ∃ i j : Fin q, 0 < j.1 ∧ j.1 + 1 < q ∧ x ∈ W.cell i j) :
    ∃ x, x ∈ P.support ∧ x ∈ Q.support :=
  W.transpose.column_separates hq r P huP hvP hP_row Q (r₁ := c₁) (r₂ := c₂) (c₁ := r₁) (c₂ := r₂)
    huQ hvQ hr₁ hr₂ (fun x hx => let ⟨i, j, h1, h2, h3⟩ := hQ_cols x hx; ⟨j, i, h1, h2, h3⟩)

end Workspace

end MinorDecomp
