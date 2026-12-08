module

public import MinorDecomp.Nest.Claim10A
public import MinorDecomp.Society.FrameMap
public import MinorDecomp.Society.Disk
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Peeling a traced map to one side of a simple cycle

This file provides reusable map-peeling and relabeling utilities used in the proof of Lemma 13.1
(`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

* `Map.alignCycleToSide`: replacing each flag `c` of a simple cycle `C` in a closed sphere map by
  `c` or `M.t2 c` so that every flag lies on the `f_side`-side, while preserving `IsCycle`,
  `OnCycle`, `SameFaceSide`, and every vertex label in exact order.
* `NodeMap.sortAroundFace`: ordering any `Nodup` list of nodes appearing on a face `x₀` so that
  `M.AppearsAround x₀ L'` holds while preserving membership and length.
* `NodeMap.relabel`: relabeling the nodes of a valid `NodeMap` by an injection on its node set,
  preserving `IsValid`, `eulerChar`, `SameFace`, and `AppearsAround`.
* `TracedMap.peelSideRendition`: peeling a `TracedMap S R` along a simple cycle `Γ` to the side of
  a flag `f_side`, compressing the retained vertices to `Fin vs.length`, and producing a valid disk
  rendition `R'` of the side society `S'` (preserving `IsOrdinary`).
* `TracedMap.no_alternating_side_paths`: in an ordinary rendition, two vertex-disjoint paths whose
  edges lie in cells on the same side of a cycle `Γ` cannot connect alternating pairs of vertices
  along `Γ`.
-/

namespace MinorDecomp

@[expose] public section

/-- Align each flag of a cycle `C` to the side of `f_side` by replacing flags on the opposite side
with their `t2`-partner. -/
noncomputable def Map.alignCycleToSide (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F) :
    List (Fin M.F) :=
  letI := Classical.decPred (fun z : Fin M.F => M.SameFaceSide C f_side z)
  C.map fun c => if M.SameFaceSide C f_side c then c else M.t2 c

/-- Relabel all nodes of a `NodeMap` by a function `f : ℕ → ℕ`. -/
def NodeMap.relabelNodes (M : NodeMap) (f : ℕ → ℕ) : NodeMap where
  toMap := M.toMap
  lab := fun z => (M.lab z).map f

end

public section

/-! ## Aligning a cycle to a chosen side -/

namespace Map

lemma alignCycleToSide_length (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F) :
    (M.alignCycleToSide C f_side).length = C.length := by
  simp [alignCycleToSide]

lemma alignCycleToSide_getElem_eq_or_t2 (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F)
    (i : ℕ) (hi : i < (M.alignCycleToSide C f_side).length) :
    let c := C[i]'(by rw [alignCycleToSide_length] at hi; exact hi)
    (M.alignCycleToSide C f_side)[i]'hi = c ∨ (M.alignCycleToSide C f_side)[i]'hi = M.t2 c := by
  classical
  have hi' : i < C.length := by rw [alignCycleToSide_length] at hi; exact hi
  have hget : (M.alignCycleToSide C f_side)[i]'hi =
      letI := Classical.decPred (fun z : Fin M.F => M.SameFaceSide C f_side z)
      if M.SameFaceSide C f_side (C[i]'hi') then C[i]'hi' else M.t2 (C[i]'hi') := by
    unfold alignCycleToSide
    exact List.getElem_map _
  rw [hget]
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem alignCycleToSide_sameVertex (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F)
    (i : ℕ) (hi : i < (M.alignCycleToSide C f_side).length) :
    M.SameVertex ((M.alignCycleToSide C f_side)[i]'hi)
      (C[i]'(by rw [alignCycleToSide_length] at hi; exact hi)) := by
  rcases M.alignCycleToSide_getElem_eq_or_t2 C f_side i hi with h | h
  · rw [h]; exact M.sameVertex_refl _
  · rw [h]; exact (M.sameVertex_t2 _).symm

theorem alignCycleToSide_sameEdge (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F)
    (i : ℕ) (hi : i < (M.alignCycleToSide C f_side).length) :
    M.SameEdge ((M.alignCycleToSide C f_side)[i]'hi)
      (C[i]'(by rw [alignCycleToSide_length] at hi; exact hi)) := by
  rcases M.alignCycleToSide_getElem_eq_or_t2 C f_side i hi with h | h
  · rw [h]; exact M.sameEdge_refl _
  · rw [h]; exact (M.sameEdge_t2 _).symm

theorem alignCycleToSide_isCycle {M : Map} (hM : M.IsClosed) {C : List (Fin M.F)}
    (hC : M.IsCycle C) (f_side : Fin M.F) :
    M.IsCycle (M.alignCycleToSide C f_side) := by
  have hlen := M.alignCycleToSide_length C f_side
  refine ⟨by rw [hlen]; exact hC.1, ?_, ?_, ?_⟩
  · intro i j hij hsv
    have h1 := (M.alignCycleToSide_sameVertex C f_side i.1 i.2).symm.trans
      (hsv.trans (M.alignCycleToSide_sameVertex C f_side j.1 j.2))
    exact hC.2.1 ⟨i.1, hlen ▸ i.2⟩ ⟨j.1, hlen ▸ j.2⟩
      (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))) h1
  · intro i j hij hse
    have h1 := (M.alignCycleToSide_sameEdge C f_side i.1 i.2).symm.trans
      (hse.trans (M.alignCycleToSide_sameEdge C f_side j.1 j.2))
    exact hC.2.2.1 ⟨i.1, hlen ▸ i.2⟩ ⟨j.1, hlen ▸ j.2⟩
      (fun h => hij (Fin.ext (by have := congrArg Fin.val h; exact this))) h1
  · intro i
    have hi : i.1 < C.length := hlen ▸ i.2
    have h0 : M.SameVertex (M.t0 ((M.alignCycleToSide C f_side)[i.1]'i.2)) (M.t0 (C[i.1]'hi)) := by
      rcases M.alignCycleToSide_getElem_eq_or_t2 C f_side i.1 i.2 with h | h
      · rw [h]; exact M.sameVertex_refl _
      · rw [h, hM.t0_t2]; exact (M.sameVertex_t2 _).symm
    have hnext := hC.2.2.2 ⟨i.1, hi⟩
    have hmod : (i.1 + 1) % (M.alignCycleToSide C f_side).length = (i.1 + 1) % C.length :=
      congrArg (fun n => (i.1 + 1) % n) hlen
    have h2 := (M.alignCycleToSide_sameVertex C f_side ((i.1 + 1) % (M.alignCycleToSide C f_side).length)
      (Nat.mod_lt _ (Fin.pos i))).symm
    exact h0.trans (hnext.trans (by simpa only [hmod] using h2))

theorem alignCycleToSide_onCycle_iff (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F)
    (z : Fin M.F) :
    M.OnCycle (M.alignCycleToSide C f_side) z ↔ M.OnCycle C z := by
  classical
  simp only [OnCycle, alignCycleToSide, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hse⟩
    split_ifs at hse
    · exact ⟨c, hc, hse⟩
    · exact ⟨c, hc, (M.sameEdge_t2 c).trans hse⟩
  · rintro ⟨c, hc, hse⟩
    refine ⟨if M.SameFaceSide C f_side c then c else M.t2 c, ⟨c, hc, rfl⟩, ?_⟩
    split_ifs
    · exact hse
    · exact (M.sameEdge_t2 c).symm.trans hse

theorem alignCycleToSide_sameFaceSide_iff (M : Map) (C : List (Fin M.F)) (f_side : Fin M.F)
    (x y : Fin M.F) :
    M.SameFaceSide (M.alignCycleToSide C f_side) x y ↔ M.SameFaceSide C x y := by
  have heq : M.OnCycle (M.alignCycleToSide C f_side) = M.OnCycle C :=
    funext fun z => propext (M.alignCycleToSide_onCycle_iff C f_side z)
  simp only [SameFaceSide, heq]

theorem alignCycleToSide_on_side {M : Map} (hM : M.IsClosed) (hχ : M.eulerChar = 2)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (f_side : Fin M.F) :
    ∀ c ∈ M.alignCycleToSide C f_side, M.SameFaceSide (M.alignCycleToSide C f_side) f_side c := by
  classical
  obtain ⟨_, _, hcov⟩ := Map.cycle_two_sides hM hχ hC
  intro c' hc'
  rw [alignCycleToSide_sameFaceSide_iff]
  unfold alignCycleToSide at hc'
  simp only [List.mem_map] at hc'
  rcases hc' with ⟨c, hc, rfl⟩
  split_ifs with hs
  · exact hs
  · rcases hcov c hc f_side with h1 | h2
    · exact (hs h1).elim
    · exact h2

end Map

theorem NodeMap.alignCycleToSide_lab {M : NodeMap} (hM : M.IsValid)
    (C : List (Fin M.F)) (f_side : Fin M.F)
    (i : ℕ) (hi : i < (M.toMap.alignCycleToSide C f_side).length) :
    M.lab ((M.toMap.alignCycleToSide C f_side)[i]'hi) =
      M.lab (C[i]'(by rw [Map.alignCycleToSide_length] at hi; exact hi)) := by
  rcases M.toMap.alignCycleToSide_getElem_eq_or_t2 C f_side i hi with h | h
  · rw [h]
  · rw [h, (hM.2.1 _).2]

/-! ## Ordering a nodup list of terminals around a face -/

/-- Any `Nodup` list `L` of vertices each appearing on face `x₀` of a valid `NodeMap` can be
reordered into a `Nodup` list `L'` with the same elements and length satisfying
`M.AppearsAround x₀ L'`. -/
theorem NodeMap.sortAroundFace {M : NodeMap} (hM : M.IsValid) (x₀ : Fin M.F)
    (L : List ℕ) (hnd : L.Nodup)
    (happ : ∀ v ∈ L, ∃ z : Fin M.F, M.SameFace z x₀ ∧ M.lab z = some v) :
    ∃ L' : List ℕ, L'.Nodup ∧ L'.length = L.length ∧
      (∀ v, v ∈ L' ↔ v ∈ L) ∧ M.AppearsAround x₀ L' := by
  classical
  have hpos_ex : ∀ v ∈ L, ∃ k < M.faceLength x₀, M.lab (M.faceStep^[k] x₀) = some v := by
    intro v hv
    obtain ⟨z, hsf, hlab⟩ := happ v hv
    rcases hM.1.sameFace_iff_orbits.mp hsf.symm with h1 | h2
    · obtain ⟨k, hk, hfk⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit h1
      exact ⟨k, hk, hfk ▸ hlab⟩
    · have ht1 : M.SameFaceOrbit (M.t1 x₀) z :=
        Map.sameFaceOrbit_trans (hM.1.sameFaceOrbit_symm (hM.1.sameFaceOrbit_t0_t1 x₀)) h2
      rcases ht1 with ⟨m, hm⟩
      have hinv : M.faceStepInv^[m] x₀ = M.t1 z := by
        have := congrArg M.t1 hm
        rw [hM.1.faceStep_iterate_t1, hM.1.t1_t1] at this
        exact this
      have horb : M.SameFaceOrbit x₀ (M.t1 z) :=
        hM.1.sameFaceOrbit_symm ⟨m, by rw [← hinv, hM.1.faceStep_iterate_faceStepInv]⟩
      obtain ⟨k, hk, hfk⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
      exact ⟨k, hk, by rw [hfk, (hM.2.1 z).1, hlab]⟩
  let firstPos (v : ℕ) : ℕ :=
    if h : ∃ k < M.faceLength x₀, M.lab (M.faceStep^[k] x₀) = some v then Nat.find h else 0
  have hfp_spec : ∀ v ∈ L, firstPos v < M.faceLength x₀ ∧ M.lab (M.faceStep^[firstPos v] x₀) = some v := by
    intro v hv
    have h := hpos_ex v hv
    simpa only [firstPos, dif_pos h] using Nat.find_spec h
  let ks : List ℕ :=
    (List.range (M.faceLength x₀)).filter fun k =>
      match M.lab (M.faceStep^[k] x₀) with
      | some v => decide (v ∈ L ∧ firstPos v = k)
      | none => false
  have hks_pw : ks.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hks_mem : ∀ k, k ∈ ks ↔ ∃ v ∈ L, firstPos v = k := by
    intro k
    simp only [ks, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨_, h⟩
      cases hl : M.lab (M.faceStep^[k] x₀) with
      | none => simp [hl] at h
      | some v =>
        simp [hl] at h
        exact ⟨v, h.1, h.2⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨hlt, hlab⟩ := hfp_spec v hv
      exact ⟨hlt, by simp [hlab, hv]⟩
  let L' : List ℕ := ks.map fun k => (M.lab (M.faceStep^[k] x₀)).getD 0
  have hL'_mem : ∀ v, v ∈ L' ↔ v ∈ L := by
    intro v
    simp only [L', List.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (hks_mem k).mp hk
      obtain ⟨_, hlab⟩ := hfp_spec w hw
      simpa [hlab] using hw
    · intro hv
      refine ⟨firstPos v, (hks_mem _).mpr ⟨v, hv, rfl⟩, ?_⟩
      rw [(hfp_spec v hv).2]; rfl
  have hL'_nd : L'.Nodup := by
    have hks_nd : ks.Nodup := hks_pw.imp fun h => ne_of_lt h
    refine hks_nd.map_on ?_
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨v₁, hv₁, rfl⟩ := (hks_mem k₁).mp hk₁
    obtain ⟨v₂, hv₂, rfl⟩ := (hks_mem k₂).mp hk₂
    rw [(hfp_spec v₁ hv₁).2, (hfp_spec v₂ hv₂).2] at heq
    simp only [Option.getD_some] at heq
    subst heq; rfl
  have hL'_len : L'.length = L.length := by
    have hset : L'.toFinset = L.toFinset := by
      ext v; simp [hL'_mem]
    rw [← List.toFinset_card_of_nodup hL'_nd, hset, List.toFinset_card_of_nodup hnd]
  have hL'_app : M.AppearsAround x₀ L' := by
    refine ⟨x₀, M.sameFace_refl x₀, fun i => ks[i.1]'(by simpa [L'] using i.2), ?_, ?_, ?_⟩
    · intro i j hij
      exact List.pairwise_iff_getElem.mp hks_pw i.1 j.1 (by simpa [L'] using i.2) (by simpa [L'] using j.2) hij
    · intro i
      dsimp only
      have hk := List.getElem_mem (show i.1 < ks.length by simpa [L'] using i.2)
      obtain ⟨v, hv, heq⟩ := (hks_mem _).mp hk
      rw [← heq]; exact (hfp_spec v hv).1
    · intro i
      have hi : i.1 < ks.length := by simpa [L'] using i.2
      have hk := List.getElem_mem hi
      obtain ⟨v, hv, heq⟩ := (hks_mem _).mp hk
      have hlab : M.lab (M.faceStep^[ks[i.1]'hi] x₀) = some v := heq ▸ (hfp_spec v hv).2
      have hget : L'[i.1]'i.2 = v := by
        simp only [L', List.getElem_map, hlab, Option.getD_some]
      simpa only [Fin.getElem_fin, hget] using hlab
  exact ⟨L', hL'_nd, hL'_len, hL'_mem, hL'_app⟩

/-! ## Relabeling a `NodeMap` by an injection on its nodes -/

namespace NodeMap

lemma relabelNodes_isValid {M : NodeMap} (hM : M.IsValid) {f : ℕ → ℕ}
    (hinj : ∀ u v, M.IsNode u → M.IsNode v → f u = f v → u = v) :
    (M.relabelNodes f).IsValid := by
  refine ⟨hM.1, fun x => ⟨by simp [relabelNodes, (hM.2.1 x).1], by simp [relabelNodes, (hM.2.1 x).2]⟩, ?_⟩
  intro x y w hx hy
  simp only [relabelNodes, Option.map_eq_some_iff] at hx hy
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, hfu⟩
  have huv : u = v := hinj u v ⟨x, hu⟩ ⟨y, hv⟩ hfu.symm
  subst huv
  exact hM.2.2 x y u hu hv

lemma relabelNodes_isNode_iff (M : NodeMap) (f : ℕ → ℕ) (w : ℕ) :
    (M.relabelNodes f).IsNode w ↔ ∃ v, M.IsNode v ∧ f v = w := by
  simp only [IsNode, relabelNodes, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, v, hv, rfl⟩; exact ⟨v, ⟨x, hv⟩, rfl⟩
  · rintro ⟨v, ⟨x, hv⟩, rfl⟩; exact ⟨x, v, hv, rfl⟩

lemma relabelNodes_appearsAround {M : NodeMap} {x₀ : Fin M.F} {ω : List ℕ}
    (happ : M.AppearsAround x₀ ω) (f : ℕ → ℕ) :
    (M.relabelNodes f).AppearsAround x₀ (ω.map f) := by
  rcases happ with ⟨x, hsf, pos, hsm, hlt, hlab⟩
  refine ⟨x, hsf, fun i => pos ⟨i.1, by simpa using i.2⟩,
    fun i j hij => hsm hij,
    fun i => hlt ⟨i.1, by simpa using i.2⟩,
    fun i => ?_⟩
  simp only [relabelNodes, Fin.getElem_fin, List.getElem_map]
  change (M.lab (M.faceStep^[pos ⟨i.1, _⟩] x)).map f = some (f (ω[i.1]'(by simpa using i.2)))
  rw [hlab ⟨i.1, by simpa using i.2⟩]; rfl

end NodeMap

/-! ## Peeling a `TracedMap` to one side of a simple cycle -/

private lemma peelSide_build_rendition {S : Society} {R : Rendition} (hR : R.IsRendition S)
    {M' : NodeMap} (hM'_v : M'.IsValid) (hM'_χ : M'.eulerChar = 2)
    (hM'_node_R : ∀ v, M'.IsNode v → R.map.IsNode v)
    (f_C' : Fin M'.F) (Ω₀ : List ℕ) (hΩ₀_app : M'.AppearsAround f_C' Ω₀)
    (keptCell : Fin R.cells.length → Prop)
    (keptIdxs : List (Fin R.cells.length)) (hkeptIdxs_nd : keptIdxs.Nodup)
    (hmem_keptIdxs : ∀ i, i ∈ keptIdxs ↔ keptCell i)
    (keptEdges : List (Fin S.graph.m))
    (hmem_keptEdges : ∀ j : Fin S.graph.m, j ∈ keptEdges ↔ keptCell (Rendition.cellOfEdge hR j.2))
    (cellFace : Fin R.cells.length → Fin M'.F)
    (cellPorts : Fin R.cells.length → List ℕ)
    (hcellPorts_spec : ∀ i, keptCell i →
      (cellPorts i).Nodup ∧ (cellPorts i).length = R.cells[i].ports.length ∧
      (∀ v, v ∈ cellPorts i ↔ v ∈ R.cells[i].ports) ∧ M'.AppearsAround (cellFace i) (cellPorts i))
    (hcellFace_ne_outer : ∀ i, keptCell i → ¬ M'.SameFace (cellFace i) f_C')
    (hcellFace_disj : ∀ i j, keptCell i → keptCell j → i ≠ j → ¬ M'.SameFace (cellFace i) (cellFace j))
    (hkept_port_node : ∀ i, keptCell i → ∀ v ∈ R.cells[i].ports, M'.IsNode v)
    (vs : List ℕ) (hvs_nd : vs.Nodup)
    (hmem_vs : ∀ v, v ∈ vs ↔ v < S.graph.n ∧ (M'.IsNode v ∨ ∃ i ∈ keptIdxs, v ∈ R.cells[i].verts)) :
    ∃ (S' : Society) (R' : Rendition),
      S'.graph.n = vs.length ∧
      R'.IsRendition S' ∧
      (R.IsOrdinary → R'.IsOrdinary) ∧
      S'.sites = Ω₀.map vs.idxOf ∧
      (∀ P : Path,
        P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
        P.edges ≠ [] →
        (∀ e ∈ P.edges, ∃ he : e < S.graph.m, keptCell (Rendition.cellOfEdge hR he)) →
        (∀ v ∈ P.verts, v ∈ vs) ∧
        ∃ P' : Path,
          P'.IsPathIn S'.graph {v | v < S'.graph.n} {e | e < S'.graph.m} ∧
          P'.verts = P.verts.map vs.idxOf) := by
  classical
  let relabel (v : ℕ) : ℕ := vs.idxOf v
  have hrelabel_lt : ∀ {v}, v ∈ vs → relabel v < vs.length := fun hv => List.idxOf_lt_length_iff.mpr hv
  have hrelabel_inj : ∀ {u v}, u ∈ vs → v ∈ vs → relabel u = relabel v → u = v := by
    intro u v hu hv h
    have h1 := List.getElem_idxOf (hrelabel_lt hu)
    have h2 := List.getElem_idxOf (hrelabel_lt hv)
    rw [← h1, ← h2]; congr 1
  have hM'_node_vs : ∀ v, M'.IsNode v → v ∈ vs := fun v hv =>
    (hmem_vs v).mpr ⟨hR.node_lt (hM'_node_R v hv), Or.inl hv⟩
  have hcell_vert_vs : ∀ i, keptCell i → ∀ v ∈ R.cells[i].verts, v ∈ vs := fun i hi v hv =>
    (hmem_vs v).mpr ⟨(hR.cell_props (List.getElem_mem i.2)).2.2.1 v hv, Or.inr ⟨i, (hmem_keptIdxs i).mpr hi, hv⟩⟩
  let S' : Society :=
    { graph :=
        { n := vs.length
          edges := keptEdges.map fun j => (relabel (S.graph.edge j).1, relabel (S.graph.edge j).2) }
      sites := Ω₀.map relabel }
  let mkCell (i : Fin R.cells.length) : Cell :=
    { ports := (cellPorts i).map relabel
      verts := R.cells[i].verts.map relabel
      edges := ((List.finRange keptEdges.length).filter fun k =>
        decide ((keptEdges[k]).1 ∈ R.cells[i].edges)).map Fin.val
      face := (cellFace i).1 }
  let R' : Rendition :=
    { map := M'.relabelNodes relabel
      outer := f_C'.1
      cells := keptIdxs.map mkCell
      center := 0 }
  have hR'_valid : R'.map.IsValid :=
    M'.relabelNodes_isValid hM'_v fun u v hu hv heq =>
      hrelabel_inj (hM'_node_vs u hu) (hM'_node_vs v hv) heq
  have hR'_node_lt : ∀ v, R'.map.IsNode v → v < S'.graph.n := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := (M'.relabelNodes_isNode_iff relabel v).mp hv
    exact hrelabel_lt (hM'_node_vs u hu)
  have hR'_outer : ∃ h : R'.outer < R'.map.F, R'.map.AppearsAround ⟨R'.outer, h⟩ S'.sites :=
    ⟨f_C'.2, M'.relabelNodes_appearsAround hΩ₀_app relabel⟩
  have hR'_cells_props : ∀ c ∈ R'.cells, c.ports.Nodup ∧ (∀ v ∈ c.ports, v ∈ c.verts) ∧
      (∀ v ∈ c.verts, v < S'.graph.n) ∧
      ∃ h : c.face < R'.map.F, R'.map.AppearsAround ⟨c.face, h⟩ c.ports := by
    intro c hc
    simp only [R', List.mem_map] at hc
    rcases hc with ⟨i, hi_mem, rfl⟩
    have hi : keptCell i := (hmem_keptIdxs i).mp hi_mem
    obtain ⟨hsp_nd, _, hsp_mem, hsp_app⟩ := hcellPorts_spec i hi
    refine ⟨?_, ?_, ?_, (cellFace i).2, M'.relabelNodes_appearsAround hsp_app relabel⟩
    · exact hsp_nd.map_on fun a ha b hb heq =>
        hrelabel_inj (hcell_vert_vs i hi a ((hR.cell_props (List.getElem_mem i.2)).2.1 a ((hsp_mem a).mp ha)))
          (hcell_vert_vs i hi b ((hR.cell_props (List.getElem_mem i.2)).2.1 b ((hsp_mem b).mp hb))) heq
    · intro v hv
      simp only [mkCell, List.mem_map] at hv ⊢
      rcases hv with ⟨u, hu, rfl⟩
      exact ⟨u, (hR.cell_props (List.getElem_mem i.2)).2.1 u ((hsp_mem u).mp hu), rfl⟩
    · intro v hv
      simp only [mkCell, List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩
      exact hrelabel_lt (hcell_vert_vs i hi u hu)
  have hR'_ne_outer : ∀ c ∈ R'.cells, ∀ (hc : c.face < R'.map.F) (ho : R'.outer < R'.map.F),
      ¬ R'.map.SameFace ⟨c.face, hc⟩ ⟨R'.outer, ho⟩ := by
    intro c hc hcf hof hsf
    simp only [R', List.mem_map] at hc
    rcases hc with ⟨i, hi_mem, rfl⟩
    exact hcellFace_ne_outer i ((hmem_keptIdxs i).mp hi_mem) hsf
  have hR'_distinct_faces : ∀ a b : Fin R'.cells.length, a ≠ b →
      ∀ (ha : R'.cells[a].face < R'.map.F) (hb : R'.cells[b].face < R'.map.F),
      ¬ R'.map.SameFace ⟨R'.cells[a].face, ha⟩ ⟨R'.cells[b].face, hb⟩ := by
    have hlen : R'.cells.length = keptIdxs.length := List.length_map _
    intro a b hab ha hb hsf
    have ha' : a.1 < keptIdxs.length := hlen ▸ a.2
    have hb' : b.1 < keptIdxs.length := hlen ▸ b.2
    let ia := keptIdxs[a.1]'ha'
    let ib := keptIdxs[b.1]'hb'
    have hia : keptCell ia := (hmem_keptIdxs ia).mp (List.getElem_mem ha')
    have hib : keptCell ib := (hmem_keptIdxs ib).mp (List.getElem_mem hb')
    have hne_i : ia ≠ ib := fun h => hab (Fin.ext ((List.Nodup.getElem_inj_iff hkeptIdxs_nd).mp h))
    have hfa : (⟨R'.cells[a].face, ha⟩ : Fin M'.F) = cellFace ia := Fin.ext (by simp [R', mkCell, ia])
    have hfb : (⟨R'.cells[b].face, hb⟩ : Fin M'.F) = cellFace ib := Fin.ext (by simp [R', mkCell, ib])
    have hsf' : M'.SameFace (cellFace ia) (cellFace ib) := by rw [← hfa, ← hfb]; exact hsf
    exact hcellFace_disj ia ib hia hib hne_i hsf'
  have hR'_edge_ends : ∀ c ∈ R'.cells, ∀ j ∈ c.edges, ∃ h : j < S'.graph.m,
      (S'.graph.edge ⟨j, h⟩).1 ∈ c.verts ∧ (S'.graph.edge ⟨j, h⟩).2 ∈ c.verts := by
    intro c hc j hj
    simp only [R', List.mem_map] at hc
    rcases hc with ⟨i, _, rfl⟩
    simp only [mkCell, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hj
    rcases hj with ⟨k, hk_in, rfl⟩
    have hS'_m : S'.graph.m = keptEdges.length := List.length_map _
    have hkm : k.1 < S'.graph.m := hS'_m.symm ▸ k.2
    have hends := hR.edge_ends_in_cell (List.getElem_mem i.2) hk_in
    refine ⟨hkm, ?_, ?_⟩
    · simp only [S', Graph.edge, List.getElem_map, mkCell, List.mem_map]
      exact ⟨(S.graph.edge keptEdges[k]).1, hends.2.1, rfl⟩
    · simp only [S', Graph.edge, List.getElem_map, mkCell, List.mem_map]
      exact ⟨(S.graph.edge keptEdges[k]).2, hends.2.2, rfl⟩
  have hR'_edge_unique : ∀ j < S'.graph.m, ∃ a : Fin R'.cells.length,
      j ∈ R'.cells[a].edges ∧ ∀ a' : Fin R'.cells.length, j ∈ R'.cells[a'].edges → a' = a := by
    have hS'_m : S'.graph.m = keptEdges.length := List.length_map _
    have hlen : R'.cells.length = keptIdxs.length := List.length_map _
    intro j hj
    have hj' : j < keptEdges.length := hS'_m ▸ hj
    let origE := keptEdges[j]'hj'
    let i := Rendition.cellOfEdge hR origE.2
    have hi_mem : i ∈ keptIdxs := (hmem_keptIdxs i).mpr ((hmem_keptEdges origE).mp (List.getElem_mem hj'))
    have hidx_lt : keptIdxs.idxOf i < R'.cells.length := by rw [hlen]; exact List.idxOf_lt_length_iff.mpr hi_mem
    refine ⟨⟨keptIdxs.idxOf i, hidx_lt⟩, ?_, ?_⟩
    · have hget_c : R'.cells[keptIdxs.idxOf i]'hidx_lt = mkCell i := by
        simp only [R', List.getElem_map]; congr 1; exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hi_mem)
      rw [Fin.getElem_fin, hget_c]
      simp only [mkCell, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨⟨j, hj'⟩, Rendition.cellOfEdge_mem hR origE.2, rfl⟩
    · intro a' ha'
      have ha'_lt : a'.1 < keptIdxs.length := hlen ▸ a'.2
      have hget_a' : R'.cells[a'] = mkCell (keptIdxs[a'.1]'ha'_lt) := by simp only [R', Fin.getElem_fin, List.getElem_map]
      rw [hget_a'] at ha'
      simp only [mkCell, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha'
      rcases ha' with ⟨k, hk_in, hk_eq⟩
      have hk_fin : k = ⟨j, hj'⟩ := Fin.ext hk_eq
      subst hk_fin
      have hieq : keptIdxs[a'.1]'ha'_lt = i := Rendition.cellOfEdge_unique hR origE.2 hk_in
      apply Fin.ext; dsimp only; rw [← hieq]
      exact (List.Nodup.idxOf_getElem hkeptIdxs_nd a'.1 ha'_lt).symm
  have hR'_vert_cov : ∀ v < S'.graph.n, R'.map.IsNode v ∨ ∃ c ∈ R'.cells, v ∈ c.verts := by
    intro v hv
    let u := vs[v]'hv
    have hrel_u : relabel u = v := List.Nodup.idxOf_getElem hvs_nd v hv
    rcases ((hmem_vs u).mp (List.getElem_mem hv)).2 with hn | ⟨i, hi_mem, hui⟩
    · exact Or.inl ((M'.relabelNodes_isNode_iff relabel v).mpr ⟨u, hn, hrel_u⟩)
    · exact Or.inr ⟨mkCell i, List.mem_map.mpr ⟨i, hi_mem, rfl⟩, List.mem_map.mpr ⟨u, hui, hrel_u⟩⟩
  have hR'_node_port : ∀ c ∈ R'.cells, ∀ v ∈ c.verts, R'.map.IsNode v → v ∈ c.ports := by
    intro c hc v hv hn
    simp only [R', List.mem_map] at hc
    rcases hc with ⟨i, hi_mem, rfl⟩
    have hi : keptCell i := (hmem_keptIdxs i).mp hi_mem
    simp only [mkCell, List.mem_map] at hv ⊢
    rcases hv with ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hrel_eq⟩ := (M'.relabelNodes_isNode_iff relabel (relabel u)).mp hn
    have huw : w = u := hrelabel_inj (hM'_node_vs w hw) (hcell_vert_vs i hi u hu) hrel_eq
    rw [huw] at hw
    have hu_port : u ∈ R.cells[i].ports :=
      hR.node_in_cell_is_port (List.getElem_mem i.2) hu (hM'_node_R u hw)
    exact ⟨u, ((hcellPorts_spec i hi).2.2.1 u).mpr hu_port, rfl⟩
  have hR'_shared : ∀ a b : Fin R'.cells.length, a ≠ b →
      ∀ v ∈ R'.cells[a].verts, v ∈ R'.cells[b].verts → R'.map.IsNode v := by
    intro a b hab v hva hvb
    have hlen : R'.cells.length = keptIdxs.length := List.length_map _
    have ha' : a.1 < keptIdxs.length := hlen ▸ a.2
    have hb' : b.1 < keptIdxs.length := hlen ▸ b.2
    let ia := keptIdxs[a.1]'ha'
    let ib := keptIdxs[b.1]'hb'
    have hia : keptCell ia := (hmem_keptIdxs ia).mp (List.getElem_mem ha')
    have hib : keptCell ib := (hmem_keptIdxs ib).mp (List.getElem_mem hb')
    have hne_i : ia ≠ ib := fun h => hab (Fin.ext ((List.Nodup.getElem_inj_iff hkeptIdxs_nd).mp h))
    simp only [R', Fin.getElem_fin, List.getElem_map, mkCell, List.mem_map] at hva hvb
    rcases hva with ⟨ua, hua, rfl⟩
    rcases hvb with ⟨ub, hub, hrel_eq⟩
    have huab : ub = ua := hrelabel_inj (hcell_vert_vs ib hib ub hub) (hcell_vert_vs ia hia ua hua) hrel_eq
    rw [huab] at hub
    have hnR : R.map.IsNode ua := hR.shared_vert_is_node hne_i hua hub
    have hp : ua ∈ R.cells[ia].ports := hR.node_in_cell_is_port (List.getElem_mem ia.2) hua hnR
    exact (M'.relabelNodes_isNode_iff relabel _).mpr ⟨ua, hkept_port_node ia hia ua hp, rfl⟩
  have hR'_rend : R'.IsRendition S' :=
    ⟨hR'_valid, hM'_χ, hR'_node_lt, hR'_outer, hR'_cells_props, hR'_ne_outer,
      hR'_distinct_faces, hR'_edge_ends, hR'_edge_unique, hR'_vert_cov, hR'_node_port, hR'_shared⟩
  have hR'_ord : R.IsOrdinary → R'.IsOrdinary := by
    intro hord c hc
    simp only [R', List.mem_map] at hc
    rcases hc with ⟨i, hi_mem, rfl⟩
    simp only [mkCell, List.length_map]
    rw [(hcellPorts_spec i ((hmem_keptIdxs i).mp hi_mem)).2.1]
    exact hord R.cells[i] (List.getElem_mem i.2)
  have hpath_lift : ∀ P : Path,
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      P.edges ≠ [] →
      (∀ e ∈ P.edges, ∃ he : e < S.graph.m, keptCell (Rendition.cellOfEdge hR he)) →
      (∀ v ∈ P.verts, v ∈ vs) ∧
      ∃ P' : Path,
        P'.IsPathIn S'.graph {v | v < S'.graph.n} {e | e < S'.graph.m} ∧
        P'.verts = P.verts.map relabel := by
    intro P hP hPne hPe
    have hEL : P.edges.length + 1 = P.verts.length := hP.2.2.1
    have hEpos : 0 < P.edges.length := List.length_pos_of_ne_nil hPne
    have hverts_in : ∀ v ∈ P.verts, v ∈ vs := by
      intro v hv
      rcases List.mem_iff_getElem.mp hv with ⟨k, hk, rfl⟩
      by_cases hkE : k < P.edges.length
      · obtain ⟨hm, _, hjoin⟩ := hP.2.2.2.2 ⟨k, hkE⟩
        obtain ⟨hm', hkc⟩ := hPe (P.edges[k]'hkE) (List.getElem_mem hkE)
        have hdk : P.verts.getD k 0 = P.verts[k]'hk := by simp [List.getD_eq_getElem?_getD, hk]
        rw [hdk] at hjoin
        have hends := hR.edge_ends_in_cell (List.getElem_mem (Rendition.cellOfEdge hR hm').2)
          (Rendition.cellOfEdge_mem hR hm')
        rcases hjoin with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hcell_vert_vs _ hkc _ (h1 ▸ hends.2.1)
        · exact hcell_vert_vs _ hkc _ (h2 ▸ hends.2.2)
      · have hk1 : k - 1 < P.edges.length := by omega
        obtain ⟨hm, _, hjoin⟩ := hP.2.2.2.2 ⟨k - 1, hk1⟩
        obtain ⟨hm', hkc⟩ := hPe (P.edges[k - 1]'hk1) (List.getElem_mem hk1)
        have hdk : P.verts.getD (k - 1 + 1) 0 = P.verts[k]'hk := by
          have : k - 1 + 1 = k := by omega
          simp [this, List.getD_eq_getElem?_getD, hk]
        rw [hdk] at hjoin
        have hends := hR.edge_ends_in_cell (List.getElem_mem (Rendition.cellOfEdge hR hm').2)
          (Rendition.cellOfEdge_mem hR hm')
        rcases hjoin with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hcell_vert_vs _ hkc _ (h2 ▸ hends.2.2)
        · exact hcell_vert_vs _ hkc _ (h1 ▸ hends.2.1)
    let es' : List ℕ :=
      List.ofFn fun k : Fin P.edges.length =>
        keptEdges.idxOf ⟨P.edges[k], (hP.2.2.2.2 k).1⟩
    let P' : Path := { verts := P.verts.map relabel, edges := es' }
    refine ⟨hverts_in, P', ⟨by simp [P', hP.1],
      hP.2.1.map_on fun a ha b hb heq => hrelabel_inj (hverts_in a ha) (hverts_in b hb) heq,
      by simp [P', es', hEL], fun w hw => by
        simp only [P', List.mem_map] at hw; rcases hw with ⟨u, hu, rfl⟩; exact hrelabel_lt (hverts_in u hu),
      ?_⟩, rfl⟩
    intro k
    have hkE : k.1 < P.edges.length := by simpa [P', es'] using k.2
    obtain ⟨hm, _, hjoin⟩ := hP.2.2.2.2 ⟨k.1, hkE⟩
    obtain ⟨hm', hkc⟩ := hPe (P.edges[k.1]'hkE) (List.getElem_mem hkE)
    have hmem_k : (⟨P.edges[k.1]'hkE, hm⟩ : Fin S.graph.m) ∈ keptEdges := (hmem_keptEdges _).mpr hkc
    have hidx_lt : keptEdges.idxOf ⟨P.edges[k.1]'hkE, hm⟩ < keptEdges.length :=
      List.idxOf_lt_length_iff.mpr hmem_k
    have hget_e : P'.edges[k] = keptEdges.idxOf ⟨P.edges[k.1]'hkE, hm⟩ := by simp [P', es']
    have hlt_m : P'.edges[k] < S'.graph.m := by
      rw [hget_e]
      change List.idxOf ⟨P.edges[k.1]'hkE, hm⟩ keptEdges <
        (keptEdges.map fun j => (relabel (S.graph.edge j).1, relabel (S.graph.edge j).2)).length
      rw [List.length_map]
      exact hidx_lt
    refine ⟨hlt_m, hlt_m, ?_⟩
    have hget_ke : keptEdges[P'.edges[k]]'(by rw [hget_e]; exact hidx_lt) = ⟨P.edges[k.1]'hkE, hm⟩ := by
      simp only [hget_e]; exact List.getElem_idxOf hidx_lt
    have hedge_eq : S'.graph.edge ⟨P'.edges[k], hlt_m⟩ =
        (relabel (S.graph.edge ⟨P.edges[k.1]'hkE, hm⟩).1,
         relabel (S.graph.edge ⟨P.edges[k.1]'hkE, hm⟩).2) := by
      change (keptEdges.map fun j => (relabel (S.graph.edge j).1, relabel (S.graph.edge j).2))[P'.edges[k]]'hlt_m = _
      exact (List.getElem_map _).trans
        (congrArg (fun j => (relabel (S.graph.edge j).1, relabel (S.graph.edge j).2)) hget_ke)
    rw [hedge_eq]
    have hdk : P'.verts.getD k.1 0 = relabel (P.verts.getD k.1 0) := by
      have h1 : k.1 < P.verts.length := by omega
      simp [P', List.getD_eq_getElem?_getD, h1]
    have hdk1 : P'.verts.getD (k.1 + 1) 0 = relabel (P.verts.getD (k.1 + 1) 0) := by
      have h1 : k.1 + 1 < P.verts.length := by omega
      simp [P', List.getD_eq_getElem?_getD, h1]
    rw [hdk, hdk1]
    rcases hjoin with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg relabel h1, congrArg relabel h2⟩
    · exact Or.inr ⟨congrArg relabel h1, congrArg relabel h2⟩
  exact ⟨S', R', rfl, hR'_rend, hR'_ord, rfl, hpath_lift⟩

/-- Peel a `TracedMap S R` along a simple cycle `Γ` to the side of `f_side`, compressing retained
vertices into `Fin vs.length` and returning a valid disk rendition `R'` of the peeled side society
`S'`. Every path in `S.graph` whose edges lie in `f_side`-side cells lifts cleanly into `S'.graph`. -/
theorem TracedMap.peelSideRendition {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (T : TracedMap S R)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, T.map.lab c = some v)
    (f_side : Fin T.map.F) (arcChoice : Fin R.cells.length → Bool) :
    let keptCell (i : Fin R.cells.length) : Prop :=
      T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice i)
    ∃ (S' : Society) (R' : Rendition) (vs : List ℕ),
      vs.Nodup ∧
      (∀ v ∈ vs, v < S.graph.n) ∧
      S'.graph.n = vs.length ∧
      R'.IsRendition S' ∧
      (R.IsOrdinary → R'.IsOrdinary) ∧
      (∀ c ∈ Γ, ∀ v, T.map.lab c = some v → v ∈ vs) ∧
      S'.sites = (Γ.filterMap T.map.lab).map vs.idxOf ∧
      (∀ P : Path,
        P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
        P.edges ≠ [] →
        (∀ e ∈ P.edges, ∃ he : e < S.graph.m, keptCell (Rendition.cellOfEdge hR he)) →
        (∀ v ∈ P.verts, v ∈ vs) ∧
        ∃ P' : Path,
          P'.IsPathIn S'.graph {v | v < S'.graph.n} {e | e < S'.graph.m} ∧
          P'.verts = P.verts.map vs.idxOf) := by
  classical
  intro keptCell
  let Γ' := T.map.toMap.alignCycleToSide Γ f_side
  have hΓ'_len : Γ'.length = Γ.length := T.map.toMap.alignCycleToSide_length Γ f_side
  have hΓ'_cyc : T.map.IsCycle Γ' := T.map.toMap.alignCycleToSide_isCycle T.valid.1 hΓ f_side
  have hΓ'_side : ∀ c ∈ Γ', T.map.SameFaceSide Γ' f_side c :=
    T.map.toMap.alignCycleToSide_on_side T.valid.1 T.sphere hΓ f_side
  have hΓ'_sfs : ∀ x y, T.map.SameFaceSide Γ' x y ↔ T.map.SameFaceSide Γ x y :=
    T.map.toMap.alignCycleToSide_sameFaceSide_iff Γ f_side
  have hΓ'_lab_eq : ∀ i (hi : i < Γ'.length), T.map.lab (Γ'[i]'hi) = T.map.lab (Γ[i]'(hΓ'_len ▸ hi)) :=
    fun i hi => T.map.alignCycleToSide_lab T.valid Γ f_side i hi
  obtain ⟨M', e, f_C', hM'_v, hM'_χ, hM'_lab, _, _, _, _, hM'_fClen, hM'_fCstep, hM'_unt⟩ :=
    T.map.peel_to_side_of_cycle T.valid T.sphere hΓ'_cyc hΓ'_side
  let keep : Fin T.map.F → Prop := fun z =>
    T.map.SameFaceSide Γ' f_side z ∨ T.map.SameFaceSide Γ' f_side (T.map.t2 z)
  -- Nodes of `M'` are nodes of `T.map` (hence of `R.map`, `< S.graph.n`).
  have hM'_node_T : ∀ v, M'.IsNode v → T.map.IsNode v := by
    rintro v ⟨z, hz⟩
    exact ⟨(e.symm z).1, by rw [← hM'_lab (e.symm z), e.apply_symm_apply]; exact hz⟩
  have hM'_node_lt : ∀ v, M'.IsNode v → v < S.graph.n := fun v hv =>
    hR.node_lt ((T.isNode_iff v).mp (hM'_node_T v hv))
  -- Labels along `Γ` (identical to labels along `Γ'`).
  let Ω₀ : List ℕ := Γ.filterMap T.map.lab
  have hΩ₀_len : Ω₀.length = Γ.length := by
    have hfm : ∀ l : List (Fin T.map.F), (∀ c ∈ l, ∃ v, T.map.lab c = some v) →
        (l.filterMap T.map.lab).length = l.length := by
      intro l hl; induction l with
      | nil => rfl
      | cons a t ih =>
        obtain ⟨v, hv⟩ := hl a (List.mem_cons_self ..)
        simp only [List.filterMap_cons, hv, List.length_cons]
        exact congrArg (· + 1) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
    exact hfm Γ hΓ_lab
  have hΩ₀_get : ∀ i (hi : i < Γ.length), T.map.lab (Γ[i]'hi) = some (Ω₀[i]'(hΩ₀_len ▸ hi)) := by
    have hfm_get : ∀ (l : List (Fin T.map.F)) (hl : ∀ c ∈ l, ∃ v, T.map.lab c = some v)
        (i : ℕ) (hi : i < l.length) (hi' : i < (l.filterMap T.map.lab).length),
        T.map.lab (l[i]'hi) = some ((l.filterMap T.map.lab)[i]'hi') := by
      intro l; induction l with
      | nil => intro _ i hi; simp at hi
      | cons a t ih =>
        intro hl i hi hi'
        obtain ⟨v, hv⟩ := hl a (List.mem_cons_self ..)
        cases i with
        | zero => simp [hv]
        | succ m =>
          have hcons : ((a :: t).filterMap T.map.lab) = v :: t.filterMap T.map.lab := by
            simp [hv]
          have hm : m < t.length := by simpa using hi
          have hm' : m < (t.filterMap T.map.lab).length := by rw [hcons] at hi'; simpa using hi'
          have h1 := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) m hm hm'
          simpa [hcons] using h1
    exact fun i hi => hfm_get Γ hΓ_lab i hi (hΩ₀_len ▸ hi)
  have hΩ₀_nd : Ω₀.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.1 < Γ.length := hΩ₀_len ▸ i.2
    have hj : j.1 < Γ.length := hΩ₀_len ▸ j.2
    have h1 := hΩ₀_get i.1 hi
    have h2 := hΩ₀_get j.1 hj
    have heq : T.map.lab (Γ[i.1]'hi) = T.map.lab (Γ[j.1]'hj) := by
      rw [h1, h2]; exact congrArg some hij
    by_contra hne
    have hsv := T.valid.2.2 (Γ[i.1]'hi) (Γ[j.1]'hj) (Ω₀[i.1]'i.2) h1 (heq.symm.trans h1)
    exact hΓ.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this))) hsv
  have hΩ₀_app : M'.AppearsAround f_C' Ω₀ := by
    refine ⟨f_C', M'.sameFace_refl f_C', fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro i; rw [hM'_fClen, hΓ'_len, ← hΩ₀_len]; exact i.2
    · intro i
      have hi' : i.1 < Γ'.length := by rw [hΓ'_len, ← hΩ₀_len]; exact i.2
      rw [(hM'_fCstep ⟨i.1, hi'⟩).2, Fin.getElem_fin, hΓ'_lab_eq i.1 hi']
      exact hΩ₀_get i.1 (hΓ'_len ▸ hi')
  have hΩ₀_node : ∀ v ∈ Ω₀, M'.IsNode v := by
    intro v hv
    rcases List.mem_iff_getElem.mp hv with ⟨i, hi, rfl⟩
    have hi' : i < Γ'.length := by rw [hΓ'_len, ← hΩ₀_len]; exact hi
    exact ⟨M'.faceStep^[i] f_C', by
      rw [(hM'_fCstep ⟨i, hi'⟩).2, Fin.getElem_fin, hΓ'_lab_eq i hi']; exact hΩ₀_get i (hΓ'_len ▸ hi')⟩
  -- Retained cells and retained edges.
  let keptIdxs : List (Fin R.cells.length) :=
    (List.finRange R.cells.length).filter fun i => decide (keptCell i)
  have hkeptIdxs_nd : keptIdxs.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have hmem_keptIdxs : ∀ i : Fin R.cells.length, i ∈ keptIdxs ↔ keptCell i := by
    intro i; simp [keptIdxs]
  let keptEdges : List (Fin S.graph.m) :=
    (List.finRange S.graph.m).filter fun j => decide (keptCell (Rendition.cellOfEdge hR j.2))
  have hkeptEdges_nd : keptEdges.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have hmem_keptEdges : ∀ j : Fin S.graph.m, j ∈ keptEdges ↔ keptCell (Rendition.cellOfEdge hR j.2) := by
    intro j; simp [keptEdges]
  -- Every terminal of a kept cell is a node of `M'` and appears on `cellFace i`.
  have hkept_side : ∀ i : Fin R.cells.length, keptCell i →
      T.map.SameFaceSide Γ' f_side (T.shrunkFace arcChoice i) := fun i hi => (hΓ'_sfs _ _).mpr hi
  let cellFace (i : Fin R.cells.length) : Fin M'.F :=
    if hi : keptCell i then e ⟨T.shrunkFace arcChoice i, (hM'_unt _ (hkept_side i hi)).choose⟩ else f_C'
  have hcellFace_eq : ∀ i (hi : keptCell i),
      cellFace i = e ⟨T.shrunkFace arcChoice i, (hM'_unt _ (hkept_side i hi)).choose⟩ :=
    fun i hi => dif_pos hi
  have hkept_port_face : ∀ (i : Fin R.cells.length) (hi : keptCell i) (v : ℕ),
      v ∈ R.cells[i].ports → ∃ z : Fin M'.F, M'.SameFace z (cellFace i) ∧ M'.lab z = some v := by
    intro i hi v hv
    rw [hcellFace_eq i hi]
    obtain ⟨w, hwf, hwl⟩ := T.port_in_shrunkFace hCyl arcChoice i hv
    have hw_side : T.map.SameFaceSide Γ' f_side w :=
      Relation.EqvGen.trans _ _ _ (hkept_side i hi)
        ((Map.sameFace_iff_eqvGen.mp hwf.symm).mono fun _ _ h => Or.inl h)
    refine ⟨e ⟨w, Or.inl hw_side⟩, ?_, (hM'_lab ⟨w, Or.inl hw_side⟩).trans hwl⟩
    exact (((hM'_unt _ (hkept_side i hi)).choose_spec.2.2.2.1 ⟨w, Or.inl hw_side⟩).mpr hwf.symm).symm
  let cellPorts (i : Fin R.cells.length) : List ℕ :=
    if hi : keptCell i then
      (M'.sortAroundFace hM'_v (cellFace i) R.cells[i].ports (hR.cell_props (List.getElem_mem i.2)).1
        (fun v hv => hkept_port_face i hi v hv)).choose
    else []
  have hcellPorts_spec : ∀ i, keptCell i →
      (cellPorts i).Nodup ∧ (cellPorts i).length = R.cells[i].ports.length ∧
      (∀ v, v ∈ cellPorts i ↔ v ∈ R.cells[i].ports) ∧ M'.AppearsAround (cellFace i) (cellPorts i) := by
    intro i hi
    simp only [cellPorts, dif_pos hi]
    exact (M'.sortAroundFace hM'_v (cellFace i) R.cells[i].ports (hR.cell_props (List.getElem_mem i.2)).1
      (fun v hv => hkept_port_face i hi v hv)).choose_spec
  have hcellFace_ne_outer : ∀ i, keptCell i → ¬ M'.SameFace (cellFace i) f_C' := by
    intro i hi hsf
    rw [hcellFace_eq i hi] at hsf
    exact (hM'_unt _ (hkept_side i hi)).choose_spec.1 hsf.symm
  have hcellFace_disj : ∀ ia ib, keptCell ia → keptCell ib → ia ≠ ib →
      ¬ M'.SameFace (cellFace ia) (cellFace ib) := by
    intro ia ib hia hib hne_i hsf
    rw [hcellFace_eq ia hia, hcellFace_eq ib hib] at hsf
    have hsfT : T.map.SameFace (T.shrunkFace arcChoice ia) (T.shrunkFace arcChoice ib) :=
      ((hM'_unt _ (hkept_side ia hia)).choose_spec.2.2.2.1 _).mp hsf
    by_cases h1 : ia.1 = R.center <;> by_cases h2 : ib.1 = R.center
    · exact hne_i (Fin.ext (h1.trans h2.symm))
    · simp only [TracedMap.shrunkFace, h1, h2, ↓reduceDIte] at hsfT
      cases hcb : arcChoice ib <;> simp only [hcb, Bool.false_eq_true, ↓reduceIte] at hsfT
      · exact (T.cell_ne_center ib h2).1 hsfT.symm
      · exact (T.cell_ne_center ib h2).2 hsfT.symm
    · simp only [TracedMap.shrunkFace, h1, h2, ↓reduceDIte] at hsfT
      cases hca : arcChoice ia <;> simp only [hca, Bool.false_eq_true, ↓reduceIte] at hsfT
      · exact (T.cell_ne_center ia h1).1 hsfT
      · exact (T.cell_ne_center ia h1).2 hsfT
    · simp only [TracedMap.shrunkFace, h1, h2, ↓reduceDIte] at hsfT
      cases hca : arcChoice ia <;> cases hcb : arcChoice ib <;>
        simp only [hca, hcb, Bool.false_eq_true, ↓reduceIte] at hsfT
      · exact (T.cells_face_disjoint ia ib h1 h2 hne_i).1 hsfT
      · exact (T.cells_face_disjoint ia ib h1 h2 hne_i).2.1 hsfT
      · exact (T.cells_face_disjoint ia ib h1 h2 hne_i).2.2.1 hsfT
      · exact (T.cells_face_disjoint ia ib h1 h2 hne_i).2.2.2 hsfT
  let V_keep : Finset ℕ :=
    (Finset.range S.graph.n).filter fun v => M'.IsNode v ∨ ∃ i ∈ keptIdxs, v ∈ R.cells[i].verts
  let vs : List ℕ := V_keep.toList
  have hvs_nd : vs.Nodup := Finset.nodup_toList V_keep
  have hmem_vs : ∀ v, v ∈ vs ↔ v < S.graph.n ∧ (M'.IsNode v ∨ ∃ i ∈ keptIdxs, v ∈ R.cells[i].verts) := by
    intro v; simp [vs, V_keep]
  have hΓ_in_vs : ∀ c ∈ Γ, ∀ v, T.map.lab c = some v → v ∈ vs := by
    intro c hc v hlv
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    have hv_eq : Ω₀[i]'(hΩ₀_len ▸ hi) = v := Option.some.inj ((hΩ₀_get i hi).symm.trans hlv)
    have hn := hΩ₀_node v (hv_eq ▸ List.getElem_mem (hΩ₀_len ▸ hi))
    exact (hmem_vs v).mpr ⟨hM'_node_lt v hn, Or.inl hn⟩
  obtain ⟨S', R', hS'n, hR'rend, hR'ord, hS'sites, hpath_lift⟩ :=
    peelSide_build_rendition hR hM'_v hM'_χ (fun v hv => (T.isNode_iff v).mp (hM'_node_T v hv))
      f_C' Ω₀ hΩ₀_app keptCell keptIdxs hkeptIdxs_nd hmem_keptIdxs keptEdges hmem_keptEdges
      cellFace cellPorts hcellPorts_spec hcellFace_ne_outer hcellFace_disj
      (fun i hi v hv => let ⟨z, _, hlz⟩ := hkept_port_face i hi v hv; ⟨z, hlz⟩)
      vs hvs_nd hmem_vs
  exact ⟨S', R', vs, hvs_nd, fun v hv => ((hmem_vs v).mp hv).1, hS'n, hR'rend, hR'ord,
    hΓ_in_vs, hS'sites, hpath_lift⟩

/-- In an vortex-free disk rendition, two vertex-disjoint paths whose edges all lie in cells on the
same side of a simple cycle `Γ` cannot connect alternating pairs of vertices along `Γ`. -/
theorem TracedMap.no_alternating_side_paths {S : Society} {R : Rendition}
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (T : TracedMap S R) (hOrd : R.IsOrdinary)
    {Γ : List (Fin T.map.F)} (hΓ : T.map.IsCycle Γ)
    (hΓ_lab : ∀ c ∈ Γ, ∃ v, T.map.lab c = some v)
    (f_side : Fin T.map.F) (arcChoice : Fin R.cells.length → Bool)
    {k₀ k₁ k₂ k₃ : ℕ} (hk01 : k₀ < k₁) (hk12 : k₁ < k₂) (hk23 : k₂ < k₃) (hk3 : k₃ < Γ.length)
    {u₀ v₁ u₂ v₃ : ℕ}
    (hu0 : T.map.lab (Γ[k₀]'(by omega)) = some u₀)
    (hv1 : T.map.lab (Γ[k₁]'(by omega)) = some v₁)
    (hu2 : T.map.lab (Γ[k₂]'(by omega)) = some u₂)
    (hv3 : T.map.lab (Γ[k₃]'hk3) = some v₃)
    {P₁ P₂ : Path}
    (hP₁ : P₁.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP₂ : P₂.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hdisj : ∀ v ∈ P₁.verts, v ∉ P₂.verts)
    (hP₁_f : P₁.first = u₀) (hP₁_l : P₁.last = u₂)
    (hP₂_f : P₂.first = v₁) (hP₂_l : P₂.last = v₃)
    (hP₁_side : ∀ e ∈ P₁.edges, ∃ he : e < S.graph.m,
      T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice (Rendition.cellOfEdge hR he)))
    (hP₂_side : ∀ e ∈ P₂.edges, ∃ he : e < S.graph.m,
      T.map.SameFaceSide Γ f_side (T.shrunkFace arcChoice (Rendition.cellOfEdge hR he))) :
    False := by
  obtain ⟨S', R', vs, hvs_nd, _, _, hR'_rend, hR'_ord, hΓ_vs, hS'_sites, hlift⟩ :=
    T.peelSideRendition hR hCyl hΓ hΓ_lab f_side arcChoice
  -- Distinctness of `u₀, v₁, u₂, v₃` from `hΓ.2.1`.
  have hne_at : ∀ {a b : ℕ} (ha : a < Γ.length) (hb : b < Γ.length) {xa xb : ℕ},
      a ≠ b → T.map.lab (Γ[a]'ha) = some xa → T.map.lab (Γ[b]'hb) = some xb → xa ≠ xb := by
    intro a b ha hb xa xb hab hla hlb heq; subst heq
    exact hΓ.2.1 ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Fin.val h))
      (T.valid.2.2 _ _ xa hla hlb)
  have hu02 : u₀ ≠ u₂ := hne_at (by omega) (by omega) (by omega) hu0 hu2
  have hv13 : v₁ ≠ v₃ := hne_at (by omega) hk3 (by omega) hv1 hv3
  have hP₁_ne : P₁.edges ≠ [] := by
    intro h0
    have hlen1 : P₁.verts.length = 1 := by have := hP₁.2.2.1; rw [h0] at this; simpa using this.symm
    rcases P₁ with ⟨vs1, es1⟩
    rcases vs1 with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp at hlen1
    simp [Path.first] at hP₁_f; simp [Path.last] at hP₁_l
    exact hu02 (hP₁_f.symm.trans hP₁_l)
  have hP₂_ne : P₂.edges ≠ [] := by
    intro h0
    have hlen1 : P₂.verts.length = 1 := by have := hP₂.2.2.1; rw [h0] at this; simpa using this.symm
    rcases P₂ with ⟨vs2, es2⟩
    rcases vs2 with _ | ⟨x, _ | ⟨_, _⟩⟩ <;> simp at hlen1
    simp [Path.first] at hP₂_f; simp [Path.last] at hP₂_l
    exact hv13 (hP₂_f.symm.trans hP₂_l)
  obtain ⟨hP₁_vs, P₁', hP₁'_in, hP₁'_v⟩ := hlift P₁ hP₁ hP₁_ne hP₁_side
  obtain ⟨hP₂_vs, P₂', hP₂'_in, hP₂'_v⟩ := hlift P₂ hP₂ hP₂_ne hP₂_side
  have hrelabel_inj : ∀ {a b}, a ∈ vs → b ∈ vs → vs.idxOf a = vs.idxOf b → a = b := by
    intro a b ha hb h
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
    rw [← h1, ← h2]; congr 1
  -- Compute `first` and `last` of `P₁'` and `P₂'`.
  have hfirst_map : ∀ (P : Path) (P' : Path), P.verts ≠ [] → P'.verts = P.verts.map vs.idxOf →
      P'.first = vs.idxOf P.first := by
    intro P P' hne hv
    cases h : P.verts with
    | nil => exact (hne h).elim
    | cons a t => simp [Path.first, hv, h]
  have hlast_map : ∀ (P : Path) (P' : Path), P.verts ≠ [] → P'.verts = P.verts.map vs.idxOf →
      P'.last = vs.idxOf P.last := by
    intro P P' hne hv
    have hgl : ∀ (l : List ℕ), l ≠ [] → (l.map vs.idxOf).getLastD 0 = vs.idxOf (l.getLastD 0) := by
      intro l; induction l with
      | nil => intro h; exact (h rfl).elim
      | cons a t ih =>
        intro _; cases t with
        | nil => rfl
        | cons b s => exact ih (List.cons_ne_nil _ _)
    simp only [Path.last, hv]; exact hgl P.verts hne
  have hP₁'_f : P₁'.first = vs.idxOf u₀ := (hfirst_map P₁ P₁' hP₁.1 hP₁'_v).trans (congrArg vs.idxOf hP₁_f)
  have hP₁'_l : P₁'.last = vs.idxOf u₂ := (hlast_map P₁ P₁' hP₁.1 hP₁'_v).trans (congrArg vs.idxOf hP₁_l)
  have hP₂'_f : P₂'.first = vs.idxOf v₁ := (hfirst_map P₂ P₂' hP₂.1 hP₂'_v).trans (congrArg vs.idxOf hP₂_f)
  have hP₂'_l : P₂'.last = vs.idxOf v₃ := (hlast_map P₂ P₂' hP₂.1 hP₂'_v).trans (congrArg vs.idxOf hP₂_l)
  -- Index of `vs.idxOf (lab Γ[k])` in `S'.sites` is `k`!
  let Ω₀ := Γ.filterMap T.map.lab
  have hΩ₀_len : Ω₀.length = Γ.length := by
    have hfm : ∀ l : List (Fin T.map.F), (∀ c ∈ l, ∃ v, T.map.lab c = some v) →
        (l.filterMap T.map.lab).length = l.length := by
      intro l hl; induction l with
      | nil => rfl
      | cons a t ih =>
        obtain ⟨v, hv⟩ := hl a (List.mem_cons_self ..)
        simp only [List.filterMap_cons, hv, List.length_cons]
        exact congrArg (· + 1) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
    exact hfm Γ hΓ_lab
  have hΩ₀_get : ∀ i (hi : i < Γ.length), T.map.lab (Γ[i]'hi) = some (Ω₀[i]'(hΩ₀_len ▸ hi)) := by
    have hfm_get : ∀ (l : List (Fin T.map.F)) (hl : ∀ c ∈ l, ∃ v, T.map.lab c = some v)
        (i : ℕ) (hi : i < l.length) (hi' : i < (l.filterMap T.map.lab).length),
        T.map.lab (l[i]'hi) = some ((l.filterMap T.map.lab)[i]'hi') := by
      intro l; induction l with
      | nil => intro _ i hi; simp at hi
      | cons a t ih =>
        intro hl i hi hi'
        obtain ⟨v, hv⟩ := hl a (List.mem_cons_self ..)
        cases i with
        | zero => simp [hv]
        | succ m =>
          have hcons : ((a :: t).filterMap T.map.lab) = v :: t.filterMap T.map.lab := by
            simp [hv]
          have hm : m < t.length := by simpa using hi
          have hm' : m < (t.filterMap T.map.lab).length := by rw [hcons] at hi'; simpa using hi'
          have h1 := ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) m hm hm'
          simpa [hcons] using h1
    exact fun i hi => hfm_get Γ hΓ_lab i hi (hΩ₀_len ▸ hi)
  have hS'_nd : S'.sites.Nodup := by
    rw [hS'_sites]
    have hΩ₀_nd : Ω₀.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      by_contra hne
      exact hne_at (hΩ₀_len ▸ i.2) (hΩ₀_len ▸ j.2) (fun h => hne (Fin.ext h))
        (hΩ₀_get i.1 (hΩ₀_len ▸ i.2)) (hΩ₀_get j.1 (hΩ₀_len ▸ j.2)) hij
    refine hΩ₀_nd.map_on fun a ha b hb heq => ?_
    rcases List.mem_iff_getElem.mp ha with ⟨ia, hia, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨ib, hib, rfl⟩
    exact hrelabel_inj
      (hΓ_vs _ (List.getElem_mem (hΩ₀_len ▸ hia)) _ (hΩ₀_get ia (hΩ₀_len ▸ hia)))
      (hΓ_vs _ (List.getElem_mem (hΩ₀_len ▸ hib)) _ (hΩ₀_get ib (hΩ₀_len ▸ hib))) heq
  have hsite_at : ∀ {k : ℕ} (hk : k < Γ.length) {x : ℕ}, T.map.lab (Γ[k]'hk) = some x →
      vs.idxOf x ∈ S'.sites ∧ S'.sites.idxOf (vs.idxOf x) = k := by
    intro k hk x hlx
    have hx_eq : Ω₀[k]'(hΩ₀_len ▸ hk) = x := Option.some.inj ((hΩ₀_get k hk).symm.trans hlx)
    have hk' : k < S'.sites.length := by rw [hS'_sites, List.length_map, hΩ₀_len]; exact hk
    have hget : S'.sites[k]'hk' = vs.idxOf x := by
      simp only [hS'_sites, List.getElem_map]
      exact congrArg vs.idxOf hx_eq
    exact ⟨hget ▸ List.getElem_mem hk', by rw [← hget]; exact List.Nodup.idxOf_getElem hS'_nd k hk'⟩
  obtain ⟨hm0, hi0⟩ := hsite_at (by omega) hu0
  obtain ⟨hm1, hi1⟩ := hsite_at (by omega) hv1
  obtain ⟨hm2, hi2⟩ := hsite_at (by omega) hu2
  obtain ⟨hm3, hi3⟩ := hsite_at hk3 hv3
  have hcross : S'.HasCross := by
    refine ⟨P₁', P₂', hP₁'_in, hP₂'_in, ?_, ?_, ?_, hP₁'_f ▸ hm0, hP₁'_l ▸ hm2,
      hP₂'_f ▸ hm1, hP₂'_l ▸ hm3, ?_⟩
    · intro w hw1 hw2
      rw [hP₁'_v, List.mem_map] at hw1
      rw [hP₂'_v, List.mem_map] at hw2
      rcases hw1 with ⟨a, ha, rfl⟩
      rcases hw2 with ⟨b, hb, heq⟩
      have hab : b = a := hrelabel_inj (hP₂_vs b hb) (hP₁_vs a ha) heq
      exact hdisj a ha (hab ▸ hb)
    · rw [hP₁'_f, hP₁'_l]; intro h
      exact hu02 (hrelabel_inj (hΓ_vs _ (List.getElem_mem _) _ hu0) (hΓ_vs _ (List.getElem_mem _) _ hu2) h)
    · rw [hP₂'_f, hP₂'_l]; intro h
      exact hv13 (hrelabel_inj (hΓ_vs _ (List.getElem_mem _) _ hv1) (hΓ_vs _ (List.getElem_mem _) _ hv3) h)
    · rw [hP₁'_f, hP₁'_l, hP₂'_f, hP₂'_l]
      left
      rw [hi0, hi1, hi2, hi3]
      exact ⟨by unfold CyclicBetween; simp [show k₀ < k₂ by omega]; omega,
             by unfold CyclicBetween; simp [show ¬ k₂ < k₀ by omega]; omega⟩
  exact Rendition.IsOrdinary.not_hasCross hR'_rend (hR'_ord hOrd) hcross

end

end MinorDecomp
