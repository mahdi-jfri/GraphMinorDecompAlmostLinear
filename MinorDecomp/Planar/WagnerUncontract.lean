module

public import MinorDecomp.Planar.WagnerGlue
public import MinorDecomp.Plane.EdgeOps
public import MinorDecomp.Plane.CycleSides
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Combinatorial sphere-map uncontraction and vertex deletion to a simple face

This file supplies the two map-surgery theorems needed for Thomassen's contractible-edge
uncontraction step in `MinorDecomp/Bridge/Wagner.lean` (with no `GraphMinor` imports):

1. **`NodeMap.insertEdgeInFace`**: given a valid sphere `NodeMap` `M` and a face `f` of length
   `L ≥ 3` with split index `1 ≤ m < L`, inserts two fresh labeled vertices `x₀` and `y₀` joined
   by an edge inside `f`, connecting `x₀` to `faceStep^[0..m] f` and `y₀` to
   `faceStep^[m..L] f` (preserving validity, `eulerChar = 2`, and all old vertices and edges).
2. **`deleteVertex_to_simpleFace`**: given a `3`-connected simple graph `K : SimpleGraph (Fin N)`
   (`4 ≤ N`) with `EmbedsSphereFin K` and a vertex `z : Fin N`, peels the embedding down to the
   exact edges of `K` via `NodeMap.peelToConnectedSubgraph`, deletes all edges incident to `z` via
   `Map.deleteEdge_of_not_sameFace` and `Map.deleteEdge_of_pendant`, and proves that the resulting
   face `f_z` of `K - z` is a simple cycle (`IsSimpleFace`, length `≥ 3`) containing every neighbor
   of `z` in `K`.
-/

namespace MinorDecomp

/-! ## Helpers -/

private theorem wu_eqvGen_cls_eq {α β : Type*} {r : α → α → Prop} (cls : α → β)
    (hstep : ∀ a b, r a b → cls a = cls b) {a b : α} (h : Relation.EqvGen r a b) :
    cls a = cls b := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  | rel _ _ hr => exact hstep _ _ hr

private theorem wu_lab_of_sameVertex {M : NodeMap} (hM : M.IsValid) {a b : Fin M.F}
    (hsv : M.SameVertex a b) : M.lab a = M.lab b :=
  wu_eqvGen_cls_eq M.lab (fun u _ huv => by
    rcases huv with rfl | rfl
    · exact (hM.2.1 u).1.symm
    · exact (hM.2.1 u).2.symm) (Map.sameVertex_iff_eqvGen.mp hsv)

/-! ## 1. Face-walk tracing through `addLeaf` and `NodeMap.insertEdgeInFace` -/

private theorem addLeaf_faceStep_walk {M : Map} (hM : M.IsClosed) (f : Fin M.F) :
    let M₁ := M.addLeaf f
    let L := M.faceLength f
    M₁.faceLength M.newFlag1 = L + 2 ∧
    (∀ j < L, M₁.faceStep^[j + 1] M.newFlag1 = M.oldFlag (M.faceStep^[j] f)) ∧
    M₁.faceStep^[L + 1] M.newFlag1 = M.newFlag2 ∧
    M₁.faceStep^[L + 2] M.newFlag1 = M.newFlag1 := by
  intro M₁ L
  have hLpos : 0 < L := hM.faceLength_pos f
  have h1 : M₁.faceStep M.newFlag1 = M.oldFlag f := by
    change M₁.t1 (M.extT0 M.newFlag1) = M.oldFlag f
    rw [Map.extT0_new1]
    simp [M₁, Map.addLeaf, Map.newFlag0, Map.oldFlag]
  have hstep : ∀ j, j + 1 < L →
      M₁.faceStep (M.oldFlag (M.faceStep^[j] f)) = M.oldFlag (M.faceStep^[j + 1] f) := by
    intro j hj
    change M₁.t1 (M.extT0 (M.oldFlag (M.faceStep^[j] f))) = M.oldFlag (M.faceStep^[j + 1] f)
    rw [Map.extT0_old]
    have hne1 : M.t0 (M.faceStep^[j] f) ≠ f := fun heq =>
      hM.not_sameFaceOrbit_t0 f ⟨j, hM.t0_injective (by rw [heq, hM.t0_t0])⟩
    have hne2 : M.t0 (M.faceStep^[j] f) ≠ M.t1 f := by
      intro heq
      have hper : M.faceStep^[j + 1] f = f := by
        rw [Function.iterate_succ_apply']; change M.t1 (M.t0 _) = f; rw [heq, hM.t1_t1]
      have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj hLpos).mp hper
      omega
    have ht1 : M₁.t1 (M.oldFlag (M.t0 (M.faceStep^[j] f))) = M.oldFlag (M.t1 (M.t0 (M.faceStep^[j] f))) := by
      simp [M₁, Map.addLeaf, Map.oldFlag, (M.t0 (M.faceStep^[j] f)).2, hne1, hne2]
    rw [ht1, Function.iterate_succ_apply']
    rfl
  have hwalk : ∀ j < L, M₁.faceStep^[j + 1] M.newFlag1 = M.oldFlag (M.faceStep^[j] f) := by
    intro j
    induction j with
    | zero => intro _; simpa using h1
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact hstep j hj
  have hL1 : M₁.faceStep^[L + 1] M.newFlag1 = M.newFlag2 := by
    have hEq : L + 1 = (L - 1 + 1) + 1 := by omega
    rw [hEq, Function.iterate_succ_apply', hwalk (L - 1) (by omega)]
    change M₁.t1 (M.extT0 (M.oldFlag (M.faceStep^[L - 1] f))) = M.newFlag2
    rw [Map.extT0_old]
    have ht0 : M.t0 (M.faceStep^[L - 1] f) = M.t1 f := by
      have hper : M.faceStep^[L - 1 + 1] f = f := by
        rw [show L - 1 + 1 = L by omega]; exact M.faceStep_iterate_faceLength f
      rw [Function.iterate_succ_apply'] at hper
      exact hM.t1_injective (by rw [hM.t1_t1]; exact hper)
    rw [ht0]
    simp [M₁, Map.addLeaf, Map.oldFlag, (M.t1 f).2, hM.t1_ne f, Map.newFlag2]
  have hL2 : M₁.faceStep^[L + 2] M.newFlag1 = M.newFlag1 := by
    rw [show L + 2 = (L + 1) + 1 by omega, Function.iterate_succ_apply', hL1]
    change M₁.t1 (M.extT0 M.newFlag2) = M.newFlag1
    rw [Map.extT0_new2]
    simp [M₁, Map.addLeaf, Map.newFlag3, Map.newFlag1]
  have hM₁ : M₁.IsClosed := Map.addLeaf_isClosed hM f
  have hsf : M₁.SameFace M.newFlag1 (M.oldFlag f) := by
    rw [← h1]; exact M₁.sameFace_faceStep M.newFlag1
  have hfl : M₁.faceLength M.newFlag1 = L + 2 := by
    rw [hM₁.faceLength_eq_of_sameFace hsf.symm, Map.faceLength_addLeaf hM f]
  exact ⟨hfl, hwalk, hL1, hL2⟩

public section

/-- **Planar uncontraction inside a face**: given a valid sphere `NodeMap` `M`, a face `f` of length
`L ≥ 3`, a split index `1 ≤ m < L`, and two fresh distinct labels `x₀, y₀`, produces a valid sphere
`NodeMap` `M'` containing all nodes and adjacencies of `M`, plus nodes `x₀, y₀`, the edge `x₀y₀`,
edges from `x₀` to every labeled corner `faceStep^[k] f` (`k ≤ m`), and edges from `y₀` to every
labeled corner `faceStep^[k] f` (`m ≤ k ≤ L`). -/
theorem NodeMap.insertEdgeInFace {M : NodeMap} (hM : M.IsValid) (hχ : M.eulerChar = 2)
    {f : Fin M.F} (_hL3 : 3 ≤ M.faceLength f)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : m < M.faceLength f)
    {x₀ y₀ : ℕ} (hxy : x₀ ≠ y₀) (hx₀ : ¬ M.IsNode x₀) (hy₀ : ¬ M.IsNode y₀) :
    ∃ M' : NodeMap, M'.IsValid ∧ M'.eulerChar = 2 ∧
      (∀ w, M.IsNode w → M'.IsNode w) ∧ M'.IsNode x₀ ∧ M'.IsNode y₀ ∧
      (∀ u v, (∃ z : Fin M.F, M.lab z = some u ∧ M.lab (M.t0 z) = some v) →
        ∃ z' : Fin M'.F, M'.lab z' = some u ∧ M'.lab (M'.t0 z') = some v) ∧
      (∃ z : Fin M'.F, M'.lab z = some x₀ ∧ M'.lab (M'.t0 z) = some y₀) ∧
      (∀ k ≤ m, ∀ w, M.lab (M.faceStep^[k] f) = some w →
        ∃ z : Fin M'.F, M'.lab z = some x₀ ∧ M'.lab (M'.t0 z) = some w) ∧
      (∀ k, m ≤ k → k ≤ M.faceLength f → ∀ w, M.lab (M.faceStep^[k] f) = some w →
        ∃ z : Fin M'.F, M'.lab z = some y₀ ∧ M'.lab (M'.t0 z) = some w) := by
  let L := M.faceLength f
  -- Step 1: attach `x₀` as a leaf at `f`.
  let M₁ := M.wagnerAddLeaf f x₀
  have hM₁ : M₁.IsValid := M.wagnerAddLeaf_isValid hM f hx₀
  have hχ₁ : M₁.eulerChar = 2 := (M.wagnerAddLeaf_eulerChar hM f x₀).trans hχ
  obtain ⟨hfl₁, hwalk₁, hL1₁, _⟩ := addLeaf_faceStep_walk hM.1 f
  let a₁ : Fin M₁.F := M.toMap.newFlag1
  let b₁ : Fin M₁.F := M.toMap.oldFlag (M.faceStep^[m] f)
  have ha₁_lab : M₁.lab a₁ = some x₀ := by simp [M₁, a₁, Map.newFlag1]
  have hb₁_eq : M₁.faceStep^[m + 1] a₁ = b₁ := hwalk₁ m hmL
  have hab₁_orb : M₁.SameFaceOrbit a₁ b₁ := ⟨m + 1, hb₁_eq⟩
  have hab₁_ne : a₁ ≠ b₁ := fun h => M.toMap.oldFlag_ne_newFlag1 _ h.symm
  -- Step 2: add chord `a₁ → b₁` splitting face `f` into `fX` (left) and `fY` (right).
  let M₂ := M₁.addEdge a₁ b₁
  have hM₂ : M₂.IsValid := M₁.addEdge_isValid hM₁ hab₁_orb hab₁_ne
  have hχ₂ : M₂.eulerChar = 2 := (M₁.addEdge_eulerChar hM₁ hab₁_orb hab₁_ne).trans hχ₁
  obtain ⟨hprefL, hLm1, _, hprefR, hRL, hRL1⟩ :=
    Map.addEdge_faceStep_prefix hM₁.1 hab₁_orb hab₁_ne (k := m + 1) (by rw [hfl₁]; omega) hb₁_eq
  obtain ⟨_, hflR⟩ := Map.faceLength_addEdge hM₁.1 hab₁_orb hab₁_ne (k := m + 1) (by rw [hfl₁]; omega) hb₁_eq
  obtain ⟨hneq_lr, hsf_b2⟩ := Map.addEdge_not_sameFace_left_right hM₁.1 hab₁_orb hab₁_ne
  let fX : Fin M₂.F := M₁.toMap.oldFlag a₁
  let fY : Fin M₂.F := M₁.toMap.newFlag2
  have hfX_lab : M₂.lab fX = some x₀ := by simp [M₂, fX, Map.oldFlag, a₁.2, ha₁_lab]
  have hfY_lab : M₂.lab fY = some x₀ := by simp [M₂, fY, Map.newFlag2, ha₁_lab]
  have hnot_sf_XY : ¬ M₂.SameFace fX fY := fun h => hneq_lr (h.trans hsf_b2.symm)
  have hfl_fY : M₂.faceLength fY = L - m + 2 := by
    have := hM₂.1.faceLength_eq_of_sameFace hsf_b2
    rw [this, hflR, hfl₁]; omega
  have hstep_fY : M₂.faceStep fY = M₁.toMap.oldFlag b₁ := by
    have h1 : M₂.faceStep^[M₁.faceLength a₁ - (m + 1) + 1] (M₁.toMap.oldFlag b₁) = M₁.toMap.oldFlag b₁ := hRL1
    rw [Function.iterate_succ_apply', hRL] at h1
    exact h1
  -- Step 3: fan `x₀` across `fX`, leaving `fY` untouched.
  obtain ⟨M₃, ι₃, hM₃, hχ₃, hnodes₃, hlab₃, ht0₃, huntouch₃, hfan₃⟩ := M₂.fanFromCorner hM₂ fX
  obtain ⟨hiter_Y₃, hfl_Y₃⟩ := huntouch₃ fY hnot_sf_XY
  -- Step 4: attach `y₀` at `ι₃ fY` (at `x₀`) inside `fY`, creating edge `x₀y₀`, and fan `y₀` across `fY`.
  have hy₀_not₃ : ¬ M₃.IsNode y₀ := by
    rw [hnodes₃, NodeMap.addEdge_isNode_iff, NodeMap.wagnerAddLeaf_isNode_iff]
    rintro (h | h)
    · exact hy₀ h
    · exact hxy h.symm
  let M₄ := M₃.wagnerAddLeaf (ι₃ fY) y₀
  have hM₄ : M₄.IsValid := M₃.wagnerAddLeaf_isValid hM₃ (ι₃ fY) hy₀_not₃
  have hχ₄ : M₄.eulerChar = 2 := (M₃.wagnerAddLeaf_eulerChar hM₃ (ι₃ fY) y₀).trans (hχ₃.trans hχ₂)
  obtain ⟨_, hwalk₄, _, _⟩ := addLeaf_faceStep_walk hM₃.1 (ι₃ fY)
  obtain ⟨M₅, ι₅, hM₅, hχ₅, hnodes₅, hlab₅, ht0₅, _, hfan₅⟩ := M₄.fanFromCorner hM₄ M₃.toMap.newFlag1
  -- Helper: lift any edge of `M₃` to `M₅`.
  have hlift₃₅ : ∀ z : Fin M₃.F, ∀ u v : ℕ, M₃.lab z = some u → M₃.lab (M₃.t0 z) = some v →
      ∃ z' : Fin M₅.F, M₅.lab z' = some u ∧ M₅.lab (M₅.t0 z') = some v := by
    intro z u v h1 h2
    refine ⟨ι₅ (M₃.toMap.oldFlag z), ?_, ?_⟩
    · rw [hlab₅]; simp [M₄, Map.oldFlag, z.2, h1]
    · rw [ht0₅, hlab₅]
      change M₄.lab (M₃.toMap.extT0 (M₃.toMap.oldFlag z)) = some v
      rw [Map.extT0_old]; simp [M₄, Map.oldFlag, (M₃.t0 z).2, h2]
  have hlift₂₅ : ∀ z : Fin M₂.F, ∀ u v : ℕ, M₂.lab z = some u → M₂.lab (M₂.t0 z) = some v →
      ∃ z' : Fin M₅.F, M₅.lab z' = some u ∧ M₅.lab (M₅.t0 z') = some v := by
    intro z u v h1 h2
    exact hlift₃₅ (ι₃ z) u v ((hlab₃ z).trans h1) (by rw [ht0₃, hlab₃, h2])
  have hlift₀₅ : ∀ z : Fin M.F, ∀ u v : ℕ, M.lab z = some u → M.lab (M.t0 z) = some v →
      ∃ z' : Fin M₅.F, M₅.lab z' = some u ∧ M₅.lab (M₅.t0 z') = some v := by
    intro z u v h1 h2
    have hltz : z.1 < M₁.F := by dsimp [M₁, NodeMap.wagnerAddLeaf, Map.addLeaf]; omega
    refine hlift₂₅ (M₁.toMap.oldFlag (M.toMap.oldFlag z)) u v
      (by simp [M₂, M₁, Map.oldFlag, hltz, z.2, h1]) ?_
    change M₂.lab (M₁.toMap.extT0 (M₁.toMap.oldFlag (M.toMap.oldFlag z))) = some v
    rw [Map.extT0_old]
    have hstep_m2 : M₂.lab (M₁.toMap.oldFlag (M₁.t0 (M.toMap.oldFlag z))) =
        M₁.lab (M₁.t0 (M.toMap.oldFlag z)) := by
      dsimp only [M₂, NodeMap.addEdge]
      simp [Map.oldFlag]
    rw [hstep_m2]
    change M₁.lab (M.toMap.extT0 (M.toMap.oldFlag z)) = some v
    rw [Map.extT0_old]; simp [M₁, Map.oldFlag, (M.t0 z).2, h2]
  -- Check `M₅` properties!
  refine ⟨M₅, hM₅, hχ₅.trans hχ₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hnodes₅, NodeMap.wagnerAddLeaf_isNode_iff, hnodes₃, NodeMap.addEdge_isNode_iff,
        NodeMap.wagnerAddLeaf_isNode_iff]
    exact Or.inl (Or.inl hw)
  · rw [hnodes₅, NodeMap.wagnerAddLeaf_isNode_iff, hnodes₃, NodeMap.addEdge_isNode_iff,
        NodeMap.wagnerAddLeaf_isNode_iff]
    exact Or.inl (Or.inr rfl)
  · rw [hnodes₅, NodeMap.wagnerAddLeaf_isNode_iff]
    exact Or.inr rfl
  · rintro u v ⟨z, h1, h2⟩; exact hlift₀₅ z u v h1 h2
  · -- Edge `x₀y₀` comes from `M₃.toMap.newFlag0` in `M₄` (whose endpoints are `ι₃ fY` = `x₀` and `y₀`).
    refine ⟨ι₅ M₃.toMap.newFlag0, ?_, ?_⟩
    · rw [hlab₅]; simp [M₄, Map.newFlag0, hlab₃, hfY_lab]
    · rw [ht0₅, hlab₅]
      change M₄.lab (M₃.toMap.extT0 M₃.toMap.newFlag0) = some y₀
      rw [Map.extT0_new0]; simp [M₄, Map.newFlag1]
  · -- Edges from `x₀` to `faceStep^[k] f` for `k ≤ m`:
    intro k hk w hw
    have hw_ne_x : w ≠ x₀ := fun h => hx₀ ⟨M.faceStep^[k] f, h ▸ hw⟩
    obtain ⟨z, hz⟩ := hfan₃ (k + 1)
    have hlab_step : M₂.lab (M₂.faceStep^[k + 1] fX) = some w := by
      by_cases hkm : k = m
      · subst hkm
        rw [hLm1]; simp [M₂, Map.newFlag1, M₁, b₁, Map.oldFlag, (M.faceStep^[k] f).2, hw]
      · rw [hprefL (k + 1) (by omega), hwalk₁ k (by omega)]
        have hlt_fk : (M.faceStep^[k] f).1 < M₁.F := by
          dsimp [M₁, NodeMap.wagnerAddLeaf, Map.addLeaf]; omega
        simp [M₂, M₁, Map.oldFlag, hlt_fk, (M.faceStep^[k] f).2, hw]
    rw [hfX_lab, hlab_step] at hz
    rcases hz with ⟨h1, h2⟩ | heq
    · exact hlift₃₅ z x₀ w h1 h2
    · exact absurd (Option.some.inj heq) hw_ne_x
  · -- Edges from `y₀` to `faceStep^[k] f` for `m ≤ k ≤ L`:
    intro k hmk hkL w hw
    have hw_ne_y : w ≠ y₀ := fun h => hy₀ ⟨M.faceStep^[k] f, h ▸ hw⟩
    let j := k - m + 1
    have hj_lt : j < M₃.faceLength (ι₃ fY) := by rw [hfl_Y₃, hfl_fY]; omega
    obtain ⟨z, hz⟩ := hfan₅ (j + 1)
    have hlab_y : M₄.lab M₃.toMap.newFlag1 = some y₀ := by simp [M₄, Map.newFlag1]
    have hstep_M₂ : M₂.lab (M₂.faceStep^[j] fY) = some w := by
      rw [show j = (k - m) + 1 by omega, Function.iterate_succ_apply, hstep_fY]
      by_cases hk_eq : k = L
      · rw [hk_eq]
        have h1 : L - m ≤ M₁.faceLength a₁ - (m + 1) - 1 := by rw [hfl₁]; omega
        rw [hprefR (L - m) h1, show m + 1 + (L - m) = L + 1 by omega, hL1₁]
        have hf_eq : M.faceStep^[L] f = f := M.faceStep_iterate_faceLength f
        rw [hk_eq, hf_eq] at hw
        simp [M₂, M₁, Map.oldFlag, Map.newFlag2, hw]
      · have h1 : k - m ≤ M₁.faceLength a₁ - (m + 1) - 1 := by rw [hfl₁]; omega
        rw [hprefR (k - m) h1, show m + 1 + (k - m) = k + 1 by omega, hwalk₁ k (by omega)]
        have hlt_fk : (M.faceStep^[k] f).1 < M₁.F := by
          dsimp [M₁, NodeMap.wagnerAddLeaf, Map.addLeaf]; omega
        simp [M₂, M₁, Map.oldFlag, hlt_fk, (M.faceStep^[k] f).2, hw]
    have hlab_step : M₄.lab (M₄.faceStep^[j + 1] M₃.toMap.newFlag1) = some w := by
      rw [hwalk₄ j hj_lt]
      simp only [M₄, Map.oldFlag, (M₃.faceStep^[j] (ι₃ fY)).2, ↓reduceDIte]
      rw [hiter_Y₃ j, hlab₃, hstep_M₂]
    rw [hlab_y, hlab_step] at hz
    rcases hz with ⟨h1, h2⟩ | heq
    · exact ⟨z, h1, h2⟩
    · exact absurd (Option.some.inj heq) hw_ne_y

end

/-! ## 2. Clean sphere maps and vertex deletion to a simple face -/

/-- A `NodeMap` `M` cleanly realizes a simple graph `K : SimpleGraph (Fin N)` on a subset
`S : Finset (Fin N)` of vertices (with `E_sub` edges) when every flag has a label in `S`,
every edge of `M` is a non-loop edge of `K`, there are no parallel edges, and `M` is a valid
sphere map. -/
private structure CleanSubMap {N : ℕ} (K : SimpleGraph (Fin N)) (M : NodeMap) : Prop where
  valid : M.IsValid
  euler : M.eulerChar = 2
  all_lab : ∀ z : Fin M.F, ∃ u : Fin N, M.lab z = some u.1
  edge_adj : ∀ z : Fin M.F, ∀ u v : Fin N,
    M.lab z = some u.1 → M.lab (M.t0 z) = some v.1 → K.Adj u v
  no_par : ∀ a b : Fin M.F,
    (M.lab a = M.lab b ∧ M.lab (M.t0 a) = M.lab (M.t0 b)) ∨
    (M.lab a = M.lab (M.t0 b) ∧ M.lab (M.t0 a) = M.lab b) → M.SameEdge a b

private theorem cleanSubMap_no_loop {N : ℕ} {K : SimpleGraph (Fin N)} {M : NodeMap}
    (hC : CleanSubMap K M) (z : Fin M.F) : ¬ M.SameVertex z (M.t0 z) := by
  intro hsv
  obtain ⟨u, hu⟩ := hC.all_lab z
  obtain ⟨v, hv⟩ := hC.all_lab (M.t0 z)
  have hEq := wu_lab_of_sameVertex hC.valid hsv
  rw [hu, hv] at hEq
  exact (hC.edge_adj z u v hu hv).ne (Fin.ext (Option.some.inj hEq))

/-- From `EmbedsSphereFin K` for a connected graph `K` on `N ≥ 2` vertices, peel via
`NodeMap.peelToConnectedSubgraph` to a `CleanSubMap K M'` realizing every edge of `K`. -/
private theorem exists_cleanSubMap {N : ℕ} (hN : 2 ≤ N) {K : SimpleGraph (Fin N)}
    (hconn : K.Connected) (hemb : EmbedsSphereFin K) :
    ∃ M' : NodeMap, CleanSubMap K M' ∧
      (∀ u v : Fin N, K.Adj u v → ∃ z : Fin M'.F, M'.lab z = some u.1 ∧ M'.lab (M'.t0 z) = some v.1) := by
  classical
  obtain ⟨M, hM, hχ, _, hadj⟩ := hemb
  -- Pick one flag `ψ e` per unordered edge `e ∈ K.edgeSet`.
  have hpick : ∀ e : K.edgeSet, ∃ z : Fin M.F,
      ∃ u v : Fin N, e.1 = s(u, v) ∧ K.Adj u v ∧ M.lab z = some u.1 ∧ M.lab (M.t0 z) = some v.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : K.Adj u v := he
      obtain ⟨z, h1, h2⟩ := hadj u v huv
      exact ⟨z, u, v, rfl, huv, h1, h2⟩
  let ψ (e : K.edgeSet) : Fin M.F := (hpick e).choose
  have hψ_spec : ∀ e : K.edgeSet,
      ∃ u v : Fin N, e.1 = s(u, v) ∧ K.Adj u v ∧ M.lab (ψ e) = some u.1 ∧ M.lab (M.t0 (ψ e)) = some v.1 :=
    fun e => (hpick e).choose_spec
  let keep (z : Fin M.F) : Prop := ∃ e : K.edgeSet, M.SameEdge (ψ e) z
  have hkeep_se : ∀ a b, M.SameEdge a b → (keep a ↔ keep b) := fun a b hab =>
    ⟨fun ⟨e, he⟩ => ⟨e, he.trans hab⟩, fun ⟨e, he⟩ => ⟨e, he.trans hab.symm⟩⟩
  -- `K` has at least one edge since `2 ≤ N` and `K` is connected.
  have hkeep_ne : ∃ z, keep z := by
    obtain ⟨w⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
    cases w with
    | cons hadj0 _ =>
      exact ⟨ψ ⟨s(_, _), hadj0⟩, ⟨s(_, _), hadj0⟩, M.sameEdge_refl _⟩
  have hsameEdge_four : ∀ {x z : Fin M.F}, M.SameEdge x z →
      z = x ∨ z = M.t0 x ∨ z = M.t2 x ∨ z = M.t0 (M.t2 x) := fun h => (M.sameEdge_iff hM.1).mp h
  -- Every kept flag has endpoints `{u, v}` for its `K`-edge `e`.
  have hkeep_ends : ∀ {z : Fin M.F} {e : K.edgeSet}, M.SameEdge (ψ e) z →
      ∃ u v : Fin N, e.1 = s(u, v) ∧ K.Adj u v ∧ M.lab z = some u.1 ∧ M.lab (M.t0 z) = some v.1 := by
    intro z e hse
    obtain ⟨u, v, he, huv, h1, h2⟩ := hψ_spec e
    rcases hsameEdge_four hse with rfl | rfl | rfl | rfl
    · exact ⟨u, v, he, huv, h1, h2⟩
    · exact ⟨v, u, he.trans Sym2.eq_swap, huv.symm, h2, by rw [hM.1.t0_t0]; exact h1⟩
    · exact ⟨u, v, he, huv, (hM.2.1 _).2.trans h1,
        by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact h2⟩
    · exact ⟨v, u, he.trans Sym2.eq_swap, huv.symm,
        by rw [hM.1.t0_t2, (hM.2.1 _).2]; exact h2,
        by rw [hM.1.t0_t0, (hM.2.1 _).2]; exact h1⟩
  have hkeep_conn : ∀ a b : Fin M.F, keep a → keep b →
      ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep a) (Quot.mk M.vStep b),
        ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
          ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
           (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
    intro a b ⟨ea, hea⟩ ⟨eb, heb⟩
    obtain ⟨ua, _, _, _, hua, _⟩ := hkeep_ends hea
    obtain ⟨ub, _, _, _, hub, _⟩ := hkeep_ends heb
    obtain ⟨p⟩ := hconn.preconnected ua ub
    have hmap : ∀ {x y : Fin N} (q : K.Walk x y) (fx fy : Fin M.F),
        M.lab fx = some x.1 → M.lab fy = some y.1 →
        ∃ w : M.toMap.graph.Walk (Quot.mk M.vStep fx) (Quot.mk M.vStep fy),
          ∀ u v, s(u, v) ∈ w.edges → ∃ z : Fin M.F, keep z ∧
            ((Quot.mk M.vStep z = u ∧ Quot.mk M.vStep (M.t0 z) = v) ∨
             (Quot.mk M.vStep z = v ∧ Quot.mk M.vStep (M.t0 z) = u)) := by
      intro x y q
      induction q with
      | nil =>
        intro fx fy hfx hfy
        have heq : Quot.mk M.vStep fx = Quot.mk M.vStep fy := hM.2.2 fx fy _ hfx hfy
        generalize Quot.mk M.vStep fy = q at heq ⊢
        subst heq
        exact ⟨.nil, fun _ _ h => (List.not_mem_nil h).elim⟩
      | @cons x y c hxy rest ih =>
        intro fx fc hfx hfc
        let e : K.edgeSet := ⟨s(x, y), hxy⟩
        obtain ⟨u, v, he, _, hu, hv⟩ := hψ_spec e
        have hstep_ex : ∃ z : Fin M.F, keep z ∧ M.lab z = some x.1 ∧ M.lab (M.t0 z) = some y.1 := by
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ψ e, ⟨e, M.sameEdge_refl _⟩, hu, hv⟩
          · exact ⟨M.t0 (ψ e), ⟨e, M.sameEdge_t0 _⟩, hv, by rw [hM.1.t0_t0]; exact hu⟩
        obtain ⟨z, hz_keep, hzx, hzy⟩ := hstep_ex
        obtain ⟨w_rest, hw_rest⟩ := ih (M.t0 z) fc hzy hfc
        have hne_q : Quot.mk M.vStep fx ≠ Quot.mk M.vStep (M.t0 z) := fun h => by
          have hl := wu_lab_of_sameVertex hM h
          rw [hfx, hzy] at hl
          exact hxy.ne (Fin.ext (Option.some.inj hl))
        have hadj_q : M.toMap.graph.Adj (Quot.mk M.vStep fx) (Quot.mk M.vStep (M.t0 z)) :=
          ⟨hne_q, z, Or.inl ⟨hM.2.2 z fx _ hzx hfx, rfl⟩⟩
        refine ⟨SimpleGraph.Walk.cons hadj_q w_rest, fun p₁ p₂ hp => ?_⟩
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hp
        rcases hp with heq | hmem
        · refine ⟨z, hz_keep, ?_⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hM.2.2 z fx _ hzx hfx, rfl⟩
          · exact Or.inr ⟨hM.2.2 z fx _ hzx hfx, rfl⟩
        · exact hw_rest p₁ p₂ hmem
    exact hmap p a b hua hub
  obtain ⟨M', e, hM', hχ', hlab', ht0', _, _, hse', _⟩ :=
    M.peelToConnectedSubgraph hM hχ hkeep_se hkeep_ne hkeep_conn
  have hlab_z : ∀ z : Fin M'.F, M'.lab z = M.lab (e.symm z).1 := fun z => by
    conv_lhs => rw [← e.apply_symm_apply z]
    exact hlab' (e.symm z)
  have hlab_t0 : ∀ z : Fin M'.F, M'.lab (M'.t0 z) = M.lab (M.t0 (e.symm z).1) := fun z => by
    have ht := ht0' (e.symm z)
    rw [e.apply_symm_apply] at ht
    rw [hlab_z (M'.t0 z), ht]
  refine ⟨M', ⟨hM', hχ', ?_, ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨ed, hed⟩ := (e.symm z).2
    obtain ⟨u, _, _, _, hu, _⟩ := hkeep_ends hed
    exact ⟨u, (hlab_z z).trans hu⟩
  · intro z u v hu hv
    obtain ⟨ed, hed⟩ := (e.symm z).2
    obtain ⟨u', v', _, huv', hu', hv'⟩ := hkeep_ends hed
    rw [hlab_z z, hu'] at hu; rw [hlab_t0 z, hv'] at hv
    have h1 : u' = u := Fin.ext (Option.some.inj hu)
    have h2 : v' = v := Fin.ext (Option.some.inj hv)
    exact h1 ▸ h2 ▸ huv'
  · intro a b hpar
    obtain ⟨ea, hea⟩ := (e.symm a).2
    obtain ⟨eb, heb⟩ := (e.symm b).2
    obtain ⟨ua, va, hea_eq, _, hua, hva⟩ := hkeep_ends hea
    obtain ⟨ub, vb, heb_eq, _, hub, hvb⟩ := hkeep_ends heb
    have ha1 : M'.lab a = some ua.1 := (hlab_z a).trans hua
    have ha2 : M'.lab (M'.t0 a) = some va.1 := (hlab_t0 a).trans hva
    have hb1 : M'.lab b = some ub.1 := (hlab_z b).trans hub
    have hb2 : M'.lab (M'.t0 b) = some vb.1 := (hlab_t0 b).trans hvb
    have hsym : ea = eb := Subtype.ext (by
      rw [hea_eq, heb_eq, Sym2.eq_iff]
      rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ha1, hb1] at h1; rw [ha2, hb2] at h2
        exact Or.inl ⟨Fin.ext (Option.some.inj h1), Fin.ext (Option.some.inj h2)⟩
      · rw [ha1, hb2] at h1; rw [ha2, hb1] at h2
        exact Or.inr ⟨Fin.ext (Option.some.inj h1), Fin.ext (Option.some.inj h2)⟩)
    subst hsym
    have ha_eq : a = e (e.symm a) := (e.apply_symm_apply a).symm
    have hb_eq : b = e (e.symm b) := (e.apply_symm_apply b).symm
    rw [ha_eq, hb_eq, hse']
    exact hea.symm.trans heb
  · intro u v huv
    let ed : K.edgeSet := ⟨s(u, v), huv⟩
    obtain ⟨u', v', hed, _, hu', hv'⟩ := hψ_spec ed
    rcases Sym2.eq_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨e ⟨ψ ed, ed, M.sameEdge_refl _⟩, (hlab' _).trans hu', ?_⟩
      rw [hlab_t0]; simp only [Equiv.symm_apply_apply]; exact hv'
    · refine ⟨e ⟨M.t0 (ψ ed), ed, M.sameEdge_t0 _⟩, (hlab' _).trans hv', ?_⟩
      rw [hlab_t0]; simp only [Equiv.symm_apply_apply, hM.1.t0_t0]; exact hu'

/-- Delete a single edge `x` from a `CleanSubMap K M` (either non-sameFace or pendant) to get a
new `CleanSubMap K M'`, returning the `deleteEdgeEquiv` and face characterization. -/
private theorem cleanSubMap_delete_not_sameFace {N : ℕ} {K : SimpleGraph (Fin N)} {M : NodeMap}
    (hC : CleanSubMap K M) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hnf : ¬ M.SameFace x (M.t2 x)) :
    let e := M.toMap.deleteEdgeEquiv x
    let M' : NodeMap := ⟨M.toMap.deleteEdge x, fun z => M.lab (e z).1⟩
    CleanSubMap K M' ∧
    (∀ a b : Fin M'.F, M'.SameFace a b ↔
      M.SameFace (e a).1 (e b).1 ∨
      (M.SameFace x (e a).1 ∧ M.SameFace (M.t2 x) (e b).1) ∨
      (M.SameFace (M.t2 x) (e a).1 ∧ M.SameFace x (e b).1)) ∧
    Nat.card (Quot M'.eStep) + 1 = Nat.card (Quot M.eStep) := by
  intro e M'
  obtain ⟨hM'_cl, _, hsf, _, hχ', _⟩ := Map.deleteEdge_of_not_sameFace hC.valid.1 x hE2 hnf
  have hE' := Map.card_eStep_deleteEdge hC.valid.1 x hE2
  have hM'_valid : M'.IsValid := by
    refine ⟨hM'_cl, ?_, ?_⟩
    · intro z
      have h1 := (Map.deleteEdge_sameVertex_iff hC.valid.1 x z (M'.t1 z)).mp (M'.sameVertex_t1 z)
      have h2 := (Map.deleteEdge_sameVertex_iff hC.valid.1 x z (M'.t2 z)).mp (M'.sameVertex_t2 z)
      exact ⟨(wu_lab_of_sameVertex hC.valid h1).symm, (wu_lab_of_sameVertex hC.valid h2).symm⟩
    · intro a b v ha hb
      exact (Map.deleteEdge_sameVertex_iff hC.valid.1 x a b).mpr (hC.valid.2.2 _ _ v ha hb)
  have ht0_lab : ∀ z : Fin M'.F, M'.lab (M'.t0 z) = M.lab (M.t0 (e z).1) := fun z => by
    change M.lab (e (M'.t0 z)).1 = M.lab (M.t0 (e z).1)
    rw [Map.deleteEdgeEquiv_t0]
  refine ⟨⟨hM'_valid, hχ'.trans hC.euler, fun z => hC.all_lab (e z).1,
    fun z u v hu hv => hC.edge_adj (e z).1 u v hu (by rwa [← ht0_lab z]),
    fun a b hpar => ?_⟩, hsf, by change Nat.card (Quot (M.toMap.deleteEdge x).eStep) + 1 = _; omega⟩
  rw [Map.deleteEdge_sameEdge_iff hC.valid.1 x a b]
  rw [ht0_lab a, ht0_lab b] at hpar
  exact hC.no_par (e a).1 (e b).1 hpar

private theorem cleanSubMap_delete_pendant {N : ℕ} {K : SimpleGraph (Fin N)} {M : NodeMap}
    (hC : CleanSubMap K M) (x : Fin M.F)
    (hE2 : 2 ≤ Nat.card (Quot M.eStep)) (hpend : M.t1 x = M.t2 x) :
    let e := M.toMap.deleteEdgeEquiv x
    let M' : NodeMap := ⟨M.toMap.deleteEdge x, fun z => M.lab (e z).1⟩
    CleanSubMap K M' ∧
    (∀ a b : Fin M'.F, M'.SameFace a b ↔ M.SameFace (e a).1 (e b).1) := by
  intro e M'
  obtain ⟨hM'_cl, _, hsf, _, hχ', _⟩ := Map.deleteEdge_of_pendant hC.valid.1 x hE2 (Or.inl hpend)
  have hM'_valid : M'.IsValid := by
    refine ⟨hM'_cl, ?_, ?_⟩
    · intro z
      have h1 := (Map.deleteEdge_sameVertex_iff hC.valid.1 x z (M'.t1 z)).mp (M'.sameVertex_t1 z)
      have h2 := (Map.deleteEdge_sameVertex_iff hC.valid.1 x z (M'.t2 z)).mp (M'.sameVertex_t2 z)
      exact ⟨(wu_lab_of_sameVertex hC.valid h1).symm, (wu_lab_of_sameVertex hC.valid h2).symm⟩
    · intro a b v ha hb
      exact (Map.deleteEdge_sameVertex_iff hC.valid.1 x a b).mpr (hC.valid.2.2 _ _ v ha hb)
  have ht0_lab : ∀ z : Fin M'.F, M'.lab (M'.t0 z) = M.lab (M.t0 (e z).1) := fun z => by
    change M.lab (e (M'.t0 z)).1 = M.lab (M.t0 (e z).1)
    rw [Map.deleteEdgeEquiv_t0]
  refine ⟨⟨hM'_valid, hχ'.trans hC.euler, fun z => hC.all_lab (e z).1,
    fun z u v hu hv => hC.edge_adj (e z).1 u v hu (by rwa [← ht0_lab z]),
    fun a b hpar => ?_⟩, hsf⟩
  rw [Map.deleteEdge_sameEdge_iff hC.valid.1 x a b]
  rw [ht0_lab a, ht0_lab b] at hpar
  exact hC.no_par (e a).1 (e b).1 hpar

/-- Every face of a `CleanSubMap K M` whose vertex set is `Fin N \ {z}` with `K - {z}`
`2`-connected (on `≥ 3` vertices) is a simple face of length `≥ 3`. -/
private theorem simpleFace_of_two_conn {N : ℕ} (hN : 4 ≤ N) {K : SimpleGraph (Fin N)}
    (h3 : ∀ S : Finset (Fin N), S.card ≤ 2 → (K.induce {x : Fin N | x ∉ S}).Connected)
    (z : Fin N) {M : NodeMap} (hC : CleanSubMap K M)
    (hnoz : ¬ M.IsNode z.1)
    (hoff_edges : ∀ u v : Fin N, u ≠ z → v ≠ z → K.Adj u v →
      ∃ q : Fin M.F, M.lab q = some u.1 ∧ M.lab (M.t0 q) = some v.1)
    (f : Fin M.F) :
    M.toMap.IsSimpleFace f ∧ 3 ≤ M.faceLength f := by
  have h2conn : ∀ u : Fin N, u ≠ z → (K.induce {x : Fin N | x ≠ z ∧ x ≠ u}).Connected := by
    intro u huz
    have hc := h3 {z, u} (by exact Finset.card_le_two)
    have hset : {x : Fin N | x ∉ ({z, u} : Finset (Fin N))} = {x : Fin N | x ≠ z ∧ x ≠ u} := by
      ext x; simp
    exact hset ▸ hc
  -- Every vertex `u ≠ z` has at least two distinct neighbors in `K - z` (since `|V(K - z)| ≥ 3` and `K - z` is `2`-connected).
  have hdeg2 : ∀ u : Fin N, u ≠ z → ∃ v₁ v₂ : Fin N,
      v₁ ≠ z ∧ v₂ ≠ z ∧ v₁ ≠ v₂ ∧ K.Adj u v₁ ∧ K.Adj u v₂ := by
    intro u huz
    have hcard : 2 ≤ (Finset.univ.erase z |>.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase z |>.erase u).card)
    have hv₀_ne : v₀ ≠ z ∧ v₀ ≠ u := by
      have h1 := Finset.mem_erase.mp hv₀
      have h2 := Finset.mem_erase.mp h1.2
      exact ⟨h2.1, h1.1⟩
    -- Find a first neighbor `v₁ ≠ z` of `u` via a walk from `u` to `v₀` in `K - z`.
    have hKz := h3 {z} (by simp)
    have hu_in : u ∈ {x : Fin N | x ∉ ({z} : Finset (Fin N))} := by simp [huz]
    have hv₀_in : v₀ ∈ {x : Fin N | x ∉ ({z} : Finset (Fin N))} := by simp [hv₀_ne.1]
    obtain ⟨w₁⟩ := hKz.preconnected ⟨u, hu_in⟩ ⟨v₀, hv₀_in⟩
    have hv₁_ex : ∃ v₁ : Fin N, v₁ ≠ z ∧ K.Adj u v₁ := by
      cases w₁ with
      | nil => exact absurd rfl hv₀_ne.2.symm
      | @cons _ b _ hab _ => exact ⟨b.1, by simpa using b.2, hab⟩
    obtain ⟨v₁, hv₁z, huv₁⟩ := hv₁_ex
    -- Now pick a vertex `w₀ ≠ z, u, v₁` and walk from `u` to `w₀` in `K - {z, v₁}`!
    have hcard3 : 0 < ((Finset.univ.erase z |>.erase u).erase v₁).card := by
      have hsub := Finset.card_erase_le (a := v₁) (s := (Finset.univ.erase z).erase u)
      have h1 : (Finset.univ.erase z |>.erase u).card = N - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]; omega
      have h2 : v₁ ∈ (Finset.univ.erase z).erase u :=
        Finset.mem_erase.mpr ⟨huv₁.ne.symm, Finset.mem_erase.mpr ⟨hv₁z, Finset.mem_univ _⟩⟩
      rw [Finset.card_erase_of_mem h2, h1]; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hcard3
    have hw₀_ne : w₀ ≠ v₁ ∧ w₀ ≠ u ∧ w₀ ≠ z := by
      have h1 := Finset.mem_erase.mp hw₀
      have h2 := Finset.mem_erase.mp h1.2
      have h3' := Finset.mem_erase.mp h2.2
      exact ⟨h1.1, h2.1, h3'.1⟩
    obtain ⟨w₂⟩ := (h2conn v₁ hv₁z).preconnected ⟨u, ⟨huz, huv₁.ne⟩⟩ ⟨w₀, ⟨hw₀_ne.2.2, hw₀_ne.1⟩⟩
    have hv₂_ex : ∃ v₂ : Fin N, v₂ ≠ z ∧ v₂ ≠ v₁ ∧ K.Adj u v₂ := by
      cases w₂ with
      | nil => exact absurd rfl hw₀_ne.2.1.symm
      | @cons _ b _ hab _ => exact ⟨b.1, b.2.1, b.2.2, hab⟩
    obtain ⟨v₂, hv₂z, hv₂₁, huv₂⟩ := hv₂_ex
    exact ⟨v₁, v₂, hv₁z, hv₂z, hv₂₁.symm, huv₁, huv₂⟩
  -- 1. No bridge edge in `M`: deleting any edge `q` leaves `M` connected (since `K - z` is `2`-connected on `≥ 3` vertices).
  have hno_bridge : ∀ q : Fin M.F, ¬ M.SameFace q (M.t2 q) := by
    intro q hsf
    have hbr : M.toMap.IsBridge q := (Map.isBridge_iff_sameFace_t2 hC.valid.1 hC.euler q).mpr hsf
    apply hbr
    obtain ⟨u, hu⟩ := hC.all_lab q
    obtain ⟨v, hv⟩ := hC.all_lab (M.t0 q)
    have huv : K.Adj u v := hC.edge_adj q u v hu hv
    have huz : u ≠ z := fun h => hnoz ⟨q, h ▸ hu⟩
    have hvz : v ≠ z := fun h => hnoz ⟨M.t0 q, h ▸ hv⟩
    -- Pick a second neighbor `u₂ ≠ v` of `u` in `K - z`, and walk from `u₂` to `v` in `K - {z, u}`!
    obtain ⟨a₁, a₂, ha₁z, ha₂z, ha12, hua₁, hua₂⟩ := hdeg2 u huz
    have hu₂_ex : ∃ u₂ : Fin N, u₂ ≠ z ∧ u₂ ≠ v ∧ K.Adj u u₂ := by
      by_cases h : a₁ = v
      · exact ⟨a₂, ha₂z, fun h' => ha12 (h.trans h'.symm), hua₂⟩
      · exact ⟨a₁, ha₁z, h, hua₁⟩
    obtain ⟨u₂, hu₂z, hu₂v, huu₂⟩ := hu₂_ex
    obtain ⟨w⟩ := (h2conn u huz).preconnected ⟨u₂, ⟨hu₂z, huu₂.ne.symm⟩⟩ ⟨v, ⟨hvz, huv.ne.symm⟩⟩
    -- Lift `(u → u₂)` plus walk `w` (`u₂ ~> v` avoiding `z` and `u`) to `stepAvoidEdge q`!
    have hne_q_of_ne : ∀ r : Fin M.F, ∀ a b : Fin N,
        M.lab r = some a.1 → M.lab (M.t0 r) = some b.1 → s(a, b) ≠ s(u, v) → ¬ M.SameEdge q r := by
      intro r a b ha hb hsne hse
      apply hsne
      rcases (M.sameEdge_iff hC.valid.1).mp hse with rfl | rfl | rfl | rfl
      · rw [hu] at ha; rw [hv] at hb; rw [Fin.ext (Option.some.inj ha).symm, Fin.ext (Option.some.inj hb).symm]
      · rw [hv] at ha; rw [hC.valid.1.t0_t0, hu] at hb
        rw [Fin.ext (Option.some.inj ha).symm, Fin.ext (Option.some.inj hb).symm, Sym2.eq_swap]
      · rw [(hC.valid.2.1 q).2, hu] at ha
        rw [hC.valid.1.t0_t2, (hC.valid.2.1 _).2, hv] at hb
        rw [Fin.ext (Option.some.inj ha).symm, Fin.ext (Option.some.inj hb).symm]
      · rw [hC.valid.1.t0_t2, (hC.valid.2.1 _).2, hv] at ha
        rw [hC.valid.1.t0_t0, (hC.valid.2.1 q).2, hu] at hb
        rw [Fin.ext (Option.some.inj ha).symm, Fin.ext (Option.some.inj hb).symm, Sym2.eq_swap]
    obtain ⟨r₀, hr₀u, hr₀u₂⟩ := hoff_edges u u₂ huz hu₂z huu₂
    have hr₀_ne : ¬ M.SameEdge q r₀ := hne_q_of_ne r₀ u u₂ hr₀u hr₀u₂ (by
      intro hs; rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hu₂v h2
      · exact huv.ne h1)
    have hstep0 : Relation.EqvGen (M.toMap.stepAvoidEdge q) q (M.t0 r₀) :=
      Relation.EqvGen.trans _ r₀ _
        (Map.stepAvoidEdge_of_sameVertex (hC.valid.2.2 q r₀ u.1 hu hr₀u))
        (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hr₀_ne⟩))
    have hlift_walk : ∀ {s t : {x : Fin N | x ≠ z ∧ x ≠ u}}
        (p : (K.induce {x : Fin N | x ≠ z ∧ x ≠ u}).Walk s t) (fs ft : Fin M.F),
        M.lab fs = some s.1.1 → M.lab ft = some t.1.1 →
        Relation.EqvGen (M.toMap.stepAvoidEdge q) fs ft := by
      intro s t p
      induction p with
      | nil =>
        intro fs ft hfs hft
        exact Map.stepAvoidEdge_of_sameVertex (hC.valid.2.2 fs ft _ hfs hft)
      | @cons a b c hab rest ih =>
        intro fa fc hfa hfc
        obtain ⟨r, hra, hrb⟩ := hoff_edges a.1 b.1 a.2.1 b.2.1 hab
        have hr_ne : ¬ M.SameEdge q r := hne_q_of_ne r a.1 b.1 hra hrb (by
          intro hs; rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact a.2.2 h1
          · exact b.2.2 h2)
        exact Relation.EqvGen.trans _ r _
          (Map.stepAvoidEdge_of_sameVertex (hC.valid.2.2 fa r _ hfa hra))
          (Relation.EqvGen.trans _ (M.t0 r) _
            (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hr_ne⟩))
            (ih (M.t0 r) fc hrb hfc))
    exact Relation.EqvGen.trans _ _ _ hstep0 (hlift_walk w (M.t0 r₀) (M.t0 q) hr₀u₂ hv)
  -- 2. Every face has pairwise distinct vertices (otherwise adding a loop at a repeated vertex contradicts `cycle_two_sides`).
  have hsimple : M.toMap.IsSimpleFace f := by
    refine ⟨fun w hfw hft2 => hno_bridge w (hfw.symm.trans hft2), ?_⟩
    intro i j hsv
    by_contra hij
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hsv.symm (Ne.symm hij) (by have := Fin.val_ne_of_ne hij; omega)
    let a := M.faceStep^[i.1] f
    let b := M.faceStep^[j.1] f
    have hab_orb : M.SameFaceOrbit a b := ⟨j.1 - i.1, by
      dsimp only [a, b]; rw [← Function.iterate_add_apply, show j.1 - i.1 + i.1 = j.1 by omega]⟩
    have hab_ne : a ≠ b := fun heq => by
      have h0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.2 j.2).mp heq
      omega
    obtain ⟨u, hua⟩ := hC.all_lab a
    have hub : M.lab b = some u.1 := (wu_lab_of_sameVertex hC.valid hsv).symm.trans hua
    have huz : u ≠ z := fun h => hnoz ⟨a, h ▸ hua⟩
    obtain ⟨v₁, hv₁⟩ := hC.all_lab (M.t0 a)
    obtain ⟨v₂, hv₂⟩ := hC.all_lab (M.t0 b)
    have hv₁z : v₁ ≠ z := fun h => hnoz ⟨M.t0 a, h ▸ hv₁⟩
    have hv₂z : v₂ ≠ z := fun h => hnoz ⟨M.t0 b, h ▸ hv₂⟩
    have hv₁u : v₁ ≠ u := (hC.edge_adj a u v₁ hua hv₁).ne.symm
    have hv₂u : v₂ ≠ u := (hC.edge_adj b u v₂ hub hv₂).ne.symm
    -- Add the chord `a → b` inside face `f`, forming a 1-edge loop cycle `[newFlag0]` at `u`!
    let M' := M.addEdge a b
    have hM' : M'.IsValid := M.addEdge_isValid hC.valid hab_orb hab_ne
    have hχ' : M'.eulerChar = 2 := (M.addEdge_eulerChar hC.valid hab_orb hab_ne).trans hC.euler
    have hloop_sv : M'.SameVertex M.toMap.newFlag0 (M'.t0 M.toMap.newFlag0) := by
      have hlab0 : M'.lab M.toMap.newFlag0 = some u.1 := by simp [M', Map.newFlag0, hua]
      have hlab1 : M'.lab (M'.t0 M.toMap.newFlag0) = some u.1 := by
        change M'.lab (M.toMap.extT0 M.toMap.newFlag0) = some u.1
        rw [Map.extT0_new0]; simp [M', Map.newFlag1, hub]
      exact hM'.2.2 _ _ u.1 hlab0 hlab1
    let cyc : List (Fin M'.F) := [M.toMap.newFlag0]
    have hcyc : M'.toMap.IsCycle cyc := by
      refine ⟨by simp [cyc], ?_, ?_, ?_⟩
      · intro p q hpq; exfalso; exact hpq (Fin.ext (by have := p.2; have := q.2; simp [cyc] at *))
      · intro p q hpq; exfalso; exact hpq (Fin.ext (by have := p.2; have := q.2; simp [cyc] at *))
      · intro p
        have hp0 : p = ⟨0, by simp [cyc]⟩ := Fin.ext (by have := p.2; simp [cyc] at *)
        subst hp0
        simp only [cyc, List.length_singleton, Nat.zero_add, Nat.mod_self, List.getElem_singleton]
        exact hloop_sv.symm
    have htwo := Map.cycle_two_sides hM'.1 hχ' hcyc
    have hsep : ¬ M'.toMap.SameFaceSide cyc M.toMap.newFlag0 (M'.t2 M.toMap.newFlag0) :=
      htwo.2.1 M.toMap.newFlag0 (by simp [cyc])
    -- `oldFlag (t0 a)` is on the face of `newFlag0`; `oldFlag (t0 b)` is on the face of `t2 newFlag0 = newFlag2`!
    have hside_a : M'.toMap.SameFaceSide cyc M.toMap.newFlag0 (M.toMap.oldFlag (M.t0 a)) := by
      have h1 : M'.SameFace M.toMap.newFlag0 (M.toMap.oldFlag a) := by
        rw [← Map.addEdge_t1_new0 M.toMap a b]; exact M'.sameFace_t1 M.toMap.newFlag0
      have h2 : M'.SameFace (M.toMap.oldFlag a) (M.toMap.oldFlag (M.t0 a)) := by
        rw [← Map.extT0_old M.toMap a]; exact M'.sameFace_t0 (M.toMap.oldFlag a)
      exact (Map.sameFace_iff_eqvGen.mp (h1.trans h2)).mono fun _ _ h => Or.inl h
    have hside_b : M'.toMap.SameFaceSide cyc (M'.t2 M.toMap.newFlag0) (M.toMap.oldFlag (M.t0 b)) := by
      have ht2_0 : M'.t2 M.toMap.newFlag0 = M.toMap.newFlag2 := Map.extT2_new0 M.toMap
      rw [ht2_0]
      have h1 : M'.SameFace M.toMap.newFlag2 (M.toMap.oldFlag b) := by
        have h1a : M'.SameFace M.toMap.newFlag2 M.toMap.newFlag3 := by
          rw [← Map.extT0_new2 M.toMap]; exact M'.sameFace_t0 M.toMap.newFlag2
        have h1b : M'.SameFace M.toMap.newFlag3 (M.toMap.oldFlag b) := by
          rw [← Map.addEdge_t1_new3 M.toMap a b]; exact M'.sameFace_t1 M.toMap.newFlag3
        exact h1a.trans h1b
      have h2 : M'.SameFace (M.toMap.oldFlag b) (M.toMap.oldFlag (M.t0 b)) := by
        rw [← Map.extT0_old M.toMap b]; exact M'.sameFace_t0 (M.toMap.oldFlag b)
      exact (Map.sameFace_iff_eqvGen.mp (h1.trans h2)).mono fun _ _ h => Or.inl h
    -- Connect `v₁` to `v₂` in `K - {z, u}` and lift to `M'.graph` avoiding vertex `u` (= only vertex of `cyc`)!
    obtain ⟨w⟩ := (h2conn u huz).preconnected ⟨v₁, ⟨hv₁z, hv₁u⟩⟩ ⟨v₂, ⟨hv₂z, hv₂u⟩⟩
    -- Directly lift `p` to a `SameFaceSide cyc` chain!
    have hlift_side : ∀ {s t : {x : Fin N | x ≠ z ∧ x ≠ u}}
        (p : (K.induce {x : Fin N | x ≠ z ∧ x ≠ u}).Walk s t) (fs ft : Fin M'.F),
        M'.lab fs = some s.1.1 → M'.lab ft = some t.1.1 →
        M'.toMap.SameFaceSide cyc fs ft := by
      have havoid_v : ∀ (s : {x : Fin N | x ≠ z ∧ x ≠ u}) (q : Fin M'.F),
          M'.lab q = some s.1.1 → ∀ c ∈ cyc, ¬ M'.SameVertex c q := by
        intro s q hq c hc hsv
        simp only [cyc, List.mem_singleton] at hc; subst hc
        have hEq := wu_lab_of_sameVertex hM' hsv
        rw [show M'.lab M.toMap.newFlag0 = some u.1 by simp [M', Map.newFlag0, hua], hq] at hEq
        exact s.2.2 (Fin.ext (Option.some.inj hEq).symm)
      intro s t p
      induction p with
      | @nil s =>
        intro fs ft hfs hft
        exact Map.sameFaceSide_of_sameVertex_not_on_cycle hM'.1 hcyc (havoid_v s fs hfs)
          (hM'.2.2 fs ft _ hfs hft)
      | @cons x y c hxy rest ih =>
        intro fx fc hfx hfc
        obtain ⟨r, hrx, hry⟩ := hoff_edges x.1 y.1 x.2.1 y.2.1 hxy
        have hrx' : M'.lab (M.toMap.oldFlag r) = some x.1.1 := by simp [M', Map.oldFlag, r.2, hrx]
        have hry' : M'.lab (M'.t0 (M.toMap.oldFlag r)) = some y.1.1 := by
          change M'.lab (M.toMap.extT0 (M.toMap.oldFlag r)) = some y.1.1
          rw [Map.extT0_old]; simp [M', Map.oldFlag, (M.t0 r).2, hry]
        have h1 : M'.toMap.SameFaceSide cyc fx (M.toMap.oldFlag r) :=
          Map.sameFaceSide_of_sameVertex_not_on_cycle hM'.1 hcyc (havoid_v x fx hfx)
            (hM'.2.2 fx _ _ hfx hrx')
        have h2 : M'.toMap.SameFaceSide cyc (M.toMap.oldFlag r) (M'.t0 (M.toMap.oldFlag r)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 (ih _ fc hry' hfc))
    have hside_ab : M'.toMap.SameFaceSide cyc (M.toMap.oldFlag (M.t0 a)) (M.toMap.oldFlag (M.t0 b)) :=
      hlift_side w _ _ (by simp [M', Map.oldFlag, (M.t0 a).2, hv₁]) (by simp [M', Map.oldFlag, (M.t0 b).2, hv₂])
    exact hsep (Relation.EqvGen.trans _ _ _ hside_a
      (Relation.EqvGen.trans _ _ _ hside_ab (Relation.EqvGen.symm _ _ hside_b)))
  -- 3. `3 ≤ M.faceLength f`: length 1 gives a loop, length 2 gives parallel edges!
  refine ⟨hsimple, ?_⟩
  have hpos := hC.valid.1.faceLength_pos f
  by_contra hlt
  have h12 : M.faceLength f = 1 ∨ M.faceLength f = 2 := by omega
  rcases h12 with h1 | h2
  · have hfix : M.faceStep f = f := by
      simpa [h1] using M.toMap.faceStep_iterate_faceLength f
    have hsv : M.SameVertex (M.t0 f) (M.faceStep f) := M.sameVertex_t1 (M.t0 f)
    rw [hfix] at hsv
    exact cleanSubMap_no_loop hC f hsv.symm
  · have hfix : M.faceStep (M.faceStep f) = f := by
      simpa [h2] using M.toMap.faceStep_iterate_faceLength f
    let g := M.faceStep f
    have hlab_fg : M.lab (M.t0 f) = M.lab g := by
      unfold g Map.faceStep; exact (hC.valid.2.1 (M.t0 f)).1.symm
    have hlab_gf : M.lab (M.t0 g) = M.lab f := by
      have : M.lab (M.faceStep g) = M.lab (M.t0 g) := (hC.valid.2.1 (M.t0 g)).1
      rw [show M.faceStep g = f from hfix] at this; exact this.symm
    have hse : M.SameEdge f g := hC.no_par f g (Or.inr ⟨hlab_gf.symm, hlab_fg⟩)
    rcases (M.sameEdge_iff hC.valid.1).mp hse with hg | hg | hg | hg
    · have hsv : M.SameVertex (M.t0 f) g := M.sameVertex_t1 (M.t0 f)
      rw [hg] at hsv
      exact cleanSubMap_no_loop hC f hsv.symm
    · exact hC.valid.1.t1_ne (M.t0 f) hg
    · exact hno_bridge f (by rw [← hg]; exact M.sameFace_faceStep f)
    · -- `g = t0 (t2 f)`, so `t1 (t0 f) = t2 (t0 f)` (pendant at `t0 f`), contradicting `hdeg2`!
      rw [hC.valid.1.t0_t2] at hg
      have hpend : M.t1 (M.t0 f) = M.t2 (M.t0 f) := hg
      obtain ⟨v, hv⟩ := hC.all_lab (M.t0 f)
      obtain ⟨u, hu⟩ := hC.all_lab f
      have hvz : v ≠ z := fun h => hnoz ⟨M.t0 f, h ▸ hv⟩
      obtain ⟨w₁, w₂, hw₁z, hw₂z, hw12, hvw₁, hvw₂⟩ := hdeg2 v hvz
      have hw_ex : ∃ w : Fin N, w ≠ z ∧ w ≠ u ∧ K.Adj v w := by
        by_cases h : w₁ = u
        · exact ⟨w₂, hw₂z, fun h' => hw12 (h.trans h'.symm), hvw₂⟩
        · exact ⟨w₁, hw₁z, h, hvw₁⟩
      obtain ⟨w, hwz, hwu, hvw⟩ := hw_ex
      obtain ⟨r, hrv, hrw⟩ := hoff_edges v w hvz hwz hvw
      have hsv_r : M.SameVertex (M.t0 f) r := hC.valid.2.2 _ _ v.1 hv hrv
      rcases Map.sameVertex_of_t1_eq_t2 hC.valid.1 hpend hsv_r with rfl | rfl
      · rw [hC.valid.1.t0_t0, hu] at hrw; exact hwu (Fin.ext (Option.some.inj hrw).symm)
      · rw [hC.valid.1.t0_t2, (hC.valid.2.1 _).2, hC.valid.1.t0_t0, hu] at hrw
        exact hwu (Fin.ext (Option.some.inj hrw).symm)

public section

/-- **Deleting a vertex from a `3`-connected sphere embedding produces a simple face containing all
its neighbors.** Given `4 ≤ N`, a `3`-connected `K : SimpleGraph (Fin N)` with `EmbedsSphereFin K`,
and `z : Fin N`, produces a valid sphere `NodeMap` `M_del` realizing `K - z` (and missing `z`),
together with a simple face `f_z` of length `≥ 3` whose boundary corners are labeled by distinct
vertices of `Fin N \ {z}`, whose consecutive boundary corners are adjacent in `K`, and which
contains every neighbor of `z` in `K`. -/
theorem deleteVertex_to_simpleFace {N : ℕ} (hN : 4 ≤ N) {K : SimpleGraph (Fin N)}
    (h3 : ∀ S : Finset (Fin N), S.card ≤ 2 → (K.induce {x : Fin N | x ∉ S}).Connected)
    (hemb : EmbedsSphereFin K) (z : Fin N) :
    ∃ (M_del : NodeMap) (f_z : Fin M_del.F),
      M_del.IsValid ∧ M_del.eulerChar = 2 ∧
      ¬ M_del.IsNode z.1 ∧
      (∀ u : Fin N, u ≠ z → M_del.IsNode u.1) ∧
      (∀ u v : Fin N, u ≠ z → v ≠ z → K.Adj u v →
        ∃ q : Fin M_del.F, M_del.lab q = some u.1 ∧ M_del.lab (M_del.t0 q) = some v.1) ∧
      M_del.toMap.IsSimpleFace f_z ∧
      3 ≤ M_del.faceLength f_z ∧
      (∀ k : ℕ, ∃ u : Fin N, u ≠ z ∧ M_del.lab (M_del.faceStep^[k] f_z) = some u.1) ∧
      (∀ k : ℕ, ∀ u v : Fin N,
        M_del.lab (M_del.faceStep^[k] f_z) = some u.1 →
        M_del.lab (M_del.faceStep^[k + 1] f_z) = some v.1 → K.Adj u v) ∧
      (∀ w : Fin N, K.Adj z w →
        ∃ k < M_del.faceLength f_z, M_del.lab (M_del.faceStep^[k] f_z) = some w.1) := by
  classical
  have hKconn : K.Connected := by
    have hc := h3 ∅ (by simp)
    have hset : {x : Fin N | x ∉ (∅ : Finset (Fin N))} = Set.univ := by ext x; simp
    have hpc : (K.induce Set.univ).Connected := hset ▸ hc
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hpc.preconnected ⟨u, trivial⟩ ⟨v, trivial⟩
    exact ⟨p.map ⟨Subtype.val, fun h => h⟩⟩
  obtain ⟨M₀, hC₀, hadj₀⟩ := exists_cleanSubMap (by omega) hKconn hemb
  -- `K - z` is connected (and has at least one edge since `N ≥ 4`).
  have hKz_conn : (K.induce {x : Fin N | x ≠ z}).Connected := by
    have hc := h3 {z} (by simp)
    have hset : {x : Fin N | x ∉ ({z} : Finset (Fin N))} = {x : Fin N | x ≠ z} := by ext x; simp
    exact hset ▸ hc
  -- Every vertex `w ≠ z` has a neighbor in `K - z` (in fact at least 2 neighbors, since `K - z` is 2-connected).
  have hKz_edge : ∃ a b : Fin N, a ≠ z ∧ b ≠ z ∧ K.Adj a b := by
    have hcard : 2 ≤ (Finset.univ.erase z).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase z).card)
    obtain ⟨p⟩ := hKz_conn.preconnected ⟨a, (Finset.mem_erase.mp ha).1⟩ ⟨b, (Finset.mem_erase.mp hb).1⟩
    cases p with
    | nil => exact absurd rfl hab
    | @cons _ c _ hac _ => exact ⟨a, c.1, (Finset.mem_erase.mp ha).1, c.2, hac⟩
  -- Every `w ≠ z` has degree ≥ 2 in `K - z`.
  have hdeg2_off : ∀ u : Fin N, u ≠ z → ∃ v₁ v₂ : Fin N,
      v₁ ≠ z ∧ v₂ ≠ z ∧ v₁ ≠ v₂ ∧ K.Adj u v₁ ∧ K.Adj u v₂ := by
    intro u huz
    have hcard : 1 ≤ ((Finset.univ.erase z).erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hcard
    have hv₀_ne : v₀ ≠ u ∧ v₀ ≠ z := ⟨(Finset.mem_erase.mp hv₀).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hv₀).2).1⟩
    obtain ⟨p₁⟩ := hKz_conn.preconnected ⟨u, huz⟩ ⟨v₀, hv₀_ne.2⟩
    have hv₁_ex : ∃ v₁ : Fin N, v₁ ≠ z ∧ K.Adj u v₁ := by
      cases p₁ with
      | nil => exact absurd rfl hv₀_ne.1.symm
      | @cons _ b _ hab _ => exact ⟨b.1, b.2, hab⟩
    obtain ⟨v₁, hv₁z, huv₁⟩ := hv₁_ex
    have hcard3 : 0 < (((Finset.univ.erase z).erase u).erase v₁).card := by
      have hv₁m : v₁ ∈ (Finset.univ.erase z).erase u :=
        Finset.mem_erase.mpr ⟨huv₁.ne.symm, Finset.mem_erase.mpr ⟨hv₁z, Finset.mem_univ _⟩⟩
      rw [Finset.card_erase_of_mem hv₁m,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huz, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hcard3
    have hw₀_ne : w₀ ≠ v₁ ∧ w₀ ≠ u ∧ w₀ ≠ z := by
      have h1 := Finset.mem_erase.mp hw₀
      have h2 := Finset.mem_erase.mp h1.2
      have h3' := Finset.mem_erase.mp h2.2
      exact ⟨h1.1, h2.1, h3'.1⟩
    have hc2 := h3 {z, v₁} (by exact Finset.card_le_two)
    have hset2 : {x : Fin N | x ∉ ({z, v₁} : Finset (Fin N))} = {x : Fin N | x ≠ z ∧ x ≠ v₁} := by
      ext x; simp
    have hconn2 : (K.induce {x : Fin N | x ≠ z ∧ x ≠ v₁}).Connected := hset2 ▸ hc2
    obtain ⟨p₂⟩ := hconn2.preconnected ⟨u, ⟨huz, huv₁.ne⟩⟩ ⟨w₀, ⟨hw₀_ne.2.2, hw₀_ne.1⟩⟩
    have hv₂_ex : ∃ v₂ : Fin N, v₂ ≠ z ∧ v₂ ≠ v₁ ∧ K.Adj u v₂ := by
      cases p₂ with
      | nil => exact absurd rfl hw₀_ne.2.1.symm
      | @cons _ b _ hab _ => exact ⟨b.1, b.2.1, b.2.2, hab⟩
    obtain ⟨v₂, hv₂z, hv₂₁, huv₂⟩ := hv₂_ex
    exact ⟨v₁, v₂, hv₁z, hv₂z, hv₂₁.symm, huv₁, huv₂⟩
  -- `z` has at least one neighbor in `K` (since `K` is connected and `N ≥ 4`).
  have hz_has_nbr : ∃ w : Fin N, K.Adj z w := by
    obtain ⟨a, _, haz, _, _⟩ := hKz_edge
    obtain ⟨p⟩ := hKconn.preconnected z a
    cases p with
    | nil => exact absurd rfl haz.symm
    | @cons _ b _ hzb _ => exact ⟨b, hzb⟩
  -- Induction on the number of edges in `M` (decreasing by 1 per deleted edge at `z`) until `z` has degree 1!
  suffices hstep : ∀ (E : ℕ) (M : NodeMap),
      Nat.card (Quot M.eStep) = E →
      CleanSubMap K M →
      M.IsNode z.1 →
      (∀ u v : Fin N, u ≠ z → v ≠ z → K.Adj u v →
        ∃ q : Fin M.F, M.lab q = some u.1 ∧ M.lab (M.t0 q) = some v.1) →
      (∀ w : Fin N, K.Adj z w →
        ∃ q a : Fin M.F, M.lab q = some w.1 ∧ M.lab a = some z.1 ∧ M.SameFace q a) →
      ∃ (M_del : NodeMap) (f_z : Fin M_del.F),
        CleanSubMap K M_del ∧
        ¬ M_del.IsNode z.1 ∧
        (∀ u v : Fin N, u ≠ z → v ≠ z → K.Adj u v →
          ∃ q : Fin M_del.F, M_del.lab q = some u.1 ∧ M_del.lab (M_del.t0 q) = some v.1) ∧
        (∀ w : Fin N, K.Adj z w →
          ∃ q : Fin M_del.F, M_del.lab q = some w.1 ∧ M_del.SameFace f_z q) by
    obtain ⟨w₀, hw₀⟩ := hz_has_nbr
    obtain ⟨q₀, hq₀z, _⟩ := hadj₀ z w₀ hw₀
    obtain ⟨M_del, f_z, hC_del, hnoz, hoff_del, hnbr_del⟩ :=
      hstep (Nat.card (Quot M₀.eStep)) M₀ rfl hC₀ ⟨q₀, hq₀z⟩
        (fun u v _ _ huv => hadj₀ u v huv)
        (fun w hzw => by
          obtain ⟨q, hqz, hqw⟩ := hadj₀ z w hzw
          exact ⟨M₀.t0 q, q, hqw, hqz, (M₀.sameFace_t0 q).symm⟩)
    obtain ⟨hS_fz, hfl3⟩ := simpleFace_of_two_conn hN h3 z hC_del hnoz hoff_del f_z
    refine ⟨M_del, f_z, hC_del.valid, hC_del.euler, hnoz, ?_, hoff_del, hS_fz, hfl3, ?_, ?_, ?_⟩
    · intro u huz
      obtain ⟨v₁, _, hv₁z, _, _, huv₁, _⟩ := hdeg2_off u huz
      obtain ⟨q, hqu, _⟩ := hoff_del u v₁ huz hv₁z huv₁
      exact ⟨q, hqu⟩
    · intro k
      obtain ⟨u, hu⟩ := hC_del.all_lab (M_del.faceStep^[k] f_z)
      exact ⟨u, fun h => hnoz ⟨_, h ▸ hu⟩, hu⟩
    · intro k u v hu hv
      have hv' : M_del.lab (M_del.t0 (M_del.faceStep^[k] f_z)) = some v.1 := by
        rw [Function.iterate_succ_apply'] at hv
        unfold Map.faceStep at hv
        rwa [(hC_del.valid.2.1 _).1] at hv
      exact hC_del.edge_adj (M_del.faceStep^[k] f_z) u v hu hv'
    · intro w hzw
      obtain ⟨q, hqw, hsf⟩ := hnbr_del w hzw
      rcases hC_del.valid.1.corner_orbit_split hsf with ⟨ho1, _⟩ | ⟨_, ho2⟩
      · obtain ⟨k, hk, hkeq⟩ := hC_del.valid.1.exists_lt_faceLength_of_sameFaceOrbit ho1
        exact ⟨k, hk, by rw [hkeq]; exact hqw⟩
      · obtain ⟨k, hk, hkeq⟩ := hC_del.valid.1.exists_lt_faceLength_of_sameFaceOrbit ho2
        exact ⟨k, hk, by rw [hkeq, (hC_del.valid.2.1 q).1]; exact hqw⟩
  -- Prove `hstep` by induction on `E`!
  intro E
  induction E with
  | zero =>
    intro M hE hC _ _ _
    have hF := Map.F_eq_four_mul_edges hC.valid.1
    have hpos := hC.valid.1.F_pos
    omega
  | succ E ih =>
    intro M hE hC ⟨x, hxz⟩ hoff hnbr
    -- Note `M` has at least `2` edges (an edge at `z`, plus an edge in `K - z`).
    have hE2 : 2 ≤ Nat.card (Quot M.eStep) := by
      obtain ⟨a, b, haz, hbz, hab⟩ := hKz_edge
      obtain ⟨r, hra, hrb⟩ := hoff a b haz hbz hab
      have hne_xr : ¬ M.SameEdge x r := by
        intro hse
        rcases (M.sameEdge_iff hC.valid.1).mp hse with rfl | rfl | rfl | rfl
        · rw [hxz] at hra; exact haz (Fin.ext (Option.some.inj hra).symm)
        · rw [hC.valid.1.t0_t0, hxz] at hrb
          exact hbz (Fin.ext (Option.some.inj hrb).symm)
        · rw [(hC.valid.2.1 x).2, hxz] at hra; exact haz (Fin.ext (Option.some.inj hra).symm)
        · rw [hC.valid.1.t0_t0, (hC.valid.2.1 x).2, hxz] at hrb
          exact hbz (Fin.ext (Option.some.inj hrb).symm)
      have hne_q : Quot.mk M.eStep x ≠ Quot.mk M.eStep r := hne_xr
      have hle : 2 ≤ Nat.card (Quot M.eStep) := by
        let f2 : Fin 2 → Quot M.eStep := fun i => if i.1 = 0 then Quot.mk M.eStep x else Quot.mk M.eStep r
        have hinj : Function.Injective f2 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [f2] at hij ⊢
          · exact absurd hij hne_q
          · exact absurd hij.symm hne_q
        simpa [Nat.card_fin] using Nat.card_le_card_of_injective f2 hinj
      exact hle
    -- Helper: any flag at `u ≠ z` can be shifted to a flag on the SAME face avoiding `SameEdge x`!
    have hshift_off : ∀ (q : Fin M.F) (w : Fin N), w ≠ z → M.lab q = some w.1 →
        ∃ q' : Fin M.F, ¬ M.SameEdge x q' ∧ M.lab q' = some w.1 ∧ M.SameFace q q' := by
      intro q w hwz hqw
      by_cases hse : M.SameEdge x q
      · -- `q` is on edge `x` at endpoint `w ≠ z`, so `M.t1 q` is at `w`, on the same face, and NOT on `SameEdge x` (since `deg_M(w) ≥ 2`)!
        have hnot_se : ¬ M.SameEdge x (M.t1 q) := by
          intro hse1
          have hpend_q : M.t1 q = M.t2 q := by
            rcases (M.sameEdge_iff hC.valid.1).mp (hse.symm.trans hse1) with h | h | h | h
            · exact absurd h (hC.valid.1.t1_ne q)
            · exact absurd ((M.sameVertex_t1 q).trans (by rw [h])) (cleanSubMap_no_loop hC q)
            · exact h
            · have hsv : M.SameVertex q (M.t0 q) := by
                have h1 := M.sameVertex_t1 q
                rw [h, hC.valid.1.t0_t2] at h1
                exact h1.trans (M.sameVertex_t2 (M.t0 q)).symm
              exact absurd hsv (cleanSubMap_no_loop hC q)
          -- `w` has degree `≥ 2` in `K - z`, contradicting `M.t1 q = M.t2 q`!
          obtain ⟨v₁, v₂, hv₁z, hv₂z, hv12, hwv₁, hwv₂⟩ := hdeg2_off w hwz
          obtain ⟨r₁, hr₁w, hr₁v₁⟩ := hoff w v₁ hwz hv₁z hwv₁
          obtain ⟨r₂, hr₂w, hr₂v₂⟩ := hoff w v₂ hwz hv₂z hwv₂
          rcases Map.sameVertex_of_t1_eq_t2 hC.valid.1 hpend_q (hC.valid.2.2 q r₁ w.1 hqw hr₁w) with h1 | h1 <;>
          rcases Map.sameVertex_of_t1_eq_t2 hC.valid.1 hpend_q (hC.valid.2.2 q r₂ w.1 hqw hr₂w) with h2 | h2
          · rw [h1] at hr₁v₁; rw [h2] at hr₂v₂
            exact hv12 (Fin.ext (Option.some.inj (hr₁v₁.symm.trans hr₂v₂)))
          · rw [h1] at hr₁v₁; rw [h2, hC.valid.1.t0_t2, (hC.valid.2.1 _).2] at hr₂v₂
            exact hv12 (Fin.ext (Option.some.inj (hr₁v₁.symm.trans hr₂v₂)))
          · rw [h1, hC.valid.1.t0_t2, (hC.valid.2.1 _).2] at hr₁v₁; rw [h2] at hr₂v₂
            exact hv12 (Fin.ext (Option.some.inj (hr₁v₁.symm.trans hr₂v₂)))
          · rw [h1, hC.valid.1.t0_t2, (hC.valid.2.1 _).2] at hr₁v₁
            rw [h2, hC.valid.1.t0_t2, (hC.valid.2.1 _).2] at hr₂v₂
            exact hv12 (Fin.ext (Option.some.inj (hr₁v₁.symm.trans hr₂v₂)))
        exact ⟨M.t1 q, hnot_se, (hC.valid.2.1 q).1.trans hqw, M.sameFace_t1 q⟩
      · exact ⟨q, hse, hqw, M.sameFace_refl q⟩
    -- Check whether `x` is the ONLY edge at `z` (pendant at `z`) or there is another edge `y` at `z`.
    by_cases hpend : M.t1 x = M.t2 x
    · -- Base case: `x` is pendant at `z`, so deleting `x` removes `z` completely and leaves `f_z`!
      obtain ⟨hC', hsf'⟩ := cleanSubMap_delete_pendant hC x hE2 hpend
      let e := M.toMap.deleteEdgeEquiv x
      let M' : NodeMap := ⟨M.toMap.deleteEdge x, fun q => M.lab (e q).1⟩
      obtain ⟨u₀, hu₀⟩ := hC.all_lab (M.t0 x)
      have hu₀z : u₀ ≠ z := (hC.edge_adj x z u₀ hxz hu₀).ne.symm
      obtain ⟨q₀, hq₀_ne, _, hq₀_sf⟩ := hshift_off (M.t0 x) u₀ hu₀z hu₀
      let f_z : Fin M'.F := e.symm ⟨q₀, hq₀_ne⟩
      refine ⟨M', f_z, hC', ?_, ?_, ?_⟩
      · -- `¬ M'.IsNode z.1`: every flag of `M` with label `z` is in `{x, M.t2 x}`, hence in `SameEdge x`!
        rintro ⟨q, hq⟩
        have hsv : M.SameVertex x (e q).1 := hC.valid.2.2 x (e q).1 z.1 hxz hq
        rcases Map.sameVertex_of_t1_eq_t2 hC.valid.1 hpend hsv with h1 | h1
        · exact (e q).2 (by rw [h1]; exact M.sameEdge_refl x)
        · exact (e q).2 (by rw [h1]; exact M.sameEdge_t2 x)
      · intro u v huz hvz huv
        obtain ⟨r, hru, hrv⟩ := hoff u v huz hvz huv
        have hr_ne : ¬ M.SameEdge x r := by
          intro hse
          rcases (M.sameEdge_iff hC.valid.1).mp hse with rfl | rfl | rfl | rfl
          · rw [hxz] at hru; exact huz (Fin.ext (Option.some.inj hru).symm)
          · rw [hC.valid.1.t0_t0, hxz] at hrv; exact hvz (Fin.ext (Option.some.inj hrv).symm)
          · rw [(hC.valid.2.1 x).2, hxz] at hru; exact huz (Fin.ext (Option.some.inj hru).symm)
          · rw [hC.valid.1.t0_t0, (hC.valid.2.1 x).2, hxz] at hrv
            exact hvz (Fin.ext (Option.some.inj hrv).symm)
        refine ⟨e.symm ⟨r, hr_ne⟩, ?_, ?_⟩
        · change M.lab (e (e.symm ⟨r, hr_ne⟩)).1 = some u.1; rw [Equiv.apply_symm_apply]; exact hru
        · change M.lab (e (M'.t0 (e.symm ⟨r, hr_ne⟩))).1 = some v.1
          rw [Map.deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply]; exact hrv
      · intro w hzw
        obtain ⟨q, a, hqw, haz, hqa⟩ := hnbr w hzw
        obtain ⟨q', hq'_ne, hq'w, hqq'⟩ := hshift_off q w hzw.ne.symm hqw
        have ha_sf : M.SameFace x a := by
          rcases Map.sameVertex_of_t1_eq_t2 hC.valid.1 hpend (hC.valid.2.2 x a z.1 hxz haz) with ha | ha
          · rw [ha]; exact M.sameFace_refl x
          · rw [ha, ← hpend]; exact M.sameFace_t1 x
        refine ⟨e.symm ⟨q', hq'_ne⟩, ?_, ?_⟩
        · change M.lab (e (e.symm ⟨q', hq'_ne⟩)).1 = some w.1; rw [Equiv.apply_symm_apply]; exact hq'w
        · rw [hsf']; simp only [f_z, e, Equiv.apply_symm_apply]
          exact hq₀_sf.symm.trans ((M.sameFace_t0 x).symm.trans (ha_sf.trans (hqa.symm.trans hqq')))
    · -- Step case: `M.t1 x ≠ M.t2 x`, so `z` has another edge `y := M.t1 x` with `¬ SameEdge x y`!
      have hy_ne : ¬ M.SameEdge x (M.t1 x) := by
        intro hse
        rcases (M.sameEdge_iff hC.valid.1).mp hse with h | h | h | h
        · exact hC.valid.1.t1_ne x h
        · exact cleanSubMap_no_loop hC x ((M.sameVertex_t1 x).trans (by rw [h]))
        · exact hpend h
        · have hsv : M.SameVertex x (M.t0 x) := by
            have h1 := M.sameVertex_t1 x
            rw [h, hC.valid.1.t0_t2] at h1
            exact h1.trans (M.sameVertex_t2 (M.t0 x)).symm
          exact cleanSubMap_no_loop hC x hsv
      -- Edge `x` is not a bridge (since `y = M.t1 x` also leaves `z`, and `K - z` is connected)!
      have hnf : ¬ M.SameFace x (M.t2 x) := by
        intro hsf
        have hbr : M.toMap.IsBridge x := (Map.isBridge_iff_sameFace_t2 hC.valid.1 hC.euler x).mpr hsf
        apply hbr
        obtain ⟨u₁, hu₁⟩ := hC.all_lab (M.t0 x)
        obtain ⟨u₂, hu₂⟩ := hC.all_lab (M.t0 (M.t1 x))
        have hu₁z : u₁ ≠ z := (hC.edge_adj x z u₁ hxz hu₁).ne.symm
        have hu₂z : u₂ ≠ z := (hC.edge_adj (M.t1 x) z u₂ ((hC.valid.2.1 x).1.trans hxz) hu₂).ne.symm
        obtain ⟨p⟩ := hKz_conn.preconnected ⟨u₂, hu₂z⟩ ⟨u₁, hu₁z⟩
        have hlift_p : ∀ {s t : {v : Fin N | v ≠ z}}
            (wk : (K.induce {v : Fin N | v ≠ z}).Walk s t) (fs ft : Fin M.F),
            M.lab fs = some s.1.1 → M.lab ft = some t.1.1 →
            Relation.EqvGen (M.toMap.stepAvoidEdge x) fs ft := by
          intro s t wk
          induction wk with
          | nil =>
            intro fs ft hfs hft
            exact Map.stepAvoidEdge_of_sameVertex (hC.valid.2.2 fs ft _ hfs hft)
          | @cons a b c hab rest ih =>
            intro fa fc hfa hfc
            obtain ⟨r, hra, hrb⟩ := hoff a.1 b.1 a.2 b.2 hab
            have hr_ne : ¬ M.SameEdge x r := by
              intro hse
              rcases (M.sameEdge_iff hC.valid.1).mp hse with rfl | rfl | rfl | rfl
              · rw [hxz] at hra; exact a.2 (Fin.ext (Option.some.inj hra).symm)
              · rw [hC.valid.1.t0_t0, hxz] at hrb; exact b.2 (Fin.ext (Option.some.inj hrb).symm)
              · rw [(hC.valid.2.1 x).2, hxz] at hra; exact a.2 (Fin.ext (Option.some.inj hra).symm)
              · rw [hC.valid.1.t0_t0, (hC.valid.2.1 x).2, hxz] at hrb
                exact b.2 (Fin.ext (Option.some.inj hrb).symm)
            exact Relation.EqvGen.trans _ r _
              (Map.stepAvoidEdge_of_sameVertex (hC.valid.2.2 fa r _ hfa hra))
              (Relation.EqvGen.trans _ (M.t0 r) _
                (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hr_ne⟩))
                (ih (M.t0 r) fc hrb hfc))
        have hstep1 : Relation.EqvGen (M.toMap.stepAvoidEdge x) x (M.t0 (M.t1 x)) :=
          Relation.EqvGen.trans _ (M.t1 x) _
            (Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl)))
            (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hy_ne⟩))
        exact Relation.EqvGen.trans _ _ _ hstep1 (hlift_p p (M.t0 (M.t1 x)) (M.t0 x) hu₂ hu₁)
      obtain ⟨hC', hsf', hE'⟩ := cleanSubMap_delete_not_sameFace hC x hE2 hnf
      let e := M.toMap.deleteEdgeEquiv x
      let M' : NodeMap := ⟨M.toMap.deleteEdge x, fun q => M.lab (e q).1⟩
      have hM'_z : M'.lab (e.symm ⟨M.t1 x, hy_ne⟩) = some z.1 := by
        change M.lab (e (e.symm ⟨M.t1 x, hy_ne⟩)).1 = some z.1
        rw [Equiv.apply_symm_apply]; exact (hC.valid.2.1 x).1.trans hxz
      have hE'_eq : Nat.card (Quot M'.eStep) = E := by
        have : Nat.card (Quot M'.eStep) + 1 = Nat.card (Quot M.eStep) := hE'
        omega
      refine ih M' hE'_eq hC' ⟨e.symm ⟨M.t1 x, hy_ne⟩, hM'_z⟩ ?_ ?_
      · intro u v huz hvz huv
        obtain ⟨r, hru, hrv⟩ := hoff u v huz hvz huv
        have hr_ne : ¬ M.SameEdge x r := by
          intro hse
          rcases (M.sameEdge_iff hC.valid.1).mp hse with rfl | rfl | rfl | rfl
          · rw [hxz] at hru; exact huz (Fin.ext (Option.some.inj hru).symm)
          · rw [hC.valid.1.t0_t0, hxz] at hrv; exact hvz (Fin.ext (Option.some.inj hrv).symm)
          · rw [(hC.valid.2.1 x).2, hxz] at hru; exact huz (Fin.ext (Option.some.inj hru).symm)
          · rw [hC.valid.1.t0_t0, (hC.valid.2.1 x).2, hxz] at hrv
            exact hvz (Fin.ext (Option.some.inj hrv).symm)
        refine ⟨e.symm ⟨r, hr_ne⟩, ?_, ?_⟩
        · change M.lab (e (e.symm ⟨r, hr_ne⟩)).1 = some u.1; rw [Equiv.apply_symm_apply]; exact hru
        · change M.lab (e (M'.t0 (e.symm ⟨r, hr_ne⟩))).1 = some v.1
          rw [Map.deleteEdgeEquiv_t0]; simp only [e, Equiv.apply_symm_apply]; exact hrv
      · intro w hzw
        obtain ⟨q, a, hqw, haz, hqa⟩ := hnbr w hzw
        obtain ⟨q', hq'_ne, hq'w, hqq'⟩ := hshift_off q w hzw.ne.symm hqw
        have hq'a : M.SameFace q' a := hqq'.symm.trans hqa
        by_cases ha_se : M.SameEdge x a
        · -- `a` is on edge `x`, so `M.SameFace a x ∨ M.SameFace a (M.t2 x)`, and both merge into the face of `M.t1 x`!
          refine ⟨e.symm ⟨q', hq'_ne⟩, e.symm ⟨M.t1 x, hy_ne⟩, ?_, hM'_z, ?_⟩
          · change M.lab (e (e.symm ⟨q', hq'_ne⟩)).1 = some w.1; rw [Equiv.apply_symm_apply]; exact hq'w
          · rw [hsf']; simp only [e, Equiv.apply_symm_apply]
            rcases (M.sameEdge_iff hC.valid.1).mp ha_se with ha | ha | ha | ha
            · rw [ha] at hq'a; exact Or.inl (hq'a.trans (M.sameFace_t1 x))
            · rw [ha] at hq'a; exact Or.inl (hq'a.trans ((M.sameFace_t0 x).symm.trans (M.sameFace_t1 x)))
            · rw [ha] at hq'a; exact Or.inr (Or.inr ⟨hq'a.symm, M.sameFace_t1 x⟩)
            · rw [ha] at hq'a; exact Or.inr (Or.inr ⟨(M.sameFace_t0 (M.t2 x)).trans hq'a.symm, M.sameFace_t1 x⟩)
        · refine ⟨e.symm ⟨q', hq'_ne⟩, e.symm ⟨a, ha_se⟩, ?_, ?_, ?_⟩
          · change M.lab (e (e.symm ⟨q', hq'_ne⟩)).1 = some w.1; rw [Equiv.apply_symm_apply]; exact hq'w
          · change M.lab (e (e.symm ⟨a, ha_se⟩)).1 = some z.1; rw [Equiv.apply_symm_apply]; exact haz
          · rw [hsf']; simp only [e, Equiv.apply_symm_apply]; exact Or.inl hq'a

end

end MinorDecomp
