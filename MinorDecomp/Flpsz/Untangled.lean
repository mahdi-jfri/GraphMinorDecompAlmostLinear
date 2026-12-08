/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MinorDecomp.Flpsz.UntangledRoute
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import MinorDecomp.Wram.FastArithHook

/-!
# Section 11.4 of `[FLPSZ]`: Untangled Frames and Lemma 11.6

This file formalizes Definitions 11.15–11.19 and **Lemma 11.6** (`lem:untangledFrame`) of `[FLPSZ]`
(Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi, *Hitting Topological Minors is FPT*,
`arXiv:1904.02944v2`):

* **Part 1 (Definitions 11.15–11.19)**:
  - `Workspace.diskVerts` (`U_ℓ = ⋃_{t ≤ ℓ} Frame[t]`),
  - `FlpszInstance.diskFlaps` (`𝒢_ℓ`), `FlpszInstance.diskExtVerts`, `starG` (`G*_ℓ`),
  - `FlpszInstance.IsDiskSeg` (`ℓ`-segment, Def. 11.16),
  - `FlpszInstance.IsDanglingDiskSeg` (`ℓ`-dangling segment, Def. 11.17, with maximality
    `a = 0` or `b = w.length`),
  - `FlpszInstance.IsUsedNoose` (Def. 11.18),
  - `FlpszInstance.IsWitnessUntangled` and `FlpszInstance.IsUntangled` (`(ℓ, η)`-untangled, Def. 11.19).
* **Part 2 (`FlpszInstance.expand_plane_path_to_G_sublist`)**:
  Order-preserving simple-path flap expansion from `I.D.plane` to `I.G.graph` satisfying
  `List.Sublist (I.repWalk Y_G).support Y.support` (reused in Lemma 11.6, Lemma 13.1, and Lemmas 13.3–13.4).
* **Part 3 (Segment classification & quadrant rerouting assembly)**:
  For a good witness from Lemma 11.4, every `(ℓ, d₁)`-annulus segment hitting `Frame[ℓ - d₃ .. ℓ + d₃]`
  is a full crossing between `Frame[ℓ - d₁]` and `Frame[ℓ + d₁]` (at most `β` per quadrant, total
  `≤ 4β = η`). Applying `Workspace.reroute_quadrant_crossings` in each quadrant yields pairwise
  disjoint simple paths `Y_seg` inside `W.strictBandVerts ℓ d₁` that avoid all untouched vertices
  of `M₁'`, each crossing `Frame[ℓ]` in a single contiguous interval inside a distinct left/right noose.
* **Part 4 (Multi-segment splicing & `FlpszInstance.lemma_11_6_witness` / `FlpszInstance.lemma_11_6`)**:
  Splices the flap-expanded internal subpaths `Y_{G, seg}` (`a + 1 .. b - 1`) into
  each edge walk of `M₁`, verifying `IsWitnessUntangled W ℓ η M₂` and exterior preservation outside
  `I.extRegion (W.frameBandVerts ℓ d)`.
-/

namespace MinorDecomp

/-! ## Part 1: Disk Subgraphs and Untangled Frames (Definitions 11.15–11.19) -/

@[expose] public section

namespace Workspace

open Classical in
/-- `U_ℓ = ⋃_{0 ≤ t ≤ ℓ} Frame[t]` in `Γ` (`[FLPSZ, Definition 11.15]`, p. 60). -/
noncomputable def diskVerts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q)) (ℓ : ℕ) :
    Finset ℕ :=
  (Finset.range (ℓ + 1)).biUnion fun t => W.frameVerts t

end Workspace

namespace FlpszInstance

open Classical in
/-- Flaps `𝒢_ℓ = {F ∈ I.D.flaps | V(F) ∩ V(G₀) ⊆ U_ℓ}` enclosed in the `ℓ`-disk
(`[FLPSZ, Definition 11.15]`, p. 60). -/
noncomputable def diskFlaps (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ : ℕ) : List FinSimpleGraph :=
  I.D.flaps.filter fun F => decide (I.D.ports F ⊆ W.diskVerts ℓ)

open Classical in
/-- The vertex set `U_ℓ ∪ ⋃_{F ∈ 𝒢_ℓ} V(F)` of `G̃_ℓ` and `G*_ℓ`
(`[FLPSZ, Definition 11.15]`, p. 60). -/
noncomputable def diskExtVerts (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ : ℕ) : Finset ℕ :=
  W.diskVerts ℓ ∪ (I.diskFlaps W ℓ).foldr (fun F acc => F.verts ∪ acc) ∅

open Classical in
/-- `G*_ℓ`: the subgraph of `I.G.graph` induced by `I.diskExtVerts W ℓ`
(`[FLPSZ, Definition 11.15]`, p. 60). -/
noncomputable def starG (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ : ℕ) : FinSimpleGraph :=
  I.G.graph.induce (I.diskExtVerts W ℓ)

/-- `ℓ`-interior segment (disk segment) of a representation witness `M'`
(`[FLPSZ, Definition 11.16]`). -/
def IsDiskSeg (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q)) (ℓ : ℕ)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  1 ≤ ℓ ∧
  ∃ hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2,
    let w := M'.varphi e.1 e.2 hp.1 hp.2
    ∃ (hab : a < b) (hb : b ≤ w.length),
      (∃ (p_u p_v : Fin (2 * q) × Fin (2 * q)),
        Workspace.inFrame q ℓ p_u.1 p_u.2 ∧
        Workspace.inFrame q ℓ p_v.1 p_v.2 ∧
        p_u ≠ p_v ∧
        ∃ a' b' : ℕ, a ≤ a' ∧ a' + 1 < b' ∧ b' ≤ b ∧
          (∀ k (hk : k ≤ w.length), a ≤ k → k ≤ a' →
            w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell p_u.1 p_u.2) ∧
          (∀ k (hk : k ≤ w.length), a' < k → k < b' →
            w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1)) ∧
          (∀ k (hk : k ≤ w.length), b' ≤ k → k ≤ b →
            w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell p_v.1 p_v.2)) ∧
      (∃ ha0 : 0 < a, w.support[a - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ) ∧
      (∃ hbl : b < w.length, w.support[b + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ)

/-- `ℓ`-dangling disk segment of a representation witness `M'`
(`[FLPSZ, Definition 11.17]`, with maximality and apex
termination `b = w.length ∨ w[b + 1] ∈ I.A` / `a = 0 ∨ w[a - 1] ∈ I.A`). -/
def IsDanglingDiskSeg (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q)) (ℓ : ℕ)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (e : ℕ × ℕ) (a b : ℕ) : Prop :=
  1 ≤ ℓ ∧
  ∃ hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2,
    let w := M'.varphi e.1 e.2 hp.1 hp.2
    ∃ (hab : a < b) (hb : b ≤ w.length),
      ((b = w.length ∨ ∃ hbl : b < w.length,
          w.support[b + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.A) ∧
        (∃ ha0 : 0 < a, w.support[a - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ) ∧
        ∃ (p_u : Fin (2 * q) × Fin (2 * q)),
          Workspace.inFrame q ℓ p_u.1 p_u.2 ∧
          ∃ a' : ℕ, a ≤ a' ∧ a' < b ∧
            (∀ k (hk : k ≤ w.length), a ≤ k → k ≤ a' →
              w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell p_u.1 p_u.2) ∧
            (∀ k (hk : k ≤ w.length), a' < k → k ≤ b →
              w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1))) ∨
      ((a = 0 ∨ ∃ ha0 : 0 < a,
          w.support[a - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.A) ∧
        (∃ hbl : b < w.length, w.support[b + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ) ∧
        ∃ (p_v : Fin (2 * q) × Fin (2 * q)),
          Workspace.inFrame q ℓ p_v.1 p_v.2 ∧
          ∃ b' : ℕ, a < b' ∧ b' ≤ b ∧
            (∀ k (hk : k ≤ w.length), a ≤ k → k < b' →
              w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1)) ∧
            (∀ k (hk : k ≤ w.length), b' ≤ k → k ≤ b →
              w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell p_v.1 p_v.2))

/-- A noose `(i, j)` of `W` is *used* by a representation witness `M'`
(`[FLPSZ, Definition 11.18]`). -/
def IsUsedNoose (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) (i j : Fin (2 * q)) : Prop :=
  ∃ (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v),
    ∃ x ∈ (M'.varphi u v huv hadj).support, x ∈ W.cell i j

open Classical in
/-- The finite set of nooses in `Frame[ℓ]` used by `M'`. -/
noncomputable def usedFrameNooses (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ : ℕ) {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) :
    Finset (Fin (2 * q) × Fin (2 * q)) :=
  (Finset.univ : Finset (Fin (2 * q) × Fin (2 * q))).filter fun p =>
    Workspace.inFrame q ℓ p.1 p.2 ∧ I.IsUsedNoose W M' p.1 p.2

/-- A single witness `M` is `(ℓ, η)`-untangled (`[FLPSZ, Definition 11.19]`). -/
def IsWitnessUntangled (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ η : ℕ) {H : RootedGraph} (M : RootedTopoMinor H I.G) : Prop :=
  let M' := I.repWitness M
  I.IsWitnessTermFree W ℓ 3 M ∧
  (I.usedFrameNooses W ℓ M').card ≤ η ∧
  (∀ i j : Fin (2 * q), Workspace.inFrame q ℓ i j → I.IsUsedNoose W M' i j →
    Workspace.frameSide q ℓ i j = .left ∨ Workspace.frameSide q ℓ i j = .right) ∧
  (∀ (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v)
     (k : ℕ) (hk : k ≤ (M'.varphi u v huv hadj).length),
    (M'.varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ →
    ∃ a b : ℕ, a ≤ k ∧ k ≤ b ∧
      (I.IsDiskSeg W ℓ M' (u, v) a b ∨ I.IsDanglingDiskSeg W ℓ M' (u, v) a b)) ∧
  (∀ (i j : Fin (2 * q)), Workspace.inFrame q ℓ i j →
    ∀ (e₁ e₂ : ℕ × ℕ) (a₁ b₁ a₂ b₂ : ℕ),
      (I.IsDiskSeg W ℓ M' e₁ a₁ b₁ ∨ I.IsDanglingDiskSeg W ℓ M' e₁ a₁ b₁) →
      (I.IsDiskSeg W ℓ M' e₂ a₂ b₂ ∨ I.IsDanglingDiskSeg W ℓ M' e₂ a₂ b₂) →
      (∃ (hp₁ : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2) (k₁ : ℕ)
         (hk₁ : k₁ ≤ (M'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).length),
        a₁ ≤ k₁ ∧ k₁ ≤ b₁ ∧
        (M'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j) →
      (∃ (hp₂ : e₂.1 < e₂.2 ∧ H.graph.adj.Adj e₂.1 e₂.2) (k₂ : ℕ)
         (hk₂ : k₂ ≤ (M'.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).length),
        a₂ ≤ k₂ ∧ k₂ ≤ b₂ ∧
        (M'.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j) →
      e₁ = e₂ ∧ a₁ = a₂ ∧ b₁ = b₂)

/-- A folio solution `S` is `(ℓ, η)`-untangled (`[FLPSZ, Definition 11.19]`). -/
def IsUntangled (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ η : ℕ) (S : FolioSolution I) : Prop :=
  ∀ H (hH : InDeltaFolio I.δ_star I.G H), I.IsWitnessUntangled W ℓ η (S H hH)

end FlpszInstance

end

/-! ## Basic disk & frame helper lemmas -/

namespace Workspace

public theorem mem_diskVerts_iff {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    (ℓ v : ℕ) :
    v ∈ W.diskVerts ℓ ↔ ∃ t, t ≤ ℓ ∧ v ∈ W.frameVerts t := by
  classical
  simp only [diskVerts, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

public theorem diskVerts_mono {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) : W.diskVerts ℓ₁ ⊆ W.diskVerts ℓ₂ := by
  intro v hv
  rcases (W.mem_diskVerts_iff ℓ₁ v).mp hv with ⟨t, ht, hvt⟩
  exact (W.mem_diskVerts_iff ℓ₂ v).mpr ⟨t, by omega, hvt⟩

public theorem diskVerts_sub_verts {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q)) (ℓ : ℕ) :
    W.diskVerts ℓ ⊆ W.verts := by
  intro v hv
  rcases (W.mem_diskVerts_iff ℓ v).mp hv with ⟨t, _, hvt⟩
  rcases (W.mem_frameVerts_iff t v).mp hvt with ⟨i, j, _, hij⟩
  exact W.cell_sub_verts i j hij

/-- Every cell `(i, j)` of a `2q`-workspace belongs to a unique frame `t < q`. -/
public theorem exists_inFrame_of_cell (q : ℕ) (i j : Fin (2 * q)) :
    ∃ t : ℕ, inFrame q t i j := by
  have hi := i.2; have hj := j.2
  by_cases hiq : i.1 < q <;> by_cases hjq : j.1 < q
  · by_cases hle : q - 1 - i.1 ≤ q - 1 - j.1
    · exact ⟨q - 1 - j.1, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
    · exact ⟨q - 1 - i.1, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · by_cases hle : q - 1 - i.1 ≤ j.1 - q
    · exact ⟨j.1 - q, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
    · exact ⟨q - 1 - i.1, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · by_cases hle : i.1 - q ≤ q - 1 - j.1
    · exact ⟨q - 1 - j.1, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
    · exact ⟨i.1 - q, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  · by_cases hle : i.1 - q ≤ j.1 - q
    · exact ⟨j.1 - q, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
    · exact ⟨i.1 - q, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩

/-- Every edge of `Γ` inside `W.verts` changes frame index by at most `1`. -/
public theorem frame_step_le_one {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ (2 * q))
    {t₁ t₂ u v : ℕ} (hu : u ∈ W.frameVerts t₁) (hv : v ∈ W.frameVerts t₂)
    (hadj : Γ.adj.Adj u v) : t₁ ≤ t₂ + 1 ∧ t₂ ≤ t₁ + 1 := by
  rcases (W.mem_frameVerts_iff t₁ u).mp hu with ⟨i₁, j₁, hf₁, hcu⟩
  rcases (W.mem_frameVerts_iff t₂ v).mp hv with ⟨i₂, j₂, hf₂, hcv⟩
  rcases W.observation_10_1 i₁ j₁ hcu hadj with ⟨i', j', hv', hdi, hdj⟩ | ⟨_, hnotW⟩
  · have heq : (i', j') = (i₂, j₂) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hv' hcv
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases hf₁ with ⟨ht1, c1⟩; rcases hf₂ with ⟨ht2, c2⟩
    rcases c1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      rcases c2 with ⟨d, e, f⟩ | ⟨d, e, f⟩ | ⟨d, e, f⟩ | ⟨d, e, f⟩ <;> omega
  · exact absurd (W.cell_sub_verts i₂ j₂ hcv) hnotW

/-- Discrete intermediate value theorem on frame indices along any `Γ`-walk inside `W.verts`. -/
public theorem plane_walk_hits_frame_between {Γ : PlaneGraph} {q : ℕ}
    (W : Workspace Γ (2 * q)) {u v : ℕ} (w : Γ.adj.Walk u v)
    (hw_W : ∀ x ∈ w.support, x ∈ W.verts)
    {t₁ t₂ t : ℕ} (hu : u ∈ W.frameVerts t₁) (hv : v ∈ W.frameVerts t₂)
    (ht : (t₁ ≤ t ∧ t ≤ t₂) ∨ (t₂ ≤ t ∧ t ≤ t₁)) :
    ∃ (k : ℕ) (hk : k ≤ w.length),
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts t := by
  induction w generalizing t₁ with
  | nil =>
    have hteq : t₁ = t₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (W.frameVerts_disjoint hne) hu hv
    have : t = t₁ := by omega
    subst this
    exact ⟨0, le_rfl, hu⟩
  | @cons a b c hab rest ih =>
    by_cases hta : t = t₁
    · subst hta; exact ⟨0, Nat.zero_le _, hu⟩
    · have hbW : b ∈ W.verts := hw_W b (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ rest.start_mem_support)
      rcases (W.mem_verts_iff b).mp hbW with ⟨ib, jb, hcb⟩
      obtain ⟨tb, hfb⟩ := exists_inFrame_of_cell q ib jb
      have hb_fr : b ∈ W.frameVerts tb := (W.mem_frameVerts_iff tb b).mpr ⟨ib, jb, hfb, hcb⟩
      have hstep := W.frame_step_le_one hu hb_fr hab
      obtain ⟨k, hk, hk_fr⟩ := ih (fun x hx => hw_W x (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hx))
        (t₁ := tb) hb_fr hv (by omega)
      exact ⟨k + 1, by simp; omega, by simpa only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ] using hk_fr⟩

end Workspace

namespace FlpszInstance

private theorem mem_foldr_union_iff {L : List FinSimpleGraph} {v : ℕ} :
    v ∈ L.foldr (fun F acc => F.verts ∪ acc) ∅ ↔ ∃ F ∈ L, v ∈ F.verts := by
  induction L with
  | nil => simp
  | cons F rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨F', hF', hv⟩)
      · exact ⟨F, Or.inl rfl, h⟩
      · exact ⟨F', Or.inr hF', hv⟩
    · rintro ⟨F', rfl | hF', hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨F', hF', hv⟩

public theorem mem_diskExtVerts_iff (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ v : ℕ) :
    v ∈ I.diskExtVerts W ℓ ↔
      v ∈ W.diskVerts ℓ ∨ ∃ F ∈ I.D.flaps, I.D.ports F ⊆ W.diskVerts ℓ ∧ v ∈ F.verts := by
  classical
  simp only [diskExtVerts, diskFlaps, Finset.mem_union, mem_foldr_union_iff, List.mem_filter,
    decide_eq_true_eq, and_assoc]

public theorem diskExtVerts_mono (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) : I.diskExtVerts W ℓ₁ ⊆ I.diskExtVerts W ℓ₂ := by
  intro v hv
  rcases (I.mem_diskExtVerts_iff W ℓ₁ v).mp hv with h1 | ⟨F, hF, hsub, hvF⟩
  · exact (I.mem_diskExtVerts_iff W ℓ₂ v).mpr (Or.inl (W.diskVerts_mono h h1))
  · exact (I.mem_diskExtVerts_iff W ℓ₂ v).mpr (Or.inr ⟨F, hF, hsub.trans (W.diskVerts_mono h), hvF⟩)

public theorem mem_diskExtVerts_of_mem_G0 (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ v : ℕ} (hvG0 : v ∈ I.D.G0.verts) :
    v ∈ I.diskExtVerts W ℓ ↔ v ∈ W.diskVerts ℓ := by
  rw [I.mem_diskExtVerts_iff]
  constructor
  · rintro (h | ⟨F, _, hsub, hvF⟩)
    · exact h
    · exact hsub (Finset.mem_inter.mpr ⟨hvF, hvG0⟩)
  · exact Or.inl

public theorem diskExtVerts_disjoint_A (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ : ℕ) {x : ℕ} :
    x ∈ I.diskExtVerts W ℓ ∩ I.A → False := by
  intro hx
  rcases Finset.mem_inter.mp hx with ⟨hxD, hxA⟩
  rcases (I.mem_diskExtVerts_iff W ℓ x).mp hxD with hxW | ⟨F, hF, _, hxF⟩
  · have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts ℓ hxW)
    have hxB' : x ∈ I.B'.verts := I.Bstar_verts ▸ I.D.G0_sub.1 hxG0
    have hxGA : x ∈ (I.G.graph.deleteVerts I.A).verts := I.sep.2.2.1.symm ▸ Finset.mem_union_right _ hxB'
    exact (FinSimpleGraph.mem_deleteVerts_verts.mp hxGA).2 hxA
  · exact (I.flap_verts_sub_G hF hxF).2 hxA

public theorem isWitnessTermFree_of_le (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d d' : ℕ} (hdd : d' ≤ d)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d M) : I.IsWitnessTermFree W ℓ d' M := by
  have hsub : I.extRegion (W.frameBandVerts ℓ d') ⊆ I.extRegion (W.frameBandVerts ℓ d) := by
    have hb : W.frameBandVerts ℓ d' ⊆ W.frameBandVerts ℓ d := by
      intro v hv
      rcases (W.mem_frameBandVerts_iff ℓ d' v).mp hv with ⟨t, h1, h2, hvt⟩
      exact (W.mem_frameBandVerts_iff ℓ d v).mpr ⟨t, by omega, by omega, hvt⟩
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · exact Finset.mem_union_left _ (hb h1)
    · refine Finset.mem_union_right _ (mem_foldr_union_iff.mpr ?_)
      obtain ⟨F, hF, hvF⟩ := mem_foldr_union_iff.mp h2
      rcases List.mem_filter.mp hF with ⟨hF_in, hne⟩
      rw [decide_eq_true_eq] at hne
      obtain ⟨w, hw⟩ := hne
      refine ⟨F, List.mem_filter.mpr ⟨hF_in, decide_eq_true ⟨w, Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp hw).1, hb (Finset.mem_inter.mp hw).2⟩⟩⟩, hvF⟩
  exact ⟨fun x hx hmem => htf.1 x hx (hsub hmem), fun a ha x hx => htf.2 a ha x (hsub hx)⟩

private theorem flap_eq_of_mem_interior (I : FlpszInstance)
    {F₁ F₂ : FinSimpleGraph} (hF₁ : F₁ ∈ I.D.flaps) (hF₂ : F₂ ∈ I.D.flaps)
    {x : ℕ} (hx₁ : x ∈ I.D.interior F₁) (hx₂ : x ∈ I.D.interior F₂) : F₁ = F₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hF₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hF₂
  by_cases hij : (⟨i, hi⟩ : Fin I.D.flaps.length) = ⟨j, hj⟩
  · cases hij; rfl
  · exfalso
    have hxG0 := I.D.flaps_inter_G0 ⟨i, hi⟩ ⟨j, hj⟩ hij
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx₁).1, (Finset.mem_sdiff.mp hx₂).1⟩)
    exact (Finset.mem_sdiff.mp hx₁).2 hxG0

/-! ## Part 2: Order-Preserving Simple-Path Flap Expansion (`expand_plane_path_to_G_sublist`) -/

/-- Expand any simple path `Y` in `I.D.plane` (staying in `W.verts`) into a **simple path** `Y_G`
in `I.G.graph` such that:
1. `Y_G.IsPath`,
2. Every vertex of `Y_G` is either in `Y.support` or in `I.D.interior F` for a flap `F` having two
   distinct ports in `Y.support`,
3. `Y_G` avoids `I.A`,
4. `List.Sublist (I.repWalk Y_G).support Y.support` (order-preserving sublist!),
5. Every edge of `I.repWalk Y_G` is an edge of `I.D.plane`. -/

private theorem walk_eq_two_of_support_sub {V : Type*} {G : SimpleGraph V} {a z : V}
    (hne : a ≠ z) (w : G.Walk a z) (hp : w.IsPath) (hsub : ∀ x ∈ w.support, x = a ∨ x = z) :
    w.support = [a, z] ∧ w.edges = [s(a, z)] := by
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ w1 _ h1 tail =>
    have hnd := hp.support_nodup
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    cases tail with
    | nil => exact ⟨rfl, rfl⟩
    | @cons _ w2 _ h2 tail2 =>
      exfalso
      have hw1_in : w1 ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 tail2)).support := by simp
      have hw2_in : w2 ∈ (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 tail2)).support := by simp
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hw1_eq : w1 = z := (hsub w1 hw1_in).resolve_left (fun h => hnd.1 (h ▸ List.mem_cons_self))
      rcases hsub w2 hw2_in with rfl | rfl
      · exact hnd.1 (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      · exact hnd.2.1 (hw1_eq.symm ▸ SimpleGraph.Walk.start_mem_support _)

public theorem expand_plane_path_to_G_sublist (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {u v : ℕ} (Y : I.D.plane.adj.Walk u v)
    (hY_path : Y.IsPath) (hY_W : ∀ x ∈ Y.support, x ∈ W.verts) :
    ∃ Y_G : I.G.graph.adj.Walk u v,
      Y_G.IsPath ∧
      (∀ x ∈ Y_G.support, x ∈ Y.support ∨
        ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
          ∃ a b : ℕ, a ≠ b ∧ a ∈ Y.support ∧ b ∈ Y.support ∧ a ∈ I.D.ports F ∧ b ∈ I.D.ports F) ∧
      (∀ x ∈ Y_G.support, x ∉ I.A) ∧
      List.Sublist (I.repWalk Y_G).support Y.support ∧
      (∀ x y, s(x, y) ∈ (I.repWalk Y_G).edges → I.D.plane.adj.Adj x y) := by
  classical
  suffices ∀ (n : ℕ) {a b : ℕ} (P : I.D.plane.adj.Walk a b),
      P.length = n → P.IsPath → (∀ x ∈ P.support, x ∈ W.verts) →
      ∃ P_G : I.G.graph.adj.Walk a b,
        P_G.IsPath ∧
        (∀ x ∈ P_G.support, x ∈ P.support ∨
          ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
            ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁ ∈ P.support ∧ p₂ ∈ P.support ∧
              p₁ ∈ I.D.ports F ∧ p₂ ∈ I.D.ports F) ∧
        (∀ x ∈ P_G.support, x ∉ I.A) ∧
        List.Sublist (I.repWalk P_G).support P.support ∧
        (∀ x y, s(x, y) ∈ (I.repWalk P_G).edges → I.D.plane.adj.Adj x y) from
    this Y.length Y rfl hY_path hY_W
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b P hlen hP_path hP_W
    cases P with
    | nil =>
      have hrep_nil : I.repWalk (.nil : I.G.graph.adj.Walk a a) = .nil := by
        have hp := (I.repWalk_props (.nil : I.G.graph.adj.Walk a a)).2.2.1 SimpleGraph.Walk.IsPath.nil
        generalize hw : I.repWalk (.nil : I.G.graph.adj.Walk a a) = w at hp
        cases w with
        | nil => rfl
        | cons h rest =>
          exfalso
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 rest.end_mem_support
      refine ⟨.nil, SimpleGraph.Walk.IsPath.nil, fun x hx => Or.inl hx, fun x hx => ?_,
        by rw [hrep_nil]; exact List.Sublist.refl _,
        fun x y hxy => by rw [hrep_nil] at hxy; simp at hxy⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ (I.plane_verts_sub_G (W.verts_sub (hP_W a (by simp)))).2
    | @cons a c b hac rest =>
      have haW : a ∈ W.verts := hP_W a (by simp)
      have haG0 : a ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub haW
      have haA : a ∉ I.A := (I.plane_verts_sub_G (W.verts_sub haW)).2
      have hnd := hP_path.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hrest_path : rest.IsPath := SimpleGraph.Walk.IsPath.mk' hnd.2
      have hrest_W : ∀ x ∈ rest.support, x ∈ W.verts := fun x hx => hP_W x (List.mem_cons_of_mem _ hx)
      let S := (Finset.range (rest.length + 1)).filter fun j =>
        ∃ hj : j ≤ rest.length, ∃ F ∈ I.D.flaps,
          a ∈ I.D.ports F ∧ rest.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F
      by_cases hS_ne : S.Nonempty
      · let j_max := S.max' hS_ne
        have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
        obtain ⟨hj_le, F0, hF0, haP0, hzP0⟩ := hj_mem.2
        set z := rest.support[j_max]'(by rw [SimpleGraph.Walk.length_support]; omega)
        have hz_rest : z ∈ rest.support := List.getElem_mem _
        have haz_ne : a ≠ z := fun h => hnd.1 (h ▸ hz_rest)
        have haz_plane : I.D.plane.adj.Adj a z := I.flap_ports_adj hF0 haP0 hzP0 haz_ne
        have hzW : z ∈ W.verts := hrest_W z hz_rest
        have hzG0 : z ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub hzW
        obtain ⟨m_raw, hm_raw_v, hm_raw_A⟩ := I.expand_plane_walk_to_G W (.cons haz_plane .nil) (fun x hx => by
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl; exact haW; exact hzW)
        let m : I.G.graph.adj.Walk a z := m_raw.toPath.1
        have hm_path : m.IsPath := m_raw.toPath.2
        have hm_v : ∀ x ∈ m.support, x = a ∨ x = z ∨
            ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧ a ∈ I.D.ports F ∧ z ∈ I.D.ports F := by
          intro x hx
          rcases hm_raw_v x (SimpleGraph.Walk.support_toPath_subset_support m_raw hx) with hx_e | ⟨F, hF, hxI, p₁, p₂, hpne, hp1, hp2, hP1, hP2⟩
          · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx_e
            rcases hx_e with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
          · right; right
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
            rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl
            · exact absurd rfl hpne
            · exact ⟨F, hF, hxI, hP1, hP2⟩
            · exact ⟨F, hF, hxI, hP2, hP1⟩
            · exact absurd rfl hpne
        have hm_A : ∀ x ∈ m.support, x ∉ I.A := fun x hx =>
          hm_raw_A x (SimpleGraph.Walk.support_toPath_subset_support m_raw hx)
        have hrepm_two : (I.repWalk m).support = [a, z] ∧ (I.repWalk m).edges = [s(a, z)] := by
          have hrp := I.repWalk_props m
          refine walk_eq_two_of_support_sub haz_ne (I.repWalk m) (hrp.2.2.1 hm_path) fun x hx => ?_
          rcases hm_v x (hrp.1 x hx) with rfl | rfl | ⟨F, hF, hxI, _, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd hxI (hrp.2.2.2.2 F hF hm_path (fun h => (Finset.mem_sdiff.mp h).2 haG0)
              (fun h => (Finset.mem_sdiff.mp h).2 hzG0)
              (fun u' hu' _ _ he => hm_A u' (m.fst_mem_support_of_mem_edges he) hu') x hx)
        have hrepm_supp : (I.repWalk m).support = [a, z] := hrepm_two.1
        have hrepm_edges : ∀ x y, s(x, y) ∈ (I.repWalk m).edges → I.D.plane.adj.Adj x y := by
          intro x y hxy
          rw [hrepm_two.2, List.mem_singleton] at hxy
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact haz_plane
          · exact haz_plane.symm
        set sl := walkSlice rest j_max rest.length hj_le le_rfl
        let rest_suf : I.D.plane.adj.Walk z b :=
          sl.2.2.copy (walkSlice_fst rest j_max rest.length hj_le le_rfl)
            ((walkSlice_snd rest j_max rest.length hj_le le_rfl).trans (walk_support_last rest))
        have hrest_suf_len : rest_suf.length < n := by
          simp only [rest_suf, SimpleGraph.Walk.length_copy, sl]
          rw [walkSlice_len]; simp at hlen; omega
        have hrest_suf_path : rest_suf.IsPath := SimpleGraph.Walk.IsPath.mk' (by
          simpa [rest_suf, SimpleGraph.Walk.support_copy] using
            (walkSlice_isPath rest j_max rest.length hj_le le_rfl hrest_path).support_nodup)
        have hrest_suf_sub_rest : ∀ x ∈ rest_suf.support, x ∈ rest.support := by
          intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
          obtain ⟨k, _, _, _, rfl⟩ := (mem_walkSlice_support_iff rest j_max rest.length hj_le le_rfl x).mp hx
          exact List.getElem_mem _
        have hrest_suf_sublist : List.Sublist rest_suf.support rest.support := by
          have hdrop : rest_suf.support = rest.support.drop j_max := by
            refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
            · rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, walkSlice_len,
                List.length_drop, SimpleGraph.Walk.length_support]; omega
            · rw [List.getElem_drop]
              have hl := walkSlice_len rest j_max rest.length hj_le le_rfl
              have hcopy : rest_suf.support[i]'hi1 = sl.2.2.support[i]'(by rw [SimpleGraph.Walk.length_support, hl]; rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, hl] at hi1; omega) := by
                simp only [rest_suf, SimpleGraph.Walk.support_copy]
              rw [hcopy]
              exact walkSlice_getElem rest j_max rest.length hj_le le_rfl i (by rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_copy, hl] at hi1; omega)
          rw [hdrop]; exact List.drop_sublist _ _
        obtain ⟨suf_G, hsuf_path, hsuf_v, hsuf_A, hsuf_sub, hsuf_edges⟩ :=
          ih rest_suf.length hrest_suf_len rest_suf rfl hrest_suf_path (fun x hx => hrest_W x (hrest_suf_sub_rest x hx))
        have hm_inter_suf : ∀ x, x ∈ m.support → x ∈ suf_G.support → x = z := by
          intro x hxm hxs
          rcases hm_v x hxm with hxa | hxz | ⟨F, hF, hxI, haP, _⟩
          · subst hxa
            exfalso
            rcases hsuf_v x hxs with ha_suf | ⟨F', _, haI', _⟩
            · exact hnd.1 (hrest_suf_sub_rest x ha_suf)
            · exact (Finset.mem_sdiff.mp haI').2 haG0
          · exact hxz
          · exfalso
            rcases hsuf_v x hxs with hx_suf | ⟨F', hF', hxI', p₁, p₂, hpne, hp1, hp2, hP1, hP2⟩
            · exact (Finset.mem_sdiff.mp hxI).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (hrest_W x (hrest_suf_sub_rest x hx_suf)))
            · have hFeq : F = F' := I.flap_eq_of_mem_interior hF hF' hxI hxI'
              subst hFeq
              have hpick : ∃ p, p ≠ z ∧ p ∈ rest_suf.support ∧ p ∈ I.D.ports F := by
                by_cases h1 : p₁ = z
                · exact ⟨p₂, fun h2 => hpne (h1.trans h2.symm), hp2, hP2⟩
                · exact ⟨p₁, h1, hp1, hP1⟩
              obtain ⟨p, hp_nez, hp_suf, hp_P⟩ := hpick
              rw [SimpleGraph.Walk.support_copy] at hp_suf
              obtain ⟨k, hk, hkj, _, rfl⟩ := (mem_walkSlice_support_iff rest j_max rest.length hj_le le_rfl p).mp hp_suf
              have hk_gt : j_max < k := by
                by_contra hle; have hkeq : k = j_max := by omega
                exact hp_nez (by simp [hkeq, z])
              have hk_inS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, F, hF, haP, hp_P⟩
              have := Finset.le_max' S k hk_inS; omega
        refine ⟨m.append suf_G, isPath_append_of_inter_eq m suf_G hm_path hsuf_path hm_inter_suf, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases (SimpleGraph.Walk.mem_support_append_iff m suf_G).mp hx with hxm | hxs
          · rcases hm_v x hxm with rfl | rfl | ⟨F, hF, hxI, haP, hzP⟩
            · exact Or.inl (by simp)
            · exact Or.inl (List.mem_cons_of_mem _ hz_rest)
            · exact Or.inr ⟨F, hF, hxI, a, z, haz_ne, by simp, List.mem_cons_of_mem _ hz_rest, haP, hzP⟩
          · rcases hsuf_v x hxs with hx_s | ⟨F, hF, hxI, p₁, p₂, hpne, hp1, hp2, hP1, hP2⟩
            · exact Or.inl (List.mem_cons_of_mem _ (hrest_suf_sub_rest x hx_s))
            · exact Or.inr ⟨F, hF, hxI, p₁, p₂, hpne,
                List.mem_cons_of_mem _ (hrest_suf_sub_rest p₁ hp1),
                List.mem_cons_of_mem _ (hrest_suf_sub_rest p₂ hp2), hP1, hP2⟩
        · intro x hx
          rcases (SimpleGraph.Walk.mem_support_append_iff m suf_G).mp hx with hxm | hxs
          · exact hm_A x hxm
          · exact hsuf_A x hxs
        · rw [I.repWalk_append_of_mem_G0 m suf_G hzG0, SimpleGraph.Walk.support_append_eq_support_dropLast_append,
            hrepm_supp, SimpleGraph.Walk.support_cons]
          exact List.Sublist.cons_cons a (hsuf_sub.trans hrest_suf_sublist)
        · intro x y hxy
          rw [I.repWalk_append_of_mem_G0 m suf_G hzG0, SimpleGraph.Walk.edges_append, List.mem_append] at hxy
          rcases hxy with h1 | h2
          · exact hrepm_edges x y h1
          · exact hsuf_edges x y h2
      · have hac_G0 : I.D.G0.adj.Adj a c := by
          by_contra hnotG0
          obtain ⟨F, hF, haP, hcP⟩ := I.norm.2.2.2 a c hac hnotG0
          exact hS_ne ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.zero_le _, F, hF, haP,
            by rwa [walk_support_zero rest]⟩⟩
        have hac_Bstar : I.Bstar.adj.Adj a c := I.D.G0_sub.2 hac_G0
        have hac_B' : I.B'.adj.Adj a c := by
          by_contra hnot
          have honC := (I.extra_in_C a c hac_Bstar hnot).1
          exact I.not_mem_A'_of_mem_workspace W haW (Finset.mem_inter.mp ((I.sep_eq_C a).mpr honC)).1
        have hac_G : I.G.graph.adj.Adj a c :=
          (FinSimpleGraph.deleteVerts_adj_iff.mp ((I.sep.2.2.2.1 a c).mpr (Or.inr hac_B'))).1
        obtain ⟨rest_G, hrest_G_path, hrest_G_v, hrest_G_A, hrest_G_sub, hrest_G_edges⟩ :=
          ih rest.length (by simp at hlen; omega) rest rfl hrest_path hrest_W
        have ha_not_restG : a ∉ rest_G.support := by
          intro ha_in
          rcases hrest_G_v a ha_in with ha_r | ⟨F, _, haI, _⟩
          · exact hnd.1 ha_r
          · exact (Finset.mem_sdiff.mp haI).2 haG0
        have hstep_G_path : (SimpleGraph.Walk.cons hac_G rest_G).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
          exact ⟨ha_not_restG, hrest_G_path.support_nodup⟩
        have hcG0 : c ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (hrest_W c rest.start_mem_support)
        have hrep_cons : I.repWalk (SimpleGraph.Walk.cons hac_G rest_G) =
            (I.repWalk (.cons hac_G .nil)).append (I.repWalk rest_G) := by
          have hEq : SimpleGraph.Walk.cons hac_G rest_G =
              (SimpleGraph.Walk.cons hac_G .nil).append rest_G := rfl
          rw [hEq, I.repWalk_append_of_mem_G0 _ _ hcG0]
        have hrep_e_two : (I.repWalk (.cons hac_G .nil)).support = [a, c] ∧ (I.repWalk (.cons hac_G .nil)).edges = [s(a, c)] := by
          have hrp := I.repWalk_props (.cons hac_G .nil)
          exact walk_eq_two_of_support_sub hac_G.ne _ (hrp.2.2.1 (by simp [hac_G.ne])) fun x hx => by
            have := hrp.1 x hx; simp at this; exact this
        refine ⟨.cons hac_G rest_G, hstep_G_path, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact Or.inl (by simp)
          · rcases hrest_G_v x hx with h1 | ⟨F, hF, hxI, p₁, p₂, hpne, hp1, hp2, hP1, hP2⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨F, hF, hxI, p₁, p₂, hpne, List.mem_cons_of_mem _ hp1, List.mem_cons_of_mem _ hp2, hP1, hP2⟩
        · intro x hx
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx; exact haA; exact hrest_G_A x hx
        · rw [hrep_cons, SimpleGraph.Walk.support_append_eq_support_dropLast_append, hrep_e_two.1, SimpleGraph.Walk.support_cons]
          exact List.Sublist.cons_cons a hrest_G_sub
        · intro x y hxy
          rw [hrep_cons, SimpleGraph.Walk.edges_append, hrep_e_two.2, List.mem_append, List.mem_singleton] at hxy
          rcases hxy with h1 | h2
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hac
            · exact hac.symm
          · exact hrest_G_edges x y h2

/-! ## Part 3: Full Crossing Classification and Quadrant Rerouting Assembly -/

private theorem split_G_walk_at_rep_idx_u (I : FlpszInstance) {s t : ℕ}
    (w_G : I.G.graph.adj.Walk s t) (hw_p : w_G.IsPath)
    {idx : ℕ} (hidx : idx ≤ (I.repWalk w_G).length)
    (hxG0 : (I.repWalk w_G).support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    let x := (I.repWalk w_G).support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega)
    ∃ (p : I.G.graph.adj.Walk s x) (q : I.G.graph.adj.Walk x t),
      w_G = p.append q ∧ (I.repWalk p).length = idx ∧
      I.repWalk w_G = (I.repWalk p).append (I.repWalk q) := by
  intro x
  have hx_G : x ∈ w_G.support := (I.repWalk_props w_G).1 x (List.getElem_mem _)
  obtain ⟨p, q, hEq⟩ := walk_split_at_mem w_G hx_G
  have hrep_eq : I.repWalk w_G = (I.repWalk p).append (I.repWalk q) := by
    rw [hEq, I.repWalk_append_of_mem_G0 p q hxG0]
  have hrep_p : (I.repWalk w_G).IsPath := (I.repWalk_props w_G).2.2.1 hw_p
  have hlen_p : (I.repWalk p).length = idx := by
    have hsup_eq : (I.repWalk w_G).support = (I.repWalk p).support.dropLast ++ (I.repWalk q).support := by
      rw [hrep_eq, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
    have hdl : (I.repWalk p).support.dropLast.length = (I.repWalk p).length := by
      rw [List.length_dropLast, SimpleGraph.Walk.length_support]; omega
    have hlp_le : (I.repWalk p).length ≤ (I.repWalk w_G).length := by
      rw [hrep_eq, SimpleGraph.Walk.length_append]; omega
    have hget_lp : (I.repWalk w_G).support[(I.repWalk p).length]'(by rw [SimpleGraph.Walk.length_support]; omega) = x := by
      have h1 : (I.repWalk w_G).support[(I.repWalk p).length]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWalk p).support.dropLast ++ (I.repWalk q).support)[(I.repWalk p).length]'(by
            rw [← hsup_eq, SimpleGraph.Walk.length_support]; omega) := by congr 1
      rw [h1, List.getElem_append_right (by omega)]
      have h0 : (I.repWalk q).support[(I.repWalk p).length - (I.repWalk p).support.dropLast.length]'(by
          rw [SimpleGraph.Walk.length_support]; omega) =
          (I.repWalk q).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) := by congr 1; omega
      rw [h0, walk_support_zero]
    have hinj := List.nodup_iff_injective_getElem.mp hrep_p.support_nodup
    exact Fin.mk.inj (hinj (a₁ := ⟨(I.repWalk p).length, by rw [SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨idx, by rw [SimpleGraph.Walk.length_support]; omega⟩) hget_lp)
  exact ⟨p, q, hEq, hlen_p, hrep_eq⟩

private theorem no_four_in_card_le_three_u {S : Finset ℕ} (hS : S.card ≤ 3)
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : False := by
  have hsub : ({a, b} ∪ {c, d} : Finset ℕ) ⊆ S := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption
  have hdisj : Disjoint ({a, b} : Finset ℕ) {c, d} := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl
  have hc1 := Finset.card_pair hab
  have hc2 := Finset.card_pair hcd
  have hcu := Finset.card_union_of_disjoint hdisj
  have hle := Finset.card_le_card hsub
  omega

private theorem two_ports_of_mem_flap_interior_u (I : FlpszInstance)
    {F : FinSimpleGraph} (hF : F ∈ I.D.flaps)
    {s t : ℕ} (p : I.G.graph.adj.Walk s t) (hp : p.IsPath)
    (hs_not : s ∉ I.D.interior F) (ht_not : t ∉ I.D.interior F)
    (hnoA : ∀ a ∈ I.A, ∀ x ∈ F.verts, s(a, x) ∉ p.edges)
    {x : ℕ} (hx_sup : x ∈ p.support) (hxI : x ∈ I.D.interior F) :
    ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁ ∈ I.D.ports F ∧ p₂ ∈ I.D.ports F ∧
      p₁ ∈ (I.repWalk p).support ∧ p₂ ∈ (I.repWalk p).support := by
  classical
  obtain ⟨ix, hix, hix_eq⟩ := List.mem_iff_getElem.mp hx_sup
  have hlen := SimpleGraph.Walk.length_support p
  have h0_not : p.support[0]'(by omega) ∉ I.D.interior F := by rw [walk_support_zero]; exact hs_not
  have hL_not : p.support[p.length]'(by omega) ∉ I.D.interior F := by rw [walk_support_last]; exact ht_not
  have hix0 : 0 < ix := by
    by_contra h
    exact h0_not (((by congr 1; omega : p.support[0]'(by omega) = p.support[ix]'hix).trans hix_eq).symm ▸ hxI)
  have hixL : ix < p.length := by
    by_contra h
    exact hL_not (((by congr 1; omega : p.support[p.length]'(by omega) = p.support[ix]'hix).trans hix_eq).symm ▸ hxI)
  have hstep_port : ∀ (k : ℕ) (hk : k < p.length) (a b : ℕ),
      ((a = p.support[k]'(by omega) ∧ b = p.support[k + 1]'(by omega)) ∨
       (a = p.support[k + 1]'(by omega) ∧ b = p.support[k]'(by omega))) →
      a ∈ I.D.interior F → b ∉ I.D.interior F → b ∈ I.D.ports F := by
    intro k hk a b hpair haI hbnot
    have hadj : I.G.graph.adj.Adj a b := by
      have hs := walk_step_adj p k hk
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs; exact hs.symm
    have hedge : s(a, b) ∈ p.edges := by
      have hs := (walk_mem_edges_iff p _).mpr ⟨k, hk, rfl⟩
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hs; rwa [Sym2.eq_swap]
    have hbA : b ∉ I.A := fun hbA =>
      hnoA b hbA a (Finset.mem_sdiff.mp haI).1 (by rwa [Sym2.eq_swap])
    have hbF : b ∈ F.verts := (F.adj_verts a b (I.adj_of_mem_flap_interior hF haI hbA hadj)).2
    refine Finset.mem_inter.mpr ⟨hbF, ?_⟩
    by_contra hnotG0; exact hbnot (Finset.mem_sdiff.mpr ⟨hbF, hnotG0⟩)
  let S₁ := (Finset.range ix).filter fun k => ∃ hk : k < p.support.length, p.support[k]'hk ∉ I.D.interior F
  have hS1_ne : S₁.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hix0, by omega, h0_not⟩⟩
  let i₁ := S₁.max' hS1_ne
  rcases Finset.mem_filter.mp (Finset.max'_mem S₁ hS1_ne) with ⟨hi1_r, _, hi1_not⟩
  have hi1_lt : i₁ < ix := Finset.mem_range.mp hi1_r
  have hi1_succ_I : p.support[i₁ + 1]'(by omega) ∈ I.D.interior F := by
    by_contra hnot
    by_cases hmeq : i₁ + 1 = ix
    · exact hnot (((by congr 1 : p.support[i₁ + 1]'(by omega) = p.support[ix]'hix).trans hix_eq).symm ▸ hxI)
    · have := Finset.le_max' S₁ (i₁ + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hnot⟩); omega
  have hp1_port : p.support[i₁]'(by omega) ∈ I.D.ports F :=
    hstep_port i₁ (by omega) _ _ (Or.inr ⟨rfl, rfl⟩) hi1_succ_I hi1_not
  let S₂ := (Finset.Icc (ix + 1) p.length).filter fun k => ∃ hk : k < p.support.length, p.support[k]'hk ∉ I.D.interior F
  have hS2_ne : S₂.Nonempty := ⟨p.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega, hL_not⟩⟩
  let i₂ := S₂.min' hS2_ne
  rcases Finset.mem_filter.mp (Finset.min'_mem S₂ hS2_ne) with ⟨hi2_i, _, hi2_not⟩
  rcases Finset.mem_Icc.mp hi2_i with ⟨hi2_ge, hi2_le⟩
  have hi2_prev_I : p.support[i₂ - 1]'(by omega) ∈ I.D.interior F := by
    by_contra hnot
    by_cases hmeq : i₂ - 1 = ix
    · exact hnot (((by congr 1 : p.support[i₂ - 1]'(by omega) = p.support[ix]'hix).trans hix_eq).symm ▸ hxI)
    · have := Finset.min'_le S₂ (i₂ - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hnot⟩); omega
  have hp2_port : p.support[i₂]'(by omega) ∈ I.D.ports F :=
    hstep_port (i₂ - 1) (by omega) _ _ (Or.inl ⟨rfl, by congr 1; omega⟩) hi2_prev_I hi2_not
  have hne : p.support[i₁]'(by omega) ≠ p.support[i₂]'(by omega) := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hp.support_nodup
    have := Fin.mk.inj (hinj (a₁ := ⟨i₁, by omega⟩) (a₂ := ⟨i₂, by omega⟩) heq); omega
  exact ⟨p.support[i₁]'(by omega), p.support[i₂]'(by omega), hne, hp1_port, hp2_port,
    (I.repWalk_props p).2.1 _ (List.getElem_mem _) (Finset.mem_inter.mp hp1_port).2,
    (I.repWalk_props p).2.1 _ (List.getElem_mem _) (Finset.mem_inter.mp hp2_port).2⟩

/-- Structure holding a single quadrant-rerouted full crossing `(e, (a, b))` and its rerouted plane
and `G`-paths. -/
private structure ReroutedCrossing (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₃ α : ℕ) {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph) where
  e : ℕ × ℕ
  hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2
  a : ℕ
  b : ℕ
  hab2 : a + 2 ≤ b
  hb : b ≤ (M'.varphi e.1 e.2 hp.1 hp.2).length
  y : Workspace.Quadrant
  row : Fin (2 * q)
  col : Fin (2 * q)
  hcol_eq : col.1 = Workspace.quadrantFrameCol q ℓ y
  hnoose_fr : Workspace.inFrame q ℓ row col
  hnoose_quad : Workspace.inQuadrant q y row col
  hnoose_side : Workspace.frameSide q ℓ row col = .left ∨ Workspace.frameSide q ℓ row col = .right
  hends_opp :
    ((M'.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∧
     (M'.varphi e.1 e.2 hp.1 hp.2).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁)) ∨
    ((M'.varphi e.1 e.2 hp.1 hp.2).support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁) ∧
     (M'.varphi e.1 e.2 hp.1 hp.2).support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁))
  horig_int : ∀ k (hk : k ≤ (M'.varphi e.1 e.2 hp.1 hp.2).length), a < k → k < b →
    (M'.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁
  Y : I.D.plane.adj.Walk
    ((M'.varphi e.1 e.2 hp.1 hp.2).support[a + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
    ((M'.varphi e.1 e.2 hp.1 hp.2).support[b - 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
  hY_path : Y.IsPath
  hY_band : ∀ x ∈ Y.support, x ∈ W.strictBandVerts ℓ d₁ ∧
    ∃ r c : Fin (2 * q), Workspace.inQuadrant q y r c ∧ x ∈ W.cell r c
  hY_fr_cont : ∃ (p₁ p₂ : ℕ) (_ : p₁ ≤ p₂) (_ : p₂ ≤ Y.length),
    (∀ k (hk : k ≤ Y.length),
      Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ p₁ ≤ k ∧ k ≤ p₂) ∧
    (∀ k (hk : k ≤ Y.length), p₁ ≤ k → k ≤ p₂ →
      Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell row col)
  /-- Property 7 of `reroute_quadrant_crossings` + vacancy: every vertex of `Y` is either internal
  to `w[a..b]`, in `W.frameBandVerts ℓ d₃`, or outside `M'.realization.verts`. -/
  hY_prop7 : ∀ x ∈ Y.support,
    (∃ (k : ℕ) (hk : k ≤ (M'.varphi e.1 e.2 hp.1 hp.2).length), a < k ∧ k < b ∧
      (M'.varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
    x ∈ W.frameBandVerts ℓ d₃ ∨
    x ∉ M'.realization.verts
  Y_G : I.G.graph.adj.Walk
    ((M'.varphi e.1 e.2 hp.1 hp.2).support[a + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
    ((M'.varphi e.1 e.2 hp.1 hp.2).support[b - 1]'(by rw [SimpleGraph.Walk.length_support]; omega))
  hYG_path : Y_G.IsPath
  hYG_v : ∀ x ∈ Y_G.support, x ∈ Y.support ∨
    ∃ F ∈ I.D.flaps, x ∈ I.D.interior F ∧
      ∃ p₁ p₂ : ℕ, p₁ ≠ p₂ ∧ p₁ ∈ Y.support ∧ p₂ ∈ Y.support ∧ p₁ ∈ I.D.ports F ∧ p₂ ∈ I.D.ports F
  hYG_A : ∀ x ∈ Y_G.support, x ∉ I.A
  hYG_sublist : List.Sublist (I.repWalk Y_G).support Y.support
  hYG_rep_edges : ∀ u v, s(u, v) ∈ (I.repWalk Y_G).edges → I.D.plane.adj.Adj u v

/-- Every full crossing `seg = (e, (a, b))` of a good witness `M₁` lies in a unique quadrant `y`
and has `≤ β` siblings in that quadrant; applying `reroute_quadrant_crossings` in all 4 quadrants
produces a list `RC` of `≤ 4 * β` pairwise disjoint `ReroutedCrossing`s covering every vertex of
`M₁'` in `W.frameBandVerts ℓ d₃`! -/

private theorem mem_realization_verts_of_varphi_u {H G : RootedGraph} (M : RootedTopoMinor H G)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v) {x : ℕ}
    (hx : x ∈ (M.varphi u v huv hadj).support) : x ∈ M.realization.verts := by
  classical
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u, v), ?_, ?_⟩)
  · simp only [FinSimpleGraph.edgePairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨(H.graph.adj_verts u v hadj).1, (H.graph.adj_verts u v hadj).2⟩, huv, hadj⟩
  · simp only [huv, hadj, and_self, ↓reduceDIte, List.mem_toFinset]; exact hx

private theorem realization_adj_of_mem_edges_u {H G : RootedGraph} (M : RootedTopoMinor H G)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v) {a b : ℕ}
    (he : s(a, b) ∈ (M.varphi u v huv hadj).edges) : M.realization.adj.Adj a b :=
  ⟨(u, v), ⟨huv, hadj⟩, he⟩


private theorem quadrant_opp_cols {q ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    (y : Workspace.Quadrant) {ca cb : ℕ}
    (h : (ca = regretFrameCol q y (ℓ - d₁) ∧ cb = regretFrameCol q y (ℓ + d₁)) ∨
         (ca = regretFrameCol q y (ℓ + d₁) ∧ cb = regretFrameCol q y (ℓ - d₁))) :
    (ca = Workspace.quadrantFrameCol q ℓ y - d₁ ∧ cb = Workspace.quadrantFrameCol q ℓ y + d₁) ∨
    (ca = Workspace.quadrantFrameCol q ℓ y + d₁ ∧ cb = Workspace.quadrantFrameCol q ℓ y - d₁) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases y <;>
    simp only [regretFrameCol, Workspace.quadrantFrameCol] at h1 h2 ⊢
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

private theorem quadrant_strict_col_between {q ℓ d₁ t : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    (ht1 : ℓ - d₁ < t) (ht2 : t < ℓ + d₁) (y : Workspace.Quadrant) :
    Workspace.quadrantFrameCol q ℓ y - d₁ < regretFrameCol q y t ∧
    regretFrameCol q y t < Workspace.quadrantFrameCol q ℓ y + d₁ := by
  cases y <;> simp only [regretFrameCol, Workspace.quadrantFrameCol] <;> omega

private theorem lift_rep_walk_to_plane (I : FlpszInstance) {s' t' : ℕ}
    (p : I.repGraph.graph.adj.Walk s' t')
    (hadjs : ∀ m (hm : m < p.length),
      I.D.plane.adj.Adj (p.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega))
                        (p.support[m + 1]'(by rw [SimpleGraph.Walk.length_support]; omega))) :
    ∃ p' : I.D.plane.adj.Walk s' t', p'.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x₁ x₂ x₃ _ rest ih =>
    have h12 : I.D.plane.adj.Adj x₁ x₂ := by
      have h := hadjs 0 (by simp)
      simpa only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ, walk_support_zero] using h
    obtain ⟨r', hr'⟩ := ih (fun m hm => by
      have h := hadjs (m + 1) (by simp; omega)
      simpa only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ] using h)
    exact ⟨.cons h12 r', by simp [hr']⟩

private theorem annulus_seg_mem_frameBand {q ℓ d₁ : ℕ} {P : PlaneGraph} {G : SimpleGraph ℕ}
    (W : Workspace P (2 * q)) {s t : ℕ} (w : G.Walk s t) {a b : ℕ}
    (ha : a ≤ w.length) (hb : b ≤ w.length)
    (ha_bnd : w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁))
    (hb_bnd : w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁))
    (hmid_str : ∀ k (hk : k ≤ w.length), a < k → k < b →
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁)
    {m : ℕ} (hm : m ≤ w.length) (h1 : a ≤ m) (h2 : m ≤ b) :
    w.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₁ := by
  classical
  have hlen := SimpleGraph.Walk.length_support w
  by_cases hma : m = a
  · subst hma; rcases Finset.mem_union.mp ha_bnd with h | h
    · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h⟩
    · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h⟩
  · by_cases hmb : m = b
    · subst hmb; rcases Finset.mem_union.mp hb_bnd with h | h
      · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h⟩
      · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h⟩
    · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hmid_str m hm (by omega) (by omega)) with ⟨t, ht1, ht2, hxt⟩
      exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hxt⟩

private theorem varphi_length_congr {H G : RootedGraph} (M : RootedTopoMinor H G)
    {e₁ e₂ : ℕ × ℕ} (hp₁ : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2)
    (hp₂ : e₂.1 < e₂.2 ∧ H.graph.adj.Adj e₂.1 e₂.2) (he : e₁ = e₂) :
    (M.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).length = (M.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).length := by
  subst he; rfl

private theorem varphi_support_getElem_congr {H G : RootedGraph} (M : RootedTopoMinor H G)
    {e₁ e₂ : ℕ × ℕ} (hp₁ : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2)
    (hp₂ : e₂.1 < e₂.2 ∧ H.graph.adj.Adj e₂.1 e₂.2) (he : e₁ = e₂)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < (M.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support.length)
    (hk₂ : k₂ < (M.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).support.length) (hk : k₁ = k₂) :
    (M.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support[k₁]'hk₁ =
    (M.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).support[k₂]'hk₂ := by
  subst he; subst hk; rfl

private theorem walk_copy_isPath {G : SimpleGraph ℕ} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (p : G.Walk a₁ b₁) (hp : p.IsPath) :
    (p.copy ha hb).IsPath := by
  subst ha; subst hb; exact hp

private theorem repWalk_copy_length (I : FlpszInstance) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (p : I.G.graph.adj.Walk a₁ b₁) :
    (I.repWalk (p.copy ha hb)).length = (I.repWalk p).length := by
  subst ha; subst hb; rfl

private theorem repWalk_copy_getElem (I : FlpszInstance) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (p : I.G.graph.adj.Walk a₁ b₁) (k : ℕ)
    (hk1 : k < (I.repWalk (p.copy ha hb)).support.length)
    (hk2 : k < (I.repWalk p).support.length) :
    (I.repWalk (p.copy ha hb)).support[k]'hk1 = (I.repWalk p).support[k]'hk2 := by
  subst ha; subst hb; rfl

private theorem walk_support_getElem_congr {G : SimpleGraph ℕ} {s t : ℕ} (w : G.Walk s t)
    {i₁ i₂ : ℕ} (h1 : i₁ < w.support.length) (h2 : i₂ < w.support.length) (heq : i₁ = i₂) :
    w.support[i₁]'h1 = w.support[i₂]'h2 := by
  subst heq; rfl

private theorem frameBand_adj_not_d3 (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ : ℕ} (hd₃d₁ : d₃ + 1 < d₁) (hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} {M : RootedTopoMinor H I.G} (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    {m₁ m₂ : ℕ} (hm1 : m₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
    (hm2 : m₂ ≤ ((I.repWitness M).varphi u v huv hadj).length)
    (hadj_idx : m₂ = m₁ + 1 ∨ m₁ = m₂ + 1)
    (hm1_fr : ((I.repWitness M).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∨
      ((I.repWitness M).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁)) :
    ((I.repWitness M).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameBandVerts ℓ d₃ := by
  classical
  set w := (I.repWitness M).varphi u v huv hadj
  have hlen := SimpleGraph.Walk.length_support w
  intro hm2_d3
  have hm1_band : w.support[m₁]'(by omega) ∈ W.frameBandVerts ℓ d₁ := by
    rcases hm1_fr with h | h
    · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_rfl, by omega, h⟩
    · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_rfl, h⟩
  have he_m : s(w.support[m₁]'(by omega), w.support[m₂]'(by omega)) ∈ w.edges := by
    rcases hadj_idx with rfl | rfl
    · exact (walk_mem_edges_iff w _).mpr ⟨m₁, by omega, rfl⟩
    · rw [Sym2.eq_swap]; exact (walk_mem_edges_iff w _).mpr ⟨m₂, by omega, rfl⟩
  have hadj_p : I.D.plane.adj.Adj (w.support[m₁]'(by omega)) (w.support[m₂]'(by omega)) :=
    (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _
      (realization_adj_of_mem_edges_u (I.repWitness M) huv hadj he_m) (Or.inl hm1_band)
  rcases (W.mem_frameBandVerts_iff ℓ d₃ _).mp hm2_d3 with ⟨t₂, ht2a, ht2b, hfr2⟩
  rcases hm1_fr with h | h
  · have := W.frame_step_le_one h hfr2 hadj_p; omega
  · have := W.frame_step_le_one h hfr2 hadj_p; omega

private structure QuadSegPlaneData (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ α : ℕ)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (y : Workspace.Quadrant)
    (hc_ℓ_b : d₁ ≤ Workspace.quadrantFrameCol q ℓ y ∧ Workspace.quadrantFrameCol q ℓ y + d₁ < 2 * q)
    (seg : (ℕ × ℕ) × (ℕ × ℕ)) where
  hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2
  hab2 : seg.2.1 + 2 ≤ seg.2.2
  hb : seg.2.2 ≤ (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length
  revDir : Bool
  u₀ : ℕ
  v₀ : ℕ
  Q : I.D.plane.adj.Walk u₀ v₀
  hQ_path : Q.IsPath
  hQ_len : 2 ≤ Q.length
  hQ_lenEq : Q.length = seg.2.2 - seg.2.1
  hQ_get : ∀ (k : ℕ) (hk : k ≤ Q.length),
    Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      if revDir then (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2 - k]'(by rw [SimpleGraph.Walk.length_support]; omega)
      else (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + k]'(by rw [SimpleGraph.Walk.length_support]; omega)
  hu : ∃ r : Fin (2 * q), Workspace.inQuadrant q y r ⟨Workspace.quadrantFrameCol q ℓ y - d₁, by omega⟩ ∧
    Workspace.vacantRow q ℓ d₁ α r ∧ u₀ ∈ W.cell r ⟨Workspace.quadrantFrameCol q ℓ y - d₁, by omega⟩
  hv : ∃ r : Fin (2 * q), Workspace.inQuadrant q y r ⟨Workspace.quadrantFrameCol q ℓ y + d₁, by omega⟩ ∧
    Workspace.vacantRow q ℓ d₁ α r ∧ v₀ ∈ W.cell r ⟨Workspace.quadrantFrameCol q ℓ y + d₁, by omega⟩
  hQ_int : ∀ k (hk : k ≤ Q.length), 0 < k → k < Q.length →
    ∃ r c : Fin (2 * q), Workspace.inQuadrant q y r c ∧
      Workspace.vacantRow q ℓ d₁ α r ∧ Workspace.quadrantFrameCol q ℓ y - d₁ < c.1 ∧ c.1 < Workspace.quadrantFrameCol q ℓ y + d₁ ∧
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c
  hopp :
    ((M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∧
     (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁)) ∨
    ((M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁) ∧
     (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁))
  hmid_str : ∀ k (hk : k ≤ (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length), seg.2.1 < k → k < seg.2.2 →
    (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁

private theorem quadrant_seg_plane_path (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₁_pos : 1 ≤ d₁) (hd₁α : d₁ + α < ℓ)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (y : Workspace.Quadrant)
    (hc_ℓ_b : d₁ ≤ Workspace.quadrantFrameCol q ℓ y ∧ Workspace.quadrantFrameCol q ℓ y + d₁ < 2 * q)
    (seg : (ℕ × ℕ) × (ℕ × ℕ))
    (hcross_m : seg ∈ I.crossingSegs W ℓ d₁ d₂ .exterior y (I.repWitness M))
    (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
    (hab : seg.2.1 < seg.2.2)
    (hb : seg.2.2 ≤ ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length)
    (hopp :
      (((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∧
       ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁)) ∨
      (((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁) ∧
       ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁))) :
    Nonempty (QuadSegPlaneData I W ℓ d₁ α (I.repWitness M) y hc_ℓ_b seg) := by
  classical
  let M' := I.repWitness M
  let c_ℓ := Workspace.quadrantFrameCol q ℓ y
  have hc_ℓ_eq : c_ℓ = Workspace.quadrantFrameCol q ℓ y := rfl
  have hcross := (I.mem_crossingSegs_iff W ℓ d₁ d₂ .exterior y M' seg.1 seg.2.1 seg.2.2).mp hcross_m
  rcases hcross.1 with ⟨_, _, _, _, ha_bnd, hb_bnd, _, hmid_str⟩
  rcases hcross.2.1 with ⟨_, _, hquad_all⟩
  let w := M'.varphi seg.1.1 seg.1.2 hp.1 hp.2
  have hw_len_m : w.length = (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length := rfl
  have hw_len_eq : w.length = ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length := rfl
  have hlen : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have hw_path : w.IsPath := (I.repWalk_props (M.varphi seg.1.1 seg.1.2 hp.1 hp.2)).2.2.1 (M.varphi_isPath seg.1.1 seg.1.2 hp.1 hp.2)
  have hband_ab : ∀ m (hm : m ≤ w.length), seg.2.1 ≤ m → m ≤ seg.2.2 → w.support[m]'(by omega) ∈ W.frameBandVerts ℓ d₁ :=
    fun m hm h1 h2 => annulus_seg_mem_frameBand W w (by omega) hb ha_bnd hb_bnd hmid_str hm h1 h2
  set sl := walkSlice w seg.2.1 seg.2.2 (le_of_lt hab) hb
  obtain ⟨Q0_raw, hQ0_supp⟩ := I.lift_rep_walk_to_plane sl.2.2 (fun m hm => by
    have hlen_sl : sl.2.2.length = seg.2.2 - seg.2.1 := walkSlice_len w seg.2.1 seg.2.2 (le_of_lt hab) hb
    rw [walkSlice_getElem w seg.2.1 seg.2.2 (le_of_lt hab) hb m (by omega),
        walkSlice_getElem w seg.2.1 seg.2.2 (le_of_lt hab) hb (m + 1) (by omega)]
    have he : s(w.support[seg.2.1 + m]'(by omega), w.support[seg.2.1 + (m + 1)]'(by omega)) ∈ w.edges :=
      (walk_mem_edges_iff w _).mpr ⟨seg.2.1 + m, by omega, by simp only [Nat.add_assoc]⟩
    exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _
      (realization_adj_of_mem_edges_u M' hp.1 hp.2 he)
      (Or.inl (hband_ab (seg.2.1 + m) (by omega) (by omega) (by omega))))
  let Q0 : I.D.plane.adj.Walk (w.support[seg.2.1]'(by omega)) (w.support[seg.2.2]'(by omega)) :=
    Q0_raw.copy (walkSlice_fst w seg.2.1 seg.2.2 (le_of_lt hab) hb) (walkSlice_snd w seg.2.1 seg.2.2 (le_of_lt hab) hb)
  have hQ0_len : Q0.length = seg.2.2 - seg.2.1 := by
    simp only [Q0, SimpleGraph.Walk.length_copy]
    have hsl_len : sl.2.2.length = seg.2.2 - seg.2.1 := walkSlice_len w seg.2.1 seg.2.2 (le_of_lt hab) hb
    have := congrArg List.length hQ0_supp
    simp only [SimpleGraph.Walk.length_support] at this; omega
  have hQ0_path : Q0.IsPath := SimpleGraph.Walk.IsPath.mk' (by
    rw [SimpleGraph.Walk.support_copy, hQ0_supp]
    exact (walkSlice_isPath w seg.2.1 seg.2.2 (le_of_lt hab) hb hw_path).support_nodup)
  have hQ0_get : ∀ k (hk : k ≤ Q0.length),
      Q0.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      w.support[seg.2.1 + k]'(by omega) := fun k hk => by
    have hs : Q0.support = sl.2.2.support := (SimpleGraph.Walk.support_copy _ _ _).trans hQ0_supp
    have hlen_sl : sl.2.2.length = seg.2.2 - seg.2.1 := walkSlice_len w seg.2.1 seg.2.2 (le_of_lt hab) hb
    have h1 : Q0.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        sl.2.2.support[k]'(by rw [SimpleGraph.Walk.length_support, hlen_sl]; omega) := by
      simp only [hs]
    exact h1.trans (walkSlice_getElem w seg.2.1 seg.2.2 (le_of_lt hab) hb k (by omega))
  have hab2 : seg.2.1 + 2 ≤ seg.2.2 := by
    by_contra hlt
    have h1 : seg.2.2 = seg.2.1 + 1 := by omega
    have hadj_ab : I.D.plane.adj.Adj (w.support[seg.2.1]'(by omega)) (w.support[seg.2.2]'(by omega)) := by
      have hstep := walk_step_adj Q0 0 (by omega)
      rw [hQ0_get 0 (by omega), hQ0_get 1 (by omega)] at hstep
      simpa [h1] using hstep
    rcases hopp with ⟨ha_f, hb_f⟩ | ⟨ha_f, hb_f⟩
    · have := W.frame_step_le_one ha_f hb_f hadj_ab; omega
    · have := W.frame_step_le_one ha_f hb_f hadj_ab; omega
  have hcell_vac : ∀ m (hm : m ≤ w.length), seg.2.1 ≤ m → m ≤ seg.2.2 →
      ∃ r c : Fin (2 * q), Workspace.inQuadrant q y r c ∧ Workspace.vacantRow q ℓ d₁ α r ∧
        w.support[m]'(by omega) ∈ W.cell r c := by
    intro m hm hm1 hm2
    obtain ⟨r, c, hqy, hrc⟩ := hquad_all m hm hm1 hm2
    rcases (W.mem_frameBandVerts_iff ℓ d₁ _).mp (hband_ab m hm hm1 hm2) with ⟨t, ht1, ht2, hfr⟩
    rcases (W.mem_frameVerts_iff t _).mp hfr with ⟨r', c', hfr', hrc'⟩
    have heq : (r', c') = (r, c) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hrc' hrc
    rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
    exact ⟨r, c, hqy, hvac _ (mem_realization_verts_of_varphi_u M' hp.1 hp.2 (List.getElem_mem _)) r c ⟨t, ht1, ht2, hfr'⟩ hrc, hrc⟩
  have hcol_of_fr : ∀ {t x : ℕ} {r c : Fin (2 * q)},
      ℓ - d₁ ≤ t → t ≤ ℓ + d₁ →
      Workspace.inQuadrant q y r c → Workspace.vacantRow q ℓ d₁ α r →
      x ∈ W.cell r c → x ∈ W.frameVerts t → c.1 = regretFrameCol q y t :=
    fun ht1 ht2 hqy hvr hrc hfr =>
      (mem_frameVerts_iff_col_of_vacant W hℓd₁ hd₁α ht1 ht2 y hqy hvr hrc).mp hfr
  obtain ⟨ra, ca, hqya, hvra, hca⟩ := hcell_vac seg.2.1 (by omega) le_rfl (le_of_lt hab)
  obtain ⟨rb, cb, hqyb, hvrb, hcb⟩ := hcell_vac seg.2.2 hb (le_of_lt hab) le_rfl
  have hca_cb : (ca.1 = c_ℓ - d₁ ∧ cb.1 = c_ℓ + d₁) ∨ (ca.1 = c_ℓ + d₁ ∧ cb.1 = c_ℓ - d₁) :=
    quadrant_opp_cols hℓd₁ (by omega) y (hopp.imp
      (fun ⟨ha_in, hb_out⟩ => ⟨hcol_of_fr le_rfl (by omega) hqya hvra hca ha_in, hcol_of_fr (by omega) le_rfl hqyb hvrb hcb hb_out⟩)
      (fun ⟨ha_out, hb_in⟩ => ⟨hcol_of_fr (by omega) le_rfl hqya hvra hca ha_out, hcol_of_fr le_rfl (by omega) hqyb hvrb hcb hb_in⟩))
  have hint_col : ∀ m (hm : m ≤ w.length), seg.2.1 < m → m < seg.2.2 →
      ∃ r c : Fin (2 * q), Workspace.inQuadrant q y r c ∧ Workspace.vacantRow q ℓ d₁ α r ∧
        c_ℓ - d₁ < c.1 ∧ c.1 < c_ℓ + d₁ ∧ w.support[m]'(by omega) ∈ W.cell r c := by
    intro m hm hm1 hm2
    obtain ⟨r, c, hqy, hvr, hrc⟩ := hcell_vac m hm (le_of_lt hm1) (le_of_lt hm2)
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hmid_str m hm hm1 hm2) with ⟨t, ht1, ht2, hfr⟩
    have hct := hcol_of_fr (by omega) (by omega) hqy hvr hrc hfr
    have hcb := quadrant_strict_col_between hℓd₁ (by omega) ht1 ht2 y
    exact ⟨r, c, hqy, hvr, hct ▸ hcb.1, hct ▸ hcb.2, hrc⟩
  rcases hca_cb with ⟨hcaL, hcbR⟩ | ⟨hcaR, hcbL⟩
  · exact ⟨{
      hp := hp, hab2 := hab2, hb := hb, revDir := false, u₀ := _, v₀ := _, Q := Q0
      hQ_path := hQ0_path, hQ_len := by omega, hQ_lenEq := hQ0_len
      hQ_get := fun k hk => by simp only [Bool.false_eq_true, ↓reduceIte]; exact hQ0_get k hk
      hu := ⟨ra, by rw [show (⟨c_ℓ - d₁, by omega⟩ : Fin (2 * q)) = ca from Fin.ext hcaL.symm]; exact hqya, hvra,
        by rw [show (⟨c_ℓ - d₁, by omega⟩ : Fin (2 * q)) = ca from Fin.ext hcaL.symm]; exact hca⟩
      hv := ⟨rb, by rw [show (⟨c_ℓ + d₁, by omega⟩ : Fin (2 * q)) = cb from Fin.ext hcbR.symm]; exact hqyb, hvrb,
        by rw [show (⟨c_ℓ + d₁, by omega⟩ : Fin (2 * q)) = cb from Fin.ext hcbR.symm]; exact hcb⟩
      hQ_int := fun k hk hk0 hkL => by rw [hQ0_get k hk]; exact hint_col (seg.2.1 + k) (by omega) (by omega) (by omega)
      hopp := hopp, hmid_str := hmid_str }⟩
  · exact ⟨{
      hp := hp, hab2 := hab2, hb := hb, revDir := true, u₀ := _, v₀ := _, Q := Q0.reverse
      hQ_path := hQ0_path.reverse
      hQ_len := by rw [SimpleGraph.Walk.length_reverse, hQ0_len]; omega
      hQ_lenEq := by rw [SimpleGraph.Walk.length_reverse, hQ0_len]
      hQ_get := fun k hk => by
        simp only [↓reduceIte]
        have hrl : Q0.reverse.length = Q0.length := SimpleGraph.Walk.length_reverse Q0
        have hq_slen : Q0.support.length = Q0.length + 1 := SimpleGraph.Walk.length_support Q0
        have hget_rev : Q0.reverse.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            Q0.support[Q0.length - k]'(by omega) := by
          simp only [SimpleGraph.Walk.support_reverse, List.getElem_reverse]; congr 1; omega
        rw [hget_rev, hQ0_get (Q0.length - k) (by omega)]; congr 1; omega
      hu := ⟨rb, by rw [show (⟨c_ℓ - d₁, by omega⟩ : Fin (2 * q)) = cb from Fin.ext hcbL.symm]; exact hqyb, hvrb,
        by rw [show (⟨c_ℓ - d₁, by omega⟩ : Fin (2 * q)) = cb from Fin.ext hcbL.symm]; exact hcb⟩
      hv := ⟨ra, by rw [show (⟨c_ℓ + d₁, by omega⟩ : Fin (2 * q)) = ca from Fin.ext hcaR.symm]; exact hqya, hvra,
        by rw [show (⟨c_ℓ + d₁, by omega⟩ : Fin (2 * q)) = ca from Fin.ext hcaR.symm]; exact hca⟩
      hQ_int := fun k hk hk0 hkL => by
        have hrl : Q0.reverse.length = Q0.length := SimpleGraph.Walk.length_reverse Q0
        have hq_slen : Q0.support.length = Q0.length + 1 := SimpleGraph.Walk.length_support Q0
        have hget_rev : Q0.reverse.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
            Q0.support[Q0.length - k]'(by omega) := by
          simp only [SimpleGraph.Walk.support_reverse, List.getElem_reverse]; congr 1; omega
        rw [hget_rev, hQ0_get (Q0.length - k) (by omega)]
        exact hint_col (seg.2.1 + (Q0.length - k)) (by omega) (by omega) (by omega)
      hopp := hopp, hmid_str := hmid_str }⟩

private theorem build_one_rerouted_crossing (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (y : Workspace.Quadrant)
    (hc_ℓ_b : d₁ ≤ Workspace.quadrantFrameCol q ℓ y ∧ Workspace.quadrantFrameCol q ℓ y + d₁ < 2 * q)
    (seg : (ℕ × ℕ) × (ℕ × ℕ))
    (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
    (hab2 : seg.2.1 + 2 ≤ seg.2.2)
    (hb : seg.2.2 ≤ ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length)
    (revDir : Bool) {u₀ v₀ : ℕ} (Q : I.D.plane.adj.Walk u₀ v₀)
    (hQ_len : 2 ≤ Q.length) (hQ_lenEq : Q.length = seg.2.2 - seg.2.1)
    (hQ_get : ∀ (k : ℕ) (hk : k ≤ Q.length),
      Q.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        if revDir then ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2 - k]'(by rw [SimpleGraph.Walk.length_support]; omega)
        else ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1 + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hopp :
      (((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∧
       ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁)) ∨
      (((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁) ∧
       ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁)))
    (hmid_str : ∀ k (hk : k ≤ ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length), seg.2.1 < k → k < seg.2.2 →
      ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁)
    (Y : I.D.plane.adj.Walk
      (Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (row : Fin (2 * q))
    (hY_path : Y.IsPath)
    (hY_band : ∀ x ∈ Y.support,
      x ∈ W.strictBandVerts ℓ d₁ ∧ ∃ r c : Fin (2 * q), Workspace.inQuadrant q y r c ∧ x ∈ W.cell r c)
    (hrow_props : Workspace.inFrame q ℓ row ⟨Workspace.quadrantFrameCol q ℓ y, by omega⟩ ∧
      Workspace.inQuadrant q y row ⟨Workspace.quadrantFrameCol q ℓ y, by omega⟩ ∧
      Workspace.frameSide q ℓ row ⟨Workspace.quadrantFrameCol q ℓ y, by omega⟩ =
        match y with | .upLeft => .left | .downLeft => .left | .upRight => .right | .downRight => .right)
    (hY_fr : ∃ (p₁ p₂ : ℕ) (_ : p₁ ≤ p₂) (_ : p₂ ≤ Y.length),
      (∀ k (hk : k ≤ Y.length), Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ p₁ ≤ k ∧ k ≤ p₂) ∧
      (∀ k (hk : k ≤ Y.length), p₁ ≤ k → k ≤ p₂ →
        Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell row ⟨Workspace.quadrantFrameCol q ℓ y, by omega⟩))
    (hY_prop7 : ∀ x ∈ Y.support,
      (∃ (m : ℕ) (hm : m ≤ Q.length), 0 < m ∧ m < Q.length ∧
        Q.support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∨
      x ∈ W.frameBandVerts ℓ d₃ ∨
      ∃ r c : Fin (2 * q), ¬ Workspace.vacantRow q ℓ d₁ α r ∧ x ∈ W.cell r c) :
    Nonempty ({ rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M) //
      rc.e = seg.1 ∧ rc.a = seg.2.1 ∧ rc.b = seg.2.2 ∧
      rc.y = y ∧ rc.row = row ∧ rc.col.1 = Workspace.quadrantFrameCol q ℓ y ∧
      (∀ x, x ∈ rc.Y.support ↔ x ∈ Y.support) }) := by
  classical
  let M' := I.repWitness M
  let c_ℓ := Workspace.quadrantFrameCol q ℓ y
  have hc_ℓ_eq : c_ℓ = Workspace.quadrantFrameCol q ℓ y := rfl
  let w := M'.varphi seg.1.1 seg.1.2 hp.1 hp.2
  have hw_len_m : w.length = (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length := rfl
  have hw_len_eq : w.length = ((I.repWitness M).varphi seg.1.1 seg.1.2 hp.1 hp.2).length := rfl
  have hlen_w : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
  have hQ1 : Q.support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      if revDir then w.support[seg.2.2 - 1]'(by omega) else w.support[seg.2.1 + 1]'(by omega) :=
    hQ_get 1 (by omega)
  have hQL : Q.support[Q.length - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      if revDir then w.support[seg.2.1 + 1]'(by omega) else w.support[seg.2.2 - 1]'(by omega) := by
    have h := hQ_get (Q.length - 1) (by omega)
    cases hrv : revDir
    · simp only [hrv, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h.trans (by congr 1; omega)
    · simp only [hrv, ↓reduceIte] at h ⊢
      exact h.trans (by congr 1; omega)
  let Y_dir : I.D.plane.adj.Walk (w.support[seg.2.1 + 1]'(by omega)) (w.support[seg.2.2 - 1]'(by omega)) :=
    if hrv : revDir then
      Y.reverse.copy (hQL.trans (by simp [hrv])) (hQ1.trans (by simp [hrv]))
    else
      Y.copy (hQ1.trans (by simp [hrv])) (hQL.trans (by simp [hrv]))
  have hYdir_path : Y_dir.IsPath := by
    dsimp only [Y_dir]; split_ifs
    · exact SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse] using hY_path.support_nodup)
    · exact SimpleGraph.Walk.IsPath.mk' (by simpa [SimpleGraph.Walk.support_copy] using hY_path.support_nodup)
  have hYdir_mem : ∀ x, x ∈ Y_dir.support ↔ x ∈ Y.support := fun x => by
    dsimp only [Y_dir]; split_ifs
    · simp [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse]
    · simp [SimpleGraph.Walk.support_copy]
  have hYdir_fr : ∃ (p₁ p₂ : ℕ) (_ : p₁ ≤ p₂) (_ : p₂ ≤ Y_dir.length),
      (∀ k (hk : k ≤ Y_dir.length),
        Y_dir.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ p₁ ≤ k ∧ k ≤ p₂) ∧
      (∀ k (hk : k ≤ Y_dir.length), p₁ ≤ k → k ≤ p₂ →
        Y_dir.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell row ⟨c_ℓ, by omega⟩) := by
    obtain ⟨a₀, b₀, hab₀, hb₀, hiff₀, hcell₀⟩ := hY_fr
    dsimp only [Y_dir]
    split_ifs with hrv
    · refine ⟨Y.length - b₀, Y.length - a₀, by omega, by simp, fun k hk => ?_, fun k hk h1 h2 => ?_⟩
      · have hlk : k ≤ Y.length := by simp at hk; omega
        have hly : Y.support.length = Y.length + 1 := SimpleGraph.Walk.length_support Y
        have hget : ((Y.reverse.copy _ _).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) =
            Y.support[Y.length - k]'(by omega) := by
          simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.getElem_reverse]
          congr 1; omega
        rw [hget, hiff₀ (Y.length - k) (by omega)]; omega
      · have hlk : k ≤ Y.length := by simp at hk; omega
        have hly : Y.support.length = Y.length + 1 := SimpleGraph.Walk.length_support Y
        have hget : ((Y.reverse.copy _ _).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) =
            Y.support[Y.length - k]'(by omega) := by
          simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_reverse, List.getElem_reverse]
          congr 1; omega
        rw [hget]; exact hcell₀ (Y.length - k) (by omega) (by omega) (by omega)
    · refine ⟨a₀, b₀, hab₀, by simp [hb₀], fun k hk => ?_, fun k hk h1 h2 => ?_⟩
      · have hlk : k ≤ Y.length := by simp at hk; omega
        have hget : ((Y.copy _ _).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) =
            Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
          simp [SimpleGraph.Walk.support_copy]
        rw [hget]; exact hiff₀ k hlk
      · have hlk : k ≤ Y.length := by simp at hk; omega
        have hget : ((Y.copy _ _).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) =
            Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
          simp [SimpleGraph.Walk.support_copy]
        rw [hget]; exact hcell₀ k hlk h1 h2
  have hYdir_prop7 : ∀ x ∈ Y_dir.support,
      (∃ (k : ℕ) (hk : k ≤ w.length), seg.2.1 < k ∧ k < seg.2.2 ∧ w.support[k]'(by omega) = x) ∨
      x ∈ W.frameBandVerts ℓ d₃ ∨ x ∉ M'.realization.verts := by
    intro x hx
    have hxY := (hYdir_mem x).mp hx
    rcases hY_prop7 x hxY with ⟨m, hm, hm0, hmL, hmeq⟩ | hx_d3 | ⟨rx, cx, hnotvac, hxrc⟩
    · left
      rw [hQ_get m hm] at hmeq
      cases hrv : revDir
      · simp only [hrv, Bool.false_eq_true, ↓reduceIte] at hmeq
        exact ⟨seg.2.1 + m, by omega, by omega, by omega, hmeq⟩
      · simp only [hrv, ↓reduceIte] at hmeq
        exact ⟨seg.2.2 - m, by omega, by omega, by omega, hmeq⟩
    · exact Or.inr (Or.inl hx_d3)
    · right; right; intro hxM'
      have hband := (hY_band x hxY).1
      rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp hband with ⟨t, ht1, ht2, hfr⟩
      rcases (W.mem_frameVerts_iff t x).mp hfr with ⟨r', c', hfr', hrc'⟩
      have heq : (r', c') = (rx, cx) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hrc' hxrc
      rcases Prod.mk.inj heq.symm with ⟨rfl, rfl⟩
      exact hnotvac (hvac x hxM' rx cx ⟨t, by omega, by omega, hfr'⟩ hxrc)
  obtain ⟨YG, hYG_p, hYG_v, hYG_A, hYG_sub, hYG_e⟩ :=
    I.expand_plane_path_to_G_sublist W Y_dir hYdir_path
      (fun x hx => W.frameBandVerts_sub_verts ℓ d₁ (by
        rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp (hY_band x ((hYdir_mem x).mp hx)).1 with ⟨t, ht1, ht2, hfr⟩
        exact (W.mem_frameBandVerts_iff ℓ d₁ x).mpr ⟨t, by omega, by omega, hfr⟩))
  exact ⟨⟨{
    e := seg.1, hp := hp, a := seg.2.1, b := seg.2.2, hab2 := hab2, hb := hb
    y := y, row := row, col := ⟨c_ℓ, by omega⟩, hcol_eq := rfl
    hnoose_fr := hrow_props.1, hnoose_quad := hrow_props.2.1
    hnoose_side := by
      have hs := hrow_props.2.2
      cases y <;> simp only at hs
      · exact Or.inl hs
      · exact Or.inr hs
      · exact Or.inl hs
      · exact Or.inr hs
    hends_opp := hopp, horig_int := hmid_str
    Y := Y_dir, hY_path := hYdir_path
    hY_band := fun x hx => hY_band x ((hYdir_mem x).mp hx)
    hY_fr_cont := hYdir_fr, hY_prop7 := hYdir_prop7
    Y_G := YG, hYG_path := hYG_p, hYG_v := hYG_v, hYG_A := hYG_A
    hYG_sublist := hYG_sub, hYG_rep_edges := hYG_e }, rfl, rfl, rfl, rfl, rfl, rfl, hYdir_mem⟩⟩

private theorem seg_end_ne_succ_start {q ℓ d₁ : ℕ} {P : PlaneGraph}
    (W : Workspace P (2 * q)) (_hd₁ℓ : d₁ < ℓ)
    {H G : RootedGraph} (M' : RootedTopoMinor H G)
    {e₁ e₂ : ℕ × ℕ} (hp₁ : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2)
    (hp₂ : e₂.1 < e₂.2 ∧ H.graph.adj.Adj e₂.1 e₂.2) (he : e₁ = e₂)
    {b₁ a₂ b₂ : ℕ} (hb₁ : b₁ ≤ (M'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).length)
    (hab₂ : a₂ + 2 ≤ b₂) (hb₂ : b₂ ≤ (M'.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).length)
    (hmid₂ : ∀ k (hk : k ≤ (M'.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).length), a₂ < k → k < b₂ →
      (M'.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁)
    (hb₁_fr : (M'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support[b₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∨
      (M'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support[b₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁)) :
    b₁ ≠ a₂ + 1 := by
  classical
  intro h
  have hstr := hmid₂ (a₂ + 1) (by omega) (by omega) (by omega)
  have hstr' : (M'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support[b₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ :=
    (varphi_support_getElem_congr M' hp₂ hp₁ he.symm _ _ h.symm) ▸ hstr
  rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr' with ⟨t, ht1, ht2, hfr⟩
  rcases hb₁_fr with hb_f | hb_f
  · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega)) hfr hb_f
  · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega)) hfr hb_f

private theorem quadrant_paths_intern_disj (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ}
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (y : Workspace.Quadrant)
    {seg₁ seg₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (hcross₁ : seg₁ ∈ I.crossingSegs W ℓ d₁ d₂ .exterior y M')
    (hcross₂ : seg₂ ∈ I.crossingSegs W ℓ d₁ d₂ .exterior y M')
    (hne_seg : seg₁ ≠ seg₂)
    (hp₁ : seg₁.1.1 < seg₁.1.2 ∧ H.graph.adj.Adj seg₁.1.1 seg₁.1.2)
    (hp₂ : seg₂.1.1 < seg₂.1.2 ∧ H.graph.adj.Adj seg₂.1.1 seg₂.1.2)
    (hab₁ : seg₁.2.1 ≤ seg₁.2.2) (hab₂ : seg₂.2.1 ≤ seg₂.2.2)
    (hb₁ : seg₁.2.2 ≤ (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).length)
    (hb₂ : seg₂.2.2 ≤ (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).length)
    (rev₁ rev₂ : Bool) {u₁ v₁ u₂ v₂ : ℕ}
    (Q₁ : I.D.plane.adj.Walk u₁ v₁) (Q₂ : I.D.plane.adj.Walk u₂ v₂)
    (hQ₁_len : Q₁.length = seg₁.2.2 - seg₁.2.1)
    (hQ₂_len : Q₂.length = seg₂.2.2 - seg₂.2.1)
    (hQ₁_get : ∀ k (hk : k ≤ Q₁.length),
      Q₁.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        if rev₁ then (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[seg₁.2.2 - k]'(by rw [SimpleGraph.Walk.length_support]; omega)
        else (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[seg₁.2.1 + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hQ₂_get : ∀ k (hk : k ≤ Q₂.length),
      Q₂.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        if rev₂ then (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[seg₂.2.2 - k]'(by rw [SimpleGraph.Walk.length_support]; omega)
        else (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[seg₂.2.1 + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ Q₁.length) (h1a : 0 < k₁) (h1b : k₁ < Q₁.length)
    (hk₂ : k₂ ≤ Q₂.length) (h2a : 0 < k₂) (h2b : k₂ < Q₂.length) :
    Q₁.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
    Q₂.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  intro heq
  rw [hQ₁_get k₁ hk₁, hQ₂_get k₂ hk₂] at heq
  have hdisj := I.crossingSegs_intern_disjoint W ℓ d₁ d₂ .exterior y M' hcross₁ hcross₂ hne_seg
  set m₁ := if rev₁ then seg₁.2.2 - k₁ else seg₁.2.1 + k₁
  set m₂ := if rev₂ then seg₂.2.2 - k₂ else seg₂.2.1 + k₂
  have hm1_b : seg₁.2.1 < m₁ ∧ m₁ < seg₁.2.2 := by dsimp only [m₁]; split_ifs <;> omega
  have hm2_b : seg₂.2.1 < m₂ ∧ m₂ < seg₂.2.2 := by dsimp only [m₂]; split_ifs <;> omega
  have hm1_eq : (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (if rev₁ then (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[seg₁.2.2 - k₁]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[seg₁.2.1 + k₁]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    dsimp only [m₁]; split_ifs <;> rfl
  have hm2_eq : (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      (if rev₂ then (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[seg₂.2.2 - k₂]'(by rw [SimpleGraph.Walk.length_support]; omega)
       else (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[seg₂.2.1 + k₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
    dsimp only [m₂]; split_ifs <;> rfl
  exact hdisj hp₁ hp₂ m₁ m₂ (le_trans (le_of_lt hm1_b.2) hb₁) (le_trans (le_of_lt hm2_b.2) hb₂)
    hm1_b.1 hm1_b.2 hm2_b.1 hm2_b.2 ((hm1_eq.trans heq).trans hm2_eq.symm)

private theorem quadrant_same_edge_disj (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ : ℕ} (hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} (M' : RootedTopoMinor H I.repGraph)
    (y : Workspace.Quadrant)
    {seg₁ seg₂ : (ℕ × ℕ) × (ℕ × ℕ)}
    (hcross₁ : seg₁ ∈ I.crossingSegs W ℓ d₁ d₂ .exterior y M')
    (hcross₂ : seg₂ ∈ I.crossingSegs W ℓ d₁ d₂ .exterior y M')
    (hne_seg : seg₁ ≠ seg₂)
    (hp₁ : seg₁.1.1 < seg₁.1.2 ∧ H.graph.adj.Adj seg₁.1.1 seg₁.1.2)
    (hp₂ : seg₂.1.1 < seg₂.1.2 ∧ H.graph.adj.Adj seg₂.1.1 seg₂.1.2)
    (hab₂₁ : seg₁.2.1 + 2 ≤ seg₁.2.2) (hab₂₂ : seg₂.2.1 + 2 ≤ seg₂.2.2)
    (hb₁ : seg₁.2.2 ≤ (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).length)
    (hb₂ : seg₂.2.2 ≤ (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).length)
    (hmid₁ : ∀ k (hk : k ≤ (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).length), seg₁.2.1 < k → k < seg₁.2.2 →
      (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁)
    (hmid₂ : ∀ k (hk : k ≤ (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).length), seg₂.2.1 < k → k < seg₂.2.2 →
      (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁)
    (hb₁_fr : (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[seg₁.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∨
      (M'.varphi seg₁.1.1 seg₁.1.2 hp₁.1 hp₁.2).support[seg₁.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁))
    (hb₂_fr : (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[seg₂.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∨
      (M'.varphi seg₂.1.1 seg₂.1.2 hp₂.1 hp₂.2).support[seg₂.2.2]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁))
    (he_eq : seg₁.1 = seg₂.1) :
    seg₁.2.2 ≤ seg₂.2.1 ∨ seg₂.2.2 ≤ seg₁.2.1 := by
  by_contra hnot
  push Not at hnot
  have hdisj := I.crossingSegs_intern_disjoint W ℓ d₁ d₂ .exterior y M' hcross₁ hcross₂ hne_seg
  have hnot_adj1 : seg₁.2.2 ≠ seg₂.2.1 + 1 :=
    seg_end_ne_succ_start W hd₁ℓ M' hp₁ hp₂ he_eq hb₁ hab₂₂ hb₂ hmid₂ hb₁_fr
  have hnot_adj2 : seg₂.2.2 ≠ seg₁.2.1 + 1 :=
    seg_end_ne_succ_start W hd₁ℓ M' hp₂ hp₁ he_eq.symm hb₂ hab₂₁ hb₁ hmid₁ hb₂_fr
  let m := max seg₁.2.1 seg₂.2.1 + 1
  have hm : seg₁.2.1 < m ∧ m < seg₁.2.2 ∧ seg₂.2.1 < m ∧ m < seg₂.2.2 := by dsimp only [m]; omega
  exact hdisj hp₁ hp₂ m m
    (le_trans (le_of_lt hm.2.1) hb₁) (le_trans (le_of_lt hm.2.2.2) hb₂)
    hm.1 hm.2.1 hm.2.2.1 hm.2.2.2
    (varphi_support_getElem_congr M' hp₁ hp₂ he_eq _ _ rfl)

private theorem build_quadrant_rerouted_crossings (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ d₃ α β : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (hβ : β < d₃)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (hfc : I.WitnessHasFewCrossings W ℓ d₁ d₂ β M)
    (y : Workspace.Quadrant) :
    let M' := I.repWitness M
    ∃ RC_y : List (ReroutedCrossing I W ℓ d₁ d₃ α M'),
      RC_y.length ≤ β ∧
      (∀ rc ∈ RC_y, rc.y = y) ∧
      (∀ i j : Fin RC_y.length, i ≠ j →
        (∀ x ∈ RC_y[i].Y.support, x ∉ RC_y[j].Y.support) ∧
        (RC_y[i].row, RC_y[i].col) ≠ (RC_y[j].row, RC_y[j].col) ∧
        (RC_y[i].e = RC_y[j].e → RC_y[i].b ≤ RC_y[j].a ∨ RC_y[j].b ≤ RC_y[i].a)) ∧
      (∀ seg ∈ I.crossingSegs W ℓ d₁ d₂ .exterior y M',
        (∃ (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
           (hab : seg.2.1 < seg.2.2) (hb : seg.2.2 ≤ (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length),
          let w := M'.varphi seg.1.1 seg.1.2 hp.1 hp.2
          ((w.support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ - d₁) ∧
            w.support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ + d₁)) ∨
           (w.support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ + d₁) ∧
            w.support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ - d₁)))) →
        ∃ rc ∈ RC_y, rc.e = seg.1 ∧ rc.a = seg.2.1 ∧ rc.b = seg.2.2) := by
  classical
  intro M'
  have hd₁_pos : 1 ≤ d₁ := by omega
  have hd₁ℓ : d₁ < ℓ := by omega
  have hd₃d₁ : d₃ < d₁ := by omega
  have hle2 : ∀ a b : ℕ, a + 2 ≤ b → a ≤ b := fun _ _ h => by omega
  let Sy := (I.crossingSegs W ℓ d₁ d₂ .exterior y M').filter fun seg =>
    ∃ (hp : seg.1.1 < seg.1.2 ∧ H.graph.adj.Adj seg.1.1 seg.1.2)
      (hab : seg.2.1 < seg.2.2) (hb : seg.2.2 ≤ (M'.varphi seg.1.1 seg.1.2 hp.1 hp.2).length),
      let w := M'.varphi seg.1.1 seg.1.2 hp.1 hp.2
      ((w.support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ - d₁) ∧
        w.support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ + d₁)) ∨
       (w.support[seg.2.1]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ + d₁) ∧
        w.support[seg.2.2]'(by rw [SimpleGraph.Walk.length_support]; dsimp only [w]; omega) ∈ W.frameVerts (ℓ - d₁)))
  have hSy_card : Sy.card ≤ β := (Finset.card_filter_le _ _).trans (hfc .exterior y)
  let β' := Sy.card
  have hβ'd₃ : β' < d₃ := lt_of_le_of_lt hSy_card hβ
  let idxEq : Fin β' ≃ Sy := Sy.equivFin.symm
  let c_ℓ : ℕ := Workspace.quadrantFrameCol q ℓ y
  have hc_ℓ_b : d₁ ≤ c_ℓ ∧ c_ℓ + d₁ < 2 * q := by
    cases y <;> dsimp only [c_ℓ, Workspace.quadrantFrameCol] <;> omega
  let segD : ∀ i : Fin β', QuadSegPlaneData I W ℓ d₁ α M' y hc_ℓ_b (idxEq i).1 := fun i =>
    Classical.choice (by
      rcases Finset.mem_filter.mp (idxEq i).2 with ⟨hcross_m, hp, hab, hb, hopp⟩
      exact I.quadrant_seg_plane_path W hℓd₁ hd₁_pos hd₁α M htf hvac y hc_ℓ_b (idxEq i).1 hcross_m hp hab hb hopp)
  have hQ_disj : ∀ i j : Fin β', i ≠ j →
      ∀ k₁ (hk₁ : k₁ ≤ (segD i).Q.length), 0 < k₁ → k₁ < (segD i).Q.length →
      ∀ k₂ (hk₂ : k₂ ≤ (segD j).Q.length), 0 < k₂ → k₂ < (segD j).Q.length →
        (segD i).Q.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le hk₁) ≠
        (segD j).Q.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; exact Nat.lt_succ_of_le hk₂) :=
    fun i j hij _ hk₁ h1a h1b _ hk₂ h2a h2b =>
      I.quadrant_paths_intern_disj W M' y
        (Finset.mem_filter.mp (idxEq i).2).1 (Finset.mem_filter.mp (idxEq j).2).1
        (fun h => hij (idxEq.injective (Subtype.ext h)))
        (segD i).hp (segD j).hp (hle2 _ _ (segD i).hab2) (hle2 _ _ (segD j).hab2)
        (segD i).hb (segD j).hb (segD i).revDir (segD j).revDir (segD i).Q (segD j).Q
        (segD i).hQ_lenEq (segD j).hQ_lenEq (segD i).hQ_get (segD j).hQ_get hk₁ h1a h1b hk₂ h2a h2b
  obtain ⟨YF, rowF, hY_pathF, hY_disjF, hY_bandF, hrow_propsF, hrow_injF, hY_frF, hY_prop7F⟩ :=
    W.reroute_quadrant_crossings hℓd₁ hd₃d₁ hd₁α hβ'd₃
      y (fun i => (segD i).u₀) (fun i => (segD i).v₀) (fun i => (segD i).Q)
      (fun i => (segD i).hQ_path) (fun i => (segD i).hQ_len) (fun i => (segD i).hu)
      (fun i => (segD i).hv) (fun i => (segD i).hQ_int) hQ_disj
  let rcFn : ∀ i : Fin β',
      { rc : ReroutedCrossing I W ℓ d₁ d₃ α M' //
        rc.e = (idxEq i).1.1 ∧ rc.a = (idxEq i).1.2.1 ∧ rc.b = (idxEq i).1.2.2 ∧
        rc.y = y ∧ rc.row = rowF i ∧ rc.col.1 = c_ℓ ∧
        (∀ x, x ∈ rc.Y.support ↔ x ∈ (YF i).support) } :=
    fun i => Classical.choice (I.build_one_rerouted_crossing W M hvac y hc_ℓ_b (idxEq i).1
      (segD i).hp (segD i).hab2 (segD i).hb (segD i).revDir (segD i).Q (segD i).hQ_len (segD i).hQ_lenEq
      (segD i).hQ_get (segD i).hopp (segD i).hmid_str (YF i) (rowF i) (hY_pathF i) (hY_bandF i)
      (hrow_propsF i) (hY_frF i) (hY_prop7F i))
  let RC_y := List.ofFn fun i : Fin β' => (rcFn i).1
  have hRC_len_eq : RC_y.length = β' := List.length_ofFn
  refine ⟨RC_y, by rw [hRC_len_eq]; exact hSy_card, ?_, ?_, ?_⟩
  · intro rc hrc
    rcases List.mem_ofFn.mp hrc with ⟨i, rfl⟩
    exact (rcFn i).2.2.2.2.1
  · intro i j hij
    have hi : i.1 < β' := hRC_len_eq ▸ i.2
    have hj : j.1 < β' := hRC_len_eq ▸ j.2
    have hij' : (⟨i.1, hi⟩ : Fin β') ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (congrArg (Fin.val : Fin β' → ℕ) h))
    have hgi : RC_y[i.1]'i.2 = (rcFn ⟨i.1, hi⟩).1 := by simp only [RC_y, List.getElem_ofFn]
    have hgj : RC_y[j.1]'j.2 = (rcFn ⟨j.1, hj⟩).1 := by simp only [RC_y, List.getElem_ofFn]
    show (∀ x ∈ (RC_y[i.1]'i.2).Y.support, x ∉ (RC_y[j.1]'j.2).Y.support) ∧
      ((RC_y[i.1]'i.2).row, (RC_y[i.1]'i.2).col) ≠ ((RC_y[j.1]'j.2).row, (RC_y[j.1]'j.2).col) ∧
      ((RC_y[i.1]'i.2).e = (RC_y[j.1]'j.2).e → (RC_y[i.1]'i.2).b ≤ (RC_y[j.1]'j.2).a ∨ (RC_y[j.1]'j.2).b ≤ (RC_y[i.1]'i.2).a)
    rw [hgi, hgj]
    refine ⟨fun x hx1 hx2 => hY_disjF ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij' x
        ((rcFn ⟨i.1, hi⟩).2.2.2.2.2.2.2 x |>.mp hx1)
        ((rcFn ⟨j.1, hj⟩).2.2.2.2.2.2.2 x |>.mp hx2),
      fun heq => hrow_injF ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij'
        ((rcFn ⟨i.1, hi⟩).2.2.2.2.2.1.symm.trans ((Prod.mk.inj heq).1.trans (rcFn ⟨j.1, hj⟩).2.2.2.2.2.1)),
      fun hee => ?_⟩
    set ii : Fin β' := ⟨i.1, hi⟩
    set jj : Fin β' := ⟨j.1, hj⟩
    rw [(rcFn ii).2.2.1, (rcFn ii).2.2.2.1, (rcFn jj).2.2.1, (rcFn jj).2.2.2.1]
    exact I.quadrant_same_edge_disj W hd₁ℓ M' y
      (Finset.mem_filter.mp (idxEq ii).2).1 (Finset.mem_filter.mp (idxEq jj).2).1
      (fun h => hij' (idxEq.injective (Subtype.ext h)))
      (segD ii).hp (segD jj).hp (segD ii).hab2 (segD jj).hab2 (segD ii).hb (segD jj).hb
      (segD ii).hmid_str (segD jj).hmid_str
      ((segD ii).hopp.imp And.right And.right).symm ((segD jj).hopp.imp And.right And.right).symm
      ((rcFn ii).2.1.symm.trans (hee.trans (rcFn jj).2.1))
  · intro seg hcross_m hopp_ex
    have hseg_Sy : seg ∈ Sy := Finset.mem_filter.mpr ⟨hcross_m, hopp_ex⟩
    let i := idxEq.symm ⟨seg, hseg_Sy⟩
    have hi_eq : (idxEq i).1 = seg := congrArg Subtype.val (idxEq.apply_symm_apply ⟨seg, hseg_Sy⟩)
    exact ⟨(rcFn i).1, List.mem_ofFn.mpr ⟨i, rfl⟩,
      (rcFn i).2.1.trans (congrArg Prod.fst hi_eq),
      (rcFn i).2.2.1.trans (congrArg (fun s => s.2.1) hi_eq),
      (rcFn i).2.2.2.1.trans (congrArg (fun s => s.2.2) hi_eq)⟩


private theorem exists_annulus_seg_of_strict (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ : ℕ} (hℓd₁ : ℓ + d₁ < q) (hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length)
    (hk_str : ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁) :
    ∃ (a b : ℕ) (side : Workspace.SegmentSide),
      a < k ∧ k < b ∧ I.IsAnnulusSeg W ℓ d₁ side (I.repWitness M) (u, v) a b := by
  classical
  set M' := I.repWitness M
  set w := M'.varphi u v huv hadj
  have hw_len := SimpleGraph.Walk.length_support w
  have htf_ends : w.support[0]'(by omega) ∉ W.frameBandVerts ℓ d₁ ∧
      w.support[w.length]'(by omega) ∉ W.frameBandVerts ℓ d₁ := by
    have hu_term : M.phi u ∈ M.terminals := Finset.mem_image_of_mem M.phi (H.graph.adj_verts u v hadj).1
    have hv_term : M.phi v ∈ M.terminals := Finset.mem_image_of_mem M.phi (H.graph.adj_verts u v hadj).2
    rw [walk_support_zero, walk_support_last]
    exact ⟨fun h => htf.1 _ hu_term (Finset.mem_union_left _ h),
           fun h => htf.1 _ hv_term (Finset.mem_union_left _ h)⟩
  have hnot_bnd : ∀ x, x ∈ W.strictBandVerts ℓ d₁ → x ∈ W.frameBandVerts ℓ d₁ := by
    intro x hx
    rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp hx with ⟨t, ht1, ht2, hxt⟩
    exact (W.mem_frameBandVerts_iff ℓ d₁ x).mpr ⟨t, by omega, by omega, hxt⟩
  have hstep_adj_plane : ∀ (m : ℕ) (hm : m < w.length),
      (w.support[m]'(by omega) ∈ W.frameBandVerts ℓ d₁ ∨ w.support[m + 1]'(by omega) ∈ W.frameBandVerts ℓ d₁) →
      I.D.plane.adj.Adj (w.support[m]'(by omega)) (w.support[m + 1]'(by omega)) := by
    intro m hm hband
    have he : s(w.support[m]'(by omega), w.support[m + 1]'(by omega)) ∈ w.edges :=
      (walk_mem_edges_iff w _).mpr ⟨m, hm, rfl⟩
    exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _
      (realization_adj_of_mem_edges_u M' huv hadj he) hband
  let SL := (Finset.range k).filter fun m =>
    ∃ hm : m ≤ w.length, w.support[m]'(by omega) ∉ W.strictBandVerts ℓ d₁
  have hk0 : 0 < k := by
    by_contra h0
    exact htf_ends.1 (hnot_bnd _ ((by congr 1; omega : w.support[0]'(by omega) = w.support[k]'(by omega)).symm ▸ hk_str))
  have hSL_ne : SL.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0, Nat.zero_le _,
    fun h => htf_ends.1 (hnot_bnd _ h)⟩⟩
  let a := SL.max' hSL_ne
  rcases Finset.mem_filter.mp (Finset.max'_mem SL hSL_ne) with ⟨ha_r, ha_le, ha_not⟩
  have ha_lt : a < k := Finset.mem_range.mp ha_r
  let SR := (Finset.Icc (k + 1) w.length).filter fun m =>
    ∃ hm : m ≤ w.length, w.support[m]'(by omega) ∉ W.strictBandVerts ℓ d₁
  have hkL : k < w.length := by
    by_contra hL
    exact htf_ends.2 (hnot_bnd _ ((by congr 1; omega : w.support[w.length]'(by omega) = w.support[k]'(by omega)).symm ▸ hk_str))
  have hSR_ne : SR.Nonempty := ⟨w.length, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, le_rfl,
    fun h => htf_ends.2 (hnot_bnd _ h)⟩⟩
  let b := SR.min' hSR_ne
  rcases Finset.mem_filter.mp (Finset.min'_mem SR hSR_ne) with ⟨hb_i, hb_le, hb_not⟩
  have hb_gt : k < b := by have := (Finset.mem_Icc.mp hb_i).1; omega
  have hmid_str : ∀ m (hm : m ≤ w.length), a < m → m < b → w.support[m]'(by omega) ∈ W.strictBandVerts ℓ d₁ := by
    intro m hm h1 h2
    by_contra hnot
    by_cases hmk : m < k
    · have := Finset.le_max' SL m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmk, hm, hnot⟩); omega
    · by_cases hmeq : m = k
      · exact hnot ((walk_support_getElem_congr w (by omega) (by omega) hmeq).symm ▸ hk_str)
      · have := Finset.min'_le SR m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm⟩, hm, hnot⟩); omega
  have hstep_bnd : ∀ (x y : ℕ), x ∈ W.strictBandVerts ℓ d₁ → y ∉ W.strictBandVerts ℓ d₁ →
      I.D.plane.adj.Adj x y → y ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) := by
    intro x y hx hy hadj
    rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp hx with ⟨tx, htx1, htx2, hxfr⟩
    rcases (W.mem_frameVerts_iff tx x).mp hxfr with ⟨ix, jx, hfx, hcx⟩
    rcases W.observation_10_1 ix jx hcx hadj with ⟨iy, jy, hcy, _, _⟩ | ⟨hbor, _⟩
    · obtain ⟨ty, hfy⟩ := Workspace.exists_inFrame_of_cell q iy jy
      have hyfr : y ∈ W.frameVerts ty := (W.mem_frameVerts_iff ty y).mpr ⟨iy, jy, hfy, hcy⟩
      have hstep := W.frame_step_le_one hxfr hyfr hadj
      by_cases hty1 : ty = ℓ - d₁
      · exact Finset.mem_union_left _ (hty1 ▸ hyfr)
      · by_cases hty2 : ty = ℓ + d₁
        · exact Finset.mem_union_right _ (hty2 ▸ hyfr)
        · exact absurd ((W.mem_strictBandVerts_iff ℓ d₁ y).mpr ⟨ty, by omega, by omega, hyfr⟩) hy
    · exfalso
      rcases hfx with ⟨_, c1⟩
      have hinner : 0 < ix.1 ∧ ix.1 + 1 < 2 * q ∧ 0 < jx.1 ∧ jx.1 + 1 < 2 * q := by
        rcases c1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      rcases hbor with h | h | h | h <;> omega
  have ha_bnd : w.support[a]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) :=
    hstep_bnd _ _ (hmid_str (a + 1) (by omega) (by omega) (by omega)) ha_not
      (hstep_adj_plane a (by omega) (Or.inr (hnot_bnd _ (hmid_str (a + 1) (by omega) (by omega) (by omega))))).symm
  have hb_bnd : w.support[b]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∪ W.frameVerts (ℓ + d₁) :=
    hstep_bnd _ _ (hmid_str (b - 1) (by omega) (by omega) (by omega)) hb_not
      (by
        have := hstep_adj_plane (b - 1) (by omega) (Or.inl (hnot_bnd _ (hmid_str (b - 1) (by omega) (by omega) (by omega))))
        have hget : w.support[b - 1 + 1]'(by omega) = w.support[b]'(by omega) := by congr 1; omega
        rwa [hget] at this)
  have hall_plane : ∀ m (hm : m ≤ w.length), a ≤ m → m ≤ b → w.support[m]'(by omega) ∈ I.D.plane.verts := by
    intro m hm hm1 hm2
    by_cases h1 : m = a
    · subst h1; rcases Finset.mem_union.mp ha_bnd with h | h <;> exact W.verts_sub (W.frameVerts_sub_verts _ h)
    · by_cases h2 : m = b
      · subst h2; rcases Finset.mem_union.mp hb_bnd with h | h <;> exact W.verts_sub (W.frameVerts_sub_verts _ h)
      · exact W.verts_sub (W.frameBandVerts_sub_verts ℓ d₁ (hnot_bnd _ (hmid_str m hm (by omega) (by omega))))
  rcases Finset.mem_union.mp ha_bnd with ha_in | ha_out
  · exact ⟨a, b, .interior, ha_lt, hb_gt, ⟨huv, hadj⟩, by omega, hb_le, hall_plane, ha_bnd, hb_bnd, Or.inl ha_in, hmid_str⟩
  · exact ⟨a, b, .exterior, ha_lt, hb_gt, ⟨huv, hadj⟩, by omega, hb_le, hall_plane, ha_bnd, hb_bnd, Or.inl ha_out, hmid_str⟩

private theorem annulus_seg_hit_d3_opp (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ d₃ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (hrf : I.IsWitnessRegretFree W ℓ d₁ d₂ d₃ M)
    (e : ℕ × ℕ) (a b : ℕ) (side : Workspace.SegmentSide)
    (hann : I.IsAnnulusSeg W ℓ d₁ side (I.repWitness M) e a b)
    (hhit : ∃ (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2) (k : ℕ)
      (hk : k ≤ ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).length),
      a ≤ k ∧ k ≤ b ∧
      ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃) :
    let M' := I.repWitness M
    ∃ (hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2) (y : Workspace.Quadrant),
      (e, (a, b)) ∈ I.crossingSegs W ℓ d₁ d₂ .exterior y M' ∧
      let w := M'.varphi e.1 e.2 hp.1 hp.2
      ∃ (hab : a < b) (hb : b ≤ w.length),
        ((w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁) ∧
          w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁)) ∨
         (w.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ + d₁) ∧
          w.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts (ℓ - d₁))) := by
  classical
  intro M'
  rcases hhit with ⟨hp, k, hk, hak, hkb, hk3⟩
  rcases hann with ⟨_, hab, hb, hall_p, ha_bnd, hb_bnd, hside, hmid_str⟩
  obtain ⟨y, hy⟩ := I.observation_11_3 W ℓ d₁ α hℓd₁ hd₁α htf hvac side e a b
    ⟨hp, hab, hb, hall_p, ha_bnd, hb_bnd, hside, hmid_str⟩
  let w := M'.varphi e.1 e.2 hp.1 hp.2
  have hw_len_eq : w.length = ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).length := rfl
  have hlen := SimpleGraph.Walk.length_support w
  have hband_ab : ∀ m (hm : m ≤ w.length), a ≤ m → m ≤ b → w.support[m]'(by omega) ∈ W.frameBandVerts ℓ d₁ :=
    fun m hm h1 h2 => annulus_seg_mem_frameBand W w (by omega) hb ha_bnd hb_bnd hmid_str hm h1 h2
  have hplane_walk : ∀ (p₁ p₂ : ℕ) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ w.length), a ≤ p₁ → p₂ ≤ b →
      ∃ wp : I.D.plane.adj.Walk (w.support[p₁]'(by omega)) (w.support[p₂]'(by omega)),
        (∀ x ∈ wp.support, x ∈ W.verts) ∧
        (∀ x ∈ wp.support, ∃ (m : ℕ) (hm : m ≤ w.length), p₁ ≤ m ∧ m ≤ p₂ ∧ w.support[m]'(by omega) = x) := by
    intro p₁ p₂ hp12 hp2 ha1 hb2
    set sl := walkSlice w p₁ p₂ hp12 hp2
    obtain ⟨wp0, hwp0⟩ := I.lift_rep_walk_to_plane sl.2.2 (fun m hm => by
      have hlen_sl : sl.2.2.length = p₂ - p₁ := walkSlice_len w p₁ p₂ hp12 hp2
      rw [walkSlice_getElem w p₁ p₂ hp12 hp2 m (by omega),
          walkSlice_getElem w p₁ p₂ hp12 hp2 (m + 1) (by omega)]
      have he : s(w.support[p₁ + m]'(by omega), w.support[p₁ + (m + 1)]'(by omega)) ∈ w.edges :=
        (walk_mem_edges_iff w _).mpr ⟨p₁ + m, by omega, by simp only [Nat.add_assoc]⟩
      exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _
        (realization_adj_of_mem_edges_u M' hp.1 hp.2 he)
        (Or.inl (hband_ab (p₁ + m) (by omega) (by omega) (by omega))))
    let wp := wp0.copy (walkSlice_fst w p₁ p₂ hp12 hp2) (walkSlice_snd w p₁ p₂ hp12 hp2)
    refine ⟨wp, fun x hx => ?_, fun x hx => ?_⟩
    · rw [SimpleGraph.Walk.support_copy, hwp0] at hx
      obtain ⟨m, hm, hm1, hm2, rfl⟩ := (mem_walkSlice_support_iff w p₁ p₂ hp12 hp2 x).mp hx
      exact W.frameBandVerts_sub_verts ℓ d₁ (hband_ab m hm (by omega) (by omega))
    · rw [SimpleGraph.Walk.support_copy, hwp0] at hx
      exact (mem_walkSlice_support_iff w p₁ p₂ hp12 hp2 x).mp hx
  rcases (W.mem_frameBandVerts_iff ℓ d₃ _).mp hk3 with ⟨tk, htk1, htk2, htk_fr⟩
  have hhit_t : ∀ (p₁ p₂ t₁ t₂ t_mid : ℕ) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ w.length),
      a ≤ p₁ → p₂ ≤ b →
      w.support[p₁]'(by omega) ∈ W.frameVerts t₁ →
      w.support[p₂]'(by omega) ∈ W.frameVerts t₂ →
      ((t₁ ≤ t_mid ∧ t_mid ≤ t₂) ∨ (t₂ ≤ t_mid ∧ t_mid ≤ t₁)) →
      ∃ (m : ℕ) (hm : m ≤ w.length), a ≤ m ∧ m ≤ b ∧ w.support[m]'(by omega) ∈ W.frameVerts t_mid := by
    intro p₁ p₂ t₁ t₂ t_mid hp12 hp2 h1 h2 hp1f hp2f hmid
    obtain ⟨wp, hwpW, hwp_m⟩ := hplane_walk p₁ p₂ hp12 hp2 h1 h2
    obtain ⟨j, hj, hj_fr⟩ := W.plane_walk_hits_frame_between wp hwpW hp1f hp2f hmid
    obtain ⟨m, hm, hm1, hm2, hmeq⟩ := hwp_m _ (List.getElem_mem _)
    exact ⟨m, hm, by omega, by omega, hmeq ▸ hj_fr⟩
  have hk_sv : w.support[k]'(by omega) ∈ I.segVerts M' (e, (a, b)) := by
    have hpair : a ≤ b ∧ b ≤ w.length := ⟨le_of_lt hab, hb⟩
    unfold segVerts
    split_ifs with h1
    · dsimp only
      split_ifs with h2
      · rw [List.mem_toFinset]
        exact (mem_walkSlice_support_iff w a b (le_of_lt hab) hb _).mpr ⟨k, hk, hak, hkb, rfl⟩
      · exact absurd hpair h2
    · exact absurd hp h1
  have hnot_same : ¬ (w.support[a]'(by omega) ∈ W.frameVerts (ℓ + d₁) ∧ w.support[b]'(by omega) ∈ W.frameVerts (ℓ + d₁)) ∧
                   ¬ (w.support[a]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∧ w.support[b]'(by omega) ∈ W.frameVerts (ℓ - d₁)) := by
    constructor
    · rintro ⟨ha_out, hb_out⟩
      obtain ⟨m, hm, hm1, hm2, hm_fr⟩ := hhit_t a k (ℓ + d₁) tk (ℓ + d₂) hak hk le_rfl (by omega) ha_out htk_fr (Or.inr ⟨by omega, by omega⟩)
      exact hrf .exterior y e a b
        ⟨⟨⟨hp, hab, hb, hall_p, ha_bnd, hb_bnd, Or.inl ha_out, hmid_str⟩, hy, hp, m, hm, hm1, hm2, hm_fr⟩,
         hp, le_of_lt hab, hb, ha_out, hb_out⟩ _ hk_sv hk3
    · rintro ⟨ha_in, hb_in⟩
      obtain ⟨m, hm, hm1, hm2, hm_fr⟩ := hhit_t a k (ℓ - d₁) tk (ℓ - d₂) hak hk le_rfl (by omega) ha_in htk_fr (Or.inl ⟨by omega, by omega⟩)
      exact hrf .interior y e a b
        ⟨⟨⟨hp, hab, hb, hall_p, ha_bnd, hb_bnd, Or.inl ha_in, hmid_str⟩, hy, hp, m, hm, hm1, hm2, hm_fr⟩,
         hp, le_of_lt hab, hb, ha_in, hb_in⟩ _ hk_sv hk3
  have hopp : (w.support[a]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∧ w.support[b]'(by omega) ∈ W.frameVerts (ℓ + d₁)) ∨
              (w.support[a]'(by omega) ∈ W.frameVerts (ℓ + d₁) ∧ w.support[b]'(by omega) ∈ W.frameVerts (ℓ - d₁)) := by
    rcases Finset.mem_union.mp ha_bnd with ha1 | ha2 <;> rcases Finset.mem_union.mp hb_bnd with hb1 | hb2
    · exact absurd ⟨ha1, hb1⟩ hnot_same.2
    · exact Or.inl ⟨ha1, hb2⟩
    · exact Or.inr ⟨ha2, hb1⟩
    · exact absurd ⟨ha2, hb2⟩ hnot_same.1
  have hex_d2 : ∃ (m : ℕ) (hm : m ≤ w.length), a ≤ m ∧ m ≤ b ∧ w.support[m]'(by omega) ∈ W.frameVerts (ℓ + d₂) := by
    rcases hopp with ⟨_, hb_out⟩ | ⟨ha_out, _⟩
    · exact hhit_t k b tk (ℓ + d₁) (ℓ + d₂) hkb hb (by omega) le_rfl htk_fr hb_out (Or.inl ⟨by omega, by omega⟩)
    · exact hhit_t a k (ℓ + d₁) tk (ℓ + d₂) hak hk le_rfl (by omega) ha_out htk_fr (Or.inr ⟨by omega, by omega⟩)
  obtain ⟨m2, hm2, hm2a, hm2b, hm2_fr⟩ := hex_d2
  have hcross : I.IsCrossingSeg W ℓ d₁ d₂ .exterior y M' e a b :=
    ⟨⟨hp, hab, hb, hall_p, ha_bnd, hb_bnd,
      hopp.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1), hmid_str⟩,
     hy, hp, m2, hm2, hm2a, hm2b, hm2_fr⟩
  exact ⟨hp, y, (I.mem_crossingSegs_iff W ℓ d₁ d₂ .exterior y M' e a b).mpr hcross, hab, hb, hopp⟩

private theorem quadrant_disj_cell {q : ℕ} {y₁ y₂ : Workspace.Quadrant} (hne : y₁ ≠ y₂)
    {r₁ c₁ r₂ c₂ : Fin (2 * q)}
    (h1 : Workspace.inQuadrant q y₁ r₁ c₁) (h2 : Workspace.inQuadrant q y₂ r₂ c₂) :
    (r₁, c₁) ≠ (r₂, c₂) := by
  intro heq
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  cases y₁ <;> cases y₂ <;> simp only [Workspace.inQuadrant] at h1 h2 <;>
    first | exact hne rfl | omega

private theorem diff_quadrant_rc_disj (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ} (_hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} {M' : RootedTopoMinor H I.repGraph}
    {r₁ r₂ : ReroutedCrossing I W ℓ d₁ d₃ α M'} (hne : r₁.y ≠ r₂.y) :
    (∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) ∧
    (r₁.row, r₁.col) ≠ (r₂.row, r₂.col) ∧
    (r₁.e = r₂.e → r₁.b ≤ r₂.a ∨ r₂.b ≤ r₁.a) := by
  classical
  refine ⟨fun x hx1 hx2 => ?_, quadrant_disj_cell hne r₁.hnoose_quad r₂.hnoose_quad, fun hee => ?_⟩
  · obtain ⟨ra, ca, hqa, hca⟩ := (r₁.hY_band x hx1).2
    obtain ⟨rb, cb, hqb, hcb⟩ := (r₂.hY_band x hx2).2
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (quadrant_disj_cell hne hqa hqb)) hca hcb
  · by_contra hnot
    push Not at hnot
    have hnot_str : ∀ (r : ReroutedCrossing I W ℓ d₁ d₃ α M'),
        (M'.varphi r.e.1 r.e.2 r.hp.1 r.hp.2).support[r.a]'(by rw [SimpleGraph.Walk.length_support]; have := r.hab2; have := r.hb; omega) ∉ W.strictBandVerts ℓ d₁ := by
      intro r hstr; rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr with ⟨t, ht1, ht2, hfr⟩
      rcases r.hends_opp with ⟨ha_f, _⟩ | ⟨ha_f, _⟩
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega)) hfr ha_f
      · exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega)) hfr ha_f
    have hha1 := r₁.hab2
    have hhb1 : r₁.b ≤ (M'.varphi r₁.e.1 r₁.e.2 r₁.hp.1 r₁.hp.2).length := r₁.hb
    have hha2 := r₂.hab2
    have hhb2 : r₂.b ≤ (M'.varphi r₂.e.1 r₂.e.2 r₂.hp.1 r₂.hp.2).length := r₂.hb
    have ha_eq : r₁.a = r₂.a := by
      by_contra hne_a
      rcases lt_or_gt_of_ne hne_a with hlt | hgt
      · have h := r₁.horig_int r₂.a (le_trans (le_of_lt hnot.1) r₁.hb) hlt hnot.1
        exact hnot_str r₂ ((varphi_support_getElem_congr M' r₁.hp r₂.hp hee _ _ rfl) ▸ h)
      · have h := r₂.horig_int r₁.a (le_trans (le_of_lt hnot.2) r₂.hb) hgt hnot.2
        exact hnot_str r₁ ((varphi_support_getElem_congr M' r₂.hp r₁.hp hee.symm _ _ rfl) ▸ h)
    obtain ⟨ra, ca, hqa, hca⟩ := (r₁.hY_band _ r₁.Y.start_mem_support).2
    obtain ⟨rb, cb, hqb, hcb⟩ := (r₂.hY_band _ r₂.Y.start_mem_support).2
    have hsame_v := varphi_support_getElem_congr M' r₁.hp r₂.hp hee (k₁ := r₁.a + 1) (k₂ := r₂.a + 1)
      (by rw [SimpleGraph.Walk.length_support]; omega) (by rw [SimpleGraph.Walk.length_support]; omega) (by omega)
    exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ (quadrant_disj_cell hne hqa hqb))
      hca (hsame_v ▸ hcb)

private theorem build_rerouted_crossings (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ d₃ α β : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (hβ : β < d₃)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (hfc : I.WitnessHasFewCrossings W ℓ d₁ d₂ β M)
    (hrf : I.IsWitnessRegretFree W ℓ d₁ d₂ d₃ M) :
    let M' := I.repWitness M
    ∃ RC : List (ReroutedCrossing I W ℓ d₁ d₃ α M'),
      RC.length ≤ 4 * β ∧
      (∀ i j : Fin RC.length, i ≠ j →
        (∀ x ∈ RC[i].Y.support, x ∉ RC[j].Y.support) ∧
        (RC[i].row, RC[i].col) ≠ (RC[j].row, RC[j].col) ∧
        (RC[i].e = RC[j].e → RC[i].b ≤ RC[j].a ∨ RC[j].b ≤ RC[i].a)) ∧
      (∀ (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v)
         (k : ℕ) (hk : k ≤ (M'.varphi u v huv hadj).length),
        (M'.varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
        ∃ rc ∈ RC, rc.e = (u, v) ∧ rc.a < k ∧ k < rc.b) := by
  classical
  intro M'
  have hbuild_quad := fun y => I.build_quadrant_rerouted_crossings W hℓd₁ hd₃d₂ hd₂d₁ hd₁α hβ M htf hvac hfc y
  choose RCq hRCq_len hRCq_y hRCq_disj hRCq_cov using hbuild_quad
  let RC := RCq .upLeft ++ RCq .upRight ++ RCq .downLeft ++ RCq .downRight
  have hRC_len : RC.length ≤ 4 * β := by
    simp only [RC, List.length_append]
    have := hRCq_len .upLeft; have := hRCq_len .upRight; have := hRCq_len .downLeft; have := hRCq_len .downRight
    omega
  have hpw_quad : ∀ y : Workspace.Quadrant,
      (RCq y).Pairwise fun r₁ r₂ =>
        (∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) ∧
        (r₁.row, r₁.col) ≠ (r₂.row, r₂.col) ∧
        (r₁.e = r₂.e → r₁.b ≤ r₂.a ∨ r₂.b ≤ r₁.a) := by
    intro y
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    exact hRCq_disj y ⟨i, hi⟩ ⟨j, hj⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
  have hdiff : ∀ {y₁ y₂ : Workspace.Quadrant}, y₁ ≠ y₂ →
      ∀ r₁ ∈ RCq y₁, ∀ r₂ ∈ RCq y₂,
        (∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) ∧
        (r₁.row, r₁.col) ≠ (r₂.row, r₂.col) ∧
        (r₁.e = r₂.e → r₁.b ≤ r₂.a ∨ r₂.b ≤ r₁.a) :=
    fun hne r₁ h1 r₂ h2 =>
      I.diff_quadrant_rc_disj W (by omega) ((hRCq_y _ r₁ h1).symm ▸ (hRCq_y _ r₂ h2).symm ▸ hne)
  have hpw_RC : RC.Pairwise fun r₁ r₂ =>
      (∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) ∧
      (r₁.row, r₁.col) ≠ (r₂.row, r₂.col) ∧
      (r₁.e = r₂.e → r₁.b ≤ r₂.a ∨ r₂.b ≤ r₁.a) := by
    simp only [RC, List.pairwise_append]
    refine ⟨⟨⟨hpw_quad .upLeft, hpw_quad .upRight,
        fun r₁ h1 r₂ h2 => hdiff (by decide) r₁ h1 r₂ h2⟩,
      hpw_quad .downLeft, fun r₁ h1 r₂ h2 => by
        rw [List.mem_append] at h1
        rcases h1 with h1 | h1
        · exact hdiff (by decide) r₁ h1 r₂ h2
        · exact hdiff (by decide) r₁ h1 r₂ h2⟩,
      hpw_quad .downRight, fun r₁ h1 r₂ h2 => by
        rw [List.mem_append, List.mem_append] at h1
        rcases h1 with (h1 | h1) | h1
        · exact hdiff (by decide) r₁ h1 r₂ h2
        · exact hdiff (by decide) r₁ h1 r₂ h2
        · exact hdiff (by decide) r₁ h1 r₂ h2⟩
  refine ⟨RC, hRC_len, ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw_RC) i.1 j.1 i.2 j.2 hlt
    · have h := (List.pairwise_iff_getElem.mp hpw_RC) j.1 i.1 j.2 i.2 hgt
      exact ⟨fun x hx1 hx2 => h.1 x hx2 hx1, Ne.symm h.2.1, fun hee => (h.2.2 hee.symm).symm⟩
  · intro u v huv hadj k hk hk3
    have hk_str : (M'.varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.strictBandVerts ℓ d₁ := by
      rcases (W.mem_frameBandVerts_iff ℓ d₃ _).mp hk3 with ⟨t, ht1, ht2, hfr⟩
      exact (W.mem_strictBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hfr⟩
    obtain ⟨a, b, side, hak, hkb, hann⟩ := I.exists_annulus_seg_of_strict W hℓd₁ (by omega) M htf u v huv hadj k hk hk_str
    obtain ⟨hp, y, hcross_m, hab, hb, hopp⟩ :=
      I.annulus_seg_hit_d3_opp W hℓd₁ hd₃d₂ hd₂d₁ hd₁α M htf hvac hrf (u, v) a b side hann
        ⟨⟨huv, hadj⟩, k, hk, le_of_lt hak, le_of_lt hkb, hk3⟩
    obtain ⟨rc, hrc_y, he_eq, ha_eq, hb_eq⟩ := hRCq_cov y ((u, v), (a, b)) hcross_m ⟨hp, hab, hb, hopp⟩
    have hrc_in : rc ∈ RC := by
      simp only [RC, List.mem_append]
      cases y
      · exact Or.inl (Or.inl (Or.inl hrc_y))
      · exact Or.inl (Or.inl (Or.inr hrc_y))
      · exact Or.inl (Or.inr hrc_y)
      · exact Or.inr hrc_y
    exact ⟨rc, hrc_in, he_eq, ha_eq.symm ▸ hak, hb_eq.symm ▸ hkb⟩

/-! ## Part 4: Edge splicing and Lemma 11.6 -/

/-- Wrapper around `split_G_walk_at_rep_idx_u` with explicit `idx`, also returning `IsPath`,
suffix length, and `getElem` identities for both halves. -/
private theorem split_G_walk_at_rep_idx_full (I : FlpszInstance) {s t : ℕ}
    (w_G : I.G.graph.adj.Walk s t) (hw_p : w_G.IsPath)
    (idx : ℕ) (hidx : idx ≤ (I.repWalk w_G).length)
    (hxG0 : (I.repWalk w_G).support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    let x := (I.repWalk w_G).support[idx]'(by rw [SimpleGraph.Walk.length_support]; omega)
    ∃ (p : I.G.graph.adj.Walk s x) (q : I.G.graph.adj.Walk x t),
      w_G = p.append q ∧ p.IsPath ∧ q.IsPath ∧
      ∃ (hlen_p : (I.repWalk p).length = idx)
        (hlen_q : (I.repWalk q).length = (I.repWalk w_G).length - idx),
        (∀ k (hk : k ≤ idx),
          (I.repWalk p).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          (I.repWalk w_G).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
        (∀ k (hk : k ≤ (I.repWalk w_G).length - idx),
          (I.repWalk q).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          (I.repWalk w_G).support[idx + k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  intro x
  obtain ⟨p, q, hEq, hlen_p, hrep_eq⟩ := I.split_G_walk_at_rep_idx_u w_G hw_p hidx hxG0
  have hp_path : p.IsPath := SimpleGraph.Walk.IsPath.of_append_left (hEq ▸ hw_p)
  have hq_path : q.IsPath := SimpleGraph.Walk.IsPath.of_append_right (hEq ▸ hw_p)
  have hlen_q : (I.repWalk q).length = (I.repWalk w_G).length - idx := by
    have := congrArg SimpleGraph.Walk.length hrep_eq
    rw [SimpleGraph.Walk.length_append, hlen_p] at this; omega
  have hsup_eq : (I.repWalk w_G).support = (I.repWalk p).support.dropLast ++ (I.repWalk q).support :=
    (congrArg SimpleGraph.Walk.support hrep_eq).trans (SimpleGraph.Walk.support_append_eq_support_dropLast_append _ _)
  have hdl : (I.repWalk p).support.dropLast.length = idx := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support, hlen_p]; omega
  refine ⟨p, q, hEq, hp_path, hq_path, hlen_p, hlen_q, fun k hk => ?_, fun k hk => ?_⟩
  · by_cases hkl : k = idx
    · subst hkl
      have hlen_ps : (I.repWalk p).support.length = (I.repWalk p).length + 1 := SimpleGraph.Walk.length_support _
      have h1 : (I.repWalk p).support[k]'(by omega) =
          (I.repWalk p).support[(I.repWalk p).length]'(by omega) := by
        congr 1; exact hlen_p.symm
      exact h1.trans (walk_support_last (I.repWalk p))
    · have h1 : (I.repWalk w_G).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWalk p).support.dropLast ++ (I.repWalk q).support)[k]'(by rw [← hsup_eq, SimpleGraph.Walk.length_support]; omega) := by
        simp only [hsup_eq]
      rw [h1, List.getElem_append_left (by omega), List.getElem_dropLast]
  · have h1 : (I.repWalk w_G).support[idx + k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        ((I.repWalk p).support.dropLast ++ (I.repWalk q).support)[idx + k]'(by rw [← hsup_eq, SimpleGraph.Walk.length_support]; omega) := by
      simp only [hsup_eq]
    rw [h1, List.getElem_append_right (by omega)]
    congr 1; omega

/-- If `w` is a simple path in `I.G.graph` and `i < j` are indices of `I.repWalk w` whose vertices
lie in `I.D.G0.verts`, then those two vertices appear in the same relative order in `w.support`. -/
private theorem repWalk_G0_order (I : FlpszInstance) {s t : ℕ}
    (w : I.G.graph.adj.Walk s t) (hw : w.IsPath)
    {i j : ℕ} (hi : i ≤ (I.repWalk w).length) (hj : j ≤ (I.repWalk w).length) (hij : i < j)
    (hjG0 : (I.repWalk w).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    ∃ (p q : ℕ) (hp : p < w.support.length) (hq : q < w.support.length),
      p < q ∧
      w.support[p]'hp = (I.repWalk w).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
      w.support[q]'hq = (I.repWalk w).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  obtain ⟨w₁, w₂, h_eq, _, _, hlen1, _, hget1, _⟩ := I.split_G_walk_at_rep_idx_full w hw j hj hjG0
  have hrep_path : (I.repWalk w).IsPath := (I.repWalk_props w).2.2.1 hw
  have hne : (I.repWalk w).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
      (I.repWalk w).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
    intro heq
    have := (List.Nodup.getElem_inj_iff hrep_path.support_nodup).mp heq
    omega
  have hi_mem1 : (I.repWalk w).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ w₁.support := by
    apply (I.repWalk_props w₁).1
    rw [← hget1 i (by omega)]
    exact List.getElem_mem _
  obtain ⟨p, hp1, hp_eq⟩ := List.getElem_of_mem hi_mem1
  have hw_supp : w.support = w₁.support.dropLast ++ w₂.support :=
    (congrArg SimpleGraph.Walk.support h_eq).trans (SimpleGraph.Walk.support_append_eq_support_dropLast_append w₁ w₂)
  have hlen_w1 := SimpleGraph.Walk.length_support w₁
  have hlen_w2 := SimpleGraph.Walk.length_support w₂
  have hlen_w : w.support.length = w₁.length + w₂.length + 1 := by
    rw [hw_supp, List.length_append, List.length_dropLast, hlen_w1, hlen_w2]; omega
  have hp_lt : p < w₁.length := by
    by_contra hge
    have hp_end : p = w₁.length := by omega
    subst hp_end
    have hlast : w₁.support[w₁.length]'(by omega) =
        (I.repWalk w).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) := walk_support_last w₁
    exact hne (hp_eq.symm.trans hlast)
  refine ⟨p, w₁.length, by omega, by omega, hp_lt, ?_, ?_⟩
  · have h1 : w.support[p]'(by omega) = (w₁.support.dropLast ++ w₂.support)[p]'(by rw [← hw_supp]; omega) := by
      simp only [hw_supp]
    rw [h1, List.getElem_append_left (by rw [List.length_dropLast, hlen_w1]; omega), List.getElem_dropLast]
    exact hp_eq
  · have h1 : w.support[w₁.length]'(by omega) =
        (w₁.support.dropLast ++ w₂.support)[w₁.length]'(by rw [← hw_supp]; omega) := by
      simp only [hw_supp]
    rw [h1, List.getElem_append_right (by rw [List.length_dropLast, hlen_w1]; omega)]
    have hzero : w₁.length - w₁.support.dropLast.length = 0 := by rw [List.length_dropLast, hlen_w1]; omega
    simp only [hzero, walk_support_zero]

/-- If `L₁ <+ L₂`, any two ordered indices `i < j` of `L₁` map to ordered indices `p < q` of `L₂`. -/
private theorem sublist_order_indices {α : Type*} {L₁ L₂ : List α} (hsub : List.Sublist L₁ L₂)
    {i j : ℕ} (hi : i < L₁.length) (hj : j < L₁.length) (hij : i < j) :
    ∃ (p q : ℕ) (hp : p < L₂.length) (hq : q < L₂.length),
      p < q ∧ L₂[p]'hp = L₁[i]'hi ∧ L₂[q]'hq = L₁[j]'hj := by
  induction hsub generalizing i j with
  | slnil => simp at hi
  | cons a _ ih =>
    obtain ⟨p, q, hp, hq, hpq, hpe, hqe⟩ := ih hi hj hij
    exact ⟨p + 1, q + 1, by simp; omega, by simp; omega, by omega,
      by simpa using hpe, by simpa using hqe⟩
  | @cons_cons l₁ l₂ a _ ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < l₁.length := by simp at hj; omega
        have hmem : l₁[j']'hj' ∈ l₂ := ‹List.Sublist l₁ l₂›.subset (List.getElem_mem _)
        obtain ⟨q', hq', hq'e⟩ := List.getElem_of_mem hmem
        exact ⟨0, q' + 1, by simp, by simp; omega, by omega, rfl, by simpa using hq'e⟩
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < l₁.length := by simp at hi; omega
        have hj' : j' < l₁.length := by simp at hj; omega
        obtain ⟨p, q, hp, hq, hpq, hpe, hqe⟩ := ih hi' hj' (by omega)
        exact ⟨p + 1, q + 1, by simp; omega, by simp; omega, by omega,
          by simpa using hpe, by simpa using hqe⟩

/-- Sort the crossings of `RC` belonging to a fixed edge `e` in strictly increasing order along `e`. -/
private theorem sort_edge_crossings (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M' : RootedTopoMinor H I.repGraph}
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α M'))
    (hRC_pw : ∀ i j : Fin RC.length, i ≠ j →
      (∀ x ∈ (RC[i.1]'i.2).Y.support, x ∉ (RC[j.1]'j.2).Y.support) ∧
      ((RC[i.1]'i.2).row, (RC[i.1]'i.2).col) ≠ ((RC[j.1]'j.2).row, (RC[j.1]'j.2).col) ∧
      ((RC[i.1]'i.2).e = (RC[j.1]'j.2).e →
        (RC[i.1]'i.2).b ≤ (RC[j.1]'j.2).a ∨ (RC[j.1]'j.2).b ≤ (RC[i.1]'i.2).a))
    (e : ℕ × ℕ) :
    ∃ Ls : List (ReroutedCrossing I W ℓ d₁ d₃ α M'),
      (∀ rc, rc ∈ Ls ↔ rc ∈ RC ∧ rc.e = e) ∧
      Ls.Pairwise (fun r₁ r₂ => r₁.b ≤ r₂.a ∧ ∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) := by
  have hpw_RC : RC.Pairwise (fun r₁ r₂ =>
      (∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) ∧
      (r₁.e = r₂.e → r₁.b ≤ r₂.a ∨ r₂.b ≤ r₁.a)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    have h := hRC_pw ⟨i, hi⟩ ⟨j, hj⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    exact ⟨h.1, h.2.2⟩
  let L0 := RC.filter (fun rc => decide (rc.e = e))
  have hL0_mem : ∀ rc, rc ∈ L0 ↔ rc ∈ RC ∧ rc.e = e := fun rc => by
    simp [L0, List.mem_filter]
  have hL0_pw : L0.Pairwise (fun r₁ r₂ =>
      (∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) ∧ (r₁.b ≤ r₂.a ∨ r₂.b ≤ r₁.a)) := by
    have hf := List.Pairwise.filter (fun rc => decide (rc.e = e)) hpw_RC
    rw [List.pairwise_iff_getElem] at hf ⊢
    intro i j hi hj hlt
    have h := hf i j hi hj hlt
    have hi_e : L0[i].e = e := ((hL0_mem _).mp (List.getElem_mem hi)).2
    have hj_e : L0[j].e = e := ((hL0_mem _).mp (List.getElem_mem hj)).2
    exact ⟨h.1, h.2 (hi_e.trans hj_e.symm)⟩
  -- Insertion sort on any list with pairwise disjointness & non-overlapping intervals
  have hsort : ∀ (L : List (ReroutedCrossing I W ℓ d₁ d₃ α M')),
      L.Pairwise (fun r₁ r₂ => (∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) ∧ (r₁.b ≤ r₂.a ∨ r₂.b ≤ r₁.a)) →
      ∃ S : List (ReroutedCrossing I W ℓ d₁ d₃ α M'),
        (∀ rc, rc ∈ S ↔ rc ∈ L) ∧
        S.Pairwise (fun r₁ r₂ => r₁.b ≤ r₂.a ∧ ∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], fun _ => Iff.rfl, List.Pairwise.nil⟩
    | cons r rest ih =>
      intro hpw
      rw [List.pairwise_cons] at hpw
      obtain ⟨S, hS_mem, hS_pw⟩ := ih hpw.2
      have hr_all : ∀ s ∈ S, (∀ x ∈ r.Y.support, x ∉ s.Y.support) ∧ (r.b ≤ s.a ∨ s.b ≤ r.a) :=
        fun s hs => hpw.1 s ((hS_mem s).mp hs)
      -- Insert `r` into sorted `S`
      have hins : ∀ (T : List (ReroutedCrossing I W ℓ d₁ d₃ α M')),
          T.Pairwise (fun r₁ r₂ => r₁.b ≤ r₂.a ∧ ∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) →
          (∀ s ∈ T, (∀ x ∈ r.Y.support, x ∉ s.Y.support) ∧ (r.b ≤ s.a ∨ s.b ≤ r.a)) →
          ∃ T' : List (ReroutedCrossing I W ℓ d₁ d₃ α M'),
            (∀ rc, rc ∈ T' ↔ rc = r ∨ rc ∈ T) ∧
            T'.Pairwise (fun r₁ r₂ => r₁.b ≤ r₂.a ∧ ∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support) := by
        intro T
        induction T with
        | nil => intro _ _; exact ⟨[r], fun rc => by simp, by simp⟩
        | cons s tail ihT =>
          intro hT_pw hrT
          rw [List.pairwise_cons] at hT_pw
          have hrs := hrT s (by simp)
          rcases hrs.2 with hrb | hsb
          · refine ⟨r :: s :: tail, fun rc => by simp, ?_⟩
            rw [List.pairwise_cons]
            refine ⟨fun t ht => ?_, List.pairwise_cons.mpr hT_pw⟩
            rcases List.mem_cons.mp ht with rfl | htl
            · exact ⟨hrb, hrs.1⟩
            · have hrt := hrT t (List.mem_cons_of_mem _ htl)
              have hst := hT_pw.1 t htl
              have h1 := r.hab2; have h2 := s.hab2; have h3 := t.hab2
              exact ⟨by omega, hrt.1⟩
          · obtain ⟨tail', htail'_mem, htail'_pw⟩ := ihT hT_pw.2 (fun t ht => hrT t (List.mem_cons_of_mem _ ht))
            refine ⟨s :: tail', fun rc => by simp [htail'_mem]; tauto, ?_⟩
            rw [List.pairwise_cons]
            refine ⟨fun t ht => ?_, htail'_pw⟩
            rcases (htail'_mem t).mp ht with rfl | htl
            · exact ⟨hsb, fun x hxs hxr => hrs.1 x hxr hxs⟩
            · exact hT_pw.1 t htl
      obtain ⟨S', hS'_mem, hS'_pw⟩ := hins S hS_pw hr_all
      exact ⟨S', fun rc => by simp [hS'_mem, hS_mem], hS'_pw⟩
  obtain ⟨Ls, hLs_mem, hLs_pw⟩ := hsort L0 hL0_pw
  exact ⟨Ls, fun rc => (hLs_mem rc).trans (hL0_mem rc), hLs_pw⟩

/-- Untouched-piece vertex/edge properties for a subwalk `p` of `M.varphi u v` whose `repWalk`
covers `wM'[L .. R]` without hitting `W.frameBandVerts ℓ d₃`. -/
private theorem untouched_piece_props (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₃ : ℕ}
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    {L R : ℕ} (hLR : L ≤ R) (hR : R ≤ ((I.repWitness M).varphi u v huv hadj).length)
    (p : I.G.graph.adj.Walk
      (((I.repWitness M).varphi u v huv hadj).support[L]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (((I.repWitness M).varphi u v huv hadj).support[R]'(by rw [SimpleGraph.Walk.length_support]; omega)))
    (hp_path : p.IsPath)
    (hp_v : ∀ x ∈ p.support, x ∈ (M.varphi u v huv hadj).support)
    (hp_e : ∀ e ∈ p.edges, e ∈ (M.varphi u v huv hadj).edges)
    (hp_rlen : (I.repWalk p).length = R - L)
    (hp_rget : ∀ k (hk : k ≤ (I.repWalk p).length),
      (I.repWalk p).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi u v huv hadj).support[L + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hno_d3 : ∀ k (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), L ≤ k → k ≤ R →
      ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameBandVerts ℓ d₃) :
    (∀ x ∈ p.support,
      x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
      (x ∈ I.D.G0.verts →
        ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), L ≤ k ∧ k ≤ R ∧
          ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
      (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
          (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
          L ≤ k₁ ∧ k₁ ≤ R ∧ L ≤ k₂ ∧ k₂ ≤ R ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F)) ∧
    (∀ a b, s(a, b) ∈ p.edges → s(a, b) ∈ (M.varphi u v huv hadj).edges ∧ a ∉ W.frameBandVerts ℓ d₃ ∧ b ∉ W.frameBandVerts ℓ d₃) := by
  classical
  have hlen_M' := SimpleGraph.Walk.length_support ((I.repWitness M).varphi u v huv hadj)
  have hV : ∀ x ∈ p.support,
      x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
      (x ∈ I.D.G0.verts →
        ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), L ≤ k ∧ k ≤ R ∧
          ((I.repWitness M).varphi u v huv hadj).support[k]'(by omega) = x) ∧
      (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
          (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
          L ≤ k₁ ∧ k₁ ≤ R ∧ L ≤ k₂ ∧ k₂ ≤ R ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by omega) ≠
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by omega) ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by omega) ∈ I.D.ports F ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by omega) ∈ I.D.ports F) := by
    intro x hx
    have hxG0_idx : x ∈ I.D.G0.verts →
        ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), L ≤ k ∧ k ≤ R ∧
          ((I.repWitness M).varphi u v huv hadj).support[k]'(by omega) = x := by
      intro hxG0
      have hxrep := (I.repWalk_props p).2.1 x hx hxG0
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hxrep
      have hj' : j ≤ (I.repWalk p).length := by rw [SimpleGraph.Walk.length_support] at hj; omega
      exact ⟨L + j, by omega, by omega, by omega, (hp_rget j hj').symm.trans hjeq⟩
    have hx_not_d3 : x ∉ W.frameBandVerts ℓ d₃ := by
      intro hxd3
      have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hxd3)
      obtain ⟨k, hk, hLk, hkR, hkeq⟩ := hxG0_idx hxG0
      exact hno_d3 k hk hLk hkR (hkeq ▸ hxd3)
    refine ⟨hp_v x hx, hx_not_d3, hxG0_idx, fun F hF hFne hxI => ?_⟩
    have hF_ext : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ d₁) := fun z hz =>
      (I.mem_extRegion_iff (W.frameBandVerts ℓ d₁) z).mpr (Or.inr ⟨F, hF, hFne, hz⟩)
    have hnot_int_end : ∀ m (hm : m ≤ ((I.repWitness M).varphi u v huv hadj).length),
        ((I.repWitness M).varphi u v huv hadj).support[m]'(by omega) ∉ I.D.interior F := by
      intro m hm
      exact (I.observation_11_1 W ℓ d₁ htf).1 F hF hFne _
        (mem_realization_verts_of_varphi_u (I.repWitness M) huv hadj (List.getElem_mem _))
    have hno_A_edge : ∀ a ∈ I.A, ∀ z ∈ F.verts, s(a, z) ∉ p.edges := by
      intro a ha z hz he
      exact htf.2 a ha z (hF_ext hz) (realization_adj_of_mem_edges_u M huv hadj (hp_e _ he))
    obtain ⟨z₁, z₂, hzne, hz1P, hz2P, hz1r, hz2r⟩ :=
      I.two_ports_of_mem_flap_interior_u hF p hp_path
        (hnot_int_end L (by omega)) (hnot_int_end R hR) hno_A_edge hx hxI
    obtain ⟨j₁, hj₁, hj1eq⟩ := List.getElem_of_mem hz1r
    have hj1' : j₁ ≤ (I.repWalk p).length := by rw [SimpleGraph.Walk.length_support] at hj₁; omega
    obtain ⟨j₂, hj₂, hj2eq⟩ := List.getElem_of_mem hz2r
    have hj2' : j₂ ≤ (I.repWalk p).length := by rw [SimpleGraph.Walk.length_support] at hj₂; omega
    have h1eq : ((I.repWitness M).varphi u v huv hadj).support[L + j₁]'(by omega) = z₁ := (hp_rget j₁ hj1').symm.trans hj1eq
    have h2eq : ((I.repWitness M).varphi u v huv hadj).support[L + j₂]'(by omega) = z₂ := (hp_rget j₂ hj2').symm.trans hj2eq
    exact ⟨L + j₁, L + j₂, by omega, by omega, by omega, by omega, by omega, by omega,
      by rw [h1eq, h2eq]; exact hzne, h1eq.symm ▸ hz1P, h2eq.symm ▸ hz2P⟩
  refine ⟨hV, fun a b hab => ?_⟩
  have ha : a ∈ p.support := p.fst_mem_support_of_mem_edges hab
  have hb : b ∈ p.support := p.snd_mem_support_of_mem_edges hab
  exact ⟨hp_e _ hab, (hV a ha).2.1, (hV b hb).2.1⟩

private theorem mem_support_append_u {G : SimpleGraph ℕ} {a b c : ℕ}
    (p : G.Walk a b) (q : G.Walk b c) {x : ℕ} :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [SimpleGraph.Walk.support_append_eq_support_dropLast_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl (List.mem_of_mem_dropLast h)
    · exact Or.inr h
  · rintro (h | h)
    · by_cases hxb : x = b
      · exact Or.inr (hxb ▸ q.start_mem_support)
      · left
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
        have hlen := SimpleGraph.Walk.length_support p
        have hi_lt : i < p.length := by
          by_contra hge
          have heq : i = p.length := by omega
          subst heq; exact hxb (walk_support_last p)
        have hi_dl : i < p.support.dropLast.length := by rw [List.length_dropLast, hlen]; omega
        have heq_dl : p.support.dropLast[i]'hi_dl = p.support[i]'hi := List.getElem_dropLast _
        exact heq_dl ▸ List.getElem_mem hi_dl
    · exact Or.inr h

/-- Helper for splicing a sorted list of crossings `Ls` into a suffix `w_suf` of `M.varphi u v`. -/
private theorem splice_cons_verts (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))
    (rest : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    {pos : ℕ} (hrc_pos : pos ≤ rc.a + 1)
    {s₁ s₂ s₃ s₄ : ℕ}
    (p_pref : I.G.graph.adj.Walk s₁ s₂)
    (YG_c : I.G.graph.adj.Walk s₂ s₃)
    (w_rest : I.G.graph.adj.Walk s₃ s₄)
    (hYGc_supp : YG_c.support = rc.Y_G.support)
    (hpw_head : ∀ rc' ∈ rest, rc.b ≤ rc'.a ∧ ∀ x ∈ rc.Y.support, x ∉ rc'.Y.support)
    (hpref_V : ∀ x ∈ p_pref.support,
      x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
      (x ∈ I.D.G0.verts →
        ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
          pos ≤ k ∧ k ≤ rc.a + 1 ∧
          ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x) ∧
      (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
          (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
          pos ≤ k₁ ∧ k₁ ≤ rc.a + 1 ∧ pos ≤ k₂ ∧ k₂ ≤ rc.a + 1 ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F))
    (hrest_V : ∀ x ∈ w_rest.support,
      (∃ rc' ∈ rest, x ∈ rc'.Y_G.support) ∨
      (x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
       (x ∈ I.D.G0.verts →
          ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
            rc.b - 1 ≤ k ∧
            ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x ∧
            ∀ rc' ∈ rest, ¬(rc'.a + 1 < k ∧ k < rc'.b - 1)) ∧
       (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
          ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
            (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
            rc.b - 1 ≤ k₁ ∧ rc.b - 1 ≤ k₂ ∧
            (∀ rc' ∈ rest, ¬(rc'.a + 1 < k₁ ∧ k₁ < rc'.b - 1)) ∧
            (∀ rc' ∈ rest, ¬(rc'.a + 1 < k₂ ∧ k₂ < rc'.b - 1)) ∧
            ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
            ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
            ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
            ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F))) :
    ∀ x ∈ (p_pref.append (YG_c.append w_rest)).support,
      (∃ rc' ∈ rc :: rest, x ∈ rc'.Y_G.support) ∨
      (x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
       (x ∈ I.D.G0.verts →
          ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
            pos ≤ k ∧
            ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x ∧
            ∀ rc' ∈ rc :: rest, ¬(rc'.a + 1 < k ∧ k < rc'.b - 1)) ∧
       (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
          ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
            (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
            pos ≤ k₁ ∧ pos ≤ k₂ ∧
            (∀ rc' ∈ rc :: rest, ¬(rc'.a + 1 < k₁ ∧ k₁ < rc'.b - 1)) ∧
            (∀ rc' ∈ rc :: rest, ¬(rc'.a + 1 < k₂ ∧ k₂ < rc'.b - 1)) ∧
            ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
            ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
            ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
            ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F)) := by
  have hrc_ab2 := rc.hab2
  have hnot_pref : ∀ k, k ≤ rc.a + 1 → ∀ rc' ∈ rc :: rest, ¬(rc'.a + 1 < k ∧ k < rc'.b - 1) := by
    intro k hka rc' hrc'
    rcases List.mem_cons.mp hrc' with rfl | htl
    · omega
    · have := (hpw_head rc' htl).1; omega
  have hnot_rest : ∀ k, rc.b - 1 ≤ k → (∀ rc' ∈ rest, ¬(rc'.a + 1 < k ∧ k < rc'.b - 1)) →
      ∀ rc' ∈ rc :: rest, ¬(rc'.a + 1 < k ∧ k < rc'.b - 1) := by
    intro k hbk hr rc' hrc'
    rcases List.mem_cons.mp hrc' with rfl | htl
    · omega
    · exact hr rc' htl
  intro x hx
  rcases (mem_support_append_u p_pref (YG_c.append w_rest)).mp hx with hxp | hxr
  · right
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hpref_V x hxp
    refine ⟨hv1, hv2, fun hG0 => ?_, fun F hF hFne hxI => ?_⟩
    · obtain ⟨k, hk, hpk, hka, hkeq⟩ := hv3 hG0
      exact ⟨k, hk, hpk, hkeq, hnot_pref k hka⟩
    · obtain ⟨k₁, k₂, hk₁, hk₂, hp1, h1a, hp2, h2a, hne, h1P, h2P⟩ := hv4 F hF hFne hxI
      exact ⟨k₁, k₂, hk₁, hk₂, hp1, hp2, hnot_pref k₁ h1a, hnot_pref k₂ h2a, hne, h1P, h2P⟩
  · rcases (mem_support_append_u YG_c w_rest).mp hxr with hxYG | hxrest
    · exact Or.inl ⟨rc, by simp, hYGc_supp ▸ hxYG⟩
    · rcases hrest_V x hxrest with ⟨rc', hrc', hxYG'⟩ | ⟨hv1, hv2, hv3, hv4⟩
      · exact Or.inl ⟨rc', List.mem_cons_of_mem _ hrc', hxYG'⟩
      · right
        refine ⟨hv1, hv2, fun hG0 => ?_, fun F hF hFne hxI => ?_⟩
        · obtain ⟨k, hk, hbk, hkeq, hnr⟩ := hv3 hG0
          exact ⟨k, hk, by omega, hkeq, hnot_rest k hbk hnr⟩
        · obtain ⟨k₁, k₂, hk₁, hk₂, hb1, hb2, h1r, h2r, hne, h1P, h2P⟩ := hv4 F hF hFne hxI
          exact ⟨k₁, k₂, hk₁, hk₂, by omega, by omega, hnot_rest k₁ hb1 h1r, hnot_rest k₂ hb2 h2r, hne, h1P, h2P⟩

private theorem splice_cons_order (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))
    (rest : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    {s₁ s₂ s₃ s₄ : ℕ}
    (p_pref : I.G.graph.adj.Walk s₁ s₂)
    (YG_c : I.G.graph.adj.Walk s₂ s₃)
    (w_rest : I.G.graph.adj.Walk s₃ s₄)
    (hYGc_supp : YG_c.support = rc.Y_G.support)
    (hpw_head : ∀ rc' ∈ rest, rc.b ≤ rc'.a ∧ ∀ x ∈ rc.Y.support, x ∉ rc'.Y.support)
    (hpref_nod3 : ∀ x ∈ p_pref.support, x ∉ W.frameBandVerts ℓ d₃)
    (hrest_V : ∀ x ∈ w_rest.support, (∃ rc' ∈ rest, x ∈ rc'.Y_G.support) ∨ x ∉ W.frameBandVerts ℓ d₃)
    (hrest_O : ∀ rc₀ ∈ rest, ∀ i j (hi : i < w_rest.support.length) (hj : j < w_rest.support.length), i < j →
      w_rest.support[i]'hi ∈ rc₀.Y.support → w_rest.support[i]'hi ∈ W.frameBandVerts ℓ d₃ →
      w_rest.support[j]'hj ∈ rc₀.Y.support → w_rest.support[j]'hj ∈ W.frameBandVerts ℓ d₃ →
      ∃ (p q : ℕ) (hp : p < rc₀.Y_G.support.length) (hq : q < rc₀.Y_G.support.length),
        p < q ∧ rc₀.Y_G.support[p]'hp = w_rest.support[i]'hi ∧ rc₀.Y_G.support[q]'hq = w_rest.support[j]'hj) :
    let w_out := p_pref.append (YG_c.append w_rest)
    ∀ rc₀ ∈ rc :: rest, ∀ i j (hi : i < w_out.support.length) (hj : j < w_out.support.length), i < j →
      w_out.support[i]'hi ∈ rc₀.Y.support → w_out.support[i]'hi ∈ W.frameBandVerts ℓ d₃ →
      w_out.support[j]'hj ∈ rc₀.Y.support → w_out.support[j]'hj ∈ W.frameBandVerts ℓ d₃ →
      ∃ (p q : ℕ) (hp : p < rc₀.Y_G.support.length) (hq : q < rc₀.Y_G.support.length),
        p < q ∧ rc₀.Y_G.support[p]'hp = w_out.support[i]'hi ∧ rc₀.Y_G.support[q]'hq = w_out.support[j]'hj := by
  classical
  intro w_out
  have hrest_no_rcY : ∀ x ∈ w_rest.support, x ∈ rc.Y.support → x ∈ W.frameBandVerts ℓ d₃ → False := by
    intro x hx hxY hxd3
    rcases hrest_V x hx with ⟨rc', hrc', hxYG'⟩ | hnotd3
    · rcases rc'.hYG_v x hxYG' with hxY' | ⟨F, _, hxI, _⟩
      · exact (hpw_head rc' hrc').2 x hxY hxY'
      · exact (Finset.mem_sdiff.mp hxI).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hxd3))
    · exact hnotd3 hxd3
  intro rc₀ hrc₀ i j hi hj hij hiY hid3 hjY hjd3
  have hw_out_supp : w_out.support = p_pref.support.dropLast ++ (YG_c.support.dropLast ++ w_rest.support) := by
    simp only [w_out, SimpleGraph.Walk.support_append_eq_support_dropLast_append]
  have hnot_pref : ∀ idx (hidx : idx < p_pref.support.dropLast.length),
      w_out.support[idx]'(by rw [hw_out_supp, List.length_append]; omega) ∉ W.frameBandVerts ℓ d₃ := by
    intro idx hidx
    have hdl_p : p_pref.support.dropLast.length = p_pref.support.length - 1 := List.length_dropLast
    have h1 : w_out.support[idx]'(by rw [hw_out_supp, List.length_append]; omega) =
        p_pref.support[idx]'(by omega) := by
      have h2 : w_out.support[idx]'(by rw [hw_out_supp, List.length_append]; omega) =
          (p_pref.support.dropLast ++ (YG_c.support.dropLast ++ w_rest.support))[idx]'(by rw [List.length_append]; omega) := by
        simp only [hw_out_supp]
      rw [h2, List.getElem_append_left hidx, List.getElem_dropLast]
    rw [h1]; exact hpref_nod3 _ (List.getElem_mem _)
  have hi_ge : p_pref.support.dropLast.length ≤ i := by
    by_contra hlt; exact hnot_pref i (by omega) hid3
  have hj_ge : p_pref.support.dropLast.length ≤ j := by omega
  let i' := i - p_pref.support.dropLast.length
  let j' := j - p_pref.support.dropLast.length
  have hi'_lt : i' < (YG_c.support.dropLast ++ w_rest.support).length := by
    rw [hw_out_supp, List.length_append] at hi; omega
  have hj'_lt : j' < (YG_c.support.dropLast ++ w_rest.support).length := by
    rw [hw_out_supp, List.length_append] at hj; omega
  have hgi : w_out.support[i]'hi = (YG_c.support.dropLast ++ w_rest.support)[i']'hi'_lt := by
    have h1 : w_out.support[i]'hi = (p_pref.support.dropLast ++ (YG_c.support.dropLast ++ w_rest.support))[i]'(by rw [← hw_out_supp]; exact hi) := by
      simp only [hw_out_supp]
    rw [h1, List.getElem_append_right hi_ge]
  have hgj : w_out.support[j]'hj = (YG_c.support.dropLast ++ w_rest.support)[j']'hj'_lt := by
    have h1 : w_out.support[j]'hj = (p_pref.support.dropLast ++ (YG_c.support.dropLast ++ w_rest.support))[j]'(by rw [← hw_out_supp]; exact hj) := by
      simp only [hw_out_supp]
    rw [h1, List.getElem_append_right hj_ge]
  have hdl_YG : YG_c.support.dropLast.length = YG_c.support.length - 1 := List.length_dropLast
  rcases List.mem_cons.mp hrc₀ with rfl | hrest_m
  · have hi'_in : i' < YG_c.support.dropLast.length := by
      by_contra hge
      have hm : w_out.support[i]'hi ∈ w_rest.support := by
        rw [hgi, List.getElem_append_right (by omega)]; exact List.getElem_mem _
      exact hrest_no_rcY _ hm hiY hid3
    have hj'_in : j' < YG_c.support.dropLast.length := by
      by_contra hge
      have hm : w_out.support[j]'hj ∈ w_rest.support := by
        rw [hgj, List.getElem_append_right (by omega)]; exact List.getElem_mem _
      exact hrest_no_rcY _ hm hjY hjd3
    have hlen_YG : YG_c.support.length = rc₀.Y_G.support.length := by rw [hYGc_supp]
    refine ⟨i', j', by omega, by omega, by omega, ?_, ?_⟩
    · rw [hgi, List.getElem_append_left hi'_in, List.getElem_dropLast]; simp only [hYGc_supp]
    · rw [hgj, List.getElem_append_left hj'_in, List.getElem_dropLast]; simp only [hYGc_supp]
  · have hnot_YG : ∀ idx (hidx : idx < YG_c.support.dropLast.length),
        (YG_c.support.dropLast ++ w_rest.support)[idx]'(by rw [List.length_append]; omega) ∈ rc₀.Y.support →
        (YG_c.support.dropLast ++ w_rest.support)[idx]'(by rw [List.length_append]; omega) ∈ W.frameBandVerts ℓ d₃ → False := by
      intro idx hidx hxY hxd3
      rw [List.getElem_append_left hidx, List.getElem_dropLast] at hxY hxd3
      have hm : YG_c.support[idx]'(by omega) ∈ rc.Y_G.support := hYGc_supp ▸ List.getElem_mem _
      rcases rc.hYG_v _ hm with hxY1 | ⟨F, _, hxI, _⟩
      · exact (hpw_head rc₀ hrest_m).2 _ hxY1 hxY
      · exact (Finset.mem_sdiff.mp hxI).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hxd3))
    have hi'_ge : YG_c.support.dropLast.length ≤ i' := by
      by_contra hlt; exact hnot_YG i' (by omega) (hgi ▸ hiY) (hgi ▸ hid3)
    have hj'_ge : YG_c.support.dropLast.length ≤ j' := by omega
    have hgi' : w_out.support[i]'hi = w_rest.support[i' - YG_c.support.dropLast.length]'(by rw [List.length_append] at hi'_lt; omega) := by
      rw [hgi, List.getElem_append_right hi'_ge]
    have hgj' : w_out.support[j]'hj = w_rest.support[j' - YG_c.support.dropLast.length]'(by rw [List.length_append] at hj'_lt; omega) := by
      rw [hgj, List.getElem_append_right hj'_ge]
    obtain ⟨p, q, hp, hq, hpq, hpe, hqe⟩ := hrest_O rc₀ hrest_m
      (i' - YG_c.support.dropLast.length) (j' - YG_c.support.dropLast.length)
      (by rw [List.length_append] at hi'_lt; omega) (by rw [List.length_append] at hj'_lt; omega) (by omega)
      (hgi' ▸ hiY) (hgi' ▸ hid3) (hgj' ▸ hjY) (hgj' ▸ hjd3)
    exact ⟨p, q, hp, hq, hpq, hpe.trans hgi'.symm, hqe.trans hgj'.symm⟩

private theorem splice_cons_split (I : FlpszInstance)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    {pos k₁ k₂ : ℕ} (hpos_k1 : pos ≤ k₁) (hk1_k2 : k₁ ≤ k₂)
    (hk2_le : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length)
    (w_suf : I.G.graph.adj.Walk
      (((I.repWitness M).varphi u v huv hadj).support[pos]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (M.phi v))
    (hw_suf_path : w_suf.IsPath)
    (hw_suf_sub_v : ∀ x ∈ w_suf.support, x ∈ (M.varphi u v huv hadj).support)
    (hw_suf_sub_e : ∀ e ∈ w_suf.edges, e ∈ (M.varphi u v huv hadj).edges)
    (hw_suf_rep_len : (I.repWalk w_suf).length = ((I.repWitness M).varphi u v huv hadj).length - pos)
    (hw_suf_rep_get : ∀ k (hk : k ≤ (I.repWalk w_suf).length),
      (I.repWalk w_suf).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi u v huv hadj).support[pos + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hk1_G0 : ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts)
    (hk2_G0 : ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    ∃ (p_pref : I.G.graph.adj.Walk
        (((I.repWitness M).varphi u v huv hadj).support[pos]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega)))
      (w_tail : I.G.graph.adj.Walk
        (((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (M.phi v)),
      p_pref.IsPath ∧
      (∀ x ∈ p_pref.support, x ∈ (M.varphi u v huv hadj).support) ∧
      (∀ e ∈ p_pref.edges, e ∈ (M.varphi u v huv hadj).edges) ∧
      ∃ (_ : (I.repWalk p_pref).length = k₁ - pos),
      (∀ k (hk : k ≤ (I.repWalk p_pref).length),
        (I.repWalk p_pref).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        ((I.repWitness M).varphi u v huv hadj).support[pos + k]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∧
      w_tail.IsPath ∧
      (∀ x ∈ w_tail.support, x ∈ (M.varphi u v huv hadj).support) ∧
      (∀ e ∈ w_tail.edges, e ∈ (M.varphi u v huv hadj).edges) ∧
      ∃ (_ : (I.repWalk w_tail).length = ((I.repWitness M).varphi u v huv hadj).length - k₂),
      (∀ k (hk : k ≤ (I.repWalk w_tail).length),
        (I.repWalk w_tail).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        ((I.repWitness M).varphi u v huv hadj).support[k₂ + k]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  have hlen_M' := SimpleGraph.Walk.length_support ((I.repWitness M).varphi u v huv hadj)
  have hk1_le : k₁ - pos ≤ (I.repWalk w_suf).length := by omega
  have hk1_eq : (I.repWalk w_suf).support[k₁ - pos]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by omega) := by
    rw [hw_suf_rep_get (k₁ - pos) hk1_le]; congr 1; omega
  obtain ⟨p_pref0, w_after, hsplit1, hp_pref0_path, hw_after_path, hp_pref0_rlen, hw_after_rlen, hp_pref0_rget, hw_after_rget⟩ :=
    I.split_G_walk_at_rep_idx_full w_suf hw_suf_path (k₁ - pos) hk1_le (hk1_eq ▸ hk1_G0)
  have hk2_le' : k₂ - k₁ ≤ (I.repWalk w_after).length := by omega
  have hk2_eq : (I.repWalk w_after).support[k₂ - k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by omega) := by
    rw [hw_after_rget _ (by omega), hw_suf_rep_get _ (by omega)]; congr 1; omega
  obtain ⟨_, w_tail0, hsplit2, _, hw_tail0_path, _, hw_tail0_rlen, _, hw_tail0_rget⟩ :=
    I.split_G_walk_at_rep_idx_full w_after hw_after_path (k₂ - k₁) hk2_le' (hk2_eq ▸ hk2_G0)
  let p_pref := p_pref0.copy rfl hk1_eq
  let w_tail := w_tail0.copy hk2_eq rfl
  have hp_rlen : (I.repWalk p_pref).length = k₁ - pos :=
    (I.repWalk_copy_length rfl hk1_eq p_pref0).trans hp_pref0_rlen
  have ht_rlen : (I.repWalk w_tail).length = ((I.repWitness M).varphi u v huv hadj).length - k₂ := by
    rw [I.repWalk_copy_length hk2_eq rfl w_tail0, hw_tail0_rlen, hw_after_rlen, hw_suf_rep_len]; omega
  refine ⟨p_pref, w_tail, walk_copy_isPath rfl hk1_eq p_pref0 hp_pref0_path, ?_, ?_, hp_rlen, ?_,
    walk_copy_isPath hk2_eq rfl w_tail0 hw_tail0_path, ?_, ?_, ht_rlen, ?_⟩
  · intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
    exact hw_suf_sub_v x (hsplit1 ▸ (mem_support_append_u p_pref0 w_after).mpr (Or.inl hx))
  · intro e he; rw [SimpleGraph.Walk.edges_copy] at he
    exact hw_suf_sub_e e (hsplit1 ▸ (by rw [SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ he))
  · intro k hk
    rw [I.repWalk_copy_getElem rfl hk1_eq p_pref0 k _ (by rw [SimpleGraph.Walk.length_support]; omega),
        hp_pref0_rget k (by omega), hw_suf_rep_get k (by omega)]
  · intro x hx; rw [SimpleGraph.Walk.support_copy] at hx
    exact hw_suf_sub_v x (hsplit1 ▸ (mem_support_append_u p_pref0 w_after).mpr (Or.inr
      (hsplit2 ▸ (mem_support_append_u _ w_tail0).mpr (Or.inr hx))))
  · intro e he; rw [SimpleGraph.Walk.edges_copy] at he
    exact hw_suf_sub_e e (hsplit1 ▸ (by
      rw [SimpleGraph.Walk.edges_append]; apply List.mem_append_right
      rw [hsplit2, SimpleGraph.Walk.edges_append]; exact List.mem_append_right _ he))
  · intro k hk
    rw [I.repWalk_copy_getElem hk2_eq rfl w_tail0 k _ (by rw [SimpleGraph.Walk.length_support]; omega),
        hw_tail0_rget k (by omega), hw_after_rget _ (by omega), hw_suf_rep_get _ (by omega)]
    congr 1; omega

private theorem splice_nil_case (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (pos : ℕ) (hpos_le : pos ≤ ((I.repWitness M).varphi u v huv hadj).length)
    (w_suf : I.G.graph.adj.Walk
      (((I.repWitness M).varphi u v huv hadj).support[pos]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (M.phi v))
    (hw_suf_path : w_suf.IsPath)
    (hw_suf_sub_v : ∀ x ∈ w_suf.support, x ∈ (M.varphi u v huv hadj).support)
    (hw_suf_sub_e : ∀ e ∈ w_suf.edges, e ∈ (M.varphi u v huv hadj).edges)
    (hw_suf_rep_len : (I.repWalk w_suf).length = ((I.repWitness M).varphi u v huv hadj).length - pos)
    (hw_suf_rep_get : ∀ k (hk : k ≤ (I.repWalk w_suf).length),
      (I.repWalk w_suf).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi u v huv hadj).support[pos + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hcov_suf : ∀ k (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), pos ≤ k →
      ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ rc ∈ ([] : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))), rc.a < k ∧ k < rc.b) :
    ∃ w_out : I.G.graph.adj.Walk
        (((I.repWitness M).varphi u v huv hadj).support[pos]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (M.phi v),
      (∀ x ∈ w_out.support,
        (∃ rc ∈ ([] : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))), x ∈ rc.Y_G.support) ∨
        (x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
         (x ∈ I.D.G0.verts →
            ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
              pos ≤ k ∧
              ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x ∧
              ∀ rc ∈ ([] : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))), ¬(rc.a + 1 < k ∧ k < rc.b - 1)) ∧
         (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
            ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
              (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
              pos ≤ k₁ ∧ pos ≤ k₂ ∧
              (∀ rc ∈ ([] : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))), ¬(rc.a + 1 < k₁ ∧ k₁ < rc.b - 1)) ∧
              (∀ rc ∈ ([] : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))), ¬(rc.a + 1 < k₂ ∧ k₂ < rc.b - 1)) ∧
              ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
              ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
              ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
              ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F))) ∧
      (∀ a b, s(a, b) ∈ w_out.edges →
        (∃ rc ∈ ([] : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))), s(a, b) ∈ rc.Y_G.edges) ∨
        (s(a, b) ∈ (M.varphi u v huv hadj).edges ∧ a ∉ W.frameBandVerts ℓ d₃ ∧ b ∉ W.frameBandVerts ℓ d₃)) ∧
      (∀ rc ∈ ([] : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))),
        ∀ i j (hi : i < w_out.support.length) (hj : j < w_out.support.length), i < j →
        w_out.support[i]'hi ∈ rc.Y.support → w_out.support[i]'hi ∈ W.frameBandVerts ℓ d₃ →
        w_out.support[j]'hj ∈ rc.Y.support → w_out.support[j]'hj ∈ W.frameBandVerts ℓ d₃ →
        ∃ (p q : ℕ) (hp : p < rc.Y_G.support.length) (hq : q < rc.Y_G.support.length),
          p < q ∧ rc.Y_G.support[p]'hp = w_out.support[i]'hi ∧ rc.Y_G.support[q]'hq = w_out.support[j]'hj) := by
  have hlen_M' := SimpleGraph.Walk.length_support ((I.repWitness M).varphi u v huv hadj)
  have hno_d3 : ∀ k (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), pos ≤ k →
      k ≤ ((I.repWitness M).varphi u v huv hadj).length →
      ((I.repWitness M).varphi u v huv hadj).support[k]'(by omega) ∉ W.frameBandVerts ℓ d₃ := by
    intro k hk hpk _ hkd3
    obtain ⟨rc, hrc, _⟩ := hcov_suf k hk hpk hkd3
    simp at hrc
  have hcopy_end : ((I.repWitness M).varphi u v huv hadj).support[((I.repWitness M).varphi u v huv hadj).length]'(by omega) = M.phi v :=
    walk_support_last ((I.repWitness M).varphi u v huv hadj)
  let p := w_suf.copy rfl hcopy_end.symm
  have hp_rlen : (I.repWalk p).length = ((I.repWitness M).varphi u v huv hadj).length - pos :=
    (I.repWalk_copy_length rfl hcopy_end.symm w_suf).trans hw_suf_rep_len
  have hp_rget : ∀ k (hk : k ≤ (I.repWalk p).length),
      (I.repWalk p).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi u v huv hadj).support[pos + k]'(by omega) := fun k hk =>
    (I.repWalk_copy_getElem rfl hcopy_end.symm w_suf k _ (by rw [SimpleGraph.Walk.length_support]; omega)).trans
      (hw_suf_rep_get k (by omega))
  obtain ⟨hV, hE⟩ := I.untouched_piece_props htf huv hadj hpos_le le_rfl p
    (walk_copy_isPath rfl hcopy_end.symm w_suf hw_suf_path)
    (by intro x hx; rw [SimpleGraph.Walk.support_copy] at hx; exact hw_suf_sub_v x hx)
    (by intro e he; rw [SimpleGraph.Walk.edges_copy] at he; exact hw_suf_sub_e e he)
    hp_rlen hp_rget hno_d3
  refine ⟨w_suf, fun x hx => Or.inr ?_, fun a b hab => Or.inr ?_, fun rc hrc => by simp at hrc⟩
  · have hx' : x ∈ p.support := by rw [SimpleGraph.Walk.support_copy]; exact hx
    obtain ⟨hv1, hv2, hv3, hv4⟩ := hV x hx'
    refine ⟨hv1, hv2, fun hG0 => ?_, fun F hF hFne hxI => ?_⟩
    · obtain ⟨k, hk, hpk, _, heq⟩ := hv3 hG0
      exact ⟨k, hk, hpk, heq, fun rc hrc => by simp at hrc⟩
    · obtain ⟨k₁, k₂, hk₁, hk₂, hp1, _, hp2, _, hne, h1, h2⟩ := hv4 F hF hFne hxI
      exact ⟨k₁, k₂, hk₁, hk₂, hp1, hp2, fun rc hrc => by simp at hrc, fun rc hrc => by simp at hrc, hne, h1, h2⟩
  · have hab' : s(a, b) ∈ p.edges := by rw [SimpleGraph.Walk.edges_copy]; exact hab
    exact hE a b hab'

private theorem splice_cons_prep (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₂ d₃ α : ℕ}
    (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))
    (rest : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (pos : ℕ) (hrc_e : rc.e = (u, v)) (hrc_pos : pos ≤ rc.a + 1)
    (hpw_head : ∀ rc' ∈ rest, rc.b ≤ rc'.a ∧ ∀ x ∈ rc.Y.support, x ∉ rc'.Y.support)
    (hcov_suf : ∀ k (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), pos ≤ k →
      ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ rc' ∈ rc :: rest, rc'.a < k ∧ k < rc'.b) :
    ∃ (hrc_hb : rc.b ≤ ((I.repWitness M).varphi u v huv hadj).length)
      (YG_c : I.G.graph.adj.Walk
        (((I.repWitness M).varphi u v huv hadj).support[rc.a + 1]'(by rw [SimpleGraph.Walk.length_support]; have := rc.hab2; omega))
        (((I.repWitness M).varphi u v huv hadj).support[rc.b - 1]'(by rw [SimpleGraph.Walk.length_support]; have := rc.hab2; omega))),
      YG_c.support = rc.Y_G.support ∧
      YG_c.edges = rc.Y_G.edges ∧
      ((I.repWitness M).varphi u v huv hadj).support[rc.a + 1]'(by rw [SimpleGraph.Walk.length_support]; have := rc.hab2; omega) ∈ I.D.G0.verts ∧
      ((I.repWitness M).varphi u v huv hadj).support[rc.b - 1]'(by rw [SimpleGraph.Walk.length_support]; have := rc.hab2; omega) ∈ I.D.G0.verts ∧
      ((I.repWitness M).varphi u v huv hadj).support[rc.b - 1]'(by rw [SimpleGraph.Walk.length_support]; have := rc.hab2; omega) ∉ W.frameBandVerts ℓ d₃ ∧
      (∀ k (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), pos ≤ k → k ≤ rc.a + 1 →
        ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameBandVerts ℓ d₃) ∧
      (∀ k (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), rc.b - 1 ≤ k →
        ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
        ∃ rc' ∈ rest, rc'.a < k ∧ k < rc'.b) := by
  classical
  have hlen_M' := SimpleGraph.Walk.length_support ((I.repWitness M).varphi u v huv hadj)
  have hrc_ab2 : rc.a + 2 ≤ rc.b := rc.hab2
  have hlen_rc_eq : ((I.repWitness M).varphi u v huv hadj).length =
      ((I.repWitness M).varphi rc.e.1 rc.e.2 rc.hp.1 rc.hp.2).length :=
    varphi_length_congr (I.repWitness M) ⟨huv, hadj⟩ rc.hp hrc_e.symm
  have hrc_hb : rc.b ≤ ((I.repWitness M).varphi u v huv hadj).length := hlen_rc_eq ▸ rc.hb
  have hlen_rc_supp := SimpleGraph.Walk.length_support ((I.repWitness M).varphi rc.e.1 rc.e.2 rc.hp.1 rc.hp.2)
  have hget_rc : ∀ {k : ℕ} (hk1 : k < ((I.repWitness M).varphi u v huv hadj).support.length)
      (hk2 : k < ((I.repWitness M).varphi rc.e.1 rc.e.2 rc.hp.1 rc.hp.2).support.length),
      ((I.repWitness M).varphi u v huv hadj).support[k]'hk1 =
      ((I.repWitness M).varphi rc.e.1 rc.e.2 rc.hp.1 rc.hp.2).support[k]'hk2 :=
    fun hk1 hk2 => varphi_support_getElem_congr (I.repWitness M) ⟨huv, hadj⟩ rc.hp hrc_e.symm hk1 hk2 rfl
  have ha1_G0 : ((I.repWitness M).varphi u v huv hadj).support[rc.a + 1]'(by omega) ∈ I.D.G0.verts := by
    have hstr := rc.horig_int (rc.a + 1) (by omega) (by omega) (by omega)
    rw [hget_rc (by omega) (by omega)]
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr with ⟨t, _, _, hfr⟩
    exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr)
  have hb1_G0 : ((I.repWitness M).varphi u v huv hadj).support[rc.b - 1]'(by omega) ∈ I.D.G0.verts := by
    have hstr := rc.horig_int (rc.b - 1) (by omega) (by omega) (by omega)
    rw [hget_rc (by omega) (by omega)]
    rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp hstr with ⟨t, _, _, hfr⟩
    exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr)
  have ha_fr : ((I.repWitness M).varphi u v huv hadj).support[rc.a]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∨
      ((I.repWitness M).varphi u v huv hadj).support[rc.a]'(by omega) ∈ W.frameVerts (ℓ + d₁) := by
    rw [hget_rc (by omega) (by omega)]; exact rc.hends_opp.imp And.left And.left
  have hb_fr : ((I.repWitness M).varphi u v huv hadj).support[rc.b]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∨
      ((I.repWitness M).varphi u v huv hadj).support[rc.b]'(by omega) ∈ W.frameVerts (ℓ + d₁) := by
    rw [hget_rc (by omega) (by omega)]; exact (rc.hends_opp.imp And.right And.right).symm
  have ha1_no_d3 : ((I.repWitness M).varphi u v huv hadj).support[rc.a + 1]'(by omega) ∉ W.frameBandVerts ℓ d₃ :=
    I.frameBand_adj_not_d3 W (by omega) hd₁ℓ htf huv hadj (by omega) (by omega) (Or.inl rfl) ha_fr
  have hb1_no_d3 : ((I.repWitness M).varphi u v huv hadj).support[rc.b - 1]'(by omega) ∉ W.frameBandVerts ℓ d₃ :=
    I.frameBand_adj_not_d3 W (by omega) hd₁ℓ htf huv hadj hrc_hb (by omega) (Or.inr (by omega)) hb_fr
  let YG_c : I.G.graph.adj.Walk
      (((I.repWitness M).varphi u v huv hadj).support[rc.a + 1]'(by omega))
      (((I.repWitness M).varphi u v huv hadj).support[rc.b - 1]'(by omega)) :=
    rc.Y_G.copy (hget_rc (by omega) (by omega)).symm (hget_rc (by omega) (by omega)).symm
  refine ⟨hrc_hb, YG_c, SimpleGraph.Walk.support_copy _ _ _, SimpleGraph.Walk.edges_copy _ _ _,
    ha1_G0, hb1_G0, hb1_no_d3, ?_, ?_⟩
  · intro k hk hpk hka hkd3
    by_cases hka1 : k = rc.a + 1
    · subst hka1; exact ha1_no_d3 hkd3
    · obtain ⟨rc', hrc', hra, hrb⟩ := hcov_suf k hk hpk hkd3
      rcases List.mem_cons.mp hrc' with rfl | hrest
      · omega
      · have := (hpw_head rc' hrest).1; omega
  · intro k hk hbk hkd3
    by_cases hkb1 : k = rc.b - 1
    · subst hkb1; exact absurd hkd3 hb1_no_d3
    · by_cases hkb : k = rc.b
      · subst hkb
        rcases (W.mem_frameBandVerts_iff ℓ d₃ _).mp hkd3 with ⟨t, ht1, ht2, hfr⟩
        rcases hb_fr with h | h
        · exact absurd hfr (Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega)) h)
        · exact absurd hfr (Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega)) h)
      · obtain ⟨rc', hrc', hra, hrb⟩ := hcov_suf k hk (by omega) hkd3
        rcases List.mem_cons.mp hrc' with rfl | hrest
        · omega
        · exact ⟨rc', hrest, hra, hrb⟩

private theorem splice_edge_crossings_aux (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₂ d₃ α : ℕ}
    (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (Ls : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (pos : ℕ)
    (hpos_le : pos ≤ ((I.repWitness M).varphi u v huv hadj).length)
    (w_suf : I.G.graph.adj.Walk
      (((I.repWitness M).varphi u v huv hadj).support[pos]'(by rw [SimpleGraph.Walk.length_support]; omega))
      (M.phi v))
    (hw_suf_path : w_suf.IsPath)
    (hw_suf_sub_v : ∀ x ∈ w_suf.support, x ∈ (M.varphi u v huv hadj).support)
    (hw_suf_sub_e : ∀ e ∈ w_suf.edges, e ∈ (M.varphi u v huv hadj).edges)
    (hw_suf_rep_len : (I.repWalk w_suf).length = ((I.repWitness M).varphi u v huv hadj).length - pos)
    (hw_suf_rep_get : ∀ k (hk : k ≤ (I.repWalk w_suf).length),
      (I.repWalk w_suf).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) =
      ((I.repWitness M).varphi u v huv hadj).support[pos + k]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (hLs_e : ∀ rc ∈ Ls, rc.e = (u, v))
    (hLs_pw : Ls.Pairwise (fun r₁ r₂ => r₁.b ≤ r₂.a ∧ ∀ x ∈ r₁.Y.support, x ∉ r₂.Y.support))
    (hLs_pos : ∀ rc ∈ Ls, pos ≤ rc.a + 1)
    (hpos_no_d3 : ((I.repWitness M).varphi u v huv hadj).support[pos]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameBandVerts ℓ d₃)
    (hcov_suf : ∀ k (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length), pos ≤ k →
      ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ rc ∈ Ls, rc.a < k ∧ k < rc.b) :
    ∃ w_out : I.G.graph.adj.Walk
        (((I.repWitness M).varphi u v huv hadj).support[pos]'(by rw [SimpleGraph.Walk.length_support]; omega))
        (M.phi v),
      (∀ x ∈ w_out.support,
        (∃ rc ∈ Ls, x ∈ rc.Y_G.support) ∨
        (x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
         (x ∈ I.D.G0.verts →
            ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
              pos ≤ k ∧
              ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x ∧
              ∀ rc ∈ Ls, ¬(rc.a + 1 < k ∧ k < rc.b - 1)) ∧
         (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
            ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
              (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
              pos ≤ k₁ ∧ pos ≤ k₂ ∧
              (∀ rc ∈ Ls, ¬(rc.a + 1 < k₁ ∧ k₁ < rc.b - 1)) ∧
              (∀ rc ∈ Ls, ¬(rc.a + 1 < k₂ ∧ k₂ < rc.b - 1)) ∧
              ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
              ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
              ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
              ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F))) ∧
      (∀ a b, s(a, b) ∈ w_out.edges →
        (∃ rc ∈ Ls, s(a, b) ∈ rc.Y_G.edges) ∨
        (s(a, b) ∈ (M.varphi u v huv hadj).edges ∧ a ∉ W.frameBandVerts ℓ d₃ ∧ b ∉ W.frameBandVerts ℓ d₃)) ∧
      (∀ rc ∈ Ls, ∀ i j (hi : i < w_out.support.length) (hj : j < w_out.support.length), i < j →
        w_out.support[i]'hi ∈ rc.Y.support → w_out.support[i]'hi ∈ W.frameBandVerts ℓ d₃ →
        w_out.support[j]'hj ∈ rc.Y.support → w_out.support[j]'hj ∈ W.frameBandVerts ℓ d₃ →
        ∃ (p q : ℕ) (hp : p < rc.Y_G.support.length) (hq : q < rc.Y_G.support.length),
          p < q ∧ rc.Y_G.support[p]'hp = w_out.support[i]'hi ∧ rc.Y_G.support[q]'hq = w_out.support[j]'hj) := by
  revert hLs_e hLs_pw
  induction Ls generalizing pos with
  | nil =>
    intro _ _
    exact I.splice_nil_case htf huv hadj pos hpos_le w_suf hw_suf_path hw_suf_sub_v hw_suf_sub_e
      hw_suf_rep_len hw_suf_rep_get hcov_suf
  | cons rc rest ih =>
    intro hLs_e hLs_pw
    rw [List.pairwise_cons] at hLs_pw
    have hrc_pos : pos ≤ rc.a + 1 := hLs_pos rc (by simp)
    have hrc_ab2 : rc.a + 2 ≤ rc.b := rc.hab2
    obtain ⟨hrc_hb, YG_c, hYGc_supp, hYGc_edges, ha1_G0, hb1_G0, hb1_no_d3, hpref_no_d3, hcov_tail⟩ :=
      I.splice_cons_prep hd₃d₂ hd₂d₁ hd₁ℓ htf huv hadj rc rest pos (hLs_e rc (by simp)) hrc_pos hLs_pw.1 hcov_suf
    obtain ⟨p_pref, w_tail, hp_pref_path, hp_pref_v, hp_pref_e, hp_pref_rlen, hp_pref_rget,
        hw_tail_path, hw_tail_v, hw_tail_e, hw_tail_rlen, hw_tail_rget⟩ :=
      I.splice_cons_split huv hadj hrc_pos (by omega) (by omega)
        w_suf hw_suf_path hw_suf_sub_v hw_suf_sub_e hw_suf_rep_len hw_suf_rep_get ha1_G0 hb1_G0
    obtain ⟨hpref_V, hpref_E⟩ := I.untouched_piece_props htf huv hadj hrc_pos (by omega) p_pref
      hp_pref_path hp_pref_v hp_pref_e hp_pref_rlen hp_pref_rget hpref_no_d3
    obtain ⟨w_rest, hrest_V, hrest_E, hrest_O⟩ :=
      ih (rc.b - 1) (by omega) w_tail hw_tail_path hw_tail_v hw_tail_e
        hw_tail_rlen hw_tail_rget
        (fun rc' h => by have := (hLs_pw.1 rc' h).1; omega) hb1_no_d3 hcov_tail
        (fun rc' h => hLs_e rc' (List.mem_cons_of_mem _ h)) hLs_pw.2
    refine ⟨p_pref.append (YG_c.append w_rest),
      I.splice_cons_verts huv hadj rc rest hrc_pos p_pref YG_c w_rest hYGc_supp hLs_pw.1 hpref_V hrest_V,
      ?_,
      I.splice_cons_order rc rest p_pref YG_c w_rest hYGc_supp hLs_pw.1
        (fun x hx => (hpref_V x hx).2.1)
        (fun x hx => (hrest_V x hx).imp id (fun h => h.2.1))
        hrest_O⟩
    intro a b hab
    rw [SimpleGraph.Walk.edges_append] at hab
    rcases List.mem_append.mp hab with hp | hr
    · exact Or.inr (hpref_E a b hp)
    · rw [SimpleGraph.Walk.edges_append] at hr
      rcases List.mem_append.mp hr with hYG | hrest
      · exact Or.inl ⟨rc, by simp, hYGc_edges ▸ hYG⟩
      · rcases hrest_E a b hrest with ⟨rc', hrc', hYG'⟩ | hunt
        · exact Or.inl ⟨rc', List.mem_cons_of_mem _ hrc', hYG'⟩
        · exact Or.inr hunt

/-- Every `repGraph`-edge of an `(ℓ, 3)`-terminal-free representation `M'` between two non-apex
vertices outside `W.frameVerts ℓ` cannot cross between `I.diskExtVerts W (ℓ - 1)` and its
complement. -/
private theorem diskExtVerts_step_iff (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓq : ℓ < q)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ 3 M)
    {x y : ℕ} (hadj : (I.repWitness M).realization.adj.Adj x y)
    (hx_fr : x ∉ W.frameVerts ℓ) (hy_fr : y ∉ W.frameVerts ℓ)
    (hxA : x ∉ I.A) (hyA : y ∉ I.A) :
    x ∈ I.diskExtVerts W (ℓ - 1) ↔ y ∈ I.diskExtVerts W (ℓ - 1) := by
  classical
  have hone : ∀ {a b : ℕ}, (I.repWitness M).realization.adj.Adj a b →
      a ∉ W.frameVerts ℓ → b ∉ W.frameVerts ℓ → a ∉ I.A → b ∉ I.A →
      a ∈ I.diskExtVerts W (ℓ - 1) → b ∈ I.diskExtVerts W (ℓ - 1) := by
    intro a b hab ha_fr hb_fr haA hbA ha_in
    have hstep_plane : ∀ {u v : ℕ}, u ∈ W.diskVerts (ℓ - 1) → I.D.plane.adj.Adj u v →
        v ∉ W.frameVerts ℓ → v ∈ W.diskVerts (ℓ - 1) := by
      intro u v hu huv hv_fr
      rcases (W.mem_diskVerts_iff (ℓ - 1) u).mp hu with ⟨t, ht, huf⟩
      rcases (W.mem_frameVerts_iff t u).mp huf with ⟨iu, ju, hfr_u, hcu⟩
      rcases W.observation_10_1 iu ju hcu huv with ⟨iv, jv, hcv, _, _⟩ | ⟨hbnd, _⟩
      · obtain ⟨t', hfr_v⟩ := Workspace.exists_inFrame_of_cell q iv jv
        have hvf : v ∈ W.frameVerts t' := (W.mem_frameVerts_iff t' v).mpr ⟨iv, jv, hfr_v, hcv⟩
        have hle := W.frame_step_le_one huf hvf huv
        have ht'_le : t' ≤ ℓ - 1 := by
          by_contra hgt
          have ht'_eq : t' = ℓ := by omega
          exact hv_fr (ht'_eq ▸ hvf)
        exact (W.mem_diskVerts_iff (ℓ - 1) v).mpr ⟨t', ht'_le, hvf⟩
      · exfalso
        rcases hfr_u with ⟨_, hcase⟩
        rcases hcase with ⟨hi, _, _⟩ | ⟨hi, _, _⟩ | ⟨hj, _, _⟩ | ⟨hj, _, _⟩ <;> omega
    have hrep_adj : I.G.graph.adj.Adj a b ∨ I.D.plane.adj.Adj a b := by
      rcases hab with ⟨p, hp, he⟩
      exact ((I.repWitness M).varphi p.1 p.2 hp.1 hp.2).adj_of_mem_edges he
    have ha_cls : a ∈ W.diskVerts (ℓ - 1) ∨
        ∃ F ∈ I.D.flaps, I.D.ports F ⊆ W.diskVerts (ℓ - 1) ∧ a ∈ I.D.interior F := by
      rcases (I.mem_diskExtVerts_iff W (ℓ - 1) a).mp ha_in with haD | ⟨F, hF, hFsub, haF⟩
      · exact Or.inl haD
      · by_cases haG0 : a ∈ I.D.G0.verts
        · exact Or.inl (hFsub (Finset.mem_inter.mpr ⟨haF, haG0⟩))
        · exact Or.inr ⟨F, hF, hFsub, Finset.mem_sdiff.mpr ⟨haF, haG0⟩⟩
    rcases ha_cls with haD | ⟨F, hF, hFsub, haI⟩
    · rcases hrep_adj with hG | hP
      · by_cases hbG0 : b ∈ I.D.G0.verts
        · have haG0 : a ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts (ℓ - 1) haD)
          have hGA : (I.G.graph.deleteVerts I.A).adj.Adj a b := FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hG, haA, hbA⟩
          have ha_notA' : a ∉ I.A'.verts := I.not_mem_A'_of_mem_workspace W (W.diskVerts_sub_verts (ℓ - 1) haD)
          have hB' : I.B'.adj.Adj a b := by
            rcases (I.sep.2.2.2.1 a b).mp hGA with hA' | hB'
            · exact absurd (I.A'.adj_verts a b hA').1 ha_notA'
            · exact hB'
          have hP : I.D.plane.adj.Adj a b := by
            rcases I.D.edges_cover a b (I.B'_adj_le hB') with h0 | ⟨F', hF', hF'adj⟩
            · exact I.D.G0_adj_le_plane h0
            · exact I.flap_ports_adj hF' (Finset.mem_inter.mpr ⟨(F'.adj_verts a b hF'adj).1, haG0⟩)
                (Finset.mem_inter.mpr ⟨(F'.adj_verts a b hF'adj).2, hbG0⟩) (F'.adj.ne_of_adj hF'adj)
          exact (I.mem_diskExtVerts_iff W (ℓ - 1) b).mpr (Or.inl (hstep_plane haD hP hb_fr))
        · have ha_notA' : a ∉ I.A'.verts := I.not_mem_A'_of_mem_workspace W (W.diskVerts_sub_verts (ℓ - 1) haD)
          have hGA : (I.G.graph.deleteVerts I.A).adj.Adj a b := FinSimpleGraph.deleteVerts_adj_iff.mpr ⟨hG, haA, hbA⟩
          have hB' : I.B'.adj.Adj a b := by
            rcases (I.sep.2.2.2.1 a b).mp hGA with hA' | hB'
            · exact absurd (I.A'.adj_verts a b hA').1 ha_notA'
            · exact hB'
          rcases I.D.edges_cover a b (I.B'_adj_le hB') with h0 | ⟨F', hF', hF'adj⟩
          · exact absurd (I.D.G0.adj_verts a b h0).2 hbG0
          · have hb_int : b ∈ I.D.interior F' := Finset.mem_sdiff.mpr ⟨(F'.adj_verts a b hF'adj).2, hbG0⟩
            have hb_memM' : b ∈ (I.repWitness M).realization.verts := ((I.repWitness M).realization.adj_verts a b hab).2
            have hF'_no_fr : ∀ p ∈ I.D.ports F', p ∉ W.frameVerts ℓ := by
              intro p hp hp_fr
              have hne : (F'.verts ∩ W.frameBandVerts ℓ 3).Nonempty :=
                ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,
                  (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, hp_fr⟩⟩⟩
              exact (I.observation_11_1 W ℓ 3 htf).1 F' hF' hne b hb_memM' hb_int
            have hF'_sub : I.D.ports F' ⊆ W.diskVerts (ℓ - 1) := by
              intro p hp
              by_cases hpa : p = a
              · exact hpa ▸ haD
              · have haG0 : a ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.diskVerts_sub_verts (ℓ - 1) haD)
                have hap : I.D.plane.adj.Adj a p :=
                  I.flap_ports_adj hF' (Finset.mem_inter.mpr ⟨(F'.adj_verts a b hF'adj).1, haG0⟩) hp (Ne.symm hpa)
                exact hstep_plane haD hap (hF'_no_fr p hp)
            exact (I.mem_diskExtVerts_iff W (ℓ - 1) b).mpr (Or.inr ⟨F', hF', hF'_sub, (F'.adj_verts a b hF'adj).2⟩)
      · exact (I.mem_diskExtVerts_iff W (ℓ - 1) b).mpr (Or.inl (hstep_plane haD hP hb_fr))
    · rcases hrep_adj with hG | hP
      · have hFadj : F.adj.Adj a b := I.adj_of_mem_flap_interior hF haI hbA hG
        exact (I.mem_diskExtVerts_iff W (ℓ - 1) b).mpr (Or.inr ⟨F, hF, hFsub, (F.adj_verts a b hFadj).2⟩)
      · exfalso
        exact (Finset.mem_sdiff.mp haI).2 (I.D.G0_verts_eq.symm ▸ (I.D.plane.toFinSimpleGraph.adj_verts a b hP).1)
  exact ⟨hone hadj hx_fr hy_fr hxA hyA, hone hadj.symm hy_fr hx_fr hyA hxA⟩

/-- Each rerouted crossing `rc` crosses `Frame[ℓ]` in a single direction (either strictly inward
from outside `diskExtVerts ℓ` into `diskExtVerts (ℓ - 1)`, or strictly outward from
`diskExtVerts (ℓ - 1)` to outside `diskExtVerts ℓ`) around its contiguous `Frame[ℓ]`-interval. -/
private theorem rc_frame_side_split (I : FlpszInstance) {q : ℕ}
    {W : Workspace I.D.plane (2 * q)} {ℓ d₁ d₃ α : ℕ}
    (hd₁_ge : 3 ≤ d₁) (hd₁α : d₁ + α < ℓ)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)) :
    ∃ (p₁ p₂ : ℕ) (hp12 : p₁ ≤ p₂) (hp2 : p₂ ≤ rc.Y.length),
      (∀ k (hk : k ≤ rc.Y.length),
        rc.Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ↔ p₁ ≤ k ∧ k ≤ p₂) ∧
      (∀ k (hk : k ≤ rc.Y.length), p₁ ≤ k → k ≤ p₂ →
        rc.Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rc.row rc.col) ∧
      ((∀ k (hk : k ≤ rc.Y.length), k < p₁ →
          rc.Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ) ∧
       (∀ k (hk : k ≤ rc.Y.length), p₂ < k →
          rc.Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1)) ∨
       (∀ k (hk : k ≤ rc.Y.length), k < p₁ →
          rc.Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W (ℓ - 1)) ∧
       (∀ k (hk : k ≤ rc.Y.length), p₂ < k →
          rc.Y.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ)) := by
  classical
  let M' := I.repWitness M
  let wM' := M'.varphi rc.e.1 rc.e.2 rc.hp.1 rc.hp.2
  obtain ⟨p₁, p₂, hp12, hp2, hiff, hcell⟩ := rc.hY_fr_cont
  have hlen_Y : rc.Y.support.length = rc.Y.length + 1 := SimpleGraph.Walk.length_support rc.Y
  have hlen_M' : wM'.support.length = wM'.length + 1 := SimpleGraph.Walk.length_support wM'
  have hab2 : rc.a + 2 ≤ rc.b := rc.hab2
  have hb : rc.b ≤ wM'.length := rc.hb
  have hfr_in : ∀ {x t : ℕ}, t ≤ ℓ - 1 → x ∈ W.frameVerts t → x ∈ I.diskExtVerts W (ℓ - 1) :=
    fun {x t} ht hfr => (I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inl ((W.mem_diskVerts_iff (ℓ - 1) x).mpr ⟨t, ht, hfr⟩))
  have hfr_out : ∀ {x t : ℕ}, ℓ < t → x ∈ W.frameVerts t → x ∉ I.diskExtVerts W ℓ := by
    intro x t ht hfr hxD
    have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr)
    have hxW : x ∈ W.diskVerts ℓ := (I.mem_diskExtVerts_of_mem_G0 W hxG0).mp hxD
    rcases (W.mem_diskVerts_iff ℓ x).mp hxW with ⟨t', ht', hfr'⟩
    exact Finset.disjoint_left.mp (W.frameVerts_disjoint (by omega)) hfr hfr'
  have hY_W : ∀ x ∈ rc.Y.support, x ∈ W.verts := fun x hx => by
    rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp (rc.hY_band x hx).1 with ⟨t, _, _, hfr⟩
    exact W.frameVerts_sub_verts t hfr
  have hside_seg : ∀ {k₁ k₂ t₁ t₂ : ℕ} (hk1 : k₁ ≤ rc.Y.length) (hk2 : k₂ ≤ rc.Y.length),
      k₁ ≤ k₂ →
      (∀ m (hm : m ≤ rc.Y.length), k₁ ≤ m → m ≤ k₂ → rc.Y.support[m]'(by rw [hlen_Y]; omega) ∉ W.frameVerts ℓ) →
      rc.Y.support[k₁]'(by rw [hlen_Y]; omega) ∈ W.frameVerts t₁ →
      rc.Y.support[k₂]'(by rw [hlen_Y]; omega) ∈ W.frameVerts t₂ →
      (t₁ < ℓ → t₂ < ℓ) ∧ (ℓ < t₁ → ℓ < t₂) := by
    intro k₁ k₂ t₁ t₂ hk1 hk2 h12 hno h1 h2
    set sl := walkSlice rc.Y k₁ k₂ h12 hk2
    have hsl_W : ∀ x ∈ sl.2.2.support, x ∈ W.verts := fun x hx => by
      obtain ⟨m, hm, _, _, rfl⟩ := (mem_walkSlice_support_iff rc.Y k₁ k₂ h12 hk2 x).mp hx
      exact hY_W _ (List.getElem_mem _)
    have h1' : sl.1 ∈ W.frameVerts t₁ := (walkSlice_fst rc.Y k₁ k₂ h12 hk2).symm ▸ h1
    have h2' : sl.2.1 ∈ W.frameVerts t₂ := (walkSlice_snd rc.Y k₁ k₂ h12 hk2).symm ▸ h2
    constructor
    · intro ht1; by_contra hge
      obtain ⟨j, hj, hjf⟩ := W.plane_walk_hits_frame_between (t := ℓ) sl.2.2 hsl_W h1' h2' (Or.inl ⟨by omega, by omega⟩)
      obtain ⟨m, hm, hm1, hm2, hmeq⟩ := (mem_walkSlice_support_iff rc.Y k₁ k₂ h12 hk2 _).mp (List.getElem_mem _)
      exact hno m hm hm1 hm2 (hmeq ▸ hjf)
    · intro ht1; by_contra hle
      obtain ⟨j, hj, hjf⟩ := W.plane_walk_hits_frame_between (t := ℓ) sl.2.2 hsl_W h1' h2' (Or.inr ⟨by omega, by omega⟩)
      obtain ⟨m, hm, hm1, hm2, hmeq⟩ := (mem_walkSlice_support_iff rc.Y k₁ k₂ h12 hk2 _).mp (List.getElem_mem _)
      exact hno m hm hm1 hm2 (hmeq ▸ hjf)
  have hadj_a : I.D.plane.adj.Adj (wM'.support[rc.a]'(by omega)) (wM'.support[rc.a + 1]'(by omega)) := by
    have he : s(wM'.support[rc.a]'(by omega), wM'.support[rc.a + 1]'(by omega)) ∈ wM'.edges :=
      (walk_mem_edges_iff wM' _).mpr ⟨rc.a, by omega, rfl⟩
    have ha1_band : wM'.support[rc.a + 1]'(by omega) ∈ W.frameBandVerts ℓ d₁ := by
      rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.horig_int (rc.a + 1) (by have := rc.hb; omega) (by omega) (by omega)) with ⟨t, ht1, ht2, hfr⟩
      exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hfr⟩
    exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _ (realization_adj_of_mem_edges_u M' rc.hp.1 rc.hp.2 he) (Or.inr ha1_band)
  have hadj_b : I.D.plane.adj.Adj (wM'.support[rc.b - 1]'(by omega)) (wM'.support[rc.b]'(by omega)) := by
    have he : s(wM'.support[rc.b - 1]'(by omega), wM'.support[rc.b]'(by omega)) ∈ wM'.edges := by
      have h := (walk_mem_edges_iff wM' _).mpr ⟨rc.b - 1, by omega, rfl⟩
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ rc.b)] using h
    have hb1_band : wM'.support[rc.b - 1]'(by omega) ∈ W.frameBandVerts ℓ d₁ := by
      rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.horig_int (rc.b - 1) (by have := rc.hb; omega) (by omega) (by omega)) with ⟨t, ht1, ht2, hfr⟩
      exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hfr⟩
    exact (I.observation_11_1 W ℓ d₁ htf).2.2.2 _ _ (realization_adj_of_mem_edges_u M' rc.hp.1 rc.hp.2 he) (Or.inl hb1_band)
  have hY0_eq : rc.Y.support[0]'(by omega) = wM'.support[rc.a + 1]'(by omega) := walk_support_zero rc.Y
  have hYL_eq : rc.Y.support[rc.Y.length]'(by omega) = wM'.support[rc.b - 1]'(by omega) := walk_support_last rc.Y
  obtain ⟨t0, ht0_lo, ht0_hi, ht0_fr⟩ := (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.hY_band _ (List.getElem_mem (by omega : 0 < rc.Y.support.length))).1
  obtain ⟨tL, htL_lo, htL_hi, htL_fr⟩ := (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.hY_band _ (List.getElem_mem (by omega : rc.Y.length < rc.Y.support.length))).1
  refine ⟨p₁, p₂, hp12, hp2, hiff, hcell, ?_⟩
  rcases rc.hends_opp with ⟨ha_in, hb_out⟩ | ⟨ha_out, hb_in⟩
  · have ht0_lt : t0 < ℓ := by have := W.frame_step_le_one ha_in (hY0_eq ▸ ht0_fr) hadj_a; omega
    have htL_gt : ℓ < tL := by have := W.frame_step_le_one (hYL_eq ▸ htL_fr) hb_out hadj_b; omega
    right
    refine ⟨fun k hk hkp1 => ?_, fun k hk hkp2 => ?_⟩
    · obtain ⟨tk, _, _, htk_fr⟩ := (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.hY_band _ (List.getElem_mem (by omega : k < rc.Y.support.length))).1
      have htk_lt : tk < ℓ := (hside_seg (Nat.zero_le _) hk (Nat.zero_le _) (fun m hm _ hm2 hmfr => by
        have := (hiff m hm).mp hmfr; omega) ht0_fr htk_fr).1 ht0_lt
      exact hfr_in (by omega) htk_fr
    · obtain ⟨tk, _, _, htk_fr⟩ := (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.hY_band _ (List.getElem_mem (by omega : k < rc.Y.support.length))).1
      have htk_gt : ℓ < tk := by
        by_contra hle
        have hlt : tk < ℓ := by
          by_cases heq : tk = ℓ
          · exact absurd ((hiff k hk).mp (heq ▸ htk_fr)) (by omega)
          · omega
        have := (hside_seg hk le_rfl hk (fun m hm hm1 _ hmfr => by
          have := (hiff m hm).mp hmfr; omega) htk_fr htL_fr).1 hlt
        omega
      exact hfr_out htk_gt htk_fr
  · have ht0_gt : ℓ < t0 := by have := W.frame_step_le_one ha_out (hY0_eq ▸ ht0_fr) hadj_a; omega
    have htL_lt : tL < ℓ := by have := W.frame_step_le_one (hYL_eq ▸ htL_fr) hb_in hadj_b; omega
    left
    refine ⟨fun k hk hkp1 => ?_, fun k hk hkp2 => ?_⟩
    · obtain ⟨tk, _, _, htk_fr⟩ := (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.hY_band _ (List.getElem_mem (by omega : k < rc.Y.support.length))).1
      have htk_gt : ℓ < tk := (hside_seg (Nat.zero_le _) hk (Nat.zero_le _) (fun m hm _ hm2 hmfr => by
        have := (hiff m hm).mp hmfr; omega) ht0_fr htk_fr).2 ht0_gt
      exact hfr_out htk_gt htk_fr
    · obtain ⟨tk, _, _, htk_fr⟩ := (W.mem_strictBandVerts_iff ℓ d₁ _).mp (rc.hY_band _ (List.getElem_mem (by omega : k < rc.Y.support.length))).1
      have htk_lt : tk < ℓ := by
        by_contra hge
        have hgt : ℓ < tk := by
          by_cases heq : tk = ℓ
          · exact absurd ((hiff k hk).mp (heq ▸ htk_fr)) (by omega)
          · omega
        have := (hside_seg hk le_rfl hk (fun m hm hm1 _ hmfr => by
          have := (hiff m hm).mp hmfr; omega) htk_fr htL_fr).2 hgt
        omega
      exact hfr_in (by omega) htk_fr

private theorem mem_tail_dropLast_of_getElem_u {G : SimpleGraph ℕ} {s t : ℕ}
    (w : G.Walk s t) {k : ℕ} (hk0 : 0 < k) (hkL : k < w.length) :
    w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ w.support.tail.dropLast := by
  have hlen := SimpleGraph.Walk.length_support w
  have hk' : k - 1 < w.support.tail.dropLast.length := by
    rw [List.length_dropLast, List.length_tail, hlen]; omega
  have heq : w.support.tail.dropLast[k - 1]'hk' = w.support[k]'(by omega) := by
    have h1 : w.support.tail.dropLast[k - 1]'hk' =
        w.support.tail[k - 1]'(by rw [List.length_tail, hlen]; omega) := List.getElem_dropLast _
    rw [h1, List.getElem_tail]
    congr 1; omega
  exact heq ▸ List.getElem_mem hk'

/-- Core construction for `build_untangled_witness_of_good` (Steps 1-4): builds `M_new` with
exterior preservation, `(ℓ, d₁)`-terminal-freeness, and the `RC`/`LsF`/`wOutF` decomposition. -/
private theorem rc_YG_mem_extRegion (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M' : RootedTopoMinor H I.repGraph}
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α M')
    {x : ℕ} (hx : x ∈ rc.Y_G.support) :
    x ∈ I.extRegion (W.frameBandVerts ℓ d₁) := by
  classical
  rcases rc.hYG_v x hx with hxY | ⟨F, hF, hxI, p₁, _, _, hp1Y, _, hp1P, _⟩
  · rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp (rc.hY_band x hxY).1 with ⟨t, ht1, ht2, hfr⟩
    exact (I.mem_extRegion_iff (W.frameBandVerts ℓ d₁) x).mpr
      (Or.inl ((W.mem_frameBandVerts_iff ℓ d₁ x).mpr ⟨t, by omega, by omega, hfr⟩))
  · rcases (W.mem_strictBandVerts_iff ℓ d₁ p₁).mp (rc.hY_band p₁ hp1Y).1 with ⟨t, ht1, ht2, hfr⟩
    exact (I.mem_extRegion_iff (W.frameBandVerts ℓ d₁) x).mpr
      (Or.inr ⟨F, hF, ⟨p₁, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp1P).1,
        (W.mem_frameBandVerts_iff ℓ d₁ p₁).mpr ⟨t, by omega, by omega, hfr⟩⟩⟩,
        (Finset.mem_sdiff.mp hxI).1⟩)

private theorem rc_YG_disjoint_of_Y_disj (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M' : RootedTopoMinor H I.repGraph}
    {rc₁ rc₂ : ReroutedCrossing I W ℓ d₁ d₃ α M'}
    (hY_disj : ∀ x ∈ rc₁.Y.support, x ∉ rc₂.Y.support)
    {x : ℕ} (hx1 : x ∈ rc₁.Y_G.support) (hx2 : x ∈ rc₂.Y_G.support) : False := by
  classical
  rcases rc₁.hYG_v x hx1 with hxY1 | ⟨F₁, hF1, hxI1, p₁, p₂, hp12, hp1Y, hp2Y, hp1P, hp2P⟩
  · rcases rc₂.hYG_v x hx2 with hxY2 | ⟨F₂, _, hxI2, _⟩
    · exact hY_disj x hxY1 hxY2
    · rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp (rc₁.hY_band x hxY1).1 with ⟨t, _, _, hfr⟩
      exact (Finset.mem_sdiff.mp hxI2).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr))
  · rcases rc₂.hYG_v x hx2 with hxY2 | ⟨F₂, hF2, hxI2, q₁, q₂, hq12, hq1Y, hq2Y, hq1P, hq2P⟩
    · rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp (rc₂.hY_band x hxY2).1 with ⟨t, _, _, hfr⟩
      exact (Finset.mem_sdiff.mp hxI1).2 (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr))
    · have hFeq : F₁ = F₂ := I.flap_eq_of_mem_interior hF1 hF2 hxI1 hxI2
      subst hFeq
      exact no_four_in_card_le_three_u (I.D.flap_attach_card F₁ hF1)
        hp1P hp2P hq1P hq2P hp12 hq12
        (fun h => hY_disj p₁ hp1Y (h ▸ hq1Y)) (fun h => hY_disj p₁ hp1Y (h ▸ hq2Y))
        (fun h => hY_disj p₂ hp2Y (h ▸ hq1Y)) (fun h => hY_disj p₂ hp2Y (h ▸ hq2Y))

private structure EdgeSpliceData (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) (ℓ d₁ d₃ α : ℕ)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v) where
  Ls : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))
  w_out : I.G.graph.adj.Walk (M.phi u) (M.phi v)
  hLs_mem : ∀ rc, rc ∈ Ls ↔ rc ∈ RC ∧ rc.e = (u, v)
  hOutV : ∀ x ∈ w_out.support,
    (∃ rc ∈ Ls, x ∈ rc.Y_G.support) ∨
    (x ∈ (M.varphi u v huv hadj).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
     (x ∈ I.D.G0.verts →
        ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
          ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x ∧
          ∀ rc ∈ Ls, ¬(rc.a + 1 < k ∧ k < rc.b - 1)) ∧
     (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u v huv hadj).length)
          (hk₂ : k₂ ≤ ((I.repWitness M).varphi u v huv hadj).length),
          (∀ rc ∈ Ls, ¬(rc.a + 1 < k₁ ∧ k₁ < rc.b - 1)) ∧
          (∀ rc ∈ Ls, ¬(rc.a + 1 < k₂ ∧ k₂ < rc.b - 1)) ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
          ((I.repWitness M).varphi u v huv hadj).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F))
  hOutE : ∀ a b, s(a, b) ∈ w_out.edges →
    (∃ rc ∈ Ls, s(a, b) ∈ rc.Y_G.edges) ∨
    (s(a, b) ∈ (M.varphi u v huv hadj).edges ∧ a ∉ W.frameBandVerts ℓ d₃ ∧ b ∉ W.frameBandVerts ℓ d₃)
  hOutO : ∀ rc ∈ Ls, ∀ i j (hi : i < w_out.support.length) (hj : j < w_out.support.length), i < j →
    w_out.support[i]'hi ∈ rc.Y.support → w_out.support[i]'hi ∈ W.frameBandVerts ℓ d₃ →
    w_out.support[j]'hj ∈ rc.Y.support → w_out.support[j]'hj ∈ W.frameBandVerts ℓ d₃ →
    ∃ (p q : ℕ) (hp : p < rc.Y_G.support.length) (hq : q < rc.Y_G.support.length),
      p < q ∧ rc.Y_G.support[p]'hp = w_out.support[i]'hi ∧ rc.Y_G.support[q]'hq = w_out.support[j]'hj

private theorem build_edge_spliced_walk (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ d₃ α : ℕ}
    (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hRC_pw : ∀ i j : Fin RC.length, i ≠ j →
      (∀ x ∈ RC[i].Y.support, x ∉ RC[j].Y.support) ∧
      (RC[i].row, RC[i].col) ≠ (RC[j].row, RC[j].col) ∧
      (RC[i].e = RC[j].e → RC[i].b ≤ RC[j].a ∨ RC[j].b ≤ RC[i].a))
    (hRC_cov : ∀ (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v)
       (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
      ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ rc ∈ RC, rc.e = (u, v) ∧ rc.a < k ∧ k < rc.b)
    (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v) :
    Nonempty (EdgeSpliceData I W ℓ d₁ d₃ α M RC u v huv hadj) := by
  classical
  let M' := I.repWitness M
  obtain ⟨Ls, hLs_mem, hLs_pw⟩ := I.sort_edge_crossings RC hRC_pw (u, v)
  let wM' := M'.varphi u v huv hadj
  let wG := M.varphi u v huv hadj
  have hstart : wM'.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = M.phi u := walk_support_zero wM'
  let w_suf0 := wG.copy hstart.symm rfl
  have hpos0_no_d3 : wM'.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameBandVerts ℓ d₃ := by
    rw [hstart]
    intro hd3
    have hband : M.phi u ∈ W.frameBandVerts ℓ d₁ := by
      rcases (W.mem_frameBandVerts_iff ℓ d₃ _).mp hd3 with ⟨t, ht1, ht2, hfr⟩
      exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hfr⟩
    exact htf.1 (M.phi u) (Finset.mem_image.mpr ⟨u, (H.graph.adj_verts u v hadj).1, rfl⟩)
      ((I.mem_extRegion_iff (W.frameBandVerts ℓ d₁) _).mpr (Or.inl hband))
  obtain ⟨w_out0, hV0, hE0, hO0⟩ :=
    I.splice_edge_crossings_aux hd₃d₂ hd₂d₁ hd₁ℓ htf huv hadj Ls 0 (Nat.zero_le _) w_suf0
      (walk_copy_isPath hstart.symm rfl wG (M.varphi_isPath u v huv hadj))
      (fun x hx => by rw [SimpleGraph.Walk.support_copy] at hx; exact hx)
      (fun e he => by rw [SimpleGraph.Walk.edges_copy] at he; exact he)
      (by rw [I.repWalk_copy_length hstart.symm rfl wG]; rfl)
      (fun k hk => by
        rw [I.repWalk_copy_getElem hstart.symm rfl wG k _ (by rw [SimpleGraph.Walk.length_support]; rw [I.repWalk_copy_length hstart.symm rfl wG] at hk; omega)]
        simp only [Nat.zero_add]; rfl)
      (fun rc hrc => ((hLs_mem rc).mp hrc).2) hLs_pw (fun _ _ => Nat.zero_le _) hpos0_no_d3
      (fun k hk _ hkd3 => by
        obtain ⟨rc, hrc_RC, he_eq, ha_lt, hb_gt⟩ := hRC_cov u v huv hadj k hk hkd3
        exact ⟨rc, (hLs_mem rc).mpr ⟨hrc_RC, he_eq⟩, ha_lt, hb_gt⟩)
  let w_out := w_out0.copy hstart rfl
  refine ⟨⟨Ls, w_out, hLs_mem, ?_, ?_, ?_⟩⟩
  · intro x hx
    rw [SimpleGraph.Walk.support_copy] at hx
    rcases hV0 x hx with h | ⟨hv1, hv2, hv3, hv4⟩
    · exact Or.inl h
    · right
      refine ⟨hv1, hv2, fun hG0 => ?_, fun F hF hFne hxI => ?_⟩
      · obtain ⟨k, hk, _, hkeq, hnot⟩ := hv3 hG0; exact ⟨k, hk, hkeq, hnot⟩
      · obtain ⟨k₁, k₂, hk₁, hk₂, _, _, h1, h2, hne, h1P, h2P⟩ := hv4 F hF hFne hxI
        exact ⟨k₁, k₂, hk₁, hk₂, h1, h2, hne, h1P, h2P⟩
  · intro a b hab
    rw [SimpleGraph.Walk.edges_copy] at hab; exact hE0 a b hab
  · intro rc hrc i j hi hj hij hiY hid3 hjY hjd3
    have hsupp : w_out.support = w_out0.support := SimpleGraph.Walk.support_copy _ _ _
    have hi0 : i < w_out0.support.length := hsupp ▸ hi
    have hj0 : j < w_out0.support.length := hsupp ▸ hj
    have hgi : w_out.support[i]'hi = w_out0.support[i]'hi0 := by simp only [hsupp]
    have hgj : w_out.support[j]'hj = w_out0.support[j]'hj0 := by simp only [hsupp]
    obtain ⟨p, q, hp, hq, hpq, hpe, hqe⟩ := hO0 rc hrc i j hi0 hj0 hij (hgi ▸ hiY) (hgi ▸ hid3) (hgj ▸ hjY) (hgj ▸ hjd3)
    exact ⟨p, q, hp, hq, hpq, hpe.trans hgi.symm, hqe.trans hgj.symm⟩

private theorem walk_mem_int_ne {G : SimpleGraph ℕ} {s t : ℕ} (p : G.Walk s t) (hp : p.IsPath)
    {x : ℕ} (hx : x ∈ p.support.tail.dropLast) : x ∈ p.support ∧ x ≠ s ∧ x ≠ t := by
  have hsub : p.support.tail.dropLast ⊆ p.support := fun z hz => List.mem_of_mem_tail (List.mem_of_mem_dropLast hz)
  have hnd := hp.support_nodup
  have hxs : x ≠ s := by
    intro hxs_eq
    cases hsup : p.support with
    | nil => exact absurd hsup (SimpleGraph.Walk.support_ne_nil p)
    | cons a rest =>
      have ha : a = s := by have := walk_support_zero p; simp [hsup] at this; exact this
      rw [hsup, List.nodup_cons] at hnd
      rw [hsup, List.tail_cons] at hx
      exact hnd.1 ((ha.trans hxs_eq.symm) ▸ List.mem_of_mem_dropLast hx)
  have hxt : x ≠ t := by
    intro hxt_eq
    have hlen := SimpleGraph.Walk.length_support p
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hx
    have hj' : j < p.length - 1 := by
      rw [List.length_dropLast, List.length_tail, hlen] at hj; omega
    have hj_get : p.support[j + 1]'(by omega) = t := by
      have h1 : p.support.tail.dropLast[j]'hj = p.support.tail[j]'(by rw [List.length_tail, hlen]; omega) :=
        List.getElem_dropLast _
      rw [List.getElem_tail] at h1
      exact (h1.symm.trans hjeq).trans hxt_eq
    have hlast : p.support[p.length]'(by omega) = t := walk_support_last p
    have := (List.Nodup.getElem_inj_iff hnd).mp (hj_get.trans hlast.symm)
    omega
  exact ⟨hsub hx, hxs, hxt⟩

private theorem walk_mem_tail_dropLast_of_ne {G : SimpleGraph ℕ} {s t : ℕ} (p : G.Walk s t)
    {x : ℕ} (hx : x ∈ p.support) (hxs : x ≠ s) (hxt : x ≠ t) :
    x ∈ p.support.tail.dropLast := by
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hx
  have hlen := SimpleGraph.Walk.length_support p
  have hk0 : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    subst this; exact hxs ((walk_support_zero p).symm.trans hkeq).symm
  have hkL : k < p.length := by
    by_contra hL; have : k = p.length := by omega
    subst this; exact hxt ((walk_support_last p).symm.trans hkeq).symm
  exact hkeq ▸ mem_tail_dropLast_of_getElem_u p hk0 hkL

private theorem untouched_disj_other_rc (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    (hd₃d₁ : d₃ + 1 < d₁) (hd₁ℓ : d₁ < ℓ)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hRC_cov : ∀ (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v)
       (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u v huv hadj).length),
      ((I.repWitness M).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ rc ∈ RC, rc.e = (u, v) ∧ rc.a < k ∧ k < rc.b)
    (Ls₁ : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    {u₁ v₁ u₂ v₂ : ℕ} (h1 : u₁ < v₁) (ha1 : H.graph.adj.Adj u₁ v₁)
    (hne : (u₁, v₁) ≠ (u₂, v₂))
    (hLs1_mem : ∀ rc, rc ∈ Ls₁ ↔ rc ∈ RC ∧ rc.e = (u₁, v₁))
    {x : ℕ} {rc₂ : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)} (hrc2_e : rc₂.e = (u₂, v₂))
    (hxYG2 : x ∈ rc₂.Y_G.support)
    (hunt : x ∈ (M.varphi u₁ v₁ h1 ha1).support ∧ x ∉ W.frameBandVerts ℓ d₃ ∧
     (x ∈ I.D.G0.verts →
        ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi u₁ v₁ h1 ha1).length),
          ((I.repWitness M).varphi u₁ v₁ h1 ha1).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = x ∧
          ∀ rc ∈ Ls₁, ¬(rc.a + 1 < k ∧ k < rc.b - 1)) ∧
     (∀ F ∈ I.D.flaps, (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty → x ∈ I.D.interior F →
        ∃ (k₁ k₂ : ℕ) (hk₁ : k₁ ≤ ((I.repWitness M).varphi u₁ v₁ h1 ha1).length)
          (hk₂ : k₂ ≤ ((I.repWitness M).varphi u₁ v₁ h1 ha1).length),
          (∀ rc ∈ Ls₁, ¬(rc.a + 1 < k₁ ∧ k₁ < rc.b - 1)) ∧
          (∀ rc ∈ Ls₁, ¬(rc.a + 1 < k₂ ∧ k₂ < rc.b - 1)) ∧
          ((I.repWitness M).varphi u₁ v₁ h1 ha1).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ≠
          ((I.repWitness M).varphi u₁ v₁ h1 ha1).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
          ((I.repWitness M).varphi u₁ v₁ h1 ha1).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F ∧
          ((I.repWitness M).varphi u₁ v₁ h1 ha1).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.ports F)) :
    False := by
  classical
  let M' := I.repWitness M
  have hlen_M' : (M'.varphi u₁ v₁ h1 ha1).length = ((I.repWitness M).varphi u₁ v₁ h1 ha1).length := rfl
  rcases hunt with ⟨_, hx_nod3, hx_G0, hx_fl⟩
  have hcontra_w0 : ∀ (w₀ : ℕ) (hw0Y : w₀ ∈ rc₂.Y.support)
      (k : ℕ) (hk : k ≤ (M'.varphi u₁ v₁ h1 ha1).length),
      (M'.varphi u₁ v₁ h1 ha1).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) = w₀ →
      w₀ ∉ W.frameBandVerts ℓ d₃ → False := by
    intro w₀ hw0Y k hk hkeq hw0_nod3
    have hw0_M' : w₀ ∈ M'.realization.verts :=
      mem_realization_verts_of_varphi_u M' h1 ha1 (hkeq ▸ List.getElem_mem _)
    rcases rc₂.hY_prop7 w₀ hw0Y with ⟨m, hm, hm1, hm2, hmeq⟩ | hw0_d3 | hw0_notM'
    · have hw0_not_br : ∀ z ∈ H.graph.verts, M'.phi z ≠ w₀ := by
        intro z hz heq
        rcases (W.mem_strictBandVerts_iff ℓ d₁ w₀).mp (rc₂.hY_band w₀ hw0Y).1 with ⟨t, ht1, ht2, hfr⟩
        exact htf.1 w₀ (Finset.mem_image.mpr ⟨z, hz, heq⟩)
          ((I.mem_extRegion_iff (W.frameBandVerts ℓ d₁) w₀).mpr
            (Or.inl ((W.mem_frameBandVerts_iff ℓ d₁ w₀).mpr ⟨t, by omega, by omega, hfr⟩)))
      have hk_int : w₀ ∈ (M'.varphi u₁ v₁ h1 ha1).support.tail.dropLast :=
        walk_mem_tail_dropLast_of_ne (M'.varphi u₁ v₁ h1 ha1) (hkeq ▸ List.getElem_mem _)
          (fun h => hw0_not_br u₁ (H.graph.adj_verts u₁ v₁ ha1).1 h.symm)
          (fun h => hw0_not_br v₁ (H.graph.adj_verts u₁ v₁ ha1).2 h.symm)
      have hm_int : w₀ ∈ (M'.varphi rc₂.e.1 rc₂.e.2 rc₂.hp.1 rc₂.hp.2).support.tail.dropLast :=
        hmeq ▸ mem_tail_dropLast_of_getElem_u (M'.varphi rc₂.e.1 rc₂.e.2 rc₂.hp.1 rc₂.hp.2) (by omega)
          (by have : (M'.varphi rc₂.e.1 rc₂.e.2 rc₂.hp.1 rc₂.hp.2).length = ((I.repWitness M).varphi rc₂.e.1 rc₂.e.2 rc₂.hp.1 rc₂.hp.2).length := rfl; have := rc₂.hb; omega)
      exact M'.intern_disjoint u₁ v₁ h1 ha1 rc₂.e.1 rc₂.e.2 rc₂.hp.1 rc₂.hp.2
        (by rw [hrc2_e]; exact hne) w₀ hk_int hm_int
    · exact hw0_nod3 hw0_d3
    · exact hw0_notM' hw0_M'
  rcases rc₂.hYG_v x hxYG2 with hxY2 | ⟨F, hF, hxI, q₁, q₂, hq12, hq1Y, hq2Y, hq1P, hq2P⟩
  · have hxG0 : x ∈ I.D.G0.verts := by
      rcases (W.mem_strictBandVerts_iff ℓ d₁ x).mp (rc₂.hY_band x hxY2).1 with ⟨t, _, _, hfr⟩
      exact I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr)
    obtain ⟨k, hk, hkeq, _⟩ := hx_G0 hxG0
    exact hcontra_w0 x hxY2 k hk hkeq hx_nod3
  · have hFne : (F.verts ∩ W.frameBandVerts ℓ d₁).Nonempty := by
      rcases (W.mem_strictBandVerts_iff ℓ d₁ q₁).mp (rc₂.hY_band q₁ hq1Y).1 with ⟨t, ht1, ht2, hfr⟩
      exact ⟨q₁, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hq1P).1,
        (W.mem_frameBandVerts_iff ℓ d₁ q₁).mpr ⟨t, by omega, by omega, hfr⟩⟩⟩
    obtain ⟨k₁, k₂, hk₁, hk₂, h1_not, h2_not, hkne, hk1P, hk2P⟩ := hx_fl F hF hFne hxI
    have hne_or : (M'.varphi u₁ v₁ h1 ha1).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = q₁ ∨
                  (M'.varphi u₁ v₁ h1 ha1).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = q₂ ∨
                  (M'.varphi u₁ v₁ h1 ha1).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = q₁ ∨
                  (M'.varphi u₁ v₁ h1 ha1).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = q₂ := by
      by_contra hnone; push Not at hnone
      exact no_four_in_card_le_three_u (I.D.flap_attach_card F hF) hk1P hk2P hq1P hq2P hkne hq12
        hnone.1 hnone.2.1 hnone.2.2.1 hnone.2.2.2
    have hnot_d3_k : ∀ (k : ℕ) (hk : k ≤ (M'.varphi u₁ v₁ h1 ha1).length),
        (∀ rc ∈ Ls₁, ¬(rc.a + 1 < k ∧ k < rc.b - 1)) →
        (M'.varphi u₁ v₁ h1 ha1).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameBandVerts ℓ d₃ := by
      intro k hk hnot_in hkd3
      obtain ⟨rc₁, hrc1_RC, he1, ha1_lt, hb1_gt⟩ := hRC_cov u₁ v₁ h1 ha1 k hk hkd3
      have hnot1 := hnot_in rc₁ ((hLs1_mem rc₁).mpr ⟨hrc1_RC, he1⟩)
      have hrc1_ab2 := rc₁.hab2
      have hhb1 : rc₁.b ≤ (M'.varphi u₁ v₁ h1 ha1).length :=
        (varphi_length_congr M' ⟨h1, ha1⟩ rc₁.hp he1.symm) ▸ rc₁.hb
      have hrc1_hb : rc₁.b ≤ (M'.varphi rc₁.e.1 rc₁.e.2 rc₁.hp.1 rc₁.hp.2).length := rc₁.hb
      have hlen_u1 := SimpleGraph.Walk.length_support (M'.varphi u₁ v₁ h1 ha1)
      have hlen_rc1 := SimpleGraph.Walk.length_support (M'.varphi rc₁.e.1 rc₁.e.2 rc₁.hp.1 rc₁.hp.2)
      have hk_edge : k = rc₁.a + 1 ∨ k = rc₁.b - 1 := by omega
      rcases hk_edge with rfl | rfl
      · have ha_fr : (M'.varphi u₁ v₁ h1 ha1).support[rc₁.a]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∨
            (M'.varphi u₁ v₁ h1 ha1).support[rc₁.a]'(by omega) ∈ W.frameVerts (ℓ + d₁) := by
          rw [varphi_support_getElem_congr M' ⟨h1, ha1⟩ rc₁.hp he1.symm (by dsimp only; omega) (by omega) rfl]
          exact rc₁.hends_opp.imp And.left And.left
        exact I.frameBand_adj_not_d3 W hd₃d₁ hd₁ℓ htf h1 ha1 (by omega) hk (Or.inl rfl) ha_fr hkd3
      · have hb_fr : (M'.varphi u₁ v₁ h1 ha1).support[rc₁.b]'(by omega) ∈ W.frameVerts (ℓ - d₁) ∨
            (M'.varphi u₁ v₁ h1 ha1).support[rc₁.b]'(by omega) ∈ W.frameVerts (ℓ + d₁) := by
          rw [varphi_support_getElem_congr M' ⟨h1, ha1⟩ rc₁.hp he1.symm (by dsimp only; omega) (by omega) rfl]
          exact (rc₁.hends_opp.imp And.right And.right).symm
        exact I.frameBand_adj_not_d3 W hd₃d₁ hd₁ℓ htf h1 ha1 hhb1 hk (Or.inr (by omega)) hb_fr hkd3
    rcases hne_or with heq | heq | heq | heq
    · exact hcontra_w0 q₁ hq1Y k₁ hk₁ heq (heq ▸ hnot_d3_k k₁ hk₁ h1_not)
    · exact hcontra_w0 q₂ hq2Y k₁ hk₁ heq (heq ▸ hnot_d3_k k₁ hk₁ h1_not)
    · exact hcontra_w0 q₁ hq1Y k₂ hk₂ heq (heq ▸ hnot_d3_k k₂ hk₂ h2_not)
    · exact hcontra_w0 q₂ hq2Y k₂ hk₂ heq (heq ▸ hnot_d3_k k₂ hk₂ h2_not)

private theorem build_untangled_witness_core (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ d₃ α β : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (hβ : β < d₃)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (hfc : I.WitnessHasFewCrossings W ℓ d₁ d₂ β M)
    (hrf : I.IsWitnessRegretFree W ℓ d₁ d₂ d₃ M) :
    let M' := I.repWitness M
    ∃ (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α M'))
      (LsF : ∀ (u v : ℕ), u < v → H.graph.adj.Adj u v → List (ReroutedCrossing I W ℓ d₁ d₃ α M'))
      (wOutF : ∀ (u v : ℕ), u < v → H.graph.adj.Adj u v → I.G.graph.adj.Walk (M.phi u) (M.phi v))
      (M_new : RootedTopoMinor H I.G),
      RC.length ≤ 4 * β ∧
      (∀ i j : Fin RC.length, i ≠ j →
        (∀ x ∈ (RC[i.1]'i.2).Y.support, x ∉ (RC[j.1]'j.2).Y.support) ∧
        ((RC[i.1]'i.2).row, (RC[i.1]'i.2).col) ≠ ((RC[j.1]'j.2).row, (RC[j.1]'j.2).col) ∧
        ((RC[i.1]'i.2).e = (RC[j.1]'j.2).e →
          (RC[i.1]'i.2).b ≤ (RC[j.1]'j.2).a ∨ (RC[j.1]'j.2).b ≤ (RC[i.1]'i.2).a)) ∧
      (∀ u v huv hadj rc, rc ∈ LsF u v huv hadj ↔ rc ∈ RC ∧ rc.e = (u, v)) ∧
      M_new.phi = M.phi ∧
      (∀ u v huv hadj,
        (M_new.varphi u v huv hadj).support = (wOutF u v huv hadj).bypass.support ∧
        (M_new.varphi u v huv hadj).edges = (wOutF u v huv hadj).bypass.edges) ∧
      (∀ u v huv hadj x, x ∈ (wOutF u v huv hadj).support →
        (∃ rc ∈ LsF u v huv hadj, x ∈ rc.Y_G.support) ∨ x ∉ W.frameBandVerts ℓ d₃) ∧
      (∀ u v huv hadj a b, s(a, b) ∈ (wOutF u v huv hadj).edges →
        (∃ rc ∈ LsF u v huv hadj, s(a, b) ∈ rc.Y_G.edges) ∨
        (a ∉ W.frameBandVerts ℓ d₃ ∧ b ∉ W.frameBandVerts ℓ d₃)) ∧
      (∀ u v huv hadj, ∀ rc ∈ LsF u v huv hadj,
        ∀ i j (hi : i < (wOutF u v huv hadj).support.length) (hj : j < (wOutF u v huv hadj).support.length), i < j →
        (wOutF u v huv hadj).support[i]'hi ∈ rc.Y.support →
        (wOutF u v huv hadj).support[i]'hi ∈ W.frameBandVerts ℓ d₃ →
        (wOutF u v huv hadj).support[j]'hj ∈ rc.Y.support →
        (wOutF u v huv hadj).support[j]'hj ∈ W.frameBandVerts ℓ d₃ →
        ∃ (p q : ℕ) (hp : p < rc.Y_G.support.length) (hq : q < rc.Y_G.support.length),
          p < q ∧ rc.Y_G.support[p]'hp = (wOutF u v huv hadj).support[i]'hi ∧
          rc.Y_G.support[q]'hq = (wOutF u v huv hadj).support[j]'hj) ∧
      I.IsWitnessTermFree W ℓ d₁ M_new ∧
      (∀ x ∈ M_new.realization.verts,
        x ∉ I.extRegion (W.frameBandVerts ℓ d₁) → x ∈ M.realization.verts) ∧
      (∀ u w, M_new.realization.adj.Adj u w →
        ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁)) →
        M.realization.adj.Adj u w) := by
  classical
  set M' := I.repWitness M
  obtain ⟨RC, hRC_len, hRC_pw, hRC_cov⟩ :=
    I.build_rerouted_crossings W hℓd₁ hd₃d₂ hd₂d₁ hd₁α hβ M htf hvac hfc hrf
  have hRC_Y_disj : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC → rc₁ ≠ rc₂ →
      ∀ x ∈ rc₁.Y.support, x ∉ rc₂.Y.support := by
    intro rc₁ rc₂ h1 h2 hne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
    exact (hRC_pw ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hne (by have := congrArg Fin.val h; subst this; rfl))).1
  let edgeD := fun u v huv hadj =>
    Classical.choice (I.build_edge_spliced_walk W hd₃d₂ hd₂d₁ (by omega) M htf RC hRC_pw hRC_cov u v huv hadj)
  let LsF := fun u v huv hadj => (edgeD u v huv hadj).Ls
  let wOutF := fun u v huv hadj => (edgeD u v huv hadj).w_out
  let hLsF_mem := fun u v huv hadj => (edgeD u v huv hadj).hLs_mem
  let hOutV := fun u v huv hadj => (edgeD u v huv hadj).hOutV
  let hOutE := fun u v huv hadj => (edgeD u v huv hadj).hOutE
  let hOutO := fun u v huv hadj => (edgeD u v huv hadj).hOutO
  let M_new : RootedTopoMinor H I.G := {
    phi := M.phi
    phi_maps := M.phi_maps
    phi_inj := M.phi_inj
    phi_roots := M.phi_roots
    varphi := fun u v huv hadj => (wOutF u v huv hadj).bypass
    varphi_isPath := fun u v huv hadj => SimpleGraph.Walk.bypass_isPath _
    intern_avoid_branch := fun u v huv hadj z hz hmem => by
      have hnd := walk_mem_int_ne _ (SimpleGraph.Walk.bypass_isPath (wOutF u v huv hadj)) hmem
      have hx_out : M.phi z ∈ (wOutF u v huv hadj).support :=
        SimpleGraph.Walk.support_bypass_subset_support _ hnd.1
      rcases hOutV u v huv hadj (M.phi z) hx_out with ⟨rc, _, hxYG⟩ | ⟨hxG, _, _, _⟩
      · exact htf.1 (M.phi z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩) (I.rc_YG_mem_extRegion W rc hxYG)
      · exact M.intern_avoid_branch u v huv hadj z hz
          (walk_mem_tail_dropLast_of_ne (M.varphi u v huv hadj) hxG hnd.2.1 hnd.2.2)
    intern_disjoint := fun u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x hx1 hx2 => by
      have h1_p := walk_mem_int_ne _ (SimpleGraph.Walk.bypass_isPath (wOutF u₁ v₁ h1 ha1)) hx1
      have h2_p := walk_mem_int_ne _ (SimpleGraph.Walk.bypass_isPath (wOutF u₂ v₂ h2 ha2)) hx2
      have hx1_out := SimpleGraph.Walk.support_bypass_subset_support _ h1_p.1
      have hx2_out := SimpleGraph.Walk.support_bypass_subset_support _ h2_p.1
      rcases hOutV u₁ v₁ h1 ha1 x hx1_out with ⟨rc₁, hrc1, hxYG1⟩ | hunt1
      · rcases hOutV u₂ v₂ h2 ha2 x hx2_out with ⟨rc₂, hrc2, hxYG2⟩ | hunt2
        · have hrc1_RC := ((hLsF_mem u₁ v₁ h1 ha1 rc₁).mp hrc1).1
          have hrc2_RC := ((hLsF_mem u₂ v₂ h2 ha2 rc₂).mp hrc2).1
          have hrc_ne : rc₁ ≠ rc₂ := fun heq => hne
            (((hLsF_mem u₁ v₁ h1 ha1 rc₁).mp hrc1).2.symm.trans ((congrArg ReroutedCrossing.e heq).trans ((hLsF_mem u₂ v₂ h2 ha2 rc₂).mp hrc2).2))
          exact I.rc_YG_disjoint_of_Y_disj W (hRC_Y_disj hrc1_RC hrc2_RC hrc_ne) hxYG1 hxYG2
        · exact I.untouched_disj_other_rc W (by omega) (by omega) M htf RC hRC_cov (LsF u₂ v₂ h2 ha2)
            h2 ha2 (Ne.symm hne) (hLsF_mem u₂ v₂ h2 ha2) ((hLsF_mem u₁ v₁ h1 ha1 rc₁).mp hrc1).2 hxYG1 hunt2
      · rcases hOutV u₂ v₂ h2 ha2 x hx2_out with ⟨rc₂, hrc2, hxYG2⟩ | hunt2
        · exact I.untouched_disj_other_rc W (by omega) (by omega) M htf RC hRC_cov (LsF u₁ v₁ h1 ha1)
            h1 ha1 hne (hLsF_mem u₁ v₁ h1 ha1) ((hLsF_mem u₂ v₂ h2 ha2 rc₂).mp hrc2).2 hxYG2 hunt1
        · exact M.intern_disjoint u₁ v₁ h1 ha1 u₂ v₂ h2 ha2 hne x
            (walk_mem_tail_dropLast_of_ne (M.varphi u₁ v₁ h1 ha1) hunt1.1 h1_p.2.1 h1_p.2.2)
            (walk_mem_tail_dropLast_of_ne (M.varphi u₂ v₂ h2 ha2) hunt2.1 h2_p.2.1 h2_p.2.2)
  }
  have hMnew_ext_v : ∀ x ∈ M_new.realization.verts, x ∉ I.extRegion (W.frameBandVerts ℓ d₁) → x ∈ M.realization.verts := by
    intro x hx hx_not
    rcases Finset.mem_union.mp hx with hxT | hxB
    · exact Finset.mem_union.mpr (Or.inl hxT)
    · rcases Finset.mem_biUnion.mp hxB with ⟨p, _, hxp⟩
      split_ifs at hxp with hp
      · rw [List.mem_toFinset] at hxp
        rcases hOutV p.1 p.2 hp.1 hp.2 x (SimpleGraph.Walk.support_bypass_subset_support _ hxp) with ⟨rc, _, hxYG⟩ | hunt
        · exact absurd (I.rc_YG_mem_extRegion W rc hxYG) hx_not
        · exact mem_realization_verts_of_varphi_u M hp.1 hp.2 hunt.1
      · simp at hxp
  have hMnew_ext_e : ∀ a b, M_new.realization.adj.Adj a b →
      ¬ (a ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ b ∈ I.extRegion (W.frameBandVerts ℓ d₁)) →
      M.realization.adj.Adj a b := by
    intro a b hab hnot
    rcases hab with ⟨⟨u, v⟩, ⟨huv, hadj⟩, he⟩
    rcases hOutE u v huv hadj a b (SimpleGraph.Walk.edges_bypass_subset_edges _ he) with ⟨rc, _, heYG⟩ | hunt
    · exact absurd ⟨I.rc_YG_mem_extRegion W rc (rc.Y_G.fst_mem_support_of_mem_edges heYG),
                    I.rc_YG_mem_extRegion W rc (rc.Y_G.snd_mem_support_of_mem_edges heYG)⟩ hnot
    · exact realization_adj_of_mem_edges_u M huv hadj hunt.1
  have htf_new_d1 : I.IsWitnessTermFree W ℓ d₁ M_new := by
    refine ⟨htf.1, fun a ha x hx hab => ?_⟩
    rcases hab with ⟨⟨u, v⟩, ⟨huv, hadj⟩, he⟩
    rcases hOutE u v huv hadj a x (SimpleGraph.Walk.edges_bypass_subset_edges _ he) with ⟨rc, _, heYG⟩ | hunt
    · exact rc.hYG_A a (rc.Y_G.fst_mem_support_of_mem_edges heYG) ha
    · exact htf.2 a ha x hx (realization_adj_of_mem_edges_u M huv hadj hunt.1)
  exact ⟨RC, LsF, wOutF, M_new, hRC_len, hRC_pw, hLsF_mem, rfl, fun _ _ _ _ => ⟨rfl, rfl⟩,
    fun u v huv hadj x hx => (hOutV u v huv hadj x hx).imp id (fun h => h.2.1),
    fun u v huv hadj a b hab => (hOutE u v huv hadj a b hab).imp id (fun h => h.2),
    hOutO, htf_new_d1, hMnew_ext_v, hMnew_ext_e⟩

private theorem walk_G_between_rep_adj (I : FlpszInstance) {s t : ℕ}
    (wG : I.G.graph.adj.Walk s t) (hwG_p : wG.IsPath)
    {m₁ m₂ : ℕ} (hm1 : m₁ ≤ (I.repWalk wG).length) (hm2 : m₂ ≤ (I.repWalk wG).length)
    (hadj_idx : m₂ = m₁ + 1 ∨ m₁ = m₂ + 1)
    (hxG0 : (I.repWalk wG).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts)
    (hyG0 : (I.repWalk wG).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts) :
    ∃ w_mid : I.G.graph.adj.Walk
        ((I.repWalk wG).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega))
        ((I.repWalk wG).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega)),
      w_mid.IsPath ∧ (∀ e ∈ w_mid.edges, e ∈ wG.edges) ∧
      (∀ z ∈ w_mid.support, z ∈ I.D.G0.verts →
        z = (I.repWalk wG).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∨
        z = (I.repWalk wG).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  have hlen1_supp : ∀ {a b : ℕ} (p : I.repGraph.graph.adj.Walk a b),
      p.length = 1 → ∀ z ∈ p.support, z = a ∨ z = b := by
    intro a b p hp z hz
    cases p with
    | nil => simp at hp
    | @cons _ c _ _ rest =>
      cases rest with
      | nil => simpa using hz
      | cons _ _ => simp at hp
  rcases hadj_idx with rfl | rfl
  · obtain ⟨_, w₂, hsp1, _, hw2_p, _, hw2_rlen, _, hw2_rget⟩ :=
      I.split_G_walk_at_rep_idx_full wG hwG_p m₁ hm1 hxG0
    have h1_eq : (I.repWalk w₂).support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (I.repWalk wG).support[m₁ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := hw2_rget 1 (by omega)
    obtain ⟨wm, _, hsp2, hwm_p, _, hwm_rlen, _, _, _⟩ :=
      I.split_G_walk_at_rep_idx_full w₂ hw2_p 1 (by omega) (h1_eq.symm ▸ hyG0)
    refine ⟨wm.copy rfl h1_eq, walk_copy_isPath rfl h1_eq wm hwm_p, fun e he => ?_, fun z hz hzG0 => ?_⟩
    · have he' : e ∈ wm.edges := (SimpleGraph.Walk.edges_copy wm rfl h1_eq) ▸ he
      rw [hsp1, SimpleGraph.Walk.edges_append]; apply List.mem_append_right
      rw [hsp2, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ he'
    · have hz' : z ∈ wm.support := (SimpleGraph.Walk.support_copy wm rfl h1_eq) ▸ hz
      have hzr := (I.repWalk_props wm).2.1 z hz' hzG0
      rcases hlen1_supp (I.repWalk wm) hwm_rlen z hzr with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr h1_eq
  · obtain ⟨_, w₂, hsp1, _, hw2_p, _, hw2_rlen, _, hw2_rget⟩ :=
      I.split_G_walk_at_rep_idx_full wG hwG_p m₂ hm2 hyG0
    have h1_eq : (I.repWalk w₂).support[1]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        (I.repWalk wG).support[m₂ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) := hw2_rget 1 (by omega)
    obtain ⟨wm, _, hsp2, hwm_p, _, hwm_rlen, _, _, _⟩ :=
      I.split_G_walk_at_rep_idx_full w₂ hw2_p 1 (by omega) (h1_eq.symm ▸ hxG0)
    refine ⟨(wm.copy rfl h1_eq).reverse, (walk_copy_isPath rfl h1_eq wm hwm_p).reverse, fun e he => ?_, fun z hz hzG0 => ?_⟩
    · have he1 : e ∈ (wm.copy rfl h1_eq).edges := List.mem_reverse.mp ((SimpleGraph.Walk.edges_reverse (wm.copy rfl h1_eq)) ▸ he)
      have he' : e ∈ wm.edges := (SimpleGraph.Walk.edges_copy wm rfl h1_eq) ▸ he1
      rw [hsp1, SimpleGraph.Walk.edges_append]; apply List.mem_append_right
      rw [hsp2, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ he'
    · have hz1 : z ∈ (wm.copy rfl h1_eq).support := List.mem_reverse.mp ((SimpleGraph.Walk.support_reverse (wm.copy rfl h1_eq)) ▸ hz)
      have hz' : z ∈ wm.support := (SimpleGraph.Walk.support_copy wm rfl h1_eq) ▸ hz1
      have hzr := (I.repWalk_props wm).2.1 z hz' hzG0
      rcases hlen1_supp (I.repWalk wm) hwm_rlen z hzr with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl h1_eq

private theorem walk_G_last_in_flap_interior (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ : ℕ}
    {H : RootedGraph} {M_new : RootedTopoMinor H I.G}
    (htf_new_d1 : I.IsWitnessTermFree W ℓ d₁ M_new)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    {F} (hF : F ∈ I.D.flaps)
    (hF_ext : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ d₁))
    {s' t' : ℕ} (p : I.G.graph.adj.Walk s' t')
    (hsI : s' ∈ I.D.interior F) (htG0 : t' ∈ I.D.G0.verts)
    (hpe : ∀ e ∈ p.edges, e ∈ (M_new.varphi u v huv hadj).edges)
    (hpG0 : ∀ z ∈ p.support, z ∈ I.D.G0.verts → z = t') :
    ∃ z_last ∈ I.D.interior F, s(z_last, t') ∈ p.edges := by
  induction p with
  | nil => exact absurd htG0 (Finset.mem_sdiff.mp hsI).2
  | @cons a b c hab rest ih_p =>
    have hb_notA : b ∉ I.A := by
      intro hbA
      have he_M : M_new.realization.adj.Adj b a :=
        realization_adj_of_mem_edges_u M_new huv hadj
          (Sym2.eq_swap ▸ hpe _ (by simp [SimpleGraph.Walk.edges_cons]))
      exact htf_new_d1.2 b hbA a (hF_ext (Finset.mem_sdiff.mp hsI).1) he_M
    have hFadj : F.adj.Adj a b := I.adj_of_mem_flap_interior hF hsI hb_notA hab
    by_cases hbG0 : b ∈ I.D.G0.verts
    · have hbc : b = c := hpG0 b (by simp) hbG0
      subst hbc
      exact ⟨a, hsI, by simp [SimpleGraph.Walk.edges_cons]⟩
    · have hbI : b ∈ I.D.interior F := Finset.mem_sdiff.mpr ⟨(F.adj_verts a b hFadj).2, hbG0⟩
      obtain ⟨z_last, hzI, hze⟩ := ih_p hbI htG0
        (fun e he => hpe e (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he))
        (fun z hz hzG0 => hpG0 z (by simp [hz]) hzG0)
      exact ⟨z_last, hzI, by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hze⟩

private theorem untangled_nbr_same_rc (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₃d₁ : d₃ < d₁) (hd₁ℓ : d₁ < ℓ) (hd₃_pos : 1 ≤ d₃)
    {H : RootedGraph} {M M_new : RootedTopoMinor H I.G}
    (htf_new_d1 : I.IsWitnessTermFree W ℓ d₁ M_new)
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hRC_disj_mem : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      ((rc₁.row, rc₁.col) ≠ (rc₂.row, rc₂.col) ∨ rc₁.e ≠ rc₂.e) →
      (∀ x ∈ rc₁.Y.support, x ∉ rc₂.Y.support) ∧ (rc₁.row, rc₁.col) ≠ (rc₂.row, rc₂.col))
    (hRC_eq_of_noose : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      (rc₁.row, rc₁.col) = (rc₂.row, rc₂.col) → rc₁ = rc₂)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (Ls : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (wOut : I.G.graph.adj.Walk (M.phi u) (M.phi v))
    (hLs_mem : ∀ rc, rc ∈ Ls ↔ rc ∈ RC ∧ rc.e = (u, v))
    (hvarphi_e : (M_new.varphi u v huv hadj).edges = wOut.bypass.edges)
    (hOutE : ∀ a b, s(a, b) ∈ wOut.edges →
      (∃ rc ∈ Ls, s(a, b) ∈ rc.Y_G.edges) ∨ (a ∉ W.frameBandVerts ℓ d₃ ∧ b ∉ W.frameBandVerts ℓ d₃))
    (huniq_rc_d3 : ∀ {x : ℕ},
      x ∈ ((I.repWitness M_new).varphi u v huv hadj).support → x ∈ W.frameBandVerts ℓ d₃ →
      ∃ rc ∈ Ls, x ∈ rc.Y.support ∧ ∀ rc' ∈ RC, x ∈ rc'.Y.support → rc' = rc)
    {m₁ m₂ : ℕ} (hm1 : m₁ ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
    (hm2 : m₂ ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
    (hadj_idx : m₂ = m₁ + 1 ∨ m₁ = m₂ + 1)
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)) (hrc : rc ∈ Ls)
    (hx_fr : ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ)
    (hxY : ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support) :
    ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support ∧
    ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ := by
  classical
  set M_new' := I.repWitness M_new
  set w' := M_new'.varphi u v huv hadj
  set wG_new := M_new.varphi u v huv hadj
  have hlen_w' := SimpleGraph.Walk.length_support w'
  set x := w'.support[m₁]'(by omega)
  set y := w'.support[m₂]'(by omega)
  have hxy_e : s(x, y) ∈ w'.edges := by
    rcases hadj_idx with rfl | rfl
    · exact (walk_mem_edges_iff w' _).mpr ⟨m₁, by omega, rfl⟩
    · rw [Sym2.eq_swap]; exact (walk_mem_edges_iff w' _).mpr ⟨m₂, by omega, rfl⟩
  have hxy_p : I.D.plane.adj.Adj x y :=
    (I.observation_11_1 W ℓ d₁ htf_new_d1).2.2.2 x y (realization_adj_of_mem_edges_u M_new' huv hadj hxy_e)
      (Or.inl ((W.mem_frameBandVerts_iff ℓ d₁ x).mpr ⟨ℓ, by omega, by omega, hx_fr⟩))
  have hy_d3 : y ∈ W.frameBandVerts ℓ d₃ := by
    rcases (W.mem_frameVerts_iff ℓ x).mp hx_fr with ⟨ix, jx, hfr_x, hcx⟩
    rcases W.observation_10_1 ix jx hcx hxy_p with ⟨iy, jy, hcy, _, _⟩ | ⟨hbnd, _⟩
    · obtain ⟨ty, hfr_y⟩ := Workspace.exists_inFrame_of_cell q iy jy
      have hy_fr : y ∈ W.frameVerts ty := (W.mem_frameVerts_iff ty y).mpr ⟨iy, jy, hfr_y, hcy⟩
      have hst := W.frame_step_le_one hx_fr hy_fr hxy_p
      exact (W.mem_frameBandVerts_iff ℓ d₃ y).mpr ⟨ty, by omega, by omega, hy_fr⟩
    · exfalso; rcases hfr_x with ⟨_, hc⟩
      rcases hc with ⟨hi, _, _⟩ | ⟨hi, _, _⟩ | ⟨hj, _, _⟩ | ⟨hj, _, _⟩ <;> omega
  obtain ⟨rc₂, hrc2, hyY, hrc2_uniq⟩ := huniq_rc_d3 (List.getElem_mem _) hy_d3
  have hrc_eq : rc₂ = rc := by
    by_contra hne_rc
    have hrc_RC := ((hLs_mem rc).mp hrc).1
    have hrc2_RC := ((hLs_mem rc₂).mp hrc2).1
    by_cases hxyG : s(x, y) ∈ wG_new.edges
    · have hxy_out : s(x, y) ∈ wOut.edges :=
        SimpleGraph.Walk.edges_bypass_subset_edges _ (hvarphi_e ▸ hxyG)
      rcases hOutE x y hxy_out with ⟨rc₀, hrc0, hYG0⟩ | hunt
      · have hxY0 : x ∈ rc₀.Y.support := by
          rcases rc₀.hYG_v x (rc₀.Y_G.fst_mem_support_of_mem_edges hYG0) with h | ⟨F, _, hxI, _⟩
          · exact h
          · exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hx_fr)) (Finset.mem_sdiff.mp hxI).2
        have hyY0 : y ∈ rc₀.Y.support := by
          rcases rc₀.hYG_v y (rc₀.Y_G.snd_mem_support_of_mem_edges hYG0) with h | ⟨F, _, hyI, _⟩
          · exact h
          · exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hy_d3)) (Finset.mem_sdiff.mp hyI).2
        have hrc0_RC := ((hLs_mem rc₀).mp hrc0).1
        have h1 : rc₀ = rc := by
          by_contra hne0
          exact (hRC_disj_mem hrc0_RC hrc_RC (Or.inl (fun h => hne0 (hRC_eq_of_noose hrc0_RC hrc_RC h)))).1 x hxY0 hxY
        have h2 : rc₀ = rc₂ := hrc2_uniq rc₀ hrc0_RC hyY0
        exact hne_rc (h2.symm.trans h1)
      · exact hunt.1 ((W.mem_frameBandVerts_iff ℓ d₃ x).mpr ⟨ℓ, by omega, by omega, hx_fr⟩)
    · have hxG0 : x ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts ℓ hx_fr)
      have hyG0 : y ∈ I.D.G0.verts := I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hy_d3)
      obtain ⟨w_mid, hwm_p, hwm_e, hwm_G0⟩ : ∃ w_mid : I.G.graph.adj.Walk x y,
          w_mid.IsPath ∧ (∀ e ∈ w_mid.edges, e ∈ wG_new.edges) ∧
          (∀ z ∈ w_mid.support, z ∈ I.D.G0.verts → z = x ∨ z = y) :=
        I.walk_G_between_rep_adj wG_new (M_new.varphi_isPath u v huv hadj) hm1 hm2 hadj_idx hxG0 hyG0
      have hxy_ne : x ≠ y := I.D.plane.adj.ne_of_adj hxy_p
      have hcons_of_ne : ∀ {a b : ℕ} (p : I.G.graph.adj.Walk a b), a ≠ b →
          ∃ (z₁ : ℕ) (h : I.G.graph.adj.Adj a z₁) (tail : I.G.graph.adj.Walk z₁ b), p = .cons h tail := by
        intro a b p hne
        cases p with
        | nil => exact absurd rfl hne
        | cons h t => exact ⟨_, h, t, rfl⟩
      obtain ⟨z₁, hxz1, tail, hwm_eq⟩ := hcons_of_ne w_mid hxy_ne
      have hwm_p' : (SimpleGraph.Walk.cons hxz1 tail).IsPath := hwm_eq ▸ hwm_p
      have hwm_e' : ∀ e ∈ (SimpleGraph.Walk.cons hxz1 tail).edges, e ∈ wG_new.edges := fun e he => hwm_e e (hwm_eq.symm ▸ he)
      have hwm_G0' : ∀ z ∈ (SimpleGraph.Walk.cons hxz1 tail).support, z ∈ I.D.G0.verts → z = x ∨ z = y :=
        fun z hz => hwm_G0 z (hwm_eq.symm ▸ hz)
      have hz1_noty : z₁ ≠ y := by rintro rfl; exact hxyG (hwm_e' _ (by simp [SimpleGraph.Walk.edges_cons]))
      have hz1_notG0 : z₁ ∉ I.D.G0.verts := by
        intro hG0
        rcases hwm_G0' z₁ (by simp) hG0 with h | h
        · exact (I.G.graph.adj.ne_of_adj hxz1).symm h
        · exact hz1_noty h
      have he1_out : s(x, z₁) ∈ wOut.edges :=
        SimpleGraph.Walk.edges_bypass_subset_edges _ (hvarphi_e ▸ hwm_e' _ (by simp [SimpleGraph.Walk.edges_cons]))
      have hz1_rc : z₁ ∈ rc.Y_G.support := by
        rcases hOutE x z₁ he1_out with ⟨rc₀, hrc0, hYG0⟩ | hunt
        · have hxY0 : x ∈ rc₀.Y.support := by
            rcases rc₀.hYG_v x (rc₀.Y_G.fst_mem_support_of_mem_edges hYG0) with h | ⟨F, _, hxI, _⟩
            · exact h
            · exact absurd hxG0 (Finset.mem_sdiff.mp hxI).2
          have hrc0_RC := ((hLs_mem rc₀).mp hrc0).1
          have hrc0_eq : rc₀ = rc := by
            by_contra hne0
            exact (hRC_disj_mem hrc0_RC hrc_RC (Or.inl (fun h => hne0 (hRC_eq_of_noose hrc0_RC hrc_RC h)))).1 x hxY0 hxY
          exact hrc0_eq ▸ rc₀.Y_G.snd_mem_support_of_mem_edges hYG0
        · exact absurd ((W.mem_frameBandVerts_iff ℓ d₃ x).mpr ⟨ℓ, by omega, by omega, hx_fr⟩) hunt.1
      obtain ⟨F, hF, hz1I, p₁, p₂, hp12, hp1Y, hp2Y, hp1P, hp2P⟩ :
          ∃ F ∈ I.D.flaps, z₁ ∈ I.D.interior F ∧
            ∃ p₁ p₂, p₁ ≠ p₂ ∧ p₁ ∈ rc.Y.support ∧ p₂ ∈ rc.Y.support ∧ p₁ ∈ I.D.ports F ∧ p₂ ∈ I.D.ports F := by
        rcases rc.hYG_v z₁ hz1_rc with hz1Y | hfl
        · rcases (W.mem_strictBandVerts_iff ℓ d₁ z₁).mp (rc.hY_band z₁ hz1Y).1 with ⟨t, _, _, hfr⟩
          exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr)) hz1_notG0
        · exact hfl
      have hF_ext : F.verts ⊆ I.extRegion (W.frameBandVerts ℓ d₁) := by
        rcases (W.mem_strictBandVerts_iff ℓ d₁ p₁).mp (rc.hY_band p₁ hp1Y).1 with ⟨t, ht1, ht2, hfr⟩
        intro z hz
        exact (I.mem_extRegion_iff (W.frameBandVerts ℓ d₁) z).mpr
          (Or.inr ⟨F, hF, ⟨p₁, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp1P).1,
            (W.mem_frameBandVerts_iff ℓ d₁ p₁).mpr ⟨t, by omega, by omega, hfr⟩⟩⟩, hz⟩)
      obtain ⟨z_last, hzlastI, hzlast_e⟩ := I.walk_G_last_in_flap_interior W htf_new_d1 huv hadj hF hF_ext tail hz1I hyG0
        (fun e he => hwm_e' e (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ he))
        (fun z hz hzG0 => by
          rcases hwm_G0' z (by simp [hz]) hzG0 with rfl | rfl
          · exfalso
            have hnd := hwm_p'.support_nodup
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hz
          · rfl)
      have hzlast_out : s(z_last, y) ∈ wOut.edges :=
        SimpleGraph.Walk.edges_bypass_subset_edges _
          (hvarphi_e ▸ hwm_e' _ (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hzlast_e))
      have hzlast_rc2 : z_last ∈ rc₂.Y_G.support := by
        rcases hOutE z_last y hzlast_out with ⟨rc₀, hrc0, hYG0⟩ | hunt
        · have hyY0 : y ∈ rc₀.Y.support := by
            rcases rc₀.hYG_v y (rc₀.Y_G.snd_mem_support_of_mem_edges hYG0) with h | ⟨F', _, hyI, _⟩
            · exact h
            · exact absurd hyG0 (Finset.mem_sdiff.mp hyI).2
          have hrc0_RC := ((hLs_mem rc₀).mp hrc0).1
          exact (hrc2_uniq rc₀ hrc0_RC hyY0) ▸ rc₀.Y_G.fst_mem_support_of_mem_edges hYG0
        · exact absurd hy_d3 hunt.2
      obtain ⟨F₂, hF2, hzlastI2, q₁, q₂, hq12, hq1Y, hq2Y, hq1P, hq2P⟩ :
          ∃ F₂ ∈ I.D.flaps, z_last ∈ I.D.interior F₂ ∧
            ∃ q₁ q₂, q₁ ≠ q₂ ∧ q₁ ∈ rc₂.Y.support ∧ q₂ ∈ rc₂.Y.support ∧ q₁ ∈ I.D.ports F₂ ∧ q₂ ∈ I.D.ports F₂ := by
        rcases rc₂.hYG_v z_last hzlast_rc2 with hzY | hfl
        · rcases (W.mem_strictBandVerts_iff ℓ d₁ z_last).mp (rc₂.hY_band z_last hzY).1 with ⟨t, _, _, hfr⟩
          exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameVerts_sub_verts t hfr)) (Finset.mem_sdiff.mp hzlastI).2
        · exact hfl
      have hFeq : F = F₂ := I.flap_eq_of_mem_interior hF hF2 hzlastI hzlastI2
      subst hFeq
      have hnoose_ne : (rc.row, rc.col) ≠ (rc₂.row, rc₂.col) := fun h => hne_rc (hRC_eq_of_noose hrc2_RC hrc_RC h.symm)
      have hY_disj := (hRC_disj_mem hrc_RC hrc2_RC (Or.inl hnoose_ne)).1
      exact no_four_in_card_le_three_u (I.D.flap_attach_card F hF)
        hp1P hp2P hq1P hq2P hp12 hq12
        (fun h => hY_disj p₁ hp1Y (h ▸ hq1Y)) (fun h => hY_disj p₁ hp1Y (h ▸ hq2Y))
        (fun h => hY_disj p₂ hp2Y (h ▸ hq1Y)) (fun h => hY_disj p₂ hp2Y (h ▸ hq2Y))
  exact ⟨hrc_eq ▸ hyY, hy_d3⟩

private theorem untangled_order_in_rcY (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M M_new : RootedTopoMinor H I.G}
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (wOut : I.G.graph.adj.Walk (M.phi u) (M.phi v))
    (hvarphi_s : (M_new.varphi u v huv hadj).support = wOut.bypass.support)
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M))
    (hOutO : ∀ i j (hi : i < wOut.support.length) (hj : j < wOut.support.length), i < j →
      wOut.support[i]'hi ∈ rc.Y.support → wOut.support[i]'hi ∈ W.frameBandVerts ℓ d₃ →
      wOut.support[j]'hj ∈ rc.Y.support → wOut.support[j]'hj ∈ W.frameBandVerts ℓ d₃ →
      ∃ (p q : ℕ) (hp : p < rc.Y_G.support.length) (hq : q < rc.Y_G.support.length),
        p < q ∧ rc.Y_G.support[p]'hp = wOut.support[i]'hi ∧ rc.Y_G.support[q]'hq = wOut.support[j]'hj)
    {i j : ℕ} (hi : i ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
    (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length) (hij : i < j)
    (hiY : ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support)
    (hid3 : ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃)
    (hjY : ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support)
    (hjd3 : ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃) :
    ∃ (r₁ r₂ : ℕ) (hr1 : r₁ ≤ rc.Y.length) (hr2 : r₂ ≤ rc.Y.length),
      r₁ < r₂ ∧
      rc.Y.support[r₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
      rc.Y.support[r₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
        ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) := by
  set wG_new := M_new.varphi u v huv hadj
  have hjG0 : ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.D.G0.verts :=
    I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hjd3)
  obtain ⟨p1, q1, hp1, hq1, hpq1, hp1_eq, hq1_eq⟩ :=
    I.repWalk_G0_order wG_new (M_new.varphi_isPath u v huv hadj) hi hj hij hjG0
  have hsub_byp : List.Sublist wG_new.support wOut.support := by
    have h := SimpleGraph.Walk.support_bypass_sublist_support wOut
    rwa [← hvarphi_s] at h
  obtain ⟨p2, q2, hp2, hq2, hpq2, hp2_eq, hq2_eq⟩ := sublist_order_indices hsub_byp hp1 hq1 hpq1
  obtain ⟨p3, q3, hp3, hq3, hpq3, hp3_eq, hq3_eq⟩ :=
    hOutO p2 q2 hp2 hq2 hpq2 (hp2_eq.trans hp1_eq ▸ hiY) (hp2_eq.trans hp1_eq ▸ hid3)
      (hq2_eq.trans hq1_eq ▸ hjY) (hq2_eq.trans hq1_eq ▸ hjd3)
  have hxi_eq : rc.Y_G.support[p3]'hp3 = ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    hp3_eq.trans (hp2_eq.trans hp1_eq)
  have hxj_eq : rc.Y_G.support[q3]'hq3 = ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) :=
    hq3_eq.trans (hq2_eq.trans hq1_eq)
  have hxiG0 : rc.Y_G.support[p3]'hp3 ∈ I.D.G0.verts :=
    hxi_eq ▸ I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hid3)
  have hxjG0 : rc.Y_G.support[q3]'hq3 ∈ I.D.G0.verts := hxj_eq ▸ hjG0
  obtain ⟨k1, hk1, hk1_eq⟩ := List.getElem_of_mem ((I.repWalk_props rc.Y_G).2.1 _ (List.getElem_mem hp3) hxiG0)
  obtain ⟨k2, hk2, hk2_eq⟩ := List.getElem_of_mem ((I.repWalk_props rc.Y_G).2.1 _ (List.getElem_mem hq3) hxjG0)
  have hk1' : k1 ≤ (I.repWalk rc.Y_G).length := by rw [SimpleGraph.Walk.length_support] at hk1; omega
  have hk2' : k2 ≤ (I.repWalk rc.Y_G).length := by rw [SimpleGraph.Walk.length_support] at hk2; omega
  have hk12 : k1 < k2 := by
    by_contra hge
    have hne : k1 ≠ k2 := by
      rintro rfl
      have := (List.Nodup.getElem_inj_iff rc.hYG_path.support_nodup).mp (hk1_eq.symm.trans hk2_eq)
      omega
    obtain ⟨pa, qa, hpa, hqa, hpqa, hpa_eq, hqa_eq⟩ :=
      I.repWalk_G0_order rc.Y_G rc.hYG_path hk2' hk1' (by omega) (hk1_eq.symm ▸ hxiG0)
    have hqa_p3 : qa = p3 := (List.Nodup.getElem_inj_iff rc.hYG_path.support_nodup).mp (hqa_eq.trans hk1_eq)
    have hpa_q3 : pa = q3 := (List.Nodup.getElem_inj_iff rc.hYG_path.support_nodup).mp (hpa_eq.trans hk2_eq)
    omega
  obtain ⟨r₁, r₂, hr1, hr2, hr12, hr1_eq, hr2_eq⟩ := sublist_order_indices rc.hYG_sublist hk1 hk2 hk12
  have hr1' : r₁ ≤ rc.Y.length := by rw [SimpleGraph.Walk.length_support] at hr1; omega
  have hr2' : r₂ ≤ rc.Y.length := by rw [SimpleGraph.Walk.length_support] at hr2; omega
  exact ⟨r₁, r₂, hr1', hr2', hr12, hr1_eq.trans (hk1_eq.trans hxi_eq), hr2_eq.trans (hk2_eq.trans hxj_eq)⟩

private theorem rc_frame_interval_cont (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M' : RootedTopoMinor H I.repGraph}
    {s t : ℕ} (w' : I.repGraph.graph.adj.Walk s t)
    (rc : ReroutedCrossing I W ℓ d₁ d₃ α M')
    (hnbr : ∀ {m₁ m₂ : ℕ} (hm1 : m₁ ≤ w'.length) (hm2 : m₂ ≤ w'.length),
      (m₂ = m₁ + 1 ∨ m₁ = m₂ + 1) →
      w'.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ →
      w'.support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      w'.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support ∧
      w'.support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃)
    (hord : ∀ {i j : ℕ} (hi : i ≤ w'.length) (hj : j ≤ w'.length), i < j →
      w'.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      w'.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      w'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      w'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ (r₁ r₂ : ℕ) (hr1 : r₁ ≤ rc.Y.length) (hr2 : r₂ ≤ rc.Y.length), r₁ < r₂ ∧
        rc.Y.support[r₁]'(by rw [SimpleGraph.Walk.length_support]; omega) = w'.support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        rc.Y.support[r₂]'(by rw [SimpleGraph.Walk.length_support]; omega) = w'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega))
    {lo hi : ℕ} (hlo_le : lo ≤ hi) (hhi_le : hi ≤ w'.length)
    (hlo_fr : w'.support[lo]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ)
    (hhi_fr : w'.support[hi]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ)
    (hlo_Y : w'.support[lo]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support)
    (hhi_Y : w'.support[hi]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support) :
    ∀ j (hj : j ≤ w'.length), lo ≤ j → j ≤ hi →
      w'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ ∧
      w'.support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support := by
  classical
  have hlen_w' := SimpleGraph.Walk.length_support w'
  obtain ⟨p₁, p₂, _, _, hiff, _⟩ := rc.hY_fr_cont
  intro j hj h1 h2
  suffices ∀ d (hd : lo + d ≤ hi),
      w'.support[lo + d]'(by omega) ∈ W.frameVerts ℓ ∧ w'.support[lo + d]'(by omega) ∈ rc.Y.support by
    have hthis := this (j - lo) (by omega)
    have heq_j := walk_support_getElem_congr w' (i₁ := lo + (j - lo)) (i₂ := j) (by omega) (by omega) (by omega)
    exact ⟨heq_j ▸ hthis.1, heq_j ▸ hthis.2⟩
  intro d
  induction d with
  | zero => intro _; exact ⟨hlo_fr, hlo_Y⟩
  | succ d' ihd =>
    intro hd
    by_cases hlast : lo + (d' + 1) = hi
    · have heq := walk_support_getElem_congr w' (i₁ := lo + (d' + 1)) (i₂ := hi) (by omega) (by omega) hlast
      exact ⟨heq.symm ▸ hhi_fr, heq.symm ▸ hhi_Y⟩
    · have hprev := ihd (by omega)
      obtain ⟨hcurY, hcur_d3⟩ := hnbr (m₁ := lo + d') (m₂ := lo + (d' + 1)) (by omega) (by omega)
        (Or.inl (by omega)) hprev.1 hprev.2
      have hlod3 : w'.support[lo]'(by omega) ∈ W.frameBandVerts ℓ d₃ :=
        (W.mem_frameBandVerts_iff ℓ d₃ _).mpr ⟨ℓ, by omega, by omega, hlo_fr⟩
      have hhid3 : w'.support[hi]'(by omega) ∈ W.frameBandVerts ℓ d₃ :=
        (W.mem_frameBandVerts_iff ℓ d₃ _).mpr ⟨ℓ, by omega, by omega, hhi_fr⟩
      obtain ⟨r0, rc_idx, hr0, hrc_i, _, heq0, heqc⟩ :=
        hord (i := lo) (j := lo + (d' + 1)) (by omega) (by omega) (by omega) hlo_Y hlod3 hcurY hcur_d3
      obtain ⟨rc_idx2, r1, _, hr1, _, heqc2, heq1⟩ :=
        hord (i := lo + (d' + 1)) (j := hi) (by omega) hhi_le (by omega) hcurY hcur_d3 hhi_Y hhid3
      have hr_eq : rc_idx = rc_idx2 :=
        (List.Nodup.getElem_inj_iff rc.hY_path.support_nodup).mp (heqc.trans heqc2.symm)
      have hp_r0 := (hiff r0 hr0).mp (heq0.symm ▸ hlo_fr)
      have hp_r1 := (hiff r1 hr1).mp (heq1.symm ▸ hhi_fr)
      exact ⟨by rw [← heqc]; exact (hiff rc_idx hrc_i).mpr ⟨by omega, by omega⟩, hcurY⟩

private theorem untangled_diskExt_sdiff_frame (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    {H : RootedGraph} {M_new : RootedTopoMinor H I.G}
    (htf_new_3 : I.IsWitnessTermFree W ℓ 3 M_new)
    {x : ℕ} (hxM : x ∈ (I.repWitness M_new).realization.verts)
    (hxD : x ∈ I.diskExtVerts W ℓ) (hx_notfr : x ∉ W.frameVerts ℓ) :
    x ∈ I.diskExtVerts W (ℓ - 1) := by
  classical
  rcases (I.mem_diskExtVerts_iff W ℓ x).mp hxD with hxW | ⟨F, hF, hFsub, hxF⟩
  · rcases (W.mem_diskVerts_iff ℓ x).mp hxW with ⟨t, ht, hxt⟩
    have ht' : t ≤ ℓ - 1 := by by_contra hgt; exact hx_notfr ((by omega : t = ℓ) ▸ hxt)
    exact (I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inl ((W.mem_diskVerts_iff (ℓ - 1) x).mpr ⟨t, ht', hxt⟩))
  · by_cases hxG0 : x ∈ I.D.G0.verts
    · have hxW : x ∈ W.diskVerts ℓ := hFsub (Finset.mem_inter.mpr ⟨hxF, hxG0⟩)
      rcases (W.mem_diskVerts_iff ℓ x).mp hxW with ⟨t, ht, hxt⟩
      have ht' : t ≤ ℓ - 1 := by by_contra hgt; exact hx_notfr ((by omega : t = ℓ) ▸ hxt)
      exact (I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inl ((W.mem_diskVerts_iff (ℓ - 1) x).mpr ⟨t, ht', hxt⟩))
    · have hxI : x ∈ I.D.interior F := Finset.mem_sdiff.mpr ⟨hxF, hxG0⟩
      have hFsub' : I.D.ports F ⊆ W.diskVerts (ℓ - 1) := by
        intro p hp
        rcases (W.mem_diskVerts_iff ℓ p).mp (hFsub hp) with ⟨t, ht, hpt⟩
        have ht' : t ≤ ℓ - 1 := by
          by_contra hgt
          have htℓ : t = ℓ := by omega
          have hne : (F.verts ∩ W.frameBandVerts ℓ 3).Nonempty :=
            ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1,
              (W.mem_frameBandVerts_iff ℓ 3 p).mpr ⟨ℓ, by omega, by omega, htℓ ▸ hpt⟩⟩⟩
          exact (I.observation_11_1 W ℓ 3 htf_new_3).1 F hF hne x hxM hxI
        exact (W.mem_diskVerts_iff (ℓ - 1) p).mpr ⟨t, ht', hpt⟩
      exact (I.mem_diskExtVerts_iff W (ℓ - 1) x).mpr (Or.inr ⟨F, hF, hFsub', hxF⟩)

private theorem untangled_hit_flush (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    (hd₁3 : 3 ≤ d₁) (hd₁α : d₁ + α < ℓ)
    {H : RootedGraph} {M M_new : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hRC_eq_of_noose : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      (rc₁.row, rc₁.col) = (rc₂.row, rc₂.col) → rc₁ = rc₂)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (Ls : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hLs_mem : ∀ rc, rc ∈ Ls ↔ rc ∈ RC ∧ rc.e = (u, v))
    (hfr_in_cell : ∀ {x : ℕ},
      x ∈ ((I.repWitness M_new).varphi u v huv hadj).support → x ∈ W.frameVerts ℓ →
      ∃ rc ∈ Ls, x ∈ rc.Y.support ∧ x ∈ W.cell rc.row rc.col)
    (hnbr_same_rc : ∀ {m₁ m₂ : ℕ}
      (hm1 : m₁ ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
      (hm2 : m₂ ≤ ((I.repWitness M_new).varphi u v huv hadj).length),
      (m₂ = m₁ + 1 ∨ m₁ = m₂ + 1) → ∀ rc ∈ Ls,
      ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ →
      ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support ∧
      ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃)
    (horder_in_rcY : ∀ {rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)}, rc ∈ Ls →
      ∀ {i j : ℕ} (hi : i ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
        (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length), i < j →
      ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ (r₁ r₂ : ℕ) (hr1 : r₁ ≤ rc.Y.length) (hr2 : r₂ ≤ rc.Y.length), r₁ < r₂ ∧
        rc.Y.support[r₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        rc.Y.support[r₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega))
    {a b : ℕ} (hab : a ≤ b) (hb_le : b ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
    (h0_not_fr : ((I.repWitness M_new).varphi u v huv hadj).support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameVerts ℓ)
    (hL_not_fr : ((I.repWitness M_new).varphi u v huv hadj).support[((I.repWitness M_new).varphi u v huv hadj).length]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.frameVerts ℓ)
    (hab_disk : ∀ m (hm : m ≤ ((I.repWitness M_new).varphi u v huv hadj).length), a ≤ m → m ≤ b →
      ((I.repWitness M_new).varphi u v huv hadj).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W ℓ)
    (ha_max : a = 0 ∨ ∃ ha0 : 0 < a,
      ((I.repWitness M_new).varphi u v huv hadj).support[a - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ)
    (hb_max : b = ((I.repWitness M_new).varphi u v huv hadj).length ∨
      ∃ hbl : b < ((I.repWitness M_new).varphi u v huv hadj).length,
      ((I.repWitness M_new).varphi u v huv hadj).support[b + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ)
    {m : ℕ} (hm : m ≤ ((I.repWitness M_new).varphi u v huv hadj).length) (ham : a ≤ m) (hmb : m ≤ b)
    (hm_fr : ((I.repWitness M_new).varphi u v huv hadj).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ) :
    ∃ rc ∈ Ls,
      ((∃ a', a ≤ a' ∧ a' < b ∧ m ≤ a' ∧
          (∀ j (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length), a ≤ j → j ≤ a' →
            ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rc.row rc.col ∧
            ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ) ∧
          (∀ j (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length), a' < j → j ≤ b →
            ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.cell rc.row rc.col) ∧
          (∃ ha0 : 0 < a, ((I.repWitness M_new).varphi u v huv hadj).support[a - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ)) ∨
       (∃ b', a < b' ∧ b' ≤ b ∧ b' ≤ m ∧
          (∀ j (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length), b' ≤ j → j ≤ b →
            ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rc.row rc.col ∧
            ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ) ∧
          (∀ j (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length), a ≤ j → j < b' →
            ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ W.cell rc.row rc.col) ∧
          (∃ hbl : b < ((I.repWitness M_new).varphi u v huv hadj).length,
            ((I.repWitness M_new).varphi u v huv hadj).support[b + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ))) := by
  classical
  set w' := (I.repWitness M_new).varphi u v huv hadj
  have hw'_len_eq : w'.length = ((I.repWitness M_new).varphi u v huv hadj).length := rfl
  have hlen_w' := SimpleGraph.Walk.length_support w'
  obtain ⟨rc, hrc, hmY, hm_cell⟩ := hfr_in_cell (List.getElem_mem _) hm_fr
  obtain ⟨p₁, p₂, hp12, hp2, hiff, hcell, hdir⟩ := I.rc_frame_side_split hd₁3 hd₁α htf rc
  have hex_m01 : ∃ (m₀ m₁ : ℕ) (_ : m₀ ≤ m) (_ : m ≤ m₁)
      (_ : a ≤ m₀ ∧ m₀ ≤ w'.length) (_ : m₁ ≤ b ∧ m₁ ≤ w'.length),
      w'.support[m₀]'(by omega) ∈ W.frameVerts ℓ ∧ w'.support[m₀]'(by omega) ∈ rc.Y.support ∧
      w'.support[m₁]'(by omega) ∈ W.frameVerts ℓ ∧ w'.support[m₁]'(by omega) ∈ rc.Y.support ∧
      (∀ j (hj : j ≤ w'.length), a ≤ j → j ≤ b →
        w'.support[j]'(by omega) ∈ W.frameVerts ℓ → w'.support[j]'(by omega) ∈ rc.Y.support → m₀ ≤ j ∧ j ≤ m₁) := by
    let S_rc := (Finset.range (b + 1)).filter fun j =>
      a ≤ j ∧ ∃ hj : j ≤ w'.length, w'.support[j]'(by omega) ∈ W.frameVerts ℓ ∧ w'.support[j]'(by omega) ∈ rc.Y.support
    have hm_S : m ∈ S_rc := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ham, hm, hm_fr, hmY⟩
    have hS_ne : S_rc.Nonempty := ⟨m, hm_S⟩
    have hm0_f := Finset.mem_filter.mp (Finset.min'_mem S_rc hS_ne)
    have hm1_f := Finset.mem_filter.mp (Finset.max'_mem S_rc hS_ne)
    exact ⟨S_rc.min' hS_ne, S_rc.max' hS_ne, Finset.min'_le S_rc m hm_S, Finset.le_max' S_rc m hm_S,
      ⟨hm0_f.2.1, hm0_f.2.2.1⟩, ⟨by have := Finset.mem_range.mp hm1_f.1; omega, hm1_f.2.2.1⟩,
      hm0_f.2.2.2.1, hm0_f.2.2.2.2, hm1_f.2.2.2.1, hm1_f.2.2.2.2,
      fun j hj h1 h2 hjf hjY =>
        have hjS : j ∈ S_rc := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1, hj, hjf, hjY⟩
        ⟨Finset.min'_le S_rc j hjS, Finset.le_max' S_rc j hjS⟩⟩
  obtain ⟨m₀, m₁, hm0_le, hm1_ge, hm0_b, hm1_b, hm0_fr, hm0_Y, hm1_fr, hm1_Y, hm01_ext⟩ := hex_m01
  have hcont_m01 := I.rc_frame_interval_cont W w' rc
    (fun hm1 hm2 h => hnbr_same_rc hm1 hm2 h rc hrc) (horder_in_rcY hrc)
    (by omega) hm1_b.2 hm0_fr hm1_fr hm0_Y hm1_Y
  have hcell_m01 : ∀ j (hj : j ≤ w'.length), m₀ ≤ j → j ≤ m₁ → w'.support[j]'(by omega) ∈ W.cell rc.row rc.col := by
    intro j hj h1 h2
    have ⟨hjfr, hjY⟩ := hcont_m01 j hj h1 h2
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hjY
    have hr' : r ≤ rc.Y.length := by rw [SimpleGraph.Walk.length_support] at hr; omega
    have hpr := (hiff r hr').mp (hreq ▸ hjfr)
    exact hreq ▸ hcell r hr' hpr.1 hpr.2
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    exact h0_not_fr ((walk_support_getElem_congr w' (i₁ := 0) (i₂ := m₀) (by omega) (by omega) (by omega)).symm ▸ hm0_fr)
  have hm1_lt : m₁ < w'.length := by
    by_contra hL
    exact hL_not_fr ((walk_support_getElem_congr w' (i₁ := w'.length) (i₂ := m₁) (by omega) (by omega) (by omega)).symm ▸ hm1_fr)
  obtain ⟨hprevY, hprev_d3⟩ := hnbr_same_rc (m₁ := m₀) (m₂ := m₀ - 1) hm0_b.2 (by omega) (Or.inr (by omega)) rc hrc hm0_fr hm0_Y
  obtain ⟨hnextY, hnext_d3⟩ := hnbr_same_rc (m₁ := m₁) (m₂ := m₁ + 1) hm1_b.2 (by omega) (Or.inl rfl) rc hrc hm1_fr hm1_Y
  have hm0_d3 : w'.support[m₀]'(by omega) ∈ W.frameBandVerts ℓ d₃ :=
    (W.mem_frameBandVerts_iff ℓ d₃ _).mpr ⟨ℓ, by omega, by omega, hm0_fr⟩
  have hm1_d3 : w'.support[m₁]'(by omega) ∈ W.frameBandVerts ℓ d₃ :=
    (W.mem_frameBandVerts_iff ℓ d₃ _).mpr ⟨ℓ, by omega, by omega, hm1_fr⟩
  obtain ⟨rp, r0, hrp, hr0, hltp, heqp, heq0⟩ :=
    horder_in_rcY hrc (i := m₀ - 1) (j := m₀) (by omega) hm0_b.2 (by omega) hprevY hprev_d3 hm0_Y hm0_d3
  obtain ⟨r1, rn, hr1, hrn, hltn, heq1, heqn⟩ :=
    horder_in_rcY hrc (i := m₁) (j := m₁ + 1) hm1_b.2 (by omega) (by omega) hm1_Y hm1_d3 hnextY hnext_d3
  have hr0_in := (hiff r0 hr0).mp (heq0.symm ▸ hm0_fr)
  have hr1_in := (hiff r1 hr1).mp (heq1.symm ▸ hm1_fr)
  have hrp_lt : rp < p₁ := by
    by_contra hge
    have hprev_fr : w'.support[m₀ - 1]'(by omega) ∈ W.frameVerts ℓ := by
      rw [← heqp]; exact (hiff rp hrp).mpr ⟨by omega, by omega⟩
    have hprev_disk : w'.support[m₀ - 1]'(by omega) ∈ I.diskExtVerts W ℓ :=
      (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, hprev_fr⟩))
    have ha_lt_m0 : a < m₀ := by
      by_contra hle; have h_eq : m₀ = a := by omega
      rcases ha_max with ha0 | ⟨_, hnotD⟩
      · omega
      · exact hnotD (by rw [← walk_support_getElem_congr w' (i₁ := m₀ - 1) (i₂ := a - 1) (by omega) (by omega) (by omega)]; exact hprev_disk)
    have hle_min := (hm01_ext (m₀ - 1) (by omega) (by omega) (by omega) hprev_fr hprevY).1; omega
  have hrn_gt : p₂ < rn := by
    by_contra hle
    have hnext_fr : w'.support[m₁ + 1]'(by omega) ∈ W.frameVerts ℓ := by
      rw [← heqn]; exact (hiff rn hrn).mpr ⟨by omega, by omega⟩
    have hnext_disk : w'.support[m₁ + 1]'(by omega) ∈ I.diskExtVerts W ℓ :=
      (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, hnext_fr⟩))
    have hm1_lt_b : m₁ < b := by
      by_contra hge; have h_eq : m₁ = b := by omega
      rcases hb_max with hbl | ⟨_, hnotD⟩
      · omega
      · exact hnotD (by rw [← walk_support_getElem_congr w' (i₁ := m₁ + 1) (i₂ := b + 1) (by omega) (by omega) (by omega)]; exact hnext_disk)
    have hle_max := (hm01_ext (m₁ + 1) (by omega) (by omega) (by omega) hnext_fr hnextY).2; omega
  have hcell_to_bounds : ∀ j (hj : j ≤ w'.length), a ≤ j → j ≤ b →
      w'.support[j]'(by omega) ∈ W.cell rc.row rc.col → m₀ ≤ j ∧ j ≤ m₁ := by
    intro j hj h1 h2 hcell_j
    have hj_fr : w'.support[j]'(by omega) ∈ W.frameVerts ℓ :=
      (W.mem_frameVerts_iff ℓ _).mpr ⟨rc.row, rc.col, rc.hnoose_fr, hcell_j⟩
    obtain ⟨rc', hrc', hjY', hj_cell'⟩ := hfr_in_cell (List.getElem_mem _) hj_fr
    have hnoose_eq : (rc'.row, rc'.col) = (rc.row, rc.col) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hj_cell' hcell_j
    have hrc_eq : rc' = rc :=
      hRC_eq_of_noose ((hLs_mem rc').mp hrc').1 ((hLs_mem rc).mp hrc).1 hnoose_eq
    exact hm01_ext j hj h1 h2 hj_fr (hrc_eq ▸ hjY')
  refine ⟨rc, hrc, ?_⟩
  rcases hdir with ⟨hin_L, hin_R⟩ | ⟨hout_L, hout_R⟩
  · have hprev_out : w'.support[m₀ - 1]'(by omega) ∉ I.diskExtVerts W ℓ := by
      rw [← heqp]; exact hin_L rp hrp hrp_lt
    have hnext_in : w'.support[m₁ + 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) := by
      rw [← heqn]; exact hin_R rn hrn hrn_gt
    clear heqp heq0 heq1 heqn
    have hm0_eq_a : m₀ = a := by
      by_contra hne; exact hprev_out (hab_disk (m₀ - 1) (by omega) (by omega) (by omega))
    have hm1_lt_b : m₁ < b := by
      by_contra hge; have h_eq : m₁ = b := by omega
      rcases hb_max with hbl | ⟨_, hnotD⟩
      · omega
      · exact hnotD (by rw [← walk_support_getElem_congr w' (i₁ := m₁ + 1) (i₂ := b + 1) (by omega) (by omega) (by omega)]; exact I.diskExtVerts_mono W (by omega) hnext_in)
    left
    refine ⟨m₁, by omega, hm1_lt_b, hm1_ge,
      fun j hj h1 h2 => ⟨hcell_m01 j hj (by omega) h2, (hcont_m01 j hj (by omega) h2).1⟩,
      fun j hj h1 h2 hcell_j => by have := (hcell_to_bounds j hj (by omega) h2 hcell_j).2; omega,
      ⟨by omega, by rw [← walk_support_getElem_congr w' (i₁ := m₀ - 1) (i₂ := a - 1) (by omega) (by omega) (by omega)]; exact hprev_out⟩⟩
  · have hprev_in : w'.support[m₀ - 1]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) := by
      rw [← heqp]; exact hout_L rp hrp hrp_lt
    have hnext_out : w'.support[m₁ + 1]'(by omega) ∉ I.diskExtVerts W ℓ := by
      rw [← heqn]; exact hout_R rn hrn hrn_gt
    clear heqp heq0 heq1 heqn
    have hm1_eq_b : m₁ = b := by
      by_contra hne; exact hnext_out (hab_disk (m₁ + 1) (by omega) (by omega) (by omega))
    have ha_lt_m0 : a < m₀ := by
      by_contra hle; have h_eq : m₀ = a := by omega
      rcases ha_max with ha0 | ⟨_, hnotD⟩
      · omega
      · exact hnotD (by rw [← walk_support_getElem_congr w' (i₁ := m₀ - 1) (i₂ := a - 1) (by omega) (by omega) (by omega)]; exact I.diskExtVerts_mono W (by omega) hprev_in)
    right
    refine ⟨m₀, ha_lt_m0, by omega, hm0_le,
      fun j hj h1 h2 => ⟨hcell_m01 j hj h1 (by omega), (hcont_m01 j hj h1 (by omega)).1⟩,
      fun j hj h1 h2 hcell_j => by have := (hcell_to_bounds j hj h1 (by omega) hcell_j).1; omega,
      ⟨by omega, by rw [← walk_support_getElem_congr w' (i₁ := m₁ + 1) (i₂ := b + 1) (by omega) (by omega) (by omega)]; exact hnext_out⟩⟩

private theorem untangled_cond4 (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₁α : d₁ + α < ℓ) (hd₁3 : 3 ≤ d₁)
    {H : RootedGraph} {M M_new : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (htf_new_3 : I.IsWitnessTermFree W ℓ 3 M_new)
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hRC_disj_mem : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      ((rc₁.row, rc₁.col) ≠ (rc₂.row, rc₂.col) ∨ rc₁.e ≠ rc₂.e) →
      (∀ x ∈ rc₁.Y.support, x ∉ rc₂.Y.support) ∧ (rc₁.row, rc₁.col) ≠ (rc₂.row, rc₂.col))
    (hRC_eq_of_noose : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      (rc₁.row, rc₁.col) = (rc₂.row, rc₂.col) → rc₁ = rc₂)
    {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
    (Ls : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hLs_mem : ∀ rc, rc ∈ Ls ↔ rc ∈ RC ∧ rc.e = (u, v))
    (hfr_in_cell : ∀ {x : ℕ},
      x ∈ ((I.repWitness M_new).varphi u v huv hadj).support → x ∈ W.frameVerts ℓ →
      ∃ rc ∈ Ls, x ∈ rc.Y.support ∧ x ∈ W.cell rc.row rc.col)
    (hnbr_same_rc : ∀ {m₁ m₂ : ℕ}
      (hm1 : m₁ ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
      (hm2 : m₂ ≤ ((I.repWitness M_new).varphi u v huv hadj).length),
      (m₂ = m₁ + 1 ∨ m₁ = m₂ + 1) → ∀ rc ∈ Ls,
      ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ →
      ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support ∧
      ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃)
    (horder_in_rcY : ∀ {rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)}, rc ∈ Ls →
      ∀ {i j : ℕ} (hi : i ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
        (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length), i < j →
      ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ (r₁ r₂ : ℕ) (hr1 : r₁ ≤ rc.Y.length) (hr2 : r₂ ≤ rc.Y.length), r₁ < r₂ ∧
        rc.Y.support[r₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        rc.Y.support[r₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (k : ℕ) (hk : k ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
    (hk_fr : ((I.repWitness M_new).varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ) :
    ∃ a b : ℕ, a ≤ k ∧ k ≤ b ∧
      (I.IsDiskSeg W ℓ (I.repWitness M_new) (u, v) a b ∨
       I.IsDanglingDiskSeg W ℓ (I.repWitness M_new) (u, v) a b) := by
  classical
  set M_new' := I.repWitness M_new
  set w' := M_new'.varphi u v huv hadj
  have hw'_len_eq : w'.length = ((I.repWitness M_new).varphi u v huv hadj).length := rfl
  have hlen_w' := SimpleGraph.Walk.length_support w'
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓq : ℓ < q := by omega
  have hk_disk : w'.support[k]'(by omega) ∈ I.diskExtVerts W ℓ :=
    (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, hk_fr⟩))
  have hex_a : ∃ (a : ℕ) (_ : a ≤ k),
      (∀ m (hm : m ≤ w'.length), a ≤ m → m ≤ k → w'.support[m]'(by omega) ∈ I.diskExtVerts W ℓ) ∧
      (a = 0 ∨ ∃ ha0 : 0 < a, w'.support[a - 1]'(by omega) ∉ I.diskExtVerts W ℓ) := by
    let Sa := (Finset.range (k + 1)).filter fun t =>
      t ≤ k ∧ ∀ m (hm : m ≤ w'.length), t ≤ m → m ≤ k → w'.support[m]'(by omega) ∈ I.diskExtVerts W ℓ
    have hne : Sa.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, fun m hm h1 h2 => by
        rw [walk_support_getElem_congr w' (i₁ := m) (i₂ := k) (by omega) (by omega) (by omega)]; exact hk_disk⟩⟩
    let a := Sa.min' hne
    have ha_mem := Finset.mem_filter.mp (Finset.min'_mem Sa hne)
    refine ⟨a, ha_mem.2.1, ha_mem.2.2, ?_⟩
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right; refine ⟨by omega, fun hprev => ?_⟩
      have ha1_mem : a - 1 ∈ Sa := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, fun m hm h1 h2 => ?_⟩
        by_cases hma : m = a - 1
        · rw [walk_support_getElem_congr w' (i₁ := m) (i₂ := a - 1) (by omega) (by omega) hma]; exact hprev
        · exact ha_mem.2.2 m hm (by omega) h2
      have := Finset.min'_le Sa (a - 1) ha1_mem; omega
  have hex_b : ∃ (b : ℕ) (_ : k ≤ b) (_ : b ≤ w'.length),
      (∀ m (hm : m ≤ w'.length), k ≤ m → m ≤ b → w'.support[m]'(by omega) ∈ I.diskExtVerts W ℓ) ∧
      (b = w'.length ∨ ∃ hbl : b < w'.length, w'.support[b + 1]'(by omega) ∉ I.diskExtVerts W ℓ) := by
    let Sb := (Finset.range (w'.length + 1)).filter fun t =>
      k ≤ t ∧ t ≤ w'.length ∧ ∀ m (hm : m ≤ w'.length), k ≤ m → m ≤ t → w'.support[m]'(by omega) ∈ I.diskExtVerts W ℓ
    have hne : Sb.Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, hk, fun m hm h1 h2 => by
        rw [walk_support_getElem_congr w' (i₁ := m) (i₂ := k) (by omega) (by omega) (by omega)]; exact hk_disk⟩⟩
    let b := Sb.max' hne
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem Sb hne)
    refine ⟨b, hb_mem.2.1, hb_mem.2.2.1, hb_mem.2.2.2, ?_⟩
    by_cases hbl : b = w'.length
    · exact Or.inl hbl
    · right; refine ⟨by omega, fun hnext => ?_⟩
      have hb1_mem : b + 1 ∈ Sb := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega, fun m hm h1 h2 => ?_⟩
        by_cases hmb : m = b + 1
        · rw [walk_support_getElem_congr w' (i₁ := m) (i₂ := b + 1) (by omega) (by omega) hmb]; exact hnext
        · exact hb_mem.2.2.2 m hm h1 (by omega)
      have := Finset.le_max' Sb (b + 1) hb1_mem; omega
  obtain ⟨a, hak, ha_disk, ha_max⟩ := hex_a
  obtain ⟨b, hkb, hb_le, hb_disk, hb_max⟩ := hex_b
  have hab_disk : ∀ m (hm : m ≤ w'.length), a ≤ m → m ≤ b → w'.support[m]'(by omega) ∈ I.diskExtVerts W ℓ := fun m hm h1 h2 =>
    if hmk : m ≤ k then ha_disk m hm h1 hmk else hb_disk m hm (by omega) h2
  have h0_not_fr : w'.support[0]'(by omega) ∉ W.frameVerts ℓ := by
    rw [walk_support_zero w']; intro hfr
    exact htf_new_3.1 (M_new.phi u) (Finset.mem_image.mpr ⟨u, (H.graph.adj_verts u v hadj).1, rfl⟩)
      ((I.mem_extRegion_iff (W.frameBandVerts ℓ 3) _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, hfr⟩)))
  have hL_not_fr : w'.support[w'.length]'(by omega) ∉ W.frameVerts ℓ := by
    rw [walk_support_last w']; intro hfr
    exact htf_new_3.1 (M_new.phi v) (Finset.mem_image.mpr ⟨v, (H.graph.adj_verts u v hadj).2, rfl⟩)
      ((I.mem_extRegion_iff (W.frameBandVerts ℓ 3) _).mpr (Or.inl ((W.mem_frameBandVerts_iff ℓ 3 _).mpr ⟨ℓ, by omega, by omega, hfr⟩)))
  have hhit_flush := fun {m : ℕ} (hm : m ≤ w'.length) (ham : a ≤ m) (hmb : m ≤ b)
      (hm_fr : w'.support[m]'(by omega) ∈ W.frameVerts ℓ) =>
    I.untangled_hit_flush W hd₁3 hd₁α htf RC hRC_eq_of_noose huv hadj Ls hLs_mem
      hfr_in_cell hnbr_same_rc horder_in_rcY (by omega) hb_le h0_not_fr hL_not_fr hab_disk ha_max hb_max hm ham hmb hm_fr
  have hstep_apex : ∀ {i₁ i₂ : ℕ} (h1 : i₁ ≤ w'.length) (h2 : i₂ ≤ w'.length),
      (i₂ = i₁ + 1 ∨ i₁ = i₂ + 1) → a ≤ i₁ → i₁ ≤ b →
      w'.support[i₁]'(by omega) ∉ W.frameVerts ℓ →
      w'.support[i₂]'(by omega) ∉ I.diskExtVerts W ℓ →
      w'.support[i₂]'(by omega) ∈ I.A := by
    intro i₁ i₂ h1 h2 hadj_i hi1a hi1b h1_notfr h2_out
    by_contra h2_notA
    have h1_in : w'.support[i₁]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) :=
      I.untangled_diskExt_sdiff_frame W hℓ1 htf_new_3
        (mem_realization_verts_of_varphi_u M_new' huv hadj (List.getElem_mem _))
        (hab_disk i₁ h1 hi1a hi1b) h1_notfr
    have h1_notA : w'.support[i₁]'(by omega) ∉ I.A := fun hA =>
      (I.diskExtVerts_disjoint_A W (ℓ - 1)) (Finset.mem_inter.mpr ⟨h1_in, hA⟩)
    have h2_notfr : w'.support[i₂]'(by omega) ∉ W.frameVerts ℓ := fun hfr =>
      h2_out ((I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, hfr⟩)))
    have he_12 : s(w'.support[i₁]'(by omega), w'.support[i₂]'(by omega)) ∈ w'.edges := by
      rcases hadj_i with rfl | rfl
      · exact (walk_mem_edges_iff w' _).mpr ⟨i₁, by omega, rfl⟩
      · rw [Sym2.eq_swap]; exact (walk_mem_edges_iff w' _).mpr ⟨i₂, by omega, rfl⟩
    have h2_in := (I.diskExtVerts_step_iff W hℓ1 hℓq htf_new_3
      (realization_adj_of_mem_edges_u M_new' huv hadj he_12) h1_notfr h2_notfr h1_notA h2_notA).mp h1_in
    exact h2_out (I.diskExtVerts_mono W (by omega) h2_in)
  refine ⟨a, b, hak, hkb, ?_⟩
  by_cases ha_fr : w'.support[a]'(by omega) ∈ W.frameVerts ℓ
  · obtain ⟨rcL, hrcL, hL_cases⟩ := hhit_flush (by omega) le_rfl (by omega) ha_fr
    rcases hL_cases with ⟨a', haa', ha'b, _, hL_in, hL_out, ha_prev⟩ | ⟨b', hab', _, hb'a, _⟩
    · by_cases hb_fr : w'.support[b]'(by omega) ∈ W.frameVerts ℓ
      · obtain ⟨rcR, hrcR, hR_cases⟩ := hhit_flush hb_le (by omega) le_rfl hb_fr
        rcases hR_cases with ⟨a'', _, ha''b, hba'', _⟩ | ⟨b', hab', hb'b, _, hR_in, hR_out, hb_next⟩
        · omega
        · have hne_LR : (rcL.row, rcL.col) ≠ (rcR.row, rcR.col) := fun heq =>
            hL_out b hb_le ha'b le_rfl (by rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]; exact (hR_in b hb_le hb'b le_rfl).1)
          have ha'_lt_b' : a' < b' := by
            by_contra hge
            exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne_LR)
              (hL_in a' (by omega) haa' le_rfl).1 (hR_in a' (by omega) (by omega) (by omega)).1
          have ha'1_lt_b' : a' + 1 < b' := by
            by_contra hge
            have heq_b' : b' = a' + 1 := by omega
            have ha'_fr := (hL_in a' (by omega) haa' le_rfl).2
            have ha'_cell := (hL_in a' (by omega) haa' le_rfl).1
            obtain ⟨rcL', hrcL', ha'Y', ha'_cell'⟩ := hfr_in_cell (List.getElem_mem (by omega : a' < w'.support.length)) ha'_fr
            have hrcL_eq : rcL' = rcL := by
              have hn : (rcL'.row, rcL'.col) = (rcL.row, rcL.col) := by
                by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) ha'_cell' ha'_cell
              exact hRC_eq_of_noose ((hLs_mem rcL').mp hrcL').1 ((hLs_mem rcL).mp hrcL).1 hn
            have hnbr := (hnbr_same_rc (m₁ := a') (m₂ := a' + 1) (by omega) (by omega) (Or.inl rfl) rcL hrcL ha'_fr (hrcL_eq ▸ ha'Y')).1
            have hb'_fr := (hR_in b' (by omega) le_rfl hb'b).2
            have hb'_cell := (hR_in b' (by omega) le_rfl hb'b).1
            obtain ⟨rcR', hrcR', hb'Y', hb'_cell'⟩ := hfr_in_cell (List.getElem_mem (by omega : b' < w'.support.length)) hb'_fr
            have hrcR_eq : rcR' = rcR := by
              have hn : (rcR'.row, rcR'.col) = (rcR.row, rcR.col) := by
                by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hb'_cell' hb'_cell
              exact hRC_eq_of_noose ((hLs_mem rcR').mp hrcR').1 ((hLs_mem rcR).mp hrcR).1 hn
            have hdisj_LR := (hRC_disj_mem ((hLs_mem rcL).mp hrcL).1 ((hLs_mem rcR).mp hrcR).1 (Or.inl hne_LR)).1
            exact hdisj_LR _ hnbr (by rw [walk_support_getElem_congr w' (i₁ := a' + 1) (i₂ := b') (by omega) (by omega) heq_b'.symm]; exact hrcR_eq ▸ hb'Y')
          have hmid_disk : ∀ j (hj : j ≤ w'.length), a' < j → j < b' → w'.support[j]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) := by
            intro j hj h1 h2
            apply I.untangled_diskExt_sdiff_frame W hℓ1 htf_new_3
              (mem_realization_verts_of_varphi_u M_new' huv hadj (List.getElem_mem _))
              (hab_disk j hj (by omega) (by omega))
            intro hj_fr
            obtain ⟨rcJ, _, hJ_cases⟩ := hhit_flush hj (by omega) (by omega) hj_fr
            rcases hJ_cases with ⟨aJ, haaJ, _, hjaJ, hJ_in, _, _⟩ | ⟨bJ, _, hbJb, hbJj, hJ_in, _, _⟩
            · have heq : (rcJ.row, rcJ.col) = (rcL.row, rcL.col) := by
                by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne)
                  (hJ_in a (by omega) le_rfl haaJ).1 (hL_in a (by omega) le_rfl haa').1
              exact hL_out j hj h1 (by omega) (by rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]; exact (hJ_in j hj (by omega) hjaJ).1)
            · have heq : (rcJ.row, rcJ.col) = (rcR.row, rcR.col) := by
                by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne)
                  (hJ_in b hb_le hbJb le_rfl).1 (hR_in b hb_le hb'b le_rfl).1
              exact hR_out j hj (by omega) h2 (by rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]; exact (hJ_in j hj hbJj (by omega)).1)
          exact Or.inl ⟨hℓ1, ⟨huv, hadj⟩, by omega, hb_le,
            ⟨(rcL.row, rcL.col), (rcR.row, rcR.col), rcL.hnoose_fr, rcR.hnoose_fr, hne_LR,
             a', b', haa', ha'1_lt_b', hb'b,
             fun j hj h1 h2 => (hL_in j hj h1 h2).1, hmid_disk, fun j hj h1 h2 => (hR_in j hj h1 h2).1⟩,
            ha_prev, hb_next⟩
      · have hmid_disk : ∀ j (hj : j ≤ w'.length), a' < j → j ≤ b → w'.support[j]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) := by
          intro j hj h1 h2
          apply I.untangled_diskExt_sdiff_frame W hℓ1 htf_new_3
            (mem_realization_verts_of_varphi_u M_new' huv hadj (List.getElem_mem _))
            (hab_disk j hj (by omega) h2)
          intro hj_fr
          obtain ⟨rcJ, _, hJ_cases⟩ := hhit_flush hj (by omega) h2 hj_fr
          rcases hJ_cases with ⟨aJ, haaJ, _, hjaJ, hJ_in, _, _⟩ | ⟨bJ, _, hbJb, _, hJ_in, _, _⟩
          · have heq : (rcJ.row, rcJ.col) = (rcL.row, rcL.col) := by
              by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne)
                (hJ_in a (by omega) le_rfl haaJ).1 (hL_in a (by omega) le_rfl haa').1
            exact hL_out j hj h1 h2 (by rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]; exact (hJ_in j hj (by omega) hjaJ).1)
          · exact hb_fr (hJ_in b hb_le hbJb le_rfl).2
        exact Or.inr ⟨hℓ1, ⟨huv, hadj⟩, by omega, hb_le,
          Or.inl ⟨hb_max.imp id (fun ⟨hbl, hnext⟩ => ⟨hbl, hstep_apex hb_le (by omega) (Or.inl rfl) (by omega) le_rfl hb_fr hnext⟩),
            ha_prev, (rcL.row, rcL.col), rcL.hnoose_fr,
            a', haa', ha'b, fun j hj h1 h2 => (hL_in j hj h1 h2).1, hmid_disk⟩⟩
    · omega
  · obtain ⟨rcK, _, hK_cases⟩ := hhit_flush hk hak hkb hk_fr
    rcases hK_cases with ⟨a', haa', _, _, hK_in, _, _⟩ | ⟨b', hab', hb'b, _, hR_in, hR_out, hb_next⟩
    · exact absurd (hK_in a (by omega) le_rfl haa').2 ha_fr
    · have hmid_disk : ∀ j (hj : j ≤ w'.length), a ≤ j → j < b' → w'.support[j]'(by omega) ∈ I.diskExtVerts W (ℓ - 1) := by
        intro j hj h1 h2
        apply I.untangled_diskExt_sdiff_frame W hℓ1 htf_new_3
          (mem_realization_verts_of_varphi_u M_new' huv hadj (List.getElem_mem _))
          (hab_disk j hj h1 (by omega))
        intro hj_fr
        obtain ⟨rcJ, _, hJ_cases⟩ := hhit_flush hj h1 (by omega) hj_fr
        rcases hJ_cases with ⟨aJ, haaJ, _, _, hJ_in, _, _⟩ | ⟨bJ, _, hbJb, hbJj, hJ_in, _, _⟩
        · exact ha_fr (hJ_in a (by omega) le_rfl haaJ).2
        · have heq : (rcJ.row, rcJ.col) = (rcK.row, rcK.col) := by
            by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne)
              (hJ_in b hb_le hbJb le_rfl).1 (hR_in b hb_le hb'b le_rfl).1
          exact hR_out j hj h1 h2 (by rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]; exact (hJ_in j hj hbJj (by omega)).1)
      exact Or.inr ⟨hℓ1, ⟨huv, hadj⟩, by omega, hb_le,
        Or.inr ⟨ha_max.imp id (fun ⟨ha0, hprev⟩ => ⟨ha0, hstep_apex (by omega) (by omega) (Or.inr (by omega)) le_rfl (by omega) ha_fr hprev⟩),
          hb_next, (rcK.row, rcK.col), rcK.hnoose_fr,
          b', hab', hb'b, hmid_disk, fun j hj h1 h2 => (hR_in j hj h1 h2).1⟩⟩

private theorem untangled_seg_max (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ : ℕ}
    {H : RootedGraph} {M_new' : RootedTopoMinor H I.repGraph}
    {e₁ : ℕ × ℕ} (hp1 : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2)
    {a b : ℕ} (hseg : I.IsDiskSeg W ℓ M_new' e₁ a b ∨ I.IsDanglingDiskSeg W ℓ M_new' e₁ a b) :
    ∃ (hab : a < b) (hb : b ≤ (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).length),
      (∀ m (hm : m ≤ (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).length), a ≤ m → m ≤ b →
        (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).support[m]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ I.diskExtVerts W ℓ) ∧
      (a = 0 ∨ ∃ ha0 : 0 < a,
        (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).support[a - 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ) ∧
      (b = (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).length ∨ ∃ hbl : b < (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).length,
        (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).support[b + 1]'(by rw [SimpleGraph.Walk.length_support]; omega) ∉ I.diskExtVerts W ℓ) := by
  classical
  have hcell_D : ∀ {p : Fin (2 * q) × Fin (2 * q)} {x : ℕ}, Workspace.inFrame q ℓ p.1 p.2 → x ∈ W.cell p.1 p.2 → x ∈ I.diskExtVerts W ℓ :=
    fun {p x} hfr hc => (I.mem_diskExtVerts_iff W ℓ x).mpr (Or.inl ((W.mem_diskVerts_iff ℓ x).mpr ⟨ℓ, le_rfl, (W.mem_frameVerts_iff ℓ x).mpr ⟨p.1, p.2, hfr, hc⟩⟩))
  have hA_notD : ∀ {x : ℕ}, x ∈ I.A → x ∉ I.diskExtVerts W ℓ := fun hA hD =>
    I.diskExtVerts_disjoint_A W ℓ (Finset.mem_inter.mpr ⟨hD, hA⟩)
  rcases hseg with ⟨_, _, hab, hb, ⟨pu, pv, hpu, hpv, _, a', b', haa', ha'b', hb'b, h1, h2, h3⟩, ha_p, hb_n⟩ |
                    ⟨_, _, hab, hb, ⟨hbA, ha_p, pu, hpu, a', haa', ha'b, h1, h2⟩ | ⟨haA, hb_n, pv, hpv, b', hab', hb'b, h1, h2⟩⟩
  · refine ⟨hab, hb, fun m hm hm1 hm2 => ?_, Or.inr ha_p, Or.inr hb_n⟩
    by_cases hle1 : m ≤ a'
    · exact hcell_D hpu (h1 m hm hm1 hle1)
    · by_cases hlt2 : m < b'
      · exact I.diskExtVerts_mono W (by omega) (h2 m hm (by omega) hlt2)
      · exact hcell_D hpv (h3 m hm (by omega) hm2)
  · refine ⟨hab, hb, fun m hm hm1 hm2 => ?_, Or.inr ha_p, hbA.imp id (fun ⟨hbl, hA⟩ => ⟨hbl, hA_notD hA⟩)⟩
    by_cases hle1 : m ≤ a'
    · exact hcell_D hpu (h1 m hm hm1 hle1)
    · exact I.diskExtVerts_mono W (by omega) (h2 m hm (by omega) hm2)
  · refine ⟨hab, hb, fun m hm hm1 hm2 => ?_, haA.imp id (fun ⟨ha0, hA⟩ => ⟨ha0, hA_notD hA⟩), Or.inr hb_n⟩
    by_cases hlt1 : m < b'
    · exact I.diskExtVerts_mono W (by omega) (h1 m hm hm1 hlt1)
    · exact hcell_D hpv (h2 m hm (by omega) hm2)

private theorem untangled_cond5 (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₃ α : ℕ}
    {H : RootedGraph} {M M_new : RootedTopoMinor H I.G}
    (RC : List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (LsF : ∀ (u v : ℕ), u < v → H.graph.adj.Adj u v → List (ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)))
    (hRC_eq_of_noose : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      (rc₁.row, rc₁.col) = (rc₂.row, rc₂.col) → rc₁ = rc₂)
    (hLsF_mem : ∀ u v huv hadj rc, rc ∈ LsF u v huv hadj ↔ rc ∈ RC ∧ rc.e = (u, v))
    (hfr_in_cell : ∀ {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v) {x : ℕ},
      x ∈ ((I.repWitness M_new).varphi u v huv hadj).support → x ∈ W.frameVerts ℓ →
      ∃ rc ∈ LsF u v huv hadj, x ∈ rc.Y.support ∧ x ∈ W.cell rc.row rc.col)
    (hnbr_same_rc : ∀ {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
      {m₁ m₂ : ℕ} (hm1 : m₁ ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
      (hm2 : m₂ ≤ ((I.repWitness M_new).varphi u v huv hadj).length),
      (m₂ = m₁ + 1 ∨ m₁ = m₂ + 1) → ∀ rc ∈ LsF u v huv hadj,
      ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ →
      ((I.repWitness M_new).varphi u v huv hadj).support[m₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support ∧
      ((I.repWitness M_new).varphi u v huv hadj).support[m₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃)
    (horder_in_rcY : ∀ {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
      {rc : ReroutedCrossing I W ℓ d₁ d₃ α (I.repWitness M)}, rc ∈ LsF u v huv hadj →
      ∀ {i j : ℕ} (hi : i ≤ ((I.repWitness M_new).varphi u v huv hadj).length)
        (hj : j ≤ ((I.repWitness M_new).varphi u v huv hadj).length), i < j →
      ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ rc.Y.support →
      ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₃ →
      ∃ (r₁ r₂ : ℕ) (hr1 : r₁ ≤ rc.Y.length) (hr2 : r₂ ≤ rc.Y.length), r₁ < r₂ ∧
        rc.Y.support[r₁]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWitness M_new).varphi u v huv hadj).support[i]'(by rw [SimpleGraph.Walk.length_support]; omega) ∧
        rc.Y.support[r₂]'(by rw [SimpleGraph.Walk.length_support]; omega) =
          ((I.repWitness M_new).varphi u v huv hadj).support[j]'(by rw [SimpleGraph.Walk.length_support]; omega))
    (i j : Fin (2 * q)) (hij_fr : Workspace.inFrame q ℓ i j)
    (e₁ e₂ : ℕ × ℕ) (a₁ b₁ a₂ b₂ : ℕ)
    (hseg1 : I.IsDiskSeg W ℓ (I.repWitness M_new) e₁ a₁ b₁ ∨ I.IsDanglingDiskSeg W ℓ (I.repWitness M_new) e₁ a₁ b₁)
    (hseg2 : I.IsDiskSeg W ℓ (I.repWitness M_new) e₂ a₂ b₂ ∨ I.IsDanglingDiskSeg W ℓ (I.repWitness M_new) e₂ a₂ b₂)
    (hhit1 : ∃ (hp₁ : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2) (k₁ : ℕ)
      (hk₁ : k₁ ≤ ((I.repWitness M_new).varphi e₁.1 e₁.2 hp₁.1 hp₁.2).length),
      a₁ ≤ k₁ ∧ k₁ ≤ b₁ ∧
      ((I.repWitness M_new).varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j)
    (hhit2 : ∃ (hp₂ : e₂.1 < e₂.2 ∧ H.graph.adj.Adj e₂.1 e₂.2) (k₂ : ℕ)
      (hk₂ : k₂ ≤ ((I.repWitness M_new).varphi e₂.1 e₂.2 hp₂.1 hp₂.2).length),
      a₂ ≤ k₂ ∧ k₂ ≤ b₂ ∧
      ((I.repWitness M_new).varphi e₂.1 e₂.2 hp₂.1 hp₂.2).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j) :
    e₁ = e₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  rcases hhit1 with ⟨hp1, k₁, hk1, ha1k, hk1b, hk1_cell⟩
  rcases hhit2 with ⟨hp2, k₂, hk2, ha2k, hk2b, hk2_cell⟩
  set M_new' := I.repWitness M_new
  have hk1_fr : (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ :=
    (W.mem_frameVerts_iff ℓ _).mpr ⟨i, j, hij_fr, hk1_cell⟩
  have hk2_fr : (M_new'.varphi e₂.1 e₂.2 hp2.1 hp2.2).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ :=
    (W.mem_frameVerts_iff ℓ _).mpr ⟨i, j, hij_fr, hk2_cell⟩
  obtain ⟨rc₁, hrc1, hk1Y, hk1_rc⟩ := hfr_in_cell hp1.1 hp1.2 (List.getElem_mem _) hk1_fr
  obtain ⟨rc₂, hrc2, hk2Y, hk2_rc⟩ := hfr_in_cell hp2.1 hp2.2 (List.getElem_mem _) hk2_fr
  have hnoose1 : (rc₁.row, rc₁.col) = (i, j) := by
    by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hk1_rc hk1_cell
  have hnoose2 : (rc₂.row, rc₂.col) = (i, j) := by
    by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hk2_rc hk2_cell
  have hrc_eq : rc₁ = rc₂ :=
    hRC_eq_of_noose ((hLsF_mem e₁.1 e₁.2 hp1.1 hp1.2 rc₁).mp hrc1).1
                    ((hLsF_mem e₂.1 e₂.2 hp2.1 hp2.2 rc₂).mp hrc2).1 (hnoose1.trans hnoose2.symm)
  have he_eq : e₁ = e₂ :=
    ((hLsF_mem e₁.1 e₁.2 hp1.1 hp1.2 rc₁).mp hrc1).2.symm.trans
      ((congrArg ReroutedCrossing.e hrc_eq).trans ((hLsF_mem e₂.1 e₂.2 hp2.1 hp2.2 rc₂).mp hrc2).2)
  subst he_eq
  refine ⟨rfl, ?_⟩
  let w' := M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2
  have hw'_len_m : w'.length = (M_new'.varphi e₁.1 e₁.2 hp1.1 hp1.2).length := rfl
  have hw'_len_eq : w'.length = ((I.repWitness M_new).varphi e₁.1 e₁.2 hp1.1 hp1.2).length := rfl
  have hk1' : k₁ ≤ w'.length := hk1
  have hk2' : k₂ ≤ w'.length := hk2
  have hlen_w' : w'.support.length = w'.length + 1 := SimpleGraph.Walk.length_support w'
  obtain ⟨hab1, hb1_le, h1_in, h1_L, h1_R⟩ := I.untangled_seg_max W hp1 hseg1
  obtain ⟨hab2, hb2_le, h2_in, h2_L, h2_R⟩ := I.untangled_seg_max W hp1 hseg2
  have hbetween_in : ∀ m (hm : m ≤ w'.length), min k₁ k₂ ≤ m → m ≤ max k₁ k₂ → w'.support[m]'(by omega) ∈ I.diskExtVerts W ℓ := by
    intro m hm h1 h2
    let lo := min k₁ k₂; let hi := max k₁ k₂
    have hlo_hi_le : lo ≤ hi ∧ hi ≤ w'.length := by dsimp only [lo, hi]; omega
    have hlo_hi_props : w'.support[lo]'(by omega) ∈ W.frameVerts ℓ ∧ w'.support[hi]'(by omega) ∈ W.frameVerts ℓ ∧
        w'.support[lo]'(by omega) ∈ rc₁.Y.support ∧ w'.support[hi]'(by omega) ∈ rc₁.Y.support := by
      rcases le_total k₁ k₂ with hle | hle
      · have hlo_e : lo = k₁ := min_eq_left hle; have hhi_e : hi = k₂ := max_eq_right hle
        exact ⟨(walk_support_getElem_congr w' (by omega) (by omega) hlo_e).symm ▸ hk1_fr,
               (walk_support_getElem_congr w' (by omega) (by omega) hhi_e).symm ▸ hk2_fr,
               (walk_support_getElem_congr w' (by omega) (by omega) hlo_e).symm ▸ hk1Y,
               (walk_support_getElem_congr w' (by omega) (by omega) hhi_e).symm ▸ (hrc_eq ▸ hk2Y)⟩
      · have hlo_e : lo = k₂ := min_eq_right hle; have hhi_e : hi = k₁ := max_eq_left hle
        exact ⟨(walk_support_getElem_congr w' (by omega) (by omega) hlo_e).symm ▸ hk2_fr,
               (walk_support_getElem_congr w' (by omega) (by omega) hhi_e).symm ▸ hk1_fr,
               (walk_support_getElem_congr w' (by omega) (by omega) hlo_e).symm ▸ (hrc_eq ▸ hk2Y),
               (walk_support_getElem_congr w' (by omega) (by omega) hhi_e).symm ▸ hk1Y⟩
    have hm_fr := (I.rc_frame_interval_cont W w' rc₁
      (fun hm1 hm2 h => hnbr_same_rc hp1.1 hp1.2 hm1 hm2 h rc₁ hrc1)
      (horder_in_rcY hp1.1 hp1.2 hrc1)
      hlo_hi_le.1 hlo_hi_le.2 hlo_hi_props.1 hlo_hi_props.2.1 hlo_hi_props.2.2.1 hlo_hi_props.2.2.2 m hm h1 h2).1
    exact (I.mem_diskExtVerts_iff W ℓ _).mpr (Or.inl ((W.mem_diskVerts_iff ℓ _).mpr ⟨ℓ, le_rfl, hm_fr⟩))
  have hall_union : ∀ m (hm : m ≤ w'.length), min a₁ a₂ ≤ m → m ≤ max b₁ b₂ → w'.support[m]'(by omega) ∈ I.diskExtVerts W ℓ := by
    intro m hm h1 h2
    by_cases hm1 : a₁ ≤ m ∧ m ≤ b₁
    · exact h1_in m hm hm1.1 hm1.2
    · by_cases hm2 : a₂ ≤ m ∧ m ≤ b₂
      · exact h2_in m hm hm2.1 hm2.2
      · exact hbetween_in m hm (by omega) (by omega)
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases h2_L with ha20 | ⟨ha20, hnot⟩
      · omega
      · exact hnot (hall_union (a₂ - 1) (by omega) (by omega) (by omega))
    · rcases h1_L with ha10 | ⟨ha10, hnot⟩
      · omega
      · exact hnot (hall_union (a₁ - 1) (by omega) (by omega) (by omega))
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases h1_R with hb1L | ⟨hb1L, hnot⟩
      · omega
      · exact hnot (hall_union (b₁ + 1) (by omega) (by omega) (by omega))
    · rcases h2_R with hb2L | ⟨hb2L, hnot⟩
      · omega
      · exact hnot (hall_union (b₂ + 1) (by omega) (by omega) (by omega))

/-- Given a single witness `M` that is `(ℓ, d₁)`-terminal-free, `(ℓ, d₁, α)`-vacant, has at most `β`
crossings per quadrant, and is `(ℓ, d₁, d₂, d₃)`-regret-free, constructs an `(ℓ, 4 * β)`-untangled
witness `M_new` preserving `phi` and agreeing with `M` outside `I.extRegion (W.frameBandVerts ℓ d₁)`. -/
public theorem build_untangled_witness_of_good (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d₁ d₂ d₃ α β : ℕ}
    (hℓd₁ : ℓ + d₁ < q) (hd₃d₂ : d₃ < d₂) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    (hβ : β < d₃)
    {H : RootedGraph} (M : RootedTopoMinor H I.G)
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (hfc : I.WitnessHasFewCrossings W ℓ d₁ d₂ β M)
    (hrf : I.IsWitnessRegretFree W ℓ d₁ d₂ d₃ M) :
    ∃ M_new : RootedTopoMinor H I.G,
      I.IsWitnessUntangled W ℓ (4 * β) M_new ∧
      M_new.phi = M.phi ∧
      (∀ x ∈ M_new.realization.verts,
        x ∉ I.extRegion (W.frameBandVerts ℓ d₁) → x ∈ M.realization.verts) ∧
      (∀ u w, M_new.realization.adj.Adj u w →
        ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d₁) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d₁)) →
        M.realization.adj.Adj u w) := by
  classical
  set M' := I.repWitness M
  obtain ⟨RC, LsF, wOutF, M_new, hRC_len, hRC_pw, hLsF_mem, hphi_eq, hvarphi_eq,
      hOutV, hOutE, hOutO, htf_new_d1, hMnew_ext_v, hMnew_ext_e⟩ :=
    I.build_untangled_witness_core W hℓd₁ hd₃d₂ hd₂d₁ hd₁α hβ M htf hvac hfc hrf
  have hRC_disj_mem : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      ((rc₁.row, rc₁.col) ≠ (rc₂.row, rc₂.col) ∨ rc₁.e ≠ rc₂.e) →
      (∀ x ∈ rc₁.Y.support, x ∉ rc₂.Y.support) ∧ (rc₁.row, rc₁.col) ≠ (rc₂.row, rc₂.col) := by
    intro rc₁ rc₂ h1 h2 hne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
    have hij : (⟨i, hi⟩ : Fin RC.length) ≠ ⟨j, hj⟩ := by
      intro h; have hij_eq : i = j := congrArg Fin.val h; subst hij_eq
      rcases hne with h | h <;> exact h rfl
    have h := hRC_pw ⟨i, hi⟩ ⟨j, hj⟩ hij
    exact ⟨h.1, h.2.1⟩
  have hRC_eq_of_noose : ∀ {rc₁ rc₂}, rc₁ ∈ RC → rc₂ ∈ RC →
      (rc₁.row, rc₁.col) = (rc₂.row, rc₂.col) → rc₁ = rc₂ := by
    intro rc₁ rc₂ h1 h2 heq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h2
    by_contra hne
    have hij : (⟨i, hi⟩ : Fin RC.length) ≠ ⟨j, hj⟩ := fun h => hne (by have := congrArg Fin.val h; subst this; rfl)
    exact (hRC_pw ⟨i, hi⟩ ⟨j, hj⟩ hij).2.1 heq
  have htf_new_3 : I.IsWitnessTermFree W ℓ 3 M_new := I.isWitnessTermFree_of_le W (by omega) htf_new_d1
  set M_new' := I.repWitness M_new
  have huniq_rc_d3 : ∀ {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v) {x : ℕ},
      x ∈ (M_new'.varphi u v huv hadj).support → x ∈ W.frameBandVerts ℓ d₃ →
      ∃ rc ∈ LsF u v huv hadj, x ∈ rc.Y.support ∧
        ∀ rc' ∈ RC, x ∈ rc'.Y.support → rc' = rc := by
    intro u v huv hadj x hx hxd3
    have hx_out : x ∈ (wOutF u v huv hadj).support := by
      have h1 : x ∈ (M_new.varphi u v huv hadj).support := (I.repWalk_props _).1 x hx
      rw [(hvarphi_eq u v huv hadj).1] at h1
      exact SimpleGraph.Walk.support_bypass_subset_support _ h1
    rcases hOutV u v huv hadj x hx_out with ⟨rc, hrc, hxYG⟩ | hnotd3
    · have hxY : x ∈ rc.Y.support := by
        rcases rc.hYG_v x hxYG with hxY | ⟨F, _, hxI, _⟩
        · exact hxY
        · exact absurd (I.D.G0_verts_eq.symm ▸ W.verts_sub (W.frameBandVerts_sub_verts ℓ d₃ hxd3)) (Finset.mem_sdiff.mp hxI).2
      refine ⟨rc, hrc, hxY, fun rc' hrc' hxY' => ?_⟩
      by_contra hne
      have hrc_RC := ((hLsF_mem u v huv hadj rc).mp hrc).1
      have hnoose_ne : (rc'.row, rc'.col) ≠ (rc.row, rc.col) := fun h => hne (hRC_eq_of_noose hrc' hrc_RC h)
      exact (hRC_disj_mem hrc' hrc_RC (Or.inl hnoose_ne)).1 x hxY' hxY
    · exact absurd hxd3 hnotd3
  have hfr_in_cell : ∀ {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v) {x : ℕ},
      x ∈ (M_new'.varphi u v huv hadj).support → x ∈ W.frameVerts ℓ →
      ∃ rc ∈ LsF u v huv hadj, x ∈ rc.Y.support ∧ x ∈ W.cell rc.row rc.col := by
    intro u v huv hadj x hx hxfr
    have hxd3 : x ∈ W.frameBandVerts ℓ d₃ := (W.mem_frameBandVerts_iff ℓ d₃ x).mpr ⟨ℓ, by omega, by omega, hxfr⟩
    obtain ⟨rc, hrc, hxY, _⟩ := huniq_rc_d3 huv hadj hx hxd3
    obtain ⟨p₁, p₂, _, _, hiff, hcell⟩ := rc.hY_fr_cont
    obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hxY
    have hm' : m ≤ rc.Y.length := by rw [SimpleGraph.Walk.length_support] at hm; omega
    have hpm := (hiff m hm').mp (hmeq ▸ hxfr)
    exact ⟨rc, hrc, hxY, hmeq ▸ hcell m hm' hpm.1 hpm.2⟩
  have hcond2 : (I.usedFrameNooses W ℓ M_new').card ≤ 4 * β := by
    have hsub : I.usedFrameNooses W ℓ M_new' ⊆ (RC.map fun rc => (rc.row, rc.col)).toFinset := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hfr_p, u, v, huv, hadj, x, hxM, hxp⟩
      have hxfr : x ∈ W.frameVerts ℓ := (W.mem_frameVerts_iff ℓ x).mpr ⟨p.1, p.2, hfr_p, hxp⟩
      obtain ⟨rc, hrc, _, hxrc⟩ := hfr_in_cell huv hadj hxM hxfr
      have hpeq : p = (rc.row, rc.col) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hxp hxrc
      rw [hpeq, List.mem_toFinset]
      exact List.mem_map.mpr ⟨rc, ((hLsF_mem u v huv hadj rc).mp hrc).1, rfl⟩
    calc (I.usedFrameNooses W ℓ M_new').card
        ≤ (RC.map fun rc => (rc.row, rc.col)).toFinset.card := Finset.card_le_card hsub
      _ ≤ (RC.map fun rc => (rc.row, rc.col)).length := List.toFinset_card_le _
      _ = RC.length := List.length_map _
      _ ≤ 4 * β := hRC_len
  have hcond3 : ∀ i j : Fin (2 * q), Workspace.inFrame q ℓ i j → I.IsUsedNoose W M_new' i j →
      Workspace.frameSide q ℓ i j = .left ∨ Workspace.frameSide q ℓ i j = .right := by
    intro i j hfr ⟨u, v, huv, hadj, x, hxM, hxij⟩
    have hxfr : x ∈ W.frameVerts ℓ := (W.mem_frameVerts_iff ℓ x).mpr ⟨i, j, hfr, hxij⟩
    obtain ⟨rc, _, _, hxrc⟩ := hfr_in_cell huv hadj hxM hxfr
    have heq : (i, j) = (rc.row, rc.col) := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj _ _ _ _ hne) hxij hxrc
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact rc.hnoose_side
  have hnbr_same_rc := fun {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
      {m₁ m₂ : ℕ} (hm1 : m₁ ≤ (M_new'.varphi u v huv hadj).length) (hm2 : m₂ ≤ (M_new'.varphi u v huv hadj).length)
      (hadj_idx : m₂ = m₁ + 1 ∨ m₁ = m₂ + 1) (rc : _) (hrc : rc ∈ LsF u v huv hadj) =>
    I.untangled_nbr_same_rc W hℓd₁ (by omega) (by omega) (by omega) htf_new_d1 RC
      hRC_disj_mem hRC_eq_of_noose huv hadj (LsF u v huv hadj) (wOutF u v huv hadj)
      (hLsF_mem u v huv hadj) (hvarphi_eq u v huv hadj).2 (hOutE u v huv hadj)
      (huniq_rc_d3 huv hadj) hm1 hm2 hadj_idx rc hrc
  have horder_in_rcY := fun {u v : ℕ} (huv : u < v) (hadj : H.graph.adj.Adj u v)
      {rc : _} (hrc : rc ∈ LsF u v huv hadj)
      {i j : ℕ} (hi : i ≤ (M_new'.varphi u v huv hadj).length) (hj : j ≤ (M_new'.varphi u v huv hadj).length) =>
    I.untangled_order_in_rcY W huv hadj (wOutF u v huv hadj) (hvarphi_eq u v huv hadj).1 rc
      (hOutO u v huv hadj rc hrc) hi hj
  have hcond4 : ∀ (u v : ℕ) (huv : u < v) (hadj : H.graph.adj.Adj u v)
      (k : ℕ) (hk : k ≤ (M_new'.varphi u v huv hadj).length),
      (M_new'.varphi u v huv hadj).support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts ℓ →
      ∃ a b : ℕ, a ≤ k ∧ k ≤ b ∧
        (I.IsDiskSeg W ℓ M_new' (u, v) a b ∨ I.IsDanglingDiskSeg W ℓ M_new' (u, v) a b) :=
    fun u v huv hadj k hk hk_fr =>
      I.untangled_cond4 W hℓd₁ hd₁α (by omega) htf htf_new_3 RC hRC_disj_mem hRC_eq_of_noose
        huv hadj (LsF u v huv hadj) (hLsF_mem u v huv hadj) (hfr_in_cell huv hadj)
        (fun hm1 hm2 h => hnbr_same_rc huv hadj hm1 hm2 h) (fun hrc => horder_in_rcY huv hadj hrc)
        k hk hk_fr
  have hcond5 : ∀ (i j : Fin (2 * q)), Workspace.inFrame q ℓ i j →
      ∀ (e₁ e₂ : ℕ × ℕ) (a₁ b₁ a₂ b₂ : ℕ),
        (I.IsDiskSeg W ℓ M_new' e₁ a₁ b₁ ∨ I.IsDanglingDiskSeg W ℓ M_new' e₁ a₁ b₁) →
        (I.IsDiskSeg W ℓ M_new' e₂ a₂ b₂ ∨ I.IsDanglingDiskSeg W ℓ M_new' e₂ a₂ b₂) →
        (∃ (hp₁ : e₁.1 < e₁.2 ∧ H.graph.adj.Adj e₁.1 e₁.2) (k₁ : ℕ)
           (hk₁ : k₁ ≤ (M_new'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).length),
          a₁ ≤ k₁ ∧ k₁ ≤ b₁ ∧
          (M_new'.varphi e₁.1 e₁.2 hp₁.1 hp₁.2).support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j) →
        (∃ (hp₂ : e₂.1 < e₂.2 ∧ H.graph.adj.Adj e₂.1 e₂.2) (k₂ : ℕ)
           (hk₂ : k₂ ≤ (M_new'.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).length),
          a₂ ≤ k₂ ∧ k₂ ≤ b₂ ∧
          (M_new'.varphi e₂.1 e₂.2 hp₂.1 hp₂.2).support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell i j) →
        e₁ = e₂ ∧ a₁ = a₂ ∧ b₁ = b₂ :=
    fun i j hij_fr e₁ e₂ a₁ b₁ a₂ b₂ hseg1 hseg2 hhit1 hhit2 =>
      I.untangled_cond5 W RC LsF hRC_eq_of_noose hLsF_mem hfr_in_cell
        (fun {_ _} huv hadj {_ _} hm1 hm2 h => hnbr_same_rc huv hadj hm1 hm2 h)
        (fun {_ _} huv hadj {_} hrc {_ _} hi hj => horder_in_rcY huv hadj hrc hi hj)
        i j hij_fr e₁ e₂ a₁ b₁ a₂ b₂ hseg1 hseg2 hhit1 hhit2
  exact ⟨M_new, ⟨htf_new_3, hcond2, hcond3, hcond4, hcond5⟩, hphi_eq, hMnew_ext_v, hMnew_ext_e⟩

/-- **Lemma 11.6** (`[FLPSZ, Lemma 11.6]`, folio-solution version):
Given an `(ℓ, d)`-terminal-free folio solution `S` with `ℓ + d < q`, `d < ℓ`,
`49 * r + 103 < d`, and `h (2 * (I.δ_star + I.t)) < r` (under `Proposition92Statement h`),
there exists an `(ℓ, 48 * (r + 2))`-untangled folio solution `S'` preserving `phi` and
agreeing with `S` on all vertices and edges outside `I.extRegion (W.frameBandVerts ℓ d)`. -/
public theorem lemma_11_6 (I : FlpszInstance) {q : ℕ}
    (W : Workspace I.D.plane (2 * q)) {ℓ d r : ℕ}
    {h : ℕ → ℕ}
    (hProp92 : Proposition92Statement h)
    (hℓd : ℓ + d < q) (hdℓ : d < ℓ)
    (hr : h (2 * (I.δ_star + I.t)) < r)
    (hd : 49 * r + 103 < d)
    (S : FolioSolution I) (htf : I.IsTermFree W ℓ d S) :
    ∃ S' : FolioSolution I,
      I.IsUntangled W ℓ (48 * (r + 2)) S' ∧
      (∀ H (hH : InDeltaFolio I.δ_star I.G H),
        (S' H hH).phi = (S H hH).phi ∧
        (∀ x ∈ (S' H hH).realization.verts,
          x ∉ I.extRegion (W.frameBandVerts ℓ d) → x ∈ (S H hH).realization.verts) ∧
        (∀ u w, (S' H hH).realization.adj.Adj u w →
          ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d)) →
          (S H hH).realization.adj.Adj u w)) := by
  classical
  let β := 12 * (r + 2)
  let d₃ := β + 1
  let d₂ := 2 * β + 3
  let d₁ := 4 * β + 5
  let α := r + 2
  obtain ⟨S_good, htf1, hvac1, hfc1, hrf1, hext1⟩ :=
    I.lemma_11_4 W (d := d) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (α := α) (β := β)
      hProp92 hℓd (by omega) (by omega) (by omega) hdℓ (by omega) (by omega) (by omega) (by omega) (by omega) S htf
  have hext_sub : I.extRegion (W.frameBandVerts ℓ d₁) ⊆ I.extRegion (W.frameBandVerts ℓ d) := by
    have hband_sub : W.frameBandVerts ℓ d₁ ⊆ W.frameBandVerts ℓ d := fun v hv => by
      rcases (W.mem_frameBandVerts_iff ℓ d₁ v).mp hv with ⟨t, h1, h2, hfr⟩
      exact (W.mem_frameBandVerts_iff ℓ d v).mpr ⟨t, by omega, by omega, hfr⟩
    intro v hv
    rcases (I.mem_extRegion_iff (W.frameBandVerts ℓ d₁) v).mp hv with hvU | ⟨F, hF, ⟨z, hz⟩, hvF⟩
    · exact (I.mem_extRegion_iff (W.frameBandVerts ℓ d) v).mpr (Or.inl (hband_sub hvU))
    · rcases Finset.mem_inter.mp hz with ⟨hzF, hzU⟩
      exact (I.mem_extRegion_iff (W.frameBandVerts ℓ d) v).mpr
        (Or.inr ⟨F, hF, ⟨z, Finset.mem_inter.mpr ⟨hzF, hband_sub hzU⟩⟩, hvF⟩)
  have hbuild : ∀ H (hH : InDeltaFolio I.δ_star I.G H),
      ∃ M_new : RootedTopoMinor H I.G,
        I.IsWitnessUntangled W ℓ (48 * (r + 2)) M_new ∧
        M_new.phi = (S H hH).phi ∧
        (∀ x ∈ M_new.realization.verts,
          x ∉ I.extRegion (W.frameBandVerts ℓ d) → x ∈ (S H hH).realization.verts) ∧
        (∀ u w, M_new.realization.adj.Adj u w →
          ¬ (u ∈ I.extRegion (W.frameBandVerts ℓ d) ∧ w ∈ I.extRegion (W.frameBandVerts ℓ d)) →
          (S H hH).realization.adj.Adj u w) := by
    intro H hH
    obtain ⟨M_new, hunt, hphi2, hv2, he2⟩ :=
      I.build_untangled_witness_of_good W (ℓ := ℓ) (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (α := α) (β := β)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        (S_good H hH) (htf1 H hH) (hvac1 H hH) (hfc1 H hH) (hrf1 H hH)
    obtain ⟨hphi1, hv1, he1⟩ := hext1 H hH
    refine ⟨M_new, by simpa only [show 4 * β = 48 * (r + 2) by omega] using hunt, hphi2.trans hphi1,
      fun x hx hxnot => hv1 x (hv2 x hx (fun h => hxnot (hext_sub h))) hxnot,
      fun u w huw hnot => he1 u w (he2 u w huw (fun ⟨h1, h2⟩ => hnot ⟨hext_sub h1, hext_sub h2⟩)) hnot⟩
  choose S' hS'_unt hS'_phi hS'_v hS'_e using hbuild
  exact ⟨S', hS'_unt, fun H hH => ⟨hS'_phi H hH, hS'_v H hH, hS'_e H hH⟩⟩

end FlpszInstance

end MinorDecomp
