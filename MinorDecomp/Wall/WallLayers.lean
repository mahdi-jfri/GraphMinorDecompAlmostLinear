module

public import MinorDecomp.Grid.WallFlat
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Concentric wall layers, row paths, and proper subwall restriction

This file builds the elementary-wall geometry needed for Section 13 (`lem:wall-state`) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026):

* **Concentric rectangular layers** (`elemWallLayerCoords`, `elemWallLayerVerts`): for odd `h ≥ 3`
  and `2 * ℓ + 2 < h`, the `ℓ`-th concentric simple cycle of the elementary `h × h`-wall running
  along rows `ℓ`, `h - 1 - ℓ` and wall columns `ℓ`, `h - 1 - ℓ` (with `ℓ = 0` tracing the entire
  outer boundary `elemWallOuterBoundary h h`).
* **Lifting elementary cycles and paths into walls** (`Subdivision.orientEdgePath`,
  `Subdivision.liftElemPath`, `Subdivision.liftElemCycle`, `Wall.layerCycle`,
  `Wall.layerCycleInCompass`, `Wall.rowSubpath`): lifts vertex-disjoint cycles and horizontal row
  subpaths of `elemWallAdj h r` into valid `Cycle`s and `Path`s of `G` and `W.compassGraph`.
* **Structural properties**:
  - `Wall.layerCycle_disjoint`: distinct layers `ℓ₁ ≠ ℓ₂` are vertex-disjoint.
  - `Wall.rowSubpath_inter_layerCycle`: for `ℓ < r < h - 1 - ℓ`, a leftward horizontal subpath of
    row `r` staying left of column `h - 1 - ℓ` intersects `Wall.layerCycle W ℓ` in the exact single
    subdivided horizontal edge between `(r, 2 * ℓ + 1)` and `(r, 2 * ℓ)`.
  - `Wall.four_disjoint_paths_to_corners`: for any four distinct branch vertices on top row `ℓ`
    (`1 ≤ ℓ`, `2 * ℓ + 2 < h`) ordered from left to right, there are four pairwise vertex-disjoint
    paths in `W.compassGraph` from those four vertices to the four corners `W.cornerList`.
  - `Wall.properSubwallAt`: restricting a `H × H` wall to a `Q × Q` proper subwall (`3 ≤ Q ≤ H`,
    `Q` odd).
-/

namespace MinorDecomp

/-! ## Elementary wall coordinate helpers -/

@[expose] public section

/-- Coordinate list of the `ℓ`-th concentric rectangular layer in the elementary `h × h`-wall
(`h` odd, `2 * ℓ + 2 < h`), oriented clockwise:
1. top row `t = ℓ`, rightward from `2 * ℓ + p` to `2 * cR + p` (`p = ℓ % 2`, `cR = h - 1 - ℓ`),
2. right wall column `cR`, downward through rows `t + 1 .. b - 1`,
3. bottom row `b = h - 1 - ℓ`, leftward from `2 * cR + (1 - p)` to `2 * ℓ + (1 - p)`,
4. left wall column `ℓ`, upward through rows `b - 1 .. t + 1`. -/
def elemWallLayerCoords (h ℓ : ℕ) : List (ℕ × ℕ) :=
  let t := ℓ
  let b := h - 1 - ℓ
  let p := ℓ % 2
  let q := 1 - p
  let top : List (ℕ × ℕ) :=
    (List.range (2 * b - 2 * t + 1)).map fun k => (t, 2 * t + p + k)
  let right : List (ℕ × ℕ) :=
    (List.range (b - t - 1)).flatMap fun k =>
      let i := t + 1 + k
      if i % 2 = p then [(i, 2 * b + q), (i, 2 * b + p)]
      else [(i, 2 * b + p), (i, 2 * b + q)]
  let bottom : List (ℕ × ℕ) :=
    (List.range (2 * b - 2 * t + 1)).map fun k => (b, 2 * b + q - k)
  let left : List (ℕ × ℕ) :=
    (List.range (b - t - 1)).flatMap fun k =>
      let i := b - 1 - k
      if i % 2 = p then [(i, 2 * t + p), (i, 2 * t + q)]
      else [(i, 2 * t + q), (i, 2 * t + p)]
  top ++ right ++ bottom ++ left

/-- Grid vertex indices of the `ℓ`-th concentric layer in the elementary `h × h`-wall. -/
def elemWallLayerVerts (h ℓ : ℕ) : List ℕ :=
  (elemWallLayerCoords h ℓ).map fun c => gridVertex (2 * h) c.1 c.2

end

/-! ## Properties of `elemWallLayerCoords` and `elemWallLayerVerts` -/

private lemma elemWallLayerCoords_not_corner {h ℓ i j : ℕ} (hodd : Odd h) (hl : 2 * ℓ + 2 < h)
    (hmem : (i, j) ∈ elemWallLayerCoords h ℓ) :
    i < h ∧ j < 2 * h ∧ isElemWallCorner h h i j = false ∧
    ℓ ≤ i ∧ i ≤ h - 1 - ℓ ∧ 2 * ℓ ≤ j ∧ j ≤ 2 * (h - 1 - ℓ) + 1 ∧
    (i = ℓ ∨ i = h - 1 - ℓ ∨ j = 2 * ℓ ∨ j = 2 * ℓ + 1 ∨
      j = 2 * (h - 1 - ℓ) ∨ j = 2 * (h - 1 - ℓ) + 1) := by
  have hmod : h % 2 = 1 := by rcases hodd with ⟨m, rfl⟩; omega
  unfold elemWallLayerCoords at hmem
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hmem
  rcases hmem with (((⟨k, hk, hpair⟩ | ⟨k, hk, hpair⟩) | ⟨k, hk, hpair⟩) | ⟨k, hk, hpair⟩)
  · cases hpair
    refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, Or.inl rfl⟩
    rw [isElemWallCorner_eq_false_iff, if_neg (by omega)]
    exact ⟨fun ⟨h0, hj⟩ => by omega, fun ⟨hl', _⟩ => by omega⟩
  · split_ifs at hpair with hp <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with h1 | h1 <;> cases h1
      · refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, ?_⟩
        · rw [isElemWallCorner_eq_false_iff, if_neg (by omega)]
          exact ⟨fun ⟨h0, _⟩ => by omega, fun ⟨hl', _⟩ => by omega⟩
        · omega
      · refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, ?_⟩
        · rw [isElemWallCorner_eq_false_iff, if_neg (by omega)]
          exact ⟨fun ⟨h0, _⟩ => by omega, fun ⟨hl', _⟩ => by omega⟩
        · omega
  · cases hpair
    refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, Or.inr (Or.inl rfl)⟩
    rw [isElemWallCorner_eq_false_iff, if_neg (by omega)]
    exact ⟨fun ⟨h0, _⟩ => by omega, fun ⟨hl', hj⟩ => by omega⟩
  · split_ifs at hpair with hp <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
      rcases hpair with h1 | h1 <;> cases h1
      · refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, ?_⟩
        · rw [isElemWallCorner_eq_false_iff, if_neg (by omega)]
          exact ⟨fun ⟨h0, _⟩ => by omega, fun ⟨hl', _⟩ => by omega⟩
        · omega
      · refine ⟨by omega, by omega, ?_, by omega, by omega, by omega, by omega, ?_⟩
        · rw [isElemWallCorner_eq_false_iff, if_neg (by omega)]
          exact ⟨fun ⟨h0, _⟩ => by omega, fun ⟨hl', _⟩ => by omega⟩
        · omega

public section

lemma elemWallLayerVerts_mem_verts {h ℓ v : ℕ} (hodd : Odd h) (hl : 2 * ℓ + 2 < h)
    (hv : v ∈ elemWallLayerVerts h ℓ) : v ∈ elemWallVerts h h := by
  simp only [elemWallLayerVerts, List.mem_map] at hv
  rcases hv with ⟨⟨i, j⟩, hmem, rfl⟩
  obtain ⟨hi, hj, hc, _⟩ := elemWallLayerCoords_not_corner hodd hl hmem
  exact gridVertex_mem_elemWallVerts hi hj hc

lemma elemWallLayerCoords_nodup {h ℓ : ℕ} (hl : 2 * ℓ + 2 < h) :
    (elemWallLayerCoords h ℓ).Nodup := by
  unfold elemWallLayerCoords
  dsimp only
  set t := ℓ
  set b := h - 1 - ℓ
  set p := ℓ % 2
  set q := 1 - p
  have htb : t + 2 ≤ b := by omega
  have htop : ((List.range (2 * b - 2 * t + 1)).map fun k => (t, 2 * t + p + k)).Nodup :=
    List.nodup_range.map fun a b' hab => by injection hab with _ h2; omega
  have hright : ((List.range (b - t - 1)).flatMap fun k =>
      let i := t + 1 + k
      if i % 2 = p then [(i, 2 * b + q), (i, 2 * b + p)]
      else [(i, 2 * b + p), (i, 2 * b + q)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · dsimp only; split_ifs <;> simp [List.nodup_cons]; all_goals omega
    · refine List.Pairwise.imp_of_mem (fun {k₁ k₂} _ _ hne x hx₁ hx₂ => ?_) List.nodup_range
      dsimp only at hx₁ hx₂
      split_ifs at hx₁ <;> split_ifs at hx₂ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂ <;>
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> injection h with h1 _ <;> omega
  have hbot : ((List.range (2 * b - 2 * t + 1)).map fun k => (b, 2 * b + q - k)).Nodup :=
    List.nodup_range.map_on fun a ha b' hb' hab => by
      simp only [List.mem_range] at ha hb'
      injection hab with _ h2; omega
  have hleft : ((List.range (b - t - 1)).flatMap fun k =>
      let i := b - 1 - k
      if i % 2 = p then [(i, 2 * t + p), (i, 2 * t + q)]
      else [(i, 2 * t + q), (i, 2 * t + p)]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · dsimp only; split_ifs <;> simp [List.nodup_cons]; all_goals omega
    · refine List.Pairwise.imp_of_mem (fun {k₁ k₂} hk₁ hk₂ hne x hx₁ hx₂ => ?_) List.nodup_range
      simp only [List.mem_range] at hk₁ hk₂
      dsimp only at hx₁ hx₂
      split_ifs at hx₁ <;> split_ifs at hx₂ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂ <;>
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> injection h with h1 _ <;> omega
  have hmem_top : ∀ x ∈ (List.range (2 * b - 2 * t + 1)).map (fun k => (t, 2 * t + p + k)), x.1 = t := by
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  have hmem_right : ∀ x ∈ (List.range (b - t - 1)).flatMap (fun k =>
      let i := t + 1 + k
      if i % 2 = p then [(i, 2 * b + q), (i, 2 * b + p)]
      else [(i, 2 * b + p), (i, 2 * b + q)]), t < x.1 ∧ x.1 < b ∧ 2 * b ≤ x.2 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨k, hk, hx⟩
    split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
  have hmem_bot : ∀ x ∈ (List.range (2 * b - 2 * t + 1)).map (fun k => (b, 2 * b + q - k)), x.1 = b := by
    intro x hx; simp only [List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  have hmem_left : ∀ x ∈ (List.range (b - t - 1)).flatMap (fun k =>
      let i := b - 1 - k
      if i % 2 = p then [(i, 2 * t + p), (i, 2 * t + q)]
      else [(i, 2 * t + q), (i, 2 * t + p)]), t < x.1 ∧ x.1 < b ∧ x.2 ≤ 2 * t + 1 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_range] at hx
    rcases hx with ⟨k, hk, hx⟩
    split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
      rcases hx with rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨htop, hright, fun x hx1 y hy1 heq => by
      subst heq; have := hmem_top x hx1; have := hmem_right x hy1; omega⟩,
    hbot, fun x hx1 y hy1 heq => by
      subst heq; have h2 := hmem_bot x hy1
      rcases List.mem_append.mp hx1 with h1 | h1
      · have := hmem_top x h1; omega
      · have := hmem_right x h1; omega⟩,
    hleft, fun x hx1 y hy1 heq => by
      subst heq; have h2 := hmem_left x hy1
      rcases List.mem_append.mp hx1 with h1 | h1
      · rcases List.mem_append.mp h1 with h1a | h1b
        · have := hmem_top x h1a; omega
        · have := hmem_right x h1b; omega
      · have := hmem_bot x h1; omega⟩

lemma elemWallLayerVerts_nodup {h ℓ : ℕ} (hodd : Odd h) (hl : 2 * ℓ + 2 < h) :
    (elemWallLayerVerts h ℓ).Nodup := by
  unfold elemWallLayerVerts
  exact (elemWallLayerCoords_nodup hl).map_on fun a ha b hb hab => by
    have ha' := elemWallLayerCoords_not_corner hodd hl ha
    have hb' := elemWallLayerCoords_not_corner hodd hl hb
    obtain ⟨h1, h2⟩ := gridVertex_inj ha'.2.1 hb'.2.1 hab
    exact Prod.ext h1 h2

lemma elemWallLayerVerts_disjoint {h ℓ₁ ℓ₂ : ℕ} (hodd : Odd h)
    (hl₁ : 2 * ℓ₁ + 2 < h) (hl₂ : 2 * ℓ₂ + 2 < h) (hne : ℓ₁ ≠ ℓ₂) :
    ∀ v ∈ elemWallLayerVerts h ℓ₁, v ∉ elemWallLayerVerts h ℓ₂ := by
  intro v hv₁ hv₂
  simp only [elemWallLayerVerts, List.mem_map] at hv₁ hv₂
  rcases hv₁ with ⟨⟨i₁, j₁⟩, h1, rfl⟩
  rcases hv₂ with ⟨⟨i₂, j₂⟩, h2, heq⟩
  have hc1 := elemWallLayerCoords_not_corner hodd hl₁ h1
  have hc2 := elemWallLayerCoords_not_corner hodd hl₂ h2
  obtain ⟨rfl, rfl⟩ := gridVertex_inj hc2.2.1 hc1.2.1 heq
  omega

lemma elemWallLayerCoords_length {h ℓ : ℕ} (hl : 2 * ℓ + 2 < h) :
    (elemWallLayerCoords h ℓ).length = 8 * (h - 1 - 2 * ℓ) - 2 := by
  unfold elemWallLayerCoords
  simp only [List.length_append, List.length_map, List.length_flatMap, List.length_range]
  have hflat : ∀ (n : ℕ) (f : ℕ → List (ℕ × ℕ)), (∀ k < n, (f k).length = 2) →
      ((List.range n).map (fun k => (f k).length)).sum = 2 * n := by
    intro n f hf
    have hmap : (List.range n).map (fun k => (f k).length) = List.replicate n 2 := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hf i (by simpa using hi1)
    rw [hmap, List.sum_replicate, smul_eq_mul]; omega
  rw [hflat _ _ (fun k _ => by split_ifs <;> rfl),
      hflat _ _ (fun k _ => by split_ifs <;> rfl)]
  omega

private lemma flatMap_pair_getElem {α : Type*} (n : ℕ) (f : ℕ → α × α) (m : ℕ) (hm : m < 2 * n) :
    ((List.range n).flatMap (fun k => [(f k).1, (f k).2]))[m]'(by
      rw [List.length_flatMap]
      have : ((List.range n).map fun k => ([(f k).1, (f k).2] : List α).length) = List.replicate n 2 := by
        apply List.ext_getElem <;> simp
      rw [this, List.sum_replicate, smul_eq_mul]; omega) =
      if m % 2 = 0 then (f (m / 2)).1 else (f (m / 2)).2 := by
  induction n generalizing m with
  | zero => omega
  | succ n ih =>
    have hlen : ((List.range n).flatMap fun k => [(f k).1, (f k).2]).length = 2 * n := by
      rw [List.length_flatMap]
      have : ((List.range n).map fun k => ([(f k).1, (f k).2] : List α).length) = List.replicate n 2 := by
        apply List.ext_getElem <;> simp
      rw [this, List.sum_replicate, smul_eq_mul]; omega
    have hsplit : (List.range (n + 1)).flatMap (fun k => [(f k).1, (f k).2]) =
        (List.range n).flatMap (fun k => [(f k).1, (f k).2]) ++ [(f n).1, (f n).2] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [hsplit]
    by_cases hlt : m < 2 * n
    · rw [List.getElem_append_left (by omega)]
      exact ih m hlt
    · rw [List.getElem_append_right (by omega)]
      have hcases : m = 2 * n ∨ m = 2 * n + 1 := by omega
      rcases hcases with rfl | rfl
      · simp [hlen]
      · have h1 : 2 * n + 1 - 2 * n = 1 := by omega
        have h2 : (2 * n + 1) % 2 = 1 := by omega
        have h3 : (2 * n + 1) / 2 = n := by omega
        simp [hlen, h1, h2, h3]

private lemma elemWallLayerCoords_getElem {h ℓ : ℕ} (hl : 2 * ℓ + 2 < h)
    (r : ℕ) (hr : r < (elemWallLayerCoords h ℓ).length) :
    let t := ℓ; let b := h - 1 - ℓ; let p := ℓ % 2; let q := 1 - p
    let d := b - t; let L1 := 2 * d + 1; let L2 := 2 * (d - 1)
    (elemWallLayerCoords h ℓ)[r]'hr =
      if r < L1 then (t, 2 * t + p + r)
      else if r < L1 + L2 then
        let u := r - L1
        let i := t + 1 + u / 2
        if u % 2 = 0 then (i, if i % 2 = p then 2 * b + q else 2 * b + p)
        else (i, if i % 2 = p then 2 * b + p else 2 * b + q)
      else if r < 2 * L1 + L2 then (b, 2 * b + q - (r - L1 - L2))
      else
        let u := r - (2 * L1 + L2)
        let i := b - 1 - u / 2
        if u % 2 = 0 then (i, if i % 2 = p then 2 * t + p else 2 * t + q)
        else (i, if i % 2 = p then 2 * t + q else 2 * t + p) := by
  dsimp only
  set cs := elemWallLayerCoords h ℓ
  set t := ℓ; set b := h - 1 - ℓ; set p := ℓ % 2; set q := 1 - p
  set d := b - t; set L1 := 2 * d + 1; set L2 := 2 * (d - 1)
  have hd : 2 ≤ d := by omega
  have hcs_len : cs.length = 2 * L1 + 2 * L2 := by
    have hlen := elemWallLayerCoords_length hl
    dsimp only [cs, L1, L2, d, b, t] at hlen ⊢; omega
  let top : List (ℕ × ℕ) := (List.range (2 * b - 2 * t + 1)).map fun k => (t, 2 * t + p + k)
  let fR : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k =>
    let i := t + 1 + k
    if i % 2 = p then ((i, 2 * b + q), (i, 2 * b + p))
    else ((i, 2 * b + p), (i, 2 * b + q))
  let right : List (ℕ × ℕ) := (List.range (b - t - 1)).flatMap fun k => [(fR k).1, (fR k).2]
  let bot : List (ℕ × ℕ) := (List.range (2 * b - 2 * t + 1)).map fun k => (b, 2 * b + q - k)
  let fL : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k =>
    let i := b - 1 - k
    if i % 2 = p then ((i, 2 * t + p), (i, 2 * t + q))
    else ((i, 2 * t + q), (i, 2 * t + p))
  let left : List (ℕ × ℕ) := (List.range (b - t - 1)).flatMap fun k => [(fL k).1, (fL k).2]
  have hcs_eq : cs = top ++ right ++ bot ++ left := by
    simp only [cs, elemWallLayerCoords, top, right, bot, left, fR, fL]
    congr 1; congr 1; congr 1
    · apply List.flatMap_congr; intro k _; split_ifs <;> rfl
    · apply List.flatMap_congr; intro k _; split_ifs <;> rfl
  have hlen_top : top.length = L1 := by simp [top, L1, d]; omega
  have hlen_bot : bot.length = L1 := by simp [bot, L1, d]; omega
  have hlen_pair : ∀ (n : ℕ) (f : ℕ → (ℕ × ℕ) × (ℕ × ℕ)),
      ((List.range n).flatMap fun k => [(f k).1, (f k).2]).length = 2 * n := by
    intro n f
    rw [List.length_flatMap]
    have : ((List.range n).map fun k => ([(f k).1, (f k).2] : List (ℕ × ℕ)).length) = List.replicate n 2 := by
      apply List.ext_getElem <;> simp
    rw [this, List.sum_replicate, smul_eq_mul]; omega
  have hlen_right : right.length = L2 := by
    change ((List.range (b - t - 1)).flatMap fun k => [(fR k).1, (fR k).2]).length = L2
    rw [hlen_pair]
  have hlen_left : left.length = L2 := by
    change ((List.range (b - t - 1)).flatMap fun k => [(fL k).1, (fL k).2]).length = L2
    rw [hlen_pair]
  have hget_cs : cs[r]'hr = (top ++ right ++ bot ++ left)[r]'(hcs_eq ▸ hr) := by
    simp only [hcs_eq]
  rw [hget_cs]
  by_cases h1 : r < L1
  · rw [if_pos h1]
    rw [List.getElem_append_left (by rw [List.length_append, List.length_append, hlen_top, hlen_right, hlen_bot]; omega)]
    rw [List.getElem_append_left (by rw [List.length_append, hlen_top, hlen_right]; omega)]
    rw [List.getElem_append_left (by rw [hlen_top]; omega)]
    simp [top, t]
  · rw [if_neg h1]
    by_cases h2 : r < L1 + L2
    · rw [if_pos h2]
      rw [List.getElem_append_left (by rw [List.length_append, List.length_append, hlen_top, hlen_right, hlen_bot]; omega)]
      rw [List.getElem_append_left (by rw [List.length_append, hlen_top, hlen_right]; omega)]
      rw [List.getElem_append_right (by rw [hlen_top]; omega)]
      simp only [hlen_top]
      have hfp := flatMap_pair_getElem (b - t - 1) fR (r - L1) (by omega)
      rw [hfp]
      dsimp only [fR]
      split_ifs <;> rfl
    · rw [if_neg h2]
      by_cases h3 : r < 2 * L1 + L2
      · rw [if_pos h3]
        rw [List.getElem_append_left (by rw [List.length_append, List.length_append, hlen_top, hlen_right, hlen_bot]; omega)]
        rw [List.getElem_append_right (by rw [List.length_append, hlen_top, hlen_right]; omega)]
        simp only [List.length_append, hlen_top, hlen_right, bot, List.getElem_map, List.getElem_range]
        congr 1; omega
      · rw [if_neg h3]
        rw [List.getElem_append_right (by rw [List.length_append, List.length_append, hlen_top, hlen_right, hlen_bot]; omega)]
        have hsub_eq : r - (top ++ right ++ bot).length = r - (2 * L1 + L2) := by
          rw [List.length_append, List.length_append, hlen_top, hlen_right, hlen_bot]; omega
        simp only [hsub_eq]
        have hfp := flatMap_pair_getElem (b - t - 1) fL (r - (2 * L1 + L2)) (by omega)
        rw [hfp]
        dsimp only [fL]
        split_ifs <;> rfl

private lemma elemWallLayerCoords_step_bot_left {h ℓ m : ℕ}
    (hmod_h : h % 2 = 1) (hl : 2 * ℓ + 2 < h)
    (hm' : m < (elemWallLayerCoords h ℓ).length)
    (hge : (2 * (h - 1 - ℓ - ℓ) + 1) + 2 * (h - 1 - ℓ - ℓ - 1) ≤ m + 1)
    (hnot_wrap : m + 1 ≠ (elemWallLayerCoords h ℓ).length) :
    let a := (elemWallLayerCoords h ℓ)[m]'hm'
    let b := (elemWallLayerCoords h ℓ)[m + 1]'(by omega)
    (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
    (a.2 = b.2 ∧ ((a.1 + 1 = b.1 ∧ a.1 % 2 = a.2 % 2) ∨ (b.1 + 1 = a.1 ∧ b.1 % 2 = a.2 % 2))) := by
  dsimp only
  set cs := elemWallLayerCoords h ℓ
  set t := ℓ; set b := h - 1 - ℓ; set p := ℓ % 2; set q := 1 - p
  have hb_par : b % 2 = p := by omega
  set d := b - t
  have hd : 2 ≤ d := by omega
  set L1 := 2 * d + 1
  set L2 := 2 * (d - 1)
  have hcs_len : cs.length = 2 * L1 + 2 * L2 := by
    have hlen := elemWallLayerCoords_length hl
    dsimp only [cs, L1, L2, d, b, t] at hlen ⊢; omega
  have hcoord := fun r hr => elemWallLayerCoords_getElem hl r hr
  have hc_right : ∀ r (hr : r < cs.length), L1 ≤ r → r < L1 + L2 →
      cs[r]'hr =
        let u := r - L1; let i := t + 1 + u / 2
        if u % 2 = 0 then (i, if i % 2 = p then 2 * b + q else 2 * b + p)
        else (i, if i % 2 = p then 2 * b + p else 2 * b + q) := by
    intro r hr h1 h2; rw [hcoord r hr, if_neg (by omega), if_pos h2]
  have hc_bot : ∀ r (hr : r < cs.length), L1 + L2 ≤ r → r < 2 * L1 + L2 →
      cs[r]'hr = (b, 2 * b + q - (r - L1 - L2)) := by
    intro r hr h1 h2; rw [hcoord r hr, if_neg (by omega), if_neg (by omega), if_pos h2]
  have hc_left : ∀ r (hr : r < cs.length), 2 * L1 + L2 ≤ r →
      cs[r]'hr =
        let u := r - (2 * L1 + L2); let i := b - 1 - u / 2
        if u % 2 = 0 then (i, if i % 2 = p then 2 * t + p else 2 * t + q)
        else (i, if i % 2 = p then 2 * t + q else 2 * t + p) := by
    intro r hr h1; rw [hcoord r hr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  clear hcoord
  by_cases h2e : m + 1 = L1 + L2
  · have ha := hc_right m hm' (by omega) (by omega)
    have hb := hc_bot (m + 1) (by omega) (by omega) (by omega)
    clear hc_right hc_bot hc_left
    have hu : m - L1 = L2 - 1 := by omega
    have hu_odd : ¬ (L2 - 1) % 2 = 0 := by omega
    have hdiv : (L2 - 1) / 2 = d - 2 := by omega
    have hi_eq : t + 1 + (d - 2) = b - 1 := by omega
    have hsub0 : m + 1 - L1 - L2 = 0 := by omega
    simp only [hu, hu_odd, hdiv, hi_eq, show ¬ (b - 1) % 2 = p by omega, ↓reduceIte] at ha
    simp only [hsub0, Nat.sub_zero] at hb
    rw [ha, hb]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
  · by_cases h3 : m + 1 < 2 * L1 + L2
    · have ha := hc_bot m hm' (by omega) (by omega)
      have hb := hc_bot (m + 1) (by omega) (by omega) h3
      clear hc_right hc_bot hc_left
      rw [ha, hb]; exact Or.inl ⟨rfl, Or.inr (by omega)⟩
    · by_cases h3e : m + 1 = 2 * L1 + L2
      · have ha := hc_bot m hm' (by omega) (by omega)
        have hb := hc_left (m + 1) (by omega) (by omega)
        clear hc_right hc_bot hc_left
        have hm_sub : m - L1 - L2 = 2 * d := by omega
        have hsub0 : m + 1 - (2 * L1 + L2) = 0 := by omega
        simp only [hm_sub] at ha
        simp only [hsub0, Nat.zero_mod, Nat.zero_div, Nat.sub_zero,
          show ¬ (b - 1) % 2 = p by omega, ↓reduceIte] at hb
        rw [ha, hb]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      · have ha := hc_left m hm' (by omega)
        have hb := hc_left (m + 1) (by omega) (by omega)
        clear hc_right hc_bot hc_left
        set u := m - (2 * L1 + L2)
        have hu1 : m + 1 - (2 * L1 + L2) = u + 1 := by omega
        rw [hu1] at hb
        by_cases hu_ev : u % 2 = 0
        · have hu1_odd : ¬ (u + 1) % 2 = 0 := by omega
          have hdiv : (u + 1) / 2 = u / 2 := by omega
          simp only [hu_ev, hu1_odd, hdiv, ↓reduceIte] at ha hb
          by_cases hip : (b - 1 - u / 2) % 2 = p
          · simp only [hip, ↓reduceIte] at ha hb; rw [ha, hb]; exact Or.inl ⟨rfl, by omega⟩
          · simp only [hip, ↓reduceIte] at ha hb; rw [ha, hb]; exact Or.inl ⟨rfl, by omega⟩
        · have hu1_ev : (u + 1) % 2 = 0 := by omega
          have hdiv : (u + 1) / 2 = u / 2 + 1 := by omega
          simp only [hu_ev, hu1_ev, hdiv, ↓reduceIte] at ha hb
          have hi_lt : u / 2 + 1 < b - 1 := by omega
          by_cases hip : (b - 1 - u / 2) % 2 = p
          · have hip' : ¬ (b - 1 - (u / 2 + 1)) % 2 = p := by omega
            simp only [hip, hip', ↓reduceIte] at ha hb; rw [ha, hb]
            exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
          · have hip' : (b - 1 - (u / 2 + 1)) % 2 = p := by omega
            simp only [hip, hip', ↓reduceIte] at ha hb; rw [ha, hb]
            exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

/-- Consecutive vertices (cyclically) of `elemWallLayerVerts h ℓ` are adjacent in `elemWallAdj h h`. -/
lemma elemWallLayerVerts_adj {h ℓ : ℕ} (hodd : Odd h) (hl : 2 * ℓ + 2 < h)
    (m : ℕ) (hm : m < (elemWallLayerVerts h ℓ).length) :
    (elemWallAdj h h).Adj ((elemWallLayerVerts h ℓ)[m]'hm)
      ((elemWallLayerVerts h ℓ)[(m + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le m) hm))) := by
  have hmod_h : h % 2 = 1 := by rcases hodd with ⟨r, rfl⟩; omega
  set cs := elemWallLayerCoords h ℓ
  have hlen_v : (elemWallLayerVerts h ℓ).length = cs.length := List.length_map _
  have hm' : m < cs.length := hlen_v ▸ hm
  have hpos : 0 < cs.length := by omega
  have hm1' : (m + 1) % cs.length < cs.length := Nat.mod_lt _ hpos
  have hc1 := elemWallLayerCoords_not_corner hodd hl (List.getElem_mem hm')
  have hc2 := elemWallLayerCoords_not_corner hodd hl (List.getElem_mem hm1')
  have hget1 : (elemWallLayerVerts h ℓ)[m]'hm = gridVertex (2 * h) (cs[m]'hm').1 (cs[m]'hm').2 := by
    simp [elemWallLayerVerts, cs]
  have hget2 : (elemWallLayerVerts h ℓ)[(m + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le m) hm)) =
      gridVertex (2 * h) (cs[(m + 1) % cs.length]'hm1').1 (cs[(m + 1) % cs.length]'hm1').2 := by
    simp [elemWallLayerVerts, cs]
  rw [hget1, hget2]
  refine ⟨(cs[m]'hm').1, (cs[m]'hm').2,
    (cs[(m + 1) % cs.length]'hm1').1, (cs[(m + 1) % cs.length]'hm1').2,
    rfl, rfl, hc1.1, hc1.2.1, hc2.1, hc2.2.1, hc1.2.2.1, hc2.2.2.1, ?_⟩
  set t := ℓ; set b := h - 1 - ℓ; set p := ℓ % 2; set q := 1 - p
  have hb_par : b % 2 = p := by omega
  set d := b - t
  have hd : 2 ≤ d := by omega
  set L1 := 2 * d + 1
  set L2 := 2 * (d - 1)
  have hcs_len : cs.length = 2 * L1 + 2 * L2 := by
    have hlen := elemWallLayerCoords_length hl
    dsimp only [cs, L1, L2, d, b, t] at hlen ⊢; omega
  have hcoord := fun r hr => elemWallLayerCoords_getElem hl r hr
  -- Extract clean per-region evaluators to avoid large nested `if` terms.
  have hc_top : ∀ r (hr : r < cs.length), r < L1 → cs[r]'hr = (t, 2 * t + p + r) := by
    intro r hr h1; rw [hcoord r hr, if_pos h1]
  have hc_right : ∀ r (hr : r < cs.length), L1 ≤ r → r < L1 + L2 →
      cs[r]'hr =
        let u := r - L1; let i := t + 1 + u / 2
        if u % 2 = 0 then (i, if i % 2 = p then 2 * b + q else 2 * b + p)
        else (i, if i % 2 = p then 2 * b + p else 2 * b + q) := by
    intro r hr h1 h2; rw [hcoord r hr, if_neg (by omega), if_pos h2]
  have hc_bot : ∀ r (hr : r < cs.length), L1 + L2 ≤ r → r < 2 * L1 + L2 →
      cs[r]'hr = (b, 2 * b + q - (r - L1 - L2)) := by
    intro r hr h1 h2; rw [hcoord r hr, if_neg (by omega), if_neg (by omega), if_pos h2]
  have hc_left : ∀ r (hr : r < cs.length), 2 * L1 + L2 ≤ r →
      cs[r]'hr =
        let u := r - (2 * L1 + L2); let i := b - 1 - u / 2
        if u % 2 = 0 then (i, if i % 2 = p then 2 * t + p else 2 * t + q)
        else (i, if i % 2 = p then 2 * t + q else 2 * t + p) := by
    intro r hr h1; rw [hcoord r hr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  clear hcoord
  by_cases hwrap : m + 1 = cs.length
  · have hmod0 : (m + 1) % cs.length = 0 := by rw [hwrap, Nat.mod_self]
    have h1 := hc_left m hm' (by omega)
    have h2 : cs[(m + 1) % cs.length]'hm1' = (t, 2 * t + p) := by
      have h0 := hc_top 0 (by omega) (by omega)
      simp only [hmod0, h0, Nat.add_zero]
    have hu : m - (2 * L1 + L2) = L2 - 1 := by omega
    have hu_odd : ¬ (L2 - 1) % 2 = 0 := by omega
    have hu_div : (L2 - 1) / 2 = d - 2 := by omega
    have hi_eq : b - 1 - (d - 2) = t + 1 := by omega
    have hi_par : ¬ (t + 1) % 2 = p := by omega
    simp only [hu, hu_odd, hu_div, hi_eq, hi_par, ↓reduceIte] at h1
    rw [h1, h2]
    exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
  · have hmod_lt : (m + 1) % cs.length = m + 1 := Nat.mod_eq_of_lt (by omega)
    have hget_next : cs[(m + 1) % cs.length]'hm1' = cs[m + 1]'(by omega) := by simp only [hmod_lt]
    rw [hget_next]
    by_cases h1 : m + 1 < L1
    · rw [hc_top m hm' (by omega), hc_top (m + 1) (by omega) h1]
      exact Or.inl ⟨rfl, Or.inl (by omega)⟩
    · by_cases h1e : m + 1 = L1
      · have ha := hc_top m hm' (by omega)
        have hb := hc_right (m + 1) (by omega) (by omega) (by omega)
        have hsub0 : m + 1 - L1 = 0 := by omega
        simp only [hsub0, Nat.zero_mod, Nat.zero_div, Nat.add_zero, ↓reduceIte,
          show ¬ (t + 1) % 2 = p by omega] at hb
        rw [ha, hb]
        exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
      · by_cases h2 : m + 1 < L1 + L2
        · have ha := hc_right m hm' (by omega) (by omega)
          have hb := hc_right (m + 1) (by omega) (by omega) h2
          set u := m - L1
          have hu1 : m + 1 - L1 = u + 1 := by omega
          rw [hu1] at hb
          by_cases hu_ev : u % 2 = 0
          · have hu1_odd : ¬ (u + 1) % 2 = 0 := by omega
            have hdiv : (u + 1) / 2 = u / 2 := by omega
            simp only [hu_ev, hu1_odd, hdiv, ↓reduceIte] at ha hb
            by_cases hip : (t + 1 + u / 2) % 2 = p
            · simp only [hip, ↓reduceIte] at ha hb; rw [ha, hb]; exact Or.inl ⟨rfl, by omega⟩
            · simp only [hip, ↓reduceIte] at ha hb; rw [ha, hb]; exact Or.inl ⟨rfl, by omega⟩
          · have hu1_ev : (u + 1) % 2 = 0 := by omega
            have hdiv : (u + 1) / 2 = u / 2 + 1 := by omega
            simp only [hu_ev, hu1_ev, hdiv, ↓reduceIte] at ha hb
            by_cases hip : (t + 1 + u / 2) % 2 = p
            · have hip' : ¬ (t + 1 + (u / 2 + 1)) % 2 = p := by omega
              simp only [hip, hip', ↓reduceIte] at ha hb; rw [ha, hb]
              exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
            · have hip' : (t + 1 + (u / 2 + 1)) % 2 = p := by omega
              simp only [hip, hip', ↓reduceIte] at ha hb; rw [ha, hb]
              exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        · exact elemWallLayerCoords_step_bot_left hmod_h hl hm' (by omega) hwrap

/-- For `ℓ = 0` and odd `h ≥ 3`, `elemWallLayerVerts h 0` contains every vertex of
`elemWallOuterBoundary h h`. -/
lemma mem_elemWallLayerVerts_zero_of_outerBoundary {h v : ℕ} (hodd : Odd h) (hh : 3 ≤ h)
    (hv : v ∈ elemWallOuterBoundary h h) : v ∈ elemWallLayerVerts h 0 := by
  have hmod : h % 2 = 1 := by rcases hodd with ⟨r, rfl⟩; omega
  obtain ⟨i, j, rfl, hi, hj, hc, hside⟩ := (mem_elemWallOuterBoundary_iff (by omega) (by omega)).mp hv
  rw [isElemWallCorner_eq_false_iff, if_neg (by omega)] at hc
  simp only [elemWallLayerVerts, List.mem_map]
  refine ⟨(i, j), ?_, rfl⟩
  unfold elemWallLayerCoords
  simp only [Nat.sub_zero, Nat.zero_mod, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
    List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
  rcases hside with rfl | rfl | hj1 | hj2
  · left; left; left; exact ⟨j, by omega, by simp⟩
  · left; right; exact ⟨2 * (h - 1) + 1 - j, by omega, by congr 1; omega⟩
  · by_cases hi0 : i = 0
    · subst hi0; left; left; left; exact ⟨j, by omega, by simp⟩
    · by_cases hib : i = h - 1
      · subst hib; left; right; exact ⟨2 * (h - 1) + 1 - j, by omega, by congr 1; omega⟩
      · right
        refine ⟨h - 1 - 1 - i, by omega, ?_⟩
        have hieq : h - 1 - 1 - (h - 1 - 1 - i) = i := by omega
        simp only [hieq]
        split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
          (rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp)
  · by_cases hi0 : i = 0
    · subst hi0; left; left; left; exact ⟨j, by omega, by simp⟩
    · by_cases hib : i = h - 1
      · subst hib; left; right; exact ⟨2 * (h - 1) + 1 - j, by omega, by congr 1; omega⟩
      · left; left; right
        refine ⟨i - 1, by omega, ?_⟩
        have hieq : 1 + (i - 1) = i := by omega
        simp only [hieq]
        split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;>
          (rcases (show j = 2 * (h - 1) ∨ j = 2 * (h - 1) + 1 by omega) with rfl | rfl <;> simp)

end

/-! ## Lifting elementary paths and cycles through a `Subdivision` -/

@[expose] public section

/-- Reverse a path (reversing both `verts` and `edges`). -/
def Path.rev (P : Path) : Path :=
  ⟨P.verts.reverse, P.edges.reverse⟩

namespace Subdivision

/-- The edge-path `S.edgePath s(u, v)` oriented from `S.vertMap u` to `S.vertMap v`. -/
def orientEdgePath {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) (u v : ℕ) : Path :=
  let P := S.edgePath s(u, v)
  if P.first = S.vertMap u then P else P.rev

/-- Lift a vertex-list `vs` (a simple path in `H` on `VH`, `vs.length ≥ 1`) to a `Path` in `G`
by concatenating oriented `S.orientEdgePath` segments. -/
def liftElemPath {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) : List ℕ → Path
  | [] => ⟨[], []⟩
  | [u] => ⟨[S.vertMap u], []⟩
  | u :: v :: rest =>
    let P := S.orientEdgePath u v
    let Q := S.liftElemPath (v :: rest)
    ⟨P.verts.dropLast ++ Q.verts, P.edges ++ Q.edges⟩

/-- Lift a cyclic vertex-list `vs` (a simple cycle of length `≥ 3` in `H` on `VH`) to a `Cycle`
in `G` by concatenating the `dropLast` vertex lists and edge lists of `S.orientEdgePath`. -/
def liftElemCycle {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) (vs : List ℕ) : Cycle where
  verts := (List.finRange vs.length).flatMap fun i =>
    (S.orientEdgePath (vs[i.1]'i.2) (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ (Fin.pos i)))).verts.dropLast
  edges := (List.finRange vs.length).flatMap fun i =>
    (S.orientEdgePath (vs[i.1]'i.2) (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ (Fin.pos i)))).edges

end Subdivision

end

private lemma list_headD_append_of_ne_nil {α : Type*} {l₁ l₂ : List α} (d : α) (hne : l₁ ≠ []) :
    (l₁ ++ l₂).headD d = l₁.headD d := by
  cases l₁ with
  | nil => exact (hne rfl).elim
  | cons a t => rfl

private lemma list_getLast_eq_getLastD {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLast hne = l.getLastD d := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b s => exact ih (List.cons_ne_nil _ _)

private lemma list_headD_eq_getElem_zero {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.headD d = l[0]'(List.length_pos_of_ne_nil hne) := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

private lemma list_finRange_split (n : ℕ) (j : Fin n) :
    List.finRange n = (List.finRange n).take j.1 ++ j :: (List.finRange n).drop (j.1 + 1) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (Nat.le_of_lt j.2)]; omega
  · intro i hi1 hi2
    have hi_n : i < n := by simpa using hi1
    simp only [List.getElem_finRange]
    have htake_len : ((List.finRange n).take j.1).length = j.1 := by
      rw [List.length_take, List.length_finRange]; omega
    by_cases hlt : i < j.1
    · rw [List.getElem_append_left (by omega)]
      simp
    · rw [List.getElem_append_right (by omega)]
      simp only [htake_len]
      by_cases heq : i = j.1
      · subst heq; simp
      · have hne0 : i - j.1 ≠ 0 := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        simp only [hk, List.getElem_cons_succ, List.getElem_drop, List.getElem_finRange,
          Fin.ext_iff, Fin.val_cast]
        omega

private lemma gridVertex_div {c i j : ℕ} (hj : j < c) : gridVertex c i j / c = i := by
  unfold gridVertex
  rw [Nat.mul_comm i c, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]

private lemma gridVertex_mod {c i j : ℕ} (hj : j < c) : gridVertex c i j % c = j := by
  unfold gridVertex
  rw [Nat.mul_comm i c, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private lemma path_rev_isPathIn {G : Graph} {V E : Set ℕ} {P : Path}
    (hP : P.IsPathIn G V E) : P.rev.IsPathIn G V E := by
  refine ⟨by simp [Path.rev, hP.1], by simp [Path.rev, hP.2.1],
    by simp [Path.rev, hP.2.2.1], fun v hv => hP.2.2.2.1 v (by simpa [Path.rev] using hv), ?_⟩
  intro ⟨i, hi⟩
  have hi' : i < P.edges.length := by simpa [Path.rev] using hi
  let j : ℕ := P.edges.length - 1 - i
  have hj : j < P.edges.length := by omega
  obtain ⟨hm, heE, hjoins⟩ := hP.2.2.2.2 ⟨j, hj⟩
  have heq_e : P.rev.edges[i]'hi = P.edges[j]'hj := by
    simp only [Path.rev, List.getElem_reverse, j]
  refine ⟨heq_e ▸ hm, heq_e ▸ heE, ?_⟩
  have hge : G.edge ⟨P.rev.edges[(⟨i, hi⟩ : Fin P.rev.edges.length)], heq_e ▸ hm⟩ =
      G.edge ⟨P.edges[(⟨j, hj⟩ : Fin P.edges.length)], hm⟩ := by
    congr 1; exact Fin.ext heq_e
  rw [hge]
  have hvlen : P.verts.length = P.edges.length + 1 := hP.2.2.1.symm
  have hi_v : i < P.rev.verts.length := by simp [Path.rev, hvlen]; omega
  have hi1_v : i + 1 < P.rev.verts.length := by simp [Path.rev, hvlen]; omega
  rw [List.getD_eq_getElem _ _ hi_v, List.getD_eq_getElem _ _ hi1_v]
  simp only [Path.rev, List.length_reverse, List.getElem_reverse]
  rw [List.getD_eq_getElem _ _ (by omega : j < P.verts.length),
      List.getD_eq_getElem _ _ (by omega : j + 1 < P.verts.length)] at hjoins
  have h1 : P.verts.length - 1 - i = j + 1 := by omega
  have h2 : P.verts.length - 1 - (i + 1) = j := by omega
  simp only [h1, h2]
  exact hjoins.symm

private lemma path_first_rev {P : Path} (hne : P.verts ≠ []) : P.rev.first = P.last := by
  rcases P with ⟨vs, es⟩
  dsimp only [Path.rev, Path.first, Path.last]
  induction vs with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have hne' : b :: t' ≠ [] := List.cons_ne_nil _ _
      have := ih hne'
      rw [List.reverse_cons, list_headD_append_of_ne_nil _ (by simpa using hne')]
      exact this

private lemma path_last_rev {P : Path} (hne : P.verts ≠ []) : P.rev.last = P.first := by
  have := path_first_rev (P := P.rev) (by simp [Path.rev, hne])
  simpa [Path.rev] using this.symm

private lemma path_verts_dropLast_mem_iff {P : Path} (hne : P.verts ≠ []) (hnd : P.verts.Nodup)
    {x : ℕ} : x ∈ P.verts.dropLast ↔ x ∈ P.verts ∧ x ≠ P.last := by
  have hsplit : P.verts = P.verts.dropLast ++ [P.last] := by
    have hlast : P.verts.getLast hne = P.last := list_getLast_eq_getLastD P.verts 0 hne
    rw [← hlast, List.dropLast_append_getLast hne]
  have hnd' : P.verts.dropLast.Nodup ∧ P.last ∉ P.verts.dropLast := by
    have := hsplit ▸ hnd
    rw [List.nodup_append] at this
    exact ⟨this.1, fun hm => this.2.2 _ hm _ (List.mem_singleton_self _) rfl⟩
  constructor
  · intro hx
    exact ⟨hsplit ▸ List.mem_append_left _ hx, fun h => hnd'.2 (h ▸ hx)⟩
  · rintro ⟨hx, hne_l⟩
    rw [hsplit, List.mem_append, List.mem_singleton] at hx
    exact hx.resolve_right hne_l

private lemma path_verts_getElem_zero {P : Path} (hne : P.verts ≠ []) :
    P.verts[0]'(List.length_pos_of_ne_nil hne) = P.first := by
  rcases P with ⟨vs, es⟩
  cases vs with
  | nil => exact (hne rfl).elim
  | cons _ _ => rfl

private lemma path_verts_getElem_last {P : Path} (hne : P.verts ≠ []) :
    P.verts[P.verts.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = P.last := by
  have hlast : P.verts.getLast hne = P.last := list_getLast_eq_getLastD P.verts 0 hne
  rw [← hlast, List.getLast_eq_getElem]

private lemma subdiv_vertMap_on_edgePath_eq_ends {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) {a b w : ℕ} (ha : a ∈ VH) (hb : b ∈ VH) (hadj : H.Adj a b)
    (hw : w ∈ VH) (hmem : S.vertMap w ∈ (S.edgePath s(a, b)).verts) : w = a ∨ w = b := by
  by_contra hne_w; push Not at hne_w
  have hP := S.edgePath_valid a ha b hb hadj
  have hne1 : S.vertMap w ≠ S.vertMap a := fun h => hne_w.1 (S.vertMap_inj w hw a ha h)
  have hne2 : S.vertMap w ≠ S.vertMap b := fun h => hne_w.2 (S.vertMap_inj w hw b hb h)
  have hnf : S.vertMap w ≠ (S.edgePath s(a, b)).first := by
    rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
  have hnl : S.vertMap w ≠ (S.edgePath s(a, b)).last := by
    rcases hP.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  have hk0 : 0 < k := by
    by_contra h0; have hk0' : k = 0 := by omega
    exact hnf (by rw [← path_verts_getElem_zero hP.1.1, ← hget]; simp only [hk0'])
  have hkl : k + 1 < (S.edgePath s(a, b)).verts.length := by
    by_contra hge; have hkeq : k = (S.edgePath s(a, b)).verts.length - 1 := by omega
    exact hnl (by rw [← hget, ← path_verts_getElem_last hP.1.1]; simp only [hkeq])
  apply S.inner_disjoint_verts a ha b hb hadj w hw
  unfold Path.inner; rw [List.mem_iff_getElem]
  refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
  rw [List.getElem_dropLast, List.getElem_tail]
  have : k - 1 + 1 = k := by omega
  simpa [this] using hget

public section

namespace Subdivision

lemma orientEdgePath_spec {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) {u v : ℕ} (hu : u ∈ VH) (hv : v ∈ VH) (hadj : H.Adj u v) :
    let P := S.orientEdgePath u v
    P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
    P.first = S.vertMap u ∧ P.last = S.vertMap v ∧
    0 < P.edges.length ∧
    (∀ x, x ∈ P.verts ↔ x ∈ (S.edgePath s(u, v)).verts) ∧
    (∀ x, x ∈ P.inner ↔ x ∈ (S.edgePath s(u, v)).inner) ∧
    (∀ e, e ∈ P.edges ↔ e ∈ (S.edgePath s(u, v)).edges) := by
  obtain ⟨hP, hends⟩ := S.edgePath_valid u hu v hv hadj
  have hne_uv : S.vertMap u ≠ S.vertMap v := fun h => hadj.ne (S.vertMap_inj u hu v hv h)
  have hpos_of_ends : ∀ Q : Path, Q.IsPathIn G {x | x < G.n} {e | e < G.m} →
      Q.first = S.vertMap u → Q.last = S.vertMap v → 0 < Q.edges.length := by
    intro Q hQ hf hl
    by_contra h0
    have he0 : Q.edges.length = 0 := by omega
    have hv1 : Q.verts.length = 1 := by have := hQ.2.2.1; omega
    have hf' := path_verts_getElem_zero hQ.1
    have hl' := path_verts_getElem_last hQ.1
    have hidx : Q.verts.length - 1 = 0 := by omega
    have : Q.first = Q.last := by rw [← hf', ← hl']; simp only [hidx]
    exact hne_uv (hf.symm.trans (this.trans hl))
  unfold orientEdgePath
  dsimp only
  split_ifs with h1
  · have hl : (S.edgePath s(u, v)).last = S.vertMap v := by
      rcases hends with ⟨_, hl⟩ | ⟨hf, _⟩
      · exact hl
      · exact (hne_uv (h1.symm.trans hf)).elim
    exact ⟨hP, h1, hl, hpos_of_ends _ hP h1 hl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · rcases hends with ⟨hf, _⟩ | ⟨hf, hl⟩
    · exact (h1 hf).elim
    · have hrev := path_rev_isPathIn hP
      have hrf : (S.edgePath s(u, v)).rev.first = S.vertMap u := (path_first_rev hP.1).trans hl
      have hrl : (S.edgePath s(u, v)).rev.last = S.vertMap v := (path_last_rev hP.1).trans hf
      refine ⟨hrev, hrf, hrl, hpos_of_ends _ hrev hrf hrl,
        fun _ => by simp [Path.rev],
        fun x => ?_,
        fun _ => by simp [Path.rev]⟩
      simp only [Path.inner, Path.rev]
      have hdt : ∀ l : List ℕ, l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
        intro l
        cases l with
        | nil => rfl
        | cons a t =>
          rw [List.reverse_cons, List.tail_cons]
          cases ht : t.reverse with
          | nil =>
            have ht0 : t = [] := by simpa using congrArg List.reverse ht
            subst ht0; rfl
          | cons b s =>
            have ht' : t = s.reverse ++ [b] := by
              have := congrArg List.reverse ht
              simpa using this
            rw [ht', List.cons_append, List.tail_cons,
                List.dropLast_append_of_ne_nil (List.cons_ne_nil a []),
                List.dropLast_append_of_ne_nil (List.cons_ne_nil b [])]
            simp
      rw [hdt, List.mem_reverse]

lemma orientEdgePath_inner_of_dropLast {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) {u v : ℕ} (hu : u ∈ VH) (hv : v ∈ VH) (hadj : H.Adj u v)
    {x : ℕ} (hx : x ∈ (S.orientEdgePath u v).verts.dropLast) :
    x = S.vertMap u ∨ x ∈ (S.edgePath s(u, v)).inner := by
  obtain ⟨hP, hf, hl, _, _, hinner, _⟩ := S.orientEdgePath_spec hu hv hadj
  obtain ⟨hmem, hne_l⟩ := (path_verts_dropLast_mem_iff hP.1 hP.2.1).mp hx
  by_cases hxu : x = S.vertMap u
  · exact Or.inl hxu
  · right
    rw [← hinner]
    have hf' := path_verts_getElem_zero hP.1
    have hl' := path_verts_getElem_last hP.1
    rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
    have hk0 : 0 < k := by
      by_contra h0
      have hk0' : k = 0 := by omega
      exact hxu (by rw [← hf, ← hf', ← hget]; simp only [hk0'])
    have hkl : k + 1 < (S.orientEdgePath u v).verts.length := by
      by_contra hge; have hkeq : k = (S.orientEdgePath u v).verts.length - 1 := by omega
      exact hne_l (by rw [← hget, ← hl']; simp only [hkeq])
    unfold Path.inner
    rw [List.mem_iff_getElem]
    refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]
    have : k - 1 + 1 = k := by omega
    simpa [this] using hget

/-- `S.liftElemPath vs` is a valid path in `G` from `S.vertMap vs[0]` to `S.vertMap vs[last]`,
whose vertices are precisely the union of the edge-paths along `vs`. -/
theorem liftElemPath_spec {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) (vs : List ℕ) (hne : vs ≠ [])
    (hmem : ∀ u ∈ vs, u ∈ VH) (hnd : vs.Nodup)
    (hadj : ∀ i : ℕ, (hi : i + 1 < vs.length) → H.Adj (vs[i]'(by omega)) (vs[i + 1]'hi)) :
    let P := S.liftElemPath vs
    P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
    P.first = S.vertMap (vs[0]'(List.length_pos_of_ne_nil hne)) ∧
    P.last = S.vertMap (vs[vs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega)) ∧
    (∀ x, x ∈ P.verts ↔
      (∃ u ∈ vs, x = S.vertMap u) ∨
      ∃ i : ℕ, ∃ hi : i + 1 < vs.length,
        x ∈ (S.edgePath s(vs[i]'(by omega), vs[i + 1]'hi)).verts) ∧
    (∀ e, e ∈ P.edges ↔
      ∃ i : ℕ, ∃ hi : i + 1 < vs.length,
        e ∈ (S.edgePath s(vs[i]'(by omega), vs[i + 1]'hi)).edges) := by
  induction vs with
  | nil => exact (hne rfl).elim
  | cons u rest ih =>
    cases rest with
    | nil =>
      refine ⟨⟨List.cons_ne_nil _ _, List.nodup_singleton _, rfl,
        fun x hx => by simp only [liftElemPath, List.mem_singleton] at hx; subst hx; exact S.vertMap_lt u (hmem u (List.mem_singleton_self _)),
        fun ⟨i, hi⟩ => by simp [liftElemPath] at hi⟩,
        rfl, rfl,
        fun x => by
          constructor
          · intro hx; left; exact ⟨u, List.mem_singleton_self _, by simpa [liftElemPath] using hx⟩
          · rintro (⟨w, hw, rfl⟩ | ⟨i, hi, _⟩)
            · simp only [List.mem_singleton] at hw; subst hw; simp [liftElemPath]
            · simp at hi,
        fun e => by
          constructor
          · intro he; simp [liftElemPath] at he
          · rintro ⟨i, hi, _⟩; simp at hi⟩
    | cons v rest' =>
      have hu : u ∈ VH := hmem u (by simp)
      have hv : v ∈ VH := hmem v (by simp)
      have huv : H.Adj u v := hadj 0 (by simp)
      have hnd_cons := List.nodup_cons.mp hnd
      have hnd_tail := hnd_cons.2
      have hmem_tail : ∀ w ∈ v :: rest', w ∈ VH := fun w hw => hmem w (List.mem_cons_of_mem u hw)
      have hadj_tail : ∀ i : ℕ, (hi : i + 1 < (v :: rest').length) →
          H.Adj ((v :: rest')[i]'(by omega)) ((v :: rest')[i + 1]'hi) :=
        fun i hi => hadj (i + 1) (by simpa using hi)
      obtain ⟨hQ, hQf, hQl, hQv, hQe⟩ := ih (List.cons_ne_nil _ _) hmem_tail hnd_tail hadj_tail
      obtain ⟨hP, hPf, hPl, hPpos, hPv, _, hPe⟩ := S.orientEdgePath_spec hu hv huv
      set P0 := S.orientEdgePath u v
      set Q := S.liftElemPath (v :: rest')
      have hP_vlen : P0.verts.length = P0.edges.length + 1 := hP.2.2.1.symm
      have hQ_vlen : Q.verts.length = Q.edges.length + 1 := hQ.2.2.1.symm
      have hPpos' : 0 < P0.edges.length := hPpos
      have hP_dl_ne : P0.verts.dropLast ≠ [] := by
        intro h
        have hlen0 : P0.verts.dropLast.length = 0 := by rw [h]; rfl
        rw [List.length_dropLast, hP_vlen] at hlen0; omega
      have hdisj_dl : ∀ x ∈ P0.verts.dropLast, x ∉ Q.verts := by
        intro x hxP hxQ
        rcases S.orientEdgePath_inner_of_dropLast hu hv huv hxP with rfl | hx_in
        · rw [hQv] at hxQ
          rcases hxQ with ⟨w, hw, heq⟩ | ⟨i, hi, hmem_e⟩
          · have : u = w := S.vertMap_inj u hu w (hmem_tail w hw) heq
            exact hnd_cons.1 (this ▸ hw)
          · have hwi := hmem_tail _ (List.getElem_mem (by omega : i < (v :: rest').length))
            have hwi1 := hmem_tail _ (List.getElem_mem hi)
            rcases subdiv_vertMap_on_edgePath_eq_ends S hwi hwi1 (hadj_tail i hi) hu hmem_e with h1 | h1
            · exact hnd_cons.1 (h1 ▸ List.getElem_mem _)
            · exact hnd_cons.1 (h1 ▸ List.getElem_mem _)
        · rw [hQv] at hxQ
          rcases hxQ with ⟨w, hw, rfl⟩ | ⟨i, hi, hmem_e⟩
          · exact S.inner_disjoint_verts u hu v hv huv w (hmem_tail w hw) hx_in
          · have hwi := hmem_tail _ (List.getElem_mem (by omega : i < (v :: rest').length))
            have hwi1 := hmem_tail _ (List.getElem_mem hi)
            have hne_s : s(u, v) ≠ s((v :: rest')[i]'(by omega), (v :: rest')[i + 1]'hi) := by
              intro hs
              rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hnd_cons.1 (h1 ▸ List.getElem_mem _)
              · exact hnd_cons.1 (h1 ▸ List.getElem_mem _)
            exact S.edgePath_disjoint u hu v hv huv _ hwi _ hwi1 (hadj_tail i hi) hne_s x hx_in hmem_e
      have hdl_len : P0.verts.dropLast.length = P0.edges.length := by
        rw [List.length_dropLast, hP_vlen]; omega
      have hfirst_eq : (P0.verts.dropLast ++ Q.verts).headD 0 = S.vertMap u := by
        rw [list_headD_append_of_ne_nil _ hP_dl_ne, list_headD_eq_getElem_zero _ _ hP_dl_ne,
            List.getElem_dropLast, path_verts_getElem_zero hP.1, hPf]
      have hlast_eq : (P0.verts.dropLast ++ Q.verts).getLastD 0 = Q.last := by
        have hgl : ∀ l₁ l₂ : List ℕ, l₂ ≠ [] → (l₁ ++ l₂).getLastD 0 = l₂.getLastD 0 := by
          intro l₁ l₂ hl₂
          induction l₁ with
          | nil => rfl
          | cons a t ih =>
            have hne' : t ++ l₂ ≠ [] := fun h => hl₂ (List.append_eq_nil_iff.mp h).2
            cases h : t ++ l₂ with
            | nil => exact (hne' h).elim
            | cons b s =>
              have hcons : ((a :: t) ++ l₂).getLastD 0 = (b :: s).getLastD 0 := by
                rw [List.cons_append, h]; rfl
              rw [hcons, ← h]; exact ih
        exact hgl _ _ hQ.1
      refine ⟨⟨by change P0.verts.dropLast ++ Q.verts ≠ []; simp [hQ.1], ?_, ?_, ?_, ?_⟩, hfirst_eq, ?_, ?_, ?_⟩
      · -- Nodup
        change (P0.verts.dropLast ++ Q.verts).Nodup
        rw [List.nodup_append]
        exact ⟨hP.2.1.sublist (List.dropLast_sublist _), hQ.2.1,
          fun x hx y hy heq => hdisj_dl x hx (heq ▸ hy)⟩
      · -- Length
        change (P0.edges ++ Q.edges).length + 1 = (P0.verts.dropLast ++ Q.verts).length
        rw [List.length_append, List.length_append, hdl_len, hQ_vlen]; omega
      · -- Verts < G.n
        intro x hx
        change x ∈ P0.verts.dropLast ++ Q.verts at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hP.2.2.2.1 x ((path_verts_dropLast_mem_iff hP.1 hP.2.1).mp hx1).1
        · exact hQ.2.2.2.1 x hx2
      · -- Edges join consecutive vertices
        intro ⟨i, hi⟩
        change i < (P0.edges ++ Q.edges).length at hi
        by_cases hlt : i < P0.edges.length
        · obtain ⟨hm, heE, hjoins⟩ := hP.2.2.2.2 ⟨i, hlt⟩
          have heq_e : (P0.edges ++ Q.edges)[i]'hi = P0.edges[i]'hlt := List.getElem_append_left hlt
          refine ⟨heq_e ▸ hm, heq_e ▸ heE, ?_⟩
          have hge : G.edge ⟨(P0.edges ++ Q.edges)[i]'hi, heq_e ▸ hm⟩ = G.edge ⟨P0.edges[i]'hlt, hm⟩ := by
            congr 1; exact Fin.ext heq_e
          change Joins (G.edge ⟨(P0.edges ++ Q.edges)[i]'hi, heq_e ▸ hm⟩) _ _
          rw [hge]
          have hv1 : (P0.verts.dropLast ++ Q.verts).getD i 0 = P0.verts.getD i 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hdl_len]; omega),
                List.getElem_append_left (by rw [hdl_len]; omega), List.getElem_dropLast,
                List.getD_eq_getElem _ _ (by omega : i < P0.verts.length)]
          have hv2 : (P0.verts.dropLast ++ Q.verts).getD (i + 1) 0 = P0.verts.getD (i + 1) 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hdl_len, hQ_vlen]; omega),
                List.getD_eq_getElem _ _ (by omega : i + 1 < P0.verts.length)]
            by_cases hlast_i : i + 1 < P0.edges.length
            · rw [List.getElem_append_left (by rw [hdl_len]; omega), List.getElem_dropLast]
            · have hi_eq : i + 1 = P0.verts.dropLast.length := by rw [hdl_len]; omega
              rw [List.getElem_append_right (by omega)]
              simp only [hi_eq, Nat.sub_self, path_verts_getElem_zero hQ.1, hQf, List.getElem_cons_zero]
              have hget_last : P0.verts[P0.verts.dropLast.length]'(by omega) = P0.last := by
                rw [← path_verts_getElem_last hP.1]; congr 1; omega
              rw [hget_last, hPl]
          change Joins _ ((P0.verts.dropLast ++ Q.verts).getD i 0)
            ((P0.verts.dropLast ++ Q.verts).getD (i + 1) 0)
          rw [hv1, hv2]; exact hjoins
        · have hj : i - P0.edges.length < Q.edges.length := by
            rw [List.length_append] at hi; omega
          obtain ⟨hm, heE, hjoins⟩ := hQ.2.2.2.2 ⟨i - P0.edges.length, hj⟩
          have heq_e : (P0.edges ++ Q.edges)[i]'hi = Q.edges[i - P0.edges.length]'hj :=
            List.getElem_append_right (by omega)
          refine ⟨heq_e ▸ hm, heq_e ▸ heE, ?_⟩
          have hge : G.edge ⟨(P0.edges ++ Q.edges)[i]'hi, heq_e ▸ hm⟩ =
              G.edge ⟨Q.edges[i - P0.edges.length]'hj, hm⟩ := by
            congr 1; exact Fin.ext heq_e
          change Joins (G.edge ⟨(P0.edges ++ Q.edges)[i]'hi, heq_e ▸ hm⟩) _ _
          rw [hge]
          have hv1 : (P0.verts.dropLast ++ Q.verts).getD i 0 = Q.verts.getD (i - P0.edges.length) 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hdl_len, hQ_vlen]; omega),
                List.getElem_append_right (by rw [hdl_len]; omega),
                List.getD_eq_getElem _ _ (by omega : i - P0.edges.length < Q.verts.length)]
            simp only [hdl_len]
          have hv2 : (P0.verts.dropLast ++ Q.verts).getD (i + 1) 0 =
              Q.verts.getD (i - P0.edges.length + 1) 0 := by
            rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hdl_len, hQ_vlen]; omega),
                List.getElem_append_right (by rw [hdl_len]; omega),
                List.getD_eq_getElem _ _ (by omega : i - P0.edges.length + 1 < Q.verts.length)]
            have hidx : i + 1 - P0.verts.dropLast.length = i - P0.edges.length + 1 := by rw [hdl_len]; omega
            simp only [hidx]
          change Joins _ ((P0.verts.dropLast ++ Q.verts).getD i 0)
            ((P0.verts.dropLast ++ Q.verts).getD (i + 1) 0)
          rw [hv1, hv2]; exact hjoins
      · -- Last vertex
        change (P0.verts.dropLast ++ Q.verts).getLastD 0 = _
        rw [hlast_eq, hQl]
        congr 1
      · -- Vertex membership
        intro x
        change x ∈ P0.verts.dropLast ++ Q.verts ↔ _
        rw [List.mem_append, path_verts_dropLast_mem_iff hP.1 hP.2.1, hQv]
        constructor
        · rintro (⟨hxP, _⟩ | (⟨w, hw, rfl⟩ | ⟨i, hi, hx_e⟩))
          · exact Or.inr ⟨0, by simp, (hPv x).mp hxP⟩
          · exact Or.inl ⟨w, List.mem_cons_of_mem u hw, rfl⟩
          · exact Or.inr ⟨i + 1, by simpa using hi, hx_e⟩
        · rintro (⟨w, hw, rfl⟩ | ⟨i, hi, hx_e⟩)
          · rcases List.mem_cons.mp hw with rfl | hw'
            · by_cases hxv : S.vertMap w = P0.last
              · exact Or.inr (Or.inl ⟨v, List.mem_cons_self, by rw [hxv, hPl]⟩)
              · exact Or.inl ⟨hPf ▸ (by rw [← path_verts_getElem_zero hP.1]; exact List.getElem_mem _), hxv⟩
            · exact Or.inr (Or.inl ⟨w, hw', rfl⟩)
          · cases i with
            | zero =>
              by_cases hxl : x = P0.last
              · exact Or.inr (Or.inl ⟨v, List.mem_cons_self, hxl.trans hPl⟩)
              · exact Or.inl ⟨(hPv x).mpr hx_e, hxl⟩
            | succ j =>
              exact Or.inr (Or.inr ⟨j, by simpa using hi, hx_e⟩)
      · -- Edge membership
        intro e
        change e ∈ P0.edges ++ Q.edges ↔ _
        rw [List.mem_append, hPe, hQe]
        constructor
        · rintro (he1 | ⟨i, hi, he2⟩)
          · exact ⟨0, by simp, he1⟩
          · exact ⟨i + 1, by simpa using hi, he2⟩
        · rintro ⟨i, hi, he⟩
          cases i with
          | zero => exact Or.inl he
          | succ j => exact Or.inr ⟨j, by simpa using hi, he⟩

/-- `S.liftElemCycle vs` is a valid simple cycle of `G` (for `vs.length ≥ 3`, `vs.Nodup`,
`vs ⊆ VH`, consecutive cyclic adjacency in `H`), with exact vertex and edge characterization. -/
theorem liftElemCycle_spec {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) (vs : List ℕ) (hlen3 : 3 ≤ vs.length)
    (hmem : ∀ u ∈ vs, u ∈ VH) (hnd : vs.Nodup)
    (hadj : ∀ i : ℕ, (hi : i < vs.length) →
      H.Adj (vs[i]'hi) (vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))) :
    let C := S.liftElemCycle vs
    C.IsCycleIn G ∧
    (∀ x, x ∈ C.verts ↔
      (∃ u ∈ vs, x = S.vertMap u) ∨
      ∃ i : ℕ, ∃ hi : i < vs.length,
        x ∈ (S.edgePath s(vs[i]'hi, vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))).verts) ∧
    (∀ e, e ∈ C.edges ↔
      ∃ i : ℕ, ∃ hi : i < vs.length,
        e ∈ (S.edgePath s(vs[i]'hi, vs[(i + 1) % vs.length]'(Nat.mod_lt _ (by omega)))).edges) := by
  set C := S.liftElemCycle vs
  have hpos : 0 < vs.length := by omega
  let seg (i : Fin vs.length) : Path :=
    S.orientEdgePath (vs[i.1]'i.2) (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hpos))
  have hseg : ∀ i : Fin vs.length,
      (seg i).IsPathIn G {x | x < G.n} {e | e < G.m} ∧
      (seg i).first = S.vertMap (vs[i.1]'i.2) ∧
      (seg i).last = S.vertMap (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hpos)) ∧
      0 < (seg i).edges.length ∧
      (∀ x, x ∈ (seg i).verts ↔
        x ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hpos))).verts) ∧
      (∀ x, x ∈ (seg i).inner ↔
        x ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hpos))).inner) ∧
      (∀ e, e ∈ (seg i).edges ↔
        e ∈ (S.edgePath s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hpos))).edges) :=
    fun i => S.orientEdgePath_spec (hmem _ (List.getElem_mem i.2))
      (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hadj i.1 i.2)
  have hdl_len : ∀ i : Fin vs.length, (seg i).verts.dropLast.length = (seg i).edges.length := by
    intro i; rw [List.length_dropLast, ← (hseg i).1.2.2.1]; omega
  -- Pairwise distinct edges of `vs` (since `vs.length ≥ 3` and `vs.Nodup`).
  have hedge_ne : ∀ i j : Fin vs.length, i ≠ j →
      s(vs[i.1]'i.2, vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hpos)) ≠
      s(vs[j.1]'j.2, vs[(j.1 + 1) % vs.length]'(Nat.mod_lt _ hpos)) := by
    intro i j hij hs
    have hinj : ∀ {a b} (ha : a < vs.length) (hb : b < vs.length), vs[a]'ha = vs[b]'hb → a = b :=
      fun _ _ h => (List.Nodup.getElem_inj_iff hnd).mp h
    rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hij (Fin.ext (hinj i.2 j.2 h1))
    · have ha : i.1 = (j.1 + 1) % vs.length := hinj i.2 (Nat.mod_lt _ hpos) h1
      have hb : (i.1 + 1) % vs.length = j.1 := hinj (Nat.mod_lt _ hpos) j.2 h2
      have : (j.1 + 2) % vs.length = j.1 := by
        calc (j.1 + 2) % vs.length = ((j.1 + 1) % vs.length + 1) % vs.length := by
              rw [Nat.mod_add_mod]
          _ = (i.1 + 1) % vs.length := by rw [← ha]
          _ = j.1 := hb
      have hjlt := j.2
      by_cases hcase : j.1 + 2 < vs.length
      · rw [Nat.mod_eq_of_lt hcase] at this; omega
      · have heq : j.1 + 2 = (j.1 + 2 - vs.length) + vs.length := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at this; omega
  -- Disjointness of `(seg i).verts.dropLast` for `i ≠ j`.
  have hv_disj : ∀ i j : Fin vs.length, i ≠ j →
      ∀ x ∈ (seg i).verts.dropLast, x ∉ (seg j).verts.dropLast := by
    intro i j hij x hxi hxj
    have hu_i := hmem _ (List.getElem_mem i.2)
    have hv_i := hmem _ (List.getElem_mem (Nat.mod_lt (i.1 + 1) hpos))
    have hu_j := hmem _ (List.getElem_mem j.2)
    have hv_j := hmem _ (List.getElem_mem (Nat.mod_lt (j.1 + 1) hpos))
    rcases S.orientEdgePath_inner_of_dropLast hu_i hv_i (hadj i.1 i.2) hxi with rfl | hin_i
    · rcases S.orientEdgePath_inner_of_dropLast hu_j hv_j (hadj j.1 j.2) hxj with heq | hin_j
      · exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (S.vertMap_inj _ hu_i _ hu_j heq)))
      · exact S.inner_disjoint_verts _ hu_j _ hv_j (hadj j.1 j.2) _ hu_i hin_j
    · exact S.edgePath_disjoint _ hu_i _ hv_i (hadj i.1 i.2) _ hu_j _ hv_j (hadj j.1 j.2)
        (hedge_ne i j hij) x hin_i
        (((hseg j).2.2.2.2.1 x).mp ((path_verts_dropLast_mem_iff (hseg j).1.1 (hseg j).1.2.1).mp hxj).1)
  -- Vertex and edge nodup + length.
  have hC_vlen : C.verts.length = ((List.finRange vs.length).map fun i => (seg i).edges.length).sum := by
    change ((List.finRange vs.length).flatMap fun i => (seg i).verts.dropLast).length = _
    rw [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _; exact hdl_len i
  have hC_elen : C.edges.length = C.verts.length := by
    rw [hC_vlen]
    change ((List.finRange vs.length).flatMap fun i => (seg i).edges).length = _
    rw [List.length_flatMap]
  have hC_vpos : 0 < C.verts.length := by
    rw [hC_vlen]
    have hmem0 : (seg ⟨0, hpos⟩).edges.length ∈
        (List.finRange vs.length).map (fun i => (seg i).edges.length) :=
      List.mem_map.mpr ⟨⟨0, hpos⟩, List.mem_finRange _, rfl⟩
    have hle : (seg ⟨0, hpos⟩).edges.length ≤
        ((List.finRange vs.length).map (fun i => (seg i).edges.length)).sum :=
      List.le_sum_of_mem hmem0
    have := (hseg ⟨0, hpos⟩).2.2.2.1
    omega
  have hC_vnd : C.verts.Nodup := by
    change ((List.finRange vs.length).flatMap fun i => (seg i).verts.dropLast).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (hseg i).1.2.1.sublist (List.dropLast_sublist _), ?_⟩
    exact List.Pairwise.imp_of_mem (fun {i j} _ _ hij x hxi hxj => hv_disj i j hij x hxi hxj)
      (List.nodup_finRange _)
  -- Distinct edges in `seg i` vs `seg j` (since a simple path has distinct edges, and distinct
  -- `seg`s have disjoint edge-sets because edge-paths are internally vertex-disjoint and share at
  -- most 1 branch vertex!).
  have hseg_edge_nd : ∀ i : Fin vs.length, (seg i).edges.Nodup := by
    intro i
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := by omega
    -- If two positions in a simple path share an edge ID, their endpoints form the same unordered
    -- pair of vertices, contradicting `verts.Nodup`!
    have hsame_ends : ∀ p q : Fin (seg i).edges.length,
        (seg i).edges[p] = (seg i).edges[q] → p.1 < q.1 → False := by
      intro p q hpq hlt
      obtain ⟨hmp, _, hjp⟩ := (hseg i).1.2.2.2.2 p
      obtain ⟨hmq, _, hjq⟩ := (hseg i).1.2.2.2.2 q
      have hge : G.edge ⟨(seg i).edges[p], hmp⟩ = G.edge ⟨(seg i).edges[q], hmq⟩ := by
        congr 1; exact Fin.ext hpq
      rw [hge] at hjp
      have hvl : (seg i).verts.length = (seg i).edges.length + 1 := (hseg i).1.2.2.1.symm
      rw [List.getD_eq_getElem _ _ (by omega : p.1 < (seg i).verts.length),
          List.getD_eq_getElem _ _ (by omega : p.1 + 1 < (seg i).verts.length)] at hjp
      rw [List.getD_eq_getElem _ _ (by omega : q.1 < (seg i).verts.length),
          List.getD_eq_getElem _ _ (by omega : q.1 + 1 < (seg i).verts.length)] at hjq
      have hinj : ∀ {a b : ℕ} {ha : a < (seg i).verts.length} {hb : b < (seg i).verts.length},
          (seg i).verts[a]'ha = (seg i).verts[b]'hb → a = b :=
        fun h => (List.Nodup.getElem_inj_iff (hseg i).1.2.1).mp h
      rcases hjp with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hjq with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
      · have := hinj (ha1.symm.trans hb1); omega
      · have h1 := hinj (ha1.symm.trans hb1); have h2 := hinj (ha2.symm.trans hb2); omega
      · have h1 := hinj (ha1.symm.trans hb1); have h2 := hinj (ha2.symm.trans hb2); omega
      · have := hinj (ha1.symm.trans hb1); omega
    rcases hlt_or with h | h
    · exact hsame_ends a b hab h
    · exact hsame_ends b a hab.symm h
  have hC_end : C.edges.Nodup := by
    change ((List.finRange vs.length).flatMap fun i => (seg i).edges).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => hseg_edge_nd i, ?_⟩
    refine List.Pairwise.imp_of_mem (fun {i j} _ _ hij e hei hej => ?_) (List.nodup_finRange _)
    rcases List.mem_iff_getElem.mp hei with ⟨a, ha, rfl⟩
    rcases List.mem_iff_getElem.mp hej with ⟨b, hb, hab⟩
    obtain ⟨hma, _, hja⟩ := (hseg i).1.2.2.2.2 ⟨a, ha⟩
    obtain ⟨hmb, _, hjb⟩ := (hseg j).1.2.2.2.2 ⟨b, hb⟩
    have hge : G.edge ⟨(seg i).edges[(⟨a, ha⟩ : Fin (seg i).edges.length)], hma⟩ =
        G.edge ⟨(seg j).edges[(⟨b, hb⟩ : Fin (seg j).edges.length)], hmb⟩ := by
      congr 1; exact Fin.ext hab.symm
    rw [hge] at hja
    have hvli : (seg i).verts.length = (seg i).edges.length + 1 := (hseg i).1.2.2.1.symm
    have hvlj : (seg j).verts.length = (seg j).edges.length + 1 := (hseg j).1.2.2.1.symm
    have ha_e : a < (seg i).edges.length := ha
    have hb_e : b < (seg j).edges.length := hb
    rw [List.getD_eq_getElem _ _ (by omega : a < (seg i).verts.length),
        List.getD_eq_getElem _ _ (by omega : a + 1 < (seg i).verts.length)] at hja
    rw [List.getD_eq_getElem _ _ (by omega : b < (seg j).verts.length),
        List.getD_eq_getElem _ _ (by omega : b + 1 < (seg j).verts.length)] at hjb
    -- Both endpoints of the shared edge lie in `(seg i).verts ∩ (seg j).verts`.
    -- Two distinct endpoints of `seg i` cannot both be in `(seg j).verts`:
    -- if either is in `inner`, `edgePath_disjoint` fires; if both are branch vertices,
    -- they are `{vs[i], vs[i+1]} ⊆ {vs[j], vs[j+1]}`, contradicting `hedge_ne i j hij`!
    have hpair_mem : ∀ x, x ∈ (seg i).verts → x ∈ (seg j).verts →
        x = S.vertMap (vs[i.1]'i.2) ∨ x = S.vertMap (vs[(i.1 + 1) % vs.length]'(Nat.mod_lt _ hpos)) := by
      intro x hxi hxj
      by_cases hxl : x = (seg i).last
      · exact Or.inr (hxl.trans (hseg i).2.2.1)
      · have hdl := (path_verts_dropLast_mem_iff (hseg i).1.1 (hseg i).1.2.1).mpr ⟨hxi, hxl⟩
        rcases S.orientEdgePath_inner_of_dropLast (hmem _ (List.getElem_mem i.2))
            (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hadj i.1 i.2) hdl with h1 | hin
        · exact Or.inl h1
        · exact (S.edgePath_disjoint _ (hmem _ (List.getElem_mem i.2))
            _ (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hadj i.1 i.2)
            _ (hmem _ (List.getElem_mem j.2))
            _ (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hadj j.1 j.2)
            (hedge_ne i j hij) x hin (((hseg j).2.2.2.2.1 x).mp hxj)).elim
    have hpair_mem_j : ∀ x, x ∈ (seg i).verts → x ∈ (seg j).verts →
        x = S.vertMap (vs[j.1]'j.2) ∨ x = S.vertMap (vs[(j.1 + 1) % vs.length]'(Nat.mod_lt _ hpos)) := by
      intro x hxi hxj
      by_cases hxl : x = (seg j).last
      · exact Or.inr (hxl.trans (hseg j).2.2.1)
      · have hdl := (path_verts_dropLast_mem_iff (hseg j).1.1 (hseg j).1.2.1).mpr ⟨hxj, hxl⟩
        rcases S.orientEdgePath_inner_of_dropLast (hmem _ (List.getElem_mem j.2))
            (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hadj j.1 j.2) hdl with h1 | hin
        · exact Or.inl h1
        · exact (S.edgePath_disjoint _ (hmem _ (List.getElem_mem j.2))
            _ (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hadj j.1 j.2)
            _ (hmem _ (List.getElem_mem i.2))
            _ (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) (hadj i.1 i.2)
            (hedge_ne i j hij).symm x hin (((hseg i).2.2.2.2.1 x).mp hxi)).elim
    set x1 := (seg i).verts[a]'(by omega)
    set x2 := (seg i).verts[a + 1]'(by omega)
    have hx12 : x1 ≠ x2 := fun h => by
      have := (List.Nodup.getElem_inj_iff (hseg i).1.2.1).mp h; omega
    have hx1_j : x1 ∈ (seg j).verts := by
      rcases hja with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hjb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (h1.symm.trans h3) ▸ List.getElem_mem _
      · exact (h1.symm.trans h3) ▸ List.getElem_mem _
      · exact (h2.symm.trans h4) ▸ List.getElem_mem _
      · exact (h2.symm.trans h4) ▸ List.getElem_mem _
    have hx2_j : x2 ∈ (seg j).verts := by
      rcases hja with ⟨_, h2⟩ | ⟨h1, _⟩ <;> rcases hjb with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact (h2.symm.trans h4) ▸ List.getElem_mem _
      · exact (h2.symm.trans h4) ▸ List.getElem_mem _
      · exact (h1.symm.trans h3) ▸ List.getElem_mem _
      · exact (h1.symm.trans h3) ▸ List.getElem_mem _
    have hi_pair := hpair_mem x1 (List.getElem_mem _) hx1_j
    have hi_pair2 := hpair_mem x2 (List.getElem_mem _) hx2_j
    have hj_pair := hpair_mem_j x1 (List.getElem_mem _) hx1_j
    have hj_pair2 := hpair_mem_j x2 (List.getElem_mem _) hx2_j
    have hinj_v := S.vertMap_inj
    have hu_i := hmem _ (List.getElem_mem i.2)
    have hv_i := hmem _ (List.getElem_mem (Nat.mod_lt (i.1 + 1) hpos))
    have hu_j := hmem _ (List.getElem_mem j.2)
    have hv_j := hmem _ (List.getElem_mem (Nat.mod_lt (j.1 + 1) hpos))
    rcases hi_pair with h1 | h1 <;> rcases hi_pair2 with h2 | h2
    · exact hx12 (h1.trans h2.symm)
    · rcases hj_pair with h3 | h3 <;> rcases hj_pair2 with h4 | h4
      · exact hx12 (h3.trans h4.symm)
      · exact hedge_ne i j hij (Sym2.eq_iff.mpr (Or.inl ⟨hinj_v _ hu_i _ hu_j (h1.symm.trans h3),
          hinj_v _ hv_i _ hv_j (h2.symm.trans h4)⟩))
      · exact hedge_ne i j hij (Sym2.eq_iff.mpr (Or.inr ⟨hinj_v _ hu_i _ hv_j (h1.symm.trans h3),
          hinj_v _ hv_i _ hu_j (h2.symm.trans h4)⟩))
      · exact hx12 (h3.trans h4.symm)
    · rcases hj_pair with h3 | h3 <;> rcases hj_pair2 with h4 | h4
      · exact hx12 (h3.trans h4.symm)
      · exact hedge_ne i j hij (Sym2.eq_iff.mpr (Or.inr ⟨hinj_v _ hu_i _ hv_j (h2.symm.trans h4),
          hinj_v _ hv_i _ hu_j (h1.symm.trans h3)⟩))
      · exact hedge_ne i j hij (Sym2.eq_iff.mpr (Or.inl ⟨hinj_v _ hu_i _ hu_j (h2.symm.trans h4),
          hinj_v _ hv_i _ hv_j (h1.symm.trans h3)⟩))
      · exact hx12 (h3.trans h4.symm)
    · exact hx12 (h1.trans h2.symm)
  -- Block-offset decomposition for `flatMap` indexing.
  let off (k : ℕ) : ℕ := ((List.finRange vs.length).take k).foldl (fun acc i => acc + (seg i).edges.length) 0
  have hfold_sum : ∀ l : List (Fin vs.length),
      l.foldl (fun acc i => acc + (seg i).edges.length) 0 = (l.map fun i => (seg i).edges.length).sum := by
    intro l
    have hgen : ∀ a, l.foldl (fun acc i => acc + (seg i).edges.length) a =
        a + (l.map fun i => (seg i).edges.length).sum := by
      induction l with
      | nil => intro a; simp
      | cons x xs ih => intro a; simp [ih, Nat.add_assoc]
    simpa using hgen 0
  have hoff_step : ∀ k (hk : k < vs.length),
      off (k + 1) = off k + (seg ⟨k, hk⟩).edges.length := by
    intro k hk
    dsimp only [off]
    rw [hfold_sum, hfold_sum]
    have htake : (List.finRange vs.length).take (k + 1) =
        (List.finRange vs.length).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hk])]
      simp
    rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  have hoff_len : off vs.length = C.edges.length := by
    dsimp only [off]
    rw [hfold_sum, List.take_of_length_le (by simp), hC_elen, hC_vlen]
  have hflat_get : ∀ (f : Fin vs.length → List ℕ)
      (hf : ∀ i, (f i).length = (seg i).edges.length)
      (k : Fin vs.length) (r : ℕ) (hr : r < (seg k).edges.length),
      ∃ hlt : off k.1 + r < ((List.finRange vs.length).flatMap f).length,
        ((List.finRange vs.length).flatMap f)[off k.1 + r]'hlt = (f k)[r]'(hf k ▸ hr) := by
    intro f hf k r hr
    have hsplit : List.finRange vs.length =
        (List.finRange vs.length).take k.1 ++ k :: (List.finRange vs.length).drop (k.1 + 1) :=
      list_finRange_split vs.length k
    have hpre_len : (((List.finRange vs.length).take k.1).flatMap f).length = off k.1 := by
      rw [List.length_flatMap, show off k.1 = _ from hfold_sum _]
      congr 1; apply List.map_congr_left; intro i _; exact hf i
    have hfm : (List.finRange vs.length).flatMap f =
        ((List.finRange vs.length).take k.1).flatMap f ++
        f k ++ ((List.finRange vs.length).drop (k.1 + 1)).flatMap f := by
      conv_lhs => rw [hsplit]
      rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hlt : off k.1 + r < ((List.finRange vs.length).flatMap f).length := by
      rw [hfm, List.length_append, List.length_append, hpre_len, hf k]; omega
    refine ⟨hlt, ?_⟩
    simp only [hfm]
    rw [List.getElem_append_left (by rw [List.length_append, hpre_len, hf k]; omega),
        List.getElem_append_right (by rw [hpre_len]; omega)]
    simp only [hpre_len, Nat.add_sub_cancel_left]
  -- Every index `p < C.edges.length` falls in some unique block `k` with offset `r < (seg k).edges.length`.
  have hdecomp : ∀ p : ℕ, p < C.edges.length →
      ∃ (k : Fin vs.length) (r : ℕ), r < (seg k).edges.length ∧ p = off k.1 + r := by
    intro p hp
    have hex : ∃ n, n < vs.length ∧ p < off (n + 1) := by
      have hex0 : ∃ n, n ≤ vs.length ∧ p < off n := ⟨vs.length, le_refl _, hoff_len ▸ hp⟩
      classical
      let m := Nat.find hex0
      have hm := Nat.find_spec hex0
      have hm0 : 0 < m := by
        by_contra h0; have hm0' : Nat.find hex0 = 0 := by omega
        have hoff0 : off 0 = 0 := by simp [off]
        have hm2 := hm.2; rw [hm0', hoff0] at hm2; omega
      exact ⟨m - 1, by omega, by have := hm.2; rwa [Nat.sub_add_cancel hm0]⟩
    classical
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hge : off k ≤ p := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0]; simp [off]
      · have hmin := Nat.find_min hex (show k - 1 < k by omega)
        push Not at hmin
        have hlt1 : k - 1 < vs.length := by have := hk.1; omega
        have hle := hmin hlt1
        rwa [Nat.sub_add_cancel hkpos] at hle
    refine ⟨⟨k, hk.1⟩, p - off k, ?_, by dsimp only; omega⟩
    have hstep := hoff_step k hk.1
    have hlt : p < off (k + 1) := hk.2
    omega
  -- Now verify `C.IsCycleIn G`.
  refine ⟨⟨hC_vpos, hC_elen, hC_vnd, hC_end, ?_, ?_⟩, ?_, ?_⟩
  · -- Verts < G.n
    intro x hx
    change x ∈ (List.finRange vs.length).flatMap (fun i => (seg i).verts.dropLast) at hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨i, _, hxi⟩
    exact (hseg i).1.2.2.2.1 x ((path_verts_dropLast_mem_iff (hseg i).1.1 (hseg i).1.2.1).mp hxi).1
  · -- Each edge `C.edges[p]` joins `C.verts[p]` and `C.verts[(p + 1) % L]`.
    intro ⟨p, hp⟩
    obtain ⟨k, r, hr, rfl⟩ := hdecomp p hp
    obtain ⟨hm, _, hjoins⟩ := (hseg k).1.2.2.2.2 ⟨r, hr⟩
    obtain ⟨hlt_e, hget_e⟩ := hflat_get (fun i => (seg i).edges) (fun i => rfl) k r hr
    have hget_e' : C.edges[off k.1 + r]'hp = (seg k).edges[r]'hr := hget_e
    refine ⟨hget_e' ▸ hm, ?_⟩
    have hge : G.edge ⟨C.edges[off k.1 + r]'hp, hget_e' ▸ hm⟩ =
        G.edge ⟨(seg k).edges[r]'hr, hm⟩ := by
      congr 1; exact Fin.ext hget_e'
    change Joins (G.edge ⟨C.edges[off k.1 + r]'hp, hget_e' ▸ hm⟩) _ _
    rw [hge]
    have hsegk_vl : (seg k).verts.length = (seg k).edges.length + 1 := (hseg k).1.2.2.1.symm
    obtain ⟨hlt_v1, hget_v1⟩ := hflat_get (fun i => (seg i).verts.dropLast) hdl_len k r hr
    have hlt_v1' : off k.1 + r < C.verts.length := hlt_v1
    have hget_v1' : C.verts[off k.1 + r]'hlt_v1' = (seg k).verts.dropLast[r]'(hdl_len k ▸ hr) := hget_v1
    have hv1 : C.verts.getD (off k.1 + r) 0 = (seg k).verts.getD r 0 := by
      rw [List.getD_eq_getElem _ _ hlt_v1', hget_v1', List.getElem_dropLast,
          List.getD_eq_getElem _ _ (by omega : r < (seg k).verts.length)]
    have hv2 : C.verts.getD ((off k.1 + r + 1) % C.verts.length) 0 = (seg k).verts.getD (r + 1) 0 := by
      rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hC_vpos),
          List.getD_eq_getElem _ _ (by omega : r + 1 < (seg k).verts.length)]
      by_cases hr1 : r + 1 < (seg k).edges.length
      · obtain ⟨hlt_v2, hget_v2⟩ := hflat_get (fun i => (seg i).verts.dropLast) hdl_len k (r + 1) hr1
        have hlt_v2' : off k.1 + (r + 1) < C.verts.length := hlt_v2
        have hget_v2' : C.verts[off k.1 + (r + 1)]'hlt_v2' =
            (seg k).verts.dropLast[r + 1]'(hdl_len k ▸ hr1) := hget_v2
        have hmod : (off k.1 + r + 1) % C.verts.length = off k.1 + (r + 1) :=
          Nat.mod_eq_of_lt (by rw [Nat.add_assoc]; exact hlt_v2')
        simp only [hmod]
        exact hget_v2'.trans (List.getElem_dropLast _)
      · -- `r + 1 = (seg k).edges.length`: next vertex is start of `seg ((k + 1) % vs.length)`.
        have hr_eq : r + 1 = (seg k).edges.length := by omega
        have hlast_k : (seg k).verts[r + 1]'(by omega) =
            S.vertMap (vs[(k.1 + 1) % vs.length]'(Nat.mod_lt _ hpos)) := by
          have hidx : r + 1 = (seg k).verts.length - 1 := by omega
          rw [← (hseg k).2.2.1, ← path_verts_getElem_last (hseg k).1.1]
          simp only [hidx]
        rw [hlast_k]
        let k' : Fin vs.length := ⟨(k.1 + 1) % vs.length, Nat.mod_lt _ hpos⟩
        obtain ⟨hlt_v2, hget_v2⟩ := hflat_get (fun i => (seg i).verts.dropLast) hdl_len k' 0 (hseg k').2.2.2.1
        have hlt_v2' : off k'.1 + 0 < C.verts.length := hlt_v2
        have hget_v2' : C.verts[off k'.1 + 0]'hlt_v2' =
            (seg k').verts.dropLast[0]'(hdl_len k' ▸ (hseg k').2.2.2.1) := hget_v2
        have hfirst_k' : (seg k').verts.dropLast[0]'(by rw [hdl_len]; exact (hseg k').2.2.2.1) =
            S.vertMap (vs[(k.1 + 1) % vs.length]'(Nat.mod_lt _ hpos)) := by
          rw [List.getElem_dropLast, path_verts_getElem_zero (hseg k').1.1, (hseg k').2.1]
        have hmod : (off k.1 + r + 1) % C.verts.length = off k'.1 + 0 := by
          have hstep : off (k.1 + 1) = off k.1 + (seg k).edges.length := hoff_step k.1 k.2
          have hsum : off k.1 + r + 1 = off (k.1 + 1) := by omega
          rw [hsum, Nat.add_zero]
          by_cases hlast_k' : k.1 + 1 = vs.length
          · have hk'0 : k'.1 = 0 := by dsimp [k']; rw [hlast_k', Nat.mod_self]
            rw [hlast_k', hoff_len, hC_elen, Nat.mod_self, hk'0]; simp [off]
          · have hk'_eq : k'.1 = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
            rw [← hk'_eq, Nat.mod_eq_of_lt (by omega : off k'.1 < C.verts.length), Nat.add_zero]
        simp only [hmod]
        exact hget_v2'.trans hfirst_k'
    rw [hv1, hv2]
    exact hjoins
  · -- Vertex membership of `C`.
    intro x
    change x ∈ (List.finRange vs.length).flatMap (fun i => (seg i).verts.dropLast) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hxi⟩
      have hmem_v := ((path_verts_dropLast_mem_iff (hseg i).1.1 (hseg i).1.2.1).mp hxi).1
      exact Or.inr ⟨i.1, i.2, ((hseg i).2.2.2.2.1 x).mp hmem_v⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨i, hi, hx_e⟩)
      · rcases List.mem_iff_getElem.mp hu with ⟨k, hk, rfl⟩
        refine ⟨⟨k, hk⟩, List.mem_finRange _, ?_⟩
        rw [path_verts_dropLast_mem_iff (hseg ⟨k, hk⟩).1.1 (hseg ⟨k, hk⟩).1.2.1]
        refine ⟨(hseg ⟨k, hk⟩).2.1 ▸ (by rw [← path_verts_getElem_zero (hseg ⟨k, hk⟩).1.1]; exact List.getElem_mem _), ?_⟩
        rw [(hseg ⟨k, hk⟩).2.2.1]
        intro heq
        have := S.vertMap_inj _ (hmem _ (List.getElem_mem hk)) _ (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) heq
        exact (hadj k hk).ne this
      · by_cases hxl : x = (seg ⟨i, hi⟩).last
        · let k' : Fin vs.length := ⟨(i + 1) % vs.length, Nat.mod_lt _ hpos⟩
          refine ⟨k', List.mem_finRange _, ?_⟩
          rw [hxl, (hseg ⟨i, hi⟩).2.2.1, path_verts_dropLast_mem_iff (hseg k').1.1 (hseg k').1.2.1]
          refine ⟨(hseg k').2.1 ▸ (by rw [← path_verts_getElem_zero (hseg k').1.1]; exact List.getElem_mem _), ?_⟩
          rw [(hseg k').2.2.1]
          intro heq
          have := S.vertMap_inj _ (hmem _ (List.getElem_mem k'.2)) _ (hmem _ (List.getElem_mem (Nat.mod_lt _ hpos))) heq
          exact (hadj k'.1 k'.2).ne this
        · exact ⟨⟨i, hi⟩, List.mem_finRange _,
            (path_verts_dropLast_mem_iff (hseg ⟨i, hi⟩).1.1 (hseg ⟨i, hi⟩).1.2.1).mpr
              ⟨((hseg ⟨i, hi⟩).2.2.2.2.1 x).mpr hx_e, hxl⟩⟩
  · -- Edge membership of `C`.
    intro e
    change e ∈ (List.finRange vs.length).flatMap (fun i => (seg i).edges) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨i, _, hei⟩
      exact ⟨i.1, i.2, ((hseg i).2.2.2.2.2.2 e).mp hei⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨⟨i, hi⟩, List.mem_finRange _, ((hseg ⟨i, hi⟩).2.2.2.2.2.2 e).mpr he⟩

/-- Two vertex-disjoint elementary paths in `H` lift via `Subdivision.liftElemPath` to
vertex-disjoint paths in `G`. -/
lemma liftElemPath_disjoint {H : SimpleGraph ℕ} {VH : Finset ℕ} {G : Graph}
    (S : Subdivision H VH G) {vs₁ vs₂ : List ℕ}
    (hne₁ : vs₁ ≠ []) (hmem₁ : ∀ u ∈ vs₁, u ∈ VH) (hnd₁ : vs₁.Nodup)
    (hadj₁ : ∀ i : ℕ, (hi : i + 1 < vs₁.length) → H.Adj (vs₁[i]'(by omega)) (vs₁[i + 1]'hi))
    (hne₂ : vs₂ ≠ []) (hmem₂ : ∀ u ∈ vs₂, u ∈ VH) (hnd₂ : vs₂.Nodup)
    (hadj₂ : ∀ i : ℕ, (hi : i + 1 < vs₂.length) → H.Adj (vs₂[i]'(by omega)) (vs₂[i + 1]'hi))
    (hdisj : ∀ u ∈ vs₁, u ∉ vs₂) :
    Disjoint {v | v ∈ (S.liftElemPath vs₁).verts} {v | v ∈ (S.liftElemPath vs₂).verts} := by
  have h1 := (S.liftElemPath_spec vs₁ hne₁ hmem₁ hnd₁ hadj₁).2.2.2.1
  have h2 := (S.liftElemPath_spec vs₂ hne₂ hmem₂ hnd₂ hadj₂).2.2.2.1
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  change x ∈ (S.liftElemPath vs₁).verts at hx₁
  change x ∈ (S.liftElemPath vs₂).verts at hx₂
  rw [h1] at hx₁; rw [h2] at hx₂
  rcases hx₁ with ⟨u₁, hu₁, rfl⟩ | ⟨i₁, hi₁, hm₁⟩
  · rcases hx₂ with ⟨u₂, hu₂, heq⟩ | ⟨i₂, hi₂, hm₂⟩
    · exact hdisj u₁ hu₁ ((S.vertMap_inj _ (hmem₁ u₁ hu₁) _ (hmem₂ u₂ hu₂) heq) ▸ hu₂)
    · rcases subdiv_vertMap_on_edgePath_eq_ends S (hmem₂ _ (List.getElem_mem _)) (hmem₂ _ (List.getElem_mem hi₂))
          (hadj₂ i₂ hi₂) (hmem₁ u₁ hu₁) hm₂ with h | h
      · exact hdisj u₁ hu₁ (h ▸ List.getElem_mem _)
      · exact hdisj u₁ hu₁ (h ▸ List.getElem_mem _)
  · rcases hx₂ with ⟨u₂, hu₂, rfl⟩ | ⟨i₂, hi₂, hm₂⟩
    · rcases subdiv_vertMap_on_edgePath_eq_ends S (hmem₁ _ (List.getElem_mem _)) (hmem₁ _ (List.getElem_mem hi₁))
          (hadj₁ i₁ hi₁) (hmem₂ u₂ hu₂) hm₁ with h | h
      · exact hdisj _ (List.getElem_mem _) (h ▸ hu₂)
      · exact hdisj _ (List.getElem_mem _) (h ▸ hu₂)
    · set a₁ := vs₁[i₁]'(by omega); set b₁ := vs₁[i₁ + 1]'hi₁
      set a₂ := vs₂[i₂]'(by omega); set b₂ := vs₂[i₂ + 1]'hi₂
      have ha₁ := hmem₁ a₁ (List.getElem_mem _); have hb₁ := hmem₁ b₁ (List.getElem_mem _)
      have ha₂ := hmem₂ a₂ (List.getElem_mem _); have hb₂ := hmem₂ b₂ (List.getElem_mem _)
      by_cases hxa : x = S.vertMap a₁
      · subst hxa
        rcases subdiv_vertMap_on_edgePath_eq_ends S ha₂ hb₂ (hadj₂ i₂ hi₂) ha₁ hm₂ with h | h
        · exact hdisj a₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
        · exact hdisj a₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
      · by_cases hxb : x = S.vertMap b₁
        · subst hxb
          rcases subdiv_vertMap_on_edgePath_eq_ends S ha₂ hb₂ (hadj₂ i₂ hi₂) hb₁ hm₂ with h | h
          · exact hdisj b₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
          · exact hdisj b₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
        · have hP₁ := S.edgePath_valid a₁ ha₁ b₁ hb₁ (hadj₁ i₁ hi₁)
          have hnf : x ≠ (S.edgePath s(a₁, b₁)).first := by
            rcases hP₁.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
          have hnl : x ≠ (S.edgePath s(a₁, b₁)).last := by
            rcases hP₁.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
          rcases List.mem_iff_getElem.mp hm₁ with ⟨k, hk, hget⟩
          have hk0 : 0 < k := by
            by_contra h0; have hk0' : k = 0 := by omega
            exact hnf (by rw [← path_verts_getElem_zero hP₁.1.1, ← hget]; simp only [hk0'])
          have hkl : k + 1 < (S.edgePath s(a₁, b₁)).verts.length := by
            by_contra hge; have hkeq : k = (S.edgePath s(a₁, b₁)).verts.length - 1 := by omega
            exact hnl (by rw [← hget, ← path_verts_getElem_last hP₁.1.1]; simp only [hkeq])
          have hxin : x ∈ (S.edgePath s(a₁, b₁)).inner := by
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]
            have : k - 1 + 1 = k := by omega
            simpa [this] using hget
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun hs => by
            rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩
            · exact hdisj a₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
            · exact hdisj a₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
          exact S.edgePath_disjoint a₁ ha₁ b₁ hb₁ (hadj₁ i₁ hi₁) a₂ ha₂ b₂ hb₂ (hadj₂ i₂ hi₂) hne_s x hxin hm₂

end Subdivision

end

/-! ## Wall layers, row subpaths, corner linkage, and proper subwall restriction -/

@[expose] public section

namespace Wall

/-- The `ℓ`-th concentric layer cycle of an odd `h × h` wall `W` in `G` (`2 * ℓ + 2 < h`). -/
def layerCycle {G : Graph} {h : ℕ} (W : Wall G h h) (ℓ : ℕ) : Cycle :=
  W.subdiv.liftElemCycle (elemWallLayerVerts h ℓ)

/-- Leftward horizontal subpath of row `r` in `W` from grid column `jHi` down to `jLo`
(`jLo ≤ jHi`). -/
def rowSubpathLeft {G : Graph} {h w : ℕ} (W : Wall G h w) (r jHi jLo : ℕ) : Path :=
  W.subdiv.liftElemPath ((List.range (jHi - jLo + 1)).map fun k => gridVertex (2 * w) r (jHi - k))

/-- Restrict a `H × H` wall `W` in `G` to the top-left `Q × Q` proper subwall (`3 ≤ Q ≤ H`,
`Q` odd). -/
def properSubwallAt {G : Graph} {H Q : ℕ} (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H)
    (W : Wall G H H) : Wall G Q Q :=
  let liftV (u : ℕ) : ℕ := gridVertex (2 * H) (u / (2 * Q)) (u % (2 * Q))
  have hQmod : Q % 2 = 1 := by rcases hQodd with ⟨m, rfl⟩; omega
  have hlift_coord : ∀ i j, i < Q → j < 2 * Q → isElemWallCorner Q Q i j = false →
      liftV (gridVertex (2 * Q) i j) = gridVertex (2 * H) i j ∧
      isElemWallCorner H H i j = false := by
    intro i j hi hj hc
    have hcH : isElemWallCorner H H i j = false := by
      rw [isElemWallCorner_eq_false_iff] at hc ⊢
      refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · subst h1; exact hc.1 ⟨rfl, by omega⟩
      · split_ifs at h2 with hHe
        · omega
        · have hQH' : Q = H := by omega
          subst hQH'; exact hc.2 ⟨h1, by rw [if_neg (by omega)]; exact h2⟩
    exact ⟨by dsimp only [liftV]; rw [gridVertex_div hj, gridVertex_mod hj], hcH⟩
  have hlift_v : ∀ w ∈ elemWallVerts Q Q, liftV w ∈ elemWallVerts H H := by
    intro w hw
    obtain ⟨i, j, rfl, hi, hj, hc⟩ := mem_elemWallVerts_iff.mp hw
    obtain ⟨hl, hcH⟩ := hlift_coord i j hi hj hc
    rw [hl]; exact gridVertex_mem_elemWallVerts (by omega) (by omega) hcH
  have hlift_inj : ∀ a ∈ elemWallVerts Q Q, ∀ b ∈ elemWallVerts Q Q, liftV a = liftV b → a = b := by
    intro a ha b hb hab
    obtain ⟨i₁, j₁, rfl, hi₁, hj₁, hc₁⟩ := mem_elemWallVerts_iff.mp ha
    obtain ⟨i₂, j₂, rfl, hi₂, hj₂, hc₂⟩ := mem_elemWallVerts_iff.mp hb
    rw [(hlift_coord i₁ j₁ hi₁ hj₁ hc₁).1, (hlift_coord i₂ j₂ hi₂ hj₂ hc₂).1] at hab
    obtain ⟨rfl, rfl⟩ := gridVertex_inj (by omega) (by omega) hab; rfl
  have hlift_adj : ∀ a b, (elemWallAdj Q Q).Adj a b → (elemWallAdj H H).Adj (liftV a) (liftV b) := by
    rintro a b ⟨i₁, j₁, i₂, j₂, rfl, rfl, hedge⟩
    obtain ⟨hi₁, hj₁, hi₂, hj₂, hc₁, hc₂, hdir⟩ := hedge
    obtain ⟨hl1, hc1H⟩ := hlift_coord i₁ j₁ hi₁ hj₁ hc₁
    obtain ⟨hl2, hc2H⟩ := hlift_coord i₂ j₂ hi₂ hj₂ hc₂
    rw [hl1, hl2]
    exact ⟨i₁, j₁, i₂, j₂, rfl, rfl, by omega, by omega, by omega, by omega, hc1H, hc2H, hdir⟩
  let sub : Subdivision (elemWallAdj Q Q) (elemWallVerts Q Q) G :=
    { vertMap := fun u => W.subdiv.vertMap (liftV u)
      edgePath := Sym2.lift ⟨fun u v => W.subdiv.edgePath s(liftV u, liftV v),
        fun u v => congrArg W.subdiv.edgePath Sym2.eq_swap⟩
      vertMap_lt := fun u hu => W.subdiv.vertMap_lt _ (hlift_v u hu)
      vertMap_inj := fun u hu v hv heq =>
        hlift_inj u hu v hv (W.subdiv.vertMap_inj _ (hlift_v u hu) _ (hlift_v v hv) heq)
      edgePath_valid := fun u hu v hv hadj => by
        simpa only [Sym2.lift_mk] using
          W.subdiv.edgePath_valid _ (hlift_v u hu) _ (hlift_v v hv) (hlift_adj u v hadj)
      edgePath_disjoint := fun u₁ hu₁ v₁ hv₁ h1 u₂ hu₂ v₂ hv₂ h2 hne x hx => by
        have hne' : s(liftV u₁, liftV v₁) ≠ s(liftV u₂, liftV v₂) := fun hs =>
          hne (Sym2.eq_iff.mpr ((Sym2.eq_iff.mp hs).imp
            (fun ⟨a, b⟩ => ⟨hlift_inj _ hu₁ _ hu₂ a, hlift_inj _ hv₁ _ hv₂ b⟩)
            (fun ⟨a, b⟩ => ⟨hlift_inj _ hu₁ _ hv₂ a, hlift_inj _ hv₁ _ hu₂ b⟩)))
        exact W.subdiv.edgePath_disjoint _ (hlift_v _ hu₁) _ (hlift_v _ hv₁) (hlift_adj _ _ h1)
          _ (hlift_v _ hu₂) _ (hlift_v _ hv₂) (hlift_adj _ _ h2) hne' x hx
      inner_disjoint_verts := fun u hu v hv hadj w hw hx =>
        W.subdiv.inner_disjoint_verts _ (hlift_v _ hu) _ (hlift_v _ hv) (hlift_adj _ _ hadj) _ (hlift_v _ hw) hx }
  have hcyc := sub.liftElemCycle_spec (elemWallLayerVerts Q 0)
    (by rw [elemWallLayerVerts, List.length_map, elemWallLayerCoords_length (by omega)]; omega)
    (fun u hu => elemWallLayerVerts_mem_verts hQodd (by omega) hu)
    (elemWallLayerVerts_nodup hQodd (by omega))
    (fun i hi => elemWallLayerVerts_adj hQodd (by omega) i hi)
  { subdiv := sub
    outerBoundary := sub.liftElemCycle (elemWallLayerVerts Q 0)
    outerBoundary_valid := hcyc.1
    outerBoundary_verts := fun v hv => by
      rw [hcyc.2.1] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨i, hi, hmem⟩
      · exact Or.inl ⟨u, elemWallLayerVerts_mem_verts hQodd (by omega) hu, rfl⟩
      · exact Or.inr ⟨_, elemWallLayerVerts_mem_verts hQodd (by omega) (List.getElem_mem hi),
          _, elemWallLayerVerts_mem_verts hQodd (by omega) (List.getElem_mem (Nat.mod_lt _ (by omega))),
          elemWallLayerVerts_adj hQodd (by omega) i hi, hmem⟩
    pegs_on_boundary := fun v hv => by
      rw [hcyc.2.1]
      exact Or.inl ⟨v, mem_elemWallLayerVerts_zero_of_outerBoundary hQodd hQ3 hv.1, rfl⟩ }

lemma layerCycle_spec {G : Graph} {h : ℕ} (hodd : Odd h) {ℓ : ℕ} (hl : 2 * ℓ + 2 < h)
    (W : Wall G h h) :
    (W.layerCycle ℓ).IsCycleIn G ∧
    (∀ x, x ∈ (W.layerCycle ℓ).verts ↔
      (∃ u ∈ elemWallLayerVerts h ℓ, x = W.subdiv.vertMap u) ∨
      ∃ i : ℕ, ∃ hi : i < (elemWallLayerVerts h ℓ).length,
        x ∈ (W.subdiv.edgePath s((elemWallLayerVerts h ℓ)[i]'hi,
          (elemWallLayerVerts h ℓ)[(i + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (by omega)))).verts) ∧
    (∀ e, e ∈ (W.layerCycle ℓ).edges ↔
      ∃ i : ℕ, ∃ hi : i < (elemWallLayerVerts h ℓ).length,
        e ∈ (W.subdiv.edgePath s((elemWallLayerVerts h ℓ)[i]'hi,
          (elemWallLayerVerts h ℓ)[(i + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (by omega)))).edges) :=
  W.subdiv.liftElemCycle_spec (elemWallLayerVerts h ℓ)
    (by rw [elemWallLayerVerts, List.length_map, elemWallLayerCoords_length hl]; omega)
    (fun u hu => elemWallLayerVerts_mem_verts hodd hl hu)
    (elemWallLayerVerts_nodup hodd hl)
    (fun i hi => elemWallLayerVerts_adj hodd hl i hi)

lemma layerCycle_verts_subset {G : Graph} {h : ℕ} (hodd : Odd h) {ℓ : ℕ} (hl : 2 * ℓ + 2 < h)
    (W : Wall G h h) {x : ℕ} (hx : x ∈ (W.layerCycle ℓ).verts) : x ∈ W.verts := by
  rw [(W.layerCycle_spec hodd hl).2.1] at hx
  rcases hx with ⟨u, hu, rfl⟩ | ⟨i, hi, hm⟩
  · exact Or.inl ⟨u, elemWallLayerVerts_mem_verts hodd hl hu, rfl⟩
  · exact Or.inr ⟨_, elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hi),
      _, elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem (Nat.mod_lt _ (by omega))),
      elemWallLayerVerts_adj hodd hl i hi, hm⟩

lemma layerCycle_disjoint {G : Graph} {h : ℕ} (hodd : Odd h) {ℓ₁ ℓ₂ : ℕ}
    (hl₁ : 2 * ℓ₁ + 2 < h) (hl₂ : 2 * ℓ₂ + 2 < h) (hne : ℓ₁ ≠ ℓ₂) (W : Wall G h h) :
    Disjoint {v | v ∈ (W.layerCycle ℓ₁).verts} {v | v ∈ (W.layerCycle ℓ₂).verts} := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (W.layerCycle_spec hodd hl₁).2.1 x |>.mp hx₁
  have h2 := (W.layerCycle_spec hodd hl₂).2.1 x |>.mp hx₂
  have hv1 : ∀ {v}, v ∈ elemWallLayerVerts h ℓ₁ → v ∈ elemWallVerts h h :=
    elemWallLayerVerts_mem_verts hodd hl₁
  have hv2 : ∀ {v}, v ∈ elemWallLayerVerts h ℓ₂ → v ∈ elemWallVerts h h :=
    elemWallLayerVerts_mem_verts hodd hl₂
  have hdisj := elemWallLayerVerts_disjoint hodd hl₁ hl₂ hne
  rcases h1 with ⟨u₁, hu₁, rfl⟩ | ⟨i₁, hi₁, hm₁⟩
  · rcases h2 with ⟨u₂, hu₂, heq⟩ | ⟨i₂, hi₂, hm₂⟩
    · exact hdisj u₁ hu₁ ((W.subdiv.vertMap_inj _ (hv1 hu₁) _ (hv2 hu₂) heq) ▸ hu₂)
    · rcases subdiv_vertMap_on_edgePath_eq_ends W.subdiv (hv2 (List.getElem_mem hi₂))
          (hv2 (List.getElem_mem (Nat.mod_lt _ (by omega))))
          (elemWallLayerVerts_adj hodd hl₂ i₂ hi₂) (hv1 hu₁) hm₂ with h | h
      · exact hdisj u₁ hu₁ (h ▸ List.getElem_mem hi₂)
      · exact hdisj u₁ hu₁ (h ▸ List.getElem_mem _)
  · rcases h2 with ⟨u₂, hu₂, rfl⟩ | ⟨i₂, hi₂, hm₂⟩
    · rcases subdiv_vertMap_on_edgePath_eq_ends W.subdiv (hv1 (List.getElem_mem hi₁))
          (hv1 (List.getElem_mem (Nat.mod_lt _ (by omega))))
          (elemWallLayerVerts_adj hodd hl₁ i₁ hi₁) (hv2 hu₂) hm₁ with h | h
      · exact hdisj _ (List.getElem_mem hi₁) (h ▸ hu₂)
      · exact hdisj _ (List.getElem_mem _) (h ▸ hu₂)
    · set a₁ := (elemWallLayerVerts h ℓ₁)[i₁]'hi₁
      set b₁ := (elemWallLayerVerts h ℓ₁)[(i₁ + 1) % (elemWallLayerVerts h ℓ₁).length]'(Nat.mod_lt _ (by omega))
      set a₂ := (elemWallLayerVerts h ℓ₂)[i₂]'hi₂
      set b₂ := (elemWallLayerVerts h ℓ₂)[(i₂ + 1) % (elemWallLayerVerts h ℓ₂).length]'(Nat.mod_lt _ (by omega))
      have ha₁ : a₁ ∈ elemWallVerts h h := hv1 (List.getElem_mem hi₁)
      have hb₁ : b₁ ∈ elemWallVerts h h := hv1 (List.getElem_mem _)
      have ha₂ : a₂ ∈ elemWallVerts h h := hv2 (List.getElem_mem hi₂)
      have hb₂ : b₂ ∈ elemWallVerts h h := hv2 (List.getElem_mem _)
      have hadj₁ : (elemWallAdj h h).Adj a₁ b₁ := elemWallLayerVerts_adj hodd hl₁ i₁ hi₁
      have hadj₂ : (elemWallAdj h h).Adj a₂ b₂ := elemWallLayerVerts_adj hodd hl₂ i₂ hi₂
      by_cases hxa : x = W.subdiv.vertMap a₁
      · subst hxa
        rcases subdiv_vertMap_on_edgePath_eq_ends W.subdiv ha₂ hb₂ hadj₂ ha₁ hm₂ with h | h
        · exact hdisj a₁ (List.getElem_mem hi₁) (h ▸ List.getElem_mem hi₂)
        · exact hdisj a₁ (List.getElem_mem hi₁) (h ▸ List.getElem_mem _)
      · by_cases hxb : x = W.subdiv.vertMap b₁
        · subst hxb
          rcases subdiv_vertMap_on_edgePath_eq_ends W.subdiv ha₂ hb₂ hadj₂ hb₁ hm₂ with h | h
          · exact hdisj b₁ (List.getElem_mem _) (h ▸ List.getElem_mem hi₂)
          · exact hdisj b₁ (List.getElem_mem _) (h ▸ List.getElem_mem _)
        · have hP₁ := W.subdiv.edgePath_valid a₁ ha₁ b₁ hb₁ hadj₁
          have hnf : x ≠ (W.subdiv.edgePath s(a₁, b₁)).first := by
            rcases hP₁.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
          have hnl : x ≠ (W.subdiv.edgePath s(a₁, b₁)).last := by
            rcases hP₁.2 with ⟨_, hl⟩ | ⟨_, hl⟩ <;> rw [hl] <;> assumption
          rcases List.mem_iff_getElem.mp hm₁ with ⟨k, hk, hget⟩
          have hk0 : 0 < k := by
            by_contra h0; have hk0' : k = 0 := by omega
            exact hnf (by rw [← path_verts_getElem_zero hP₁.1.1, ← hget]; simp only [hk0'])
          have hkl : k + 1 < (W.subdiv.edgePath s(a₁, b₁)).verts.length := by
            by_contra hge; have hkeq : k = (W.subdiv.edgePath s(a₁, b₁)).verts.length - 1 := by omega
            exact hnl (by rw [← hget, ← path_verts_getElem_last hP₁.1.1]; simp only [hkeq])
          have hxin : x ∈ (W.subdiv.edgePath s(a₁, b₁)).inner := by
            unfold Path.inner; rw [List.mem_iff_getElem]
            refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
            rw [List.getElem_dropLast, List.getElem_tail]
            have : k - 1 + 1 = k := by omega
            simpa [this] using hget
          have hne_s : s(a₁, b₁) ≠ s(a₂, b₂) := fun hs => by
            rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩
            · exact hdisj a₁ (List.getElem_mem hi₁) (h ▸ List.getElem_mem hi₂)
            · exact hdisj a₁ (List.getElem_mem hi₁) (h ▸ List.getElem_mem _)
          exact W.subdiv.edgePath_disjoint a₁ ha₁ b₁ hb₁ hadj₁ a₂ ha₂ b₂ hb₂ hadj₂ hne_s x hxin hm₂

/-- Lift a wall cycle whose vertices lie in `W.compassVerts` into `W.compassGraph` with the same
vertex list (preserving exact vertex order and simple-cycle validity). -/
lemma cycle_to_compassGraph {G : Graph} {h r : ℕ} (hh : 2 ≤ h) (hr : 2 ≤ r) (W : Wall G h r)
    {C : Cycle} (hC : C.IsCycleIn G) (hsub : ∀ v ∈ C.verts, v ∈ W.compassVerts) :
    ∃ C' : Cycle, C'.verts = C.verts ∧ C'.IsCycleIn W.compassGraph := by
  classical
  have hfilter_map : ∀ j : Fin G.m,
      (G.edge j).1 ∈ W.compassVerts → (G.edge j).2 ∈ W.compassVerts →
      ∃ k : Fin W.compassGraph.m,
        W.compassGraph.edge k = G.edge j ∧
        k.1 = (((List.finRange G.m).take j.1).filterMap fun i =>
          if decide ((G.edge i).1 ∈ W.compassVerts ∧ (G.edge i).2 ∈ W.compassVerts) then
            some (G.edge i) else none).length := by
    intro j h1 h2
    let p : Fin G.m → Option (ℕ × ℕ) := fun i =>
      if decide ((G.edge i).1 ∈ W.compassVerts ∧ (G.edge i).2 ∈ W.compassVerts) then
        some (G.edge i) else none
    have hsplit : List.finRange G.m =
        (List.finRange G.m).take j.1 ++ j :: (List.finRange G.m).drop (j.1 + 1) :=
      list_finRange_split G.m j
    have hpj : p j = some (G.edge j) := by simp [p, h1, h2]
    have hfilt : W.compassGraph.edges =
        ((List.finRange G.m).take j.1).filterMap p ++
        G.edge j :: ((List.finRange G.m).drop (j.1 + 1)).filterMap p := by
      unfold compassGraph
      change (List.finRange G.m).filterMap p = _
      conv_lhs => rw [hsplit]
      rw [List.filterMap_append, List.filterMap_cons_some hpj]
    let k := (((List.finRange G.m).take j.1).filterMap p).length
    have hk : k < W.compassGraph.m := by
      change k < W.compassGraph.edges.length
      rw [hfilt, List.length_append, List.length_cons]; omega
    refine ⟨⟨k, hk⟩, ?_, rfl⟩
    change W.compassGraph.edges[k]'hk = G.edge j
    have hk_sub : k - (((List.finRange G.m).take j.1).filterMap p).length = 0 := Nat.sub_self _
    simp only [hfilt, List.getElem_append_right (le_refl k), hk_sub, List.getElem_cons_zero]
  have hstrict : ∀ (j₁ j₂ : Fin G.m), j₁.1 < j₂.1 →
      (G.edge j₁).1 ∈ W.compassVerts → (G.edge j₁).2 ∈ W.compassVerts →
      (((List.finRange G.m).take j₁.1).filterMap fun i =>
        if decide ((G.edge i).1 ∈ W.compassVerts ∧ (G.edge i).2 ∈ W.compassVerts) then
          some (G.edge i) else none).length <
      (((List.finRange G.m).take j₂.1).filterMap fun i =>
        if decide ((G.edge i).1 ∈ W.compassVerts ∧ (G.edge i).2 ∈ W.compassVerts) then
          some (G.edge i) else none).length := by
    intro j₁ j₂ hlt h1 h2
    let p : Fin G.m → Option (ℕ × ℕ) := fun i =>
      if decide ((G.edge i).1 ∈ W.compassVerts ∧ (G.edge i).2 ∈ W.compassVerts) then
        some (G.edge i) else none
    have hsplit : (List.finRange G.m).take j₂.1 =
        (List.finRange G.m).take j₁.1 ++ j₁ :: ((List.finRange G.m).drop (j₁.1 + 1)).take (j₂.1 - (j₁.1 + 1)) := by
      have h1' : (List.finRange G.m).take j₂.1 =
          ((List.finRange G.m).take j₁.1 ++ j₁ :: (List.finRange G.m).drop (j₁.1 + 1)).take j₂.1 := by
        rw [← list_finRange_split G.m j₁]
      rw [h1', List.take_append]
      have hl : ((List.finRange G.m).take j₁.1).length = j₁.1 := by
        rw [List.length_take, List.length_finRange]; omega
      rw [hl, List.take_of_length_le (by omega)]
      congr 1
      have hsub' : j₂.1 - j₁.1 = (j₂.1 - (j₁.1 + 1)) + 1 := by omega
      rw [hsub', List.take_succ_cons]
    have hp1 : p j₁ = some (G.edge j₁) := by simp [p, h1, h2]
    change (((List.finRange G.m).take j₁.1).filterMap p).length <
      (((List.finRange G.m).take j₂.1).filterMap p).length
    rw [hsplit, List.filterMap_append, List.filterMap_cons_some hp1, List.length_append, List.length_cons]
    omega
  have hok : ∀ i : Fin C.edges.length,
      let j : Fin G.m := ⟨C.edges[i], hC.edge_lt i⟩
      (G.edge j).1 ∈ W.compassVerts ∧ (G.edge j).2 ∈ W.compassVerts := by
    intro i
    have hj := hC.edge_joins i
    have hi_v : i.1 < C.verts.length := by rw [← hC.2.1]; exact i.2
    have hv1 := hsub _ (List.getElem_mem hi_v)
    have hv2 := hsub _ (List.getElem_mem (Nat.mod_lt (i.1 + 1) hC.1))
    rcases hj with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨a.symm ▸ hv1, b.symm ▸ hv2⟩
    · exact ⟨a.symm ▸ hv2, b.symm ▸ hv1⟩
  let newE : Fin C.edges.length → ℕ := fun i =>
    let j : Fin G.m := ⟨C.edges[i], hC.edge_lt i⟩
    (hfilter_map j (hok i).1 (hok i).2).choose.1
  refine ⟨⟨C.verts, List.ofFn newE⟩, rfl, hC.1, by simp [hC.2.1], hC.2.2.1, ?_,
    fun v hv => W.compassVerts_lt hh hr (hsub v hv), ?_⟩
  · rw [List.nodup_ofFn]
    intro i₁ i₂ heq
    let j₁ : Fin G.m := ⟨C.edges[i₁], hC.edge_lt i₁⟩
    let j₂ : Fin G.m := ⟨C.edges[i₂], hC.edge_lt i₂⟩
    have hs1 := (hfilter_map j₁ (hok i₁).1 (hok i₁).2).choose_spec.2
    have hs2 := (hfilter_map j₂ (hok i₂).1 (hok i₂).2).choose_spec.2
    have heq' : (hfilter_map j₁ (hok i₁).1 (hok i₁).2).choose.1 =
        (hfilter_map j₂ (hok i₂).1 (hok i₂).2).choose.1 := heq
    have hjeq : j₁ = j₂ := by
      by_contra hne
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | he | hlt
      · have := hstrict j₁ j₂ hlt (hok i₁).1 (hok i₁).2; omega
      · exact hne (Fin.ext he)
      · have := hstrict j₂ j₁ hlt (hok i₂).1 (hok i₂).2; omega
    have hval : C.edges[i₁.1] = C.edges[i₂.1] := congrArg Fin.val hjeq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.2.2.1).mp hval)
  · intro ⟨i, hi⟩
    have hi' : i < C.edges.length := by simpa using hi
    let j : Fin G.m := ⟨C.edges[i]'hi', hC.edge_lt ⟨i, hi'⟩⟩
    have hspec := (hfilter_map j (hok ⟨i, hi'⟩).1 (hok ⟨i, hi'⟩).2).choose_spec
    have hk_lt : (List.ofFn newE)[i]'hi < W.compassGraph.m := by
      simp only [List.getElem_ofFn, newE]
      exact (hfilter_map j (hok ⟨i, hi'⟩).1 (hok ⟨i, hi'⟩).2).choose.2
    refine ⟨hk_lt, ?_⟩
    have hge : W.compassGraph.edge ⟨(List.ofFn newE)[i]'hi, hk_lt⟩ = G.edge j := by
      have hidx : (⟨(List.ofFn newE)[i]'hi, hk_lt⟩ : Fin W.compassGraph.m) =
          (hfilter_map j (hok ⟨i, hi'⟩).1 (hok ⟨i, hi'⟩).2).choose := by
        apply Fin.ext; simp [List.getElem_ofFn, newE]
      rw [hidx]; exact hspec.1
    change Joins (W.compassGraph.edge ⟨(List.ofFn newE)[i]'hi, hk_lt⟩) _ _
    rw [hge]
    exact (hC.2.2.2.2.2 ⟨i, hi'⟩).choose_spec

/-- Every leftward horizontal subpath `W.rowSubpathLeft r jHi jLo` in an interior row `0 < r < h - 1`
is a valid simple path in `G` (contained in `W.rowVerts r` and hence in `W.compassVerts`). -/
lemma rowSubpathLeft_spec {G : Graph} {h w : ℕ} {r jHi jLo : ℕ}
    (hr0 : 0 < r) (hrh : r + 1 < h) (hlo : jLo ≤ jHi) (hhi : jHi < 2 * w) (W : Wall G h w) :
    let P := W.rowSubpathLeft r jHi jLo
    P.IsPathIn G {x | x < G.n} {e | e < G.m} ∧
    P.first = W.subdiv.vertMap (gridVertex (2 * w) r jHi) ∧
    P.last = W.subdiv.vertMap (gridVertex (2 * w) r jLo) ∧
    (∀ x ∈ P.verts, x ∈ W.rowVerts r) ∧
    (∀ x, x ∈ P.verts ↔
      (∃ j, jLo ≤ j ∧ j ≤ jHi ∧ x = W.subdiv.vertMap (gridVertex (2 * w) r j)) ∨
      ∃ j, jLo ≤ j ∧ j < jHi ∧
        x ∈ (W.subdiv.edgePath s(gridVertex (2 * w) r (j + 1), gridVertex (2 * w) r j)).verts) := by
  let vs := (List.range (jHi - jLo + 1)).map fun k => gridVertex (2 * w) r (jHi - k)
  have hnc : ∀ j < 2 * w, isElemWallCorner h w r j = false := fun j _ => by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨_, _⟩ => by omega, fun ⟨_, _⟩ => by omega⟩
  have hspec := W.subdiv.liftElemPath_spec vs (by simp [vs])
    (fun u hu => by
      simp only [vs, List.mem_map, List.mem_range] at hu
      rcases hu with ⟨k, hk, rfl⟩
      exact gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc _ (by omega)))
    (List.nodup_range.map_on fun a ha b hb hab => by
      simp only [List.mem_range] at ha hb
      have := (gridVertex_inj (by omega) (by omega) hab).2; omega)
    (fun i hi => by
      simp only [vs, List.length_map, List.length_range] at hi
      simp only [vs, List.getElem_map, List.getElem_range]
      exact ⟨r, jHi - i, r, jHi - (i + 1), rfl, rfl, by omega, by omega, by omega, by omega,
        hnc _ (by omega), hnc _ (by omega), Or.inl ⟨rfl, Or.inr (by omega)⟩⟩)
  dsimp only [Wall.rowSubpathLeft]
  refine ⟨hspec.1, ?_, ?_, ?_, ?_⟩
  · simpa [vs] using hspec.2.1
  · have hlast := hspec.2.2.1
    simp only [vs, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hlast
    have hsub : jHi - (jHi - jLo + 1 - 1) = jLo := by omega
    rw [hsub] at hlast; exact hlast
  · intro x hx
    rw [hspec.2.2.2.1] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨i, hi, hm⟩
    · simp only [vs, List.mem_map, List.mem_range] at hu
      rcases hu with ⟨k, hk, rfl⟩
      exact Or.inl ⟨_, mem_elemWallRow_iff.mpr ⟨jHi - k, rfl, by omega, hnc _ (by omega)⟩, rfl⟩
    · simp only [vs, List.length_map, List.length_range] at hi
      simp only [vs, List.getElem_map, List.getElem_range] at hm
      exact Or.inr ⟨_, mem_elemWallRow_iff.mpr ⟨jHi - i, rfl, by omega, hnc _ (by omega)⟩,
        _, mem_elemWallRow_iff.mpr ⟨jHi - (i + 1), rfl, by omega, hnc _ (by omega)⟩,
        ⟨r, jHi - i, r, jHi - (i + 1), rfl, rfl, by omega, by omega, by omega, by omega,
          hnc _ (by omega), hnc _ (by omega), Or.inl ⟨rfl, Or.inr (by omega)⟩⟩, hm⟩
  · intro x
    rw [hspec.2.2.2.1]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨i, hi, hm⟩)
      · simp only [vs, List.mem_map, List.mem_range] at hu
        rcases hu with ⟨k, hk, rfl⟩
        exact Or.inl ⟨jHi - k, by omega, by omega, rfl⟩
      · simp only [vs, List.length_map, List.length_range] at hi
        simp only [vs, List.getElem_map, List.getElem_range] at hm
        refine Or.inr ⟨jHi - (i + 1), by omega, by omega, ?_⟩
        have heq : jHi - (i + 1) + 1 = jHi - i := by omega
        rwa [heq]
    · rintro (⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, hm⟩)
      · exact Or.inl ⟨gridVertex (2 * w) r j,
          by simp only [vs, List.mem_map, List.mem_range]; exact ⟨jHi - j, by omega, by congr 1; omega⟩, rfl⟩
      · refine Or.inr ⟨jHi - (j + 1), by simp [vs]; omega, ?_⟩
        simp only [vs, List.getElem_map, List.getElem_range]
        have h1 : jHi - (jHi - (j + 1)) = j + 1 := by omega
        have h2 : jHi - (jHi - (j + 1) + 1) = j := by omega
        rwa [h1, h2]

/-- In an odd `h × h` wall `W`, for `2 * ℓ + 2 < h` and `ℓ < r < h - 1 - ℓ`, any vertex shared
between `W.rowSubpathLeft r jHi jLo` (with `jLo ≤ 2 * ℓ`, `2 * ℓ + 1 ≤ jHi < 2 * (h - 1 - ℓ)`) and
`W.layerCycle ℓ` lies on the single subdivided horizontal edge
`W.subdiv.edgePath s((r, 2*ℓ+1), (r, 2*ℓ))`. -/
lemma rowSubpathLeft_inter_layerCycle {G : Graph} {h ℓ r jHi jLo : ℕ}
    (hodd : Odd h) (hl : 2 * ℓ + 2 < h) (hr1 : ℓ < r) (hr2 : r < h - 1 - ℓ)
    (hlo : jLo ≤ 2 * ℓ) (hhi1 : 2 * ℓ + 1 ≤ jHi) (hhi2 : jHi < 2 * (h - 1 - ℓ))
    (W : Wall G h h) {x : ℕ}
    (hxR : x ∈ (W.rowSubpathLeft r jHi jLo).verts)
    (hxL : x ∈ (W.layerCycle ℓ).verts) :
    x ∈ (W.subdiv.edgePath s(gridVertex (2 * h) r (2 * ℓ + 1), gridVertex (2 * h) r (2 * ℓ))).verts := by
  have hr2' : r + 1 + ℓ < h := by omega
  have hhi2' : jHi + 2 + 2 * ℓ < 2 * h := by omega
  clear hr2 hhi2
  have hnc : ∀ j < 2 * h, isElemWallCorner h h r j = false := fun j _ => by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨_, _⟩ => by omega, fun ⟨_, _⟩ => by omega⟩
  have hR := (W.rowSubpathLeft_spec (by omega) (by omega) (by omega) (by omega)).2.2.2.2 x |>.mp hxR
  have hL := (W.layerCycle_spec hodd hl).2.1 x |>.mp hxL
  have hcoord_of_layer : ∀ u ∈ elemWallLayerVerts h ℓ,
      ∀ j, jLo ≤ j → j ≤ jHi → u = gridVertex (2 * h) r j → j = 2 * ℓ ∨ j = 2 * ℓ + 1 := by
    intro u hu j _ _ heq
    simp only [elemWallLayerVerts, List.mem_map] at hu
    rcases hu with ⟨⟨i', j'⟩, hm, rfl⟩
    have hc := elemWallLayerCoords_not_corner hodd hl hm
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hc.2.1 (by omega) heq
    omega
  have hr_lt : r < h := by omega
  have h2l_lt : 2 * ℓ + 1 < 2 * h := by omega
  have h2l0_lt : 2 * ℓ < 2 * h := by omega
  have hadj_target : (elemWallAdj h h).Adj (gridVertex (2 * h) r (2 * ℓ + 1)) (gridVertex (2 * h) r (2 * ℓ)) :=
    ⟨r, 2 * ℓ + 1, r, 2 * ℓ, rfl, rfl, hr_lt, h2l_lt, hr_lt, h2l0_lt,
      hnc _ h2l_lt, hnc _ h2l0_lt, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  have hends_target :
      W.subdiv.vertMap (gridVertex (2 * h) r (2 * ℓ + 1)) ∈
        (W.subdiv.edgePath s(gridVertex (2 * h) r (2 * ℓ + 1), gridVertex (2 * h) r (2 * ℓ))).verts ∧
      W.subdiv.vertMap (gridVertex (2 * h) r (2 * ℓ)) ∈
        (W.subdiv.edgePath s(gridVertex (2 * h) r (2 * ℓ + 1), gridVertex (2 * h) r (2 * ℓ))).verts := by
    have hP := W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hr_lt h2l_lt (hnc _ h2l_lt))
      _ (gridVertex_mem_elemWallVerts hr_lt h2l0_lt (hnc _ h2l0_lt)) hadj_target
    have hf := path_verts_getElem_zero hP.1.1
    have hl' := path_verts_getElem_last hP.1.1
    rcases hP.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hf ▸ List.getElem_mem _, h2 ▸ hl' ▸ List.getElem_mem _⟩
    · exact ⟨h2 ▸ hl' ▸ List.getElem_mem _, h1 ▸ hf ▸ List.getElem_mem _⟩
  have hmem_of_j : ∀ j, jLo ≤ j → j ≤ jHi →
      W.subdiv.vertMap (gridVertex (2 * h) r j) ∈ (W.layerCycle ℓ).verts →
      W.subdiv.vertMap (gridVertex (2 * h) r j) ∈
        (W.subdiv.edgePath s(gridVertex (2 * h) r (2 * ℓ + 1), gridVertex (2 * h) r (2 * ℓ))).verts := by
    intro j hj1 hj2 hmL
    have hj_lt : j < 2 * h := by omega
    have hjv : gridVertex (2 * h) r j ∈ elemWallVerts h h :=
      gridVertex_mem_elemWallVerts hr_lt hj_lt (hnc j hj_lt)
    rcases (W.layerCycle_spec hodd hl).2.1 _ |>.mp hmL with ⟨u, hu, heq⟩ | ⟨i, hi, hme⟩
    · have hu_eq : u = gridVertex (2 * h) r j :=
        W.subdiv.vertMap_inj u (elemWallLayerVerts_mem_verts hodd hl hu) _ hjv heq.symm
      rcases hcoord_of_layer u hu j hj1 hj2 hu_eq with rfl | rfl
      · exact hends_target.2
      · exact hends_target.1
    · rcases subdiv_vertMap_on_edgePath_eq_ends W.subdiv (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hi))
          (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem _))
          (elemWallLayerVerts_adj hodd hl i hi) hjv hme with h1 | h1
      · rcases hcoord_of_layer _ (List.getElem_mem hi) j hj1 hj2 h1.symm with rfl | rfl
        · exact hends_target.2
        · exact hends_target.1
      · rcases hcoord_of_layer _ (List.getElem_mem _) j hj1 hj2 h1.symm with rfl | rfl
        · exact hends_target.2
        · exact hends_target.1
  rcases hR with ⟨j, hj1, hj2, rfl⟩ | ⟨j, hj1, hj2, hme⟩
  · exact hmem_of_j j hj1 hj2 hxL
  · set u1 := gridVertex (2 * h) r (j + 1)
    set u2 := gridVertex (2 * h) r j
    have hu1 : u1 ∈ elemWallVerts h h := gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc _ (by omega))
    have hu2 : u2 ∈ elemWallVerts h h := gridVertex_mem_elemWallVerts (by omega) (by omega) (hnc _ (by omega))
    have hadj_r : (elemWallAdj h h).Adj u1 u2 :=
      ⟨r, j + 1, r, j, rfl, rfl, by omega, by omega, by omega, by omega,
        hnc _ (by omega), hnc _ (by omega), Or.inl ⟨rfl, Or.inr rfl⟩⟩
    by_cases hx1 : x = W.subdiv.vertMap u1
    · rw [hx1]; exact hmem_of_j (j + 1) (by omega) (by omega) (hx1 ▸ hxL)
    · by_cases hx2 : x = W.subdiv.vertMap u2
      · rw [hx2]; exact hmem_of_j j (by omega) (by omega) (hx2 ▸ hxL)
      · have hP := W.subdiv.edgePath_valid u1 hu1 u2 hu2 hadj_r
        have hnf : x ≠ (W.subdiv.edgePath s(u1, u2)).first := by
          rcases hP.2 with ⟨hf, _⟩ | ⟨hf, _⟩ <;> rw [hf] <;> assumption
        have hnl : x ≠ (W.subdiv.edgePath s(u1, u2)).last := by
          rcases hP.2 with ⟨_, hl'⟩ | ⟨_, hl'⟩ <;> rw [hl'] <;> assumption
        rcases List.mem_iff_getElem.mp hme with ⟨k, hk, hget⟩
        have hk0 : 0 < k := by
          by_contra h0; have hk0' : k = 0 := by omega
          exact hnf (by rw [← path_verts_getElem_zero hP.1.1, ← hget]; simp only [hk0'])
        have hkl : k + 1 < (W.subdiv.edgePath s(u1, u2)).verts.length := by
          by_contra hge; have hkeq : k = (W.subdiv.edgePath s(u1, u2)).verts.length - 1 := by omega
          exact hnl (by rw [← hget, ← path_verts_getElem_last hP.1.1]; simp only [hkeq])
        have hxin : x ∈ (W.subdiv.edgePath s(u1, u2)).inner := by
          unfold Path.inner; rw [List.mem_iff_getElem]
          refine ⟨k - 1, by rw [List.length_dropLast, List.length_tail]; omega, ?_⟩
          rw [List.getElem_dropLast, List.getElem_tail]
          have : k - 1 + 1 = k := by omega
          simpa [this] using hget
        rcases hL with ⟨w, hw, rfl⟩ | ⟨i, hi, hmL⟩
        · exact (W.subdiv.inner_disjoint_verts u1 hu1 u2 hu2 hadj_r w
            (elemWallLayerVerts_mem_verts hodd hl hw) hxin).elim
        · have heq_s : s(u1, u2) = s((elemWallLayerVerts h ℓ)[i]'hi,
              (elemWallLayerVerts h ℓ)[(i + 1) % (elemWallLayerVerts h ℓ).length]'(Nat.mod_lt _ (by omega))) := by
            by_contra hne_s
            exact W.subdiv.edgePath_disjoint u1 hu1 u2 hu2 hadj_r
              _ (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem hi))
              _ (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem _))
              (elemWallLayerVerts_adj hodd hl i hi) hne_s x hxin hmL
          have hu1_in : u1 ∈ elemWallLayerVerts h ℓ := by
            rcases Sym2.eq_iff.mp heq_s with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> exact List.getElem_mem _
          have hu2_in : u2 ∈ elemWallLayerVerts h ℓ := by
            rcases Sym2.eq_iff.mp heq_s with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> exact List.getElem_mem _
          have hj1' := hcoord_of_layer u1 hu1_in (j + 1) (by omega) (by omega) rfl
          have hj2' := hcoord_of_layer u2 hu2_in j (by omega) (by omega) rfl
          have hj_eq : j = 2 * ℓ := by omega
          subst hj_eq
          exact hme

private def elemWallStep (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ ((a.1 + 1 = b.1 ∧ a.1 % 2 = a.2 % 2) ∨ (b.1 + 1 = a.1 ∧ b.1 % 2 = a.2 % 2)))

private def elemCoordPathOk (h : ℕ) (cs : List (ℕ × ℕ)) (c₀ c_end : ℕ × ℕ) : Prop :=
  cs ≠ [] ∧
  cs.headD (0, 0) = c₀ ∧
  cs.getLastD (0, 0) = c_end ∧
  cs.Nodup ∧
  (∀ p ∈ cs, p.1 < h ∧ p.2 < 2 * h ∧ isElemWallCorner h h p.1 p.2 = false) ∧
  ∀ k (hk : k + 1 < cs.length), elemWallStep (cs[k]'(by omega)) (cs[k + 1]'hk)

private lemma flatMap_pair_len (n : ℕ) (f : ℕ → (ℕ × ℕ) × (ℕ × ℕ)) :
    ((List.range n).flatMap fun k => [(f k).1, (f k).2]).length = 2 * n := by
  rw [List.length_flatMap]
  have : ((List.range n).map fun k => ([(f k).1, (f k).2] : List (ℕ × ℕ)).length) = List.replicate n 2 := by
    apply List.ext_getElem <;> simp
  rw [this, List.sum_replicate, smul_eq_mul]; omega

private lemma getLastD_snoc (l : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    (l ++ [x]).getLastD (0, 0) = x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : t ++ [x] ≠ [] := by simp
    cases h : t ++ [x] with
    | nil => exact (hne h).elim
    | cons b s =>
      have hcons : ((a :: t) ++ [x]).getLastD (0, 0) = (b :: s).getLastD (0, 0) := by
        rw [List.cons_append, h]; rfl
      rw [hcons, ← h]; exact ih

private lemma getLastD_cons_of_ne_nil (a : ℕ × ℕ) (l : List (ℕ × ℕ)) (hl : l ≠ []) :
    (a :: l).getLastD (0, 0) = l.getLastD (0, 0) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons _ _ => rfl

private lemma notCorner_int {h i j : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < h) (_ : j < 2 * h) :
    isElemWallCorner h h i j = false := by
  rw [isElemWallCorner_eq_false_iff]
  exact ⟨fun ⟨_, _⟩ => by omega, fun ⟨_, _⟩ => by omega⟩

private lemma notCorner_zero {h j : ℕ} (hh : 2 ≤ h) (hj : j < 2 * h - 1) :
    isElemWallCorner h h 0 j = false := by
  rw [isElemWallCorner_eq_false_iff]
  exact ⟨fun ⟨_, _⟩ => by omega, fun ⟨_, _⟩ => by omega⟩

private lemma notCorner_last {h j : ℕ} (hodd : h % 2 = 1) (hh : 2 ≤ h) (hj0 : 0 < j) (hj1 : j < 2 * h) :
    isElemWallCorner h h (h - 1) j = false := by
  rw [isElemWallCorner_eq_false_iff]
  split_ifs <;> exact ⟨fun ⟨_, _⟩ => by omega, fun ⟨_, _⟩ => by omega⟩

private lemma lift_elemCoordPathOk {G : Graph} {h : ℕ} (W : Wall G h h)
    {cs : List (ℕ × ℕ)} {c₀ c_end : ℕ × ℕ} (hok : elemCoordPathOk h cs c₀ c_end) :
    let toV := cs.map fun c => gridVertex (2 * h) c.1 c.2
    let P := W.subdiv.liftElemPath toV
    P.IsPathIn G W.verts {e | e < G.m} ∧
    P.first = W.subdiv.vertMap (gridVertex (2 * h) c₀.1 c₀.2) ∧
    P.last = W.subdiv.vertMap (gridVertex (2 * h) c_end.1 c_end.2) ∧
    (toV ≠ [] ∧ (∀ u ∈ toV, u ∈ elemWallVerts h h) ∧ toV.Nodup ∧
      ∀ i (hi : i + 1 < toV.length),
        (elemWallAdj h h).Adj (toV[i]'(by omega)) (toV[i + 1]'hi)) := by
  rcases hok with ⟨hne, hhd, hgl, hnd, hvalid, hstep⟩
  set toV := cs.map fun c => gridVertex (2 * h) c.1 c.2
  have hneV : toV ≠ [] := by simp [toV, hne]
  have hmemV : ∀ u ∈ toV, u ∈ elemWallVerts h h := by
    intro u hu; simp only [toV, List.mem_map] at hu; rcases hu with ⟨p, hp, rfl⟩
    have hv := hvalid p hp; exact gridVertex_mem_elemWallVerts hv.1 hv.2.1 hv.2.2
  have hndV : toV.Nodup := hnd.map_on fun a ha b hb hab => by
    obtain ⟨h1, h2⟩ := gridVertex_inj (hvalid a ha).2.1 (hvalid b hb).2.1 hab
    exact Prod.ext h1 h2
  have hadjV : ∀ i (hi : i + 1 < toV.length),
      (elemWallAdj h h).Adj (toV[i]'(by omega)) (toV[i + 1]'hi) := by
    intro i hi
    have hi' : i + 1 < cs.length := by simpa [toV] using hi
    simp only [toV, List.getElem_map]
    have ha := hvalid _ (List.getElem_mem (by omega : i < cs.length))
    have hb := hvalid _ (List.getElem_mem hi')
    exact ⟨_, _, _, _, rfl, rfl, ha.1, ha.2.1, hb.1, hb.2.1, ha.2.2, hb.2.2, hstep i hi'⟩
  have hspec := W.subdiv.liftElemPath_spec toV hneV hmemV hndV hadjV
  refine ⟨⟨hspec.1.1, hspec.1.2.1, hspec.1.2.2.1, ?_, hspec.1.2.2.2.2⟩, ?_, ?_, hneV, hmemV, hndV, hadjV⟩
  · intro x hx
    rw [hspec.2.2.2.1] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨i, hi, hm⟩
    · exact Or.inl ⟨u, hmemV u hu, rfl⟩
    · exact Or.inr ⟨_, hmemV _ (List.getElem_mem _), _, hmemV _ (List.getElem_mem hi), hadjV i hi, hm⟩
  · rw [hspec.2.1]; congr 1
    have h0 : cs[0]'(List.length_pos_of_ne_nil hne) = c₀ :=
      (list_headD_eq_getElem_zero cs (0, 0) hne).symm.trans hhd
    simp only [toV, List.getElem_map, h0]
  · rw [hspec.2.2.1]; congr 1
    have hl' : cs[cs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) = c_end := by
      have hlast : cs.getLast hne = c_end := (list_getLast_eq_getLastD cs (0, 0) hne).trans hgl
      rw [← hlast, List.getLast_eq_getElem]
    simp only [toV, List.length_map, List.getElem_map, hl']

private def elemPathTL (ℓ j₀ : ℕ) : List (ℕ × ℕ) :=
  ((List.range (j₀ - (1 - ℓ % 2) + 1)).map fun k => (ℓ, j₀ - k)) ++
  ((List.range (ℓ - 1)).flatMap fun k => let i := ℓ - 1 - k; [(i, i % 2), (i, 1 - i % 2)]) ++
  [(0, 0)]

private lemma elemPathTL_ok {h ℓ j₀ : ℕ} (hl1 : 1 ≤ ℓ) (hl : 2 * ℓ + 2 < h)
    (hj0 : 2 * ℓ + 1 ≤ j₀) (hj0_hi : j₀ < 2 * h) :
    (∀ p ∈ elemPathTL ℓ j₀, (p.1 = ℓ ∧ 1 - ℓ % 2 ≤ p.2 ∧ p.2 ≤ j₀) ∨ (p.1 < ℓ ∧ p.2 ≤ 1)) ∧
    elemCoordPathOk h (elemPathTL ℓ j₀) (ℓ, j₀) (0, 0) := by
  have hmem : ∀ p ∈ elemPathTL ℓ j₀,
      (p.1 = ℓ ∧ 1 - ℓ % 2 ≤ p.2 ∧ p.2 ≤ j₀) ∨ (p.1 < ℓ ∧ p.2 ≤ 1) := by
    intro p hp
    simp only [elemPathTL, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at hp
    rcases hp with (⟨k, hk, rfl⟩ | ⟨k, hk, hp⟩) | rfl
    · exact Or.inl ⟨rfl, by omega, by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨hmem, by simp [elemPathTL], ?_, getLastD_snoc _ _, ?_, ?_, ?_⟩
  · dsimp only [elemPathTL]
    rw [list_headD_append_of_ne_nil _ (by simp), list_headD_append_of_ne_nil _ (by simp),
        list_headD_eq_getElem_zero _ _ (by simp)]
    simp
  · dsimp only [elemPathTL]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_range.map_on (fun a ha b hb hab => by
        simp only [List.mem_range] at ha hb; injection hab with _ h2; omega), ?_, ?_⟩,
      List.nodup_singleton _, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun k _ => by simp [List.nodup_cons]; omega,
        List.Pairwise.imp_of_mem (fun {k₁ k₂} hk₁ hk₂ hne x hx₁ hx₂ => by
          simp only [List.mem_range] at hk₁ hk₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> injection h with h1 _ <;> omega)
          List.nodup_range⟩
    · intro x hx y hy heq; subst heq
      simp only [List.mem_map, List.mem_range] at hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
    · intro x hx y hy heq; subst heq
      simp only [List.mem_singleton] at hy; subst hy
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨_, _, h⟩ | ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
  · intro p hp
    rcases hmem p hp with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
    · by_cases h0 : p.1 = 0
      · exact ⟨by omega, by omega, h0 ▸ notCorner_zero (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
  · let s1 := (List.range (j₀ - (1 - ℓ % 2) + 1)).map fun k => (ℓ, j₀ - k)
    let f1 : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k => let i := ℓ - 1 - k; ((i, i % 2), (i, 1 - i % 2))
    let s2 := (List.range (ℓ - 1)).flatMap fun k => [(f1 k).1, (f1 k).2]
    have hL1 : s1.length = j₀ - (1 - ℓ % 2) + 1 := by simp [s1]
    have hL2 : s2.length = 2 * (ℓ - 1) := flatMap_pair_len (ℓ - 1) f1
    have hEq : elemPathTL ℓ j₀ = s1 ++ s2 ++ [(0, 0)] := rfl
    have hlen_TL : (elemPathTL ℓ j₀).length = s1.length + s2.length + 1 := by rw [hEq]; simp; omega
    have hget : ∀ r (hr : r < (elemPathTL ℓ j₀).length),
        (elemPathTL ℓ j₀)[r]'hr =
          if r < s1.length then (ℓ, j₀ - r)
          else if r < s1.length + s2.length then
            let u := r - s1.length; let i := ℓ - 1 - u / 2
            if u % 2 = 0 then (i, i % 2) else (i, 1 - i % 2)
          else (0, 0) := by
      intro r hr
      have hr' : r < (s1 ++ s2 ++ [(0, 0)]).length := hr
      change (s1 ++ s2 ++ [(0, 0)])[r]'hr' = _
      by_cases h1 : r < s1.length
      · rw [if_pos h1, List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left h1]; simp [s1]
      · rw [if_neg h1]
        by_cases h2 : r < s1.length + s2.length
        · rw [if_pos h2, List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          exact flatMap_pair_getElem (ℓ - 1) f1 (r - s1.length) (by omega)
        · rw [if_neg h2, List.getElem_append_right (by rw [List.length_append]; omega)]
          have hz : r - (s1 ++ s2).length = 0 := by rw [List.length_append]; omega
          simp only [hz, List.getElem_cons_zero]
    intro k hk
    have hgk := hget k (by omega)
    have hgk1 := hget (k + 1) hk
    by_cases h1 : k + 1 < s1.length
    · have h1k : k < s1.length := by omega
      simp only [h1k, h1, ↓reduceIte] at hgk hgk1
      rw [hgk, hgk1]; exact Or.inl ⟨rfl, Or.inr (by omega)⟩
    · by_cases h1e : k + 1 = s1.length
      · have h1k : k < s1.length := by omega
        by_cases h2 : k + 1 < s1.length + s2.length
        · have hsub0 : k + 1 - s1.length = 0 := by omega
          simp only [h1k, h1, h2, ↓reduceIte, hsub0, Nat.zero_mod, Nat.zero_div,
            Nat.sub_zero] at hgk hgk1
          rw [hgk, hgk1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        · simp only [h1k, h1, h2, ↓reduceIte] at hgk hgk1
          have hℓ1 : ℓ = 1 := by omega
          rw [hgk, hgk1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
      · have h1k : ¬ k < s1.length := by omega
        have h2k : k < s1.length + s2.length := by omega
        by_cases h2 : k + 1 < s1.length + s2.length
        · simp only [h1k, h2k, h1, h2, ↓reduceIte] at hgk hgk1
          set u := k - s1.length
          have hu1 : k + 1 - s1.length = u + 1 := by omega
          rw [hu1] at hgk1
          by_cases hu : u % 2 = 0
          · have hu' : ¬ (u + 1) % 2 = 0 := by omega
            simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 by omega] at hgk hgk1
            rw [hgk, hgk1]; exact Or.inl ⟨rfl, by omega⟩
          · have hu' : (u + 1) % 2 = 0 := by omega
            simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 + 1 by omega] at hgk hgk1
            rw [hgk, hgk1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        · simp only [h1k, h2k, h1, h2, ↓reduceIte] at hgk hgk1
          have hu : k - s1.length = 2 * (ℓ - 1) - 1 := by
            rw [hEq, List.length_append, List.length_append] at hk; simp at hk; omega
          have hℓ2 : 2 ≤ ℓ := by omega
          have hodd_u : ¬ (2 * (ℓ - 1) - 1) % 2 = 0 := by omega
          rw [hu] at hgk
          simp only [hodd_u, ↓reduceIte, show (2 * (ℓ - 1) - 1) / 2 = ℓ - 2 by omega,
            show ℓ - 1 - (ℓ - 2) = 1 by omega] at hgk
          rw [hgk, hgk1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

private def elemPathBR (h ℓ j₃ : ℕ) : List (ℕ × ℕ) :=
  ((List.range (2 * h - 2 + ℓ % 2 - j₃ + 1)).map fun k => (ℓ, j₃ + k)) ++
  ((List.range (h - 2 - ℓ)).flatMap fun k => let i := ℓ + 1 + k; [(i, 2 * h - 2 + (1 - i % 2)), (i, 2 * h - 2 + i % 2)]) ++
  [(h - 1, 2 * h - 1)]

private lemma elemPathBR_ok {h ℓ j₃ : ℕ} (hmod_h : h % 2 = 1) (hl1 : 1 ≤ ℓ) (hl : 2 * ℓ + 2 < h)
    (hj3_lo : 2 * ℓ + 1 ≤ j₃) (hj3 : j₃ ≤ 2 * (h - 1 - ℓ) - 1) :
    (∀ p ∈ elemPathBR h ℓ j₃, (p.1 = ℓ ∧ j₃ ≤ p.2 ∧ p.2 ≤ 2 * h - 2 + ℓ % 2) ∨ (ℓ < p.1 ∧ 2 * h - 2 ≤ p.2)) ∧
    elemCoordPathOk h (elemPathBR h ℓ j₃) (ℓ, j₃) (h - 1, 2 * h - 1) := by
  have hmem : ∀ p ∈ elemPathBR h ℓ j₃,
      (p.1 = ℓ ∧ j₃ ≤ p.2 ∧ p.2 ≤ 2 * h - 2 + ℓ % 2) ∨ (ℓ < p.1 ∧ 2 * h - 2 ≤ p.2) := by
    intro p hp
    simp only [elemPathBR, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at hp
    rcases hp with (⟨k, hk, rfl⟩ | ⟨k, hk, hp⟩) | rfl
    · exact Or.inl ⟨rfl, by omega, by omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨hmem, by simp [elemPathBR], ?_, getLastD_snoc _ _, ?_, ?_, ?_⟩
  · dsimp only [elemPathBR]
    rw [list_headD_append_of_ne_nil _ (by simp), list_headD_append_of_ne_nil _ (by simp),
        list_headD_eq_getElem_zero _ _ (by simp)]
    simp
  · dsimp only [elemPathBR]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_range.map_on (fun a ha b hb hab => by
        simp only [List.mem_range] at ha hb; injection hab with _ h2; omega), ?_, ?_⟩,
      List.nodup_singleton _, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun k _ => by simp [List.nodup_cons]; omega,
        List.Pairwise.imp_of_mem (fun {k₁ k₂} hk₁ hk₂ hne x hx₁ hx₂ => by
          simp only [List.mem_range] at hk₁ hk₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> injection h with h1 _ <;> omega)
          List.nodup_range⟩
    · intro x hx y hy heq; subst heq
      simp only [List.mem_map, List.mem_range] at hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
    · intro x hx y hy heq; subst heq
      simp only [List.mem_singleton] at hy; subst hy
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨_, _, h⟩ | ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
  · intro p hp
    simp only [elemPathBR, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_singleton] at hp
    rcases hp with (⟨k, hk, rfl⟩ | ⟨k, hk, hp⟩) | rfl
    · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;>
        exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, by omega, notCorner_last hmod_h (by omega) (by omega) (by omega)⟩
  · let s1 := (List.range (2 * h - 2 + ℓ % 2 - j₃ + 1)).map fun k => (ℓ, j₃ + k)
    let f1 : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k => let i := ℓ + 1 + k; ((i, 2 * h - 2 + (1 - i % 2)), (i, 2 * h - 2 + i % 2))
    let s2 := (List.range (h - 2 - ℓ)).flatMap fun k => [(f1 k).1, (f1 k).2]
    have hL1 : s1.length = 2 * h - 2 + ℓ % 2 - j₃ + 1 := by simp [s1]
    have hL2 : s2.length = 2 * (h - 2 - ℓ) := flatMap_pair_len (h - 2 - ℓ) f1
    have hEq : elemPathBR h ℓ j₃ = s1 ++ s2 ++ [(h - 1, 2 * h - 1)] := rfl
    have hlen_BR : (elemPathBR h ℓ j₃).length = s1.length + s2.length + 1 := by rw [hEq]; simp; omega
    have hget : ∀ r (hr : r < (elemPathBR h ℓ j₃).length),
        (elemPathBR h ℓ j₃)[r]'hr =
          if r < s1.length then (ℓ, j₃ + r)
          else if r < s1.length + s2.length then
            let u := r - s1.length; let i := ℓ + 1 + u / 2
            if u % 2 = 0 then (i, 2 * h - 2 + (1 - i % 2)) else (i, 2 * h - 2 + i % 2)
          else (h - 1, 2 * h - 1) := by
      intro r hr
      have hr' : r < (s1 ++ s2 ++ [(h - 1, 2 * h - 1)]).length := hr
      change (s1 ++ s2 ++ [(h - 1, 2 * h - 1)])[r]'hr' = _
      by_cases h1 : r < s1.length
      · rw [if_pos h1, List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left h1]; simp [s1]
      · rw [if_neg h1]
        by_cases h2 : r < s1.length + s2.length
        · rw [if_pos h2, List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          exact flatMap_pair_getElem (h - 2 - ℓ) f1 (r - s1.length) (by omega)
        · rw [if_neg h2, List.getElem_append_right (by rw [List.length_append]; omega)]
          have hz : r - (s1 ++ s2).length = 0 := by rw [List.length_append]; omega
          simp only [hz, List.getElem_cons_zero]
    intro k hk
    have hgk := hget k (by omega)
    have hgk1 := hget (k + 1) hk
    by_cases h1 : k + 1 < s1.length
    · have h1k : k < s1.length := by omega
      simp only [h1k, h1, ↓reduceIte] at hgk hgk1
      rw [hgk, hgk1]; exact Or.inl ⟨rfl, Or.inl (by omega)⟩
    · by_cases h1e : k + 1 = s1.length
      · have h1k : k < s1.length := by omega
        have h2 : k + 1 < s1.length + s2.length := by omega
        have hsub0 : k + 1 - s1.length = 0 := by omega
        simp only [h1k, h1, h2, ↓reduceIte, hsub0, Nat.zero_mod, Nat.zero_div,
          Nat.add_zero] at hgk hgk1
        rw [hgk, hgk1]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
      · have h1k : ¬ k < s1.length := by omega
        have h2k : k < s1.length + s2.length := by omega
        by_cases h2 : k + 1 < s1.length + s2.length
        · simp only [h1k, h2k, h1, h2, ↓reduceIte] at hgk hgk1
          set u := k - s1.length
          have hu1 : k + 1 - s1.length = u + 1 := by omega
          rw [hu1] at hgk1
          by_cases hu : u % 2 = 0
          · have hu' : ¬ (u + 1) % 2 = 0 := by omega
            simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 by omega] at hgk hgk1
            rw [hgk, hgk1]; exact Or.inl ⟨rfl, by omega⟩
          · have hu' : (u + 1) % 2 = 0 := by omega
            simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 + 1 by omega] at hgk hgk1
            rw [hgk, hgk1]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        · simp only [h1k, h2k, h1, h2, ↓reduceIte] at hgk hgk1
          have hu : k - s1.length = 2 * (h - 2 - ℓ) - 1 := by
            rw [hEq, List.length_append, List.length_append] at hk; simp at hk; omega
          have hodd_u : ¬ (2 * (h - 2 - ℓ) - 1) % 2 = 0 := by omega
          rw [hu] at hgk
          simp only [hodd_u, ↓reduceIte, show (2 * (h - 2 - ℓ) - 1) / 2 = h - 3 - ℓ by omega,
            show ℓ + 1 + (h - 3 - ℓ) = h - 2 by omega] at hgk
          rw [hgk, hgk1]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩

private def elemPathTR (h ℓ j_up : ℕ) : List (ℕ × ℕ) :=
  if ℓ = 1 then
    (1, j_up) :: ((List.range (2 * h - 2 - j_up + 1)).map fun k => (0, j_up + k))
  else
    (ℓ, j_up) ::
    (((List.range (2 * h - 2 + (1 - (ℓ - 1) % 2) - j_up + 1)).map fun k => (ℓ - 1, j_up + k)) ++
    ((List.range (ℓ - 2)).flatMap fun k => let i := ℓ - 2 - k; [(i, 2 * h - 2 + i % 2), (i, 2 * h - 2 + (1 - i % 2))]) ++
    [(0, 2 * h - 2)])

private lemma elemPathTR_ok {h ℓ j_up : ℕ} (hl1 : 1 ≤ ℓ) (hl : 2 * ℓ + 2 < h)
    (hj_lo : 2 * ℓ + 1 < j_up) (hj_hi : j_up < 2 * (h - 1 - ℓ) - 1) (hj_p : j_up % 2 = 1 - ℓ % 2) :
    (∀ p ∈ elemPathTR h ℓ j_up, p = (ℓ, j_up) ∨ (p.1 < ℓ ∧ j_up ≤ p.2)) ∧
    elemCoordPathOk h (elemPathTR h ℓ j_up) (ℓ, j_up) (0, 2 * h - 2) := by
  have hmem : ∀ p ∈ elemPathTR h ℓ j_up, p = (ℓ, j_up) ∨ (p.1 < ℓ ∧ j_up ≤ p.2) := by
    intro p hp
    dsimp only [elemPathTR] at hp
    split_ifs at hp with hℓ1
    · simp only [List.mem_cons, List.mem_map, List.mem_range] at hp
      rcases hp with rfl | ⟨k, hk, rfl⟩
      · exact Or.inl (by simp [hℓ1])
      · exact Or.inr ⟨by omega, by omega⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ((⟨k, hk, rfl⟩ | ⟨k, hk, hp⟩) | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, by omega⟩
      · rcases hp with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨hmem, by dsimp only [elemPathTR]; split_ifs <;> simp,
    by dsimp only [elemPathTR]; split_ifs with hℓ1 <;> simp [hℓ1], ?_, ?_, ?_, ?_⟩
  · dsimp only [elemPathTR]
    split_ifs with hℓ1
    · have hne' : ((List.range (2 * h - 2 - j_up + 1)).map fun k => (0, j_up + k)) ≠ [] := by simp
      rw [getLastD_cons_of_ne_nil _ _ hne']
      have hlast := (list_getLast_eq_getLastD _ (0, 0) hne').symm
      rw [hlast, List.getLast_eq_getElem]; simp; omega
    · exact (getLastD_cons_of_ne_nil _ _ (by simp)).trans (getLastD_snoc _ _)
  · dsimp only [elemPathTR]
    split_ifs with hℓ1
    · rw [List.nodup_cons]
      refine ⟨fun hm => by simp only [List.mem_map, List.mem_range] at hm; rcases hm with ⟨_, _, h⟩; injection h with h1 _; omega,
        List.nodup_range.map_on fun a ha b hb hab => by simp only [List.mem_range] at ha hb; injection hab with _ h2; omega⟩
    · rw [List.nodup_cons, List.nodup_append, List.nodup_append]
      refine ⟨fun hm => ?_, ⟨⟨List.nodup_range.map_on (fun a ha b hb hab => by
          simp only [List.mem_range] at ha hb; injection hab with _ h2; omega), ?_, ?_⟩,
        List.nodup_singleton _, ?_⟩⟩
      · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (⟨_, _, h⟩ | ⟨_, _, h | h⟩) | h <;> injection h with h1 _ <;> omega
      · rw [List.nodup_flatMap]
        refine ⟨fun k _ => by simp [List.nodup_cons]; omega,
          List.Pairwise.imp_of_mem (fun {k₁ k₂} hk₁ hk₂ hne x hx₁ hx₂ => by
            simp only [List.mem_range] at hk₁ hk₂
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
            rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> injection h with h1 _ <;> omega)
            List.nodup_range⟩
      · intro x hx y hy heq; subst heq
        simp only [List.mem_map, List.mem_range] at hx
        simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
      · intro x hx y hy heq; subst heq
        simp only [List.mem_singleton] at hy; subst hy
        simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
          List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨_, _, h⟩ | ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
  · intro p hp
    dsimp only [elemPathTR] at hp
    split_ifs at hp with hℓ1
    · simp only [List.mem_cons, List.mem_map, List.mem_range] at hp
      rcases hp with rfl | ⟨k, hk, rfl⟩
      · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, notCorner_zero (by omega) (by omega)⟩
    · simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | ((⟨k, hk, rfl⟩ | ⟨k, hk, hp⟩) | rfl)
      · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
      · rcases hp with rfl | rfl <;>
          exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
      · exact ⟨by omega, by omega, notCorner_zero (by omega) (by omega)⟩
  · intro k hk
    dsimp only [elemPathTR] at hk ⊢
    split_ifs at hk ⊢ with hℓ1
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map, List.getElem_range, Nat.add_zero]
        exact Or.inr ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
      | succ m =>
        simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        exact Or.inl ⟨rfl, Or.inl (by omega)⟩
    · have hℓ2 : 2 ≤ ℓ := by omega
      let s1 := (List.range (2 * h - 2 + (1 - (ℓ - 1) % 2) - j_up + 1)).map fun k => (ℓ - 1, j_up + k)
      let f1 : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k => let i := ℓ - 2 - k; ((i, 2 * h - 2 + i % 2), (i, 2 * h - 2 + (1 - i % 2)))
      let s2 := (List.range (ℓ - 2)).flatMap fun k => [(f1 k).1, (f1 k).2]
      have hL1 : s1.length = 2 * h - 2 + (1 - (ℓ - 1) % 2) - j_up + 1 := by simp [s1]
      have hL2 : s2.length = 2 * (ℓ - 2) := flatMap_pair_len (ℓ - 2) f1
      let tailL := s1 ++ s2 ++ [(0, 2 * h - 2)]
      have hlen_tail : tailL.length = s1.length + s2.length + 1 := by simp [tailL]; omega
      have hget : ∀ r (hr : r < tailL.length),
          tailL[r]'hr =
            if r < s1.length then (ℓ - 1, j_up + r)
            else if r < s1.length + s2.length then
              let u := r - s1.length; let i := ℓ - 2 - u / 2
              if u % 2 = 0 then (i, 2 * h - 2 + i % 2) else (i, 2 * h - 2 + (1 - i % 2))
            else (0, 2 * h - 2) := by
        intro r hr
        by_cases h1 : r < s1.length
        · rw [if_pos h1, List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_left h1]; simp [s1]
        · rw [if_neg h1]
          by_cases h2 : r < s1.length + s2.length
          · rw [if_pos h2, List.getElem_append_left (by rw [List.length_append]; omega),
                List.getElem_append_right (by omega)]
            exact flatMap_pair_getElem (ℓ - 2) f1 (r - s1.length) (by omega)
          · rw [if_neg h2, List.getElem_append_right (by rw [List.length_append]; omega)]
            have hz : r - (s1 ++ s2).length = 0 := by rw [List.length_append]; omega
            simp only [hz, List.getElem_cons_zero]
      cases k with
      | zero =>
        change elemWallStep (ℓ, j_up) (tailL[0]'(by omega))
        have hg0 := hget 0 (by omega)
        simp only [show (0 : ℕ) < s1.length by omega, ↓reduceIte, Nat.add_zero] at hg0
        rw [hg0]; exact Or.inr ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
      | succ m =>
        have hm : m + 1 < tailL.length := by
          change m + 1 + 1 < tailL.length + 1 at hk; omega
        change elemWallStep (tailL[m]'(by omega)) (tailL[m + 1]'hm)
        have hgm := hget m (by omega)
        have hgm1 := hget (m + 1) hm
        by_cases h1 : m + 1 < s1.length
        · have h1m : m < s1.length := by omega
          simp only [h1m, h1, ↓reduceIte] at hgm hgm1
          rw [hgm, hgm1]; exact Or.inl ⟨rfl, Or.inl (by omega)⟩
        · by_cases h1e : m + 1 = s1.length
          · have h1m : m < s1.length := by omega
            by_cases h2 : m + 1 < s1.length + s2.length
            · have hsub0 : m + 1 - s1.length = 0 := by omega
              simp only [h1m, h1, h2, ↓reduceIte, hsub0, Nat.zero_mod, Nat.zero_div,
                Nat.sub_zero] at hgm hgm1
              rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
            · simp only [h1m, h1, h2, ↓reduceIte] at hgm hgm1
              have hℓ2' : ℓ = 2 := by omega
              rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
          · have h1m : ¬ m < s1.length := by omega
            have h2m : m < s1.length + s2.length := by omega
            by_cases h2 : m + 1 < s1.length + s2.length
            · simp only [h1m, h2m, h1, h2, ↓reduceIte] at hgm hgm1
              set u := m - s1.length
              have hu1 : m + 1 - s1.length = u + 1 := by omega
              rw [hu1] at hgm1
              by_cases hu : u % 2 = 0
              · have hu' : ¬ (u + 1) % 2 = 0 := by omega
                simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 by omega] at hgm hgm1
                rw [hgm, hgm1]; exact Or.inl ⟨rfl, by omega⟩
              · have hu' : (u + 1) % 2 = 0 := by omega
                simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 + 1 by omega] at hgm hgm1
                rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
            · simp only [h1m, h2m, h1, h2, ↓reduceIte] at hgm hgm1
              have hu : m - s1.length = 2 * (ℓ - 2) - 1 := by omega
              have hℓ3 : 3 ≤ ℓ := by omega
              have hodd_u : ¬ (2 * (ℓ - 2) - 1) % 2 = 0 := by omega
              rw [hu] at hgm
              simp only [hodd_u, ↓reduceIte, show (2 * (ℓ - 2) - 1) / 2 = ℓ - 3 by omega,
                show ℓ - 2 - (ℓ - 3) = 1 by omega] at hgm
              rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩

private def elemPathBL (h ℓ j_dn : ℕ) : List (ℕ × ℕ) :=
  (ℓ, j_dn) ::
  (((List.range (j_dn - (ℓ + 1) % 2 + 1)).map fun k => (ℓ + 1, j_dn - k)) ++
  ((List.range (h - 3 - ℓ)).flatMap fun k => let i := ℓ + 2 + k; [(i, 1 - i % 2), (i, i % 2)]) ++
  [(h - 1, 1)])

private lemma elemPathBL_ok {h ℓ j_dn : ℕ} (hmod_h : h % 2 = 1) (hl1 : 1 ≤ ℓ) (hl : 2 * ℓ + 2 < h)
    (hj_lo : 2 * ℓ + 1 < j_dn) (hj_hi : j_dn < 2 * (h - 1 - ℓ) - 1) (hj_p : j_dn % 2 = ℓ % 2) :
    (∀ p ∈ elemPathBL h ℓ j_dn, p = (ℓ, j_dn) ∨ (ℓ < p.1 ∧ p.2 ≤ j_dn)) ∧
    elemCoordPathOk h (elemPathBL h ℓ j_dn) (ℓ, j_dn) (h - 1, 1) := by
  have hmem : ∀ p ∈ elemPathBL h ℓ j_dn, p = (ℓ, j_dn) ∨ (ℓ < p.1 ∧ p.2 ≤ j_dn) := by
    intro p hp
    dsimp only [elemPathBL] at hp
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ((⟨k, hk, rfl⟩ | ⟨k, hk, hp⟩) | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩
    · rcases hp with rfl | rfl <;> exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨hmem, List.cons_ne_nil _ _, rfl,
    (getLastD_cons_of_ne_nil _ _ (by simp)).trans (getLastD_snoc _ _), ?_, ?_, ?_⟩
  · dsimp only [elemPathBL]
    rw [List.nodup_cons, List.nodup_append, List.nodup_append]
    refine ⟨fun hm => ?_, ⟨⟨List.nodup_range.map_on (fun a ha b hb hab => by
        simp only [List.mem_range] at ha hb; injection hab with _ h2; omega), ?_, ?_⟩,
      List.nodup_singleton _, ?_⟩⟩
    · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (⟨_, _, h⟩ | ⟨_, _, h | h⟩) | h <;> injection h with h1 _ <;> omega
    · rw [List.nodup_flatMap]
      refine ⟨fun k _ => by simp [List.nodup_cons]; omega,
        List.Pairwise.imp_of_mem (fun {k₁ k₂} hk₁ hk₂ hne x hx₁ hx₂ => by
          simp only [List.mem_range] at hk₁ hk₂
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> injection h with h1 _ <;> omega)
          List.nodup_range⟩
    · intro x hx y hy heq; subst heq
      simp only [List.mem_map, List.mem_range] at hx
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
    · intro x hx y hy heq; subst heq
      simp only [List.mem_singleton] at hy; subst hy
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ⟨_, _, h⟩ | ⟨k, hk, h | h⟩ <;> injection h with h1 _ <;> omega
  · intro p hp
    dsimp only [elemPathBL] at hp
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | ((⟨k, hk, rfl⟩ | ⟨k, hk, hp⟩) | rfl)
    · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
    · rcases hp with rfl | rfl <;>
        exact ⟨by omega, by omega, notCorner_int (by omega) (by omega) (by omega)⟩
    · exact ⟨by omega, by omega, notCorner_last hmod_h (by omega) (by omega) (by omega)⟩
  · let s1 := (List.range (j_dn - (ℓ + 1) % 2 + 1)).map fun k => (ℓ + 1, j_dn - k)
    let f1 : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun k => let i := ℓ + 2 + k; ((i, 1 - i % 2), (i, i % 2))
    let s2 := (List.range (h - 3 - ℓ)).flatMap fun k => [(f1 k).1, (f1 k).2]
    have hL1 : s1.length = j_dn - (ℓ + 1) % 2 + 1 := by simp [s1]
    have hL2 : s2.length = 2 * (h - 3 - ℓ) := flatMap_pair_len (h - 3 - ℓ) f1
    let tailL := s1 ++ s2 ++ [(h - 1, 1)]
    have hlen_tail : tailL.length = s1.length + s2.length + 1 := by simp [tailL]; omega
    have hget : ∀ r (hr : r < tailL.length),
        tailL[r]'hr =
          if r < s1.length then (ℓ + 1, j_dn - r)
          else if r < s1.length + s2.length then
            let u := r - s1.length; let i := ℓ + 2 + u / 2
            if u % 2 = 0 then (i, 1 - i % 2) else (i, i % 2)
          else (h - 1, 1) := by
      intro r hr
      by_cases h1 : r < s1.length
      · rw [if_pos h1, List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left h1]; simp [s1]
      · rw [if_neg h1]
        by_cases h2 : r < s1.length + s2.length
        · rw [if_pos h2, List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
          exact flatMap_pair_getElem (h - 3 - ℓ) f1 (r - s1.length) (by omega)
        · rw [if_neg h2, List.getElem_append_right (by rw [List.length_append]; omega)]
          have hz : r - (s1 ++ s2).length = 0 := by rw [List.length_append]; omega
          simp only [hz, List.getElem_cons_zero]
    intro k hk
    cases k with
    | zero =>
      change elemWallStep (ℓ, j_dn) (tailL[0]'(by omega))
      have hg0 := hget 0 (by omega)
      simp only [show (0 : ℕ) < s1.length by omega, ↓reduceIte, Nat.sub_zero] at hg0
      rw [hg0]; exact Or.inr ⟨rfl, Or.inl ⟨rfl, by omega⟩⟩
    | succ m =>
      have hm : m + 1 < tailL.length := by
        change m + 1 + 1 < tailL.length + 1 at hk; omega
      change elemWallStep (tailL[m]'(by omega)) (tailL[m + 1]'hm)
      have hgm := hget m (by omega)
      have hgm1 := hget (m + 1) hm
      by_cases h1 : m + 1 < s1.length
      · have h1m : m < s1.length := by omega
        simp only [h1m, h1, ↓reduceIte] at hgm hgm1
        rw [hgm, hgm1]; exact Or.inl ⟨rfl, Or.inr (by omega)⟩
      · by_cases h1e : m + 1 = s1.length
        · have h1m : m < s1.length := by omega
          by_cases h2 : m + 1 < s1.length + s2.length
          · have hsub0 : m + 1 - s1.length = 0 := by omega
            simp only [h1m, h1, h2, ↓reduceIte, hsub0, Nat.zero_mod, Nat.zero_div,
              Nat.add_zero] at hgm hgm1
            rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          · simp only [h1m, h1, h2, ↓reduceIte] at hgm hgm1
            have h3 : h - 3 - ℓ = 0 := by omega
            rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        · have h1m : ¬ m < s1.length := by omega
          have h2m : m < s1.length + s2.length := by omega
          by_cases h2 : m + 1 < s1.length + s2.length
          · simp only [h1m, h2m, h1, h2, ↓reduceIte] at hgm hgm1
            set u := m - s1.length
            have hu1 : m + 1 - s1.length = u + 1 := by omega
            rw [hu1] at hgm1
            by_cases hu : u % 2 = 0
            · have hu' : ¬ (u + 1) % 2 = 0 := by omega
              simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 by omega] at hgm hgm1
              rw [hgm, hgm1]; exact Or.inl ⟨rfl, by omega⟩
            · have hu' : (u + 1) % 2 = 0 := by omega
              simp only [hu, hu', ↓reduceIte, show (u + 1) / 2 = u / 2 + 1 by omega] at hgm hgm1
              rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
          · simp only [h1m, h2m, h1, h2, ↓reduceIte] at hgm hgm1
            have hu : m - s1.length = 2 * (h - 3 - ℓ) - 1 := by omega
            have hpos : 0 < h - 3 - ℓ := by omega
            have hodd_u : ¬ (2 * (h - 3 - ℓ) - 1) % 2 = 0 := by omega
            rw [hu] at hgm
            simp only [hodd_u, ↓reduceIte, show (2 * (h - 3 - ℓ) - 1) / 2 = h - 4 - ℓ by omega,
              show ℓ + 2 + (h - 4 - ℓ) = h - 2 by omega] at hgm
            rw [hgm, hgm1]; exact Or.inr ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩

/-- Elementary-wall coordinate paths from four vertices on top row `ℓ` (`1 ≤ ℓ`, `2 * ℓ + 2 < h`,
`h` odd, `2 * ℓ + 1 ≤ j₀ < j₁ < j₂ < j₃ ≤ 2 * (h - 1 - ℓ) - 1`, `j₁ % 2 ≠ j₂ % 2`) to the four
corners `W.cornerList` of an odd `h × h` wall `W`. -/
lemma four_disjoint_paths_from_layer_top {G : Graph} {h ℓ j₀ j₁ j₂ j₃ : ℕ}
    (hodd : Odd h) (hl1 : 1 ≤ ℓ) (hl : 2 * ℓ + 2 < h)
    (hj0 : 2 * ℓ + 1 ≤ j₀) (h01 : j₀ < j₁) (h12 : j₁ < j₂) (h23 : j₂ < j₃)
    (hj3 : j₃ ≤ 2 * (h - 1 - ℓ) - 1) (hpar : j₁ % 2 ≠ j₂ % 2) (W : Wall G h h) :
    ∃ Ps : Fin 4 → Path,
      (∀ k : Fin 4, (Ps k).IsPathIn G W.verts {e | e < G.m}) ∧
      (Ps 0).first = W.subdiv.vertMap (gridVertex (2 * h) ℓ j₀) ∧
      (Ps 1).first = W.subdiv.vertMap (gridVertex (2 * h) ℓ j₁) ∧
      (Ps 2).first = W.subdiv.vertMap (gridVertex (2 * h) ℓ j₂) ∧
      (Ps 3).first = W.subdiv.vertMap (gridVertex (2 * h) ℓ j₃) ∧
      (∀ k : Fin 4, (Ps k).last ∈ W.cornerList) ∧
      Pairwise (fun a b : Fin 4 => Disjoint {v | v ∈ (Ps a).verts} {v | v ∈ (Ps b).verts}) := by
  have hmod_h : h % 2 = 1 := by rcases hodd with ⟨m, rfl⟩; omega
  let toV (cs : List (ℕ × ℕ)) : List ℕ := cs.map fun c => gridVertex (2 * h) c.1 c.2
  obtain ⟨hcTL_mem, hcTL_ok⟩ := elemPathTL_ok hl1 hl hj0 (by omega)
  obtain ⟨hcBR_mem, hcBR_ok⟩ := elemPathBR_ok hmod_h hl1 hl (by omega) hj3
  have hP_TL := lift_elemCoordPathOk W hcTL_ok
  have hP_BR := lift_elemCoordPathOk W hcBR_ok
  have hc0 : W.subdiv.vertMap (gridVertex (2 * h) 0 0) ∈ W.cornerList := by
    simp [Wall.cornerList, Wall.corner, elemWallCorner]
  have hc1 : W.subdiv.vertMap (gridVertex (2 * h) 0 (2 * h - 2)) ∈ W.cornerList := by
    simp [Wall.cornerList, Wall.corner, elemWallCorner]
  have hne_mod : ¬ h % 2 = 0 := by omega
  have hc2 : W.subdiv.vertMap (gridVertex (2 * h) (h - 1) (2 * h - 1)) ∈ W.cornerList := by
    simp [Wall.cornerList, Wall.corner, elemWallCorner, hne_mod]
  have hc3 : W.subdiv.vertMap (gridVertex (2 * h) (h - 1) 1) ∈ W.cornerList := by
    simp [Wall.cornerList, Wall.corner, elemWallCorner, hne_mod]
  have htoV_disj : ∀ {cs₁ cs₂ : List (ℕ × ℕ)},
      (∀ p ∈ cs₁, p.2 < 2 * h) → (∀ p ∈ cs₂, p.2 < 2 * h) →
      (∀ p ∈ cs₁, p ∉ cs₂) → ∀ u ∈ toV cs₁, u ∉ toV cs₂ := by
    intro cs₁ cs₂ h1 h2 hdisj u hu1 hu2
    simp only [toV, List.mem_map] at hu1 hu2
    rcases hu1 with ⟨p1, hp1, rfl⟩
    rcases hu2 with ⟨p2, hp2, heq⟩
    obtain ⟨ha, hb⟩ := gridVertex_inj (h2 p2 hp2) (h1 p1 hp1) heq
    exact hdisj p1 hp1 (Prod.ext ha hb ▸ hp2)
  have hdisj_all : ∀ j_up j_dn, j₀ < j_up → j_up < j₃ → j₀ < j_dn → j_dn < j₃ → j_up ≠ j_dn →
      j_up % 2 = 1 - ℓ % 2 → j_dn % 2 = ℓ % 2 →
      (∀ p ∈ elemPathTL ℓ j₀, p ∉ elemPathTR h ℓ j_up) ∧
      (∀ p ∈ elemPathTL ℓ j₀, p ∉ elemPathBL h ℓ j_dn) ∧
      (∀ p ∈ elemPathTL ℓ j₀, p ∉ elemPathBR h ℓ j₃) ∧
      (∀ p ∈ elemPathTR h ℓ j_up, p ∉ elemPathBL h ℓ j_dn) ∧
      (∀ p ∈ elemPathTR h ℓ j_up, p ∉ elemPathBR h ℓ j₃) ∧
      (∀ p ∈ elemPathBL h ℓ j_dn, p ∉ elemPathBR h ℓ j₃) := by
    intro j_up j_dn h1 h2 h3 h4 hne hp1 hp2
    have hTRm := (elemPathTR_ok hl1 hl (by omega) (by omega) hp1).1
    have hBLm := (elemPathBL_ok hmod_h hl1 hl (by omega) (by omega) hp2).1
    refine ⟨fun p hp1' hp2' => ?_, fun p hp1' hp2' => ?_, fun p hp1' hp2' => ?_,
            fun p hp1' hp2' => ?_, fun p hp1' hp2' => ?_, fun p hp1' hp2' => ?_⟩
    · have ha := hcTL_mem p hp1'; have hb := hTRm p hp2'
      rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with rfl | ⟨_, _⟩ <;> omega
    · have ha := hcTL_mem p hp1'; have hb := hBLm p hp2'
      rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with rfl | ⟨_, _⟩ <;> omega
    · have ha := hcTL_mem p hp1'; have hb := hcBR_mem p hp2'
      rcases ha with ⟨_, _, _⟩ | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    · have ha := hTRm p hp1'; have hb := hBLm p hp2'
      rcases ha with rfl | ⟨_, _⟩ <;> rcases hb with h | ⟨_, _⟩
      · injection h; omega
      · omega
      · subst h; omega
      · omega
    · have ha := hTRm p hp1'; have hb := hcBR_mem p hp2'
      rcases ha with rfl | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
    · have ha := hBLm p hp1'; have hb := hcBR_mem p hp2'
      rcases ha with rfl | ⟨_, _⟩ <;> rcases hb with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega
  by_cases hj1p : j₁ % 2 = 1 - ℓ % 2
  · have hj2p : j₂ % 2 = ℓ % 2 := by omega
    obtain ⟨_, hTR_ok⟩ := elemPathTR_ok hl1 hl (by omega) (by omega) hj1p
    obtain ⟨_, hBL_ok⟩ := elemPathBL_ok hmod_h hl1 hl (by omega) (by omega) hj2p
    have hP_TR := lift_elemCoordPathOk W hTR_ok
    have hP_BL := lift_elemCoordPathOk W hBL_ok
    obtain ⟨d01, d02, d03, d12, d13, d23⟩ :=
      hdisj_all j₁ j₂ (by omega) (by omega) (by omega) (by omega) (by omega) hj1p hj2p
    let cs : Fin 4 → List (ℕ × ℕ)
      | ⟨0, _⟩ => elemPathTL ℓ j₀
      | ⟨1, _⟩ => elemPathTR h ℓ j₁
      | ⟨2, _⟩ => elemPathBL h ℓ j₂
      | ⟨3, _⟩ => elemPathBR h ℓ j₃
    have hcs_b : ∀ k : Fin 4, ∀ p ∈ cs k, p.2 < 2 * h := by
      intro k p hp; fin_cases k
      · exact (hcTL_ok.2.2.2.2.1 p hp).2.1
      · exact (hTR_ok.2.2.2.2.1 p hp).2.1
      · exact (hBL_ok.2.2.2.2.1 p hp).2.1
      · exact (hcBR_ok.2.2.2.2.1 p hp).2.1
    refine ⟨fun k => W.subdiv.liftElemPath (toV (cs k)), ?_, hP_TL.2.1, hP_TR.2.1, hP_BL.2.1, hP_BR.2.1, ?_, ?_⟩
    · intro k; fin_cases k; exact hP_TL.1; exact hP_TR.1; exact hP_BL.1; exact hP_BR.1
    · intro k; fin_cases k
      · simpa [cs, toV, hP_TL.2.2.1] using hc0
      · simpa [cs, toV, hP_TR.2.2.1] using hc1
      · simpa [cs, toV, hP_BL.2.2.1] using hc3
      · simpa [cs, toV, hP_BR.2.2.1] using hc2
    · intro a b hab
      have hV : ∀ k : Fin 4, toV (cs k) ≠ [] ∧ (∀ u ∈ toV (cs k), u ∈ elemWallVerts h h) ∧
          (toV (cs k)).Nodup ∧ ∀ i (hi : i + 1 < (toV (cs k)).length),
            (elemWallAdj h h).Adj ((toV (cs k))[i]'(by omega)) ((toV (cs k))[i + 1]'hi) := by
        intro k; fin_cases k; exact hP_TL.2.2.2; exact hP_TR.2.2.2; exact hP_BL.2.2.2; exact hP_BR.2.2.2
      refine W.subdiv.liftElemPath_disjoint (hV a).1 (hV a).2.1 (hV a).2.2.1 (hV a).2.2.2
        (hV b).1 (hV b).2.1 (hV b).2.2.1 (hV b).2.2.2
        (htoV_disj (hcs_b a) (hcs_b b) ?_)
      fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      · exact d01
      · exact d02
      · exact d03
      · exact fun p hp1 hp2 => d01 p hp2 hp1
      · exact d12
      · exact d13
      · exact fun p hp1 hp2 => d02 p hp2 hp1
      · exact fun p hp1 hp2 => d12 p hp2 hp1
      · exact d23
      · exact fun p hp1 hp2 => d03 p hp2 hp1
      · exact fun p hp1 hp2 => d13 p hp2 hp1
      · exact fun p hp1 hp2 => d23 p hp2 hp1
  · have hj1p' : j₁ % 2 = ℓ % 2 := by omega
    have hj2p' : j₂ % 2 = 1 - ℓ % 2 := by omega
    obtain ⟨_, hTR_ok⟩ := elemPathTR_ok hl1 hl (by omega) (by omega) hj2p'
    obtain ⟨_, hBL_ok⟩ := elemPathBL_ok hmod_h hl1 hl (by omega) (by omega) hj1p'
    have hP_TR := lift_elemCoordPathOk W hTR_ok
    have hP_BL := lift_elemCoordPathOk W hBL_ok
    obtain ⟨d02, d01, d03, d21, d23, d13⟩ :=
      hdisj_all j₂ j₁ (by omega) (by omega) (by omega) (by omega) (by omega) hj2p' hj1p'
    let cs : Fin 4 → List (ℕ × ℕ)
      | ⟨0, _⟩ => elemPathTL ℓ j₀
      | ⟨1, _⟩ => elemPathBL h ℓ j₁
      | ⟨2, _⟩ => elemPathTR h ℓ j₂
      | ⟨3, _⟩ => elemPathBR h ℓ j₃
    have hcs_b : ∀ k : Fin 4, ∀ p ∈ cs k, p.2 < 2 * h := by
      intro k p hp; fin_cases k
      · exact (hcTL_ok.2.2.2.2.1 p hp).2.1
      · exact (hBL_ok.2.2.2.2.1 p hp).2.1
      · exact (hTR_ok.2.2.2.2.1 p hp).2.1
      · exact (hcBR_ok.2.2.2.2.1 p hp).2.1
    refine ⟨fun k => W.subdiv.liftElemPath (toV (cs k)), ?_, hP_TL.2.1, hP_BL.2.1, hP_TR.2.1, hP_BR.2.1, ?_, ?_⟩
    · intro k; fin_cases k; exact hP_TL.1; exact hP_BL.1; exact hP_TR.1; exact hP_BR.1
    · intro k; fin_cases k
      · simpa [cs, toV, hP_TL.2.2.1] using hc0
      · simpa [cs, toV, hP_BL.2.2.1] using hc3
      · simpa [cs, toV, hP_TR.2.2.1] using hc1
      · simpa [cs, toV, hP_BR.2.2.1] using hc2
    · intro a b hab
      have hV : ∀ k : Fin 4, toV (cs k) ≠ [] ∧ (∀ u ∈ toV (cs k), u ∈ elemWallVerts h h) ∧
          (toV (cs k)).Nodup ∧ ∀ i (hi : i + 1 < (toV (cs k)).length),
            (elemWallAdj h h).Adj ((toV (cs k))[i]'(by omega)) ((toV (cs k))[i + 1]'hi) := by
        intro k; fin_cases k; exact hP_TL.2.2.2; exact hP_BL.2.2.2; exact hP_TR.2.2.2; exact hP_BR.2.2.2
      refine W.subdiv.liftElemPath_disjoint (hV a).1 (hV a).2.1 (hV a).2.2.1 (hV a).2.2.2
        (hV b).1 (hV b).2.1 (hV b).2.2.1 (hV b).2.2.2
        (htoV_disj (hcs_b a) (hcs_b b) ?_)
      fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      · exact d01
      · exact d02
      · exact d03
      · exact fun p hp1 hp2 => d01 p hp2 hp1
      · exact fun p hp1 hp2 => d21 p hp2 hp1
      · exact d13
      · exact fun p hp1 hp2 => d02 p hp2 hp1
      · exact d21
      · exact d23
      · exact fun p hp1 hp2 => d03 p hp2 hp1
      · exact fun p hp1 hp2 => d13 p hp2 hp1
      · exact fun p hp1 hp2 => d23 p hp2 hp1

end Wall

end

end MinorDecomp
