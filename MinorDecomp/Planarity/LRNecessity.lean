module

public import MinorDecomp.Planarity.LRDef
public import MinorDecomp.Plane.CycleSides
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import MinorDecomp.Wram.FastArithHook

/-!
# Necessity of the Left-Right Criterion

This file proves the forward direction of the de Fraysseix–Rosenstiehl / Brandes left-right
planarity criterion:

* `embedsIn_sphere_imp_hasLRPartition`: if a simple graph `G` embeds in the sphere
  (`G.EmbedsIn 2 True`), then every DFS forest `D : DfsForest G` admits a left-right partition
  (`D.HasLRPartition`).

## Proof overview

Given a closed orientable sphere map `M` (`M.eulerChar = 2`) with 2-coloring `c` and an embedding
`(φ, ψ)` of `G`, the permutation `rot := M.t1 ∘ M.t2` cyclically orders the `c = true` flags at
each vertex. For each back edge `b = (w, a)` whose target `a` is not a DFS root, let `p(a)` be
the incoming flag of `a`'s parent tree edge and `e_a` be the outgoing tree edge of `a` leading
toward `w`. We define

  `side b := decide (rotDist (p a) (dartIn b) < rotDist (p a) (dartOut e_a))`.

The key lemma (`side_eq_true_iff_rotDist_lt`) shows that for any vertex `u < G.n`, distinct
outgoing edges `e₁, e₂` of `u`, and `b₁ ∈ D.returnEdges e₁` with `D.lowpt e₂ < retH D b₁`:

  `side b₁ = true ↔ rotDist (p u) (dartOut e₁) < rotDist (p u) (dartOut e₂)`.

The proof forms the fundamental simple cycle `C₁` of `b₁` (tree path `a₁ ↝ u ↝ w₁` followed by
`b₁`), notes that `p(a₁)` and `dartOut(e₂)` are joined by a walk in `M.graph` avoiding every
vertex of `C₁` (via `parent(a₁) ↝ a'₂ —b'₂→ w'₂ ↝ dst(e₂)` where `b'₂ ∈ D.returnEdges e₂`
achieves `D.lowpt e₂ < height a₁`), and applies `Map.cycle_two_sides` and
`Map.sameFaceSide_of_walk_avoiding_cycle` (`MinorDecomp/Plane/CycleSides.lean`).

Both rules of `D.IsLRPartition side` follow immediately from `side_eq_true_iff_rotDist_lt`:
* **Alike**: `b₁, b₂ ∈ R(e₁)` both compare `e₁` against `e₂` at `u`, so `side b₁ = side b₂`.
* **Opposite**: `b₁ ∈ R(e₁)` checks `e₁ < e₂` at `u` while `b₂ ∈ R(e₂)` checks `e₂ < e₁` at `u`,
  so `side b₁ ≠ side b₂`.
-/

namespace MinorDecomp.Planarity

/-! ## Vertex rotation and `rotDist` in an orientable closed map -/

section MapRot

variable {M : Map} {c : Fin M.F → Bool}

/-- Vertex rotation `τ₁ ∘ τ₂` on flags of `M`. -/
private def vrot (M : Map) (x : Fin M.F) : Fin M.F :=
  M.t1 (M.t2 x)

private theorem c_vrot (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    (x : Fin M.F) : c (vrot M x) = c x :=
  bool_ne2 (hc x).2.2 (hc (M.t2 x)).2.1

private theorem c_vrot_iterate
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    (k : ℕ) (x : Fin M.F) : c ((vrot M)^[k] x) = c x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', c_vrot hc, ih]

private theorem sameVertex_vrot_iterate (M : Map) (k : ℕ) (x : Fin M.F) :
    M.SameVertex x ((vrot M)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((M.sameVertex_t2 _).trans (M.sameVertex_t1 _))

private theorem exists_vrot_iterate_of_sameVertex (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {x y : Fin M.F} (hsv : M.SameVertex x y) (hcy : c x = c y) :
    ∃ k, (vrot M)^[k] x = y := by
  have heq := Map.sameVertex_iff_eqvGen.mp hsv
  have horb : Relation.EqvGen (fun u v => v = M.t2 u ∨ v = M.t1 u) x y :=
    heq.mono fun _ _ h => h.symm
  rcases (DihedralPair.eqvGen_iff_orbits hM.t2_involutive hM.t1_involutive x y).mp horb with
    h | ⟨k, hk⟩
  · exact h
  · exfalso
    have h1 : c ((vrot M)^[k] (M.t2 x)) = c (M.t2 x) := c_vrot_iterate hc k (M.t2 x)
    change (vrot M)^[k] (M.t2 x) = y at hk
    rw [hk] at h1
    exact (hc x).2.2 (h1.symm.trans hcy.symm)

/-- Distance along `vrot M` from `x` to `y` (returns `0` if `y` is not in the `vrot`-orbit of `x`). -/
private noncomputable def rotDist (M : Map) (x y : Fin M.F) : ℕ := by
  classical
  exact if h : ∃ k, (vrot M)^[k] x = y then Nat.find h else 0

private theorem rotDist_spec (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {x y : Fin M.F} (hsv : M.SameVertex x y) (hcy : c x = c y) :
    (vrot M)^[rotDist M x y] x = y ∧
    rotDist M x y < Function.minimalPeriod (vrot M) x ∧
    ∀ j < rotDist M x y, (vrot M)^[j] x ≠ y := by
  classical
  have hex := exists_vrot_iterate_of_sameVertex hM hc hsv hcy
  have hdef : rotDist M x y = Nat.find hex := dite_eq_left_of_eq_true (eq_true hex)
  rw [hdef]
  have hfind : (vrot M)^[Nat.find hex] x = y := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, (vrot M)^[j] x ≠ y := fun j hj => Nat.find_min hex hj
  have hLpos : 0 < Function.minimalPeriod (vrot M) x :=
    DihedralPair.minimalPeriod_pos hM.t2_involutive hM.t1_involutive x
  have hlt : Nat.find hex < Function.minimalPeriod (vrot M) x := by
    by_contra hge; push Not at hge
    have hmod_lt : Nat.find hex % Function.minimalPeriod (vrot M) x < Nat.find hex :=
      lt_of_lt_of_le (Nat.mod_lt _ hLpos) hge
    have hmod_eq : (vrot M)^[Nat.find hex % Function.minimalPeriod (vrot M) x] x = y := by
      rw [Function.iterate_mod_minimalPeriod_eq, hfind]
    exact hmin _ hmod_lt hmod_eq
  exact ⟨hfind, hlt, hmin⟩

private theorem rotDist_eq_zero_iff (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {x y : Fin M.F} (hsv : M.SameVertex x y) (hcy : c x = c y) :
    rotDist M x y = 0 ↔ x = y := by
  have ⟨h1, _, h3⟩ := rotDist_spec hM hc hsv hcy
  constructor
  · intro h0; rw [h0] at h1; exact h1
  · rintro rfl
    by_contra hne
    exact h3 0 (Nat.pos_of_ne_zero hne) rfl

private theorem rotDist_ne_of_ne (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {x y z : Fin M.F} (hxy : M.SameVertex x y) (hxz : M.SameVertex x z)
    (hcy : c x = c y) (hcz : c x = c z) (hne : y ≠ z) :
    rotDist M x y ≠ rotDist M x z := by
  intro heq
  have hy := (rotDist_spec hM hc hxy hcy).1
  have hz := (rotDist_spec hM hc hxz hcz).1
  rw [heq] at hy
  exact hne (hy.symm.trans hz)

/-- Cyclic-order transitivity on the `vrot`-orbit: for three distinct flags `a, b, d` at the same
vertex with equal color, `rotDist a b < rotDist a d ↔ rotDist d a < rotDist d b`. -/
private theorem rotDist_lt_iff_shift (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {a b d : Fin M.F}
    (hab : M.SameVertex a b) (had : M.SameVertex a d)
    (hcb : c a = c b) (hcd : c a = c d)
    (hne_ab : a ≠ b) (hne_ad : a ≠ d) (hne_bd : b ≠ d) :
    rotDist M a b < rotDist M a d ↔ rotDist M d a < rotDist M d b := by
  wr_set L := Function.minimalPeriod (vrot M) a
  have hLa : 0 < L := DihedralPair.minimalPeriod_pos hM.t2_involutive hM.t1_involutive a
  have hLd : Function.minimalPeriod (vrot M) d = L :=
    DihedralPair.minimalPeriod_eq_of_eqvGen hM.t2_involutive hM.t1_involutive
      ((Map.sameVertex_iff_eqvGen.mp had).mono fun _ _ h => h.symm)
  obtain ⟨hb_eq, hb_lt, _⟩ := rotDist_spec hM hc hab hcb
  obtain ⟨hd_eq, hd_lt, _⟩ := rotDist_spec hM hc had hcd
  wr_set kb := rotDist M a b
  wr_set kd := rotDist M a d
  have hkb_pos : 0 < kb := Nat.pos_of_ne_zero fun h => hne_ab ((rotDist_eq_zero_iff hM hc hab hcb).mp h)
  have hkd_pos : 0 < kd := Nat.pos_of_ne_zero fun h => hne_ad ((rotDist_eq_zero_iff hM hc had hcd).mp h)
  have hkb_ne_kd : kb ≠ kd := rotDist_ne_of_ne hM hc hab had hcb hcd hne_bd
  have hda : rotDist M d a = L - kd := by
    have hstep : (vrot M)^[L - kd] d = a := by
      rw [← hd_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hd_lt)]
      exact Function.iterate_minimalPeriod
    obtain ⟨h1, h2, _⟩ := rotDist_spec hM hc had.symm hcd.symm
    rw [hLd] at h2
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hLd]; exact h2)
      (by rw [hLd]; wr_omega)).mp (h1.trans hstep.symm)
  by_cases hlt : kb < kd
  · have hdb : rotDist M d b = L - kd + kb := by
      have hstep : (vrot M)^[L - kd + kb] d = b := by
        rw [← hd_eq, ← Function.iterate_add_apply, show L - kd + kb + kd = kb + L by wr_omega,
          Function.iterate_add_apply, Function.iterate_minimalPeriod, hb_eq]
      obtain ⟨h1, h2, _⟩ := rotDist_spec hM hc (had.symm.trans hab) (hcd.symm.trans hcb)
      rw [hLd] at h2
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hLd]; exact h2)
        (by rw [hLd]; wr_omega)).mp (h1.trans hstep.symm)
    rw [hda, hdb]; wr_omega
  · have hgt : kd < kb := by wr_omega
    have hdb : rotDist M d b = kb - kd := by
      have hstep : (vrot M)^[kb - kd] d = b := by
        rw [← hd_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hb_eq]
      obtain ⟨h1, h2, _⟩ := rotDist_spec hM hc (had.symm.trans hab) (hcd.symm.trans hcb)
      rw [hLd] at h2
      exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by rw [hLd]; exact h2)
        (by rw [hLd]; wr_omega)).mp (h1.trans hstep.symm)
    rw [hda, hdb]; wr_omega

/-- Walking along `vrot` from `x` for `k ≥ 1` steps whose intermediate flags (`1 ≤ j < k`) lie off
a cycle `C` stays on the same `SameFaceSide C`-class as `M.t2 x`. -/
private theorem sameFaceSide_t2_vrot_iterate {C : List (Fin M.F)} {x : Fin M.F} :
    ∀ k : ℕ, 0 < k → (∀ j, 0 < j → j < k → ¬ M.OnCycle C ((vrot M)^[j] x)) →
      M.SameFaceSide C (M.t2 x) ((vrot M)^[k] x)
  | 0, h0, _ => by wr_omega
  | 1, _, _ =>
    Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
  | k + 2, _, hoff => by
    have hprev : M.SameFaceSide C (M.t2 x) ((vrot M)^[k + 1] x) :=
      sameFaceSide_t2_vrot_iterate (k + 1) (by wr_omega) (fun j h1 h2 => hoff j h1 (by wr_omega))
    have ht2 : M.SameFaceSide C ((vrot M)^[k + 1] x) (M.t2 ((vrot M)^[k + 1] x)) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hoff (k + 1) (by wr_omega) (by wr_omega)⟩)
    have ht1 : M.SameFaceSide C (M.t2 ((vrot M)^[k + 1] x)) ((vrot M)^[k + 2] x) := by
      have hsucc : (vrot M)^[k + 2] x = M.t1 (M.t2 ((vrot M)^[k + 1] x)) :=
        Function.iterate_succ_apply' (vrot M) (k + 1) x
      rw [hsucc]
      exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
    exact Relation.EqvGen.trans _ _ _ hprev (Relation.EqvGen.trans _ _ _ ht2 ht1)

/-- At a vertex `v` of a cycle `C` where the two `c = true` cycle flags are `x` and `y` (`x ≠ y`),
if no other `c = true` flag at `v` lies on `C`, then:
1. `M.SameFaceSide C (M.t2 x) y`, and
2. for any third `c = true` flag `z` at `v`:
   - `rotDist M x z < rotDist M x y → M.SameFaceSide C (M.t2 x) z`,
   - `rotDist M x y < rotDist M x z → M.SameFaceSide C x z`. -/
private theorem cycle_vertex_sides (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {C : List (Fin M.F)} {x y : Fin M.F}
    (hxy : M.SameVertex x y) (hcx : c x = true) (hcy : c y = true) (hne : x ≠ y)
    (honly : ∀ z : Fin M.F, M.SameVertex x z → c z = true → M.OnCycle C z → z = x ∨ z = y) :
    M.SameFaceSide C (M.t2 x) y ∧
    (∀ z : Fin M.F, M.SameVertex x z → c z = true → z ≠ x → z ≠ y →
      (rotDist M x z < rotDist M x y → M.SameFaceSide C (M.t2 x) z) ∧
      (rotDist M x y < rotDist M x z → M.SameFaceSide C x z)) := by
  wr_set L := Function.minimalPeriod (vrot M) x
  have hLpos : 0 < L := DihedralPair.minimalPeriod_pos hM.t2_involutive hM.t1_involutive x
  obtain ⟨hy_eq, hy_lt, hy_min⟩ := rotDist_spec hM hc hxy (hcx.trans hcy.symm)
  wr_set ky := rotDist M x y
  have hky_pos : 0 < ky := Nat.pos_of_ne_zero fun h =>
    hne ((rotDist_eq_zero_iff hM hc hxy (hcx.trans hcy.symm)).mp h)
  have hoff_xy : ∀ j, 0 < j → j < ky → ¬ M.OnCycle C ((vrot M)^[j] x) := by
    intro j hj1 hj2 hon
    have hcz : c ((vrot M)^[j] x) = true := (c_vrot_iterate hc j x).trans hcx
    rcases honly _ (sameVertex_vrot_iterate M j x) hcz hon with heq | heq
    · have h0 : j = 0 := (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by wr_omega) hLpos).mp heq
      wr_omega
    · exact hy_min j hj2 heq
  have hoff_yx : ∀ j, 0 < j → j < L - ky → ¬ M.OnCycle C ((vrot M)^[j] y) := by
    intro j hj1 hj2 hon
    have heq_it : (vrot M)^[j] y = (vrot M)^[j + ky] x := by
      rw [← hy_eq, ← Function.iterate_add_apply]
    rw [heq_it] at hon
    have hcz : c ((vrot M)^[j + ky] x) = true := (c_vrot_iterate hc (j + ky) x).trans hcx
    rcases honly _ (sameVertex_vrot_iterate M (j + ky) x) hcz hon with heq | heq
    · have h0 : j + ky = 0 :=
        (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by wr_omega) hLpos).mp heq
      wr_omega
    · have h1 : j + ky = ky :=
        (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (by wr_omega) hy_lt).mp (heq.trans hy_eq.symm)
      wr_omega
  have hside_xy : M.SameFaceSide C (M.t2 x) y := by
    rw [← hy_eq]
    exact sameFaceSide_t2_vrot_iterate ky hky_pos hoff_xy
  have hside_yx : M.SameFaceSide C (M.t2 y) x := by
    have hstep : (vrot M)^[L - ky] y = x := by
      rw [← hy_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hy_lt)]
      exact Function.iterate_minimalPeriod
    rw [← hstep]
    exact sameFaceSide_t2_vrot_iterate (L - ky) (by wr_omega) hoff_yx
  refine ⟨hside_xy, fun z hxz hcz hzx hzy => ?_⟩
  obtain ⟨hz_eq, hz_lt, _⟩ := rotDist_spec hM hc hxz (hcx.trans hcz.symm)
  wr_set kz := rotDist M x z
  have hkz_pos : 0 < kz := Nat.pos_of_ne_zero fun h =>
    hzx.symm ((rotDist_eq_zero_iff hM hc hxz (hcx.trans hcz.symm)).mp h)
  constructor
  · intro hlt
    rw [← hz_eq]
    exact sameFaceSide_t2_vrot_iterate kz hkz_pos (fun j h1 h2 => hoff_xy j h1 (by wr_omega))
  · intro hgt
    have hstep : (vrot M)^[kz - ky] y = z := by
      rw [← hy_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hgt), hz_eq]
    have h1 : M.SameFaceSide C (M.t2 y) z := by
      rw [← hstep]
      exact sameFaceSide_t2_vrot_iterate (kz - ky) (by wr_omega) (fun j h1 h2 => hoff_yx j h1 (by wr_omega))
    exact Relation.EqvGen.trans _ (M.t2 y) _ hside_yx.symm h1

/-- In an oriented simple cycle `C` (`2 ≤ C.length`, all flags having `c = true`), at each vertex
`C[k]` the unique two `c = true` flags on `C` are the incoming flag `M.t0 (M.t2 C[prev])` and the
outgoing flag `C[k]`. -/
private theorem cycle_oriented_only (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (hC2 : 2 ≤ C.length) (hCc : ∀ f ∈ C, c f = true)
    (k : Fin C.length) :
    let x := M.t0 (M.t2 (C[(k.1 + C.length - 1) % C.length]'(Nat.mod_lt _ (Fin.pos k))))
    let y := C[k.1]'k.2
    M.SameVertex x y ∧ c x = true ∧ c y = true ∧ x ≠ y ∧
    (∀ z : Fin M.F, M.SameVertex x z → c z = true → M.OnCycle C z → z = x ∨ z = y) := by
  wr_set prevIdx : Fin C.length := ⟨(k.1 + C.length - 1) % C.length, Nat.mod_lt _ (Fin.pos k)⟩
  wr_set x := M.t0 (M.t2 (C[(k.1 + C.length - 1) % C.length]'(Nat.mod_lt _ (Fin.pos k))))
  wr_set y := C[k.1]'k.2
  have hnext_prev : (prevIdx.1 + 1) % C.length = k.1 := by
    have : (prevIdx.1 + 1) % C.length = (k.1 + C.length) % C.length := by
      dsimp only [prevIdx]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by wr_omega)]
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
  have hprev_sv : M.SameVertex (M.t0 C[prevIdx]) y := by
    have h := hC.2.2.2 prevIdx
    have hget : C[(prevIdx.1 + 1) % C.length]'(Nat.mod_lt _ (Fin.pos prevIdx)) = y := by
      dsimp only [y]; congr 1
    rwa [hget] at h
  have hxy : M.SameVertex x y := by
    dsimp only [x]; rw [hM.t0_t2]
    exact (M.sameVertex_t2 _).symm.trans hprev_sv
  have hcy : c y = true := hCc y (List.getElem_mem k.2)
  have hcx : c x = true :=
    bool_ne2 (hc C[prevIdx]).2.2 (hc (M.t2 C[prevIdx])).1 |>.trans
      (hCc _ (List.getElem_mem prevIdx.2))
  have hprev_ne_k : prevIdx ≠ k := by
    intro heq
    have h1 : (prevIdx.1 + 1) % C.length = (k.1 + 1) % C.length := by rw [heq]
    rw [hnext_prev] at h1
    by_cases hlt : k.1 + 1 < C.length
    · rw [Nat.mod_eq_of_lt hlt] at h1; wr_omega
    · have : k.1 + 1 = C.length := by wr_omega
      rw [this, Nat.mod_self] at h1; wr_omega
  have hne : x ≠ y := by
    intro heq
    have hse1 : M.SameEdge C[prevIdx] x := (M.sameEdge_t2 _).trans (M.sameEdge_t0 _)
    have hse : M.SameEdge C[prevIdx] C[k] := hse1.trans (congrArg (Quot.mk M.eStep) heq)
    exact hC.2.2.1 prevIdx k hprev_ne_k hse
  refine ⟨hxy, hcx, hcy, hne, fun z hxz hcz ⟨f, hf, hse⟩ => ?_⟩
  rcases List.mem_iff_getElem.mp hf with ⟨j, hj, rfl⟩
  have hcf : c C[j] = true := hCc _ (List.getElem_mem hj)
  rcases (M.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
  · have hsv_jk : M.SameVertex C[j] C[k] := hxz.symm.trans hxy
    have hjk : (⟨j, hj⟩ : Fin C.length) = k := by
      by_contra hne_jk; exact hC.2.1 ⟨j, hj⟩ k hne_jk hsv_jk
    right; exact congrArg (fun i : Fin C.length => C[i]) hjk
  · exfalso; exact (hc C[j]).1 (hcz.trans hcf.symm)
  · exfalso; exact (hc C[j]).2.2 (hcz.trans hcf.symm)
  · have hmod_lt : (j + 1) % C.length < C.length := Nat.mod_lt _ (Fin.pos k)
    have hsv_jnext : M.SameVertex (M.t0 (M.t2 C[j])) (C[(j + 1) % C.length]'hmod_lt) := by
      rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm.trans (hC.2.2.2 ⟨j, hj⟩)
    have hsv_eq : M.SameVertex (C[(j + 1) % C.length]'hmod_lt) C[k] :=
      hsv_jnext.symm.trans (hxz.symm.trans hxy)
    have hnext_eq : (⟨(j + 1) % C.length, hmod_lt⟩ : Fin C.length) = k := by
      by_contra hne_nk; exact hC.2.1 _ k hne_nk hsv_eq
    have hj_eq : (⟨j, hj⟩ : Fin C.length) = prevIdx := by
      have hv : (j + 1) % C.length = k.1 := congrArg Fin.val hnext_eq
      apply Fin.ext; dsimp only [prevIdx]
      by_cases h1 : j + 1 < C.length
      · rw [Nat.mod_eq_of_lt h1] at hv
        have : k.1 + C.length - 1 = j + C.length := by wr_omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · have hjlast : j + 1 = C.length := by wr_omega
        rw [hjlast, Nat.mod_self] at hv
        have : k.1 + C.length - 1 = j := by wr_omega
        rw [this, Nat.mod_eq_of_lt hj]
    left; dsimp only [x]; congr 3; exact congrArg Fin.val hj_eq

/-- In an oriented simple cycle `C` (`2 ≤ C.length`, all flags having `c = true`), all flags in `C`
lie in the same `SameFaceSide C`-class. -/
private theorem cycle_oriented_all_same (hM : M.IsClosed)
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {C : List (Fin M.F)} (hC : M.IsCycle C) (hC2 : 2 ≤ C.length) (hCc : ∀ f ∈ C, c f = true)
    (i : Fin C.length) :
    M.SameFaceSide C (C[0]'(by wr_omega)) (C[i.1]'i.2) := by
  suffices ∀ m (hm : m < C.length), M.SameFaceSide C (C[0]'(by wr_omega)) (C[m]'hm) from
    this i.1 i.2
  intro m
  induction m with
  | zero => intro _; exact Relation.EqvGen.refl _
  | succ m ihm =>
    intro hm
    have hprev := ihm (by wr_omega)
    have honly := cycle_oriented_only hM hc hC hC2 hCc ⟨m + 1, hm⟩
    have hstep := (cycle_vertex_sides hM hc honly.1 honly.2.1 honly.2.2.1
      honly.2.2.2.1 honly.2.2.2.2).1
    have hidx : (m + 1 + C.length - 1) % C.length = m := by
      have : m + 1 + C.length - 1 = m + C.length := by wr_omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    have hget : C[(m + 1 + C.length - 1) % C.length]'(Nat.mod_lt _ (by wr_omega)) = C[m]'(by wr_omega) := by
      congr 1
    dsimp only at hstep
    rw [hget, hM.t0_t2, hM.t2_t2] at hstep
    have ht0 : M.SameFaceSide C (C[m]'(by wr_omega)) (M.t0 (C[m]'(by wr_omega))) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    exact Relation.EqvGen.trans _ _ _ hprev (Relation.EqvGen.trans _ _ _ ht0 hstep)

end MapRot

/-! ## DFS tree paths and fundamental cycles in the sphere map -/

section Necessity

variable {G : Graph}

/-- Tree path of vertices from an ancestor `a` down to a descendant `w` (list of tree edges from
`a` to `w`). Built by recursion on `D.height w - D.height a`. -/
private noncomputable def treePathEdges (D : DfsForest G) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, a, w =>
    if w = a then []
    else
      match D.parentEdge w with
      | none => []
      | some e => treePathEdges D k a (D.edgeSrc e) ++ [e]

private theorem treePathEdges_spec (hG : G.IsSimple) (D : DfsForest G) :
    ∀ k a w, w < G.n → D.Anc a w → D.height w - D.height a ≤ k →
      let es := treePathEdges D k a w
      es.length = D.height w - D.height a ∧
      (∀ e ∈ es, e < G.m ∧ D.isTree e = true ∧ D.Anc a (D.edgeSrc e) ∧ D.Anc (D.edgeDst e) w) ∧
      (∀ i : Fin es.length, D.height (D.edgeSrc es[i]) = D.height a + i.1 ∧
        D.height (D.edgeDst es[i]) = D.height a + i.1 + 1) ∧
      (∀ (h0 : 0 < es.length), D.edgeSrc es[0] = a) ∧
      (∀ (h0 : 0 < es.length), D.edgeDst (es[es.length - 1]'(by wr_omega)) = w) ∧
      (∀ i : ℕ, (hi : i + 1 < es.length) → D.edgeDst (es[i]'(by wr_omega)) = D.edgeSrc es[i + 1]) := by
  intro k
  induction k with
  | zero =>
    intro a w hw hanc hle
    have hh := (D.anc_lt_and_height hG hw hanc).2
    have heq_h : D.height w = D.height a := by wr_omega
    have heq : a = w := by
      cases Relation.ReflTransGen.cases_tail hanc with
      | inl h => exact h.symm
      | inr h =>
        obtain ⟨z, h1, hstep⟩ := h
        have hp := D.parent_height hG hw hstep
        obtain ⟨e, hpe, hsrc⟩ := hstep
        have hz_lt : z < G.n := by
          have hs := D.parentEdge_spec w hw; rw [hpe] at hs; rw [← hsrc]; exact (D.edge_lt hG hs.1).1
        have h3 := (D.anc_lt_and_height hG hz_lt h1).2
        wr_omega
    simp [treePathEdges, heq]
  | succ k ih =>
    intro a w hw hanc hle
    by_cases hwa : w = a
    · subst hwa; simp [treePathEdges]
    · rcases Relation.ReflTransGen.cases_tail hanc with heq | ⟨z, hanc_z, ⟨e, hpe, hsrc⟩⟩
      · exact absurd heq hwa
      · have hs := D.parentEdge_spec w hw
        rw [hpe] at hs
        obtain ⟨he_lt, htree_e, hdst_e, _⟩ := hs
        have hz_lt : z < G.n := by rw [← hsrc]; exact (D.edge_lt hG he_lt).1
        have hhz : D.height w = D.height z + 1 := by
          have := D.tree_height_succ hG he_lt htree_e
          rw [hdst_e, hsrc] at this; exact this
        have hha_le_z : D.height a ≤ D.height z := (D.anc_lt_and_height hG hz_lt hanc_z).2.1
        wr_set pref := treePathEdges D k a z
        have hih := ih a z hz_lt hanc_z (by wr_omega)
        have hgoal_eq : treePathEdges D (k + 1) a w = pref ++ [e] := by
          simp [treePathEdges, hwa, hpe, hsrc, pref]
        suffices ∀ es : List ℕ, es = pref ++ [e] →
            es.length = D.height w - D.height a ∧
            (∀ e ∈ es, e < G.m ∧ D.isTree e = true ∧ D.Anc a (D.edgeSrc e) ∧ D.Anc (D.edgeDst e) w) ∧
            (∀ i : Fin es.length, D.height (D.edgeSrc es[i]) = D.height a + i.1 ∧
              D.height (D.edgeDst es[i]) = D.height a + i.1 + 1) ∧
            (∀ (h0 : 0 < es.length), D.edgeSrc es[0] = a) ∧
            (∀ (h0 : 0 < es.length), D.edgeDst (es[es.length - 1]'(by wr_omega)) = w) ∧
            (∀ i : ℕ, (hi : i + 1 < es.length) → D.edgeDst (es[i]'(by wr_omega)) = D.edgeSrc es[i + 1]) by
          exact this _ hgoal_eq
        rintro _ rfl
        obtain ⟨hlen, hmem, hhts, hfirst, hlast, hchain⟩ := hih
        have hlen_pref : pref.length = D.height z - D.height a := hlen
        have hstep_zw : IsParent D.parentEdge D.edgeSrc z w := ⟨e, hpe, hsrc⟩
        refine ⟨by rw [List.length_append, List.length_singleton, hlen_pref]; wr_omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro e' he'
          rw [List.mem_append, List.mem_singleton] at he'
          rcases he' with h1 | rfl
          · obtain ⟨h1, h2, h3, h4⟩ := hmem e' h1
            exact ⟨h1, h2, h3, Relation.ReflTransGen.tail h4 hstep_zw⟩
          · exact ⟨he_lt, htree_e, hsrc ▸ hanc_z, hdst_e ▸ Relation.ReflTransGen.refl⟩
        · intro i
          have hlen_app : (pref ++ [e]).length = pref.length + 1 := by simp
          rcases Nat.lt_succ_iff_lt_or_eq.mp (by have := i.2; wr_omega : i.1 < pref.length + 1) with hlt | heqi
          · have hget : (pref ++ [e])[i] = pref[i.1]'hlt := List.getElem_append_left hlt
            rw [hget]
            exact hhts ⟨i.1, hlt⟩
          · have hget : (pref ++ [e])[i] = e := by
              change (pref ++ [e])[i.1]'i.2 = e
              rw [List.getElem_append_right (by wr_omega)]; simp [heqi]
            rw [hget, hsrc, hdst_e]
            wr_omega
        · intro h0
          by_cases hplen : pref.length = 0
          · have hpref_nil : pref = [] := List.eq_nil_of_length_eq_zero hplen
            have hza : a = z := by
              cases Relation.ReflTransGen.cases_tail hanc_z with
              | inl h => exact h.symm
              | inr h =>
                obtain ⟨z', h1', hst'⟩ := h
                have hp' := D.parent_height hG hz_lt hst'
                obtain ⟨e', hpe', hsrc'⟩ := hst'
                have hz'_lt : z' < G.n := by
                  have hs' := D.parentEdge_spec z hz_lt; rw [hpe'] at hs'; rw [← hsrc']; exact (D.edge_lt hG hs'.1).1
                have h3' := (D.anc_lt_and_height hG hz'_lt h1').2
                wr_omega
            simp only [hpref_nil, List.nil_append, List.getElem_cons_zero]
            exact hsrc.trans hza.symm
          · have hp0 : 0 < pref.length := Nat.pos_of_ne_zero hplen
            rw [List.getElem_append_left hp0]
            exact hfirst hp0
        · intro h0
          have hlen_app : (pref ++ [e]).length = pref.length + 1 := by simp
          rw [List.getElem_append_right (by wr_omega)]
          simp [hdst_e]
        · intro i hi
          have hlen_app : (pref ++ [e]).length = pref.length + 1 := by simp
          by_cases hil : i + 1 < pref.length
          · rw [List.getElem_append_left (by wr_omega : i < pref.length), List.getElem_append_left hil]
            exact hchain i hil
          · have hieq : i = pref.length - 1 := by wr_omega
            have hp0 : 0 < pref.length := by wr_omega
            have hgi : (pref ++ [e])[i]'(by wr_omega) = pref[pref.length - 1]'(by wr_omega) := by
              rw [List.getElem_append_left (by wr_omega : i < pref.length)]; congr 1
            have hgi1 : (pref ++ [e])[i + 1]'hi = e := by
              rw [List.getElem_append_right (by wr_omega)]; simp [hieq, Nat.sub_add_cancel hp0]
            rw [hgi, hgi1, hlast hp0, hsrc]

/-- Given a sphere embedding of `G` in `M` with orientable 2-coloring `c`, canonicalize each edge
`e < G.m` of `D` to its unique `c = true` flag `dartOut e` at `D.edgeSrc e` (whose `t0` is at
`D.edgeDst e`, and whose `dartIn e := M.t0 (M.t2 (dartOut e))` is the `c = true` flag at
`D.edgeDst e`). -/
private theorem exists_oriented_darts (hG : G.IsSimple) (D : DfsForest G)
    {M : Map} (hM : M.IsClosed) {c : Fin M.F → Bool}
    (hc : ∀ x, c (M.t0 x) ≠ c x ∧ c (M.t1 x) ≠ c x ∧ c (M.t2 x) ≠ c x)
    {φ : ℕ → Fin M.F} {ψ : Fin G.m → Fin M.F}
    (hψ_inj : ∀ i j : Fin G.m, M.SameEdge (ψ i) (ψ j) → i = j)
    (hψ_ends : ∀ j : Fin G.m, M.SameVertex (ψ j) (φ (G.edge j).1) ∧ M.SameVertex (M.t0 (ψ j)) (φ (G.edge j).2)) :
    ∃ dartOut : Fin G.m → Fin M.F,
      (∀ e, c (dartOut e) = true) ∧
      (∀ e, M.SameEdge (dartOut e) (ψ e)) ∧
      (∀ e, M.SameVertex (dartOut e) (φ (D.edgeSrc e.1))) ∧
      (∀ e, M.SameVertex (M.t0 (dartOut e)) (φ (D.edgeDst e.1))) ∧
      (∀ e₁ e₂, M.SameEdge (dartOut e₁) (dartOut e₂) → e₁ = e₂) := by
  classical
  -- Helper: given a flag `x`, pick either `x` or `M.t2 x` so that `c = true`.
  let posOf : Fin M.F → Fin M.F := fun x => if c x = true then x else M.t2 x
  have hpos_c : ∀ x, c (posOf x) = true := by
    intro x; dsimp only [posOf]
    split_ifs with h
    · exact h
    · have hf : c x = false := Bool.eq_false_iff.mpr h
      have hne := (hc x).2.2; rw [hf] at hne
      cases h2 : c (M.t2 x) <;> simp_all
  have hpos_sv : ∀ x, M.SameVertex (posOf x) x := by
    intro x; dsimp only [posOf]; split_ifs
    · rfl
    · exact (M.sameVertex_t2 x).symm
  have hpos_se : ∀ x, M.SameEdge (posOf x) x := by
    intro x; dsimp only [posOf]; split_ifs
    · rfl
    · exact (M.sameEdge_t2 x).symm
  have hpos_t0_sv : ∀ x, M.SameVertex (M.t0 (posOf x)) (M.t0 x) := by
    intro x; dsimp only [posOf]; split_ifs
    · rfl
    · rw [hM.t0_t2]; exact (M.sameVertex_t2 _).symm
  -- Orient `ψ e` so its vertex is `D.edgeSrc e.1` and its `t0`-vertex is `D.edgeDst e.1`.
  let rawOut : Fin G.m → Fin M.F := fun e =>
    if (G.edge e).1 = D.edgeSrc e.1 then ψ e else M.t0 (ψ e)
  have hraw : ∀ e : Fin G.m,
      M.SameEdge (rawOut e) (ψ e) ∧
      M.SameVertex (rawOut e) (φ (D.edgeSrc e.1)) ∧
      M.SameVertex (M.t0 (rawOut e)) (φ (D.edgeDst e.1)) := by
    intro e
    have hjoins := D.edge_joins e.1 e.2
    have hne_end : (G.edge e).1 ≠ (G.edge e).2 := hG.2.1 _ (List.getElem_mem e.2)
    dsimp only [rawOut]
    split_ifs with h1
    · rcases hjoins with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨rfl, (hψ_ends e).1.trans (by rw [ha]), (hψ_ends e).2.trans (by rw [hb])⟩
      · exfalso; exact hne_end (h1.trans hb.symm)
    · rcases hjoins with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact absurd ha h1
      · refine ⟨(M.sameEdge_t0 (ψ e)).symm, (hψ_ends e).2.trans (by rw [hb]), ?_⟩
        rw [hM.t0_t0]; exact (hψ_ends e).1.trans (by rw [ha])
  let dartOut : Fin G.m → Fin M.F := fun e => posOf (rawOut e)
  refine ⟨dartOut, fun e => hpos_c _, fun e => (hpos_se _).trans (hraw e).1,
    fun e => (hpos_sv _).trans (hraw e).2.1,
    fun e => (hpos_t0_sv _).trans (hraw e).2.2,
    fun e₁ e₂ hse => hψ_inj e₁ e₂ (((hpos_se _).trans (hraw e₁).1).symm.trans (hse.trans ((hpos_se _).trans (hraw e₂).1)))⟩

/-- Lift a sequence of vertices in `G` joined by adjacent edges in `G` (avoiding a set of vertices)
to a walk in `M.graph` avoiding the corresponding vertices of `M`. -/
private theorem graph_adj_of_edge (hG : G.IsSimple) (D : DfsForest G)
    {M : Map} (hM : M.IsClosed) {φ : ℕ → Fin M.F}
    (hφ_inj : ∀ u < G.n, ∀ v < G.n, M.SameVertex (φ u) (φ v) → u = v)
    {dartOut : Fin G.m → Fin M.F}
    (hsrc : ∀ e, M.SameVertex (dartOut e) (φ (D.edgeSrc e.1)))
    (hdst : ∀ e, M.SameVertex (M.t0 (dartOut e)) (φ (D.edgeDst e.1)))
    (e : Fin G.m) :
    M.graph.Adj (Quot.mk M.vStep (φ (D.edgeSrc e.1))) (Quot.mk M.vStep (φ (D.edgeDst e.1))) := by
  have ⟨hs_lt, hd_lt, hne_sd⟩ := D.edge_lt hG e.2
  refine (hM.graph_adj_iff).mpr ⟨fun h => hne_sd (hφ_inj _ hs_lt _ hd_lt h), dartOut e,
    hsrc e, hdst e⟩

/-- Walk in `M.graph` along the tree path from `w` up to ancestor `a`, avoiding every vertex of
a cycle `C` provided every vertex `z` with `D.Anc a z ∧ D.Anc z w` avoids `C`. -/
private theorem walk_tree_up_avoiding (hG : G.IsSimple) (D : DfsForest G)
    {M : Map} (hM : M.IsClosed) {φ : ℕ → Fin M.F}
    (hφ_inj : ∀ u < G.n, ∀ v < G.n, M.SameVertex (φ u) (φ v) → u = v)
    {dartOut : Fin G.m → Fin M.F}
    (hsrc : ∀ e, M.SameVertex (dartOut e) (φ (D.edgeSrc e.1)))
    (hdst : ∀ e, M.SameVertex (M.t0 (dartOut e)) (φ (D.edgeDst e.1)))
    {C : List (Fin M.F)} :
    ∀ k a w, w < G.n → D.Anc a w → D.height w - D.height a ≤ k →
      (∀ z, D.Anc a z → D.Anc z w → ∀ f ∈ C, Quot.mk M.vStep f ≠ Quot.mk M.vStep (φ z)) →
      ∃ p : M.graph.Walk (Quot.mk M.vStep (φ w)) (Quot.mk M.vStep (φ a)),
        ∀ x ∈ p.support, ∀ f ∈ C, Quot.mk M.vStep f ≠ x := by
  intro k
  induction k with
  | zero =>
    intro a w hw hanc hle hav
    have hh := (D.anc_lt_and_height hG hw hanc).2
    have heq : a = w := by
      cases Relation.ReflTransGen.cases_tail hanc with
      | inl h => exact h.symm
      | inr h =>
        obtain ⟨z, h1, hstep⟩ := h
        have hp := D.parent_height hG hw hstep
        obtain ⟨e, hpe, hsrc'⟩ := hstep
        have hz_lt : z < G.n := by
          have hs := D.parentEdge_spec w hw; rw [hpe] at hs; rw [← hsrc']; exact (D.edge_lt hG hs.1).1
        have h3 := (D.anc_lt_and_height hG hz_lt h1).2
        wr_omega
    subst heq
    exact ⟨SimpleGraph.Walk.nil, fun x hx f hf => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      rw [hx]; exact hav a Relation.ReflTransGen.refl Relation.ReflTransGen.refl f hf⟩
  | succ k ih =>
    intro a w hw hanc hle hav
    by_cases hwa : w = a
    · subst hwa
      exact ⟨SimpleGraph.Walk.nil, fun x hx f hf => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        rw [hx]; exact hav w Relation.ReflTransGen.refl Relation.ReflTransGen.refl f hf⟩
    · rcases Relation.ReflTransGen.cases_tail hanc with heq | ⟨z, hanc_z, ⟨e, hpe, hsrc'⟩⟩
      · exact absurd heq hwa
      · have hs := D.parentEdge_spec w hw; rw [hpe] at hs
        obtain ⟨he_lt, htree_e, hdst_e, _⟩ := hs
        have hz_lt : z < G.n := by rw [← hsrc']; exact (D.edge_lt hG he_lt).1
        have hhz : D.height w = D.height z + 1 := by
          have := D.tree_height_succ hG he_lt htree_e
          rw [hdst_e, hsrc'] at this; exact this
        have hstep_zw : IsParent D.parentEdge D.edgeSrc z w := ⟨e, hpe, hsrc'⟩
        have hadj : M.graph.Adj (Quot.mk M.vStep (φ w)) (Quot.mk M.vStep (φ z)) := by
          have h := graph_adj_of_edge hG D hM hφ_inj hsrc hdst ⟨e, he_lt⟩
          rw [hsrc', hdst_e] at h
          exact h.symm
        obtain ⟨p, hp⟩ := ih a z hz_lt hanc_z (by wr_omega)
          (fun x h1 h2 => hav x h1 (Relation.ReflTransGen.tail h2 hstep_zw))
        refine ⟨SimpleGraph.Walk.cons hadj p, fun x hx f hf => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hav w hanc Relation.ReflTransGen.refl f hf
        · exact hp x hx' f hf

/-- Two ancestors of a common vertex `w < G.n` with equal height must be identical. -/
private theorem anc_eq_of_common_desc_height_eq (hG : G.IsSimple) (D : DfsForest G)
    {x y w : ℕ} (hw : w < G.n) (hx : D.Anc x w) (hy : D.Anc y w) (hht : D.height x = D.height y) :
    x = y := by
  have hx_lt : x < G.n := (D.anc_lt_and_height hG hw hx).1
  have hy_lt : y < G.n := (D.anc_lt_and_height hG hw hy).1
  rcases D.anc_total_of_common_desc hG hw hx hy with h | h
  · cases Relation.ReflTransGen.cases_tail h with
    | inl heq => exact heq.symm
    | inr h' =>
      obtain ⟨z, h1, hst⟩ := h'
      have hp := D.parent_height hG hy_lt hst
      obtain ⟨e', hpe', hsrc'⟩ := hst
      have hz_lt : z < G.n := by
        have hs := D.parentEdge_spec y hy_lt; rw [hpe'] at hs; rw [← hsrc']; exact (D.edge_lt hG hs.1).1
      have h3 := (D.anc_lt_and_height hG hz_lt h1).2; wr_omega
  · cases Relation.ReflTransGen.cases_tail h with
    | inl heq => exact heq
    | inr h' =>
      obtain ⟨z, h1, hst⟩ := h'
      have hp := D.parent_height hG hx_lt hst
      obtain ⟨e', hpe', hsrc'⟩ := hst
      have hz_lt : z < G.n := by
        have hs := D.parentEdge_spec x hx_lt; rw [hpe'] at hs; rw [← hsrc']; exact (D.edge_lt hG hs.1).1
      have h3 := (D.anc_lt_and_height hG hz_lt h1).2; wr_omega

set_option maxHeartbeats 400000 in
/-- **Forward direction of the Left-Right Criterion**: every simple graph that embeds in the sphere
admits a left-right partition on every DFS forest `D`. -/
public theorem embedsIn_sphere_imp_hasLRPartition {G : Graph} (hG : G.IsSimple)
    (hEmb : G.EmbedsIn 2 True) (D : DfsForest G) : D.HasLRPartition := by
  classical
  obtain ⟨M, hM, hχ, hOriIff, φ, ψ, hφ_inj, hψ_inj, hψ_ends⟩ := hEmb
  obtain ⟨c, hc⟩ := hOriIff.mpr trivial
  obtain ⟨dartOut, hdart_c, _, hdart_src, hdart_dst, hdart_inj⟩ :=
    exists_oriented_darts hG D hM hc hψ_inj hψ_ends
  -- Incoming `c = true` flag of edge `e` (at `D.edgeDst e`).
  let dartIn : Fin G.m → Fin M.F := fun e => M.t0 (M.t2 (dartOut e))
  have hdartIn_c : ∀ e, c (dartIn e) = true := fun e =>
    bool_ne2 (hc (dartOut e)).2.2 (hc (M.t2 (dartOut e))).1 |>.trans (hdart_c e)
  have hdartIn_sv : ∀ e, M.SameVertex (dartIn e) (φ (D.edgeDst e.1)) := fun e => by
    dsimp only [dartIn]; rw [hM.t0_t2]
    exact (M.sameVertex_t2 _).symm.trans (hdart_dst e)
  have hdartIn_se : ∀ e, M.SameEdge (dartIn e) (dartOut e) := fun e =>
    (M.sameEdge_t0 _).symm.trans (M.sameEdge_t2 _).symm
  -- Parent incoming `c = true` flag for every non-root vertex `v < G.n`.
  let pFlag : ∀ v, v < G.n → D.parentEdge v ≠ none → Fin M.F := fun v hv hne =>
    match hpe : D.parentEdge v with
    | none => False.elim (hne hpe)
    | some e =>
      have hs := D.parentEdge_spec v hv
      have he_lt : e < G.m := by rw [hpe] at hs; exact hs.1
      dartIn ⟨e, he_lt⟩
  have hpFlag_props : ∀ v hv hne, ∃ (e : Fin G.m),
      D.parentEdge v = some e.1 ∧ pFlag v hv hne = dartIn e ∧
      D.isTree e.1 = true ∧ D.edgeDst e.1 = v ∧
      c (pFlag v hv hne) = true ∧ M.SameVertex (pFlag v hv hne) (φ v) := by
    intro v hv hne
    cases hpe : D.parentEdge v with
    | none => exact False.elim (hne hpe)
    | some e =>
      have hs := D.parentEdge_spec v hv
      rw [hpe] at hs
      have hp_eq : pFlag v hv hne = dartIn ⟨e, hs.1⟩ := by
        dsimp only [pFlag]; split <;> simp_all
      refine ⟨⟨e, hs.1⟩, rfl, hp_eq, hs.2.1, hs.2.2.1, hp_eq ▸ hdartIn_c _,
        hp_eq ▸ (hdartIn_sv ⟨e, hs.1⟩).trans (by rw [hs.2.2.1])⟩
  -- Define `side b` for every edge `b`: if `b` is a back edge with non-root `a = D.edgeDst b`
  -- (so `0 < D.height a`), let `e_a` be the first tree edge on `treePathEdges D G.n a (D.edgeSrc b)`
  -- and set `side b := decide (rotDist M (pFlag a) (dartIn b) < rotDist M (pFlag a) (dartOut e_a))`.
  let side : ℕ → Bool := fun b =>
    if hb : b < G.m then
      if hbt : D.isTree b = false then
        let a := D.edgeDst b
        let w := D.edgeSrc b
        if ha : a < G.n then
          if hpe : D.parentEdge a ≠ none then
            let es := treePathEdges D G.n a w
            if h0 : 0 < es.length then
              if hea : es[0]'h0 < G.m then
                decide (rotDist M (pFlag a ha hpe) (dartIn ⟨b, hb⟩) <
                  rotDist M (pFlag a ha hpe) (dartOut ⟨es[0]'h0, hea⟩))
              else false
            else false
          else false
        else false
      else false
    else false
  -- **Master Lemma**: for any `u < G.n`, distinct outgoing edges `e₁, e₂ < G.m` at `u`, and
  -- `b₁ ∈ D.returnEdges e₁` with `D.lowpt e₂ < D.height (D.edgeDst b₁)`:
  -- `u` is non-root, and `side b₁ = true ↔ rotDist M (pFlag u) (dartOut e₁) < rotDist M (pFlag u) (dartOut e₂)`.
  have hmaster : ∀ (u : ℕ) (hu : u < G.n) (e₁ e₂ : Fin G.m),
      D.edgeSrc e₁.1 = u → D.edgeSrc e₂.1 = u → e₁ ≠ e₂ →
      ∀ (b₁ : ℕ), b₁ ∈ D.returnEdges e₁.1 → D.lowpt e₂.1 < D.height (D.edgeDst b₁) →
      ∃ hpe_u : D.parentEdge u ≠ none,
        (side b₁ = true ↔
          rotDist M (pFlag u hu hpe_u) (dartOut e₁) < rotDist M (pFlag u hu hpe_u) (dartOut e₂)) := by
    intro u hu e₁ e₂ hsrc₁ hsrc₂ hne₁₂ b₁ hb₁ hlt_lp₂
    have ⟨_, hb₁_lt, hb₁_back, _, hb₁_ht⟩ := D.mem_returnEdges_props hG hb₁
    have hret_lt : D.height (D.edgeDst b₁) < D.height u := hsrc₁ ▸ hb₁_ht
    have ha₁_lt : D.edgeDst b₁ < G.n := (D.edge_lt hG hb₁_lt).2.1
    have hw₁_lt : D.edgeSrc b₁ < G.n := (D.edge_lt hG hb₁_lt).1
    have ha₁_pos : 0 < D.height (D.edgeDst b₁) := by wr_omega
    have hu_pos : 0 < D.height u := by wr_omega
    have hpe_a₁ : D.parentEdge (D.edgeDst b₁) ≠ none := fun h => by
      have hs := D.parentEdge_spec _ ha₁_lt; rw [h] at hs; wr_omega
    have hpe_u : D.parentEdge u ≠ none := fun h => by
      have hs := D.parentEdge_spec u hu; rw [h] at hs; wr_omega
    refine ⟨hpe_u, ?_⟩
    wr_set a₁ := D.edgeDst b₁
    wr_set w₁ := D.edgeSrc b₁
    -- `a₁` is a strict ancestor of `u` (and of `w₁`).
    have hanc_a₁w₁ : D.Anc a₁ w₁ := D.back_anc b₁ hb₁_lt hb₁_back
    have hanc_uw₁ : D.Anc u w₁ := by
      by_cases ht1 : D.isTree e₁.1 = true
      · simp only [DfsForest.returnEdges, e₁.2, ht1, ↓reduceIte, Finset.mem_filter] at hb₁
        have hstep : IsParent D.parentEdge D.edgeSrc u (D.edgeDst e₁.1) :=
          ⟨e₁.1, D.tree_parent e₁.1 e₁.2 ht1, hsrc₁⟩
        exact Relation.ReflTransGen.head hstep hb₁.2.2.1
      · have hbf : D.isTree e₁.1 = false := Bool.eq_false_iff.mpr ht1
        simp only [DfsForest.returnEdges, e₁.2, hbf, Bool.false_eq_true, ↓reduceIte] at hb₁
        rw [Finset.mem_singleton] at hb₁
        subst hb₁; dsimp only [w₁]; rw [hsrc₁]; exact Relation.ReflTransGen.refl
    have hanc_a₁u : D.Anc a₁ u := by
      rcases D.anc_total_of_common_desc hG hw₁_lt hanc_a₁w₁ hanc_uw₁ with h | h
      · exact h
      · have := (D.anc_lt_and_height hG ha₁_lt h).2; wr_omega
    -- Tree path `es` from `a₁` to `w₁` (`es.length = height w₁ - height a₁ ≥ 1`).
    have hhw₁_lt : D.height w₁ < G.n := D.height_lt_n hG hw₁_lt
    have htp := treePathEdges_spec hG D G.n a₁ w₁ hw₁_lt hanc_a₁w₁ (by wr_omega)
    wr_set es := treePathEdges D G.n a₁ w₁
    obtain ⟨hes_len, hes_mem, hes_hts, hes_first, hes_last, hes_chain⟩ := htp
    have hhw₁_ge : D.height u ≤ D.height w₁ := (D.anc_lt_and_height hG hw₁_lt hanc_uw₁).2.1
    have h0_es : 0 < es.length := by
      change 0 < (treePathEdges D G.n a₁ w₁).length; rw [hes_len]; wr_omega
    have hea_lt : es[0]'h0_es < G.m := (hes_mem _ (List.getElem_mem h0_es)).1
    wr_set e_a : Fin G.m := ⟨es[0]'h0_es, hea_lt⟩
    -- Build the fundamental simple cycle `C₁ = (es.map dartOut) ++ [dartOut b₁]`.
    let esFin : List (Fin G.m) := es.attach.map fun ⟨e, he⟩ => ⟨e, (hes_mem e he).1⟩
    let C₁ : List (Fin M.F) := esFin.map dartOut ++ [dartOut ⟨b₁, hb₁_lt⟩]
    have hC₁_len : C₁.length = es.length + 1 := by simp [C₁, esFin]
    have hC₁_get_es : ∀ (i : ℕ) (hi : i < es.length),
        C₁[i]'(by wr_omega) = dartOut ⟨es[i]'hi, (hes_mem _ (List.getElem_mem hi)).1⟩ := by
      intro i hi
      simp [C₁, esFin, hi]
    have hC₁_get_last : C₁[es.length]'(by wr_omega) = dartOut ⟨b₁, hb₁_lt⟩ := by
      simp [C₁, esFin]
    -- Vertex and edge distinctness of `C₁`: `C₁` is a simple cycle of `M`!
    have hC₁_vert : ∀ (i : Fin C₁.length),
        M.SameVertex C₁[i] (φ (if h : i.1 < es.length then D.edgeSrc (es[i.1]'h) else w₁)) := by
      intro i
      by_cases hi : i.1 < es.length
      · simp only [hi, ↓reduceDIte]
        rw [show C₁[i] = C₁[i.1]'(by wr_omega) from rfl, hC₁_get_es i.1 hi]
        exact hdart_src _
      · have hieq : i.1 = es.length := by wr_omega
        simp only [hi, ↓reduceDIte]
        have hget : C₁[i] = dartOut ⟨b₁, hb₁_lt⟩ := by
          have : C₁[i] = C₁[es.length]'(by wr_omega) := by
            change C₁[i.1]'i.2 = C₁[es.length]'(by wr_omega); congr 1
          rw [this, hC₁_get_last]
        rw [hget]; exact hdart_src ⟨b₁, hb₁_lt⟩
    have hC₁_ht : ∀ (i : Fin C₁.length),
        D.height (if h : i.1 < es.length then D.edgeSrc (es[i.1]'h) else w₁) = D.height a₁ + i.1 ∧
        (if h : i.1 < es.length then D.edgeSrc (es[i.1]'h) else w₁) < G.n := by
      intro i
      by_cases hi : i.1 < es.length
      · simp only [hi, ↓reduceDIte]
        exact ⟨(hes_hts ⟨i.1, hi⟩).1, (D.edge_lt hG (hes_mem _ (List.getElem_mem hi)).1).1⟩
      · have hieq : i.1 = es.length := by wr_omega
        simp only [hi, ↓reduceDIte]
        have hlen_w : es.length = D.height w₁ - D.height a₁ := hes_len
        have hle_aw : D.height a₁ ≤ D.height w₁ := (D.anc_lt_and_height hG hw₁_lt hanc_a₁w₁).2.1
        exact ⟨by rw [hieq, hlen_w, Nat.add_sub_of_le hle_aw], hw₁_lt⟩
    have hC₁_cycle : M.IsCycle C₁ := by
      refine ⟨by wr_omega, ?_, ?_, ?_⟩
      · intro i j hij hsv
        have hv1 := (hC₁_vert i).symm.trans (hsv.trans (hC₁_vert j))
        have heq_v := hφ_inj _ (hC₁_ht i).2 _ (hC₁_ht j).2 hv1
        have hh1 := (hC₁_ht i).1
        have hh2 := (hC₁_ht j).1
        rw [heq_v] at hh1
        exact hij (Fin.ext (by wr_omega))
      · intro i j hij hse
        by_cases hi : i.1 < es.length <;> by_cases hj : j.1 < es.length
        · rw [show C₁[i] = C₁[i.1]'(by wr_omega) from rfl, show C₁[j] = C₁[j.1]'(by wr_omega) from rfl,
            hC₁_get_es i.1 hi, hC₁_get_es j.1 hj] at hse
          have heq_e := congrArg Fin.val (hdart_inj _ _ hse)
          dsimp only at heq_e
          have h1 := (hes_hts ⟨i.1, hi⟩).1
          have h2 := (hes_hts ⟨j.1, hj⟩).1
          change D.height (D.edgeSrc (es[i.1]'hi)) = D.height a₁ + i.1 at h1
          change D.height (D.edgeSrc (es[j.1]'hj)) = D.height a₁ + j.1 at h2
          rw [heq_e] at h1
          exact hij (Fin.ext (by wr_omega))
        · have hjeq : j.1 = es.length := by wr_omega
          have hgj : C₁[j] = dartOut ⟨b₁, hb₁_lt⟩ := by
            have : C₁[j] = C₁[es.length]'(by wr_omega) := by
              change C₁[j.1]'j.2 = C₁[es.length]'(by wr_omega); congr 1
            rw [this, hC₁_get_last]
          rw [show C₁[i] = C₁[i.1]'(by wr_omega) from rfl, hC₁_get_es i.1 hi, hgj] at hse
          have heq_e := congrArg Fin.val (hdart_inj _ _ hse)
          dsimp only at heq_e
          have ht := (hes_mem _ (List.getElem_mem hi)).2.1
          rw [heq_e, hb₁_back] at ht; cases ht
        · have hieq : i.1 = es.length := by wr_omega
          have hgi : C₁[i] = dartOut ⟨b₁, hb₁_lt⟩ := by
            have : C₁[i] = C₁[es.length]'(by wr_omega) := by
              change C₁[i.1]'i.2 = C₁[es.length]'(by wr_omega); congr 1
            rw [this, hC₁_get_last]
          rw [hgi, show C₁[j] = C₁[j.1]'(by wr_omega) from rfl, hC₁_get_es j.1 hj] at hse
          have heq_e := congrArg Fin.val (hdart_inj _ _ hse)
          dsimp only at heq_e
          have ht := (hes_mem _ (List.getElem_mem hj)).2.1
          rw [← heq_e, hb₁_back] at ht; cases ht
        · exact hij (Fin.ext (by wr_omega))
      · intro i
        by_cases hi : i.1 + 1 < es.length
        · have hi0 : i.1 < es.length := by wr_omega
          have hmod : (i.1 + 1) % C₁.length = i.1 + 1 := Nat.mod_eq_of_lt (by wr_omega)
          have hget_next : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (Fin.pos i)) = C₁[i.1 + 1]'(by wr_omega) := by
            congr 1
          rw [show C₁[i] = C₁[i.1]'(by wr_omega) from rfl, hC₁_get_es i.1 hi0, hget_next, hC₁_get_es (i.1 + 1) hi]
          have hch : D.edgeDst (es[i.1]'hi0) = D.edgeSrc (es[i.1 + 1]'hi) := hes_chain i.1 hi
          have h1 := hdart_dst ⟨es[i.1]'hi0, (hes_mem _ (List.getElem_mem hi0)).1⟩
          have h2 := hdart_src ⟨es[i.1 + 1]'hi, (hes_mem _ (List.getElem_mem hi)).1⟩
          dsimp only at h1 h2
          exact h1.trans ((congrArg (fun v => Quot.mk M.vStep (φ v)) hch).trans h2.symm)
        · by_cases hi_last : i.1 + 1 = es.length
          · have hi0 : i.1 < es.length := by wr_omega
            have hmod : (i.1 + 1) % C₁.length = es.length := by
              rw [hi_last]; exact Nat.mod_eq_of_lt (by wr_omega)
            have hget_next : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (Fin.pos i)) = C₁[es.length]'(by wr_omega) := by
              congr 1
            rw [show C₁[i] = C₁[i.1]'(by wr_omega) from rfl, hC₁_get_es i.1 hi0, hget_next, hC₁_get_last]
            have hdst_w : D.edgeDst (es[i.1]'hi0) = w₁ := by
              have : es[i.1]'hi0 = es[es.length - 1]'(by wr_omega) := by congr 1; wr_omega
              rw [this]; exact hes_last h0_es
            exact (hdart_dst _).trans (by rw [hdst_w]; exact (hdart_src ⟨b₁, hb₁_lt⟩).symm)
          · have hieq : i.1 = es.length := by wr_omega
            have hmod : (i.1 + 1) % C₁.length = 0 := by
              rw [hieq, ← hC₁_len, Nat.mod_self]
            have hget_i : C₁[i] = dartOut ⟨b₁, hb₁_lt⟩ := by
              have : C₁[i] = C₁[es.length]'(by wr_omega) := by
                change C₁[i.1]'i.2 = C₁[es.length]'(by wr_omega); congr 1
              rw [this, hC₁_get_last]
            have hget_next : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (Fin.pos i)) = dartOut e_a := by
              have : C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ (Fin.pos i)) = C₁[0]'(by wr_omega) := by congr 1
              rw [this, hC₁_get_es 0 h0_es]
            rw [hget_i, hget_next]
            have h1 : M.SameVertex (M.t0 (dartOut ⟨b₁, hb₁_lt⟩)) (φ a₁) := hdart_dst ⟨b₁, hb₁_lt⟩
            have h2 : M.SameVertex (dartOut e_a) (φ a₁) := by
              have := hdart_src e_a; rwa [show D.edgeSrc e_a.1 = a₁ from hes_first h0_es] at this
            exact h1.trans h2.symm
    -- Every flag in `C₁` has `c = true`, and every two consecutive flags in `C₁` lie on the same
    -- `SameFaceSide C₁`!
    have hC₁_c : ∀ f ∈ C₁, c f = true := by
      intro f hf
      rcases List.mem_iff_getElem.mp hf with ⟨i, hi, rfl⟩
      by_cases h : i < es.length
      · rw [hC₁_get_es i h]; exact hdart_c _
      · have hieq : i = es.length := by wr_omega
        subst hieq; rw [hC₁_get_last]; exact hdart_c _
    have hC₁_len2 : 2 ≤ C₁.length := by wr_omega
    have hC₁_only := cycle_oriented_only hM hc hC₁_cycle hC₁_len2 hC₁_c
    have hC₁_all_same := cycle_oriented_all_same hM hc hC₁_cycle hC₁_len2 hC₁_c
    -- Apply `cycle_two_sides`!
    obtain ⟨_, hC₁_sep, _⟩ := M.cycle_two_sides hM hχ hC₁_cycle
    have hside_ne : ¬ M.SameFaceSide C₁ (dartOut e_a) (M.t2 (dartOut e_a)) := by
      have h0 : C₁[0]'(by wr_omega) = dartOut e_a := hC₁_get_es 0 h0_es
      rw [← h0]; exact hC₁_sep (C₁[0]'(by wr_omega)) (List.getElem_mem (by wr_omega))
    -- Identify the index `ku` of vertex `u` on `C₁`: `ku = height u - height a₁` (`0 < ku < C₁.length`).
    wr_set ku : ℕ := D.height u - D.height a₁
    have hku_pos : 0 < ku := by wr_omega
    have hku_lt : ku < C₁.length := by rw [hC₁_len, hes_len]; dsimp only [ku]; wr_omega
    -- At `a₁` (index `0` on `C₁`): `prevIdx = es.length` (`dartOut b₁`), so `x_a = dartIn b₁`, `y_a = dartOut e_a`.
    have hpa_props := hpFlag_props a₁ ha₁_lt hpe_a₁
    obtain ⟨ep_a, hpe_a_eq, hpa_eq, htree_pa, hdst_pa, hpa_c, hpa_sv⟩ := hpa_props
    have hpa_ne_xa : pFlag a₁ ha₁_lt hpe_a₁ ≠ dartIn ⟨b₁, hb₁_lt⟩ := by
      intro heq
      rw [hpa_eq] at heq
      have hse : M.SameEdge (dartOut ep_a) (dartOut ⟨b₁, hb₁_lt⟩) :=
        (hdartIn_se ep_a).symm.trans ((congrArg (Quot.mk M.eStep) heq).trans (hdartIn_se ⟨b₁, hb₁_lt⟩))
      have heq_e := congrArg Fin.val (hdart_inj _ _ hse)
      rw [heq_e, hb₁_back] at htree_pa; cases htree_pa
    have hpa_ne_ya : pFlag a₁ ha₁_lt hpe_a₁ ≠ dartOut e_a := by
      intro heq
      rw [hpa_eq] at heq
      have hse : M.SameEdge (dartOut ep_a) (dartOut e_a) :=
        (hdartIn_se ep_a).symm.trans (congrArg (Quot.mk M.eStep) heq)
      have heq_e := congrArg Fin.val (hdart_inj _ _ hse)
      have hsrc_ea : D.edgeSrc e_a.1 = a₁ := hes_first h0_es
      have hht_pa := D.tree_height_succ hG ep_a.2 htree_pa
      rw [hdst_pa] at hht_pa
      have hht_ea := D.tree_height_succ hG e_a.2 (hes_mem _ (List.getElem_mem h0_es)).2.1
      rw [hsrc_ea, ← heq_e, hdst_pa] at hht_ea
      wr_omega
    have hprev0 : (0 + C₁.length - 1) % C₁.length = es.length := by
      have : 0 + C₁.length - 1 = es.length := by wr_omega
      rw [this, Nat.mod_eq_of_lt (by wr_omega)]
    have h0_only := hC₁_only ⟨0, by wr_omega⟩
    have h0_get_prev : C₁[(0 + C₁.length - 1) % C₁.length]'(Nat.mod_lt _ (by wr_omega)) = dartOut ⟨b₁, hb₁_lt⟩ := by
      have : C₁[(0 + C₁.length - 1) % C₁.length]'(Nat.mod_lt _ (by wr_omega)) = C₁[es.length]'(by wr_omega) := by congr 1
      rw [this, hC₁_get_last]
    have h0_get_0 : C₁[0]'(by wr_omega) = dartOut e_a := hC₁_get_es 0 h0_es
    have ha_sides := (cycle_vertex_sides hM hc h0_only.1 h0_only.2.1 h0_only.2.2.1
      h0_only.2.2.2.1 h0_only.2.2.2.2).2 (pFlag a₁ ha₁_lt hpe_a₁)
      (by
        dsimp only at h0_only ⊢
        rw [h0_get_prev]
        exact (hdartIn_sv ⟨b₁, hb₁_lt⟩).trans hpa_sv.symm)
      hpa_c
      (by dsimp only; rw [h0_get_prev]; exact hpa_ne_xa)
      (by dsimp only; rw [h0_get_0]; exact hpa_ne_ya)
    -- Convert `ha_sides` to `rotDist M (pFlag a₁) (dartIn b₁) < rotDist M (pFlag a₁) (dartOut e_a)`:
    have hshift_a : rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartIn ⟨b₁, hb₁_lt⟩) <
          rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartOut e_a) ↔
        rotDist M (dartIn ⟨b₁, hb₁_lt⟩) (dartOut e_a) <
          rotDist M (dartIn ⟨b₁, hb₁_lt⟩) (pFlag a₁ ha₁_lt hpe_a₁) := by
      have h1 := rotDist_lt_iff_shift hM hc (a := dartIn ⟨b₁, hb₁_lt⟩) (b := dartOut e_a)
        (d := pFlag a₁ ha₁_lt hpe_a₁)
        (by dsimp only [dartIn]; rw [← h0_get_prev, ← h0_get_0]; exact h0_only.1)
        ((hdartIn_sv ⟨b₁, hb₁_lt⟩).trans hpa_sv.symm)
        ((hdartIn_c _).trans (hdart_c _).symm)
        ((hdartIn_c _).trans hpa_c.symm)
        (by dsimp only [dartIn]; rw [← h0_get_prev, ← h0_get_0]; exact h0_only.2.2.2.1)
        hpa_ne_xa.symm hpa_ne_ya.symm
      exact h1.symm
    -- So:
    -- `side b₁ = true` → `M.SameFaceSide C₁ (M.t2 (dartOut e_a)) (pFlag a₁)` (SideR!)
    -- `side b₁ = false` → `M.SameFaceSide C₁ (dartOut e_a) (pFlag a₁)` (SideL!)
    have hside_a_true : rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartIn ⟨b₁, hb₁_lt⟩) <
          rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartOut e_a) →
        M.SameFaceSide C₁ (M.t2 (dartOut e_a)) (pFlag a₁ ha₁_lt hpe_a₁) := by
      intro hlt
      have hgt := hshift_a.mp hlt
      have h1 : M.SameFaceSide C₁ (dartIn ⟨b₁, hb₁_lt⟩) (pFlag a₁ ha₁_lt hpe_a₁) := by
        have := ha_sides.2 (by dsimp only; rw [h0_get_prev, h0_get_0]; exact hgt)
        dsimp only at this; rwa [h0_get_prev] at this
      have h2 : M.SameFaceSide C₁ (M.t2 (dartOut ⟨b₁, hb₁_lt⟩)) (dartIn ⟨b₁, hb₁_lt⟩) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      have h3 : M.SameFaceSide C₁ (dartOut e_a) (dartOut ⟨b₁, hb₁_lt⟩) := by
        have := hC₁_all_same ⟨es.length, by wr_omega⟩
        rwa [h0_get_0, hC₁_get_last] at this
      have h4 : M.SameFaceSide C₁ (M.t2 (dartOut e_a)) (M.t2 (dartOut ⟨b₁, hb₁_lt⟩)) := by
        -- Both `M.t2 (dartOut e_a)` and `M.t2 (dartOut b₁)` are NOT on the `dartOut e_a` side!
        rcases (M.cycle_two_sides hM hχ hC₁_cycle).2.2 (C₁[0]'(by wr_omega)) (List.getElem_mem (by wr_omega))
            (M.t2 (dartOut ⟨b₁, hb₁_lt⟩)) with hL | hR
        · exfalso
          rw [h0_get_0] at hL
          have hbad : M.SameFaceSide C₁ (dartOut ⟨b₁, hb₁_lt⟩) (M.t2 (dartOut ⟨b₁, hb₁_lt⟩)) :=
            Relation.EqvGen.trans _ _ _ h3.symm hL.symm
          exact hC₁_sep (C₁[es.length]'(by wr_omega)) (List.getElem_mem (by wr_omega))
            (by rw [hC₁_get_last]; exact hbad)
        · rw [h0_get_0] at hR; exact hR.symm
      exact Relation.EqvGen.trans _ _ _ h4 (Relation.EqvGen.trans _ _ _ h2 h1)
    have hside_a_false : ¬ (rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartIn ⟨b₁, hb₁_lt⟩) <
          rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartOut e_a)) →
        M.SameFaceSide C₁ (dartOut e_a) (pFlag a₁ ha₁_lt hpe_a₁) := by
      intro hnot
      have hne_dist := rotDist_ne_of_ne hM hc
        (hpa_sv.trans (hdartIn_sv ⟨b₁, hb₁_lt⟩).symm)
        (hpa_sv.trans ((hdart_src e_a).trans (by rw [hes_first h0_es])).symm)
        (hpa_c.trans (hdartIn_c _).symm)
        (hpa_c.trans (hdart_c _).symm)
        (by dsimp only [dartIn]; rw [← h0_get_prev, ← h0_get_0]; exact h0_only.2.2.2.1)
      have hgt : rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartOut e_a) <
          rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartIn ⟨b₁, hb₁_lt⟩) := by wr_omega
      have hlt_x : rotDist M (dartIn ⟨b₁, hb₁_lt⟩) (pFlag a₁ ha₁_lt hpe_a₁) <
          rotDist M (dartIn ⟨b₁, hb₁_lt⟩) (dartOut e_a) := by
        have hne_x := rotDist_ne_of_ne hM hc
          ((hdartIn_sv ⟨b₁, hb₁_lt⟩).trans hpa_sv.symm)
          (by dsimp only [dartIn]; rw [← h0_get_prev, ← h0_get_0]; exact h0_only.1)
          ((hdartIn_c _).trans hpa_c.symm)
          ((hdartIn_c _).trans (hdart_c _).symm)
          hpa_ne_ya
        have hnot_gt : ¬ (rotDist M (dartIn ⟨b₁, hb₁_lt⟩) (dartOut e_a) <
            rotDist M (dartIn ⟨b₁, hb₁_lt⟩) (pFlag a₁ ha₁_lt hpe_a₁)) := fun h => hnot (hshift_a.mpr h)
        wr_omega
      have h1 : M.SameFaceSide C₁ (M.t2 (dartIn ⟨b₁, hb₁_lt⟩)) (pFlag a₁ ha₁_lt hpe_a₁) := by
        have := ha_sides.1 (by dsimp only; rw [h0_get_prev, h0_get_0]; exact hlt_x)
        dsimp only at this; rwa [h0_get_prev] at this
      have ht2_eq : M.t2 (dartIn ⟨b₁, hb₁_lt⟩) = M.t0 (dartOut ⟨b₁, hb₁_lt⟩) := by
        dsimp only [dartIn]; rw [hM.t0_t2, hM.t2_t2]
      rw [ht2_eq] at h1
      have h2 : M.SameFaceSide C₁ (dartOut ⟨b₁, hb₁_lt⟩) (M.t0 (dartOut ⟨b₁, hb₁_lt⟩)) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      have h3 : M.SameFaceSide C₁ (dartOut e_a) (dartOut ⟨b₁, hb₁_lt⟩) := by
        have := hC₁_all_same ⟨es.length, by wr_omega⟩
        rwa [h0_get_0, hC₁_get_last] at this
      exact Relation.EqvGen.trans _ _ _ h3 (Relation.EqvGen.trans _ _ _ h2 h1)
    -- Now analyze vertex `u` (at index `ku` on `C₁`):
    -- Show `C₁[ku] = dartOut e₁` and `M.t0 (M.t2 C₁[ku - 1]) = pFlag u`!
    have hpu_props := hpFlag_props u hu hpe_u
    obtain ⟨ep_u, hpe_u_eq, hpu_eq, htree_pu, hdst_pu, hpu_c, hpu_sv⟩ := hpu_props
    have hku_prev_lt : ku - 1 < es.length := by wr_omega
    have hku_prev_eq : es[ku - 1]'hku_prev_lt = ep_u.1 := by
      -- Both `es[ku - 1]` and `ep_u` are tree edges on the path from `a₁` to `w₁` ending at a
      -- vertex of height `height u` that is an ancestor of `w₁` — which must be `u`!
      have hdst_anc : D.Anc (D.edgeDst (es[ku - 1]'hku_prev_lt)) w₁ :=
        (hes_mem _ (List.getElem_mem hku_prev_lt)).2.2.2
      have hku_def : ku = D.height u - D.height a₁ := rfl
      have hdst_ht : D.height (D.edgeDst (es[ku - 1]'hku_prev_lt)) = D.height u := by
        have h := (hes_hts ⟨ku - 1, hku_prev_lt⟩).2
        change D.height (D.edgeDst (es[ku - 1]'hku_prev_lt)) = D.height a₁ + (ku - 1) + 1 at h
        wr_omega
      have hdst_eq_u : D.edgeDst (es[ku - 1]'hku_prev_lt) = u :=
        anc_eq_of_common_desc_height_eq hG D hw₁_lt hdst_anc hanc_uw₁ hdst_ht
      have hp1 := D.tree_parent (es[ku - 1]'hku_prev_lt) (hes_mem _ (List.getElem_mem hku_prev_lt)).1
        (hes_mem _ (List.getElem_mem hku_prev_lt)).2.1
      rw [hdst_eq_u, hpe_u_eq] at hp1
      exact (Option.some.inj hp1).symm
    have hC₁_ku_eq : C₁[ku]'hku_lt = dartOut e₁ := by
      have hku_def : ku = D.height u - D.height a₁ := rfl
      by_cases ht1 : D.isTree e₁.1 = true
      · simp only [DfsForest.returnEdges, e₁.2, ht1, ↓reduceIte, Finset.mem_filter] at hb₁
        have hht_dst1 : D.height (D.edgeDst e₁.1) = D.height u + 1 := by
          have := D.tree_height_succ hG e₁.2 ht1; rwa [hsrc₁] at this
        have hhw₁_ge1 : D.height u + 1 ≤ D.height w₁ := by
          have := (D.anc_lt_and_height hG hw₁_lt hb₁.2.2.1).2; wr_omega
        have hku_es : ku < es.length := by rw [hku_def, hes_len]; wr_omega
        rw [hC₁_get_es ku hku_es]
        congr 1; apply Fin.ext; dsimp only
        have hdst_anc : D.Anc (D.edgeDst (es[ku]'hku_es)) w₁ :=
          (hes_mem _ (List.getElem_mem hku_es)).2.2.2
        have hdst_ht : D.height (D.edgeDst (es[ku]'hku_es)) = D.height (D.edgeDst e₁.1) := by
          have h := (hes_hts ⟨ku, hku_es⟩).2
          change D.height (D.edgeDst (es[ku]'hku_es)) = D.height a₁ + ku + 1 at h
          rw [h, hku_def, Nat.add_sub_of_le (le_of_lt hret_lt), hht_dst1]
        have hdst_eq : D.edgeDst (es[ku]'hku_es) = D.edgeDst e₁.1 :=
          anc_eq_of_common_desc_height_eq hG D hw₁_lt hdst_anc hb₁.2.2.1 hdst_ht
        have hp1 := D.tree_parent (es[ku]'hku_es) (hes_mem _ (List.getElem_mem hku_es)).1
          (hes_mem _ (List.getElem_mem hku_es)).2.1
        have hp2 := D.tree_parent e₁.1 e₁.2 ht1
        rw [hdst_eq, hp2] at hp1
        exact (Option.some.inj hp1).symm
      · have hbf : D.isTree e₁.1 = false := Bool.eq_false_iff.mpr ht1
        simp only [DfsForest.returnEdges, e₁.2, hbf, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_singleton] at hb₁
        have heq_b : b₁ = e₁.1 := hb₁
        have hku_eq : ku = es.length := by
          have hw1_eq : w₁ = u := by dsimp only [w₁]; rw [heq_b, hsrc₁]
          have hlen' : es.length = D.height w₁ - D.height a₁ := hes_len
          rw [hw1_eq] at hlen'
          dsimp only [ku]; wr_omega
        have hget : C₁[ku]'hku_lt = C₁[es.length]'(by wr_omega) := by congr 1
        rw [hget, hC₁_get_last]
        congr 1; exact Fin.ext heq_b
    have hku_prev_mod : (ku + C₁.length - 1) % C₁.length = ku - 1 := by
      have : ku + C₁.length - 1 = (ku - 1) + C₁.length := by wr_omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by wr_omega)]
    have hku_get_prev : M.t0 (M.t2 (C₁[(ku + C₁.length - 1) % C₁.length]'(Nat.mod_lt _ (by wr_omega)))) =
        pFlag u hu hpe_u := by
      have h1 : C₁[(ku + C₁.length - 1) % C₁.length]'(Nat.mod_lt _ (by wr_omega)) = C₁[ku - 1]'(by wr_omega) := by
        congr 1
      rw [h1, hC₁_get_es (ku - 1) hku_prev_lt, hpu_eq]
      dsimp only [dartIn]
      congr 3; exact Fin.ext hku_prev_eq
    have he₂_ne_pu : dartOut e₂ ≠ pFlag u hu hpe_u := by
      intro heq
      rw [hpu_eq] at heq
      have hse : M.SameEdge (dartOut e₂) (dartOut ep_u) :=
        (congrArg (Quot.mk M.eStep) heq).trans (hdartIn_se ep_u)
      have heq_e := congrArg Fin.val (hdart_inj _ _ hse)
      have hht_pu := D.tree_height_succ hG ep_u.2 htree_pu
      rw [hdst_pu] at hht_pu
      by_cases ht2 : D.isTree e₂.1 = true
      · have hht2 := D.tree_height_succ hG e₂.2 ht2
        rw [hsrc₂, heq_e, hdst_pu] at hht2; wr_omega
      · rw [heq_e, htree_pu] at ht2; exact ht2 rfl
    have he₂_ne_e₁ : dartOut e₂ ≠ dartOut e₁ := fun heq => hne₁₂ (hdart_inj e₂ e₁ (heq ▸ rfl)).symm
    have hku_only := hC₁_only ⟨ku, hku_lt⟩
    have hu_sides := (cycle_vertex_sides hM hc hku_only.1 hku_only.2.1 hku_only.2.2.1
      hku_only.2.2.2.1 hku_only.2.2.2.2).2 (dartOut e₂)
      (by
        dsimp only at hku_only ⊢
        rw [hku_get_prev]
        exact hpu_sv.trans ((hdart_src e₂).trans (by rw [hsrc₂])).symm)
      (hdart_c e₂)
      (by dsimp only; rw [hku_get_prev]; exact he₂_ne_pu)
      (by dsimp only; rw [hC₁_ku_eq]; exact he₂_ne_e₁)
    -- So at `u`:
    -- `rotDist (pFlag u) (dartOut e₁) < rotDist (pFlag u) (dartOut e₂)` → `M.SameFaceSide C₁ (M.t2 (dartOut e_a)) (dartOut e₂)` (SideR!)
    -- `rotDist (pFlag u) (dartOut e₂) < rotDist (pFlag u) (dartOut e₁)` → `M.SameFaceSide C₁ (dartOut e_a) (dartOut e₂)` (SideL!)
    have hku_prev_C₁ : ku - 1 < C₁.length := hC₁_len.symm ▸ Nat.lt_succ_of_lt hku_prev_lt
    have hC₁_prev_same : M.SameFaceSide C₁ (dartOut e_a) (C₁[ku - 1]'hku_prev_C₁) := by
      have := hC₁_all_same ⟨ku - 1, hku_prev_C₁⟩
      rwa [h0_get_0] at this
    have hside_u_lt : rotDist M (pFlag u hu hpe_u) (dartOut e₂) <
          rotDist M (pFlag u hu hpe_u) (dartOut e₁) →
        M.SameFaceSide C₁ (dartOut e_a) (dartOut e₂) := by
      intro hlt
      have h1 : M.SameFaceSide C₁ (M.t2 (pFlag u hu hpe_u)) (dartOut e₂) := by
        have := hu_sides.1 (by dsimp only; rw [hku_get_prev, hC₁_ku_eq]; exact hlt)
        dsimp only at this; rwa [hku_get_prev] at this
      have ht2_pu : M.t2 (pFlag u hu hpe_u) = M.t0 (C₁[ku - 1]'(by wr_omega)) := by
        rw [← hku_get_prev, hM.t0_t2, hM.t2_t2]
        congr 2
      rw [ht2_pu] at h1
      have h2 : M.SameFaceSide C₁ (C₁[ku - 1]'(by wr_omega)) (M.t0 (C₁[ku - 1]'(by wr_omega))) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      exact Relation.EqvGen.trans _ _ _ hC₁_prev_same (Relation.EqvGen.trans _ _ _ h2 h1)
    have hside_u_gt : rotDist M (pFlag u hu hpe_u) (dartOut e₁) <
          rotDist M (pFlag u hu hpe_u) (dartOut e₂) →
        M.SameFaceSide C₁ (M.t2 (dartOut e_a)) (dartOut e₂) := by
      intro hgt
      have h1 : M.SameFaceSide C₁ (pFlag u hu hpe_u) (dartOut e₂) := by
        have := hu_sides.2 (by dsimp only; rw [hku_get_prev, hC₁_ku_eq]; exact hgt)
        dsimp only at this; rwa [hku_get_prev] at this
      have h2 : M.SameFaceSide C₁ (M.t2 (C₁[ku - 1]'(by wr_omega))) (pFlag u hu hpe_u) := by
        rw [← hku_get_prev]
        have hget : C₁[(ku + C₁.length - 1) % C₁.length]'(Nat.mod_lt _ (by wr_omega)) = C₁[ku - 1]'(by wr_omega) := by
          congr 1
        rw [hget]; exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      have h4 : M.SameFaceSide C₁ (M.t2 (dartOut e_a)) (M.t2 (C₁[ku - 1]'(by wr_omega))) := by
        rcases (M.cycle_two_sides hM hχ hC₁_cycle).2.2 (C₁[0]'(by wr_omega)) (List.getElem_mem (by wr_omega))
            (M.t2 (C₁[ku - 1]'(by wr_omega))) with hL | hR
        · exfalso
          rw [h0_get_0] at hL
          exact hC₁_sep (C₁[ku - 1]'(by wr_omega)) (List.getElem_mem (by wr_omega))
            (Relation.EqvGen.trans _ _ _ hC₁_prev_same.symm hL.symm)
        · rw [h0_get_0] at hR; exact hR.symm
      exact Relation.EqvGen.trans _ _ _ h4 (Relation.EqvGen.trans _ _ _ h2 h1)
    -- **Walk avoiding `C₁`** joining `M.t0 (pFlag a₁)` (at `D.edgeSrc ep_a = parent(a₁)`) and
    -- `M.t0 (dartOut e₂)` (at `D.edgeDst e₂`)!
    have hsame_a_u : M.SameFaceSide C₁ (pFlag a₁ ha₁_lt hpe_a₁) (dartOut e₂) := by
      -- First characterize when a vertex `z < G.n` avoids `C₁`:
      -- every vertex of `C₁` has `height ≥ height a₁` AND is an ancestor of `w₁`!
      have hnot_on_C₁ : ∀ z < G.n, (D.height z < D.height a₁ ∨ ¬ D.Anc z w₁) →
          ∀ f ∈ C₁, Quot.mk M.vStep f ≠ Quot.mk M.vStep (φ z) := by
        intro z hz hcond f hf hfeq
        rcases List.mem_iff_getElem.mp hf with ⟨i, hi, rfl⟩
        have hv := (hC₁_vert ⟨i, hi⟩).symm.trans hfeq
        have heqz := hφ_inj _ (hC₁_ht ⟨i, hi⟩).2 z hz hv
        rcases hcond with hlt | hnotanc
        · have := (hC₁_ht ⟨i, hi⟩).1; rw [heqz] at this; wr_omega
        · apply hnotanc
          by_cases h : i < es.length
          · simp only [h, ↓reduceDIte] at heqz
            have ⟨he_lt', ht', _, hdst_anc⟩ := hes_mem _ (List.getElem_mem h)
            have hstep : IsParent D.parentEdge D.edgeSrc (D.edgeSrc (es[i]'h)) (D.edgeDst (es[i]'h)) :=
              ⟨es[i]'h, D.tree_parent _ he_lt' ht', rfl⟩
            rw [← heqz]; exact Relation.ReflTransGen.head hstep hdst_anc
          · simp only [h, ↓reduceDIte] at heqz
            rw [← heqz]; exact Relation.ReflTransGen.refl
      -- Pick `b'₂ ∈ D.returnEdges e₂` achieving `D.lowpt e₂ < height a₁`.
      have hlp2_lt : D.lowpt e₂.1 < D.height (D.edgeSrc e₂.1) := by
        rw [hsrc₂]; wr_omega
      obtain ⟨b'₂, hb'₂_ret, hb'₂_ht⟩ := D.exists_returnEdge_lowpt hlp2_lt
      have ⟨_, hb'₂_lt, hb'₂_back, _, _⟩ := D.mem_returnEdges_props hG hb'₂_ret
      wr_set a'₂ := D.edgeDst b'₂
      wr_set w'₂ := D.edgeSrc b'₂
      have ha'₂_lt : a'₂ < G.n := (D.edge_lt hG hb'₂_lt).2.1
      have hw'₂_lt : w'₂ < G.n := (D.edge_lt hG hb'₂_lt).1
      -- `a'₂` is a strict ancestor of `a₁` (hence ancestor of `D.edgeSrc ep_a`)!
      have hanc_a'₂w'₂ : D.Anc a'₂ w'₂ := D.back_anc b'₂ hb'₂_lt hb'₂_back
      have hanc_uw'₂ : D.Anc u w'₂ := by
        by_cases ht2 : D.isTree e₂.1 = true
        · simp only [DfsForest.returnEdges, e₂.2, ht2, ↓reduceIte, Finset.mem_filter] at hb'₂_ret
          exact Relation.ReflTransGen.head ⟨e₂.1, D.tree_parent e₂.1 e₂.2 ht2, hsrc₂⟩ hb'₂_ret.2.2.1
        · have hbf : D.isTree e₂.1 = false := Bool.eq_false_iff.mpr ht2
          simp only [DfsForest.returnEdges, e₂.2, hbf, Bool.false_eq_true, ↓reduceIte] at hb'₂_ret
          rw [Finset.mem_singleton] at hb'₂_ret
          subst hb'₂_ret; dsimp only [w'₂]; rw [hsrc₂]; exact Relation.ReflTransGen.refl
      have hanc_a'₂u : D.Anc a'₂ u := by
        rcases D.anc_total_of_common_desc hG hw'₂_lt hanc_a'₂w'₂ hanc_uw'₂ with h | h
        · exact h
        · have := (D.anc_lt_and_height hG ha'₂_lt h).2; wr_omega
      have hanc_a'₂a₁ : D.Anc a'₂ a₁ := by
        rcases D.anc_total_of_common_desc hG hu hanc_a'₂u hanc_a₁u with h | h
        · exact h
        · have := (D.anc_lt_and_height hG ha'₂_lt h).2; wr_omega
      have hpa_src_lt : D.edgeSrc ep_a.1 < G.n := (D.edge_lt hG ep_a.2).1
      have hpa_src_ht : D.height (D.edgeSrc ep_a.1) + 1 = D.height a₁ := by
        have := D.tree_height_succ hG ep_a.2 htree_pa; rw [hdst_pa] at this; wr_omega
      have hanc_a'₂_pa : D.Anc a'₂ (D.edgeSrc ep_a.1) := by
        rcases Relation.ReflTransGen.cases_tail hanc_a'₂a₁ with heq | ⟨z, hz, ⟨e', hpe', hsrc'⟩⟩
        · exfalso; rw [← heq] at hb'₂_ht; wr_omega
        · rw [hpe_a_eq] at hpe'; injection hpe' with he; subst he; rwa [← hsrc'] at hz
      -- Walk 1: from `D.edgeSrc ep_a` up to `a'₂` (every vertex has `height < height a₁`).
      obtain ⟨p1, hp1⟩ := walk_tree_up_avoiding hG D hM hφ_inj hdart_src hdart_dst
        G.n a'₂ (D.edgeSrc ep_a.1) hpa_src_lt hanc_a'₂_pa
        (by have := D.height_lt_n hG hpa_src_lt; wr_omega)
        (fun z _ h2 => hnot_on_C₁ z (D.anc_lt_and_height hG hpa_src_lt h2).1
          (Or.inl (by have := (D.anc_lt_and_height hG hpa_src_lt h2).2; wr_omega)))
      -- Link `pFlag a₁` to `M.t0 (pFlag a₁)` (which is at `D.edgeSrc ep_a`):
      have hstep_pa : M.SameFaceSide C₁ (pFlag a₁ ha₁_lt hpe_a₁) (M.t0 (pFlag a₁ ha₁_lt hpe_a₁)) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      have hpa_t0_sv : Quot.mk M.vStep (M.t0 (pFlag a₁ ha₁_lt hpe_a₁)) = Quot.mk M.vStep (φ (D.edgeSrc ep_a.1)) := by
        rw [hpa_eq]; dsimp only [dartIn]; rw [hM.t0_t0]
        exact (M.sameVertex_t2 _).symm.trans (hdart_src ep_a)
      -- Link `dartOut e₂` to `M.t0 (dartOut e₂)` (which is at `D.edgeDst e₂`):
      have hstep_e₂ : M.SameFaceSide C₁ (dartOut e₂) (M.t0 (dartOut e₂)) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      have he₂_t0_sv : Quot.mk M.vStep (M.t0 (dartOut e₂)) = Quot.mk M.vStep (φ (D.edgeDst e₂.1)) :=
        hdart_dst e₂
      -- Now connect `a'₂` to `D.edgeDst e₂`!
      by_cases ht2 : D.isTree e₂.1 = true
      · -- Tree edge `e₂`: edge `b'₂ = (w'₂, a'₂)` followed by tree walk from `w'₂` up to `D.edgeDst e₂`.
        simp only [DfsForest.returnEdges, e₂.2, ht2, ↓reduceIte, Finset.mem_filter] at hb'₂_ret
        have hdst2_lt : D.edgeDst e₂.1 < G.n := (D.edge_lt hG e₂.2).2.1
        have hanc_d2_w'₂ : D.Anc (D.edgeDst e₂.1) w'₂ := hb'₂_ret.2.2.1
        have hadj_b'₂ : M.graph.Adj (Quot.mk M.vStep (φ a'₂)) (Quot.mk M.vStep (φ w'₂)) :=
          (graph_adj_of_edge hG D hM hφ_inj hdart_src hdart_dst ⟨b'₂, hb'₂_lt⟩).symm
        -- No vertex `z` in `T(e₂)` (`D.Anc (D.edgeDst e₂) z`) is an ancestor of `w₁`!
        have hnot_anc_w1 : ∀ z, D.Anc (D.edgeDst e₂.1) z → D.Anc z w'₂ → ¬ D.Anc z w₁ := by
          intro z hz1 hz2 hzw1
          have hz_lt : z < G.n := (D.anc_lt_and_height hG hw'₂_lt hz2).1
          have hht_z : D.height u < D.height z := by
            have h1 := D.tree_height_succ hG e₂.2 ht2
            have h2 := (D.anc_lt_and_height hG hz_lt hz1).2
            rw [hsrc₂] at h1; wr_omega
          have hanc_d2_w1 : D.Anc (D.edgeDst e₂.1) w₁ := Relation.ReflTransGen.trans hz1 hzw1
          by_cases ht1 : D.isTree e₁.1 = true
          · simp only [DfsForest.returnEdges, e₁.2, ht1, ↓reduceIte, Finset.mem_filter] at hb₁
            have hh1 := D.tree_height_succ hG e₁.2 ht1
            have hh2 := D.tree_height_succ hG e₂.2 ht2
            rw [hsrc₁] at hh1; rw [hsrc₂] at hh2
            have hdst_eq : D.edgeDst e₁.1 = D.edgeDst e₂.1 :=
              anc_eq_of_common_desc_height_eq hG D hw₁_lt hb₁.2.2.1 hanc_d2_w1 (by wr_omega)
            have hp1 := D.tree_parent e₁.1 e₁.2 ht1
            have hp2 := D.tree_parent e₂.1 e₂.2 ht2
            rw [hdst_eq, hp2] at hp1
            exact hne₁₂ (Fin.ext (Option.some.inj hp1).symm)
          · have hbf : D.isTree e₁.1 = false := Bool.eq_false_iff.mpr ht1
            simp only [DfsForest.returnEdges, e₁.2, hbf, Bool.false_eq_true, ↓reduceIte,
              Finset.mem_singleton] at hb₁
            have hw1u : w₁ = u := by dsimp only [w₁]; rw [hb₁, hsrc₁]
            have := (D.anc_lt_and_height hG hw₁_lt hzw1).2
            rw [hw1u] at this; wr_omega
        obtain ⟨p2, hp2⟩ := walk_tree_up_avoiding hG D hM hφ_inj hdart_src hdart_dst
          G.n (D.edgeDst e₂.1) w'₂ hw'₂_lt hanc_d2_w'₂
          (by have := D.height_lt_n hG hw'₂_lt; wr_omega)
          (fun z hz1 hz2 => hnot_on_C₁ z (D.anc_lt_and_height hG hw'₂_lt hz2).1
            (Or.inr (hnot_anc_w1 z hz1 hz2)))
        let p_all := p1.append (SimpleGraph.Walk.cons hadj_b'₂ p2)
        have hp_all : ∀ x ∈ p_all.support, ∀ f ∈ C₁, Quot.mk M.vStep f ≠ x := by
          intro x hx f hf
          have hmem : x ∈ p1.support ∨ x ∈ (SimpleGraph.Walk.cons hadj_b'₂ p2).support := by
            have := SimpleGraph.Walk.support_append p1 (SimpleGraph.Walk.cons hadj_b'₂ p2)
            rw [this] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_of_mem_tail h2)
          rcases hmem with h1 | h2
          · exact hp1 x h1 f hf
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hnot_on_C₁ a'₂ ha'₂_lt (Or.inl (by wr_omega)) f hf
            · exact hp2 x h3 f hf
        have hwalk_side := Map.sameFaceSide_of_walk_avoiding_cycle hM hC₁_cycle p_all hp_all hpa_t0_sv he₂_t0_sv
        exact Relation.EqvGen.trans _ _ _ hstep_pa (Relation.EqvGen.trans _ _ _ hwalk_side hstep_e₂.symm)
      · -- Back edge `e₂`: `b'₂ = e₂`, so `a'₂ = D.edgeDst e₂`, and `p1` ALREADY ends at `D.edgeDst e₂`!
        have hbf : D.isTree e₂.1 = false := Bool.eq_false_iff.mpr ht2
        simp only [DfsForest.returnEdges, e₂.2, hbf, Bool.false_eq_true, ↓reduceIte,
          Finset.mem_singleton] at hb'₂_ret
        have ha'₂_eq : a'₂ = D.edgeDst e₂.1 := by dsimp only [a'₂]; rw [hb'₂_ret]
        have hwalk_side := Map.sameFaceSide_of_walk_avoiding_cycle hM hC₁_cycle p1 hp1 hpa_t0_sv
          (he₂_t0_sv.trans (by rw [ha'₂_eq]))
        exact Relation.EqvGen.trans _ _ _ hstep_pa (Relation.EqvGen.trans _ _ _ hwalk_side hstep_e₂.symm)
    -- Combine `hside_a_true`, `hside_a_false`, `hside_u_lt`, `hside_u_gt`, `hsame_a_u`, and `hside_ne`!
    have hside_eq : side b₁ = decide (rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartIn ⟨b₁, hb₁_lt⟩) <
        rotDist M (pFlag a₁ ha₁_lt hpe_a₁) (dartOut e_a)) := by
      dsimp only [side]
      rw [dite_eq_left_of_eq_true (eq_true hb₁_lt), dite_eq_left_of_eq_true (eq_true hb₁_back),
        dite_eq_left_of_eq_true (eq_true ha₁_lt), dite_eq_left_of_eq_true (eq_true hpe_a₁),
        dite_eq_left_of_eq_true (eq_true h0_es), dite_eq_left_of_eq_true (eq_true hea_lt)]
    rw [hside_eq, decide_eq_true_iff]
    have hne_u_dist : rotDist M (pFlag u hu hpe_u) (dartOut e₁) ≠
        rotDist M (pFlag u hu hpe_u) (dartOut e₂) :=
      rotDist_ne_of_ne hM hc
        (hpu_sv.trans ((hdart_src e₁).trans (by rw [hsrc₁])).symm)
        (hpu_sv.trans ((hdart_src e₂).trans (by rw [hsrc₂])).symm)
        (hpu_c.trans (hdart_c _).symm)
        (hpu_c.trans (hdart_c _).symm)
        he₂_ne_e₁.symm
    constructor
    · intro hlt_a
      by_contra hnot_u
      have hlt_u : rotDist M (pFlag u hu hpe_u) (dartOut e₂) <
          rotDist M (pFlag u hu hpe_u) (dartOut e₁) := by wr_omega
      have hR := hside_a_true hlt_a
      have hL := hside_u_lt hlt_u
      exact hside_ne (Relation.EqvGen.trans _ _ _ hL (Relation.EqvGen.trans _ _ _ hsame_a_u.symm hR.symm))
    · intro hlt_u
      by_contra hnot_a
      have hL := hside_a_false hnot_a
      have hR := hside_u_gt hlt_u
      exact hside_ne (Relation.EqvGen.trans _ _ _ hL (Relation.EqvGen.trans _ _ _ hsame_a_u hR.symm))
  -- Now prove `D.IsLRPartition side` in 8 lines from `hmaster`!
  refine ⟨side, ⟨?_, ?_⟩⟩
  · -- **Alike**
    intro u hu e₁ he₁ e₂ he₂ hs₁ hs₂ hne b₁ hb₁ b₂ hb₂ h1 h2
    have hne' : (⟨e₁, he₁⟩ : Fin G.m) ≠ ⟨e₂, he₂⟩ := fun h => hne (congrArg Fin.val h)
    obtain ⟨hpe1, hiff1⟩ := hmaster u hu ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hs₁ hs₂ hne' b₁ hb₁ h1
    obtain ⟨_, hiff2⟩ := hmaster u hu ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hs₁ hs₂ hne' b₂ hb₂ h2
    cases hs_b1 : side b₁ <;> cases hs_b2 : side b₂
    · rfl
    · exfalso; exact absurd (hiff1.mpr (hiff2.mp hs_b2)) (by rw [hs_b1]; decide)
    · exfalso; exact absurd (hiff2.mpr (hiff1.mp hs_b1)) (by rw [hs_b2]; decide)
    · rfl
  · -- **Opposite**
    intro u hu e₁ he₁ e₂ he₂ hs₁ hs₂ hne b₁ hb₁ b₂ hb₂ h1 h2
    have hne' : (⟨e₁, he₁⟩ : Fin G.m) ≠ ⟨e₂, he₂⟩ := fun h => hne (congrArg Fin.val h)
    obtain ⟨hpe1, hiff1⟩ := hmaster u hu ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hs₁ hs₂ hne' b₁ hb₁ h1
    obtain ⟨_, hiff2⟩ := hmaster u hu ⟨e₂, he₂⟩ ⟨e₁, he₁⟩ hs₂ hs₁ hne'.symm b₂ hb₂ h2
    obtain ⟨_, _, _, _, _, hpu_c, hpu_sv⟩ := hpFlag_props u hu hpe1
    have hne_dist : rotDist M (pFlag u hu hpe1) (dartOut ⟨e₁, he₁⟩) ≠
        rotDist M (pFlag u hu hpe1) (dartOut ⟨e₂, he₂⟩) :=
      rotDist_ne_of_ne hM hc
        (hpu_sv.trans ((hdart_src ⟨e₁, he₁⟩).trans (by rw [hs₁])).symm)
        (hpu_sv.trans ((hdart_src ⟨e₂, he₂⟩).trans (by rw [hs₂])).symm)
        (hpu_c.trans (hdart_c _).symm)
        (hpu_c.trans (hdart_c _).symm)
        (fun h => hne' (hdart_inj _ _ (h ▸ rfl)))
    cases hs_b1 : side b₁ <;> cases hs_b2 : side b₂
    · have h1' : ¬ (rotDist M (pFlag u hu hpe1) (dartOut ⟨e₁, he₁⟩) <
          rotDist M (pFlag u hu hpe1) (dartOut ⟨e₂, he₂⟩)) := by simp [← hiff1, hs_b1]
      have h2' : ¬ (rotDist M (pFlag u hu hpe1) (dartOut ⟨e₂, he₂⟩) <
          rotDist M (pFlag u hu hpe1) (dartOut ⟨e₁, he₁⟩)) := by simp [← hiff2, hs_b2]
      wr_omega
    · decide
    · decide
    · have h1' := hiff1.mp hs_b1
      have h2' := hiff2.mp hs_b2
      wr_omega

end Necessity

end MinorDecomp.Planarity
