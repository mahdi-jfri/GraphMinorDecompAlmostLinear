module

public import MinorDecomp.Flpsz.FrameDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MinorDecomp.Wram.FastArithHook

/-!
# Crossing Grids, Column Intersection, and Concentric 4-Wall Cycles (`[FLPSZ]` Lemmas 11.1–11.2)

This file formalizes the crossing-grid machinery needed for `[FLPSZ, Lemma 11.3]`
(Fomin, Lokshtanov, Panolan, Saurabh, and Zehavi, *Hitting Topological Minors is FPT*,
`arXiv:1904.02944v2`, pp. 55–57):

* **Oriented-column monotonicity** (`Workspace.IsOrientedColumn.row_mono`,
  `Workspace.IsOrientedColumn.subpath_rows_between`): along any `j`-oriented column, the cell row
  index is weakly increasing, so any subpath between two vertices in rows `[r_lo, r_hi]` remains
  entirely inside rows `[r_lo, r_hi]`.
* **`lemma_11_1`** (`[FLPSZ, Lemma 11.1]`, `lemma:pathintersect`, p. 55): every `(ℓ, d₁, d₂)`-crossing
  segment of an `(ℓ, d₁)`-terminal-free, `(ℓ, d₁, α)`-vacant witness intersects every oriented
  column in the corresponding intermediate band (all four cases `(a)–(d)`).
* **Planar chord splitting and cycle nesting** (`PlaneGraph.chord_splits_inside`,
  `PlaneGraph.disjoint_cycles_enclosing_total`, `PlaneGraph.exists_concentric_of_disjoint_enclosing`):
  a real interior chord splits the inner face of a real cycle into two disjoint inner faces, and
  any `r + 1` pairwise vertex-disjoint real cycles enclosing a common vertex `v*` sort into a
  `PlaneGraph.IsConcentric r` sequence.
* **Direct 4-wall concentric-cycle bypass** (`exists_concentric_cycles_of_crossing_paths`): from
  `2 * r + 3` pairwise vertex-disjoint crossing paths and `2 * r + 4` alternate oriented columns
  in vacant rows, constructs a vertex `v*` avoiding all alternate columns and `r + 1` concentric
  real cycles `C₀, …, C_r` inside the crossing grid with `v* ∈ InStrictInner C₀` (avoiding the
  external `[RST94, (6.2)]` planar grid theorem while keeping all paper constants unchanged).
-/

namespace MinorDecomp

/-! ## Section 1: Oriented-column row monotonicity and Lemma 11.1 -/

namespace Workspace

private theorem walk_getElem_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) (hk : k < w.length) :
    G.Adj (w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega))
          (w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) := by
  induction w generalizing k with
  | nil => simp at hk
  | @cons a b c hab rest ih =>
    cases k with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have h0 : rest.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = b := by
        cases rest <;> rfl
      rw [h0]
      exact hab
    | succ k' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ]
      exact ih k' (by simp at hk; omega)

private theorem discrete_ivt_up (f : ℕ → ℕ) (a b m : ℕ) (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → f (k + 1) ≤ f k + 1)
    (ha : f a ≤ m) (hb : m + 1 ≤ f b) :
    ∃ k, a ≤ k ∧ k < b ∧ f k = m ∧ f (k + 1) = m + 1 := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; omega
  | succ b' ih =>
    by_cases hlt : a = b' + 1
    · subst hlt; omega
    · by_cases hprev : m + 1 ≤ f b'
      · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) (fun k hk1 hk2 => hstep k hk1 (by omega)) hprev
        exact ⟨k, h1, by omega, h3, h4⟩
      · have hup : f (b' + 1) ≤ f b' + 1 := hstep b' (by omega) (by omega)
        exact ⟨b', by omega, by omega, by omega, by omega⟩

private theorem discrete_ivt_down (f : ℕ → ℕ) (a b m : ℕ) (hab : a ≤ b)
    (hstep : ∀ k, a ≤ k → k < b → f k ≤ f (k + 1) + 1)
    (ha : m + 1 ≤ f a) (hb : f b ≤ m) :
    ∃ k, a ≤ k ∧ k < b ∧ f k = m + 1 ∧ f (k + 1) = m := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; omega
  | succ b' ih =>
    by_cases hlt : a = b' + 1
    · subst hlt; omega
    · by_cases hprev : f b' ≤ m
      · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) (fun k hk1 hk2 => hstep k hk1 (by omega)) hprev
        exact ⟨k, h1, by omega, h3, h4⟩
      · have hdn : f b' ≤ f (b' + 1) + 1 := hstep b' (by omega) (by omega)
        exact ⟨b', by omega, by omega, by omega, by omega⟩

private theorem walk_getElem_edge {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) (hk : k < w.length) :
    s(w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega),
      w.support[k + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ w.edges := by
  induction w generalizing k with
  | nil => simp at hk
  | @cons a b c hab rest ih =>
    cases k with
    | zero =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons,
        List.getElem_cons_zero, List.getElem_cons_succ, List.mem_cons]
      left
      have h0 : rest.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = b := by
        cases rest <;> rfl
      rw [h0]
    | succ k' =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons,
        List.getElem_cons_succ, List.mem_cons]
      right
      exact ih k' (by simp at hk; omega)

/-- Along any `j`-oriented column `P` of `W`, the row index of `P.support[k]` is weakly
increasing in `k`. -/
public theorem IsOrientedColumn.row_mono {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (j : Fin q) {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumn hq j P)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ P.length)
    {r₁ r₂ : Fin q}
    (ha : P.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₁ j)
    (hb_cell : P.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r₂ j) :
    r₁.1 ≤ r₂.1 := by
  classical
  have hrow_ex : ∀ k (hk : k ≤ P.length),
      ∃ r : Fin q, P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r j :=
    fun k hk => hP.1.2.1 _ (List.getElem_mem _)
  let rowFin : ℕ → Fin q := fun k =>
    if hk : k ≤ P.length then Classical.choose (hrow_ex k hk) else ⟨0, hq⟩
  have hrow_mem : ∀ k (hk : k ≤ P.length),
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell (rowFin k) j := by
    intro k hk
    simp only [rowFin, hk, ↓reduceDIte]
    exact Classical.choose_spec (hrow_ex k hk)
  have hrow_eq : ∀ k (hk : k ≤ P.length) (r : Fin q),
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r j →
      (rowFin k).1 = r.1 := by
    intro k hk r hr
    have hm := hrow_mem k hk
    by_contra hne
    have hne' : (rowFin k, j) ≠ (r, j) := fun h => hne (congrArg (fun p => p.1.1) h)
    exact Finset.disjoint_left.mp (W.cell_disj (rowFin k) j r j hne') hm hr
  have hstep : ∀ k, k < P.length →
      (rowFin (k + 1)).1 ≤ (rowFin k).1 + 1 ∧ (rowFin k).1 ≤ (rowFin (k + 1)).1 + 1 := by
    intro k hk
    have hadj := walk_getElem_adj P k hk
    have h1 := hrow_mem k (by omega)
    have h2 := hrow_mem (k + 1) (by omega)
    rcases W.observation_10_1 (rowFin k) j h1 hadj with ⟨i', j', hv', hdi, _⟩ | ⟨_, hnotW⟩
    · have heq : (i', j') = (rowFin (k + 1), j) := by
        by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj i' j' (rowFin (k + 1)) j hne) hv' h2
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases Int.natAbs_eq (((rowFin k).1 : ℤ) - (rowFin (k + 1)).1) with h | h <;> omega
    · exact absurd (W.cell_sub_verts (rowFin (k + 1)) j h2) hnotW
  have hrow0 : (rowFin 0).1 = 0 := by
    have h0 : P.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = u := by
      clear hrow_ex rowFin hrow_mem hrow_eq hstep
      cases P <;> rfl
    exact hrow_eq 0 (Nat.zero_le _) ⟨0, hq⟩ (h0.symm ▸ hP.2.1)
  have hrowa : (rowFin a).1 = r₁.1 := hrow_eq a (by omega) r₁ ha
  have hrowb : (rowFin b).1 = r₂.1 := hrow_eq b hb r₂ hb_cell
  by_contra hlt
  push Not at hlt
  let m : ℕ := r₂.1
  have hm_lt : m + 1 < q := by have := r₁.2; omega
  obtain ⟨k₁, _, hk₁_lt, hk₁_0, hk₁_1⟩ :=
    discrete_ivt_up (fun k => (rowFin k).1) 0 a m (Nat.zero_le _)
      (fun k _ hk => (hstep k (by omega)).1) (by omega) (by omega)
  obtain ⟨k₂, hk₂_ge, hk₂_lt, hk₂_0, hk₂_1⟩ :=
    discrete_ivt_down (fun k => (rowFin k).1) a b m hab
      (fun k _ hk => (hstep k (by omega)).2) (by omega) (by omega)
  have he₁_mem : s(P.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega),
      P.support[k₁ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ P.edges :=
    walk_getElem_edge P k₁ (by omega)
  have he₂_mem : s(P.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega),
      P.support[k₂ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ P.edges :=
    walk_getElem_edge P k₂ (by omega)
  have huniq := hP.1.2.2 m hm_lt
  have hmk₁ : rowFin k₁ = ⟨m, by omega⟩ := Fin.ext hk₁_0
  have hmk₁' : rowFin (k₁ + 1) = ⟨m + 1, hm_lt⟩ := Fin.ext hk₁_1
  have hmk₂ : rowFin k₂ = ⟨m + 1, hm_lt⟩ := Fin.ext hk₂_0
  have hmk₂' : rowFin (k₂ + 1) = ⟨m, by omega⟩ := Fin.ext hk₂_1
  have he₁_prop : s(P.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega),
      P.support[k₁ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ P.edges ∧
      ∃ x y, s(P.support[k₁]'(by rw [SimpleGraph.Walk.length_support]; omega),
        P.support[k₁ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) = s(x, y) ∧
        x ∈ W.cell ⟨m, by omega⟩ j ∧ y ∈ W.cell ⟨m + 1, hm_lt⟩ j :=
    ⟨he₁_mem, _, _, rfl, hmk₁ ▸ hrow_mem k₁ (by omega), hmk₁' ▸ hrow_mem (k₁ + 1) (by omega)⟩
  have he₂_prop : s(P.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega),
      P.support[k₂ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) ∈ P.edges ∧
      ∃ x y, s(P.support[k₂]'(by rw [SimpleGraph.Walk.length_support]; omega),
        P.support[k₂ + 1]'(by rw [SimpleGraph.Walk.length_support]; omega)) = s(x, y) ∧
        x ∈ W.cell ⟨m, by omega⟩ j ∧ y ∈ W.cell ⟨m + 1, hm_lt⟩ j :=
    ⟨he₂_mem, _, _, Sym2.eq_swap, hmk₂' ▸ hrow_mem (k₂ + 1) (by omega), hmk₂ ▸ hrow_mem k₂ (by omega)⟩
  have heq_edges := huniq.unique he₁_prop he₂_prop
  have hnd_inj := List.nodup_iff_injective_getElem.mp hP.1.1.support_nodup
  rw [Sym2.eq_iff] at heq_edges
  rcases heq_edges with ⟨h_eq, _⟩ | ⟨h_eq, _⟩
  · have hfin : (⟨k₁, by rw [SimpleGraph.Walk.length_support]; omega⟩ : Fin P.support.length) =
        ⟨k₂, by rw [SimpleGraph.Walk.length_support]; omega⟩ := hnd_inj h_eq
    have := Fin.mk.inj hfin; omega
  · have hfin : (⟨k₁, by rw [SimpleGraph.Walk.length_support]; omega⟩ : Fin P.support.length) =
        ⟨k₂ + 1, by rw [SimpleGraph.Walk.length_support]; omega⟩ := hnd_inj h_eq
    have := Fin.mk.inj hfin; omega

/-- Every vertex on the subpath of a `j`-oriented column between indices `a ≤ b` whose endpoints
lie in rows `[r_lo, r_hi]` also lies in rows `[r_lo, r_hi]`. -/
public theorem IsOrientedColumn.subpath_rows_between {Γ : PlaneGraph} {q : ℕ} (W : Workspace Γ q)
    (hq : 0 < q) (j : Fin q) {u v : ℕ} {P : Γ.adj.Walk u v}
    (hP : W.IsOrientedColumn hq j P)
    {a b r_lo r_hi : ℕ} (hab : a ≤ b) (hb : b ≤ P.length)
    {ra rb : Fin q}
    (ha : P.support[a]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell ra j)
    (hb_cell : P.support[b]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell rb j)
    (hlo : r_lo ≤ ra.1) (hhi : rb.1 ≤ r_hi)
    {k : ℕ} (hka : a ≤ k) (hkb : k ≤ b) :
    ∃ r : Fin q, r_lo ≤ r.1 ∧ r.1 ≤ r_hi ∧
      P.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r j := by
  obtain ⟨r, hr⟩ := hP.1.2.1 _ (List.getElem_mem (l := P.support) (n := k) (by rw [SimpleGraph.Walk.length_support]; omega))
  have h1 := hP.row_mono W hq j hka (by omega) ha hr
  have h2 := hP.row_mono W hq j hkb hb hr hb_cell
  exact ⟨r, by omega, by omega, hr⟩

end Workspace

/-! ### Lemma 11.1 (`[FLPSZ, Lemma 11.1]`, `lemma:pathintersect`, p. 55) -/

/-- Lift a walk in `I.repGraph.graph.adj` whose vertices all lie in `W.frameBandVerts ℓ d` to a
walk in `I.D.plane.adj` with the exact same support, using `observation_11_1`. -/
public theorem walk_in_plane_of_band (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d : ℕ) {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d M)
    {u v : ℕ} (w : I.repGraph.graph.adj.Walk u v)
    (hsub : ∀ x ∈ w.support, x ∈ W.frameBandVerts ℓ d)
    (hedges : ∀ x y, s(x, y) ∈ w.edges → (I.repWitness M).realization.adj.Adj x y) :
    ∃ w' : I.D.plane.adj.Walk u v, w'.support = w.support := by
  have hobs := (I.observation_11_1 W ℓ d htf).2.2.2
  induction w with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b c hab rest ih =>
    have haU : a ∈ W.frameBandVerts ℓ d := hsub a (List.mem_cons_self ..)
    have hM'adj : (I.repWitness M).realization.adj.Adj a b :=
      hedges a b (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self ..)
    have hpl : I.D.plane.adj.Adj a b := hobs a b hM'adj (Or.inl haU)
    obtain ⟨rest', hrest'⟩ := ih
      (fun x hx => hsub x (List.mem_cons_of_mem a hx))
      (fun x y hxy => hedges x y (by rw [SimpleGraph.Walk.edges_cons]; exact List.mem_cons_of_mem _ hxy))
    exact ⟨SimpleGraph.Walk.cons hpl rest', by simp [hrest']⟩

/-- Every cell in `Frame[t]` (`ℓ - d₁ ≤ t ≤ ℓ + d₁`) satisfying `vacantRow q ℓ d₁ α i` lies on the
vertical sides of `Frame[t]`: column `q - 1 - t` if `j < q`, or column `q + t` if `j ≥ q`. -/
public theorem frame_col_of_vacantRow {q ℓ d₁ α t : ℕ} (ht_lo : ℓ - d₁ ≤ t) (_ht_hi : t ≤ ℓ + d₁)
    (hℓd₁ : ℓ + d₁ < q) (hd₁α : d₁ + α < ℓ)
    {i j : Fin (2 * q)} (hf : Workspace.inFrame q t i j) (hvac : Workspace.vacantRow q ℓ d₁ α i) :
    (j.1 < q ∧ j.1 = q - 1 - t) ∨ (q ≤ j.1 ∧ j.1 = q + t) := by
  rcases hf with ⟨_, htop | hbot | hleft | hright⟩
  · exfalso; rcases hvac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · exfalso; rcases hvac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · left; omega
  · right; omega

/-- **Lemma 11.1** (`[FLPSZ, Lemma 11.1]`, `lemma:pathintersect`, p. 55):
Let `M` be an `(ℓ, d₁)`-terminal-free and `(ℓ, d₁, α)`-vacant witness (`ℓ + d₁ < q`, `d₂ < d₁`,
`d₁ + α < ℓ`), and let `(e, a, b)` be an `(ℓ, d₁, d₂)`-`side` `y` crossing segment of
`M' = I.repWitness M`. Let `P` be a `j`-oriented column of `W`. Then the segment intersects `P`
in all four cases:
- `(a)` `side = exterior`, `y ∈ {upLeft, downLeft}`, `q - 1 - ℓ - d₁ < j < q - 1 - ℓ - d₂`;
- `(b)` `side = interior`, `y ∈ {upLeft, downLeft}`, `q - 1 - ℓ + d₂ < j < q - 1 - ℓ + d₁`;
- `(c)` `side = exterior`, `y ∈ {upRight, downRight}`, `q + ℓ + d₂ < j < q + ℓ + d₁`;
- `(d)` `side = interior`, `y ∈ {upRight, downRight}`, `q + ℓ - d₁ < j < q + ℓ - d₂`. -/
public theorem lemma_11_1 (I : FlpszInstance) {q : ℕ} (W : Workspace I.D.plane (2 * q))
    (ℓ d₁ d₂ α : ℕ) (hℓd₁ : ℓ + d₁ < q) (hd₂d₁ : d₂ < d₁) (hd₁α : d₁ + α < ℓ)
    {H : RootedGraph} {M : RootedTopoMinor H I.G}
    (htf : I.IsWitnessTermFree W ℓ d₁ M)
    (hvac : I.IsWitnessVacant W ℓ d₁ α M)
    (side : Workspace.SegmentSide) (y : Workspace.Quadrant)
    {e : ℕ × ℕ} {a b : ℕ}
    (hcross : I.IsCrossingSeg W ℓ d₁ d₂ side y (I.repWitness M) e a b)
    (j : Fin (2 * q)) {uP vP : ℕ} (P : I.D.plane.adj.Walk uP vP)
    (hP : W.IsOrientedColumn (by omega : 0 < 2 * q) j P)
    (hj_range :
      match side, y with
      | .exterior, .upLeft | .exterior, .downLeft =>
          q - 1 - ℓ - d₁ < j.1 ∧ j.1 < q - 1 - ℓ - d₂
      | .interior, .upLeft | .interior, .downLeft =>
          q - 1 - ℓ + d₂ < j.1 ∧ j.1 < q - 1 - ℓ + d₁
      | .exterior, .upRight | .exterior, .downRight =>
          q + ℓ + d₂ < j.1 ∧ j.1 < q + ℓ + d₁
      | .interior, .upRight | .interior, .downRight =>
          q + ℓ - d₁ < j.1 ∧ j.1 < q + ℓ - d₂) :
    ∃ hp : e.1 < e.2 ∧ H.graph.adj.Adj e.1 e.2,
      ∃ (k : ℕ) (hk : k ≤ ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).length),
        a ≤ k ∧ k ≤ b ∧
        ((I.repWitness M).varphi e.1 e.2 hp.1 hp.2).support[k]'(by
          rw [SimpleGraph.Walk.length_support]; omega) ∈ P.support := by
  classical
  rcases hcross with ⟨⟨hp, hab, hb, hverts, ha_end, hb_end, hside_end, hint⟩,
    ⟨_, _, hquad⟩, ⟨_, k_mid, hk_mid_le, hka, hkb, hmid_frame⟩⟩
  set w := (I.repWitness M).varphi e.1 e.2 hp.1 hp.2
  have hband_k : ∀ k (hk : k ≤ w.length), a ≤ k → k ≤ b →
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameBandVerts ℓ d₁ := by
    intro k hk h1 h2
    by_cases hka' : k = a
    · subst hka'
      rcases Finset.mem_union.mp ha_end with h | h
      · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_refl _, by omega, h⟩
      · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_refl _, h⟩
    · by_cases hkb' : k = b
      · subst hkb'
        rcases Finset.mem_union.mp hb_end with h | h
        · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ - d₁, le_refl _, by omega, h⟩
        · exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨ℓ + d₁, by omega, le_refl _, h⟩
      · rcases (W.mem_strictBandVerts_iff ℓ d₁ _).mp (hint k hk (by omega) (by omega)) with ⟨t, ht1, ht2, hvt⟩
        exact (W.mem_frameBandVerts_iff ℓ d₁ _).mpr ⟨t, by omega, by omega, hvt⟩
  -- Pick the endpoint `k_end ∈ {a, b}` lying in `Frame[ℓ ± d₁]`.
  have hend_ex : ∃ k_end, (k_end = a ∨ k_end = b) ∧ ∃ hk_end : k_end ≤ w.length,
      w.support[k_end]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        match side with | .exterior => W.frameVerts (ℓ + d₁) | .interior => W.frameVerts (ℓ - d₁) := by
    cases side with
    | exterior =>
      rcases hside_end with h | h
      · exact ⟨a, Or.inl rfl, by omega, h⟩
      · exact ⟨b, Or.inr rfl, hb, h⟩
    | interior =>
      rcases hside_end with h | h
      · exact ⟨a, Or.inl rfl, by omega, h⟩
      · exact ⟨b, Or.inr rfl, hb, h⟩
  obtain ⟨k_end, hkend_ab, hkend_le, hkend_frame⟩ := hend_ex
  -- Extract the slice `Q` between `min k_end k_mid` and `max k_end k_mid` and lift to `I.D.plane`.
  let lo := min k_end k_mid
  let hi := max k_end k_mid
  have hlo_hi : lo ≤ hi := min_le_max
  have hhi_le : hi ≤ w.length := max_le hkend_le hk_mid_le
  have hlo_ge : a ≤ lo := le_min (by rcases hkend_ab with rfl | rfl <;> omega) hka
  have hhi_le_b : hi ≤ b := max_le (by rcases hkend_ab with rfl | rfl <;> omega) hkb
  let sl := walkSlice w lo hi hlo_hi hhi_le
  have hsl_band : ∀ x ∈ sl.2.2.support, x ∈ W.frameBandVerts ℓ d₁ := by
    intro x hx
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff w lo hi hlo_hi hhi_le x).mp hx
    exact hband_k k hk (by omega) (by omega)
  have hsl_edges : ∀ x z, s(x, z) ∈ sl.2.2.edges → (I.repWitness M).realization.adj.Adj x z := by
    intro x z hxz
    exact ⟨e, hp, walkSlice_edges_subset w lo hi hlo_hi hhi_le _ hxz⟩
  obtain ⟨Q, hQsupp⟩ := walk_in_plane_of_band I W ℓ d₁ htf sl.2.2 hsl_band hsl_edges
  -- Every vertex on `Q` lies in a vacant row (hence `0 < i < 2 * q - 1`).
  have hQ_rows : ∀ x ∈ Q.support, ∃ r c : Fin (2 * q), 0 < r.1 ∧ r.1 + 1 < 2 * q ∧ x ∈ W.cell r c := by
    intro x hx
    rw [hQsupp] at hx
    obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff w lo hi hlo_hi hhi_le x).mp hx
    obtain ⟨t, ht1, ht2, hvt⟩ := (W.mem_frameBandVerts_iff ℓ d₁ _).mp (hband_k k hk (by omega) (by omega))
    obtain ⟨r, c, hfr, hcell⟩ := (W.mem_frameVerts_iff t _).mp hvt
    have hxM' : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        (I.repWitness M).realization.verts := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(H.graph.adj_verts _ _ hp.2).1, (H.graph.adj_verts _ _ hp.2).2⟩, hp⟩
      · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]
        exact List.getElem_mem _
    have hvr := hvac _ hxM' r c ⟨t, ht1, ht2, hfr⟩ hcell
    refine ⟨r, c, ?_, ?_, hcell⟩
    · rcases hvr with ⟨hvr1, _⟩ | ⟨hvr1, _⟩ <;> omega
    · rcases hvr with ⟨_, hvr2⟩ | ⟨_, hvr2⟩ <;> omega
  -- Helper: compute the column of `w.support[k]` when it lies in `Frame[t]`.
  have hcol_of_frame : ∀ (k : ℕ) (hk : k ≤ w.length) (hka' : a ≤ k) (hkb' : k ≤ b) (t : ℕ),
      ℓ - d₁ ≤ t → t ≤ ℓ + d₁ →
      w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.frameVerts t →
      ∃ r c : Fin (2 * q), w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈ W.cell r c ∧
        c.1 = (match y with | .upLeft | .downLeft => q - 1 - t | .upRight | .downRight => q + t) := by
    intro k hk hka' hkb' t ht1 ht2 hvt
    obtain ⟨r, c, hfr, hcell⟩ := (W.mem_frameVerts_iff t _).mp hvt
    obtain ⟨r', c', hq', hcell'⟩ := hquad k hk hka' hkb'
    have heq : (r, c) = (r', c') := by
      by_contra hne; exact Finset.disjoint_left.mp (W.cell_disj r c r' c' hne) hcell hcell'
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hxM' : w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega) ∈
        (I.repWitness M).realization.verts := by
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(H.graph.adj_verts _ _ hp.2).1, (H.graph.adj_verts _ _ hp.2).2⟩, hp⟩
      · rw [dite_eq_left_of_eq_true (eq_true hp), List.mem_toFinset]
        exact List.getElem_mem _
    have hvr := hvac _ hxM' r c ⟨t, ht1, ht2, hfr⟩ hcell
    have hcol := frame_col_of_vacantRow ht1 ht2 hℓd₁ hd₁α hfr hvr
    refine ⟨r, c, hcell, ?_⟩
    cases y <;> dsimp only [Workspace.inQuadrant] at hq' ⊢ <;> rcases hcol with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  -- Get cells for `k_end` and `k_mid`.
  have hcell_end_mid :
      ∃ (r₁ c₁ r₂ c₂ : Fin (2 * q)),
        sl.1 ∈ W.cell r₁ c₁ ∧ sl.2.1 ∈ W.cell r₂ c₂ ∧
        ((c₁.1 < j.1 ∧ j.1 < c₂.1) ∨ (c₂.1 < j.1 ∧ j.1 < c₁.1)) := by
    have hfst := walkSlice_fst w lo hi hlo_hi hhi_le
    have hsnd := walkSlice_snd w lo hi hlo_hi hhi_le
    cases side with
    | exterior =>
      obtain ⟨r_e, c_e, hce, hce_val⟩ := hcol_of_frame k_end hkend_le
        (by rcases hkend_ab with rfl | rfl <;> omega) (by rcases hkend_ab with rfl | rfl <;> omega)
        (ℓ + d₁) (by omega) (le_refl _) hkend_frame
      obtain ⟨r_m, c_m, hcm, hcm_val⟩ := hcol_of_frame k_mid hk_mid_le hka hkb
        (ℓ + d₂) (by omega) (by omega) hmid_frame
      by_cases hle : k_end ≤ k_mid
      · have hlo_eq : lo = k_end := Nat.min_eq_left hle
        have hhi_eq : hi = k_mid := Nat.max_eq_right hle
        refine ⟨r_e, c_e, r_m, c_m, ?_, ?_, ?_⟩
        · rw [hfst]; simpa [hlo_eq] using hce
        · rw [hsnd]; simpa [hhi_eq] using hcm
        · cases y <;> dsimp only at hce_val hcm_val hj_range <;> omega
      · have hlo_eq : lo = k_mid := Nat.min_eq_right (by omega)
        have hhi_eq : hi = k_end := Nat.max_eq_left (by omega)
        refine ⟨r_m, c_m, r_e, c_e, ?_, ?_, ?_⟩
        · rw [hfst]; simpa [hlo_eq] using hcm
        · rw [hsnd]; simpa [hhi_eq] using hce
        · cases y <;> dsimp only at hce_val hcm_val hj_range <;> omega
    | interior =>
      obtain ⟨r_e, c_e, hce, hce_val⟩ := hcol_of_frame k_end hkend_le
        (by rcases hkend_ab with rfl | rfl <;> omega) (by rcases hkend_ab with rfl | rfl <;> omega)
        (ℓ - d₁) (le_refl _) (by omega) hkend_frame
      obtain ⟨r_m, c_m, hcm, hcm_val⟩ := hcol_of_frame k_mid hk_mid_le hka hkb
        (ℓ - d₂) (by omega) (by omega) hmid_frame
      by_cases hle : k_end ≤ k_mid
      · have hlo_eq : lo = k_end := Nat.min_eq_left hle
        have hhi_eq : hi = k_mid := Nat.max_eq_right hle
        refine ⟨r_e, c_e, r_m, c_m, ?_, ?_, ?_⟩
        · rw [hfst]; simpa [hlo_eq] using hce
        · rw [hsnd]; simpa [hhi_eq] using hcm
        · cases y <;> dsimp only at hce_val hcm_val hj_range <;> omega
      · have hlo_eq : lo = k_mid := Nat.min_eq_right (by omega)
        have hhi_eq : hi = k_end := Nat.max_eq_left (by omega)
        refine ⟨r_m, c_m, r_e, c_e, ?_, ?_, ?_⟩
        · rw [hfst]; simpa [hlo_eq] using hcm
        · rw [hsnd]; simpa [hhi_eq] using hce
        · cases y <;> dsimp only at hce_val hcm_val hj_range <;> omega
  obtain ⟨r₁, c₁, r₂, c₂, h1, h2, hord⟩ := hcell_end_mid
  have hinter : ∃ x, x ∈ P.support ∧ x ∈ Q.support := by
    rcases hord with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
    · exact W.column_separates (by omega) j P hP.2.1 hP.2.2 hP.1.2.1 Q h1 h2 hc1 hc2 hQ_rows
    · obtain ⟨x, hxP, hxQr⟩ := W.column_separates (by omega) j P hP.2.1 hP.2.2 hP.1.2.1
        Q.reverse h2 h1 hc1 hc2 (fun x hx => hQ_rows x (by simpa [SimpleGraph.Walk.support_reverse] using hx))
      exact ⟨x, hxP, by simpa [SimpleGraph.Walk.support_reverse] using hxQr⟩
  obtain ⟨x, hxP, hxQ⟩ := hinter
  rw [hQsupp] at hxQ
  obtain ⟨k, hk, h1, h2, rfl⟩ := (mem_walkSlice_support_iff w lo hi hlo_hi hhi_le x).mp hxQ
  exact ⟨hp, k, hk, by omega, by omega, hxP⟩

/-! ## Section 2: Planar chord splitting and total nesting order on enclosing cycles -/

namespace PlaneGraph

/-- The inner-side flag predicate of a cycle `C` in `Γ`: flags not on the `outerFace` side. -/
@[expose] public def InsideFlag (Γ : PlaneGraph) (C : List (Fin Γ.map.F)) (x : Fin Γ.map.F) : Prop :=
  ¬ Γ.map.toMap.SameFaceSide C Γ.outerFace x

/-- **Cycle-side lifting**: if a real cycle `C'` has every edge either on `C` or strictly inside
`C`, then every outer-side flag of `C` is also an outer-side flag of `C'`; equivalently,
`InsideFlag C' ⊆ InsideFlag C`. -/
public theorem insideFlag_subset_of_edges_on_or_inside (Γ : PlaneGraph)
    {C C' : List (Fin Γ.map.F)}
    (hsub : ∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle C' z →
      Γ.map.toMap.OnCycle C z ∨ Γ.InsideFlag C z)
    {x : Fin Γ.map.F} (hx : Γ.InsideFlag C' x) : Γ.InsideFlag C x := by
  intro hside
  apply hx
  have hlift : ∀ a b : Fin Γ.map.F,
      Γ.map.toMap.SameFaceSide C a b →
      Γ.map.toMap.SameFaceSide C Γ.outerFace a →
      Γ.map.toMap.SameFaceSide C' a b := by
    intro a b hab
    induction hab with
    | refl _ => intro _; exact Relation.EqvGen.refl _
    | symm u v huv ih => intro hv; exact (ih (Relation.EqvGen.trans _ _ _ hv huv.symm)).symm
    | trans u v w huv hvw ih1 ih2 =>
      intro hu
      exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 (Relation.EqvGen.trans _ _ _ hu huv))
    | rel u v huv =>
      intro hu
      rcases huv with hf | ⟨rfl, hnotC⟩
      · exact Relation.EqvGen.rel _ _ (Or.inl hf)
      · refine Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun honC' => ?_⟩)
        rcases hsub u honC' with honC | hinC
        · exact hnotC honC
        · exact hinC hu
  exact hlift Γ.outerFace x hside (Relation.EqvGen.refl _)

/-- **Chord splitting at the flag level**: suppose a real cycle `M` is partitioned into two
edge-disjoint arcs `M₁` and `M₂`, and a chord edge set `γ` (nonempty, disjoint from `M`, with all
flags in `InsideFlag M`) closes them into two real cycles `C₁` and `C₂` such that:
- `OnCycle M z ↔ OnCycle M₁ z ∨ OnCycle M₂ z`,
- `OnCycle C₁ z ↔ OnCycle M₁ z ∨ OnCycle γ z`,
- `OnCycle C₂ z ↔ OnCycle M₂ z ∨ OnCycle γ z`,
- `M₁`, `M₂`, `γ` are pairwise edge-disjoint, and `γ` is nonempty (`∃ f, OnCycle γ f`).
Then `InsideFlag M` is the exact **disjoint union** of `InsideFlag C₁` and `InsideFlag C₂`! -/
public theorem chord_splits_inside (Γ : PlaneGraph)
    {M C₁ C₂ : List (Fin Γ.map.F)}
    (hM : Γ.IsRealCycle M) (hC₁ : Γ.IsRealCycle C₁) (hC₂ : Γ.IsRealCycle C₂)
    (OnM₁ OnM₂ Onγ : Fin Γ.map.F → Prop)
    (hM_eq : ∀ z, Γ.map.toMap.OnCycle M z ↔ OnM₁ z ∨ OnM₂ z)
    (hC₁_eq : ∀ z, Γ.map.toMap.OnCycle C₁ z ↔ OnM₁ z ∨ Onγ z)
    (hC₂_eq : ∀ z, Γ.map.toMap.OnCycle C₂ z ↔ OnM₂ z ∨ Onγ z)
    (hdisj_12 : ∀ z, ¬ (OnM₁ z ∧ OnM₂ z))
    (hdisj_1γ : ∀ z, ¬ (OnM₁ z ∧ Onγ z))
    (hdisj_2γ : ∀ z, ¬ (OnM₂ z ∧ Onγ z))
    (hγ_in : ∀ z, Onγ z → Γ.InsideFlag M z)
    (hγ_ne : ∃ f ∈ C₁, Onγ f) :
    (∀ x, Γ.InsideFlag C₁ x → Γ.InsideFlag M x) ∧
    (∀ x, Γ.InsideFlag C₂ x → Γ.InsideFlag M x) ∧
    (∀ x, Γ.InsideFlag M x → Γ.InsideFlag C₁ x ∨ Γ.InsideFlag C₂ x) ∧
    (∀ x, ¬ (Γ.InsideFlag C₁ x ∧ Γ.InsideFlag C₂ x)) := by
  have hM_cls := Γ.map_valid.1.1
  have hχ := Γ.map_sphere
  have hsub₁ : ∀ x, Γ.InsideFlag C₁ x → Γ.InsideFlag M x := fun x hx =>
    Γ.insideFlag_subset_of_edges_on_or_inside (fun z hz => by
      rcases (hC₁_eq z).mp hz with h1 | hγ
      · exact Or.inl ((hM_eq z).mpr (Or.inl h1))
      · exact Or.inr (hγ_in z hγ)) hx
  have hsub₂ : ∀ x, Γ.InsideFlag C₂ x → Γ.InsideFlag M x := fun x hx =>
    Γ.insideFlag_subset_of_edges_on_or_inside (fun z hz => by
      rcases (hC₂_eq z).mp hz with h2 | hγ
      · exact Or.inl ((hM_eq z).mpr (Or.inr h2))
      · exact Or.inr (hγ_in z hγ)) hx
  -- Helper: `SameFaceSide` avoiding `M ∪ γ`.
  let ReachIn : Fin Γ.map.F → Fin Γ.map.F → Prop :=
    Relation.EqvGen (Γ.map.toMap.faceStepOff fun z => Γ.map.toMap.OnCycle M z ∨ Onγ z)
  have hReachIn_C₁ : ∀ a b, ReachIn a b → Γ.map.toMap.SameFaceSide C₁ a b := by
    intro a b hab
    exact hab.mono fun u v huv => by
      rcases huv with hf | ⟨rfl, hnot⟩
      · exact Or.inl hf
      · refine Or.inr ⟨rfl, fun hc1 => hnot ?_⟩
        rcases (hC₁_eq u).mp hc1 with h1 | hγ
        · exact Or.inl ((hM_eq u).mpr (Or.inl h1))
        · exact Or.inr hγ
  have hOnM_t2 : ∀ z, Γ.map.toMap.OnCycle M (Γ.map.t2 z) ↔ Γ.map.toMap.OnCycle M z := by
    intro z
    constructor <;> rintro ⟨c, hc, hse⟩
    · exact ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t2 z).symm⟩
    · exact ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t2 z)⟩
  have hOnC₁_t2 : ∀ z, Γ.map.toMap.OnCycle C₁ (Γ.map.t2 z) ↔ Γ.map.toMap.OnCycle C₁ z := by
    intro z
    constructor <;> rintro ⟨c, hc, hse⟩
    · exact ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t2 z).symm⟩
    · exact ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t2 z)⟩
  have hOnM₂_t2 : ∀ z, OnM₂ (Γ.map.t2 z) ↔ OnM₂ z := by
    intro z
    constructor <;> intro h
    · rcases (hM_eq z).mp ((hOnM_t2 z).mp ((hM_eq _).mpr (Or.inr h))) with h1 | h2
      · have : Γ.map.toMap.OnCycle C₁ (Γ.map.t2 z) :=
          (hOnC₁_t2 z).mpr ((hC₁_eq z).mpr (Or.inl h1))
        rcases (hC₁_eq _).mp this with h1' | hγ'
        · exact absurd ⟨h1', h⟩ (hdisj_12 _)
        · exact absurd ⟨h, hγ'⟩ (hdisj_2γ _)
      · exact h2
    · rcases (hM_eq (Γ.map.t2 z)).mp ((hOnM_t2 z).mpr ((hM_eq z).mpr (Or.inr h))) with h1' | h2'
      · have : Γ.map.toMap.OnCycle C₁ z := (hOnC₁_t2 z).mp ((hC₁_eq _).mpr (Or.inl h1'))
        rcases (hC₁_eq z).mp this with h1 | hγ
        · exact absurd ⟨h1, h⟩ (hdisj_12 z)
        · exact absurd ⟨h, hγ⟩ (hdisj_2γ z)
      · exact h2'
  have hOnM₁_t2 : ∀ z, OnM₁ (Γ.map.t2 z) ↔ OnM₁ z := by
    intro z
    constructor <;> intro h
    · rcases (hM_eq z).mp ((hOnM_t2 z).mp ((hM_eq _).mpr (Or.inl h))) with h1 | h2
      · exact h1
      · exact absurd ⟨h, (hOnM₂_t2 z).mpr h2⟩ (hdisj_12 _)
    · rcases (hM_eq (Γ.map.t2 z)).mp ((hOnM_t2 z).mpr ((hM_eq z).mpr (Or.inl h))) with h1' | h2'
      · exact h1'
      · exact absurd ⟨h, (hOnM₂_t2 z).mp h2'⟩ (hdisj_12 z)
  -- Helper: from `SameFaceSide C₁ Γ.outerFace x` with `InsideFlag M x`, reach `x` via `ReachIn`
  -- from some `y₂` with `OnM₂ y₂ ∧ InsideFlag M y₂`.
  have hreach_from_M₂ : ∀ x, Γ.map.toMap.SameFaceSide C₁ Γ.outerFace x → Γ.InsideFlag M x →
      ∃ y₂, OnM₂ y₂ ∧ Γ.InsideFlag M y₂ ∧ ReachIn y₂ x := by
    intro x hs hx
    let P : Fin Γ.map.F → Prop := fun a =>
      ¬ Γ.InsideFlag M a ∨ ∃ y₂, OnM₂ y₂ ∧ Γ.InsideFlag M y₂ ∧ ReachIn y₂ a
    have hP_step : ∀ a b, Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C₁) a b → (P a ↔ P b) := by
      intro a b hab
      have hdir : ∀ u v, Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C₁) u v → P u → P v := by
        intro u v huv hu
        rcases huv with hf | ⟨rfl, hnotC₁⟩
        · have hsfM : Γ.map.toMap.SameFaceSide M u v := Relation.EqvGen.rel _ _ (Or.inl hf)
          have hRuv : ReachIn u v := Relation.EqvGen.rel _ _ (Or.inl hf)
          rcases hu with hout | ⟨y₂, hy₂M, hy₂in, hy₂R⟩
          · left; intro hvin; exact hout (fun hsM => hvin (Relation.EqvGen.trans _ _ _ hsM hsfM))
          · right; exact ⟨y₂, hy₂M, hy₂in, Relation.EqvGen.trans _ _ _ hy₂R hRuv⟩
        · by_cases huM : Γ.map.toMap.OnCycle M u
          · have huM₂ : OnM₂ u := by
              rcases (hM_eq u).mp huM with h1 | h2
              · exact absurd ((hC₁_eq u).mpr (Or.inl h1)) hnotC₁
              · exact h2
            by_cases ht2in : Γ.InsideFlag M (Γ.map.t2 u)
            · right; exact ⟨Γ.map.t2 u, (hOnM₂_t2 u).mpr huM₂, ht2in, Relation.EqvGen.refl _⟩
            · left; exact ht2in
          · have hnotγ : ¬ Onγ u := fun hγ => hnotC₁ ((hC₁_eq u).mpr (Or.inr hγ))
            have hsfM : Γ.map.toMap.SameFaceSide M u (Γ.map.t2 u) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, huM⟩)
            have hRuv : ReachIn u (Γ.map.t2 u) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => h.elim huM hnotγ⟩)
            rcases hu with hout | ⟨y₂, hy₂M, hy₂in, hy₂R⟩
            · left; intro hvin; exact hout (fun hsM => hvin (Relation.EqvGen.trans _ _ _ hsM hsfM))
            · right; exact ⟨y₂, hy₂M, hy₂in, Relation.EqvGen.trans _ _ _ hy₂R hRuv⟩
      constructor
      · exact hdir a b hab
      · refine hdir b a ?_
        rcases hab with hf | ⟨rfl, hnotC₁⟩
        · left
          rcases hf with rfl | rfl
          · exact Or.inl (hM_cls.t0_t0 a).symm
          · exact Or.inr (hM_cls.t1_t1 a).symm
        · right
          exact ⟨(hM_cls.t2_t2 a).symm, fun h => hnotC₁ ((hOnC₁_t2 a).mp h)⟩
    have hP_eqv : ∀ a b, Γ.map.toMap.SameFaceSide C₁ a b → (P a ↔ P b) := by
      intro a b hab
      induction hab with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ hr => exact hP_step _ _ hr
    have hP0 : P Γ.outerFace := Or.inl (fun h => h (Relation.EqvGen.refl _))
    rcases (hP_eqv Γ.outerFace x hs).mp hP0 with hnot | hex
    · exact absurd hx hnot
    · exact hex
  -- Symmetrically, from `SameFaceSide C₂ Γ.outerFace x` with `InsideFlag M x`, reach `x` from `M₁`.
  have hOnC₂_t2 : ∀ z, Γ.map.toMap.OnCycle C₂ (Γ.map.t2 z) ↔ Γ.map.toMap.OnCycle C₂ z := by
    intro z
    constructor <;> rintro ⟨c, hc, hse⟩
    · exact ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t2 z).symm⟩
    · exact ⟨c, hc, hse.trans (Γ.map.toMap.sameEdge_t2 z)⟩
  have hreach_from_M₁ : ∀ x, Γ.map.toMap.SameFaceSide C₂ Γ.outerFace x → Γ.InsideFlag M x →
      ∃ y₁, OnM₁ y₁ ∧ Γ.InsideFlag M y₁ ∧ ReachIn y₁ x := by
    intro x hs hx
    let P : Fin Γ.map.F → Prop := fun a =>
      ¬ Γ.InsideFlag M a ∨ ∃ y₁, OnM₁ y₁ ∧ Γ.InsideFlag M y₁ ∧ ReachIn y₁ a
    have hP_step : ∀ a b, Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C₂) a b → (P a ↔ P b) := by
      intro a b hab
      have hdir : ∀ u v, Γ.map.toMap.faceStepOff (Γ.map.toMap.OnCycle C₂) u v → P u → P v := by
        intro u v huv hu
        rcases huv with hf | ⟨rfl, hnotC₂⟩
        · have hsfM : Γ.map.toMap.SameFaceSide M u v := Relation.EqvGen.rel _ _ (Or.inl hf)
          have hRuv : ReachIn u v := Relation.EqvGen.rel _ _ (Or.inl hf)
          rcases hu with hout | ⟨y₁, hy₁M, hy₁in, hy₁R⟩
          · left; intro hvin; exact hout (fun hsM => hvin (Relation.EqvGen.trans _ _ _ hsM hsfM))
          · right; exact ⟨y₁, hy₁M, hy₁in, Relation.EqvGen.trans _ _ _ hy₁R hRuv⟩
        · by_cases huM : Γ.map.toMap.OnCycle M u
          · have huM₁ : OnM₁ u := by
              rcases (hM_eq u).mp huM with h1 | h2
              · exact h1
              · exact absurd ((hC₂_eq u).mpr (Or.inl h2)) hnotC₂
            by_cases ht2in : Γ.InsideFlag M (Γ.map.t2 u)
            · right; exact ⟨Γ.map.t2 u, (hOnM₁_t2 u).mpr huM₁, ht2in, Relation.EqvGen.refl _⟩
            · left; exact ht2in
          · have hnotγ : ¬ Onγ u := fun hγ => hnotC₂ ((hC₂_eq u).mpr (Or.inr hγ))
            have hsfM : Γ.map.toMap.SameFaceSide M u (Γ.map.t2 u) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, huM⟩)
            have hRuv : ReachIn u (Γ.map.t2 u) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun h => h.elim huM hnotγ⟩)
            rcases hu with hout | ⟨y₁, hy₁M, hy₁in, hy₁R⟩
            · left; intro hvin; exact hout (fun hsM => hvin (Relation.EqvGen.trans _ _ _ hsM hsfM))
            · right; exact ⟨y₁, hy₁M, hy₁in, Relation.EqvGen.trans _ _ _ hy₁R hRuv⟩
      constructor
      · exact hdir a b hab
      · refine hdir b a ?_
        rcases hab with hf | ⟨rfl, hnotC₂⟩
        · left
          rcases hf with rfl | rfl
          · exact Or.inl (hM_cls.t0_t0 a).symm
          · exact Or.inr (hM_cls.t1_t1 a).symm
        · right
          exact ⟨(hM_cls.t2_t2 a).symm, fun h => hnotC₂ ((hOnC₂_t2 a).mp h)⟩
    have hP_eqv : ∀ a b, Γ.map.toMap.SameFaceSide C₂ a b → (P a ↔ P b) := by
      intro a b hab
      induction hab with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel _ _ hr => exact hP_step _ _ hr
    have hP0 : P Γ.outerFace := Or.inl (fun h => h (Relation.EqvGen.refl _))
    rcases (hP_eqv Γ.outerFace x hs).mp hP0 with hnot | hex
    · exact absurd hx hnot
    · exact hex
  -- Helper: if `OnCycle M y` and `InsideFlag M y`, then `¬ InsideFlag M (t2 y)`.
  have ht2_out_of_onM : ∀ y, Γ.map.toMap.OnCycle M y → Γ.InsideFlag M y →
      Γ.map.toMap.SameFaceSide M Γ.outerFace (Γ.map.t2 y) := by
    intro y ⟨c, hc, hse⟩ hyin
    have htwo := Map.cycle_two_sides hM_cls hχ hM.1
    have hcov := htwo.2.2 c hc Γ.outerFace
    rcases (Γ.map.toMap.sameEdge_iff hM_cls).mp hse with rfl | rfl | rfl | rfl
    · rcases hcov with hc_out | ht2c_out
      · exact absurd hc_out hyin
      · exact ht2c_out
    · have ht0c : Γ.map.toMap.SameFaceSide M c (Γ.map.t0 c) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      have ht02c : Γ.map.toMap.SameFaceSide M (Γ.map.t2 c) (Γ.map.t2 (Γ.map.t0 c)) := by
        rw [← hM_cls.t0_t2]
        exact Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      rcases hcov with hc_out | ht2c_out
      · exact absurd (Relation.EqvGen.trans _ _ _ hc_out ht0c) hyin
      · exact Relation.EqvGen.trans _ _ _ ht2c_out ht02c
    · rw [hM_cls.t2_t2]
      rcases hcov with hc_out | ht2c_out
      · exact hc_out
      · exact absurd ht2c_out hyin
    · have ht0c : Γ.map.toMap.SameFaceSide M c (Γ.map.t0 c) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      have ht02c : Γ.map.toMap.SameFaceSide M (Γ.map.t2 c) (Γ.map.t0 (Γ.map.t2 c)) :=
        Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
      rw [hM_cls.t0_t2, hM_cls.t2_t2]
      rcases hcov with hc_out | ht2c_out
      · exact Relation.EqvGen.trans _ _ _ hc_out ht0c
      · exact absurd (Relation.EqvGen.trans _ _ _ ht2c_out ht02c) hyin
  -- Helper: if `OnCycle C₁ y`, then `¬ SameFaceSide C₁ y (t2 y)`.
  have hnot_sf_t2_C₁ : ∀ y, Γ.map.toMap.OnCycle C₁ y →
      ¬ Γ.map.toMap.SameFaceSide C₁ y (Γ.map.t2 y) := by
    intro y ⟨c, hc, hse⟩ hsf
    have hsep := (Map.cycle_two_sides hM_cls hχ hC₁.1).2.1 c hc
    have ht0c : Γ.map.toMap.SameFaceSide C₁ c (Γ.map.t0 c) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    have ht02c : Γ.map.toMap.SameFaceSide C₁ (Γ.map.t2 c) (Γ.map.t0 (Γ.map.t2 c)) :=
      Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
    rcases (Γ.map.toMap.sameEdge_iff hM_cls).mp hse with rfl | rfl | rfl | rfl
    · exact hsep hsf
    · rw [← hM_cls.t0_t2] at hsf
      exact hsep (Relation.EqvGen.trans _ _ _ ht0c (Relation.EqvGen.trans _ _ _ hsf ht02c.symm))
    · rw [hM_cls.t2_t2] at hsf; exact hsep hsf.symm
    · rw [← hM_cls.t0_t2, hM_cls.t2_t2] at hsf
      exact hsep (Relation.EqvGen.trans _ _ _ ht02c (Relation.EqvGen.trans _ _ _ hsf ht0c.symm)).symm
  -- Step 2: `InsideFlag M x → InsideFlag C₁ x ∨ InsideFlag C₂ x`.
  have hcover : ∀ x, Γ.InsideFlag M x → Γ.InsideFlag C₁ x ∨ Γ.InsideFlag C₂ x := by
    intro x hxM
    by_contra hneither
    push Not at hneither
    have hs1 : Γ.map.toMap.SameFaceSide C₁ Γ.outerFace x := by
      by_contra h; exact hneither.1 h
    have hs2 : Γ.map.toMap.SameFaceSide C₂ Γ.outerFace x := by
      by_contra h; exact hneither.2 h
    obtain ⟨y₂, hy₂M₂, hy₂in, hRy₂⟩ := hreach_from_M₂ x hs1 hxM
    obtain ⟨y₁, hy₁M₁, hy₁in, hRy₁⟩ := hreach_from_M₁ x hs2 hxM
    have hR12 : ReachIn y₁ y₂ := Relation.EqvGen.trans _ _ _ hRy₁ hRy₂.symm
    have hC₁_12 : Γ.map.toMap.SameFaceSide C₁ y₁ y₂ := hReachIn_C₁ y₁ y₂ hR12
    have hnotC₁_y₂ : ¬ Γ.map.toMap.OnCycle C₁ y₂ := fun h => by
      rcases (hC₁_eq y₂).mp h with h1 | hγ
      · exact hdisj_12 y₂ ⟨h1, hy₂M₂⟩
      · exact hdisj_2γ y₂ ⟨hy₂M₂, hγ⟩
    have hC₁_y₂t2 : Γ.map.toMap.SameFaceSide C₁ y₂ (Γ.map.t2 y₂) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotC₁_y₂⟩)
    have hM_out_y₂ : Γ.map.toMap.SameFaceSide M Γ.outerFace (Γ.map.t2 y₂) :=
      ht2_out_of_onM y₂ ((hM_eq y₂).mpr (Or.inr hy₂M₂)) hy₂in
    have hM_out_y₁ : Γ.map.toMap.SameFaceSide M Γ.outerFace (Γ.map.t2 y₁) :=
      ht2_out_of_onM y₁ ((hM_eq y₁).mpr (Or.inl hy₁M₁)) hy₁in
    have hC₁_out_y₂ : Γ.map.toMap.SameFaceSide C₁ Γ.outerFace (Γ.map.t2 y₂) := by
      by_contra h; exact hsub₁ _ h hM_out_y₂
    have hC₁_out_y₁ : Γ.map.toMap.SameFaceSide C₁ Γ.outerFace (Γ.map.t2 y₁) := by
      by_contra h; exact hsub₁ _ h hM_out_y₁
    have hC₁_y₁t2 : Γ.map.toMap.SameFaceSide C₁ y₁ (Γ.map.t2 y₁) :=
      Relation.EqvGen.trans _ _ _ hC₁_12
        (Relation.EqvGen.trans _ _ _ hC₁_y₂t2
          (Relation.EqvGen.trans _ _ _ hC₁_out_y₂.symm hC₁_out_y₁))
    exact hnot_sf_t2_C₁ y₁ ((hC₁_eq y₁).mpr (Or.inl hy₁M₁)) hC₁_y₁t2
  -- Step 3: `¬ (InsideFlag C₁ x ∧ InsideFlag C₂ x)`.
  have hdisj : ∀ x, ¬ (Γ.InsideFlag C₁ x ∧ Γ.InsideFlag C₂ x) := by
    obtain ⟨f, hfC₁, hfγ⟩ := hγ_ne
    -- One of `f, t2 f` is in `InsideFlag C₁` and the other is in `OutsideFlag C₁` (hence `InsideFlag C₂`).
    have htwo₁ := Map.cycle_two_sides hM_cls hχ hC₁.1
    have hcov_f := htwo₁.2.2 f hfC₁ Γ.outerFace
    have hex_sep : ∃ g : Fin Γ.map.F, Γ.InsideFlag C₁ g ∧ ¬ Γ.InsideFlag C₂ g := by
      have hf_inM : Γ.InsideFlag M f := hγ_in f hfγ
      have ht2f_γ : Onγ (Γ.map.t2 f) := by
        have hC₁_t2 : Γ.map.toMap.OnCycle C₁ (Γ.map.t2 f) :=
          (hOnC₁_t2 f).mpr ⟨f, hfC₁, Γ.map.toMap.sameEdge_refl f⟩
        rcases (hC₁_eq _).mp hC₁_t2 with h1 | hγ
        · have hM_f := (hOnM₁_t2 f).mp h1
          exact absurd ⟨hM_f, hfγ⟩ (hdisj_1γ f)
        · exact hγ
      have ht2f_inM : Γ.InsideFlag M (Γ.map.t2 f) := hγ_in _ ht2f_γ
      have hnot_sf_t2_C₂ : ∀ y, Γ.map.toMap.OnCycle C₂ y →
          ¬ Γ.map.toMap.SameFaceSide C₂ y (Γ.map.t2 y) := by
        intro y ⟨c, hc, hse⟩ hsf
        have hsep := (Map.cycle_two_sides hM_cls hχ hC₂.1).2.1 c hc
        have ht0c : Γ.map.toMap.SameFaceSide C₂ c (Γ.map.t0 c) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        have ht02c : Γ.map.toMap.SameFaceSide C₂ (Γ.map.t2 c) (Γ.map.t0 (Γ.map.t2 c)) :=
          Relation.EqvGen.rel _ _ (Or.inl (Or.inl rfl))
        rcases (Γ.map.toMap.sameEdge_iff hM_cls).mp hse with rfl | rfl | rfl | rfl
        · exact hsep hsf
        · rw [← hM_cls.t0_t2] at hsf
          exact hsep (Relation.EqvGen.trans _ _ _ ht0c (Relation.EqvGen.trans _ _ _ hsf ht02c.symm))
        · rw [hM_cls.t2_t2] at hsf; exact hsep hsf.symm
        · rw [← hM_cls.t0_t2, hM_cls.t2_t2] at hsf
          exact hsep (Relation.EqvGen.trans _ _ _ ht02c (Relation.EqvGen.trans _ _ _ hsf ht0c.symm)).symm
      rcases hcov_f with hf_out | ht2f_out
      · have ht2f_in1 : Γ.InsideFlag C₁ (Γ.map.t2 f) := fun h =>
          htwo₁.2.1 f hfC₁ (Relation.EqvGen.trans _ _ _ hf_out.symm h)
        have hf_in2 : Γ.InsideFlag C₂ f := (hcover f hf_inM).resolve_left (fun h => h hf_out)
        have ht2f_out2 : ¬ Γ.InsideFlag C₂ (Γ.map.t2 f) := by
          intro ht2f_in2
          have htwo₂ := Map.cycle_two_sides hM_cls hχ hC₂.1
          obtain ⟨c₂, hc₂, hse₂⟩ := (hC₂_eq f).mpr (Or.inr hfγ)
          have hsf2 : Γ.map.toMap.SameFaceSide C₂ f (Γ.map.t2 f) := by
            rcases htwo₂.2.2 c₂ hc₂ Γ.outerFace with hc_out | ht2c_out
            · have hf_t2c : Γ.map.toMap.SameFaceSide C₂ f (Γ.map.t2 c₂) :=
                (htwo₂.2.2 c₂ hc₂ f).resolve_left (fun h => hf_in2 (Relation.EqvGen.trans _ _ _ hc_out h.symm))
              have ht2f_t2c : Γ.map.toMap.SameFaceSide C₂ (Γ.map.t2 f) (Γ.map.t2 c₂) :=
                (htwo₂.2.2 c₂ hc₂ (Γ.map.t2 f)).resolve_left (fun h => ht2f_in2 (Relation.EqvGen.trans _ _ _ hc_out h.symm))
              exact Relation.EqvGen.trans _ _ _ hf_t2c ht2f_t2c.symm
            · have hf_c : Γ.map.toMap.SameFaceSide C₂ f c₂ :=
                (htwo₂.2.2 c₂ hc₂ f).resolve_right (fun h => hf_in2 (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
              have ht2f_c : Γ.map.toMap.SameFaceSide C₂ (Γ.map.t2 f) c₂ :=
                (htwo₂.2.2 c₂ hc₂ (Γ.map.t2 f)).resolve_right (fun h => ht2f_in2 (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
              exact Relation.EqvGen.trans _ _ _ hf_c ht2f_c.symm
          exact hnot_sf_t2_C₂ f ((hC₂_eq f).mpr (Or.inr hfγ)) hsf2
        exact ⟨Γ.map.t2 f, ht2f_in1, ht2f_out2⟩
      · have hf_in1 : Γ.InsideFlag C₁ f := fun h =>
          htwo₁.2.1 f hfC₁ (Relation.EqvGen.trans _ _ _ h.symm ht2f_out)
        have ht2f_in2 : Γ.InsideFlag C₂ (Γ.map.t2 f) :=
          (hcover _ ht2f_inM).resolve_left (fun h => h ht2f_out)
        have hf_out2 : ¬ Γ.InsideFlag C₂ f := by
          intro hf_in2
          have htwo₂ := Map.cycle_two_sides hM_cls hχ hC₂.1
          obtain ⟨c₂, hc₂, hse₂⟩ := (hC₂_eq f).mpr (Or.inr hfγ)
          have hsf2 : Γ.map.toMap.SameFaceSide C₂ f (Γ.map.t2 f) := by
            rcases htwo₂.2.2 c₂ hc₂ Γ.outerFace with hc_out | ht2c_out
            · have hf_t2c : Γ.map.toMap.SameFaceSide C₂ f (Γ.map.t2 c₂) :=
                (htwo₂.2.2 c₂ hc₂ f).resolve_left (fun h => hf_in2 (Relation.EqvGen.trans _ _ _ hc_out h.symm))
              have ht2f_t2c : Γ.map.toMap.SameFaceSide C₂ (Γ.map.t2 f) (Γ.map.t2 c₂) :=
                (htwo₂.2.2 c₂ hc₂ (Γ.map.t2 f)).resolve_left (fun h => ht2f_in2 (Relation.EqvGen.trans _ _ _ hc_out h.symm))
              exact Relation.EqvGen.trans _ _ _ hf_t2c ht2f_t2c.symm
            · have hf_c : Γ.map.toMap.SameFaceSide C₂ f c₂ :=
                (htwo₂.2.2 c₂ hc₂ f).resolve_right (fun h => hf_in2 (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
              have ht2f_c : Γ.map.toMap.SameFaceSide C₂ (Γ.map.t2 f) c₂ :=
                (htwo₂.2.2 c₂ hc₂ (Γ.map.t2 f)).resolve_right (fun h => ht2f_in2 (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
              exact Relation.EqvGen.trans _ _ _ hf_c ht2f_c.symm
          exact hnot_sf_t2_C₂ f ((hC₂_eq f).mpr (Or.inr hfγ)) hsf2
        exact ⟨f, hf_in1, hf_out2⟩
    obtain ⟨g, hg_in1, hg_out2⟩ := hex_sep
    intro x ⟨hx1, hx2⟩
    -- Since `x, g ∈ InsideFlag C₁`, `SameFaceSide C₁ x g`.
    have hsf1 : Γ.map.toMap.SameFaceSide C₁ x g := by
      rcases htwo₁.2.2 f hfC₁ Γ.outerFace with hf_out | ht2f_out
      · have h1 := (htwo₁.2.2 f hfC₁ x).resolve_left (fun h => hx1 (Relation.EqvGen.trans _ _ _ hf_out h.symm))
        have h2 := (htwo₁.2.2 f hfC₁ g).resolve_left (fun h => hg_in1 (Relation.EqvGen.trans _ _ _ hf_out h.symm))
        exact Relation.EqvGen.trans _ _ _ h1 h2.symm
      · have h1 := (htwo₁.2.2 f hfC₁ x).resolve_right (fun h => hx1 (Relation.EqvGen.trans _ _ _ ht2f_out h.symm))
        have h2 := (htwo₁.2.2 f hfC₁ g).resolve_right (fun h => hg_in1 (Relation.EqvGen.trans _ _ _ ht2f_out h.symm))
        exact Relation.EqvGen.trans _ _ _ h1 h2.symm
    -- Lift `SameFaceSide C₁ x g` to `SameFaceSide C₂ x g` since every intermediate flag is in `InsideFlag C₁ ⊆ InsideFlag M`.
    have hlift : ∀ a b, Γ.map.toMap.SameFaceSide C₁ a b → Γ.InsideFlag C₁ a →
        Γ.map.toMap.SameFaceSide C₂ a b := by
      intro a b hab
      induction hab with
      | refl _ => intro _; exact Relation.EqvGen.refl _
      | symm u v huv ih =>
        intro hv
        have hu : Γ.InsideFlag C₁ u := fun h => hv (Relation.EqvGen.trans _ _ _ h huv)
        exact (ih hu).symm
      | trans u v w huv _ ih1 ih2 =>
        intro hu
        have hv : Γ.InsideFlag C₁ v := fun h => hu (Relation.EqvGen.trans _ _ _ h huv.symm)
        exact Relation.EqvGen.trans _ _ _ (ih1 hu) (ih2 hv)
      | rel u v huv =>
        intro hu
        rcases huv with hf | ⟨rfl, hnotC₁⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl hf)
        · refine Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun honC₂ => ?_⟩)
          rcases (hC₂_eq u).mp honC₂ with hM₂ | hγ
          · have huM : Γ.InsideFlag M u := hsub₁ u hu
            have hstep1 : Γ.map.toMap.SameFaceSide C₁ u (Γ.map.t2 u) :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hnotC₁⟩)
            have ht2_in1 : Γ.InsideFlag C₁ (Γ.map.t2 u) := fun h =>
              hu (Relation.EqvGen.trans _ _ _ h hstep1.symm)
            have ht2_inM : Γ.InsideFlag M (Γ.map.t2 u) := hsub₁ _ ht2_in1
            exact ht2_inM (ht2_out_of_onM u ((hM_eq u).mpr (Or.inr hM₂)) huM)
          · exact hnotC₁ ((hC₁_eq u).mpr (Or.inr hγ))
    have hsf2 : Γ.map.toMap.SameFaceSide C₂ x g := hlift x g hsf1 hx1
    have hg_side2 : Γ.map.toMap.SameFaceSide C₂ Γ.outerFace g := by
      by_contra h; exact hg_out2 h
    exact hx2 (Relation.EqvGen.trans _ _ _ hg_side2 hsf2.symm)
  exact ⟨hsub₁, hsub₂, hcover, hdisj⟩

/-- **Total nesting order on vertex-disjoint real cycles enclosing a common vertex `v*`**:
if `C₁` and `C₂` are vertex-disjoint real cycles in `Γ` and both satisfy `InStrictInner C v*`,
then either every vertex of `C₁` lies in `InStrictInner C₂` or every vertex of `C₂` lies in
`InStrictInner C₁` (and never both). -/
public theorem disjoint_cycles_enclosing_total (Γ : PlaneGraph)
    {C₁ C₂ : List (Fin Γ.map.F)} (hC₁ : Γ.IsRealCycle C₁) (hC₂ : Γ.IsRealCycle C₂)
    (hdisj : ∀ v, ¬ (Γ.OnCycleVert C₁ v ∧ Γ.OnCycleVert C₂ v))
    {v_star : ℕ} (hv₁ : Γ.InStrictInner C₁ v_star) (hv₂ : Γ.InStrictInner C₂ v_star) :
    ((∀ v, Γ.OnCycleVert C₁ v → Γ.InStrictInner C₂ v) ∨
     (∀ v, Γ.OnCycleVert C₂ v → Γ.InStrictInner C₁ v)) ∧
    ¬ ((∀ v, Γ.OnCycleVert C₁ v → Γ.InStrictInner C₂ v) ∧
       (∀ v, Γ.OnCycleVert C₂ v → Γ.InStrictInner C₁ v)) := by
  have hM := Γ.map_valid.1.1
  have hχ := Γ.map_sphere
  -- Helper: any cycle `C` avoiding `C'` either lies entirely inside `InStrictInner C'` or has NO
  -- vertex in `InStrictInner C'`.
  have hcycle_dichot : ∀ (A B : List (Fin Γ.map.F)), Γ.IsRealCycle A → Γ.IsRealCycle B →
      (∀ v, ¬ (Γ.OnCycleVert A v ∧ Γ.OnCycleVert B v)) →
      (∀ v, Γ.OnCycleVert A v → Γ.InStrictInner B v) ∨
      (∀ z : Fin Γ.map.F, Γ.map.toMap.OnCycle A z → Γ.map.toMap.SameFaceSide B Γ.outerFace z) := by
    intro A B hA hB hAB
    by_cases hex : ∃ v, Γ.OnCycleVert A v ∧ Γ.InStrictInner B v
    · left
      obtain ⟨v₀, hv₀A, hv₀B⟩ := hex
      intro v hvA
      -- All vertices of `A` are connected in `Γ.adj` along `A`, avoiding `B`.
      rcases hv₀A with ⟨c₀, hc₀, hlab₀⟩
      rcases hvA with ⟨c₁, hc₁, hlab₁⟩
      obtain ⟨i₀, hi₀, rfl⟩ := List.mem_iff_getElem.mp hc₀
      obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hc₁
      have hstep_in : ∀ k (hk : k < A.length),
          ∃ u w, Γ.map.lab (A[k]'hk) = some u ∧
            Γ.map.lab (A[(k + 1) % A.length]'(Nat.mod_lt _ hA.1.1)) = some w ∧
            Γ.adj.Adj u w := by
        intro k hk
        have hreal := hA.2 (A[k]'hk) (List.getElem_mem hk)
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 _ hreal).1
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 _ hreal).2.1
        have hlab_next := NodeMap.IsValid.lab_eq_of_sameVertex Γ.map_valid.1 (hA.1.2.2.2 ⟨k, hk⟩)
        refine ⟨u, w, hu, hlab_next.symm.trans hw, ⟨A[k]'hk, hreal, hu, hw⟩⟩
      have hwalk_all : ∀ d, ∀ u,
          Γ.map.lab (A[(i₀ + d) % A.length]'(Nat.mod_lt _ hA.1.1)) = some u →
          Γ.InStrictInner B u := by
        intro d
        induction d with
        | zero =>
          intro u hu
          have hidx : A[(i₀ + 0) % A.length]'(Nat.mod_lt _ hA.1.1) = A[i₀]'hi₀ := by
            congr 1; simp [Nat.mod_eq_of_lt hi₀]
          rw [hidx] at hu
          have : u = v₀ := Option.some.inj (hu.symm.trans hlab₀)
          exact this ▸ hv₀B
        | succ d ih =>
          intro u hu
          obtain ⟨a, b, ha, hb, hab⟩ := hstep_in ((i₀ + d) % A.length) (Nat.mod_lt _ hA.1.1)
          have hidx : A[((i₀ + d) % A.length + 1) % A.length]'(Nat.mod_lt _ hA.1.1) =
              A[(i₀ + (d + 1)) % A.length]'(Nat.mod_lt _ hA.1.1) := by
            congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          rw [hidx] at hb
          have hba : b = u := Option.some.inj (hb.symm.trans hu)
          subst hba
          have ha_in : Γ.InStrictInner B a := ih a ha
          have hb_notB : ¬ Γ.OnCycleVert B b := fun hB' =>
            hAB b ⟨⟨A[(i₀ + (d + 1)) % A.length]'(Nat.mod_lt _ hA.1.1), List.getElem_mem _, hu⟩, hB'⟩
          exact (Γ.adj_closedInner_of_strictInner hB.1 ha_in hab).resolve_left hb_notB
      let d := (i₁ + A.length - i₀) % A.length
      have hmod_d : (i₀ + d) % A.length = i₁ := by
        have : (i₀ + (i₁ + A.length - i₀)) % A.length = i₁ := by
          rw [show i₀ + (i₁ + A.length - i₀) = i₁ + A.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hi₁]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact this
      exact hwalk_all d v (by simpa [hmod_d] using hlab₁)
    · right
      push Not at hex
      intro z ⟨c, hc, hse⟩
      have hreal_c : Γ.map.real c = true := hA.2 c hc
      have hreal_z : Γ.map.real z = true := by
        rcases (Γ.map.toMap.sameEdge_iff hM).mp hse with rfl | rfl | rfl | rfl
        · exact hreal_c
        · rw [(Γ.map_valid.2.1 c).1]; exact hreal_c
        · rw [(Γ.map_valid.2.1 c).2]; exact hreal_c
        · rw [(Γ.map_valid.2.1 (Γ.map.t2 c)).1, (Γ.map_valid.2.1 c).2]; exact hreal_c
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 z hreal_z).1
      have huA : Γ.OnCycleVert A u := Γ.onCycleVert_of_onCycle hA.1 ⟨c, hc, hse⟩ hu
      have hu_notB : ¬ Γ.OnCycleVert B u := fun hB' => hAB u ⟨huA, hB'⟩
      have hu_notIn : ¬ Γ.InStrictInner B u := hex u huA
      by_contra hnot_sf
      exact hu_notIn ⟨⟨z, hu⟩, hu_notB, z, hu, hnot_sf⟩
  constructor
  · rcases hcycle_dichot C₁ C₂ hC₁ hC₂ hdisj with h12 | hC₁_out2
    · exact Or.inl h12
    · right
      rcases hcycle_dichot C₂ C₁ hC₂ hC₁ (fun v ⟨h2, h1⟩ => hdisj v ⟨h1, h2⟩) with h21 | hC₂_out1
      · exact h21
      · exfalso
        -- Both `C₁` is outside `C₂` AND `C₂` is outside `C₁`.
        -- Pick flag `x*` of `v*` inside `C₂` (and hence also inside `C₁`, since `v* ∉ C₁`).
        rcases hv₂ with ⟨_, _, x_star, hlab_star, hx_in2⟩
        have hx_in1 : Γ.InsideFlag C₁ x_star := fun h =>
          Γ.inStrictInner_forall hC₁.1 hv₁ hlab_star h
        -- Pick any flag `c₂ ∈ C₂`; one of `c₂, t2 c₂` is in `InsideFlag C₂`.
        obtain ⟨c₂, hc₂⟩ := List.exists_mem_of_ne_nil C₂ (List.ne_nil_of_length_pos hC₂.1.1)
        have htwo₂ := Map.cycle_two_sides hM hχ hC₂.1
        obtain ⟨g₂, hg₂_on, hg₂_in2⟩ : ∃ g₂, Γ.map.toMap.OnCycle C₂ g₂ ∧ Γ.InsideFlag C₂ g₂ := by
          rcases htwo₂.2.2 c₂ hc₂ Γ.outerFace with hc_out | ht2c_out
          · exact ⟨Γ.map.t2 c₂, ⟨c₂, hc₂, Γ.map.toMap.sameEdge_t2 c₂⟩,
              fun h => htwo₂.2.1 c₂ hc₂ (Relation.EqvGen.trans _ _ _ hc_out.symm h)⟩
          · exact ⟨c₂, ⟨c₂, hc₂, Γ.map.toMap.sameEdge_refl c₂⟩,
              fun h => htwo₂.2.1 c₂ hc₂ (Relation.EqvGen.trans _ _ _ h.symm ht2c_out)⟩
        have hsf2 : Γ.map.toMap.SameFaceSide C₂ x_star g₂ := by
          rcases htwo₂.2.2 c₂ hc₂ Γ.outerFace with hc_out | ht2c_out
          · have h1 := (htwo₂.2.2 c₂ hc₂ x_star).resolve_left
              (fun h => hx_in2 (Relation.EqvGen.trans _ _ _ hc_out h.symm))
            have h2 := (htwo₂.2.2 c₂ hc₂ g₂).resolve_left
              (fun h => hg₂_in2 (Relation.EqvGen.trans _ _ _ hc_out h.symm))
            exact Relation.EqvGen.trans _ _ _ h1 h2.symm
          · have h1 := (htwo₂.2.2 c₂ hc₂ x_star).resolve_right
              (fun h => hx_in2 (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
            have h2 := (htwo₂.2.2 c₂ hc₂ g₂).resolve_right
              (fun h => hg₂_in2 (Relation.EqvGen.trans _ _ _ ht2c_out h.symm))
            exact Relation.EqvGen.trans _ _ _ h1 h2.symm
        -- Every step in `SameFaceSide C₂ x_star g₂` stays in `InsideFlag C₂`, so it never crosses `C₁`!
        have hlift : ∀ a b, Γ.map.toMap.SameFaceSide C₂ a b → Γ.InsideFlag C₂ a →
            Γ.map.toMap.SameFaceSide C₁ a b := by
          intro a b hab
          induction hab with
          | refl _ => intro _; exact Relation.EqvGen.refl _
          | symm u v huv ih =>
            intro hv
            exact (ih (fun h => hv (Relation.EqvGen.trans _ _ _ h huv))).symm
          | trans u v w huv _ ih1 ih2 =>
            intro hu
            exact Relation.EqvGen.trans _ _ _ (ih1 hu)
              (ih2 (fun h => hu (Relation.EqvGen.trans _ _ _ h huv.symm)))
          | rel u v huv =>
            intro hu
            rcases huv with hf | ⟨rfl, _⟩
            · exact Relation.EqvGen.rel _ _ (Or.inl hf)
            · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, fun hC₁u => hu (hC₁_out2 u hC₁u)⟩)
        have hsf1 : Γ.map.toMap.SameFaceSide C₁ x_star g₂ := hlift x_star g₂ hsf2 hx_in2
        exact hx_in1 (Relation.EqvGen.trans _ _ _ (hC₂_out1 g₂ hg₂_on) hsf1.symm)
  · rintro ⟨h12, h21⟩
    obtain ⟨c₁, hc₁⟩ := List.exists_mem_of_ne_nil C₁ (List.ne_nil_of_length_pos hC₁.1.1)
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 c₁ (hC₁.2 c₁ hc₁)).1
    have hvC₁ : Γ.OnCycleVert C₁ v := ⟨c₁, hc₁, hv⟩
    have hv_in2 : Γ.InStrictInner C₂ v := h12 v hvC₁
    have hv_in1 : Γ.InStrictInner C₁ v := Γ.inStrictInner_of_inClosedInner hC₂ hC₁ h21 (Or.inr hv_in2)
    exact hv_in1.2.1 hvC₁

/-- **Sorting pairwise vertex-disjoint real cycles enclosing `v*` into a `Γ.IsConcentric` sequence**:
given `s + 1` pairwise vertex-disjoint real cycles `Craw 0, …, Craw s` all enclosing `v*`, there
exists a permutation `π : Fin (s + 1) ≃ Fin (s + 1)` such that `Craw ∘ π` is `Γ.IsConcentric s`
and `v* ∈ InStrictInner (Craw (π 0))`. -/
public theorem exists_concentric_of_disjoint_enclosing (Γ : PlaneGraph) (s : ℕ)
    (Craw : Fin (s + 1) → List (Fin Γ.map.F))
    (hreal : ∀ i, Γ.IsRealCycle (Craw i))
    (hdisj : ∀ i j, i ≠ j → ∀ v, ¬ (Γ.OnCycleVert (Craw i) v ∧ Γ.OnCycleVert (Craw j) v))
    {v_star : ℕ} (hv : ∀ i, Γ.InStrictInner (Craw i) v_star) :
    ∃ π : Fin (s + 1) → Fin (s + 1),
      Function.Bijective π ∧
      Γ.IsConcentric s (fun i => Craw (π i)) ∧
      Γ.InStrictInner (Craw (π ⟨0, by omega⟩)) v_star := by
  classical
  -- Strict nesting order `i ≺ j :↔ ∀ v, OnCycleVert (Craw i) v → InStrictInner (Craw j) v`.
  let ltC : Fin (s + 1) → Fin (s + 1) → Prop :=
    fun i j => ∀ v, Γ.OnCycleVert (Craw i) v → Γ.InStrictInner (Craw j) v
  have hirr : ∀ i, ¬ ltC i i := by
    intro i h
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil (Craw i) (List.ne_nil_of_length_pos (hreal i).1.1)
    obtain ⟨v, hv'⟩ := Option.ne_none_iff_exists'.mp (Γ.map_valid.2.2.1 c ((hreal i).2 c hc)).1
    exact (h v ⟨c, hc, hv'⟩).2.1 ⟨c, hc, hv'⟩
  have htrans : ∀ i j k, ltC i j → ltC j k → ltC i k := fun i j k hij hjk v hv' =>
    Γ.inStrictInner_of_inClosedInner (hreal j) (hreal k) hjk (Or.inr (hij v hv'))
  have htot : ∀ i j, i ≠ j → ltC i j ∨ ltC j i := fun i j hne =>
    (Γ.disjoint_cycles_enclosing_total (hreal i) (hreal j) (hdisj i j hne) (hv i) (hv j)).1
  have hasym : ∀ i j, ltC i j → ¬ ltC j i := fun i j hij hji =>
    hirr i (htrans i j i hij hji)
  -- Rank each cycle by the number of cycles strictly inside it: `rank j = #{i | ltC i j}`.
  let rank : Fin (s + 1) → ℕ :=
    fun j => ((Finset.univ : Finset (Fin (s + 1))).filter fun i => ltC i j).card
  have hrank_lt : ∀ i j, ltC i j → rank i < rank j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
        fun h => hirr i (Finset.mem_filter.mp h).2⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans k i j (Finset.mem_filter.mp hk).2 hij⟩
  have hrank_le : ∀ j, rank j < s + 1 := by
    intro j
    have hss : ((Finset.univ : Finset (Fin (s + 1))).filter fun i => ltC i j) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨j, Finset.mem_univ _, fun h => hirr j (Finset.mem_filter.mp h).2⟩
    have := Finset.card_lt_card hss
    simpa using this
  let rankFin : Fin (s + 1) → Fin (s + 1) := fun j => ⟨rank j, hrank_le j⟩
  have hrank_inj : Function.Injective rankFin := by
    intro i j heq
    by_contra hne
    have hval : rank i = rank j := Fin.mk.inj heq
    rcases htot i j hne with hij | hji
    · exact absurd hval (ne_of_lt (hrank_lt i j hij))
    · exact absurd hval (ne_of_gt (hrank_lt j i hji))
  have hrank_bij : Function.Bijective rankFin :=
    (Fintype.bijective_iff_injective_and_card rankFin).mpr ⟨hrank_inj, rfl⟩
  let e := Equiv.ofBijective rankFin hrank_bij
  let π := e.symm
  refine ⟨π, π.bijective, ?_, hv (π ⟨0, by omega⟩)⟩
  refine ⟨fun i => hreal (π i), fun i j hij => hdisj (π i) (π j) (fun h => hij (π.injective h)), ?_⟩
  intro i hi
  have hrank_i : rank (π ⟨i, by omega⟩) = i := by
    have := e.apply_symm_apply ⟨i, by omega⟩
    exact congrArg Fin.val this
  have hrank_i1 : rank (π ⟨i + 1, by omega⟩) = i + 1 := by
    have := e.apply_symm_apply ⟨i + 1, by omega⟩
    exact congrArg Fin.val this
  have hne : π ⟨i, by omega⟩ ≠ π ⟨i + 1, by omega⟩ := fun h => by
    have := π.injective h; simp at this
  rcases htot (π ⟨i, by omega⟩) (π ⟨i + 1, by omega⟩) hne with hlt | hgt
  · exact hlt
  · have := hrank_lt _ _ hgt; omega

end PlaneGraph

end MinorDecomp
