module

public import MinorDecomp.Torso.HLMRTangleGrid
import GraphMinor.Menger.SimpleGraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# `[HLMR, Lemma 28]` and Claim 5.D (`HLMRRooted`)

This file completes the formalization of **Claim 5.D** (`[HLMR, Theorem 10 and Lemma 18]`) used in
Section 5 (Lemma 5.1) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

* **`exists_clean_strip`**: in an `N × N` grid with `|β| < k` and `∂(J_sub) ⊆ β` containing one
  clean row, every clean row lies in `J_sub \ β`, and when `k * L ≤ N` there is a contiguous
  `L × N` horizontal strip inside `J_sub \ β`.
* **`rooted_grid_of_strip_paths`**: given `2 * g * g` vertex-disjoint paths from `S` to distinct
  branch sets of a `2g × N` strip (`2 ≤ g`, `2g ≤ N`), extracts a top-row `S`-rooted `grid g g`
  minor model in `G`.
* **`lemma_HLMR_28`**: given a `grid N N` minor model in `G` (`N = 8 * g^4`, `2 ≤ g`) such that
  no `< 2 * g^2`-separation `(A, C)` of `G` with `S ⊆ A` puts a full row of the grid inside `C`,
  produces a top-row `S`-rooted `grid g g` minor model in `G`.
* **`claim_5_D`**: combines `hlmr_lemma_18` (`MinorDecomp/Torso/HLMRDecomp.lean`),
  `exists_controlled_grid_of_focused_tangle` (`MinorDecomp/Torso/HLMRTangleGrid.lean`), and
  `lemma_HLMR_28` with the paper's exact parameters `a = 6144 * g^4`,
  `k = 3 * planarForcingBound (a * a) + 1`, and bag-size bound `30 * planarForcingBound (a * a) + 3`.
-/

namespace MinorDecomp

open SimpleGraph

/-! ## Section 1: Generic graph, walk, and connectivity helpers -/

/-- Grid adjacency on `Fin N × Fin N`. -/
private def GridAdj {N : ℕ} (x y : Fin N × Fin N) : Prop :=
  (x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1)) ∨
  (x.2 = y.2 ∧ (x.1.1 + 1 = y.1.1 ∨ y.1.1 + 1 = x.1.1))

private lemma grid_adj_of_gridAdj {N : ℕ} {x y : Fin N × Fin N} (h : GridAdj x y) :
    (grid N N).adj.Adj (gridVertex N x.1.1 x.2.1) (gridVertex N y.1.1 y.2.1) := by
  have hne : gridVertex N x.1.1 x.2.1 ≠ gridVertex N y.1.1 y.2.1 := by
    intro heq
    have := gridVertex_inj x.2.2 y.2.2 heq
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;> omega
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · refine ⟨hne, (gridVertex N x.1.1 x.2.1, gridVertex N x.1.1 (x.2.1 + 1)), ?_,
      Or.inl ⟨rfl, by rw [h1, h2]⟩⟩
    rw [mem_grid_edges_iff]; exact Or.inl ⟨x.1.1, x.1.2, x.2.1, by omega, rfl⟩
  · refine ⟨hne, (gridVertex N y.1.1 y.2.1, gridVertex N y.1.1 (y.2.1 + 1)), ?_,
      Or.inr ⟨rfl, by rw [← h1, h2]⟩⟩
    rw [mem_grid_edges_iff]; exact Or.inl ⟨y.1.1, y.1.2, y.2.1, by omega, rfl⟩
  · refine ⟨hne, (gridVertex N x.1.1 x.2.1, gridVertex N (x.1.1 + 1) x.2.1), ?_,
      Or.inl ⟨rfl, by rw [h1, h2]⟩⟩
    rw [mem_grid_edges_iff]; exact Or.inr ⟨x.1.1, by omega, x.2.1, x.2.2, rfl⟩
  · refine ⟨hne, (gridVertex N y.1.1 y.2.1, gridVertex N (y.1.1 + 1) y.2.1), ?_,
      Or.inr ⟨rfl, by rw [← h1, h2]⟩⟩
    rw [mem_grid_edges_iff]; exact Or.inr ⟨y.1.1, by omega, y.2.1, y.2.2, rfl⟩

/-- Trim a simple path `w : K.Walk u v` (`v ∈ B`) to its first hit of `B`. -/
private lemma walk_prefix_to_first_hit {V : Type*} {K : SimpleGraph V} {B : Set V}
    {u v : V} (w : K.Walk u v) (hw : w.IsPath) (hv : v ∈ B) :
    ∃ (v' : V) (p : K.Walk u v'), v' ∈ B ∧ p.IsPath ∧
      (∀ x ∈ p.support, x ∈ w.support) ∧
      (∀ x ∈ p.support, x ∈ B → x = v') := by
  classical
  induction w with
  | nil =>
    exact ⟨_, .nil, hv, SimpleGraph.Walk.IsPath.nil, fun _ hx => hx, fun x hx _ => by simpa using hx⟩
  | @cons a b c hab r ihr =>
    by_cases ha : a ∈ B
    · exact ⟨a, .nil, ha, SimpleGraph.Walk.IsPath.nil,
        fun x hx => by simp at hx; subst hx; simp,
        fun x hx _ => by simpa using hx⟩
    · have hr_path : r.IsPath := (SimpleGraph.Walk.cons_isPath_iff hab r).mp hw |>.1
      have ha_notr : a ∉ r.support := (SimpleGraph.Walk.cons_isPath_iff hab r).mp hw |>.2
      obtain ⟨v', p, hv'B, hp_path, hp_sub, hp_first⟩ := ihr hr_path hv
      refine ⟨v', .cons hab p, hv'B,
        (SimpleGraph.Walk.cons_isPath_iff hab p).mpr ⟨hp_path, fun h => ha_notr (hp_sub a h)⟩,
        fun x hx => ?_, fun x hx hxB => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hxp
        · simp
        · exact List.mem_cons_of_mem a (hp_sub x hxp)
      · rcases List.mem_cons.mp hx with rfl | hxp
        · exact absurd hxB ha
        · exact hp_first x hxp hxB

/-- Union of two connected Finsets in `G` joined by an edge is connected. -/
private lemma isConnectedSet_finset_union {G : Graph} {U V : Finset ℕ}
    (hU : G.IsConnectedSet (U : Set ℕ)) (hV : G.IsConnectedSet (V : Set ℕ))
    (hjoin : ∃ a ∈ U, ∃ b ∈ V, G.adj.Adj a b) :
    G.IsConnectedSet ((U ∪ V : Finset ℕ) : Set ℕ) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hjoin
  have liftU : ∀ x (hx : x ∈ U), (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Reachable
      ⟨x, Finset.mem_coe.mpr (Finset.mem_union_left V hx)⟩
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V ha)⟩ := by
    intro x hx
    obtain ⟨p⟩ := hU.preconnected ⟨x, Finset.mem_coe.mpr hx⟩ ⟨a, Finset.mem_coe.mpr ha⟩
    let emb : (G.adj.induce (U : Set ℕ)) →g (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)) :=
      ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_left V (Finset.mem_coe.mp z.2))⟩, fun h => h⟩
    exact ⟨p.map emb⟩
  have liftV : ∀ x (hx : x ∈ V), (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Reachable
      ⟨x, Finset.mem_coe.mpr (Finset.mem_union_right U hx)⟩
      ⟨b, Finset.mem_coe.mpr (Finset.mem_union_right U hb)⟩ := by
    intro x hx
    obtain ⟨p⟩ := hV.preconnected ⟨x, Finset.mem_coe.mpr hx⟩ ⟨b, Finset.mem_coe.mpr hb⟩
    let emb : (G.adj.induce (V : Set ℕ)) →g (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)) :=
      ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_right U (Finset.mem_coe.mp z.2))⟩, fun h => h⟩
    exact ⟨p.map emb⟩
  have hstep : (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Adj
      ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V ha)⟩
      ⟨b, Finset.mem_coe.mpr (Finset.mem_union_right U hb)⟩ := hab
  have hto_a : ∀ z : {x // x ∈ ((U ∪ V : Finset ℕ) : Set ℕ)},
      (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Reachable z
        ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V ha)⟩ := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxU | hxV
    · exact liftU x hxU
    · exact (liftV x hxV).trans hstep.symm.reachable
  exact {
    nonempty := ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V ha)⟩⟩
    preconnected := fun x y => (hto_a x).trans (hto_a y).symm }

/-- Union of two overlapping connected Finsets in `G` is connected. -/
private lemma isConnectedSet_finset_union_of_inter {G : Graph} {U V : Finset ℕ}
    (hU : G.IsConnectedSet (U : Set ℕ)) (hV : G.IsConnectedSet (V : Set ℕ))
    (hmeet : ∃ a, a ∈ U ∧ a ∈ V) :
    G.IsConnectedSet ((U ∪ V : Finset ℕ) : Set ℕ) := by
  obtain ⟨a, haU, haV⟩ := hmeet
  have hto_a : ∀ z : {x // x ∈ ((U ∪ V : Finset ℕ) : Set ℕ)},
      (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)).Reachable z
        ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V haU)⟩ := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxU | hxV
    · obtain ⟨p⟩ := hU.preconnected ⟨x, Finset.mem_coe.mpr hxU⟩ ⟨a, Finset.mem_coe.mpr haU⟩
      let emb : (G.adj.induce (U : Set ℕ)) →g (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)) :=
        ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_left V (Finset.mem_coe.mp z.2))⟩, fun h => h⟩
      exact ⟨p.map emb⟩
    · obtain ⟨p⟩ := hV.preconnected ⟨x, Finset.mem_coe.mpr hxV⟩ ⟨a, Finset.mem_coe.mpr haV⟩
      let emb : (G.adj.induce (V : Set ℕ)) →g (G.adj.induce ((U ∪ V : Finset ℕ) : Set ℕ)) :=
        ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (Finset.mem_union_right U (Finset.mem_coe.mp z.2))⟩, fun h => h⟩
      exact ⟨p.map emb⟩
  exact {
    nonempty := ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left V haU)⟩⟩
    preconnected := fun x y => (hto_a x).trans (hto_a y).symm }

/-- BiUnion of connected Finsets along a contiguous chain `i ∈ [lo, hi]` (`lo ≤ hi`) where
consecutive sets are joined by a `G`-edge is connected. -/
private lemma isConnectedSet_chain {G : Graph} (f : ℕ → Finset ℕ) {lo hi : ℕ} (hle : lo ≤ hi)
    (hconn : ∀ i, lo ≤ i → i ≤ hi → G.IsConnectedSet (f i : Set ℕ))
    (hstep : ∀ i, lo ≤ i → i < hi → ∃ a ∈ f i, ∃ b ∈ f (i + 1), G.adj.Adj a b) :
    G.IsConnectedSet (((Finset.Icc lo hi).biUnion f : Finset ℕ) : Set ℕ) := by
  induction hi with
  | zero =>
    have hlo : lo = 0 := by omega
    subst hlo
    have : (Finset.Icc 0 0).biUnion f = f 0 := by simp
    rw [this]; exact hconn 0 le_rfl le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have : (Finset.Icc (m + 1) (m + 1)).biUnion f = f (m + 1) := by simp
      rw [this]; exact hconn (m + 1) le_rfl le_rfl
    · have hle' : lo ≤ m := by omega
      have hsplit : (Finset.Icc lo (m + 1)).biUnion f = (Finset.Icc lo m).biUnion f ∪ f (m + 1) := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_union]
        constructor
        · rintro ⟨i, ⟨h1, h2⟩, hv⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt2
          · exact Or.inr hv
          · exact Or.inl ⟨i, ⟨h1, by omega⟩, hv⟩
        · rintro (⟨i, ⟨h1, h2⟩, hv⟩ | hv)
          · exact ⟨i, ⟨h1, by omega⟩, hv⟩
          · exact ⟨m + 1, ⟨by omega, le_rfl⟩, hv⟩
      rw [hsplit]
      obtain ⟨a, ha, b, hb, hab⟩ := hstep m hle' (by omega)
      exact isConnectedSet_finset_union
        (ih hle' (fun i h1 h2 => hconn i h1 (by omega)) (fun i h1 h2 => hstep i h1 (by omega)))
        (hconn (m + 1) (by omega) le_rfl)
        ⟨a, Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hle', le_rfl⟩, ha⟩, b, hb, hab⟩

/-- A simple path `p` in `G` has connected `p.toFinset`. -/
private lemma isConnectedSet_of_simplePath {G : Graph} {p : List ℕ} (hp : G.IsSimplePath p) :
    G.IsConnectedSet (p.toFinset : Set ℕ) := by
  have hpos : 0 < p.length := List.length_pos_of_ne_nil hp.1
  have hto0 : ∀ k (hk : k < p.length),
      (G.adj.induce (p.toFinset : Set ℕ)).Reachable
        ⟨p[0]'hpos, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hpos))⟩
        ⟨p[k]'hk, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hk))⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hst : (G.adj.induce (p.toFinset : Set ℕ)).Adj
          ⟨p[k]'(by omega), Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem (by omega)))⟩
          ⟨p[k + 1]'hk, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hk))⟩ :=
        hp.2.2.2 k hk
      exact (ih (by omega)).trans hst.reachable
  refine {
    nonempty := ⟨⟨p[0]'hpos, Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem hpos))⟩⟩
    preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_ }
  obtain ⟨ku, hku, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hu))
  obtain ⟨kv, hkv, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (Finset.mem_coe.mp hv))
  exact (hto0 ku hku).symm.trans (hto0 kv hkv)

/-- Build a `MinorModel` of `H` in `G` from a family of `Finset` branch sets, with exact equality
`M.branchSet x = (B x : Set ℕ)`. -/
private lemma exists_minorModel_of_finsets {H G : Graph} (hH : H.IsValid)
    (B : Fin H.n → Finset ℕ)
    (hB_lt : ∀ x : Fin H.n, ∀ v ∈ B x, v < G.n)
    (hB_conn : ∀ x : Fin H.n, G.IsConnectedSet (B x : Set ℕ))
    (hB_disj : ∀ x y : Fin H.n, x ≠ y → Disjoint (B x) (B y))
    (hB_edge : ∀ j : Fin H.m,
      ∃ (h1 : (H.edge j).1 < H.n) (h2 : (H.edge j).2 < H.n),
        ∃ a ∈ B ⟨(H.edge j).1, h1⟩, ∃ b ∈ B ⟨(H.edge j).2, h2⟩, G.adj.Adj a b) :
    ∃ M : MinorModel, MinorModel.IsModel H G M ∧
      ∀ x : Fin H.n, M.branchSet x.1 = (B x : Set ℕ) := by
  obtain ⟨M, hM, hMb⟩ := exists_minorModel_of_branches hH (fun x => (B x).toList)
    (fun x v hv => hB_lt x v (Finset.mem_toList.mp hv))
    (fun x => by
      have hset : {v : ℕ | v ∈ (B x).toList} = (B x : Set ℕ) := by ext v; simp
      rw [hset]; exact hB_conn x)
    (fun x y hne => Set.disjoint_left.mpr fun v hvx hvy =>
      Finset.disjoint_left.mp (hB_disj x y hne)
        (Finset.mem_toList.mp hvx) (Finset.mem_toList.mp hvy))
    (fun j => by
      obtain ⟨h1, h2, a, ha, b, hb, hab⟩ := hB_edge j
      exact ⟨h1, h2, a, Finset.mem_toList.mpr ha, b, Finset.mem_toList.mpr hb, hab⟩)
  refine ⟨M, hM, fun x => ?_⟩
  rw [hMb x]; ext v; simp

/-! ## Section 2: Clean horizontal strip in `J_sub \ β` -/

/-- In `grid N N`, if `|β| < k`, `∂(J_sub) ⊆ β`, `J_sub \ β` contains at least one full row, and
`k * L ≤ N` (`1 ≤ k`, `1 ≤ L`), then there is a contiguous strip of `L` full rows
`[r_start, r_start + L) × [0, N)` contained in `J_sub \ β`. -/
private lemma exists_clean_strip {N k L : ℕ} (_hk : 1 ≤ k) (hL : 1 ≤ L) (hN : k * L ≤ N)
    {J_sub β : Finset (Fin N × Fin N)}
    (hβ_card : β.card < k)
    (hbd : ∀ x ∈ J_sub, ∀ y : Fin N × Fin N, GridAdj x y → x ∉ β → y ∈ J_sub)
    (hrow0 : ∃ r₀ : Fin N, ∀ c : Fin N, (r₀, c) ∈ J_sub ∧ (r₀, c) ∉ β) :
    ∃ r_start : ℕ, r_start + L ≤ N ∧
      ∀ (r c : Fin N), r_start ≤ r.1 → r.1 < r_start + L → (r, c) ∈ J_sub ∧ (r, c) ∉ β := by
  classical
  obtain ⟨r₀, hr₀⟩ := hrow0
  -- Step 1: Find a clean column `c₀` (completely disjoint from `β`).
  have hcol_ex : ∃ c₀ : Fin N, ∀ r : Fin N, (r, c₀) ∉ β := by
    have hlt : (β.image Prod.snd).card < (Finset.univ : Finset (Fin N)).card := by
      have h1 : (β.image Prod.snd).card ≤ β.card := Finset.card_image_le
      have h2 : k ≤ N := le_trans (Nat.le_mul_of_pos_right k (by omega : 0 < L)) hN
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c₀, fun r hmem => hc₀ (Finset.mem_image.mpr ⟨(r, c₀), hmem, rfl⟩)⟩
  obtain ⟨c₀, hc₀⟩ := hcol_ex
  -- Step 2: Every vertex `(r, c₀)` in column `c₀` lies in `J_sub`.
  have hcol_in : ∀ r : Fin N, (r, c₀) ∈ J_sub := by
    intro r
    have hup : ∀ d (hd : r₀.1 + d < N), (⟨r₀.1 + d, hd⟩, c₀) ∈ J_sub := by
      intro d
      induction d with
      | zero => intro _; exact (hr₀ c₀).1
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        exact hbd _ hprev _ (Or.inr ⟨rfl, Or.inl rfl⟩) (hc₀ _)
    have hdn : ∀ d (hd : d ≤ r₀.1), (⟨r₀.1 - d, by omega⟩, c₀) ∈ J_sub := by
      intro d
      induction d with
      | zero => intro _; exact (hr₀ c₀).1
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        exact hbd _ hprev _ (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩) (hc₀ _)
    by_cases hle : r₀.1 ≤ r.1
    · have := hup (r.1 - r₀.1) (by omega)
      convert this using 2; ext; dsimp; omega
    · have := hdn (r₀.1 - r.1) (by omega)
      convert this using 2; ext; dsimp; omega
  -- Step 3: Every clean row `r` (`∀ c, (r, c) ∉ β`) lies completely in `J_sub \ β`.
  have hclean_row : ∀ r : Fin N, (∀ c : Fin N, (r, c) ∉ β) → ∀ c : Fin N, (r, c) ∈ J_sub := by
    intro r hrc c
    have hrt : ∀ d (hd : c₀.1 + d < N), (r, ⟨c₀.1 + d, hd⟩) ∈ J_sub := by
      intro d
      induction d with
      | zero => intro _; exact hcol_in r
      | succ d ih =>
        intro hd
        exact hbd _ (ih (by omega)) _ (Or.inl ⟨rfl, Or.inl rfl⟩) (hrc _)
    have hlt_c : ∀ d (hd : d ≤ c₀.1), (r, ⟨c₀.1 - d, by omega⟩) ∈ J_sub := by
      intro d
      induction d with
      | zero => intro _; exact hcol_in r
      | succ d ih =>
        intro hd
        exact hbd _ (ih (by omega)) _ (Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩) (hrc _)
    by_cases hle : c₀.1 ≤ c.1
    · have := hrt (c.1 - c₀.1) (by omega)
      convert this using 2; ext; dsimp; omega
    · have := hlt_c (c₀.1 - c.1) (by omega)
      convert this using 2; ext; dsimp; omega
  -- Step 4: Pigeonhole over `k` disjoint blocks `[b * L, (b + 1) * L)` (`b : Fin k`).
  let β_filt : Finset (Fin N × Fin N) := β.filter fun x => x.1.1 / L < k
  let dirtyBlock : Finset (Fin k) :=
    β_filt.attach.image fun x =>
      (⟨x.1.1.1 / L, (Finset.mem_filter.mp (show x.1 ∈ β.filter (fun y => y.1.1 / L < k) from x.2)).2⟩ : Fin k)
  have hdb_lt : dirtyBlock.card < (Finset.univ : Finset (Fin k)).card := by
    have h1 : dirtyBlock.card ≤ β_filt.card := by
      calc dirtyBlock.card ≤ β_filt.attach.card := Finset.card_image_le
        _ = β_filt.card := Finset.card_attach
    have h2 : β_filt.card ≤ β.card := Finset.card_filter_le _ _
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hdb_lt
  refine ⟨b.1 * L, ?_, fun r c h1 h2 => ?_⟩
  · have : (b.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L b.2
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · have hclean : ∀ c' : Fin N, (r, c') ∉ β := fun c' hmem => by
      have hdiv : r.1 / L = b.1 := by
        have hlo : b.1 ≤ r.1 / L := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        have hhi : r.1 / L < b.1 + 1 :=
          (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
        omega
      have hflt : (r, c') ∈ β_filt :=
        Finset.mem_filter.mpr ⟨hmem, by rw [hdiv]; exact b.2⟩
      exact hb (Finset.mem_image.mpr ⟨⟨(r, c'), hflt⟩, Finset.mem_attach _ _, Fin.ext hdiv⟩)
    exact ⟨hclean_row r hclean c, hclean c⟩

/-! ## Section 3: Routing `2 * g * g` paths into a `2g × N` strip to build a rooted `grid g g` -/

/-- Given `2 * g * g` pairwise vertex-disjoint simple paths in `G` from `S` to distinct branch sets
of a `L × N` strip (`2 ≤ g`, `2 * g ≤ L`, `2 * g ≤ N`, `r_start + L ≤ N`), avoiding the strip
except at their endpoints, extracts a `grid g g` minor model in `G` whose top row meets `S`. -/
private lemma rooted_grid_of_strip_paths {G : Graph} {S : Finset ℕ} {g L N r_start : ℕ}
    (hg : 2 ≤ g) (hL : 2 * g ≤ L) (hN : 2 * g ≤ N) (hrs : r_start + L ≤ N)
    (B : (Fin N × Fin N) → Finset ℕ)
    (hB_lt : ∀ (r c : Fin N), r_start ≤ r.1 → r.1 < r_start + L → ∀ v ∈ B (r, c), v < G.n)
    (hB_conn : ∀ (r c : Fin N), r_start ≤ r.1 → r.1 < r_start + L → G.IsConnectedSet (B (r, c) : Set ℕ))
    (hB_disj : ∀ x y : Fin N × Fin N,
      r_start ≤ x.1.1 → x.1.1 < r_start + L →
      r_start ≤ y.1.1 → y.1.1 < r_start + L → x ≠ y → Disjoint (B x) (B y))
    (hB_edge : ∀ x y : Fin N × Fin N,
      r_start ≤ x.1.1 → x.1.1 < r_start + L →
      r_start ≤ y.1.1 → y.1.1 < r_start + L → GridAdj x y →
      ∃ a ∈ B x, ∃ b ∈ B y, G.adj.Adj a b)
    (P : Fin (2 * g * g) → List ℕ)
    (ep : Fin (2 * g * g) → Fin N × Fin N)
    (hep_inj : Function.Injective ep)
    (hep_in : ∀ i, r_start ≤ (ep i).1.1 ∧ (ep i).1.1 < r_start + L)
    (hP_path : ∀ i, G.IsSimplePath (P i))
    (hP_start : ∀ i, ∃ s ∈ S, s ∈ P i)
    (hP_end : ∀ i, ∃ u ∈ B (ep i), u ∈ P i)
    (hP_disj : ∀ i j, i ≠ j → ∀ v ∈ P i, v ∉ P j)
    (hP_avoid : ∀ i, ∀ x : Fin N × Fin N, r_start ≤ x.1.1 → x.1.1 < r_start + L →
      x ≠ ep i → ∀ v ∈ P i, v ∉ B x) :
    ∃ M : MinorModel, MinorModel.IsModel (grid g g) G M ∧
      ∀ c < g, ∃ s ∈ S, s ∈ M.branchSet (gridVertex g 0 c) := by
  classical
  let k := 2 * g * g
  -- Helper: from `g` paths in distinct columns `c_0 < … < c_{g-1}` all on one side of a `g`-row
  -- untouched sub-strip `rowOf : Fin g → Fin N`, assemble the top-row `S`-rooted `grid g g`.
  have hBuildCols :
      ∀ (idx : Fin g → Fin k) (hidx_inj : Function.Injective idx)
        (hcol_mono : StrictMono fun t : Fin g => (ep (idx t)).2.1)
        (rowOf : Fin g → Fin N) (hrowOf_inj : Function.Injective rowOf)
        (hrowOf_in : ∀ r' : Fin g, r_start ≤ (rowOf r').1 ∧ (rowOf r').1 < r_start + L)
        (hrowOf_adj : ∀ (r' : Fin g) (hr : r'.1 + 1 < g),
          (rowOf r').1 + 1 = (rowOf ⟨r'.1 + 1, hr⟩).1 ∨
          (rowOf ⟨r'.1 + 1, hr⟩).1 + 1 = (rowOf r').1)
        (hdrop_disj : ∀ (t r' : Fin g) (r : Fin N),
          min (ep (idx t)).1.1 (rowOf ⟨0, by omega⟩).1 ≤ r.1 →
          r.1 ≤ max (ep (idx t)).1.1 (rowOf ⟨0, by omega⟩).1 →
          r = rowOf r' → r'.1 = 0),
        ∃ M : MinorModel, MinorModel.IsModel (grid g g) G M ∧
          ∀ c < g, ∃ s ∈ S, s ∈ M.branchSet (gridVertex g 0 c) := by
    intro idx hidx_inj hcol_mono rowOf hrowOf_inj hrowOf_in hrowOf_adj hdrop_disj
    let col : Fin g → Fin N := fun t => (ep (idx t)).2
    let hiCol : Fin g → ℕ := fun t =>
      if h : t.1 + 1 < g then (col ⟨t.1 + 1, h⟩).1 - 1 else (col t).1
    have hcol_le_hi : ∀ t : Fin g, (col t).1 ≤ hiCol t := by
      intro t; dsimp [hiCol]; split_ifs with h
      · have : (col t).1 < (col ⟨t.1 + 1, h⟩).1 := hcol_mono (show t < ⟨t.1 + 1, h⟩ by exact Nat.lt_succ_self _)
        omega
      · exact le_rfl
    have hhi_lt_N : ∀ t : Fin g, hiCol t < N := by
      intro t; dsimp [hiCol]; split_ifs with h
      · have := (col ⟨t.1 + 1, h⟩).2; omega
      · exact (col t).2
    have hhi_lt_next : ∀ (t₁ t₂ : Fin g), t₁.1 < t₂.1 → hiCol t₁ < (col t₂).1 := by
      intro t₁ t₂ hlt
      have h1 : t₁.1 + 1 < g := by omega
      have h2 : (col ⟨t₁.1 + 1, h1⟩).1 ≤ (col t₂).1 := by
        rcases eq_or_lt_of_le (show t₁.1 + 1 ≤ t₂.1 by omega) with heq | hlt2
        · have : (⟨t₁.1 + 1, h1⟩ : Fin g) = t₂ := Fin.ext heq; rw [this]
        · exact Nat.le_of_lt (hcol_mono (show (⟨t₁.1 + 1, h1⟩ : Fin g) < t₂ from hlt2))
      have h3 : (col t₁).1 < (col ⟨t₁.1 + 1, h1⟩).1 :=
        hcol_mono (show t₁ < ⟨t₁.1 + 1, h1⟩ by exact Nat.lt_succ_self _)
      simp only [hiCol, h1, ↓reduceDIte]; omega
    let r0 : Fin N := rowOf ⟨0, by omega⟩
    let horiz (r' t : Fin g) : Finset ℕ :=
      (Finset.Icc (col t).1 (hiCol t)).biUnion fun c =>
        if hc : c < N then B (rowOf r', ⟨c, hc⟩) else ∅
    let drop (t : Fin g) : Finset ℕ :=
      (Finset.Icc (min (ep (idx t)).1.1 r0.1) (max (ep (idx t)).1.1 r0.1)).biUnion fun r =>
        if hr : r < N then B (⟨r, hr⟩, col t) else ∅
    let branch (x : Fin (grid g g).n) : Finset ℕ :=
      let r' : Fin g := ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩
      let t : Fin g := ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩
      if r'.1 = 0 then horiz r' t ∪ drop t ∪ (P (idx t)).toFinset else horiz r' t
    have hdrop_in_strip : ∀ t r, min (ep (idx t)).1.1 r0.1 ≤ r → r ≤ max (ep (idx t)).1.1 r0.1 →
        r_start ≤ r ∧ r < r_start + L := by
      intro t r h1 h2
      have ha := hep_in (idx t); have hb := hrowOf_in ⟨0, by omega⟩
      omega
    -- Track which strip cells belong to `horiz r' t` and `drop t`.
    have hmem_horiz : ∀ r' t v, v ∈ horiz r' t ↔
        ∃ c : Fin N, (col t).1 ≤ c.1 ∧ c.1 ≤ hiCol t ∧ v ∈ B (rowOf r', c) := by
      intro r' t v
      simp only [horiz, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨c, ⟨h1, h2⟩, hv⟩
        split_ifs at hv with hc
        · exact ⟨⟨c, hc⟩, h1, h2, hv⟩
        · simp at hv
      · rintro ⟨c, h1, h2, hv⟩
        exact ⟨c.1, ⟨h1, h2⟩, by simp [c.2, hv]⟩
    have hmem_drop : ∀ t v, v ∈ drop t ↔
        ∃ r : Fin N, min (ep (idx t)).1.1 r0.1 ≤ r.1 ∧ r.1 ≤ max (ep (idx t)).1.1 r0.1 ∧
          v ∈ B (r, col t) := by
      intro t v
      simp only [drop, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨r, ⟨h1, h2⟩, hv⟩
        split_ifs at hv with hr
        · exact ⟨⟨r, hr⟩, h1, h2, hv⟩
        · simp at hv
      · rintro ⟨r, h1, h2, hv⟩
        exact ⟨r.1, ⟨h1, h2⟩, by simp [r.2, hv]⟩
    have hhoriz_conn : ∀ r' t, G.IsConnectedSet (horiz r' t : Set ℕ) := fun r' t => by
      have hI := isConnectedSet_chain (G := G)
        (fun c => if hc : c < N then B (rowOf r', ⟨c, hc⟩) else ∅) (hcol_le_hi t)
        (fun c h1 h2 => by
          have hc : c < N := lt_of_le_of_lt h2 (hhi_lt_N t)
          simp only [hc, ↓reduceDIte]
          exact hB_conn (rowOf r') ⟨c, hc⟩ (hrowOf_in r').1 (hrowOf_in r').2)
        (fun c h1 h2 => by
          have hc : c < N := lt_of_le_of_lt (Nat.le_of_lt h2) (hhi_lt_N t)
          have hc1 : c + 1 < N := lt_of_le_of_lt h2 (hhi_lt_N t)
          simp only [hc, hc1, ↓reduceDIte]
          exact hB_edge (rowOf r', ⟨c, hc⟩) (rowOf r', ⟨c + 1, hc1⟩)
            (hrowOf_in r').1 (hrowOf_in r').2 (hrowOf_in r').1 (hrowOf_in r').2
            (Or.inl ⟨rfl, Or.inl rfl⟩))
      exact hI
    have hdrop_conn : ∀ t, G.IsConnectedSet (drop t : Set ℕ) := fun t => by
      have hI := isConnectedSet_chain (G := G)
        (fun r => if hr : r < N then B (⟨r, hr⟩, col t) else ∅) (min_le_max)
        (fun r h1 h2 => by
          have hin := hdrop_in_strip t r h1 h2
          have hr : r < N := by omega
          simp only [hr, ↓reduceDIte]
          exact hB_conn ⟨r, hr⟩ (col t) hin.1 hin.2)
        (fun r h1 h2 => by
          have hin1 := hdrop_in_strip t r h1 (Nat.le_of_lt h2)
          have hin2 := hdrop_in_strip t (r + 1) (by omega) h2
          have hr1 : r < N := by omega
          have hr2 : r + 1 < N := by omega
          simp only [hr1, hr2, ↓reduceDIte]
          exact hB_edge (⟨r, hr1⟩, col t) (⟨r + 1, hr2⟩, col t)
            hin1.1 hin1.2 hin2.1 hin2.2 (Or.inr ⟨rfl, Or.inl rfl⟩))
      exact hI
    have hbranch_gv : ∀ (r' t : Fin g),
        branch ⟨gridVertex g r'.1 t.1, gridVertex_lt r'.2 t.2⟩ =
          if r'.1 = 0 then horiz r' t ∪ drop t ∪ (P (idx t)).toFinset else horiz r' t := by
      intro r' t
      have hdiv : gridVertex g r'.1 t.1 / g = r'.1 := by
        dsimp [gridVertex]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.2]; omega
      have hmod : gridVertex g r'.1 t.1 % g = t.1 := by
        dsimp [gridVertex]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      dsimp only [branch]
      have h2 : (⟨gridVertex g r'.1 t.1 % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = t :=
        Fin.ext hmod
      simp only [hdiv, h2]
    obtain ⟨M, hM, hMb⟩ := exists_minorModel_of_finsets (grid_isValid g g) branch
      -- (1) Vertex bounds `< G.n`
      (fun x v hv => by
        dsimp only [branch] at hv
        split_ifs at hv with hr0
        · rcases Finset.mem_union.mp hv with hv' | hvP
          · rcases Finset.mem_union.mp hv' with hvH | hvD
            · obtain ⟨c, _, _, hvB⟩ := (hmem_horiz _ _ v).mp hvH
              exact hB_lt _ c (hrowOf_in _).1 (hrowOf_in _).2 v hvB
            · obtain ⟨r, h1, h2, hvB⟩ := (hmem_drop _ v).mp hvD
              have hin := hdrop_in_strip _ r.1 h1 h2
              exact hB_lt r _ hin.1 hin.2 v hvB
          · exact (hP_path _).2.2.1 v (List.mem_toFinset.mp hvP)
        · obtain ⟨c, _, _, hvB⟩ := (hmem_horiz _ _ v).mp hv
          exact hB_lt _ c (hrowOf_in _).1 (hrowOf_in _).2 v hvB)
      -- (2) Connectivity
      (fun x => by
        dsimp only [branch]
        split_ifs with hr0
        · have hr0_eq : (⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext hr0
          have hmeet_hd : ∃ a, a ∈ horiz ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩ ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩ ∧
              a ∈ drop ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩ := by
            obtain ⟨⟨a, ha⟩⟩ := (hB_conn r0 (col ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩)
              (hrowOf_in ⟨0, by omega⟩).1 (hrowOf_in ⟨0, by omega⟩).2).nonempty
            have ha' : a ∈ B (r0, col ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩) := Finset.mem_coe.mp ha
            refine ⟨a, (hmem_horiz _ _ a).mpr ⟨col _, le_rfl, hcol_le_hi _, by rwa [hr0_eq]⟩,
              (hmem_drop _ a).mpr ⟨r0, min_le_right _ _, le_max_right _ _, ha'⟩⟩
          have hhd := isConnectedSet_finset_union_of_inter (hhoriz_conn _ _) (hdrop_conn _) hmeet_hd
          let rx0 : Fin g := ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩
          let tx0 : Fin g := ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩
          obtain ⟨u, huB, huP⟩ := hP_end (idx tx0)
          have hu_in : u ∈ horiz rx0 tx0 ∪ drop tx0 := Finset.mem_union_right _
            ((hmem_drop tx0 u).mpr ⟨(ep (idx tx0)).1, min_le_left _ _, le_max_left _ _, huB⟩)
          exact isConnectedSet_finset_union_of_inter hhd (isConnectedSet_of_simplePath (hP_path (idx tx0)))
            ⟨u, hu_in, List.mem_toFinset.mpr huP⟩
        · exact hhoriz_conn _ _)
      -- (3) Pairwise disjointness
      (fun x y hne => by
        let rx : Fin g := ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩
        let tx : Fin g := ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩
        let ry : Fin g := ⟨y.1 / g, Nat.div_lt_of_lt_mul y.2⟩
        let ty : Fin g := ⟨y.1 % g, Nat.mod_lt y.1 (by omega)⟩
        have hpair_ne : rx ≠ ry ∨ tx ≠ ty := by
          by_contra h; push Not at h
          apply hne; apply Fin.ext
          have h1 : x.1 / g = y.1 / g := congrArg Fin.val h.1
          have h2 : x.1 % g = y.1 % g := congrArg Fin.val h.2
          have hx := Nat.div_add_mod x.1 g
          have hy := Nat.div_add_mod y.1 g
          rw [← hx, ← hy, h1, h2]
        -- Any vertex `v ∈ branch z` either belongs to a strip cell `B (r, c)` or lies on `P (idx tz)`!
        have hclass : ∀ (rz tz : Fin g) (v : ℕ),
            v ∈ (if rz.1 = 0 then horiz rz tz ∪ drop tz ∪ (P (idx tz)).toFinset else horiz rz tz) →
            (∃ c : Fin N, (col tz).1 ≤ c.1 ∧ c.1 ≤ hiCol tz ∧ v ∈ B (rowOf rz, c)) ∨
            (rz.1 = 0 ∧ ∃ r : Fin N, min (ep (idx tz)).1.1 r0.1 ≤ r.1 ∧ r.1 ≤ max (ep (idx tz)).1.1 r0.1 ∧
              v ∈ B (r, col tz)) ∨
            (rz.1 = 0 ∧ v ∈ P (idx tz)) := by
          intro rz tz v hv
          split_ifs at hv with hrz
          · rcases Finset.mem_union.mp hv with hv' | hvP
            · rcases Finset.mem_union.mp hv' with hvH | hvD
              · exact Or.inl ((hmem_horiz rz tz v).mp hvH)
              · exact Or.inr (Or.inl ⟨hrz, (hmem_drop tz v).mp hvD⟩)
            · exact Or.inr (Or.inr ⟨hrz, List.mem_toFinset.mp hvP⟩)
          · exact Or.inl ((hmem_horiz rz tz v).mp hv)
        refine Finset.disjoint_left.mpr fun v hvx hvy => ?_
        have hdisj_cell : ∀ {a b : Fin N × Fin N},
            r_start ≤ a.1.1 → a.1.1 < r_start + L →
            r_start ≤ b.1.1 → b.1.1 < r_start + L →
            v ∈ B a → v ∈ B b → a = b := fun {a b} ha1 ha2 hb1 hb2 hva hvb => by
          by_contra hab
          exact Finset.disjoint_left.mp (hB_disj a b ha1 ha2 hb1 hb2 hab) hva hvb
        have hcol_disj : ∀ {t₁ t₂ : Fin g} {c : Fin N},
            (col t₁).1 ≤ c.1 → c.1 ≤ hiCol t₁ → (col t₂).1 ≤ c.1 → c.1 ≤ hiCol t₂ → t₁ = t₂ := by
          intro t₁ t₂ c h1 h2 h3 h4
          rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
          · have := hhi_lt_next t₁ t₂ hlt; omega
          · exact Fin.ext heq
          · have := hhi_lt_next t₂ t₁ hgt; omega
        rcases hclass rx tx v hvx with ⟨cx, hcx1, hcx2, hvBx⟩ | ⟨hrx0, r1, hr1a, hr1b, hvBx⟩ | ⟨hrx0, hvPx⟩ <;>
          rcases hclass ry ty v hvy with ⟨cy, hcy1, hcy2, hvBy⟩ | ⟨hry0, r2, hr2a, hr2b, hvBy⟩ | ⟨hry0, hvPy⟩
        · have heq := hdisj_cell (hrowOf_in rx).1 (hrowOf_in rx).2 (hrowOf_in ry).1 (hrowOf_in ry).2 hvBx hvBy
          have hr_eq : rx = ry := hrowOf_inj (congrArg Prod.fst heq)
          have hc_eq : cx = cy := congrArg Prod.snd heq
          have ht_eq : tx = ty := hcol_disj hcx1 hcx2 (hc_eq ▸ hcy1) (hc_eq ▸ hcy2)
          exact hpair_ne.elim (· hr_eq) (· ht_eq)
        · have hin2 := hdrop_in_strip ty r2.1 hr2a hr2b
          have heq := hdisj_cell (hrowOf_in rx).1 (hrowOf_in rx).2 hin2.1 hin2.2 hvBx hvBy
          have hrx_eq0 : rx.1 = 0 := hdrop_disj ty rx r2 hr2a hr2b (congrArg Prod.fst heq).symm
          have hrx_ry : rx = ry := Fin.ext (hrx_eq0.trans hry0.symm)
          have hcx_eq : cx = col ty := congrArg Prod.snd heq
          have ht_eq : tx = ty := hcol_disj hcx1 hcx2 (by rw [hcx_eq]) (by rw [hcx_eq]; exact hcol_le_hi ty)
          exact hpair_ne.elim (· hrx_ry) (· ht_eq)
        · have hcell_eq : (rowOf rx, cx) = ep (idx ty) := by
            by_contra hne_c
            exact hP_avoid (idx ty) (rowOf rx, cx) (hrowOf_in rx).1 (hrowOf_in rx).2 hne_c v hvPy hvBx
          have hrx_eq0 : rx.1 = 0 := hdrop_disj ty rx (ep (idx ty)).1 (min_le_left _ _) (le_max_left _ _)
            (congrArg Prod.fst hcell_eq).symm
          have hrx_ry : rx = ry := Fin.ext (hrx_eq0.trans hry0.symm)
          have hcx_eq : cx = col ty := congrArg Prod.snd hcell_eq
          have ht_eq : tx = ty := hcol_disj hcx1 hcx2 (by rw [hcx_eq]) (by rw [hcx_eq]; exact hcol_le_hi ty)
          exact hpair_ne.elim (· hrx_ry) (· ht_eq)
        · have hin1 := hdrop_in_strip tx r1.1 hr1a hr1b
          have heq := hdisj_cell hin1.1 hin1.2 (hrowOf_in ry).1 (hrowOf_in ry).2 hvBx hvBy
          have hry_eq0 : ry.1 = 0 := hdrop_disj tx ry r1 hr1a hr1b (congrArg Prod.fst heq)
          have hrx_ry : rx = ry := Fin.ext (hrx0.trans hry_eq0.symm)
          have hcy_eq : cy = col tx := (congrArg Prod.snd heq).symm
          have ht_eq : tx = ty := hcol_disj (by rw [hcy_eq]) (by rw [hcy_eq]; exact hcol_le_hi tx) hcy1 hcy2
          exact hpair_ne.elim (· hrx_ry) (· ht_eq)
        · have hin1 := hdrop_in_strip tx r1.1 hr1a hr1b
          have hin2 := hdrop_in_strip ty r2.1 hr2a hr2b
          have heq := hdisj_cell hin1.1 hin1.2 hin2.1 hin2.2 hvBx hvBy
          have ht_eq : tx = ty := hcol_mono.injective (by
            have h := congrArg (fun p : Fin N × Fin N => p.2.1) heq
            exact h)
          exact hpair_ne.elim (· (Fin.ext (hrx0.trans hry0.symm))) (· ht_eq)
        · have hin1 := hdrop_in_strip tx r1.1 hr1a hr1b
          have hcell_eq : (r1, col tx) = ep (idx ty) := by
            by_contra hne_c
            exact hP_avoid (idx ty) (r1, col tx) hin1.1 hin1.2 hne_c v hvPy hvBx
          have ht_eq : tx = ty := hcol_mono.injective (by
            have h := congrArg (fun p : Fin N × Fin N => p.2.1) hcell_eq
            exact h)
          exact hpair_ne.elim (· (Fin.ext (hrx0.trans hry0.symm))) (· ht_eq)
        · have hcell_eq : (rowOf ry, cy) = ep (idx tx) := by
            by_contra hne_c
            exact hP_avoid (idx tx) (rowOf ry, cy) (hrowOf_in ry).1 (hrowOf_in ry).2 hne_c v hvPx hvBy
          have hry_eq0 : ry.1 = 0 := hdrop_disj tx ry (ep (idx tx)).1 (min_le_left _ _) (le_max_left _ _)
            (congrArg Prod.fst hcell_eq).symm
          have hrx_ry : rx = ry := Fin.ext (hrx0.trans hry_eq0.symm)
          have hcy_eq : cy = col tx := congrArg Prod.snd hcell_eq
          have ht_eq : tx = ty := hcol_disj (by rw [hcy_eq]) (by rw [hcy_eq]; exact hcol_le_hi tx) hcy1 hcy2
          exact hpair_ne.elim (· hrx_ry) (· ht_eq)
        · have hin2 := hdrop_in_strip ty r2.1 hr2a hr2b
          have hcell_eq : (r2, col ty) = ep (idx tx) := by
            by_contra hne_c
            exact hP_avoid (idx tx) (r2, col ty) hin2.1 hin2.2 hne_c v hvPx hvBy
          have ht_eq : tx = ty := hcol_mono.injective
            (show (ep (idx tx)).2.1 = (ep (idx ty)).2.1 from (congrArg (fun p : Fin N × Fin N => p.2.1) hcell_eq).symm)
          exact hpair_ne.elim (· (Fin.ext (hrx0.trans hry0.symm))) (· ht_eq)
        · have hrx_ry : rx = ry := Fin.ext (hrx0.trans hry0.symm)
          have ht_eq : tx = ty := by
            by_contra hne_t
            exact hP_disj (idx tx) (idx ty) (fun h => hne_t (hidx_inj h)) v hvPx hvPy
          exact hpair_ne.elim (· hrx_ry) (· ht_eq))
      -- (4) Edges of `grid g g`
      (fun j => by
        have he := mem_grid_edges_iff.mp (List.getElem_mem j.2)
        have hhoriz_in_branch : ∀ (r' t : Fin g) v, v ∈ horiz r' t →
            v ∈ branch ⟨gridVertex g r'.1 t.1, gridVertex_lt r'.2 t.2⟩ := by
          intro r' t v hv
          rw [hbranch_gv r' t]; split_ifs
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
          · exact hv
        rcases he with ⟨r', hr', t, ht, heq⟩ | ⟨r', hr', t, ht, heq⟩
        · have h1 : ((grid g g).edge j).1 = gridVertex g r' t := congrArg Prod.fst heq
          have h2 : ((grid g g).edge j).2 = gridVertex g r' (t + 1) := congrArg Prod.snd heq
          let rf : Fin g := ⟨r', hr'⟩
          let tf : Fin g := ⟨t, by omega⟩
          let tf1 : Fin g := ⟨t + 1, ht⟩
          have hhi_eq : hiCol tf + 1 = (col tf1).1 := by
            have hlt : (col tf).1 < (col tf1).1 := hcol_mono (show tf < tf1 by exact Nat.lt_succ_self _)
            dsimp only [hiCol, tf, tf1] at hlt ⊢
            split_ifs; omega
          obtain ⟨a, ha, b, hb, hab⟩ := hB_edge (rowOf rf, ⟨hiCol tf, hhi_lt_N tf⟩) (rowOf rf, col tf1)
            (hrowOf_in rf).1 (hrowOf_in rf).2 (hrowOf_in rf).1 (hrowOf_in rf).2
            (Or.inl ⟨rfl, Or.inl hhi_eq⟩)
          refine ⟨by rw [h1]; exact gridVertex_lt hr' (by omega),
            by rw [h2]; exact gridVertex_lt hr' ht, a, ?_, b, ?_, hab⟩
          · convert hhoriz_in_branch rf tf a ((hmem_horiz rf tf a).mpr
              ⟨⟨hiCol tf, hhi_lt_N tf⟩, hcol_le_hi tf, le_rfl, ha⟩) using 2; exact Fin.ext h1
          · convert hhoriz_in_branch rf tf1 b ((hmem_horiz rf tf1 b).mpr
              ⟨col tf1, le_rfl, hcol_le_hi tf1, hb⟩) using 2; exact Fin.ext h2
        · have h1 : ((grid g g).edge j).1 = gridVertex g r' t := congrArg Prod.fst heq
          have h2 : ((grid g g).edge j).2 = gridVertex g (r' + 1) t := congrArg Prod.snd heq
          let rf : Fin g := ⟨r', by omega⟩
          let rf1 : Fin g := ⟨r' + 1, hr'⟩
          let tf : Fin g := ⟨t, ht⟩
          obtain ⟨a, ha, b, hb, hab⟩ := hB_edge (rowOf rf, col tf) (rowOf rf1, col tf)
            (hrowOf_in rf).1 (hrowOf_in rf).2 (hrowOf_in rf1).1 (hrowOf_in rf1).2
            (Or.inr ⟨rfl, hrowOf_adj rf hr'⟩)
          refine ⟨by rw [h1]; exact gridVertex_lt (by omega) ht,
            by rw [h2]; exact gridVertex_lt hr' ht, a, ?_, b, ?_, hab⟩
          · convert hhoriz_in_branch rf tf a ((hmem_horiz rf tf a).mpr
              ⟨col tf, le_rfl, hcol_le_hi tf, ha⟩) using 2; exact Fin.ext h1
          · convert hhoriz_in_branch rf1 tf b ((hmem_horiz rf1 tf b).mpr
              ⟨col tf, le_rfl, hcol_le_hi tf, hb⟩) using 2; exact Fin.ext h2)
    refine ⟨M, hM, fun c hc => ?_⟩
    obtain ⟨s, hsS, hsP⟩ := hP_start (idx ⟨c, hc⟩)
    refine ⟨s, hsS, ?_⟩
    rw [hMb ⟨gridVertex g 0 c, gridVertex_lt (by omega) hc⟩, hbranch_gv ⟨0, by omega⟩ ⟨c, hc⟩]
    simp only [↓reduceIte, Finset.mem_coe, Finset.mem_union, List.mem_toFinset]
    exact Or.inr hsP
  -- Case split on the number of distinct columns hit by `ep`.
  let hitCols : Finset (Fin N) := Finset.univ.image fun i : Fin k => (ep i).2
  by_cases h2g : 2 * g ≤ hitCols.card
  · -- Subcase A: ≥ `2 * g` paths hit distinct columns!
    obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq h2g
    have hpick : ∀ c ∈ C, ∃ i : Fin k, (ep i).2 = c := fun c hc => by
      rcases Finset.mem_image.mp (hCsub hc) with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    let iOf : (c : Fin N) → c ∈ C → Fin k := fun c hc => (hpick c hc).choose
    have hiOf_col : ∀ c (hc : c ∈ C), (ep (iOf c hc)).2 = c := fun c hc => (hpick c hc).choose_spec
    let Ctop := C.filter fun c => ∃ hc : c ∈ C, (ep (iOf c hc)).1.1 < r_start + g
    let Cbot := C.filter fun c => ∃ hc : c ∈ C, r_start + g ≤ (ep (iOf c hc)).1.1
    have hCsum : C.card ≤ Ctop.card + Cbot.card := by
      have hsub : C ⊆ Ctop ∪ Cbot := fun c hc => by
        by_cases hlt : (ep (iOf c hc)).1.1 < r_start + g
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hc, hc, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hc, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    by_cases htop : g ≤ Ctop.card
    · obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq htop
      let emb : Fin g ↪o Fin N := D.orderEmbOfFin hDcard
      have hD_in_C : ∀ t : Fin g, emb t ∈ C := fun t =>
        (Finset.mem_filter.mp (hDsub (D.orderEmbOfFin_mem hDcard t))).1
      let idx : Fin g → Fin k := fun t => iOf (emb t) (hD_in_C t)
      have hcol_eq : ∀ t : Fin g, (ep (idx t)).2 = emb t := fun t => hiOf_col (emb t) (hD_in_C t)
      have htop_lt : ∀ t : Fin g, (ep (idx t)).1.1 < r_start + g := fun t => by
        obtain ⟨_, hlt⟩ := (Finset.mem_filter.mp (hDsub (D.orderEmbOfFin_mem hDcard t))).2
        exact hlt
      let rowOf : Fin g → Fin N := fun r' => ⟨r_start + g + r'.1, by omega⟩
      exact hBuildCols idx
        (fun t₁ t₂ h => emb.injective (by rw [← hcol_eq t₁, ← hcol_eq t₂, h]))
        (fun t₁ t₂ h => by
          change (ep (idx t₁)).2.1 < (ep (idx t₂)).2.1
          rw [hcol_eq t₁, hcol_eq t₂]; exact emb.strictMono h)
        rowOf (fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [rowOf] at this; omega))
        (fun r' => by dsimp [rowOf]; omega)
        (fun r' hr => Or.inl (by dsimp [rowOf]; omega))
        (fun t r' r _ hmax heq => by
          have := congrArg Fin.val heq; dsimp [rowOf] at this hmax
          have := htop_lt t; omega)
    · have hbot : g ≤ Cbot.card := by omega
      obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hbot
      let emb : Fin g ↪o Fin N := D.orderEmbOfFin hDcard
      have hD_in_C : ∀ t : Fin g, emb t ∈ C := fun t =>
        (Finset.mem_filter.mp (hDsub (D.orderEmbOfFin_mem hDcard t))).1
      let idx : Fin g → Fin k := fun t => iOf (emb t) (hD_in_C t)
      have hcol_eq : ∀ t : Fin g, (ep (idx t)).2 = emb t := fun t => hiOf_col (emb t) (hD_in_C t)
      have hbot_ge : ∀ t : Fin g, r_start + g ≤ (ep (idx t)).1.1 := fun t => by
        obtain ⟨_, hge⟩ := (Finset.mem_filter.mp (hDsub (D.orderEmbOfFin_mem hDcard t))).2
        exact hge
      let rowOf : Fin g → Fin N := fun r' => ⟨r_start + g - 1 - r'.1, by omega⟩
      exact hBuildCols idx
        (fun t₁ t₂ h => emb.injective (by rw [← hcol_eq t₁, ← hcol_eq t₂, h]))
        (fun t₁ t₂ h => by
          change (ep (idx t₁)).2.1 < (ep (idx t₂)).2.1
          rw [hcol_eq t₁, hcol_eq t₂]; exact emb.strictMono h)
        rowOf (fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp [rowOf] at this; omega))
        (fun r' => by dsimp [rowOf]; omega)
        (fun r' hr => Or.inr (by dsimp [rowOf]; omega))
        (fun t r' r hmin _ heq => by
          have := congrArg Fin.val heq; dsimp [rowOf] at this hmin
          have := hbot_ge t; omega)
  · -- Subcase B: `< 2 * g` distinct columns, so some single column `c*` has `≥ g` endpoints!
    have hex_col : ∃ cstar : Fin N, g ≤ (Finset.univ.filter fun i : Fin k => (ep i).2 = cstar).card := by
      by_contra hno; push Not at hno
      have hsum : (Finset.univ : Finset (Fin k)).card ≤
          ∑ c ∈ hitCols, (Finset.univ.filter fun i : Fin k => (ep i).2 = c).card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card fun i _ =>
            Finset.mem_biUnion.mpr ⟨(ep i).2, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_left.mpr fun i h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hbd : ∑ c ∈ hitCols, (Finset.univ.filter fun i : Fin k => (ep i).2 = c).card ≤
          hitCols.card * (g - 1) := by
        calc ∑ c ∈ hitCols, (Finset.univ.filter fun i : Fin k => (ep i).2 = c).card
            ≤ ∑ _c ∈ hitCols, (g - 1) := Finset.sum_le_sum fun c _ => by have := hno c; omega
          _ = hitCols.card * (g - 1) := by simp
      have hcard_k : (Finset.univ : Finset (Fin k)).card = 2 * g * g := by simp [k]
      have hlt1 : hitCols.card ≤ 2 * g - 1 := by omega
      have hmul : hitCols.card * (g - 1) ≤ (2 * g - 1) * (g - 1) := Nat.mul_le_mul_right _ hlt1
      have hstrict : (2 * g - 1) * (g - 1) < 2 * g * g := by
        zify [show 1 ≤ 2 * g by omega, show 1 ≤ g by omega]; nlinarith
      omega
    obtain ⟨cstar, hcstar_ge⟩ := hex_col
    let Icol := Finset.univ.filter fun i : Fin k => (ep i).2 = cstar
    let Rset : Finset (Fin N) := Icol.image fun i => (ep i).1
    have hRcard : g ≤ Rset.card := by
      have hinj : Set.InjOn (fun i : Fin k => (ep i).1) (Icol : Set (Fin k)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have hc1 := (Finset.mem_filter.mp hi₁).2
        have hc2 := (Finset.mem_filter.mp hi₂).2
        exact hep_inj (Prod.ext heq (hc1.trans hc2.symm))
      rw [Finset.card_image_of_injOn hinj]; exact hcstar_ge
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hRcard
    let emb : Fin g ↪o Fin N := D.orderEmbOfFin hDcard
    have hpick : ∀ t : Fin g, ∃ i : Fin k, ep i = (emb t, cstar) := fun t => by
      rcases Finset.mem_image.mp (hDsub (D.orderEmbOfFin_mem hDcard t)) with ⟨i, hi, hr⟩
      exact ⟨i, Prod.ext hr (Finset.mem_filter.mp hi).2⟩
    choose idx hidx_ep using hpick
    have hidx_inj : Function.Injective idx := fun t₁ t₂ h =>
      emb.injective (congrArg Prod.fst ((hidx_ep t₁).symm.trans (h ▸ hidx_ep t₂)))
    -- Pick `g` adjacent columns `colOf : Fin g → Fin N` strictly to the right or left of `cstar`.
    have hcolOf_ex : ∃ colOf : Fin g → Fin N,
        Function.Injective colOf ∧
        (∀ r' : Fin g, colOf r' ≠ cstar) ∧
        (cstar.1 + 1 = (colOf ⟨0, by omega⟩).1 ∨ (colOf ⟨0, by omega⟩).1 + 1 = cstar.1) ∧
        (∀ (r' : Fin g) (hr : r'.1 + 1 < g),
          (colOf r').1 + 1 = (colOf ⟨r'.1 + 1, hr⟩).1 ∨
          (colOf ⟨r'.1 + 1, hr⟩).1 + 1 = (colOf r').1) := by
      by_cases hright : cstar.1 + g < N
      · refine ⟨fun r' => ⟨cstar.1 + 1 + r'.1, by omega⟩,
          fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
          fun r' h => by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inl rfl, fun r' hr => Or.inl (by dsimp; omega)⟩
      · have hleft : g ≤ cstar.1 := by omega
        refine ⟨fun r' => ⟨cstar.1 - 1 - r'.1, by omega⟩,
          fun r₁ r₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
          fun r' h => by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inr (by dsimp; omega), fun r' hr => Or.inr (by dsimp; omega)⟩
    obtain ⟨colOf, hcolOf_inj, hcolOf_ne, hcolOf_0, hcolOf_adj⟩ := hcolOf_ex
    let hiRow : Fin g → ℕ := fun t =>
      if h : t.1 + 1 < g then (emb ⟨t.1 + 1, h⟩).1 - 1 else (emb t).1
    have hrow_in_strip : ∀ t : Fin g, r_start ≤ (emb t).1 ∧ (emb t).1 < r_start + L := fun t => by
      have := hep_in (idx t); rw [hidx_ep t] at this; exact this
    have hrow_le_hi : ∀ t : Fin g, (emb t).1 ≤ hiRow t := fun t => by
      dsimp [hiRow]; split_ifs with h
      · have : (emb t).1 < (emb ⟨t.1 + 1, h⟩).1 := emb.strictMono (show t < ⟨t.1 + 1, h⟩ by exact Nat.lt_succ_self _)
        omega
      · exact le_rfl
    have hhi_in_strip : ∀ t : Fin g, hiRow t < r_start + L := fun t => by
      dsimp [hiRow]; split_ifs with h
      · have := (hrow_in_strip ⟨t.1 + 1, h⟩).2; omega
      · exact (hrow_in_strip t).2
    have hhi_lt_next : ∀ (t₁ t₂ : Fin g), t₁.1 < t₂.1 → hiRow t₁ < (emb t₂).1 := by
      intro t₁ t₂ hlt
      have h1 : t₁.1 + 1 < g := by omega
      have h2 : (emb ⟨t₁.1 + 1, h1⟩).1 ≤ (emb t₂).1 := by
        rcases eq_or_lt_of_le (show t₁.1 + 1 ≤ t₂.1 by omega) with heq | hlt2
        · have : (⟨t₁.1 + 1, h1⟩ : Fin g) = t₂ := Fin.ext heq; rw [this]
        · exact Nat.le_of_lt (emb.strictMono (show (⟨t₁.1 + 1, h1⟩ : Fin g) < t₂ from hlt2))
      have h3 : (emb t₁).1 < (emb ⟨t₁.1 + 1, h1⟩).1 :=
        emb.strictMono (show t₁ < ⟨t₁.1 + 1, h1⟩ by exact Nat.lt_succ_self _)
      simp only [hiRow, h1, ↓reduceDIte]; omega
    let vert (r' t : Fin g) : Finset ℕ :=
      (Finset.Icc (emb t).1 (hiRow t)).biUnion fun r =>
        if hr : r < N then B (⟨r, hr⟩, colOf r') else ∅
    let branch (x : Fin (grid g g).n) : Finset ℕ :=
      let r' : Fin g := ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩
      let t : Fin g := ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩
      if r'.1 = 0 then vert r' t ∪ B (emb t, cstar) ∪ (P (idx t)).toFinset else vert r' t
    have hmem_vert : ∀ r' t v, v ∈ vert r' t ↔
        ∃ r : Fin N, (emb t).1 ≤ r.1 ∧ r.1 ≤ hiRow t ∧ v ∈ B (r, colOf r') := by
      intro r' t v
      simp only [vert, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨r, ⟨h1, h2⟩, hv⟩
        split_ifs at hv with hr
        · exact ⟨⟨r, hr⟩, h1, h2, hv⟩
        · simp at hv
      · rintro ⟨r, h1, h2, hv⟩
        exact ⟨r.1, ⟨h1, h2⟩, by simp [r.2, hv]⟩
    have hvert_conn : ∀ r' t, G.IsConnectedSet (vert r' t : Set ℕ) := fun r' t =>
      isConnectedSet_chain (G := G)
        (fun r => if hr : r < N then B (⟨r, hr⟩, colOf r') else ∅) (hrow_le_hi t)
        (fun r h1 h2 => by
          have hlo := (hrow_in_strip t).1
          have hhi := hhi_in_strip t
          have hr : r < N := by omega
          simp only [hr, ↓reduceDIte]
          exact hB_conn ⟨r, hr⟩ (colOf r') (by dsimp; omega) (by dsimp; omega))
        (fun r h1 h2 => by
          have hlo := (hrow_in_strip t).1
          have hhi := hhi_in_strip t
          have hr1 : r < N := by omega
          have hr2 : r + 1 < N := by omega
          simp only [hr1, hr2, ↓reduceDIte]
          exact hB_edge (⟨r, hr1⟩, colOf r') (⟨r + 1, hr2⟩, colOf r')
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
            (Or.inr ⟨rfl, Or.inl rfl⟩))
    have hbranch_gv : ∀ (r' t : Fin g),
        branch ⟨gridVertex g r'.1 t.1, gridVertex_lt r'.2 t.2⟩ =
          if r'.1 = 0 then vert r' t ∪ B (emb t, cstar) ∪ (P (idx t)).toFinset else vert r' t := by
      intro r' t
      have hdiv : gridVertex g r'.1 t.1 / g = r'.1 := by
        dsimp [gridVertex]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt t.2]; omega
      have hmod : gridVertex g r'.1 t.1 % g = t.1 := by
        dsimp [gridVertex]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.2]
      dsimp only [branch]
      have h2 : (⟨gridVertex g r'.1 t.1 % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = t :=
        Fin.ext hmod
      simp only [hdiv, h2]
    obtain ⟨M, hM, hMb⟩ := exists_minorModel_of_finsets (grid_isValid g g) branch
      (fun x v hv => by
        let tf : Fin g := ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩
        dsimp only [branch] at hv
        split_ifs at hv with hr0
        · rcases Finset.mem_union.mp hv with hv' | hvP
          · rcases Finset.mem_union.mp hv' with hvV | hvC
            · obtain ⟨r, h1, h2, hvB⟩ := (hmem_vert _ tf v).mp hvV
              have hlo := (hrow_in_strip tf).1; have hhi := hhi_in_strip tf
              exact hB_lt r _ (by omega) (by omega) v hvB
            · exact hB_lt _ cstar (hrow_in_strip tf).1 (hrow_in_strip tf).2 v hvC
          · exact (hP_path (idx tf)).2.2.1 v (List.mem_toFinset.mp hvP)
        · obtain ⟨r, h1, h2, hvB⟩ := (hmem_vert _ tf v).mp hv
          have hlo := (hrow_in_strip tf).1; have hhi := hhi_in_strip tf
          exact hB_lt r _ (by omega) (by omega) v hvB)
      (fun x => by
        dsimp only [branch]
        split_ifs with hr0
        · have hr0_eq : (⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext hr0
          let tf : Fin g := ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩
          obtain ⟨a, ha, b, hb, hab⟩ := hB_edge (emb tf, colOf ⟨0, by omega⟩) (emb tf, cstar)
            (hrow_in_strip tf).1 (hrow_in_strip tf).2 (hrow_in_strip tf).1 (hrow_in_strip tf).2
            (Or.inl ⟨rfl, hcolOf_0.symm⟩)
          have hvc := isConnectedSet_finset_union (hvert_conn ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩ tf)
            (hB_conn (emb tf) cstar (hrow_in_strip tf).1 (hrow_in_strip tf).2)
            ⟨a, (hmem_vert ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩ tf a).mpr
              ⟨emb tf, le_rfl, hrow_le_hi tf, by rwa [hr0_eq]⟩, b, hb, hab⟩
          obtain ⟨u, huB, huP⟩ := hP_end (idx tf)
          rw [hidx_ep tf] at huB
          exact isConnectedSet_finset_union_of_inter hvc (isConnectedSet_of_simplePath (hP_path _))
            ⟨u, Finset.mem_union_right _ huB, List.mem_toFinset.mpr huP⟩
        · exact hvert_conn _ _)
      (fun x y hne => by
        let rx : Fin g := ⟨x.1 / g, Nat.div_lt_of_lt_mul x.2⟩
        let tx : Fin g := ⟨x.1 % g, Nat.mod_lt x.1 (by omega)⟩
        let ry : Fin g := ⟨y.1 / g, Nat.div_lt_of_lt_mul y.2⟩
        let ty : Fin g := ⟨y.1 % g, Nat.mod_lt y.1 (by omega)⟩
        have hpair_ne : rx ≠ ry ∨ tx ≠ ty := by
          by_contra h; push Not at h
          apply hne; apply Fin.ext
          have h1 : x.1 / g = y.1 / g := congrArg Fin.val h.1
          have h2 : x.1 % g = y.1 % g := congrArg Fin.val h.2
          have hx := Nat.div_add_mod x.1 g
          have hy := Nat.div_add_mod y.1 g
          rw [← hx, ← hy, h1, h2]
        have hclass : ∀ (rz tz : Fin g) (v : ℕ),
            v ∈ (if rz.1 = 0 then vert rz tz ∪ B (emb tz, cstar) ∪ (P (idx tz)).toFinset else vert rz tz) →
            (∃ r : Fin N, (emb tz).1 ≤ r.1 ∧ r.1 ≤ hiRow tz ∧ v ∈ B (r, colOf rz)) ∨
            (rz.1 = 0 ∧ v ∈ B (emb tz, cstar)) ∨
            (rz.1 = 0 ∧ v ∈ P (idx tz)) := by
          intro rz tz v hv
          split_ifs at hv with hrz
          · rcases Finset.mem_union.mp hv with hv' | hvP
            · rcases Finset.mem_union.mp hv' with hvV | hvC
              · exact Or.inl ((hmem_vert rz tz v).mp hvV)
              · exact Or.inr (Or.inl ⟨hrz, hvC⟩)
            · exact Or.inr (Or.inr ⟨hrz, List.mem_toFinset.mp hvP⟩)
          · exact Or.inl ((hmem_vert rz tz v).mp hv)
        refine Finset.disjoint_left.mpr fun v hvx hvy => ?_
        have hdisj_cell : ∀ {a b : Fin N × Fin N},
            r_start ≤ a.1.1 → a.1.1 < r_start + L →
            r_start ≤ b.1.1 → b.1.1 < r_start + L →
            v ∈ B a → v ∈ B b → a = b := fun {a b} ha1 ha2 hb1 hb2 hva hvb => by
          by_contra hab
          exact Finset.disjoint_left.mp (hB_disj a b ha1 ha2 hb1 hb2 hab) hva hvb
        have hrow_disj : ∀ {t₁ t₂ : Fin g} {r : Fin N},
            (emb t₁).1 ≤ r.1 → r.1 ≤ hiRow t₁ → (emb t₂).1 ≤ r.1 → r.1 ≤ hiRow t₂ → t₁ = t₂ := by
          intro t₁ t₂ r h1 h2 h3 h4
          rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
          · have := hhi_lt_next t₁ t₂ hlt; omega
          · exact Fin.ext heq
          · have := hhi_lt_next t₂ t₁ hgt; omega
        rcases hclass rx tx v hvx with ⟨r1, hr1a, hr1b, hvBx⟩ | ⟨hrx0, hvBx⟩ | ⟨hrx0, hvPx⟩ <;>
          rcases hclass ry ty v hvy with ⟨r2, hr2a, hr2b, hvBy⟩ | ⟨hry0, hvBy⟩ | ⟨hry0, hvPy⟩
        · have hx1 := (hrow_in_strip tx).1; have hx2 := hhi_in_strip tx
          have hy1 := (hrow_in_strip ty).1; have hy2 := hhi_in_strip ty
          have heq := hdisj_cell (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hvBx hvBy
          have hr_eq : rx = ry := hcolOf_inj (congrArg Prod.snd heq)
          have hfst : r1 = r2 := congrArg Prod.fst heq
          subst hfst
          have ht_eq : tx = ty := hrow_disj hr1a hr1b hr2a hr2b
          exact hpair_ne.elim (· hr_eq) (· ht_eq)
        · have hx1 := (hrow_in_strip tx).1; have hx2 := hhi_in_strip tx
          have heq := hdisj_cell (by dsimp; omega) (by dsimp; omega) (hrow_in_strip ty).1 (hrow_in_strip ty).2 hvBx hvBy
          exact hcolOf_ne rx (congrArg Prod.snd heq)
        · have hx1 := (hrow_in_strip tx).1; have hx2 := hhi_in_strip tx
          have hne_ep : (r1, colOf rx) ≠ ep (idx ty) := fun heq => by
            rw [hidx_ep ty] at heq; exact hcolOf_ne rx (congrArg Prod.snd heq)
          exact hP_avoid (idx ty) (r1, colOf rx) (by dsimp; omega) (by dsimp; omega) hne_ep v hvPy hvBx
        · have hy1 := (hrow_in_strip ty).1; have hy2 := hhi_in_strip ty
          have heq := hdisj_cell (hrow_in_strip tx).1 (hrow_in_strip tx).2 (by dsimp; omega) (by dsimp; omega) hvBx hvBy
          exact hcolOf_ne ry (congrArg Prod.snd heq).symm
        · have heq := hdisj_cell (hrow_in_strip tx).1 (hrow_in_strip tx).2 (hrow_in_strip ty).1 (hrow_in_strip ty).2 hvBx hvBy
          exact hpair_ne.elim (· (Fin.ext (hrx0.trans hry0.symm))) (· (emb.injective (congrArg Prod.fst heq)))
        · have hcell_eq : (emb tx, cstar) = ep (idx ty) := by
            by_contra hne_c
            exact hP_avoid (idx ty) (emb tx, cstar) (hrow_in_strip tx).1 (hrow_in_strip tx).2 hne_c v hvPy hvBx
          rw [hidx_ep ty] at hcell_eq
          exact hpair_ne.elim (· (Fin.ext (hrx0.trans hry0.symm))) (· (emb.injective (congrArg Prod.fst hcell_eq)))
        · have hy1 := (hrow_in_strip ty).1; have hy2 := hhi_in_strip ty
          have hne_ep : (r2, colOf ry) ≠ ep (idx tx) := fun heq => by
            rw [hidx_ep tx] at heq; exact hcolOf_ne ry (congrArg Prod.snd heq)
          exact hP_avoid (idx tx) (r2, colOf ry) (by dsimp; omega) (by dsimp; omega) hne_ep v hvPx hvBy
        · have hcell_eq : (emb ty, cstar) = ep (idx tx) := by
            by_contra hne_c
            exact hP_avoid (idx tx) (emb ty, cstar) (hrow_in_strip ty).1 (hrow_in_strip ty).2 hne_c v hvPx hvBy
          rw [hidx_ep tx] at hcell_eq
          exact hpair_ne.elim (· (Fin.ext (hrx0.trans hry0.symm))) (· (emb.injective (congrArg Prod.fst hcell_eq).symm))
        · have ht_eq : tx = ty := by
            by_contra hne_t
            exact hP_disj (idx tx) (idx ty) (fun h => hne_t (hidx_inj h)) v hvPx hvPy
          exact hpair_ne.elim (· (Fin.ext (hrx0.trans hry0.symm))) (· ht_eq))
      (fun j => by
        have he := mem_grid_edges_iff.mp (List.getElem_mem j.2)
        have hvert_in_branch : ∀ (r' t : Fin g) v, v ∈ vert r' t →
            v ∈ branch ⟨gridVertex g r'.1 t.1, gridVertex_lt r'.2 t.2⟩ := by
          intro r' t v hv
          rw [hbranch_gv r' t]; split_ifs
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
          · exact hv
        rcases he with ⟨r', hr', t, ht, heq⟩ | ⟨r', hr', t, ht, heq⟩
        · have h1 : ((grid g g).edge j).1 = gridVertex g r' t := congrArg Prod.fst heq
          have h2 : ((grid g g).edge j).2 = gridVertex g r' (t + 1) := congrArg Prod.snd heq
          let rf : Fin g := ⟨r', hr'⟩
          let tf : Fin g := ⟨t, by omega⟩
          let tf1 : Fin g := ⟨t + 1, ht⟩
          have hhi_eq : hiRow tf + 1 = (emb tf1).1 := by
            have hlt : (emb tf).1 < (emb tf1).1 := emb.strictMono (show tf < tf1 by exact Nat.lt_succ_self _)
            dsimp only [hiRow, tf, tf1] at hlt ⊢
            split_ifs; omega
          have hlo := (hrow_in_strip tf).1
          have hhi := hhi_in_strip tf
          have hlo1 := (hrow_in_strip tf1).1
          have hhi1 := (hrow_in_strip tf1).2
          have hle_tf := hrow_le_hi tf
          obtain ⟨a, ha, b, hb, hab⟩ := hB_edge (⟨hiRow tf, by omega⟩, colOf rf) (emb tf1, colOf rf)
            (by dsimp; omega) (by dsimp; omega) hlo1 hhi1 (Or.inr ⟨rfl, Or.inl hhi_eq⟩)
          refine ⟨by rw [h1]; exact gridVertex_lt hr' (by omega),
            by rw [h2]; exact gridVertex_lt hr' ht, a, ?_, b, ?_, hab⟩
          · have hmemA := hvert_in_branch rf tf a ((hmem_vert rf tf a).mpr
              ⟨⟨hiRow tf, by omega⟩, hrow_le_hi tf, le_rfl, ha⟩)
            convert hmemA using 2; exact Fin.ext h1
          · have hmemB := hvert_in_branch rf tf1 b ((hmem_vert rf tf1 b).mpr
              ⟨emb tf1, le_rfl, hrow_le_hi tf1, hb⟩)
            convert hmemB using 2; exact Fin.ext h2
        · have h1 : ((grid g g).edge j).1 = gridVertex g r' t := congrArg Prod.fst heq
          have h2 : ((grid g g).edge j).2 = gridVertex g (r' + 1) t := congrArg Prod.snd heq
          let rf : Fin g := ⟨r', by omega⟩
          let rf1 : Fin g := ⟨r' + 1, hr'⟩
          let tf : Fin g := ⟨t, ht⟩
          obtain ⟨a, ha, b, hb, hab⟩ := hB_edge (emb tf, colOf rf) (emb tf, colOf rf1)
            (hrow_in_strip tf).1 (hrow_in_strip tf).2 (hrow_in_strip tf).1 (hrow_in_strip tf).2
            (Or.inl ⟨rfl, hcolOf_adj rf hr'⟩)
          refine ⟨by rw [h1]; exact gridVertex_lt (by omega) ht,
            by rw [h2]; exact gridVertex_lt hr' ht, a, ?_, b, ?_, hab⟩
          · convert hvert_in_branch rf tf a ((hmem_vert rf tf a).mpr
              ⟨emb tf, le_rfl, hrow_le_hi tf, ha⟩) using 2; exact Fin.ext h1
          · convert hvert_in_branch rf1 tf b ((hmem_vert rf1 tf b).mpr
              ⟨emb tf, le_rfl, hrow_le_hi tf, hb⟩) using 2; exact Fin.ext h2)
    refine ⟨M, hM, fun c hc => ?_⟩
    obtain ⟨s, hsS, hsP⟩ := hP_start (idx ⟨c, hc⟩)
    refine ⟨s, hsS, ?_⟩
    rw [hMb ⟨gridVertex g 0 c, gridVertex_lt (by omega) hc⟩, hbranch_gv ⟨0, by omega⟩ ⟨c, hc⟩]
    simp only [↓reduceIte, Finset.mem_coe, Finset.mem_union, List.mem_toFinset]
    exact Or.inr hsP

/-! ## Section 4: `[HLMR, Lemma 28]` -/

/-- Induction invariant of `[HLMR, Lemma 28]` on a `grid N N` minor model with `k = 2 * g * g`. -/
private structure HLMR28State (G : Graph) (S : Finset ℕ) (N k : ℕ) where
  J_sub : Finset (Fin N × Fin N)
  β : Finset (Fin N × Fin N)
  B : (Fin N × Fin N) → Finset ℕ
  hβ_sub : β ⊆ J_sub
  hβ_card : β.card < k
  hbd : ∀ x ∈ J_sub, ∀ y : Fin N × Fin N, GridAdj x y → x ∉ β → y ∈ J_sub
  hrow0 : ∃ r₀ : Fin N, ∀ c : Fin N, (r₀, c) ∈ J_sub ∧ (r₀, c) ∉ β
  hB_ne : ∀ x ∈ J_sub, (B x).Nonempty ∧ (∀ v ∈ B x, v < G.n)
  hB_disj : ∀ x ∈ J_sub, ∀ y ∈ J_sub, x ≠ y → Disjoint (B x) (B y)
  hB_edge : ∀ x ∈ J_sub, ∀ y ∈ J_sub, GridAdj x y → (x ∉ β ∨ y ∉ β) →
    ∃ a ∈ B x, ∃ b ∈ B y, G.adj.Adj a b
  hB_conn : ∀ x ∈ J_sub, x ∉ β → G.IsConnectedSet (B x : Set ℕ)
  hB_bd_S : ∀ x ∈ β, ∀ v (hv : v ∈ B x),
    ∃ s ∈ S, ∃ hs : s ∈ B x,
      (G.adj.induce (B x : Set ℕ)).Reachable ⟨v, Finset.mem_coe.mpr hv⟩ ⟨s, Finset.mem_coe.mpr hs⟩
  hno_sep : ∀ A C : Finset ℕ, G.IsSeparation A C → (A ∩ C).card < k → S ⊆ A →
    ∀ r : Fin N, (∀ c : Fin N, (r, c) ∈ J_sub ∧ (r, c) ∉ β) →
      ¬ (∀ c : Fin N, B (r, c) ⊆ C)

/-- Helper: uncontract a simple path in the contracted graph `K` ending at its unique hit in `T`
into a simple path in `G` whose vertices before the end lie outside `U_H`. -/
private lemma uncontract_path_to_strip {G : Graph} {S U_H : Finset ℕ}
    {N : ℕ} {H_set : Finset (Fin N × Fin N)} {B : (Fin N × Fin N) → Finset ℕ}
    (hB_sub : ∀ x ∈ H_set, B x ⊆ U_H)
    (hB_lt : ∀ x ∈ H_set, ∀ v ∈ B x, v < G.n)
    (K : SimpleGraph (Sum {v : ℕ // v < G.n ∧ v ∉ U_H} {x : Fin N × Fin N // x ∈ H_set}))
    (hK_ll : ∀ u v, K.Adj (Sum.inl u) (Sum.inl v) ↔ G.adj.Adj u.1 v.1)
    (hK_lr : ∀ u x, K.Adj (Sum.inl u) (Sum.inr x) ↔ ∃ w ∈ B x.1, G.adj.Adj u.1 w)
    {a : Sum {v : ℕ // v < G.n ∧ v ∉ U_H} {x : Fin N × Fin N // x ∈ H_set}}
    {x : {x : Fin N × Fin N // x ∈ H_set}}
    (p : K.Walk a (Sum.inr x)) (hp : p.IsPath)
    (ha_S : (∀ u, a = Sum.inl u → u.1 ∈ S) ∧ (∀ y, a = Sum.inr y → (B y.1 ∩ S).Nonempty))
    (hp_first : ∀ z ∈ p.support, z.isRight → z = Sum.inr x) :
    ∃ (q : List ℕ) (u_end : ℕ),
      G.IsSimplePath q ∧
      u_end ∈ B x.1 ∧
      u_end ∈ q ∧
      (∃ s ∈ S, s ∈ q) ∧
      (∀ w ∈ q, w ≠ u_end → ∃ hlt : w < G.n, ∃ hnot : w ∉ U_H,
        Sum.inl ⟨w, hlt, hnot⟩ ∈ p.support) := by
  classical
  cases p with
  | nil =>
    obtain ⟨s, hs⟩ := ha_S.2 x rfl
    rcases Finset.mem_inter.mp hs with ⟨hsB, hsS⟩
    refine ⟨[s], s, ⟨by simp, by simp, fun w hw => by simp at hw; rw [hw]; exact hB_lt x.1 x.2 s hsB,
      fun i hi => by simp at hi⟩, hsB, by simp, ⟨s, hsS, by simp⟩,
      fun w hw hne => by simp at hw; exact absurd hw hne⟩
  | @cons a b _ hab r =>
    have ha_inl : ∃ u : {v : ℕ // v < G.n ∧ v ∉ U_H}, a = Sum.inl u := by
      cases a with
      | inl u => exact ⟨u, rfl⟩
      | inr y =>
        have h1 : (Sum.inr y : Sum _ _) = Sum.inr x := hp_first (Sum.inr y) (by simp) rfl
        have hyx : y = x := Sum.inr.inj h1
        subst hyx
        have hno : Sum.inr y ∉ r.support := (SimpleGraph.Walk.cons_isPath_iff hab r).mp hp |>.2
        exact absurd r.end_mem_support hno
    -- Walk backward along `cons hab r`: every vertex except the final `Sum.inr x` is `Sum.inl`.
    have haux : ∀ {c e : Sum {v : ℕ // v < G.n ∧ v ∉ U_H} {x : Fin N × Fin N // x ∈ H_set}}
        (w : K.Walk c e), e = Sum.inr x → w.IsPath → (∀ z ∈ w.support, z.isRight → z = Sum.inr x) →
        ∀ u0 : {v : ℕ // v < G.n ∧ v ∉ U_H}, c = Sum.inl u0 →
        ∃ (q : List ℕ) (u_end : ℕ),
          G.IsSimplePath q ∧ q.head? = some u0.1 ∧ u_end ∈ B x.1 ∧ u_end ∈ q ∧
          (∀ v ∈ q, v ≠ u_end → ∃ hlt : v < G.n, ∃ hnot : v ∉ U_H,
            Sum.inl ⟨v, hlt, hnot⟩ ∈ w.support) := by
      intro c e w
      induction w with
      | nil => intro he _ _ u0 hc; rw [hc] at he; cases he
      | @cons c d e hcd r' ihr' =>
        intro he hw hfirst u0 hc_eq
        subst hc_eq
        have hr'_path : r'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hcd r').mp hw |>.1
        have hu0_not : Sum.inl u0 ∉ r'.support := (SimpleGraph.Walk.cons_isPath_iff hcd r').mp hw |>.2
        cases d with
        | inr y =>
          have hyx : y = x := Sum.inr.inj (hfirst (Sum.inr y) (List.mem_cons_of_mem _ r'.start_mem_support) rfl)
          subst hyx
          obtain ⟨u_end, huB, hadj⟩ := (hK_lr u0 y).mp hcd
          have hne_u : u0.1 ≠ u_end := fun h => u0.2.2 (hB_sub y.1 y.2 (h ▸ huB))
          refine ⟨[u0.1, u_end], u_end, ⟨by simp, by simp [hne_u], fun v hv => by
              simp at hv; rcases hv with rfl | rfl; exact u0.2.1; exact hB_lt y.1 y.2 v huB,
            fun i hi => by
              have hi0 : i = 0 := by simp at hi; omega
              subst hi0; exact hadj⟩, rfl, huB, by simp, fun v hv hne => ?_⟩
          simp at hv
          rcases hv with rfl | rfl
          · exact ⟨u0.2.1, u0.2.2, by simp⟩
          · exact absurd rfl hne
        | inl u1 =>
          obtain ⟨q', u_end, hq'_path, hq'_hd, huB, hu_q', hq'_in⟩ :=
            ihr' he hr'_path (fun z hz => hfirst z (List.mem_cons_of_mem _ hz)) u1 rfl
          have hu0_not_q' : u0.1 ∉ q' := by
            intro hmem
            by_cases heq : u0.1 = u_end
            · exact u0.2.2 (hB_sub x.1 x.2 (heq ▸ huB))
            · obtain ⟨hlt, hnot, hsupp⟩ := hq'_in u0.1 hmem heq
              have : (⟨u0.1, hlt, hnot⟩ : {v : ℕ // v < G.n ∧ v ∉ U_H}) = u0 := Subtype.ext rfl
              rw [this] at hsupp
              exact hu0_not hsupp
          have hadj01 : G.adj.Adj u0.1 u1.1 := (hK_ll u0 u1).mp hcd
          refine ⟨u0.1 :: q', u_end, ⟨by simp, List.nodup_cons.mpr ⟨hu0_not_q', hq'_path.2.1⟩,
              fun v hv => by
                rcases List.mem_cons.mp hv with rfl | hv'
                · exact u0.2.1
                · exact hq'_path.2.2.1 v hv',
              fun i hi => by
                cases i with
                | zero =>
                  obtain ⟨ys, hq'⟩ : ∃ ys, q' = u1.1 :: ys := by
                    cases hq' : q' with
                    | nil => rw [hq'] at hq'_hd; simp at hq'_hd
                    | cons y ys => rw [hq'] at hq'_hd; simp at hq'_hd; exact ⟨ys, by rw [hq'_hd]⟩
                  simp only [hq', List.getElem_cons_zero, List.getElem_cons_succ]
                  exact hadj01
                | succ i' =>
                  exact hq'_path.2.2.2 i' (by simpa using hi)⟩,
            rfl, huB, List.mem_cons_of_mem _ hu_q', fun v hv hne => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨u0.2.1, u0.2.2, by simp⟩
          · obtain ⟨hlt, hnot, hsupp⟩ := hq'_in v hv' hne
            exact ⟨hlt, hnot, List.mem_cons_of_mem _ hsupp⟩
    obtain ⟨u0, rfl⟩ := ha_inl
    obtain ⟨q, u_end, hq_path, hq_hd, huB, hu_q, hq_in⟩ :=
      haux (.cons hab r) rfl hp hp_first u0 rfl
    have hu0_mem : u0.1 ∈ q := by
      cases hq : q with
      | nil => rw [hq] at hq_hd; simp at hq_hd
      | cons y ys => rw [hq] at hq_hd; simp at hq_hd; simp [hq_hd]
    exact ⟨q, u_end, hq_path, huB, hu_q, ⟨u0.1, ha_S.1 u0 rfl, hu0_mem⟩, hq_in⟩

/-- Helper: uncontract a simple path in `K` ending at a real vertex `w0 ∈ W_0` (`Sum.inl w0`)
whose vertices before `w0` all avoid `T_H` (i.e. are `Sum.inl`). -/
private lemma uncontract_path_to_real {G : Graph} {S U_H : Finset ℕ}
    {N : ℕ} {H_set : Finset (Fin N × Fin N)}
    (K : SimpleGraph (Sum {v : ℕ // v < G.n ∧ v ∉ U_H} {x : Fin N × Fin N // x ∈ H_set}))
    (hK_ll : ∀ u v, K.Adj (Sum.inl u) (Sum.inl v) ↔ G.adj.Adj u.1 v.1)
    {a : Sum {v : ℕ // v < G.n ∧ v ∉ U_H} {x : Fin N × Fin N // x ∈ H_set}}
    {w0 : {v : ℕ // v < G.n ∧ v ∉ U_H}}
    (p : K.Walk a (Sum.inl w0))
    (ha_S : ∃ u, a = Sum.inl u ∧ u.1 ∈ S)
    (hp_left : ∀ z ∈ p.support, ¬ z.isRight) :
    ∃ (q : Finset ℕ) (s : ℕ),
      s ∈ S ∧ s ∈ q ∧ w0.1 ∈ q ∧
      (∀ v ∈ q, ∃ hlt : v < G.n, ∃ hnot : v ∉ U_H, Sum.inl ⟨v, hlt, hnot⟩ ∈ p.support) ∧
      G.IsConnectedSet (q : Set ℕ) := by
  classical
  have haux : ∀ {c e : Sum {v : ℕ // v < G.n ∧ v ∉ U_H} {x : Fin N × Fin N // x ∈ H_set}}
      (w : K.Walk c e), e = Sum.inl w0 → (∀ z ∈ w.support, ¬ z.isRight) →
      ∀ u0 : {v : ℕ // v < G.n ∧ v ∉ U_H}, c = Sum.inl u0 →
      ∃ q : Finset ℕ, u0.1 ∈ q ∧ w0.1 ∈ q ∧
        (∀ v ∈ q, ∃ hlt : v < G.n, ∃ hnot : v ∉ U_H, Sum.inl ⟨v, hlt, hnot⟩ ∈ w.support) ∧
        G.IsConnectedSet (q : Set ℕ) := by
    intro c e w
    induction w with
    | nil =>
      intro he _ u0 hc
      rw [hc] at he
      have heq : u0 = w0 := Sum.inl.inj he
      subst heq
      refine ⟨{u0.1}, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
        fun v hv => by
          rw [Finset.mem_singleton.mp hv]
          exact ⟨u0.2.1, u0.2.2, by rw [hc]; simp⟩,
        { nonempty := ⟨⟨u0.1, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
            simp at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _ }⟩
    | @cons c d e hcd r ihr =>
      intro he hleft u0 hc
      subst hc
      cases d with
      | inr y =>
        exact absurd rfl (hleft (Sum.inr y) (List.mem_cons_of_mem _ r.start_mem_support))
      | inl u1 =>
        obtain ⟨q', hu1, hw0, hq'_in, hq'_conn⟩ :=
          ihr he (fun z hz => hleft z (List.mem_cons_of_mem _ hz)) u1 rfl
        have hadj : G.adj.Adj u0.1 u1.1 := (hK_ll u0 u1).mp hcd
        have hsng : G.IsConnectedSet (({u0.1} : Finset ℕ) : Set ℕ) :=
          { nonempty := ⟨⟨u0.1, by simp⟩⟩, preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
              simp at hx hy; subst hx; subst hy; exact SimpleGraph.Reachable.refl _ }
        refine ⟨{u0.1} ∪ q', Finset.mem_union_left _ (Finset.mem_singleton_self _),
          Finset.mem_union_right _ hw0, fun v hv => ?_,
          isConnectedSet_finset_union hsng hq'_conn ⟨u0.1, Finset.mem_singleton_self _, u1.1, hu1, hadj⟩⟩
        rcases Finset.mem_union.mp hv with hv0 | hv'
        · rw [Finset.mem_singleton.mp hv0]; exact ⟨u0.2.1, u0.2.2, by simp⟩
        · obtain ⟨hlt, hnot, hsupp⟩ := hq'_in v hv'
          exact ⟨hlt, hnot, List.mem_cons_of_mem _ hsupp⟩
  obtain ⟨u0, ha_eq, hu0_S⟩ := ha_S
  obtain ⟨q, hu0, hw0, hq_in, hq_conn⟩ := haux p rfl hp_left u0 ha_eq
  exact ⟨q, u0.1, hu0_S, hu0, hw0, hq_in, hq_conn⟩

/-- **`[HLMR, Lemma 28]` (inductive core):**
Given a state `st : HLMR28State G S N (2 * g * g)` with `2 ≤ g` and `N = 8 * g ^ 4`, produces a
`grid g g` minor model `M` in `G` whose top row meets `S`. -/
private theorem lemma_HLMR_28_core {G : Graph} (hG : G.IsValid) {S : Finset ℕ}
    (hS : S ⊆ Finset.range G.n) {g : ℕ} (hg : 2 ≤ g) :
    ∀ (m : ℕ) (st : HLMR28State G S (8 * g ^ 4) (2 * g * g)),
      (st.J_sub \ st.β).card ≤ m →
      ∃ M : MinorModel, MinorModel.IsModel (grid g g) G M ∧
        ∀ c < g, ∃ s ∈ S, s ∈ M.branchSet (gridVertex g 0 c) := by
  classical
  let k := 2 * g * g
  let L := 2 * g * g
  let N := 8 * g ^ 4
  have hk_pos : 1 ≤ k := by dsimp [k]; nlinarith
  have h2g_le_L : 2 * g ≤ L := by dsimp [L]; nlinarith
  have hkL_le_N : k * L ≤ N := by
    have : k * L = 4 * g ^ 4 := by dsimp [k, L]; ring
    dsimp [N]; omega
  have h2g_le_N : 2 * g ≤ N := le_trans h2g_le_L (le_trans (Nat.le_mul_of_pos_left L hk_pos) hkL_le_N)
  intro m
  induction m with
  | zero =>
    intro st hm
    obtain ⟨r₀, hr₀⟩ := st.hrow0
    have hmem : (r₀, ⟨0, by omega⟩) ∈ st.J_sub \ st.β :=
      Finset.mem_sdiff.mpr (hr₀ ⟨0, by omega⟩)
    have hpos : 0 < (st.J_sub \ st.β).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  | succ m ihm =>
    intro st hm
    -- Step 1: Extract a clean `L × N` horizontal strip `H_set ⊆ st.J_sub \ st.β`.
    obtain ⟨r_start, hrs, hstrip⟩ :=
      exists_clean_strip hk_pos hk_pos hkL_le_N st.hβ_card st.hbd st.hrow0
    let H_set : Finset (Fin N × Fin N) :=
      Finset.univ.filter fun x => r_start ≤ x.1.1 ∧ x.1.1 < r_start + L
    have hH_sub : ∀ x ∈ H_set, x ∈ st.J_sub ∧ x ∉ st.β := fun x hx => by
      have hf := (Finset.mem_filter.mp hx).2
      exact hstrip x.1 x.2 hf.1 hf.2
    let U_H : Finset ℕ := H_set.biUnion st.B
    -- Step 2: Contract each `st.B x` (`x ∈ H_set`) into a single vertex of `K`.
    let V := Sum {v : ℕ // v < G.n ∧ v ∉ U_H} {x : Fin N × Fin N // x ∈ H_set}
    let K : SimpleGraph V := {
      Adj := fun a b => match a, b with
        | Sum.inl u, Sum.inl v => G.adj.Adj u.1 v.1
        | Sum.inl u, Sum.inr x => ∃ w ∈ st.B x.1, G.adj.Adj u.1 w
        | Sum.inr x, Sum.inl u => ∃ w ∈ st.B x.1, G.adj.Adj w u.1
        | Sum.inr x, Sum.inr y => x ≠ y ∧ ∃ u ∈ st.B x.1, ∃ v ∈ st.B y.1, G.adj.Adj u v
      symm := ⟨fun a b h => by
        cases a <;> cases b <;> simp only at h ⊢
        · exact h.symm
        · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
        · obtain ⟨w, hw, hadj⟩ := h; exact ⟨w, hw, hadj.symm⟩
        · obtain ⟨hne, u, hu, v, hv, hadj⟩ := h; exact ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
      loopless := ⟨fun a h => by
        cases a <;> simp only at h
        · exact G.adj.loopless.irrefl _ h
        · exact h.1 rfl⟩
    }
    let S_H : Set V := {z | match z with | Sum.inl u => u.1 ∈ S | Sum.inr x => (st.B x.1 ∩ S).Nonempty}
    let T_H : Set V := {z | z.isRight}
    have hV_fin : Finite V := by
      have : Finite {v : ℕ // v < G.n ∧ v ∉ U_H} :=
        Finite.of_injective (fun u => (⟨u.1, u.2.1⟩ : Fin G.n)) (fun _ _ h => Subtype.ext (congrArg Fin.val h))
      have : Finite {x : Fin N × Fin N // x ∈ H_set} := H_set.finite_toSet.to_subtype
      infer_instance
    -- Step 3: Case split on whether every `(S_H, T_H)`-separator in `K` has size `≥ k`.
    by_cases hsep_ge : ∀ W : Set V, (∀ P : GraphMinor.PathFromTo K S_H T_H, ∃ z ∈ P.walk.support, z ∈ W) →
        k ≤ W.ncard
    · -- HIT CASE: Menger yields `k = 2 * g * g` disjoint paths from `S_H` to `T_H`!
      obtain ⟨P_K, hP_K_disj⟩ := GraphMinor.Menger.exists_disjointPaths K S_H T_H hV_fin k hsep_ge
      have htrim : ∀ i : Fin k, ∃ (x : {x : Fin N × Fin N // x ∈ H_set}) (p : K.Walk (P_K i).first (Sum.inr x)),
          p.IsPath ∧ (∀ z ∈ p.support, z ∈ (P_K i).walk.support) ∧
          (∀ z ∈ p.support, z.isRight → z = Sum.inr x) := by
        intro i
        obtain ⟨v', p, hv'T, hp_path, hp_sub, hp_first⟩ :=
          walk_prefix_to_first_hit (P_K i).walk (P_K i).isPath (P_K i).last_mem
        cases v' with
        | inl u => simp [T_H] at hv'T
        | inr x => exact ⟨x, p, hp_path, hp_sub, hp_first⟩
      choose epSub pK hpK_path hpK_sub hpK_first using htrim
      have hun : ∀ i : Fin k, ∃ (q : List ℕ) (u_end : ℕ),
          G.IsSimplePath q ∧ u_end ∈ st.B (epSub i).1 ∧ u_end ∈ q ∧
          (∃ s ∈ S, s ∈ q) ∧
          (∀ w ∈ q, w ≠ u_end → ∃ hlt : w < G.n, ∃ hnot : w ∉ U_H,
            Sum.inl ⟨w, hlt, hnot⟩ ∈ (pK i).support) := fun i =>
        uncontract_path_to_strip (S := S)
          (fun x hx v hv => Finset.mem_biUnion.mpr ⟨x, hx, hv⟩)
          (fun x hx => (st.hB_ne x (hH_sub x hx).1).2)
          K (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
          (pK i) (hpK_path i)
          ⟨fun u hu => by have := (P_K i).first_mem; rw [hu] at this; exact this,
           fun y hy => by have := (P_K i).first_mem; rw [hy] at this; exact this⟩
          (hpK_first i)
      choose qG uEnd hqG_path huEnd_B huEnd_q hqG_S hqG_out using hun
      have hep_inj : Function.Injective (fun i : Fin k => (epSub i).1) := fun i j heq => by
        dsimp only at heq
        by_contra hne
        have heq_sub : epSub i = epSub j := Subtype.ext heq
        exact Set.disjoint_left.mp (hP_K_disj hne)
          (hpK_sub i _ (pK i).end_mem_support)
          (heq_sub ▸ hpK_sub j _ (pK j).end_mem_support)
      have hqG_disj : ∀ i j : Fin k, i ≠ j → ∀ v ∈ qG i, v ∉ qG j := fun i j hne v hvi hvj => by
        by_cases h1 : v = uEnd i
        · by_cases h2 : v = uEnd j
          · have hneq_ep : (epSub i).1 ≠ (epSub j).1 := fun h => hne (hep_inj h)
            exact Finset.disjoint_left.mp
              (st.hB_disj _ (hH_sub _ (epSub i).2).1 _ (hH_sub _ (epSub j).2).1 hneq_ep)
              (h1 ▸ huEnd_B i) (h2 ▸ huEnd_B j)
          · obtain ⟨_, hnot, _⟩ := hqG_out j v hvj h2
            exact hnot (Finset.mem_biUnion.mpr ⟨(epSub i).1, (epSub i).2, h1 ▸ huEnd_B i⟩)
        · by_cases h2 : v = uEnd j
          · obtain ⟨_, hnot, _⟩ := hqG_out i v hvi h1
            exact hnot (Finset.mem_biUnion.mpr ⟨(epSub j).1, (epSub j).2, h2 ▸ huEnd_B j⟩)
          · obtain ⟨hlt1, hnot1, hs1⟩ := hqG_out i v hvi h1
            obtain ⟨hlt2, hnot2, hs2⟩ := hqG_out j v hvj h2
            exact Set.disjoint_left.mp (hP_K_disj hne) (hpK_sub i _ hs1) (hpK_sub j _ hs2)
      have hqG_avoid : ∀ (i : Fin k) (x : Fin N × Fin N), r_start ≤ x.1.1 → x.1.1 < r_start + L →
          x ≠ (epSub i).1 → ∀ v ∈ qG i, v ∉ st.B x := by
        intro i x hx1 hx2 hne_x v hvq hvB
        have hxH : x ∈ H_set := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hx2⟩
        by_cases he : v = uEnd i
        · exact Finset.disjoint_left.mp
            (st.hB_disj x (hH_sub x hxH).1 (epSub i).1 (hH_sub _ (epSub i).2).1 hne_x)
            hvB (he ▸ huEnd_B i)
        · obtain ⟨_, hnot, _⟩ := hqG_out i v hvq he
          exact hnot (Finset.mem_biUnion.mpr ⟨x, hxH, hvB⟩)
      exact rooted_grid_of_strip_paths hg h2g_le_L h2g_le_N hrs st.B
        (fun r c h1 h2 => (st.hB_ne (r, c) (hstrip r c h1 h2).1).2)
        (fun r c h1 h2 => st.hB_conn (r, c) (hstrip r c h1 h2).1 (hstrip r c h1 h2).2)
        (fun x y hx1 hx2 hy1 hy2 hne =>
          st.hB_disj x (hstrip x.1 x.2 hx1 hx2).1 y (hstrip y.1 y.2 hy1 hy2).1 hne)
        (fun x y hx1 hx2 hy1 hy2 hadj =>
          st.hB_edge x (hstrip x.1 x.2 hx1 hx2).1 y (hstrip y.1 y.2 hy1 hy2).1 hadj
            (Or.inl (hstrip x.1 x.2 hx1 hx2).2))
        qG (fun i => (epSub i).1) hep_inj
        (fun i => (Finset.mem_filter.mp (epSub i).2).2)
        hqG_path hqG_S (fun i => ⟨uEnd i, huEnd_B i, huEnd_q i⟩) hqG_disj hqG_avoid
    · -- MISS CASE: pick a MINIMUM `(S_H, T_H)`-separator `W` of size `t < k`!
      push Not at hsep_ge
      obtain ⟨W_init, hW_init_sep, hW_init_lt⟩ := hsep_ge
      let IsKsep (W : Set V) : Prop :=
        ∀ P : GraphMinor.PathFromTo K S_H T_H, ∃ z ∈ P.walk.support, z ∈ W
      have hex_sz : ∃ n : ℕ, ∃ W : Set V, IsKsep W ∧ W.ncard = n :=
        ⟨W_init.ncard, W_init, hW_init_sep, rfl⟩
      let t : ℕ := Nat.find hex_sz
      obtain ⟨W, hW_sep, hW_card⟩ := Nat.find_spec hex_sz
      have ht_lt_k : t < k := lt_of_le_of_lt (Nat.find_min' hex_sz ⟨W_init, hW_init_sep, rfl⟩) hW_init_lt
      have hW_min : ∀ W' : Set V, IsKsep W' → t ≤ W'.ncard := fun W' hW' =>
        Nat.find_min' hex_sz ⟨W', hW', rfl⟩
      -- Walk form of `hW_sep`.
      have hW_walk : ∀ {a b : V}, a ∈ S_H → b ∈ T_H → ∀ w : K.Walk a b, ∃ z ∈ w.support, z ∈ W := by
        intro a b ha hb w
        obtain ⟨z, hz, hzW⟩ := hW_sep ⟨a, b, w.bypass, w.bypass_isPath, ha, hb⟩
        exact ⟨z, w.support_bypass_subset_support hz, hzW⟩
      -- Split `W` into `W_0 ⊆ V(G) \ U_H` and `W_1 ⊆ H_set`.
      let _ : Fintype V := Fintype.ofFinite V
      let Wfin : Finset V := W.toFinset
      let W0 : Finset ℕ := (Finset.range G.n \ U_H).filter fun v =>
        ∃ (hlt : v < G.n) (hnot : v ∉ U_H), Sum.inl ⟨v, hlt, hnot⟩ ∈ W
      let W1 : Finset (Fin N × Fin N) := H_set.filter fun x =>
        ∃ hx : x ∈ H_set, Sum.inr ⟨x, hx⟩ ∈ W
      have hW_card_split : W0.card + W1.card = t := by
        let f0 : {v // v ∈ W0} → V := fun v =>
          Sum.inl ⟨v.1, Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp v.2).1).1,
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp v.2).1).2⟩
        let f1 : {x // x ∈ W1} → V := fun x =>
          Sum.inr ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
        let Wl : Finset V := Wfin.filter fun z => !z.isRight
        let Wr : Finset V := Wfin.filter fun z => z.isRight
        have hdis : Disjoint Wl Wr := Finset.disjoint_left.mpr fun z h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all
        have hun : Wl ∪ Wr = Wfin := by
          ext z; simp only [Wl, Wr, Finset.mem_union, Finset.mem_filter]; cases z.isRight <;> simp
        have hW0_eq : W0.card = Wl.card := by
          refine Finset.card_bij (fun v hv =>
            Sum.inl ⟨v, Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1,
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2⟩) ?_ ?_ ?_
          · intro v hv
            obtain ⟨_, _, hW⟩ := (Finset.mem_filter.mp hv).2
            exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hW, by simp⟩
          · intro v₁ _ v₂ _ heq; exact congrArg Subtype.val (Sum.inl.inj heq)
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzW, hnr⟩
            cases z with
            | inr _ => simp at hnr
            | inl u =>
              exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr u.2.1, u.2.2⟩,
                u.2.1, u.2.2, Set.mem_toFinset.mp hzW⟩, rfl⟩
        have hW1_eq : W1.card = Wr.card := by
          refine Finset.card_bij (fun x hx => Sum.inr ⟨x, (Finset.mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx
            obtain ⟨_, hW⟩ := (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hW, rfl⟩
          · intro x₁ _ x₂ _ heq; exact congrArg Subtype.val (Sum.inr.inj heq)
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzW, hr⟩
            cases z with
            | inl _ => simp at hr
            | inr x =>
              exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, Set.mem_toFinset.mp hzW⟩, rfl⟩
        rw [hW0_eq, hW1_eq, ← Finset.card_union_of_disjoint hdis, hun, ← Set.ncard_coe_finset]
        simpa [Wfin] using hW_card
      -- Step 4: Prove `W1.Nonempty` (otherwise `W0` separates `S` from `U_H`, contradicting `st.hno_sep`!).
      have hW1_ne : W1.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hno_inr : ∀ x : {x : Fin N × Fin N // x ∈ H_set}, Sum.inr x ∉ W := fun x hxW => by
          have : x.1 ∈ W1 := Finset.mem_filter.mpr ⟨x.2, x.2, hxW⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        have hG_sep : ∀ s ∈ S, ∀ u ∈ U_H, ∀ q : G.adj.Walk s u, ∃ w ∈ q.support, w ∈ W0 := by
          intro s hs u hu q
          obtain ⟨u', q', hu'U, _, hq'_sub, hq'_first⟩ :=
            walk_prefix_to_first_hit q.bypass q.bypass_isPath (Finset.mem_coe.mpr hu)
          obtain ⟨x', hx'H, hu'B⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hu'U)
          have hwalk_lt : ∀ {a b : ℕ} (r : G.adj.Walk a b), a < G.n → ∀ v ∈ r.support, v < G.n := by
            intro a b r
            induction r with
            | nil => intro ha v hv; simp at hv; exact hv ▸ ha
            | @cons a c _ hac r' ihr' =>
              intro ha v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact ha
              · exact ihr' (hG.adj_lt hac).2 v hv'
          have hq'_lt : ∀ v ∈ q'.support, v < G.n := fun v hv =>
            hwalk_lt q.bypass (Finset.mem_range.mp (hS hs)) v (hq'_sub v hv)
          have hlift : ∀ {a b : ℕ} (r : G.adj.Walk a b) (ha_lt : a < G.n),
              b ∈ st.B x' → (∀ v ∈ r.support, v ∈ U_H → v = b) →
              (∀ v ∈ r.support, v < G.n) →
              ∃ (aK : V) (wK : K.Walk aK (Sum.inr ⟨x', hx'H⟩)),
                (a ∈ U_H → aK = Sum.inr ⟨x', hx'H⟩) ∧
                (∀ ha : a ∉ U_H, aK = Sum.inl ⟨a, ha_lt, ha⟩) ∧
                ∀ z ∈ wK.support, ∀ u : {v : ℕ // v < G.n ∧ v ∉ U_H}, z = Sum.inl u → u.1 ∈ r.support := by
            intro a b r
            induction r with
            | @nil u =>
              intro hu_lt huB _ _
              have huU : u ∈ U_H := Finset.mem_biUnion.mpr ⟨x', hx'H, huB⟩
              exact ⟨Sum.inr ⟨x', hx'H⟩, .nil, fun _ => rfl, fun h => absurd huU h,
                fun z hz u0 heq => by simp at hz; rw [hz] at heq; cases heq⟩
            | @cons a c d hac r' ihr' =>
              intro ha_lt hdB hfirst hlt
              by_cases haU : a ∈ U_H
              · exact ⟨Sum.inr ⟨x', hx'H⟩, .nil, fun _ => rfl, fun h => absurd haU h,
                  fun z hz u0 heq => by simp at hz; rw [hz] at heq; cases heq⟩
              · have hc_lt : c < G.n := hlt c (List.mem_cons_of_mem _ r'.start_mem_support)
                obtain ⟨cK, wK, hcIn, hcOut, hwK⟩ := ihr' hc_lt hdB
                  (fun v hv => hfirst v (List.mem_cons_of_mem _ hv))
                  (fun v hv => hlt v (List.mem_cons_of_mem _ hv))
                have hadjK : K.Adj (Sum.inl ⟨a, ha_lt, haU⟩) cK := by
                  by_cases hcU : c ∈ U_H
                  · rw [hcIn hcU]
                    have hcd : c = d := hfirst c (List.mem_cons_of_mem _ r'.start_mem_support) hcU
                    exact ⟨c, hcd ▸ hdB, hac⟩
                  · rw [hcOut hcU]; exact hac
                refine ⟨Sum.inl ⟨a, ha_lt, haU⟩, .cons hadjK wK,
                  fun h => absurd h haU, fun _ => rfl, fun z hz u0 heq => ?_⟩
                rcases List.mem_cons.mp hz with rfl | hzw
                · have : u0.1 = a := congrArg Subtype.val (Sum.inl.inj heq.symm)
                  rw [this]; simp
                · exact List.mem_cons_of_mem _ (hwK z hzw u0 heq)
          have hs_lt : s < G.n := Finset.mem_range.mp (hS hs)
          obtain ⟨aK, wK, haIn, haOut, hwK⟩ := hlift q' hs_lt hu'B
            (fun v hv hvU => hq'_first v hv (Finset.mem_coe.mpr hvU)) hq'_lt
          have hstart_S : aK ∈ S_H := by
            by_cases hsU : s ∈ U_H
            · rw [haIn hsU]
              have hs_eq : s = u' := hq'_first s q'.start_mem_support (Finset.mem_coe.mpr hsU)
              exact ⟨s, Finset.mem_inter.mpr ⟨hs_eq ▸ hu'B, hs⟩⟩
            · rw [haOut hsU]; exact hs
          obtain ⟨z, hz_supp, hzW⟩ := hW_walk hstart_S rfl wK
          cases z with
          | inr y => exact absurd hzW (hno_inr y)
          | inl u0 =>
            have hu0_q' : u0.1 ∈ q'.support := hwK (Sum.inl u0) hz_supp u0 rfl
            have hu0_q : u0.1 ∈ q.support := q.support_bypass_subset_support (hq'_sub u0.1 hu0_q')
            have hu0_W0 : u0.1 ∈ W0 := Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr u0.2.1, u0.2.2⟩, u0.2.1, u0.2.2, hzW⟩
            exact ⟨u0.1, hu0_q, hu0_W0⟩
        -- Build the `< k`-separation `(A_sep, C_sep)` of `G` with `A_sep ∩ C_sep = W0`, `S ⊆ A_sep`, `U_H ⊆ C_sep`!
        let reachUH : Finset ℕ := (Finset.range G.n).filter fun v =>
          v ∈ W0 ∨ ∃ u ∈ U_H, ∃ q : G.adj.Walk u v, ∀ w ∈ q.support, w ∉ W0
        let C_sep : Finset ℕ := reachUH
        let A_sep : Finset ℕ := (Finset.range G.n \ C_sep) ∪ W0
        have hW0_sub_range : W0 ⊆ Finset.range G.n :=
          (Finset.filter_subset _ _).trans Finset.sdiff_subset
        have hsepAC : G.IsSeparation A_sep C_sep := by
          refine ⟨?_, ?_⟩
          · ext v; simp only [A_sep, C_sep, reachUH, Finset.mem_union, Finset.mem_sdiff,
              Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ((⟨h, _⟩ | h) | ⟨h, _⟩)
              · exact h
              · exact Finset.mem_range.mp (hW0_sub_range h)
              · exact h
            · intro hv
              by_cases hc : v ∈ C_sep
              · exact Or.inr (by simpa [C_sep, reachUH] using hc)
              · exact Or.inl (Or.inl ⟨hv, fun h => hc (by simpa [C_sep, reachUH] using h)⟩)
          · intro a ha c hc hadj
            have haA := (Finset.mem_sdiff.mp ha).1
            have ha_notC := (Finset.mem_sdiff.mp ha).2
            have hcC := (Finset.mem_sdiff.mp hc).1
            have hc_notA := (Finset.mem_sdiff.mp hc).2
            have ha_notW0 : a ∉ W0 := fun hw => ha_notC (Finset.mem_filter.mpr ⟨hW0_sub_range hw, Or.inl hw⟩)
            have hc_notW0 : c ∉ W0 := fun hw => hc_notA (Finset.mem_union_right _ hw)
            rcases (Finset.mem_filter.mp hcC).2 with hcW | ⟨u, huU, q, hq⟩
            · exact hc_notW0 hcW
            · have ha_lt : a < G.n := (hG.adj_lt hadj).1
              have hqa : ∀ w ∈ (q.concat hadj.symm).support, w ∉ W0 := by
                intro w hw
                rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw
                rcases hw with h | rfl
                · exact hq w h
                · exact ha_notW0
              exact ha_notC (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, Or.inr ⟨u, huU, q.concat hadj.symm, hqa⟩⟩)
        have hinter_eq : A_sep ∩ C_sep = W0 := by
          ext v; simp only [A_sep, C_sep, reachUH, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
          constructor
          · rintro ⟨(⟨_, hnc⟩ | hw), h1, h2⟩
            · exact absurd ⟨h1, h2⟩ hnc
            · exact hw
          · intro hw; exact ⟨Or.inr hw, hW0_sub_range hw, Or.inl hw⟩
        have hS_sub_A : S ⊆ A_sep := fun s hs => by
          by_cases hsW : s ∈ W0
          · exact Finset.mem_union_right _ hsW
          · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS hs, fun hsC => ?_⟩)
            rcases (Finset.mem_filter.mp hsC).2 with hsW' | ⟨u, huU, q, hq⟩
            · exact hsW hsW'
            · obtain ⟨w, hw_supp, hwW⟩ := hG_sep s hs u huU q.reverse
              exact hq w (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw_supp) hwW
        have hUH_sub_C : U_H ⊆ C_sep := fun u hu => by
          obtain ⟨x, hxH, huB⟩ := Finset.mem_biUnion.mp hu
          have hu_lt : u < G.n := (st.hB_ne x (hH_sub x hxH).1).2 u huB
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, ?_⟩
          by_cases huW : u ∈ W0
          · exact Or.inl huW
          · exact Or.inr ⟨u, hu, .nil, fun w hw => by simp at hw; rw [hw]; exact huW⟩
        have hW0_lt_k : (A_sep ∩ C_sep).card < k := by rw [hinter_eq]; omega
        let r0 : Fin N := ⟨r_start, by omega⟩
        exact st.hno_sep A_sep C_sep hsepAC hW0_lt_k hS_sub_A r0
          (fun c => hstrip r0 c le_rfl (by dsimp [r0]; omega))
          (fun c v hv => hUH_sub_C (Finset.mem_biUnion.mpr
            ⟨(r0, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by dsimp [r0]; omega⟩, hv⟩))
      -- Step 5: Apply Menger between `S_H` and `W` in `K` to get `t` disjoint paths ending at every `w ∈ W`!
      have hSW_sep_ge : ∀ W' : Set V,
          (∀ P : GraphMinor.PathFromTo K S_H W, ∃ z ∈ P.walk.support, z ∈ W') → t ≤ W'.ncard := by
        intro W' hW'
        refine hW_min W' fun P => ?_
        obtain ⟨w, hw_supp, hwW⟩ := hW_sep P
        let pt := P.walk.takeUntil w hw_supp
        have hpt_path : pt.IsPath := P.isPath.takeUntil hw_supp
        obtain ⟨z, hz_supp, hzW'⟩ := hW' ⟨P.first, w, pt, hpt_path, P.first_mem, hwW⟩
        exact ⟨z, SimpleGraph.Walk.support_takeUntil_subset_support P.walk hw_supp hz_supp, hzW'⟩
      obtain ⟨Q_K, hQ_K_disj⟩ := GraphMinor.Menger.exists_disjointPaths K S_H W hV_fin t hSW_sep_ge
      have htrimQ : ∀ i : Fin t, ∃ (w : V) (q : K.Walk (Q_K i).first w),
          w ∈ W ∧ q.IsPath ∧ (∀ z ∈ q.support, z ∈ (Q_K i).walk.support) ∧
          (∀ z ∈ q.support, z ∈ W → z = w) := fun i =>
        walk_prefix_to_first_hit (Q_K i).walk (Q_K i).isPath (Q_K i).last_mem
      choose wEnd qK hwEnd_W hqK_path hqK_sub hqK_first using htrimQ
      have hwEnd_inj : Function.Injective wEnd := fun i j heq => by
        by_contra hne
        exact Set.disjoint_left.mp (hQ_K_disj hne)
          (hqK_sub i _ (qK i).end_mem_support)
          (heq ▸ hqK_sub j _ (qK j).end_mem_support)
      have hwEnd_surj : ∀ z ∈ W, ∃ i : Fin t, wEnd i = z := by
        intro z hzW
        have himg : Finset.univ.image wEnd = Wfin := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
            exact Set.mem_toFinset.mpr (hwEnd_W i)
          · rw [Finset.card_image_of_injective _ hwEnd_inj, Finset.card_univ, Fintype.card_fin]
            have : Wfin.card = W.ncard := by rw [← Set.ncard_coe_finset]; simp [Wfin]
            omega
        have hz_img : z ∈ Finset.univ.image wEnd := himg.symm ▸ Set.mem_toFinset.mpr hzW
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hz_img
        exact ⟨i, hi⟩
      -- Define `R_S` (vertices reachable from `S_H \ W` in `K - W`) and its `G`-projection `RS_G`.
      let R_S : Set V := {z | z ∉ W ∧ ∃ a ∈ S_H, a ∉ W ∧ ∃ p : K.Walk a z, ∀ y ∈ p.support, y ∉ W}
      have hRS_noT : ∀ z ∈ R_S, ¬ z.isRight := fun z ⟨_, a, haS, _, p, hp⟩ hzT => by
        obtain ⟨y, hy_supp, hyW⟩ := hW_walk haS hzT p
        exact hp y hy_supp hyW
      have hqK_prev_RS : ∀ (i : Fin t) (z : V), z ∈ (qK i).support → z ≠ wEnd i → z ∈ R_S := by
        intro i z hz_supp hne
        have hz_notW : z ∉ W := fun hw => hne (hqK_first i z hz_supp hw)
        have hstart_notW : (Q_K i).first ∉ W := fun hw => by
          have heq : (Q_K i).first = wEnd i := hqK_first i _ (qK i).start_mem_support hw
          have hpath_eq_nil : ∀ {a b : V} (p : K.Walk a b), p.IsPath → a = b → p.support = [a] := by
            intro a b p hp hab
            cases p with
            | nil => rfl
            | @cons _ c _ _ r =>
              have hnd := hp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
              exact absurd (hab ▸ r.end_mem_support) hnd.1
          have hsupp1 : (qK i).support = [(Q_K i).first] := hpath_eq_nil (qK i) (hqK_path i) heq
          rw [hsupp1, List.mem_singleton] at hz_supp
          exact hne (hz_supp.trans heq)
        let pref := (qK i).takeUntil z hz_supp
        refine ⟨hz_notW, (Q_K i).first, (Q_K i).first_mem, hstart_notW, pref, fun y hy hyW => ?_⟩
        have hy_q : y ∈ (qK i).support := SimpleGraph.Walk.support_takeUntil_subset_support (qK i) hz_supp hy
        have hy_end : y = wEnd i := hqK_first i y hy_q hyW
        subst hy_end
        have hnot_end : ∀ {a b : V} (r : K.Walk a b) (hr : r.IsPath) {u : V}
            (hu : u ∈ r.support), u ≠ b → b ∉ (r.takeUntil u hu).support := by
          intro a b r
          induction r with
          | nil => intro _ u hu hne; simp at hu; exact absurd hu hne
          | @cons a c b hac r' ihr' =>
            intro hr u hu hne
            have hr'_path : r'.IsPath := (SimpleGraph.Walk.cons_isPath_iff hac r').mp hr |>.1
            have ha_notr' : a ∉ r'.support := (SimpleGraph.Walk.cons_isPath_iff hac r').mp hr |>.2
            by_cases hua : u = a
            · subst hua
              simp [SimpleGraph.Walk.takeUntil, hne.symm]
            · have hu' : u ∈ r'.support := (List.mem_cons.mp hu).resolve_left hua
              simp only [SimpleGraph.Walk.takeUntil, show a ≠ u from Ne.symm hua, ↓reduceDIte,
                SimpleGraph.Walk.support_cons, List.mem_cons]
              rintro (rfl | hmem)
              · exact ha_notr' r'.end_mem_support
              · exact ihr' hr'_path hu' hne hmem
        exact hnot_end (qK i) (hqK_path i) hz_supp hne hy
      let RS_G : Finset ℕ := (Finset.range G.n \ U_H).filter fun v =>
        ∃ (hlt : v < G.n) (hnot : v ∉ U_H), Sum.inl ⟨v, hlt, hnot⟩ ∈ R_S
      have hRS_G_edge : ∀ u ∈ RS_G, ∀ v < G.n, G.adj.Adj u v →
          v ∈ RS_G ∨ v ∈ W0 ∨ ∃ x ∈ W1, v ∈ st.B x := by
        intro u hu v hv_lt hadj
        obtain ⟨hu_lt, hu_notU, hu_RS⟩ := (Finset.mem_filter.mp hu).2
        rcases hu_RS with ⟨_, a, haS, ha_notW, p, hp⟩
        by_cases hvU : v ∈ U_H
        · obtain ⟨x, hxH, hvB⟩ := Finset.mem_biUnion.mp hvU
          refine Or.inr (Or.inr ⟨x, Finset.mem_filter.mpr ⟨hxH, hxH, ?_⟩, hvB⟩)
          by_contra hx_notW
          have hadjK : K.Adj (Sum.inl ⟨u, hu_lt, hu_notU⟩) (Sum.inr ⟨x, hxH⟩) := ⟨v, hvB, hadj⟩
          have hp' : ∀ y ∈ (p.concat hadjK).support, y ∉ W := fun y hy => by
            rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
            rcases hy with h | rfl
            · exact hp y h
            · exact hx_notW
          exact hRS_noT (Sum.inr ⟨x, hxH⟩) ⟨hx_notW, a, haS, ha_notW, p.concat hadjK, hp'⟩ rfl
        · by_cases hvW : Sum.inl ⟨v, hv_lt, hvU⟩ ∈ W
          · exact Or.inr (Or.inl (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hvU⟩, hv_lt, hvU, hvW⟩))
          · left
            have hadjK : K.Adj (Sum.inl ⟨u, hu_lt, hu_notU⟩) (Sum.inl ⟨v, hv_lt, hvU⟩) := hadj
            have hp' : ∀ y ∈ (p.concat hadjK).support, y ∉ W := fun y hy => by
              rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hy
              rcases hy with h | rfl
              · exact hp y h
              · exact hvW
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hvU⟩, hv_lt, hvU,
                hvW, a, haS, ha_notW, p.concat hadjK, hp'⟩
      -- Uncontract the `t` paths for every `w ∈ W0` and every `x ∈ W1`!
      have hwalk_cast : ∀ {a b₁ b₂ : V} (h : b₁ = b₂) (w : K.Walk a b₁),
          (h ▸ w).support = w.support ∧ ((h ▸ w).IsPath ↔ w.IsPath) := by
        intro a b₁ b₂ h w; subst h; exact ⟨rfl, Iff.rfl⟩
      have hidxW_ex : ∀ z ∈ W, ∃ i : Fin t, wEnd i = z := hwEnd_surj
      have hq0_ex : ∀ w : ℕ, w ∈ W0 →
          ∃ (q : Finset ℕ) (s : ℕ) (i : Fin t),
            (∃ hlt hnot, wEnd i = Sum.inl ⟨w, hlt, hnot⟩) ∧
            s ∈ S ∧ s ∈ q ∧ w ∈ q ∧
            (∀ v ∈ q, v = w ∨ v ∈ RS_G) ∧
            (∀ v ∈ q, ∃ hlt hnot, Sum.inl ⟨v, hlt, hnot⟩ ∈ (qK i).support) ∧
            G.IsConnectedSet (q : Set ℕ) := by
        intro w hw
        obtain ⟨hlt, hnot, hwW⟩ := (Finset.mem_filter.mp hw).2
        obtain ⟨i, hi⟩ := hidxW_ex (Sum.inl ⟨w, hlt, hnot⟩) hwW
        have hqK_left : ∀ z ∈ (qK i).support, ¬ z.isRight := fun z hz => by
          by_cases hze : z = wEnd i
          · rw [hze, hi]; simp
          · exact hRS_noT z (hqK_prev_RS i z hz hze)
        have hstart_S : ∃ u, (Q_K i).first = Sum.inl u ∧ u.1 ∈ S := by
          cases hf : (Q_K i).first with
          | inl u => have := (Q_K i).first_mem; rw [hf] at this; exact ⟨u, rfl, this⟩
          | inr y => exact absurd rfl (hqK_left (Sum.inr y) (hf ▸ (qK i).start_mem_support))
        let qK' : K.Walk (Q_K i).first (Sum.inl ⟨w, hlt, hnot⟩) := hi ▸ qK i
        have hsupp_eq : qK'.support = (qK i).support := (hwalk_cast hi (qK i)).1
        obtain ⟨q, s, hsS, hsq, hwq, hq_in, hq_conn⟩ :=
          uncontract_path_to_real (S := S) K (fun _ _ => Iff.rfl) qK' hstart_S
            (fun z hz => hqK_left z (hsupp_eq ▸ hz))
        refine ⟨q, s, i, ⟨hlt, hnot, hi⟩, hsS, hsq, hwq, fun v hv => ?_, fun v hv => ?_, hq_conn⟩
        · obtain ⟨hv_lt, hv_notU, hv_supp⟩ := hq_in v hv
          rw [hsupp_eq] at hv_supp
          by_cases hvw : v = w
          · exact Or.inl hvw
          · right
            have hne_end : Sum.inl ⟨v, hv_lt, hv_notU⟩ ≠ wEnd i := fun h => by
              rw [hi] at h; exact hvw (congrArg Subtype.val (Sum.inl.inj h))
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hv_notU⟩, hv_lt, hv_notU,
                hqK_prev_RS i _ hv_supp hne_end⟩
        · obtain ⟨hv_lt, hv_notU, hv_supp⟩ := hq_in v hv
          exact ⟨hv_lt, hv_notU, hsupp_eq ▸ hv_supp⟩
      have hq1_ex : ∀ x : Fin N × Fin N, x ∈ W1 →
          ∃ (q : Finset ℕ) (u_end : ℕ) (s : ℕ) (i : Fin t),
            (∃ hxH, wEnd i = Sum.inr ⟨x, hxH⟩) ∧
            u_end ∈ st.B x ∧ u_end ∈ q ∧ s ∈ S ∧ s ∈ q ∧
            (∀ v ∈ q, v = u_end ∨ v ∈ RS_G) ∧
            (∀ v ∈ q, v ≠ u_end → ∃ hlt hnot, Sum.inl ⟨v, hlt, hnot⟩ ∈ (qK i).support) ∧
            G.IsConnectedSet (q : Set ℕ) := by
        intro x hx
        obtain ⟨hxH, hxW⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨i, hi⟩ := hidxW_ex (Sum.inr ⟨x, hxH⟩) hxW
        have hqK_first_r : ∀ z ∈ (qK i).support, z.isRight → z = Sum.inr ⟨x, hxH⟩ := fun z hz hzr => by
          by_contra hne
          have hne' : z ≠ wEnd i := by rw [hi]; exact hne
          exact hRS_noT z (hqK_prev_RS i z hz hne') hzr
        let qK' : K.Walk (Q_K i).first (Sum.inr ⟨x, hxH⟩) := hi ▸ qK i
        have hsupp_eq : qK'.support = (qK i).support := (hwalk_cast hi (qK i)).1
        have hpath' : qK'.IsPath := (hwalk_cast hi (qK i)).2.mpr (hqK_path i)
        obtain ⟨ql, u_end, hql_path, huB, hu_ql, ⟨s, hsS, hs_ql⟩, hql_out⟩ :=
          uncontract_path_to_strip (S := S)
            (fun y hy v hv => Finset.mem_biUnion.mpr ⟨y, hy, hv⟩)
            (fun y hy => (st.hB_ne y (hH_sub y hy).1).2)
            K (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
            qK' hpath'
            ⟨fun u hu => by have := (Q_K i).first_mem; rw [hu] at this; exact this,
             fun y hy => by have := (Q_K i).first_mem; rw [hy] at this; exact this⟩
            (fun z hz => hqK_first_r z (hsupp_eq ▸ hz))
        refine ⟨ql.toFinset, u_end, s, i, ⟨hxH, hi⟩, huB, List.mem_toFinset.mpr hu_ql,
          hsS, List.mem_toFinset.mpr hs_ql, fun v hv => ?_, fun v hv hne => ?_,
          isConnectedSet_of_simplePath hql_path⟩
        · by_cases hvu : v = u_end
          · exact Or.inl hvu
          · right
            obtain ⟨hv_lt, hv_notU, hv_supp⟩ := hql_out v (List.mem_toFinset.mp hv) hvu
            rw [hsupp_eq] at hv_supp
            have hne_end : Sum.inl ⟨v, hv_lt, hv_notU⟩ ≠ wEnd i := by rw [hi]; simp
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv_lt, hv_notU⟩, hv_lt, hv_notU,
                hqK_prev_RS i _ hv_supp hne_end⟩
        · obtain ⟨hv_lt, hv_notU, hv_supp⟩ := hql_out v (List.mem_toFinset.mp hv) hne
          exact ⟨hv_lt, hv_notU, hsupp_eq ▸ hv_supp⟩
      let q0 (w : ℕ) : Finset ℕ := if hw : w ∈ W0 then (hq0_ex w hw).choose else ∅
      let q1 (x : Fin N × Fin N) : Finset ℕ := if hx : x ∈ W1 then (hq1_ex x hx).choose else ∅
      -- Key disjointness between all `RS_G`-parts of `q0 w` (`w ∈ W0`) and `q1 x` (`x ∈ W1`)!
      have hq0_spec : ∀ w (hw : w ∈ W0),
          ∃ (s : ℕ) (i : Fin t),
            (∃ hlt hnot, wEnd i = Sum.inl ⟨w, hlt, hnot⟩) ∧
            s ∈ S ∧ s ∈ q0 w ∧ w ∈ q0 w ∧
            (∀ v ∈ q0 w, v = w ∨ v ∈ RS_G) ∧
            (∀ v ∈ q0 w, ∃ hlt hnot, Sum.inl ⟨v, hlt, hnot⟩ ∈ (qK i).support) ∧
            G.IsConnectedSet (q0 w : Set ℕ) := fun w hw => by
        simp only [q0, hw, ↓reduceDIte]; exact (hq0_ex w hw).choose_spec
      have hq1_spec : ∀ x (hx : x ∈ W1),
          ∃ (u_end : ℕ) (s : ℕ) (i : Fin t),
            (∃ hxH, wEnd i = Sum.inr ⟨x, hxH⟩) ∧
            u_end ∈ st.B x ∧ u_end ∈ q1 x ∧ s ∈ S ∧ s ∈ q1 x ∧
            (∀ v ∈ q1 x, v = u_end ∨ v ∈ RS_G) ∧
            (∀ v ∈ q1 x, v ≠ u_end → ∃ hlt hnot, Sum.inl ⟨v, hlt, hnot⟩ ∈ (qK i).support) ∧
            G.IsConnectedSet (q1 x : Set ℕ) := fun x hx => by
        simp only [q1, hx, ↓reduceDIte]; exact (hq1_ex x hx).choose_spec
      -- Step 6: Build the strictly smaller state `st' : HLMR28State G S N k`!
      let β0 : Finset (Fin N × Fin N) := st.J_sub.filter fun y => (st.B y ∩ W0).Nonempty
      have hβ0_disj_W1 : Disjoint β0 W1 := Finset.disjoint_left.mpr fun x hx0 hx1 => by
        obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hx0).2
        rcases Finset.mem_inter.mp hw with ⟨hwB, hwW0⟩
        have hw_notU : w ∉ U_H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwW0).1).2
        exact hw_notU (Finset.mem_biUnion.mpr ⟨x, (Finset.mem_filter.mp hx1).1, hwB⟩)
      let β' : Finset (Fin N × Fin N) := β0 ∪ W1
      have hW1_sub_J : W1 ⊆ st.J_sub := fun x hx => (hH_sub x (Finset.mem_filter.mp hx).1).1
      have hβ'_card : β'.card < k := by
        have hβ0_le : β0.card ≤ W0.card := by
          have hex : ∀ y ∈ β0, ∃ w ∈ W0, w ∈ st.B y := fun y hy => by
            obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hy).2
            exact ⟨w, (Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).1⟩
          let pickW (y : Fin N × Fin N) : ℕ := if hy : y ∈ β0 then (hex y hy).choose else 0
          have hpick_mem : ∀ y (hy : y ∈ β0), pickW y ∈ W0 ∧ pickW y ∈ st.B y := fun y hy => by
            simp only [pickW, hy, ↓reduceDIte]; exact (hex y hy).choose_spec
          have hpick_inj : Set.InjOn pickW (β0 : Set (Fin N × Fin N)) := fun y₁ hy₁ y₂ hy₂ heq => by
            by_contra hne
            exact Finset.disjoint_left.mp
              (st.hB_disj y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1 hne)
              (hpick_mem y₁ hy₁).2 (heq ▸ (hpick_mem y₂ hy₂).2)
          calc β0.card = (β0.image pickW).card := (Finset.card_image_of_injOn hpick_inj).symm
            _ ≤ W0.card := Finset.card_le_card fun w hw => by
              rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; exact (hpick_mem y hy).1
        rw [Finset.card_union_of_disjoint hβ0_disj_W1]; omega
      let J_sub' : Finset (Fin N × Fin N) :=
        st.J_sub.filter fun y => y ∈ β' ∨ (y ∉ st.β ∧ Disjoint (st.B y) (RS_G ∪ W0))
      let B' : (Fin N × Fin N) → Finset ℕ := fun y =>
        if y ∈ W1 then st.B y ∪ q1 y
        else if y ∈ β0 then (st.B y \ RS_G) ∪ (st.B y ∩ W0).biUnion q0
        else st.B y
      -- Helper: any vertex `v ∈ RS_G` belongs to `B' y` ONLY via `q1 y` (if `y ∈ W1`) or `q0 w` (if `y ∈ β0`, `w ∈ B y ∩ W0`).
      have hB'_in_RS : ∀ y ∈ J_sub', ∀ v ∈ B' y, v ∈ RS_G →
          (∃ (hy1 : y ∈ W1) (u_end s : ℕ) (i : Fin t),
            (∃ hxH, wEnd i = Sum.inr ⟨y, hxH⟩) ∧ v ∈ q1 y ∧ v ≠ u_end ∧
            ∃ hlt hnot, Sum.inl ⟨v, hlt, hnot⟩ ∈ (qK i).support) ∨
          (∃ (hy0 : y ∈ β0) (w : ℕ) (hw : w ∈ st.B y ∩ W0) (s : ℕ) (i : Fin t),
            (∃ hlt hnot, wEnd i = Sum.inl ⟨w, hlt, hnot⟩) ∧ v ∈ q0 w ∧
            ∃ hlt hnot, Sum.inl ⟨v, hlt, hnot⟩ ∈ (qK i).support) := by
        intro y hyJ v hvB hvRS
        dsimp only [B'] at hvB
        split_ifs at hvB with hy1 hy0
        · rcases Finset.mem_union.mp hvB with hvBy | hvq
          · exfalso
            have hvU : v ∈ U_H := Finset.mem_biUnion.mpr ⟨y, (Finset.mem_filter.mp hy1).1, hvBy⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvRS).1).2 hvU
          · obtain ⟨u_end, s, i, hi, huB, _, _, _, _, hq_out, _⟩ := hq1_spec y hy1
            have hne_u : v ≠ u_end := fun h =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvRS).1).2
                (Finset.mem_biUnion.mpr ⟨y, (Finset.mem_filter.mp hy1).1, h ▸ huB⟩)
            exact Or.inl ⟨hy1, u_end, s, i, hi, hvq, hne_u, hq_out v hvq hne_u⟩
        · rcases Finset.mem_union.mp hvB with hvsd | hvbi
          · exact absurd hvRS (Finset.mem_sdiff.mp hvsd).2
          · obtain ⟨w, hw, hvq⟩ := Finset.mem_biUnion.mp hvbi
            obtain ⟨s, i, hi, _, _, _, _, hq_in, _⟩ := hq0_spec w (Finset.mem_inter.mp hw).2
            exact Or.inr ⟨hy0, w, hw, s, i, hi, hvq, hq_in v hvq⟩
        · exfalso
          rcases (Finset.mem_filter.mp hyJ).2 with hyβ' | ⟨_, hdisj⟩
          · rcases Finset.mem_union.mp hyβ' with h0 | h1
            · exact hy0 h0
            · exact hy1 h1
          · exact Finset.disjoint_left.mp hdisj hvB (Finset.mem_union_left _ hvRS)
      have hB'_not_RS : ∀ y ∈ J_sub', ∀ v ∈ B' y, v ∉ RS_G → v ∈ st.B y := by
        intro y _ v hvB hv_notRS
        dsimp only [B'] at hvB
        split_ifs at hvB with hy1 hy0
        · rcases Finset.mem_union.mp hvB with hvBy | hvq
          · exact hvBy
          · obtain ⟨u_end, _, _, _, huB, _, _, _, hq_or, _, _⟩ := hq1_spec y hy1
            rcases hq_or v hvq with rfl | hvRS
            · exact huB
            · exact absurd hvRS hv_notRS
        · rcases Finset.mem_union.mp hvB with hvsd | hvbi
          · exact (Finset.mem_sdiff.mp hvsd).1
          · obtain ⟨w, hw, hvq⟩ := Finset.mem_biUnion.mp hvbi
            obtain ⟨_, _, _, _, _, _, hq_or, _, _⟩ := hq0_spec w (Finset.mem_inter.mp hw).2
            rcases hq_or v hvq with rfl | hvRS
            · exact (Finset.mem_inter.mp hw).1
            · exact absurd hvRS hv_notRS
        · exact hvB
      have hRS_sub_range : ∀ v ∈ RS_G, v < G.n := fun v hv =>
        Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
      -- Construct `st' : HLMR28State G S N k`.
      let st' : HLMR28State G S N k := {
        J_sub := J_sub'
        β := β'
        B := B'
        hβ_sub := fun y hy => Finset.mem_filter.mpr ⟨by
          rcases Finset.mem_union.mp hy with h0 | h1
          · exact (Finset.mem_filter.mp h0).1
          · exact hW1_sub_J h1, Or.inl hy⟩
        hβ_card := hβ'_card
        hbd := fun z hzJ y hadj hz_notβ' => by
          have hz_J : z ∈ st.J_sub := (Finset.mem_filter.mp hzJ).1
          have hz_notβ0 : z ∉ β0 := fun h => hz_notβ' (Finset.mem_union_left _ h)
          have hz_notW1 : z ∉ W1 := fun h => hz_notβ' (Finset.mem_union_right _ h)
          have hz_prop : z ∉ st.β ∧ Disjoint (st.B z) (RS_G ∪ W0) :=
            (Finset.mem_filter.mp hzJ).2.resolve_left hz_notβ'
          have hy_J : y ∈ st.J_sub := st.hbd z hz_J y hadj hz_prop.1
          refine Finset.mem_filter.mpr ⟨hy_J, ?_⟩
          by_cases hyβ' : y ∈ β'
          · exact Or.inl hyβ'
          · right
            have hy_notβ0 : y ∉ β0 := fun h => hyβ' (Finset.mem_union_left _ h)
            have hy_notW1 : y ∉ W1 := fun h => hyβ' (Finset.mem_union_right _ h)
            have hy_disj_W0 : Disjoint (st.B y) W0 := Finset.disjoint_left.mpr fun w hwB hwW0 =>
              hy_notβ0 (Finset.mem_filter.mpr ⟨hy_J, ⟨w, Finset.mem_inter.mpr ⟨hwB, hwW0⟩⟩⟩)
            obtain ⟨u, huB, v, hvB, huv⟩ := st.hB_edge z hz_J y hy_J hadj (Or.inl hz_prop.1)
            -- `v ∉ RS_G`: otherwise `u` (adjacent to `v ∈ RS_G`) would be in `RS_G ∪ W0` or `B(W1)`!
            have hv_notRS : v ∉ RS_G := fun hvRS => by
              have hu_lt : u < G.n := (st.hB_ne z hz_J).2 u huB
              rcases hRS_G_edge v hvRS u hu_lt huv.symm with huRS | huW0 | ⟨x, hxW1, huBx⟩
              · exact Finset.disjoint_left.mp hz_prop.2 huB (Finset.mem_union_left _ huRS)
              · exact Finset.disjoint_left.mp hz_prop.2 huB (Finset.mem_union_right _ huW0)
              · have hzx : z = x := by
                  by_contra hne
                  exact Finset.disjoint_left.mp (st.hB_disj z hz_J x (hW1_sub_J hxW1) hne) huB huBx
                exact hz_notW1 (hzx ▸ hxW1)
            -- Show `y ∉ st.β`: if `y ∈ st.β`, `v` reaches some `s ∈ S ∩ B y` inside `B y`;
            -- `y ∉ H_set` (since `H_set` avoids `st.β`), so `B y` avoids `U_H` and `W0`, forcing `s ∈ RS_G`
            -- and walking back to `v ∈ RS_G`, contradiction!
            have hy_notβ : y ∉ st.β := fun hyβ => by
              obtain ⟨s, hsS, hsB, ⟨p⟩⟩ := st.hB_bd_S y hyβ v hvB
              have hy_notH : y ∉ H_set := fun h => (hH_sub y h).2 hyβ
              have hBy_notU : ∀ a ∈ st.B y, a ∉ U_H := fun a haB haU => by
                obtain ⟨x, hxH, haBx⟩ := Finset.mem_biUnion.mp haU
                have hne : y ≠ x := fun h => hy_notH (h ▸ hxH)
                exact Finset.disjoint_left.mp (st.hB_disj y hy_J x (hH_sub x hxH).1 hne) haB haBx
              have hs_lt : s < G.n := (st.hB_ne y hy_J).2 s hsB
              have hs_notU : s ∉ U_H := hBy_notU s hsB
              have hs_notW0 : s ∉ W0 := fun hw => Finset.disjoint_left.mp hy_disj_W0 hsB hw
              have hs_notW : Sum.inl ⟨s, hs_lt, hs_notU⟩ ∉ W := fun hw =>
                hs_notW0 (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hs_lt, hs_notU⟩, hs_lt, hs_notU, hw⟩)
              have hs_RS : s ∈ RS_G := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hs_lt, hs_notU⟩, hs_lt, hs_notU,
                  hs_notW, Sum.inl ⟨s, hs_lt, hs_notU⟩, hsS, hs_notW, .nil,
                  fun z hz => by simp at hz; rw [hz]; exact hs_notW⟩
              -- Walk along `p.reverse` from `s` to `v` inside `B y`: every vertex stays in `RS_G`!
              have hwalk_RS : ∀ {a b : {x // x ∈ (st.B y : Set ℕ)}}
                  (r : (G.adj.induce (st.B y : Set ℕ)).Walk a b), a.1 ∈ RS_G → b.1 ∈ RS_G := by
                intro a b r
                induction r with
                | nil => exact id
                | @cons a c d hac r' ihr' =>
                  intro haRS
                  apply ihr'
                  have hcB : c.1 ∈ st.B y := Finset.mem_coe.mp c.2
                  rcases hRS_G_edge a.1 haRS c.1 ((st.hB_ne y hy_J).2 c.1 hcB) hac with hcRS | hcW0 | ⟨x, hxW1, hcBx⟩
                  · exact hcRS
                  · exact absurd hcW0 (Finset.disjoint_left.mp hy_disj_W0 hcB)
                  · exact absurd (Finset.mem_biUnion.mpr ⟨x, (Finset.mem_filter.mp hxW1).1, hcBx⟩)
                      (hBy_notU c.1 hcB)
              exact hv_notRS (hwalk_RS p.reverse hs_RS)
            -- Now `st.B y` is connected, avoids `W0`, and contains `v ∉ RS_G`, so `st.B y` avoids `RS_G`!
            refine ⟨hy_notβ, Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun a haB haRS => ?_, hy_disj_W0⟩⟩
            by_cases hyH : y ∈ H_set
            · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp haRS).1).2
                (Finset.mem_biUnion.mpr ⟨y, hyH, haB⟩)
            · have hBy_notU : ∀ b ∈ st.B y, b ∉ U_H := fun b hbB hbU => by
                obtain ⟨x, hxH, hbBx⟩ := Finset.mem_biUnion.mp hbU
                have hne : y ≠ x := fun h => hyH (h ▸ hxH)
                exact Finset.disjoint_left.mp (st.hB_disj y hy_J x (hH_sub x hxH).1 hne) hbB hbBx
              obtain ⟨p⟩ := (st.hB_conn y hy_J hy_notβ).preconnected
                ⟨a, Finset.mem_coe.mpr haB⟩ ⟨v, Finset.mem_coe.mpr hvB⟩
              have hwalk_RS : ∀ {c d : {x // x ∈ (st.B y : Set ℕ)}}
                  (r : (G.adj.induce (st.B y : Set ℕ)).Walk c d), c.1 ∈ RS_G → d.1 ∈ RS_G := by
                intro c d r
                induction r with
                | nil => exact id
                | @cons c e f hce r' ihr' =>
                  intro hcRS
                  apply ihr'
                  have heB : e.1 ∈ st.B y := Finset.mem_coe.mp e.2
                  rcases hRS_G_edge c.1 hcRS e.1 ((st.hB_ne y hy_J).2 e.1 heB) hce with heRS | heW0 | ⟨x, hxW1, heBx⟩
                  · exact heRS
                  · exact absurd heW0 (Finset.disjoint_left.mp hy_disj_W0 heB)
                  · exact absurd (Finset.mem_biUnion.mpr ⟨x, (Finset.mem_filter.mp hxW1).1, heBx⟩)
                      (hBy_notU e.1 heB)
              exact hv_notRS (hwalk_RS p haRS)
        hrow0 := by
          -- `H_set` has `L = k` rows, and `W1.card ≤ t < k`, so some row `r₁` of `H_set` avoids `W1`!
          let hitRows : Finset (Fin L) :=
            W1.attach.image fun x =>
              ⟨x.1.1.1 - r_start, by
                have hf := (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2; omega⟩
          have hlt : hitRows.card < (Finset.univ : Finset (Fin L)).card := by
            have h1 : hitRows.card ≤ W1.card := by
              calc hitRows.card ≤ W1.attach.card := Finset.card_image_le
                _ = W1.card := Finset.card_attach
            rw [Finset.card_univ, Fintype.card_fin]; dsimp [L]; omega
          obtain ⟨dr, _, hdr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          let r1 : Fin N := ⟨r_start + dr.1, by omega⟩
          refine ⟨r1, fun c => ?_⟩
          have hr1_H : (r1, c) ∈ H_set := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp [r1]; omega, by dsimp [r1]; omega⟩
          have hr1_notW1 : (r1, c) ∉ W1 := fun h =>
            hdr (Finset.mem_image.mpr ⟨⟨(r1, c), h⟩, Finset.mem_attach _ _,
              Fin.ext (by dsimp [r1]; omega)⟩)
          have hr1_disj : Disjoint (st.B (r1, c)) (RS_G ∪ W0) :=
            Finset.disjoint_left.mpr fun v hvB hvRW => by
              have hvU : v ∈ U_H := Finset.mem_biUnion.mpr ⟨(r1, c), hr1_H, hvB⟩
              rcases Finset.mem_union.mp hvRW with hvRS | hvW0
              · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvRS).1).2 hvU
              · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvW0).1).2 hvU
          have hr1_notβ0 : (r1, c) ∉ β0 := fun h => by
            obtain ⟨w, hw⟩ := (Finset.mem_filter.mp h).2
            exact Finset.disjoint_left.mp hr1_disj (Finset.mem_inter.mp hw).1
              (Finset.mem_union_right _ (Finset.mem_inter.mp hw).2)
          have hr1_notβ' : (r1, c) ∉ β' := fun h =>
            (Finset.mem_union.mp h).elim hr1_notβ0 hr1_notW1
          exact ⟨Finset.mem_filter.mpr ⟨(hH_sub _ hr1_H).1, Or.inr ⟨(hH_sub _ hr1_H).2, hr1_disj⟩⟩, hr1_notβ'⟩
        hB_ne := fun y hyJ => by
          have hy_J := (Finset.mem_filter.mp hyJ).1
          refine ⟨?_, ?_⟩
          · dsimp only [B']
            split_ifs with hy1 hy0
            · obtain ⟨v, hv⟩ := (st.hB_ne y hy_J).1
              exact ⟨v, Finset.mem_union_left _ hv⟩
            · obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hy0).2
              have hw_notRS : w ∉ RS_G := fun hRS => by
                obtain ⟨_, _, hwW⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
                obtain ⟨_, _, hw_notW, _⟩ := (Finset.mem_filter.mp hRS).2
                exact hw_notW hwW
              exact ⟨w, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).1, hw_notRS⟩)⟩
            · exact (st.hB_ne y hy_J).1
          · intro v hvB
            by_cases hvRS : v ∈ RS_G
            · exact hRS_sub_range v hvRS
            · exact (st.hB_ne y hy_J).2 v (hB'_not_RS y hyJ v hvB hvRS)
        hB_disj := fun x hxJ y hyJ hne => Finset.disjoint_left.mpr fun v hvx hvy => by
          by_cases hvRS : v ∈ RS_G
          · -- Both `x` and `y` own `v ∈ RS_G` via some `qK i₁` and `qK i₂`; by disjointness of `Q_K`, `i₁ = i₂`!
            rcases hB'_in_RS x hxJ v hvx hvRS with
              ⟨hx1, _, _, i₁, ⟨hxH, hi₁⟩, _, _, hlt₁, hnot₁, hs₁⟩ |
              ⟨hx0, w₁, hw₁, _, i₁, ⟨hw1_lt, hw1_notU, hi₁⟩, _, hlt₁, hnot₁, hs₁⟩ <;>
            rcases hB'_in_RS y hyJ v hvy hvRS with
              ⟨hy1, _, _, i₂, ⟨hyH, hi₂⟩, _, _, hlt₂, hnot₂, hs₂⟩ |
              ⟨hy0, w₂, hw₂, _, i₂, ⟨hw2_lt, hw2_notU, hi₂⟩, _, hlt₂, hnot₂, hs₂⟩
            · have hi : i₁ = i₂ := by
                by_contra hnei
                exact Set.disjoint_left.mp (hQ_K_disj hnei) (hqK_sub i₁ _ hs₁) (hqK_sub i₂ _ hs₂)
              have heq := hi₁.symm.trans (hi ▸ hi₂)
              exact hne (congrArg Subtype.val (Sum.inr.inj heq))
            · have hi : i₁ = i₂ := by
                by_contra hnei
                exact Set.disjoint_left.mp (hQ_K_disj hnei) (hqK_sub i₁ _ hs₁) (hqK_sub i₂ _ hs₂)
              have heq := hi₁.symm.trans (hi ▸ hi₂); cases heq
            · have hi : i₁ = i₂ := by
                by_contra hnei
                exact Set.disjoint_left.mp (hQ_K_disj hnei) (hqK_sub i₁ _ hs₁) (hqK_sub i₂ _ hs₂)
              have heq := hi₁.symm.trans (hi ▸ hi₂); cases heq
            · have hi : i₁ = i₂ := by
                by_contra hnei
                exact Set.disjoint_left.mp (hQ_K_disj hnei) (hqK_sub i₁ _ hs₁) (hqK_sub i₂ _ hs₂)
              have hw_eq : w₁ = w₂ := congrArg Subtype.val (Sum.inl.inj (hi₁.symm.trans (hi ▸ hi₂)))
              exact Finset.disjoint_left.mp
                (st.hB_disj x (Finset.mem_filter.mp hxJ).1 y (Finset.mem_filter.mp hyJ).1 hne)
                (Finset.mem_inter.mp hw₁).1 (hw_eq ▸ (Finset.mem_inter.mp hw₂).1)
          · exact Finset.disjoint_left.mp
              (st.hB_disj x (Finset.mem_filter.mp hxJ).1 y (Finset.mem_filter.mp hyJ).1 hne)
              (hB'_not_RS x hxJ v hvx hvRS) (hB'_not_RS y hyJ v hvy hvRS)
        hB_edge := fun x hxJ y hyJ hadj hnot => by
          have hsub_nonRS : ∀ z ∈ J_sub', ∀ u ∈ st.B z, u ∉ RS_G → u ∈ B' z := fun z _ u hu hu_nRS => by
            dsimp only [B']
            split_ifs
            · exact Finset.mem_union_left _ hu
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hu_nRS⟩)
            · exact hu
          have hnot_old : x ∉ st.β ∨ y ∉ st.β := hnot.imp
            (fun h => ((Finset.mem_filter.mp hxJ).2.resolve_left h).1)
            (fun h => ((Finset.mem_filter.mp hyJ).2.resolve_left h).1)
          obtain ⟨a, haB, b, hbB, hab⟩ :=
            st.hB_edge x (Finset.mem_filter.mp hxJ).1 y (Finset.mem_filter.mp hyJ).1 hadj hnot_old
          have ha_nRS : a ∉ RS_G := by
            rcases hnot with hx_nβ' | hy_nβ'
            · exact fun h => Finset.disjoint_left.mp
                ((Finset.mem_filter.mp hxJ).2.resolve_left hx_nβ').2 haB (Finset.mem_union_left _ h)
            · intro haRS
              have hb_lt : b < G.n := (st.hB_ne y (Finset.mem_filter.mp hyJ).1).2 b hbB
              rcases hRS_G_edge a haRS b hb_lt hab with hbRS | hbW0 | ⟨z, hzW1, hbBz⟩
              · exact Finset.disjoint_left.mp
                  ((Finset.mem_filter.mp hyJ).2.resolve_left hy_nβ').2 hbB (Finset.mem_union_left _ hbRS)
              · exact Finset.disjoint_left.mp
                  ((Finset.mem_filter.mp hyJ).2.resolve_left hy_nβ').2 hbB (Finset.mem_union_right _ hbW0)
              · have hyz : y = z := by
                  by_contra hne
                  exact Finset.disjoint_left.mp
                    (st.hB_disj y (Finset.mem_filter.mp hyJ).1 z (hW1_sub_J hzW1) hne) hbB hbBz
                exact hy_nβ' (Finset.mem_union_right _ (hyz ▸ hzW1))
          have hb_nRS : b ∉ RS_G := by
            rcases hnot with hx_nβ' | hy_nβ'
            · intro hbRS
              have ha_lt : a < G.n := (st.hB_ne x (Finset.mem_filter.mp hxJ).1).2 a haB
              rcases hRS_G_edge b hbRS a ha_lt hab.symm with haRS | haW0 | ⟨z, hzW1, haBz⟩
              · exact Finset.disjoint_left.mp
                  ((Finset.mem_filter.mp hxJ).2.resolve_left hx_nβ').2 haB (Finset.mem_union_left _ haRS)
              · exact Finset.disjoint_left.mp
                  ((Finset.mem_filter.mp hxJ).2.resolve_left hx_nβ').2 haB (Finset.mem_union_right _ haW0)
              · have hxz : x = z := by
                  by_contra hne
                  exact Finset.disjoint_left.mp
                    (st.hB_disj x (Finset.mem_filter.mp hxJ).1 z (hW1_sub_J hzW1) hne) haB haBz
                exact hx_nβ' (Finset.mem_union_right _ (hxz ▸ hzW1))
            · exact fun h => Finset.disjoint_left.mp
                ((Finset.mem_filter.mp hyJ).2.resolve_left hy_nβ').2 hbB (Finset.mem_union_left _ h)
          exact ⟨a, hsub_nonRS x hxJ a haB ha_nRS, b, hsub_nonRS y hyJ b hbB hb_nRS, hab⟩
        hB_conn := fun x hxJ hx_nβ' => by
          have hx_nW1 : x ∉ W1 := fun h => hx_nβ' (Finset.mem_union_right _ h)
          have hx_nβ0 : x ∉ β0 := fun h => hx_nβ' (Finset.mem_union_left _ h)
          simp only [B', hx_nW1, hx_nβ0, ↓reduceIte]
          exact st.hB_conn x (Finset.mem_filter.mp hxJ).1
            ((Finset.mem_filter.mp hxJ).2.resolve_left hx_nβ').1
        hB_bd_S := fun y hyβ' v hvB => by
          rcases Finset.mem_union.mp hyβ' with hy0 | hy1
          · -- Case `y ∈ β0` (hence `y ∉ W1`, `B' y = (st.B y \ RS_G) ∪ (st.B y ∩ W0).biUnion q0`)!
            have hy_nW1 : y ∉ W1 := Finset.disjoint_left.mp hβ0_disj_W1 hy0
            have hy_J : y ∈ st.J_sub := (Finset.mem_filter.mp hy0).1
            have hB'y : B' y = (st.B y \ RS_G) ∪ (st.B y ∩ W0).biUnion q0 := by
              simp only [B', hy_nW1, hy0, ↓reduceIte]
            have hfrom_q0 : ∀ w (hw : w ∈ st.B y ∩ W0) (u : ℕ) (hu : u ∈ q0 w),
                ∃ s ∈ S, ∃ hs : s ∈ B' y,
                  (G.adj.induce (B' y : Set ℕ)).Reachable
                    ⟨u, Finset.mem_coe.mpr (hB'y ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hu⟩))⟩
                    ⟨s, Finset.mem_coe.mpr hs⟩ := by
              intro w hw u hu
              obtain ⟨s, _, _, hsS, hsq, _, _, _, hq_conn⟩ := hq0_spec w (Finset.mem_inter.mp hw).2
              have hsub : ∀ z ∈ q0 w, z ∈ B' y := fun z hz =>
                hB'y ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hz⟩)
              obtain ⟨p⟩ := hq_conn.preconnected ⟨u, Finset.mem_coe.mpr hu⟩ ⟨s, Finset.mem_coe.mpr hsq⟩
              let emb : (G.adj.induce (q0 w : Set ℕ)) →g (G.adj.induce (B' y : Set ℕ)) :=
                ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (hsub z.1 (Finset.mem_coe.mp z.2))⟩, fun h => h⟩
              exact ⟨s, hsS, hsub s hsq, ⟨p.map emb⟩⟩
            have hvB' : v ∈ (st.B y \ RS_G) ∪ (st.B y ∩ W0).biUnion q0 := hB'y ▸ hvB
            rcases Finset.mem_union.mp hvB' with hvsd | hvbi
            · -- `v ∈ st.B y \ RS_G`: walk inside `st.B y` to either some `w ∈ st.B y ∩ W0` or `s ∈ S ∩ (st.B y \ RS_G)`!
              have hv_By : v ∈ st.B y := (Finset.mem_sdiff.mp hvsd).1
              have hv_nRS : v ∉ RS_G := (Finset.mem_sdiff.mp hvsd).2
              -- Any walk in `st.B y` starting at `v ∉ RS_G` to a target `tgt ∈ st.B y` either stays
              -- outside `RS_G` all the way to `tgt`, OR its first hit of `RS_G ∪ W0` is in `W0`!
              have hBy_notU : ∀ a ∈ st.B y, a ∉ U_H := fun a haB haU => by
                obtain ⟨x, hxH, haBx⟩ := Finset.mem_biUnion.mp haU
                have hne : y ≠ x := fun h => by
                  obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hy0).2
                  exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).1).2
                    (Finset.mem_biUnion.mpr ⟨x, hxH, h ▸ (Finset.mem_inter.mp hw).1⟩)
                exact Finset.disjoint_left.mp (st.hB_disj y hy_J x (hH_sub x hxH).1 hne) haB haBx
              have haux : ∀ {a b : {z // z ∈ (st.B y : Set ℕ)}}
                  (r : (G.adj.induce (st.B y : Set ℕ)).Walk a b) (ha_nRS : a.1 ∉ RS_G),
                  (∃ w, ∃ hw : w ∈ st.B y ∩ W0, ∃ hwB : w ∈ B' y,
                    (G.adj.induce (B' y : Set ℕ)).Reachable
                      ⟨a.1, Finset.mem_coe.mpr (hB'y ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha_nRS⟩))⟩
                      ⟨w, Finset.mem_coe.mpr hwB⟩) ∨
                  (∃ hb_nRS : b.1 ∉ RS_G,
                    (G.adj.induce (B' y : Set ℕ)).Reachable
                      ⟨a.1, Finset.mem_coe.mpr (hB'y ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha_nRS⟩))⟩
                      ⟨b.1, Finset.mem_coe.mpr (hB'y ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp b.2, hb_nRS⟩))⟩) := by
                intro a b r
                induction r with
                | nil => intro ha_nRS; exact Or.inr ⟨ha_nRS, SimpleGraph.Reachable.refl _⟩
                | @cons a c d hac r' ihr' =>
                  intro ha_nRS
                  by_cases haW : a.1 ∈ W0
                  · have hw : a.1 ∈ st.B y ∩ W0 := Finset.mem_inter.mpr ⟨Finset.mem_coe.mp a.2, haW⟩
                    exact Or.inl ⟨a.1, hw, hB'y ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha_nRS⟩),
                      SimpleGraph.Reachable.refl _⟩
                  · have hc_nRS : c.1 ∉ RS_G := fun hcRS => by
                      have ha_lt : a.1 < G.n := (st.hB_ne y hy_J).2 a.1 (Finset.mem_coe.mp a.2)
                      rcases hRS_G_edge c.1 hcRS a.1 ha_lt hac.symm with haRS | haW' | ⟨x, hxW1, haBx⟩
                      · exact ha_nRS haRS
                      · exact haW haW'
                      · exact hBy_notU a.1 (Finset.mem_coe.mp a.2)
                          (Finset.mem_biUnion.mpr ⟨x, (Finset.mem_filter.mp hxW1).1, haBx⟩)
                    have hstep : (G.adj.induce (B' y : Set ℕ)).Adj
                        ⟨a.1, Finset.mem_coe.mpr (hB'y ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha_nRS⟩))⟩
                        ⟨c.1, Finset.mem_coe.mpr (hB'y ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp c.2, hc_nRS⟩))⟩ := hac
                    rcases ihr' hc_nRS with ⟨w, hw, hwB, hrch⟩ | ⟨hd_nRS, hrch⟩
                    · exact Or.inl ⟨w, hw, hwB, hstep.reachable.trans hrch⟩
                    · exact Or.inr ⟨hd_nRS, hstep.reachable.trans hrch⟩
              by_cases hyβ : y ∈ st.β
              · obtain ⟨s, hsS, hsB, ⟨p⟩⟩ := st.hB_bd_S y hyβ v hv_By
                exact match haux p hv_nRS with
                | Or.inl ⟨w, hw, _, hrch⟩ => by
                  obtain ⟨_, _, _, _, _, hwq, _, _, _⟩ := hq0_spec w (Finset.mem_inter.mp hw).2
                  obtain ⟨s', hs'S, hs'B, hrch2⟩ := hfrom_q0 w hw w hwq
                  exact ⟨s', hs'S, hs'B, hrch.trans hrch2⟩
                | Or.inr ⟨hs_nRS, hrch⟩ =>
                  ⟨s, hsS, hB'y ▸ Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hsB, hs_nRS⟩), hrch⟩
              · obtain ⟨w0, hw0⟩ := (Finset.mem_filter.mp hy0).2
                obtain ⟨p⟩ := (st.hB_conn y hy_J hyβ).preconnected
                  ⟨v, Finset.mem_coe.mpr hv_By⟩ ⟨w0, Finset.mem_coe.mpr (Finset.mem_inter.mp hw0).1⟩
                exact match haux p hv_nRS with
                | Or.inl ⟨w, hw, _, hrch⟩ => by
                  obtain ⟨_, _, _, _, _, hwq, _, _, _⟩ := hq0_spec w (Finset.mem_inter.mp hw).2
                  obtain ⟨s', hs'S, hs'B, hrch2⟩ := hfrom_q0 w hw w hwq
                  exact ⟨s', hs'S, hs'B, hrch.trans hrch2⟩
                | Or.inr ⟨_, hrch⟩ => by
                  obtain ⟨_, _, _, _, _, hwq, _, _, _⟩ := hq0_spec w0 (Finset.mem_inter.mp hw0).2
                  obtain ⟨s', hs'S, hs'B, hrch2⟩ := hfrom_q0 w0 hw0 w0 hwq
                  exact ⟨s', hs'S, hs'B, hrch.trans hrch2⟩
            · obtain ⟨w, hw, hvq⟩ := Finset.mem_biUnion.mp hvbi
              exact hfrom_q0 w hw v hvq
          · -- Case `y ∈ W1`: `B' y = st.B y ∪ q1 y` is CONNECTED and contains `s ∈ S ∩ q1 y`!
            have hB'y : B' y = st.B y ∪ q1 y := by simp only [B', hy1, ↓reduceIte]
            obtain ⟨u_end, s, _, _, huB, huq, hsS, hsq, _, _, hq_conn⟩ := hq1_spec y hy1
            have hyH := (Finset.mem_filter.mp hy1).1
            have hconn_By' : G.IsConnectedSet (B' y : Set ℕ) := by
              rw [hB'y]
              exact isConnectedSet_finset_union_of_inter
                (st.hB_conn y (hH_sub y hyH).1 (hH_sub y hyH).2) hq_conn ⟨u_end, huB, huq⟩
            have hsB' : s ∈ B' y := hB'y ▸ Finset.mem_union_right _ hsq
            exact ⟨s, hsS, hsB', hconn_By'.preconnected ⟨v, Finset.mem_coe.mpr hvB⟩ ⟨s, Finset.mem_coe.mpr hsB'⟩⟩
        hno_sep := fun A C hsep hcard hSA r hrc hrowC => by
          have hrc_old : ∀ c : Fin N, (r, c) ∈ st.J_sub ∧ (r, c) ∉ st.β := fun c =>
            ⟨(Finset.mem_filter.mp (hrc c).1).1,
              ((Finset.mem_filter.mp (hrc c).1).2.resolve_left (hrc c).2).1⟩
          have hBeq : ∀ c : Fin N, B' (r, c) = st.B (r, c) := fun c => by
            have hnβ' := (hrc c).2
            have hn0 : (r, c) ∉ β0 := fun h => hnβ' (Finset.mem_union_left _ h)
            have hn1 : (r, c) ∉ W1 := fun h => hnβ' (Finset.mem_union_right _ h)
            simp only [B', hn1, hn0, ↓reduceIte]
          exact st.hno_sep A C hsep hcard hSA r hrc_old (fun c => (hBeq c) ▸ hrowC c)
      }
      -- Strict progress: `J_sub' \ β' ⊆ (st.J_sub \ st.β) \ W1` and `W1 ⊆ st.J_sub \ st.β` is nonempty!
      have hcard_lt : (st'.J_sub \ st'.β).card < (st.J_sub \ st.β).card := by
        have hsub : st'.J_sub \ st'.β ⊆ st.J_sub \ st.β := fun y hy => by
          rcases Finset.mem_sdiff.mp hy with ⟨hyJ, hy_nβ'⟩
          exact Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp hyJ).1, ((Finset.mem_filter.mp hyJ).2.resolve_left hy_nβ').1⟩
        obtain ⟨x0, hx0⟩ := hW1_ne
        have hx0_old : x0 ∈ st.J_sub \ st.β := by
          have hx0H := (Finset.mem_filter.mp hx0).1
          exact Finset.mem_sdiff.mpr (hH_sub x0 hx0H)
        have hx0_notnew : x0 ∉ st'.J_sub \ st'.β := fun h =>
          (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hx0)
        exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨x0, hx0_old, hx0_notnew⟩)
      exact ihm st' (by omega)

public section

/-- **`[HLMR, Lemma 28]`:**
Let `g ≥ 2`, `N = 8 * g^4`, and `M` be a `grid N N` minor model in a valid graph `G` such that no
`< 2 * g^2`-separation `(A, C)` of `G` with `S ⊆ A` puts an entire row of `M` inside `C`. Then
`G` contains a `grid g g` minor model whose top row meets `S`. -/
theorem lemma_HLMR_28 {G : Graph} (hG : G.IsValid) {S : Finset ℕ} (hS : S ⊆ Finset.range G.n)
    {g : ℕ} (hg : 2 ≤ g) {M : MinorModel}
    (hM : MinorModel.IsModel (grid (8 * g ^ 4) (8 * g ^ 4)) G M)
    (hno_sep : ∀ (A C : Finset ℕ), G.IsSeparation A C → (A ∩ C).card < 2 * g * g → S ⊆ A →
      ∀ r : Fin (8 * g ^ 4), ¬ (∀ c : Fin (8 * g ^ 4),
        M.branchSet (gridVertex (8 * g ^ 4) r.1 c.1) ⊆ (C : Set ℕ))) :
    ∃ M' : MinorModel, MinorModel.IsModel (grid g g) G M' ∧
      ∀ c < g, ∃ s ∈ S, s ∈ M'.branchSet (gridVertex g 0 c) := by
  classical
  let N := 8 * g ^ 4
  let k := 2 * g * g
  let B : (Fin N × Fin N) → Finset ℕ := fun x =>
    (M.branch.getD (gridVertex N x.1.1 x.2.1) []).toFinset
  have hB_coe : ∀ x : Fin N × Fin N, (B x : Set ℕ) = M.branchSet (gridVertex N x.1.1 x.2.1) := by
    intro x; ext v; simp [B, MinorModel.branchSet]
  have hN_pos : 0 < N := by dsimp [N]; positivity
  let st0 : HLMR28State G S N k := {
    J_sub := Finset.univ
    β := ∅
    B := B
    hβ_sub := Finset.empty_subset _
    hβ_card := by simp [k]; nlinarith
    hbd := fun _ _ _ _ _ => Finset.mem_univ _
    hrow0 := ⟨⟨0, hN_pos⟩, fun _ => ⟨Finset.mem_univ _, Finset.notMem_empty _⟩⟩
    hB_ne := fun x _ => by
      have hconn := hM.2.2.2.1 (gridVertex N x.1.1 x.2.1) (gridVertex_lt x.1.2 x.2.2)
      obtain ⟨⟨v, hv⟩⟩ := hconn.nonempty
      refine ⟨⟨v, Finset.mem_coe.mp ((hB_coe x).symm ▸ hv)⟩, fun u hu => ?_⟩
      exact hM.2.2.1 _ (gridVertex_lt x.1.2 x.2.2) u ((hB_coe x) ▸ Finset.mem_coe.mpr hu)
    hB_disj := fun x _ y _ hne => Finset.disjoint_left.mpr fun v hvx hvy => by
      have hvne : gridVertex N x.1.1 x.2.1 ≠ gridVertex N y.1.1 y.2.1 := fun heq => by
        have := gridVertex_inj x.2.2 y.2.2 heq
        exact hne (Prod.ext (Fin.ext this.1) (Fin.ext this.2))
      exact Set.disjoint_left.mp
        (hM.2.2.2.2.1 _ (gridVertex_lt x.1.2 x.2.2) _ (gridVertex_lt y.1.2 y.2.2) hvne)
        ((hB_coe x) ▸ Finset.mem_coe.mpr hvx) ((hB_coe y) ▸ Finset.mem_coe.mpr hvy)
    hB_edge := fun x _ y _ hadj _ => by
      have hg_adj := grid_adj_of_gridAdj hadj
      rcases hg_adj with ⟨hne, e, he, hdir⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      rcases hM.2.2.2.2.2 ⟨j, hj⟩ with ⟨hk_lt, a, ha, b, hb, hjoins⟩
      have hv := (grid_isValid N N) _ (List.getElem_mem hj)
      have hne_ab : a ≠ b := fun h => by
        have hll : ((grid N N).edge ⟨j, hj⟩).1 ≠ ((grid N N).edge ⟨j, hj⟩).2 :=
          (grid_isSimple N N).2.1 _ (List.getElem_mem hj)
        exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ hv.1 _ hv.2 hll) ha (h ▸ hb)
      rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, Finset.mem_coe.mp ((hB_coe x).symm ▸ (h1 ▸ ha)),
          b, Finset.mem_coe.mp ((hB_coe y).symm ▸ (h2 ▸ hb)),
          hne_ab, G.edge ⟨M.edge.getD j 0, hk_lt⟩, List.getElem_mem hk_lt, hjoins⟩
      · exact ⟨b, Finset.mem_coe.mp ((hB_coe x).symm ▸ (h2 ▸ hb)),
          a, Finset.mem_coe.mp ((hB_coe y).symm ▸ (h1 ▸ ha)),
          hne_ab.symm, G.edge ⟨M.edge.getD j 0, hk_lt⟩, List.getElem_mem hk_lt, Or.symm hjoins⟩
    hB_conn := fun x _ _ => by
      rw [hB_coe x]; exact hM.2.2.2.1 _ (gridVertex_lt x.1.2 x.2.2)
    hB_bd_S := fun _ hx => (Finset.notMem_empty _ hx).elim
    hno_sep := fun A C hsep hcard hSA r _ hrow =>
      hno_sep A C hsep hcard hSA r (fun c => by rw [← hB_coe (r, c)]; exact Finset.coe_subset.mpr (hrow c))
  }
  exact lemma_HLMR_28_core hG hS hg (st0.J_sub \ st0.β).card st0 le_rfl

/-- **Claim 5.D (`[HLMR, Theorem 10 and Lemma 18]`, paper Section 5):**
For every valid graph `J`, vertex subset `Z ⊆ V(J)`, and `g ≥ 2`, with `a = 6144 * g^4`,
either:
1. `J` contains a `grid g g` minor model `M` whose top row meets `Z` at every column `c < g`, or
2. there exist `U ⊆ Finset.range J.n` with `Z ⊆ U` and a tree decomposition `D` of `J[U]`
   (`D.IsInducedTreeDecomp J U`) with `OmittedComponentsInBag J U D` and every bag of size at most
   `30 * planarForcingBound (a * a) + 3`. -/
theorem claim_5_D {J : Graph} (hJ : J.IsValid) {Z : Finset ℕ} (hZ : Z ⊆ Finset.range J.n)
    {g : ℕ} (hg : 2 ≤ g) :
    (∃ M : MinorModel, MinorModel.IsModel (grid g g) J M ∧
      ∀ c < g, ∃ z ∈ Z, z ∈ M.branchSet (gridVertex g 0 c)) ∨
    (∃ (U : Finset ℕ) (D : TreeDecomp),
      Z ⊆ U ∧ U ⊆ Finset.range J.n ∧
      D.IsInducedTreeDecomp J U ∧
      OmittedComponentsInBag J U D ∧
      ∀ t < D.k, (D.bag t).card ≤ 30 * planarForcingBound ((6144 * g ^ 4) * (6144 * g ^ 4)) + 2) := by
  let a := 6144 * g ^ 4
  let θ := 3 * planarForcingBound (a * a) + 1
  have hθ2 : 2 ≤ θ := by
    have hpos : 0 < planarForcingBound (a * a) := by
      unfold planarForcingBound
      have ha : 0 < a * a := by dsimp [a]; positivity
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos ha)
    dsimp [θ]; omega
  rcases hlmr_lemma_18 hJ hZ hθ2 with ⟨𝒯, h𝒯⟩ | ⟨U, D, hZU, hUr, hD, hOm, hbag⟩
  · left
    let n := 4 * g ^ 4
    have hn2 : 2 ≤ n := by
      have : 1 ≤ g ^ 4 := Nat.one_le_pow 4 g (by omega)
      dsimp [n]; omega
    have hna : 2 * n ≤ a := by dsimp [n, a]; omega
    have hnθ : n ≤ θ := by
      have h1 : n ≤ a * a := by
        have hga : 1 ≤ a := by
          have : 1 ≤ g ^ 4 := Nat.one_le_pow 4 g (by omega)
          dsimp [a]; omega
        have : n ≤ a := by dsimp [n, a]; omega
        exact this.trans (Nat.le_mul_of_pos_right a hga)
      have h2 : a * a ≤ planarForcingBound (a * a) := by
        unfold planarForcingBound
        have ha : 1 ≤ a * a := by
          have : 1 ≤ g ^ 4 := Nat.one_le_pow 4 g (by omega)
          dsimp [a]; nlinarith
        have hpow1 : 1 ≤ 2 ^ (15 * (a * a)) := Nat.one_le_pow _ _ (by omega)
        have hpow2 : a * a ≤ (a * a) ^ (8 * (a * a)) :=
          le_self_pow₀ ha (by omega)
        calc a * a = 1 * (a * a) := (Nat.one_mul _).symm
          _ ≤ 2 ^ (15 * (a * a)) * (a * a) ^ (8 * (a * a)) := Nat.mul_le_mul hpow1 hpow2
      dsimp [θ]; omega
    obtain ⟨M, hM, hctrl⟩ := exists_controlled_grid_of_focused_tangle hJ hn2 hna hnθ h𝒯
      (by dsimp [θ]; omega)
    have h2n_eq : 2 * n = 8 * g ^ 4 := by dsimp [n]; ring
    have hk_le_n : 2 * g * g ≤ n := by
      have hsq : g * g ≤ g ^ 4 := by
        calc g * g = g ^ 2 := by ring
          _ ≤ g ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [n]; nlinarith
    have hlemma_eq : ∀ {N : ℕ} (hN : N = 8 * g ^ 4),
        ∀ {M : MinorModel}, MinorModel.IsModel (grid N N) J M →
        (∀ (A C : Finset ℕ), J.IsSeparation A C → (A ∩ C).card < 2 * g * g → Z ⊆ A →
          ∀ r : Fin N, ¬ (∀ c : Fin N, M.branchSet (gridVertex N r.1 c.1) ⊆ (C : Set ℕ))) →
        ∃ M' : MinorModel, MinorModel.IsModel (grid g g) J M' ∧
          ∀ c < g, ∃ z ∈ Z, z ∈ M'.branchSet (gridVertex g 0 c) := by
      intro N hN; subst hN; exact fun hM' hno' => lemma_HLMR_28 hJ hZ hg hM' hno'
    exact hlemma_eq h2n_eq hM fun A C hsep hcard hZA r hrow =>
      hctrl A C hsep (lt_of_lt_of_le hcard hk_le_n) hZA r hrow
  · right
    refine ⟨U, D, hZU, hUr, hD, hOm, fun t ht => ?_⟩
    have := hbag ⟨t, ht⟩
    dsimp [θ, a] at this
    omega

end

end MinorDecomp
