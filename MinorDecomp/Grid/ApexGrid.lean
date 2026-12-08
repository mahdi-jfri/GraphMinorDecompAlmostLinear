module

public import MinorDecomp.Grid.KTW18
public import MinorDecomp.Grid.MarkedRows
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Apex grids to top-apex grids or clique minors (`[KPS, Lemma 5.7]`)

This file formalizes **`[KPS, Lemma 5.7]`** (Korhonen, Pilipczuk, and Stamoulis, *Minor Containment
and Disjoint Paths in Almost-Linear Time*, `arXiv:2404.03958v1`, pp. 39–41, Claims 5.8–5.9), used
by the rows-or-clique step of Lemma 14.1:

> For all `h, p ∈ ℕ`, there is a computable constant `q = apexGridOrder h p` such that if a graph
> `G` contains the `q × q` apex grid `apexGrid q` as a minor, then either `G` contains `K_h` as a
> minor, or `G` contains a top-apex grid of order `p` (`IsTopApexGrid G p u M`: a `p × p` grid
> minor model `M` together with a single vertex `u ∉ ⋃ M` adjacent to every branch of `M`).

## The proof

In the high-degree star branch (`p^4` marked vertices on the `q × q` grid), we apply
**`MinorDecomp.lemma_9_3`** (`MinorDecomp/Grid/MarkedRows.lean`) where `[KPS, Lemma 5.7]` invokes
`[KPS, Lemma 3.5]` (`[DFHT04, Lemma 3.1]`): by pigeonhole on `p^4` distinct grid vertices in
`[mgn, q - 1 - mgn]^2` (with `mgn ≥ p`), either `p^2` lie in distinct rows (apply `lemma_9_3`
directly) or `p^2` lie in distinct columns (transpose `grid q q`, apply `lemma_9_3`, and transpose
back). In the low-degree branch, we prove `[KPS, Claim 5.9]` on rooted trees (`kps_claim_5_9`) and
apply **`ktw18_lemma_4_3`** (`MinorDecomp/Grid/KTW18.lean`, `[KTW18, Lemma 4.3]` from JCTB 129
(2018) / `arXiv:1207.6927`).
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Apex grids and top-apex grids -/

/-- The `q × q` apex grid: `grid q q` (vertices `0 .. q * q - 1`) together with one apex vertex
`q * q` adjacent to every grid vertex `v < q * q`. -/
def apexGrid (q : ℕ) : Graph where
  n := q * q + 1
  edges := (grid q q).edges ++ (List.range (q * q)).map (fun v => (v, q * q))

lemma apexGrid_isValid (q : ℕ) : (apexGrid q).IsValid := by
  intro e he
  simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range] at he
  rcases he with hg | ⟨v, hv, rfl⟩
  · have h := grid_isValid q q e hg
    simp only [apexGrid, grid] at h ⊢
    exact ⟨by omega, by omega⟩
  · simp only [apexGrid]
    exact ⟨by omega, by omega⟩

lemma apexGrid_isSimple (q : ℕ) : (apexGrid q).IsSimple := by
  refine ⟨apexGrid_isValid q, ?_, ?_⟩
  · intro e he
    simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with hg | ⟨v, hv, rfl⟩
    · exact (grid_isSimple q q).2.1 e hg
    · omega
  · simp only [apexGrid, List.map_append, List.nodup_append]
    refine ⟨(grid_isSimple q q).2.2, ?_, ?_⟩
    · rw [List.map_map]
      exact List.nodup_range.map (fun a b hab => by
        rw [Function.comp, Function.comp, Sym2.eq_iff] at hab
        rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega)
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨e, he, rfl⟩
      rcases hy with ⟨_, ⟨v, hv, rfl⟩, hEq⟩
      have hev := grid_isValid q q e he
      simp only [grid] at hev
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega

lemma apexGrid_adj_grid {q u v : ℕ} (h : (grid q q).adj.Adj u v) :
    (apexGrid q).adj.Adj u v := by
  rcases h with ⟨hne, e, he, hj⟩
  exact ⟨hne, e, List.mem_append_left _ he, hj⟩

lemma apexGrid_adj_apex {q v : ℕ} (hv : v < q * q) :
    (apexGrid q).adj.Adj v (q * q) := by
  refine ⟨by omega, (v, q * q), ?_, Or.inl ⟨rfl, rfl⟩⟩
  simp only [apexGrid, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨v, hv, rfl⟩

/-- A top-apex grid of order `p` in `G` (`[KPS, Definition 5.6]`): a `p × p` grid minor model `M`
in `G` together with a single vertex `u < G.n` outside all branches of `M` that is adjacent in `G`
to at least one vertex in every branch `M.branchSet x` (`x < p * p`). -/
def IsTopApexGrid (G : Graph) (p u : ℕ) (M : MinorModel) : Prop :=
  u < G.n ∧
  M.IsModel (grid p p) G ∧
  (∀ x < p * p, u ∉ M.branchSet x) ∧
  (∀ x < p * p, ∃ v ∈ M.branchSet x, G.adj.Adj u v)

/-- Explicit computable apex-grid order `q = apexGridOrder h p` for `[KPS, Lemma 5.7]`. -/
def apexGridOrder (h p : ℕ) : ℕ :=
  let h' := max 2 h
  let d := max 2 (p ^ 4)
  let k := ktw18MatchingBound h'
  let side := Nat.sqrt (d * k) + 1
  let mgn := max p (ktw18Margin h')
  let spc := ktw18Spacing h'
  2 * mgn + side * spc + 1

lemma apexGridOrder_pos (h p : ℕ) : 1 ≤ apexGridOrder h p := by
  unfold apexGridOrder; dsimp only; omega

/-! ## Section 2: Rooted trees, BFS spanning trees, and `[KPS, Claim 5.9]` -/

/-- A finite rooted tree on `nodes : Finset ℕ` with root `root ∈ nodes`, parent function `par`,
and depth `depth` strictly decreasing along parent edges. -/
structure RootedTree where
  nodes : Finset ℕ
  root : ℕ
  par : ℕ → ℕ
  depth : ℕ → ℕ
  root_mem : root ∈ nodes
  par_mem : ∀ v ∈ nodes, v ≠ root → par v ∈ nodes
  depth_par : ∀ v ∈ nodes, v ≠ root → depth (par v) < depth v

namespace RootedTree

/-- Bounded-fuel ancestor predicate: `isAncFuel T fuel u v` holds when `u` is reached from `v`
in at most `fuel` parent steps. -/
def isAncFuel (T : RootedTree) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v
  | n + 1, u, v => u = v ∨ (v ≠ T.root ∧ T.isAncFuel n u (T.par v))

instance (T : RootedTree) (n u v : ℕ) : Decidable (T.isAncFuel n u v) := by
  induction n generalizing v with
  | zero => unfold isAncFuel; infer_instance
  | succ n ih => unfold isAncFuel; exact inferInstance

/-- `T.isAnc u v` holds when `u` is an ancestor of `v` in `T`. -/
def isAnc (T : RootedTree) (u v : ℕ) : Prop :=
  T.isAncFuel (T.depth v) u v

instance (T : RootedTree) (u v : ℕ) : Decidable (T.isAnc u v) :=
  inferInstanceAs (Decidable (T.isAncFuel (T.depth v) u v))

lemma isAncFuel_mono (T : RootedTree) {n m u v : ℕ} (hnm : n ≤ m)
    (h : T.isAncFuel n u v) : T.isAncFuel m u v := by
  induction n generalizing m v with
  | zero =>
    cases m with
    | zero => exact h
    | succ m => exact Or.inl h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases h with rfl | ⟨hne, hp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, ih (by omega) hp⟩

lemma isAncFuel_eq_of_depth_le (T : RootedTree) {n u v : ℕ} (hv : v ∈ T.nodes)
    (hn : T.depth v ≤ n) : T.isAncFuel n u v ↔ T.isAnc u v := by
  constructor
  · intro h
    induction n generalizing v with
    | zero =>
      have hd0 : T.depth v = 0 := by omega
      unfold isAnc; rw [hd0]; exact h
    | succ n ih =>
      rcases h with rfl | ⟨hne, hp⟩
      · unfold isAnc
        cases T.depth u with
        | zero => rfl
        | succ _ => exact Or.inl rfl
      · have hdp := T.depth_par v hv hne
        have hp_mem := T.par_mem v hv hne
        have h1 : T.isAnc u (T.par v) := ih hp_mem (by omega) hp
        unfold isAnc at h1 ⊢
        have hd_pos : 0 < T.depth v := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.depth v ≠ 0)
        rw [hk]
        exact Or.inr ⟨hne, T.isAncFuel_mono (by omega) h1⟩
  · exact T.isAncFuel_mono hn

lemma isAnc_refl (T : RootedTree) (u : ℕ) : T.isAnc u u := by
  unfold isAnc
  cases T.depth u with
  | zero => rfl
  | succ _ => exact Or.inl rfl

lemma isAnc_mem (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) (h : T.isAnc u v) :
    u ∈ T.nodes := by
  generalize hn : T.depth v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    unfold isAnc at h
    rw [hn] at h
    cases n with
    | zero => rcases h with rfl; exact hv
    | succ k =>
      rcases h with rfl | ⟨hne, hp⟩
      · exact hv
      · have hp_mem := T.par_mem v hv hne
        have hdp := T.depth_par v hv hne
        have hp' : T.isAnc u (T.par v) := (T.isAncFuel_eq_of_depth_le hp_mem (by omega)).mp hp
        exact ih (T.depth (T.par v)) (by omega) hp_mem hp' rfl

lemma isAnc_depth_le (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) (h : T.isAnc u v) :
    T.depth u ≤ T.depth v := by
  generalize hn : T.depth v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    unfold isAnc at h
    rw [hn] at h
    cases n with
    | zero => rcases h with rfl; omega
    | succ k =>
      rcases h with rfl | ⟨hne, hp⟩
      · omega
      · have hp_mem := T.par_mem v hv hne
        have hdp := T.depth_par v hv hne
        have hp' : T.isAnc u (T.par v) := (T.isAncFuel_eq_of_depth_le hp_mem (by omega)).mp hp
        have hle := ih (T.depth (T.par v)) (by omega) hp_mem hp' rfl
        omega

lemma isAnc_par (T : RootedTree) {v : ℕ} (hv : v ∈ T.nodes) (hne : v ≠ T.root) :
    T.isAnc (T.par v) v := by
  have hdp := T.depth_par v hv hne
  unfold isAnc
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.depth v ≠ 0)
  rw [hk]
  exact Or.inr ⟨hne, T.isAncFuel_mono (Nat.zero_le k) (rfl : T.par v = T.par v)⟩

lemma isAnc_of_isAnc_par (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) (hne : v ≠ T.root)
    (h : T.isAnc u (T.par v)) : T.isAnc u v := by
  have hdp := T.depth_par v hv hne
  unfold isAnc at h ⊢
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.depth v ≠ 0)
  rw [hk]
  exact Or.inr ⟨hne, T.isAncFuel_mono (by omega) h⟩

lemma isAnc_trans (T : RootedTree) {u v w : ℕ} (hw : w ∈ T.nodes)
    (huv : T.isAnc u v) (hvw : T.isAnc v w) : T.isAnc u w := by
  generalize hn : T.depth w = n
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    unfold isAnc at hvw
    rw [hn] at hvw
    cases n with
    | zero => rcases hvw with rfl; exact huv
    | succ k =>
      rcases hvw with rfl | ⟨hne, hp⟩
      · exact huv
      · have hp_mem := T.par_mem w hw hne
        have hdp := T.depth_par w hw hne
        have hp' : T.isAnc v (T.par w) := (T.isAncFuel_eq_of_depth_le hp_mem (by omega)).mp hp
        exact T.isAnc_of_isAnc_par hw hne (ih (T.depth (T.par w)) (by omega) hp_mem hp' rfl)

lemma isAnc_root (T : RootedTree) {v : ℕ} (hv : v ∈ T.nodes) : T.isAnc T.root v := by
  generalize hn : T.depth v = n
  induction n using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    by_cases hr : v = T.root
    · subst hr; exact T.isAnc_refl _
    · have hdp := T.depth_par v hv hr
      have hp_mem := T.par_mem v hv hr
      exact T.isAnc_of_isAnc_par hv hr (ih (T.depth (T.par v)) (by omega) hp_mem rfl)

lemma isAnc_iff_eq_or_par (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) :
    T.isAnc u v ↔ u = v ∨ (v ≠ T.root ∧ T.isAnc u (T.par v)) := by
  constructor
  · intro h
    unfold isAnc at h
    cases hd : T.depth v with
    | zero => rw [hd] at h; exact Or.inl h
    | succ k =>
      rw [hd] at h
      rcases h with rfl | ⟨hne, hp⟩
      · exact Or.inl rfl
      · have hdp := T.depth_par v hv hne
        have hp_mem := T.par_mem v hv hne
        exact Or.inr ⟨hne, (T.isAncFuel_eq_of_depth_le hp_mem (by omega)).mp hp⟩
  · rintro (rfl | ⟨hne, hp⟩)
    · exact T.isAnc_refl _
    · exact T.isAnc_of_isAnc_par hv hne hp

lemma isAnc_antisymm (T : RootedTree) {u v : ℕ} (hu : u ∈ T.nodes) (hv : v ∈ T.nodes)
    (h1 : T.isAnc u v) (h2 : T.isAnc v u) : u = v := by
  have hd1 := T.isAnc_depth_le hv h1
  have hd2 := T.isAnc_depth_le hu h2
  rcases (T.isAnc_iff_eq_or_par hv).mp h1 with rfl | ⟨hne, hp⟩
  · rfl
  · have hdp := T.depth_par v hv hne
    have hle := T.isAnc_depth_le (T.par_mem v hv hne) hp
    omega

/-- Children of `v` in `T`. -/
def children (T : RootedTree) (v : ℕ) : Finset ℕ :=
  T.nodes.filter (fun w => w ≠ T.root ∧ T.par w = v)

/-- Subtree rooted at `v` in `T`. -/
def subtree (T : RootedTree) (v : ℕ) : Finset ℕ :=
  T.nodes.filter (fun w => T.isAnc v w)

lemma mem_subtree_iff (T : RootedTree) {v w : ℕ} :
    w ∈ T.subtree v ↔ w ∈ T.nodes ∧ T.isAnc v w := by
  simp [subtree]

lemma mem_children_iff (T : RootedTree) {v c : ℕ} :
    c ∈ T.children v ↔ c ∈ T.nodes ∧ c ≠ T.root ∧ T.par c = v := by
  simp [children]

lemma self_mem_subtree (T : RootedTree) {v : ℕ} (hv : v ∈ T.nodes) : v ∈ T.subtree v :=
  (T.mem_subtree_iff).mpr ⟨hv, T.isAnc_refl v⟩

lemma subtree_root (T : RootedTree) : T.subtree T.root = T.nodes := by
  ext w; simp only [mem_subtree_iff, and_iff_left_iff_imp]; exact fun hw => T.isAnc_root hw

lemma subtree_subset_of_isAnc (T : RootedTree) {u v : ℕ} (h : T.isAnc u v) :
    T.subtree v ⊆ T.subtree u := by
  intro w hw
  rw [mem_subtree_iff] at hw ⊢
  exact ⟨hw.1, T.isAnc_trans hw.1 h hw.2⟩

lemma subtree_child_disjoint (T : RootedTree) {v c₁ c₂ : ℕ}
    (hc₁ : c₁ ∈ T.children v) (hc₂ : c₂ ∈ T.children v) (hne : c₁ ≠ c₂) :
    Disjoint (T.subtree c₁) (T.subtree c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_subtree_iff] at hw₁ hw₂
  rw [mem_children_iff] at hc₁ hc₂
  -- Induct on `T.depth w` to show any common descendant of two distinct children is impossible.
  have haux : ∀ n w, w ∈ T.nodes → T.depth w = n → T.isAnc c₁ w → T.isAnc c₂ w → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw hdw h1 h2
      rcases (T.isAnc_iff_eq_or_par hw).mp h1 with rfl | ⟨hw_ne, hp1⟩
      · rcases (T.isAnc_iff_eq_or_par hw).mp h2 with hEq | ⟨hw_ne', hp2⟩
        · exact hne hEq.symm
        · rw [hc₁.2.2] at hp2
          have hd_c2 := T.isAnc_depth_le (T.par_mem c₁ hc₁.1 hc₁.2.1 |> fun h => by rwa [hc₁.2.2] at h) hp2
          have hd_v := T.depth_par c₂ hc₂.1 hc₂.2.1
          rw [hc₂.2.2] at hd_v
          omega
      · rcases (T.isAnc_iff_eq_or_par hw).mp h2 with rfl | ⟨_, hp2⟩
        · rw [hc₂.2.2] at hp1
          have hd_c1 := T.isAnc_depth_le (T.par_mem c₂ hc₂.1 hc₂.2.1 |> fun h => by rwa [hc₂.2.2] at h) hp1
          have hd_v := T.depth_par c₁ hc₁.1 hc₁.2.1
          rw [hc₁.2.2] at hd_v
          omega
        · have hdp := T.depth_par w hw hw_ne
          exact ih (T.depth (T.par w)) (by omega) (T.par w) (T.par_mem w hw hw_ne) rfl hp1 hp2
  exact haux (T.depth w) w hw₁.1 rfl hw₁.2 hw₂.2

lemma subtree_eq_insert_biUnion_children (T : RootedTree) {v : ℕ} (hv : v ∈ T.nodes) :
    T.subtree v = insert v ((T.children v).biUnion T.subtree) := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_biUnion, mem_subtree_iff, mem_children_iff]
  constructor
  · rintro ⟨hw, hanc⟩
    by_cases hvw : w = v
    · exact Or.inl hvw
    · right
      -- Induct on `T.depth w` to find the child of `v` that is an ancestor of `w`.
      have hfind : ∀ n w, w ∈ T.nodes → T.depth w = n → w ≠ v → T.isAnc v w →
          ∃ c, (c ∈ T.nodes ∧ c ≠ T.root ∧ T.par c = v) ∧ w ∈ T.nodes ∧ T.isAnc c w := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro w hw hdw hwv hanc
          rcases (T.isAnc_iff_eq_or_par hw).mp hanc with rfl | ⟨hw_ne, hp⟩
          · exact (hwv rfl).elim
          · by_cases hpv : T.par w = v
            · exact ⟨w, ⟨hw, hw_ne, hpv⟩, hw, T.isAnc_refl w⟩
            · have hdp := T.depth_par w hw hw_ne
              obtain ⟨c, hc, _, hcw⟩ := ih (T.depth (T.par w)) (by omega) (T.par w)
                (T.par_mem w hw hw_ne) rfl hpv hp
              exact ⟨c, hc, hw, T.isAnc_of_isAnc_par hw hw_ne hcw⟩
      exact hfind (T.depth w) w hw rfl hvw hanc
  · rintro (rfl | ⟨c, ⟨hc_mem, hc_ne, hc_par⟩, hw, hcw⟩)
    · exact ⟨hv, T.isAnc_refl _⟩
    · refine ⟨hw, T.isAnc_trans hw ?_ hcw⟩
      rw [← hc_par]
      exact T.isAnc_par hc_mem hc_ne

lemma not_mem_subtree_child (T : RootedTree) {v c : ℕ} (hc : c ∈ T.children v) :
    v ∉ T.subtree c := by
  intro hv
  rw [mem_children_iff] at hc
  rw [mem_subtree_iff] at hv
  have hd1 := T.isAnc_depth_le hv.1 hv.2
  have hd2 := T.depth_par c hc.1 hc.2.1
  rw [hc.2.2] at hd2
  omega

/-- Path going upward from `v` to its ancestor `u` (inclusive), built by recursion on `fuel`. -/
def pathUpFuel (T : RootedTree) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, v => [v]
  | n + 1, u, v => if u = v then [v] else v :: T.pathUpFuel n u (T.par v)

/-- Path going upward from `v` to `u` (`[v, par v, ..., u]`). -/
def pathUp (T : RootedTree) (u v : ℕ) : List ℕ :=
  T.pathUpFuel (T.depth v) u v

lemma pathUpFuel_props (T : RootedTree) :
    ∀ n u v, v ∈ T.nodes → T.depth v ≤ n → T.isAncFuel n u v →
      let P := T.pathUpFuel n u v
      P ≠ [] ∧
      P.head? = some v ∧
      P.getLast? = some u ∧
      (∀ w ∈ P, w ∈ T.subtree u ∧ T.isAnc w v) ∧
      (∀ (i : ℕ) (hi : i + 1 < P.length),
        P[i] ∈ T.nodes ∧ P[i] ≠ T.root ∧ T.par P[i] = P[i + 1]) := by
  intro n
  induction n with
  | zero =>
    intro u v hv hd hanc
    change u = v at hanc; subst hanc
    refine ⟨by simp [pathUpFuel], rfl, rfl, ?_, ?_⟩
    · intro w hw; simp only [pathUpFuel, List.mem_singleton] at hw; subst hw
      exact ⟨T.self_mem_subtree hv, T.isAnc_refl _⟩
    · intro i hi; simp [pathUpFuel] at hi
  | succ n ih =>
    intro u v hv hd hanc
    dsimp only
    unfold pathUpFuel
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      refine ⟨by simp, rfl, rfl, ?_, ?_⟩
      · intro w hw; simp only [List.mem_singleton] at hw; subst hw
        exact ⟨T.self_mem_subtree hv, T.isAnc_refl _⟩
      · intro i hi; simp at hi
    · simp only [huv, ↓reduceIte]
      rcases hanc with rfl | ⟨hv_ne, hp⟩
      · exact (huv rfl).elim
      · have hp_mem := T.par_mem v hv hv_ne
        have hdp := T.depth_par v hv hv_ne
        have hrec := ih u (T.par v) hp_mem (by omega) hp
        rcases hrec with ⟨hne', hhead', hlast', hmem', hstep'⟩
        have hv_anc : T.isAnc u v := (T.isAncFuel_eq_of_depth_le hv hd).mp (Or.inr ⟨hv_ne, hp⟩)
        refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
        · rw [List.getLast?_cons, hlast']; rfl
        · intro w hw
          simp only [List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact ⟨(T.mem_subtree_iff).mpr ⟨hv, hv_anc⟩, T.isAnc_refl w⟩
          · obtain ⟨hsu, hwp⟩ := hmem' w hw'
            exact ⟨hsu, T.isAnc_of_isAnc_par hv hv_ne hwp⟩
        · intro i hi
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have h0 : (T.pathUpFuel n u (T.par v))[0]'(List.length_pos_of_ne_nil hne') = T.par v := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne')] at hhead'
              exact Option.some.inj hhead'
            exact ⟨hv, hv_ne, h0.symm⟩
          | succ i =>
            simp only [List.getElem_cons_succ]
            exact hstep' i (by simp at hi; omega)

lemma pathUp_props (T : RootedTree) {u v : ℕ} (hv : v ∈ T.nodes) (hanc : T.isAnc u v) :
    let P := T.pathUp u v
    P ≠ [] ∧
    P.head? = some v ∧
    P.getLast? = some u ∧
    (∀ w ∈ P, w ∈ T.subtree u ∧ T.isAnc w v) ∧
    (∀ (i : ℕ) (hi : i + 1 < P.length),
      P[i] ∈ T.nodes ∧ P[i] ≠ T.root ∧ T.par P[i] = P[i + 1]) :=
  T.pathUpFuel_props (T.depth v) u v hv (le_refl _) hanc

/-- Delete the subtree rooted at `v ≠ T.root` from `T`, yielding a strictly smaller `RootedTree`. -/
def deleteSubtree (T : RootedTree) (v : ℕ) (hvr : v ≠ T.root) : RootedTree where
  nodes := T.nodes \ T.subtree v
  root := T.root
  par := T.par
  depth := T.depth
  root_mem := Finset.mem_sdiff.mpr ⟨T.root_mem, fun h => by
    have hanc := (T.mem_subtree_iff).mp h |>.2
    exact hvr (T.isAnc_antisymm (T.isAnc_mem T.root_mem hanc) T.root_mem hanc (T.isAnc_root (T.isAnc_mem T.root_mem hanc)))⟩
  par_mem := fun w hw hne => by
    rw [Finset.mem_sdiff] at hw ⊢
    refine ⟨T.par_mem w hw.1 hne, fun hp => hw.2 ?_⟩
    rw [mem_subtree_iff] at hp ⊢
    exact ⟨hw.1, T.isAnc_of_isAnc_par hw.1 hne hp.2⟩
  depth_par := fun w hw hne => T.depth_par w (Finset.mem_sdiff.mp hw).1 hne

lemma deleteSubtree_children_subset (T : RootedTree) (v : ℕ) (hvr : v ≠ T.root) (u : ℕ) :
    (T.deleteSubtree v hvr).children u ⊆ T.children u := by
  intro c hc
  rw [mem_children_iff] at hc ⊢
  exact ⟨(Finset.mem_sdiff.mp hc.1).1, hc.2⟩

/-- **Pruning**: keep only nodes whose subtree meets `L` (assuming `L ⊆ T.nodes` is nonempty). -/
def pruneTo (T : RootedTree) (L : Finset ℕ) (hL_sub : L ⊆ T.nodes) (hL_ne : L.Nonempty) :
    RootedTree where
  nodes := T.nodes.filter (fun v => (T.subtree v ∩ L).Nonempty)
  root := T.root
  par := T.par
  depth := T.depth
  root_mem := by
    rw [Finset.mem_filter]
    refine ⟨T.root_mem, ?_⟩
    rw [T.subtree_root, Finset.inter_eq_right.mpr hL_sub]
    exact hL_ne
  par_mem := fun v hv hne => by
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨T.par_mem v hv.1 hne, ?_⟩
    rcases hv.2 with ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, Finset.mem_inter.mpr ⟨T.subtree_subset_of_isAnc (T.isAnc_par hv.1 hne) hx.1, hx.2⟩⟩
  depth_par := fun v hv hne => T.depth_par v (Finset.mem_filter.mp hv).1 hne

/-- A tree path between two endpoints `a, b ∈ L` in `T`: a nonempty list of nodes in `T.nodes`
starting at `a`, ending at `b`, with consecutive vertices connected by a parent-child edge in `T`
and all strictly internal positions (`0 < i` and `i + 1 < P.length`) outside `L`. -/
def IsTreeLeafPath (T : RootedTree) (L : Finset ℕ) (P : List ℕ) (a b : ℕ) : Prop :=
  a ∈ L ∧ b ∈ L ∧ a ≠ b ∧
  P ≠ [] ∧ P.head? = some a ∧ P.getLast? = some b ∧
  (∀ w ∈ P, w ∈ T.nodes) ∧
  (∀ (i : ℕ) (hi : i < P.length), 0 < i → i + 1 < P.length → P[i]'hi ∉ L) ∧
  (∀ (i : ℕ) (hi : i + 1 < P.length),
    (P[i] ≠ T.root ∧ T.par P[i] = P[i + 1]) ∨
    (P[i + 1] ≠ T.root ∧ T.par P[i + 1] = P[i]))

/-- **`[KPS, Claim 5.9]`** (rooted tree form): if `T` is a `RootedTree`, `L ⊆ T.nodes` is a set of
leaves (`T.root ∉ L` and every `x ∈ L` has `T.children x = ∅`), and every non-leaf vertex
`v ∈ T.nodes \ L` has at most `D` children (`2 ≤ D`), then `T` contains at least `L.card / D`
pairwise vertex-disjoint `IsTreeLeafPath`s between distinct leaves in `L`. -/
theorem kps_claim_5_9 (D : ℕ) (hD : 2 ≤ D) :
    ∀ n (T : RootedTree) (L : Finset ℕ), T.nodes.card = n →
      L ⊆ T.nodes → T.root ∉ L →
      (∀ x ∈ L, T.children x = ∅) →
      (∀ v ∈ T.nodes, v ∉ L → (T.children v).card ≤ D) →
      ∃ (P : Fin (L.card / D) → List ℕ) (a b : Fin (L.card / D) → ℕ),
        (∀ m, T.IsTreeLeafPath L (P m) (a m) (b m)) ∧
        (∀ m₁ m₂, m₁ ≠ m₂ → ∀ w, w ∈ P m₁ → w ∉ P m₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T L hcard hL_sub hroot_nL hL_leaf hdeg
    by_cases hsmall : L.card < D
    · have h0 : L.card / D = 0 := Nat.div_eq_of_lt hsmall
      rw [h0]
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩
    have hL_ge : 2 ≤ L.card := by omega
    -- Set of nodes whose subtree contains ≥ 2 leaves of `L`.
    let good : Finset ℕ := T.nodes.filter (fun v => 2 ≤ (T.subtree v ∩ L).card)
    have hgood_ne : good.Nonempty := by
      refine ⟨T.root, Finset.mem_filter.mpr ⟨T.root_mem, ?_⟩⟩
      rw [T.subtree_root, Finset.inter_eq_right.mpr hL_sub]
      exact hL_ge
    obtain ⟨v, hv_good, hv_max⟩ := Finset.exists_max_image good T.depth hgood_ne
    have hv_mem : v ∈ T.nodes := (Finset.mem_filter.mp hv_good).1
    have hv_cnt : 2 ≤ (T.subtree v ∩ L).card := (Finset.mem_filter.mp hv_good).2
    -- `v ∉ L` because every leaf `x ∈ L` has `subtree x = {x}` (card 1 < 2).
    have hv_nL : v ∉ L := by
      intro hvL
      have hsub_v : T.subtree v = {v} := by
        rw [T.subtree_eq_insert_biUnion_children hv_mem, hL_leaf v hvL, Finset.biUnion_empty]
        simp
      rw [hsub_v] at hv_cnt
      have hle : ({v} ∩ L).card ≤ ({v} : Finset ℕ).card := Finset.card_le_card Finset.inter_subset_left
      simp at hle; omega
    -- Every child `c ∈ T.children v` has `(T.subtree c ∩ L).card ≤ 1` (by maximality of `T.depth v`).
    have hc_le1 : ∀ c ∈ T.children v, (T.subtree c ∩ L).card ≤ 1 := by
      intro c hc
      by_contra hgt
      have hc_good : c ∈ good := Finset.mem_filter.mpr ⟨(T.mem_children_iff).mp hc |>.1, by omega⟩
      have hle := hv_max c hc_good
      have hdp := T.depth_par c ((T.mem_children_iff).mp hc).1 ((T.mem_children_iff).mp hc).2.1
      rw [((T.mem_children_iff).mp hc).2.2] at hdp
      omega
    -- Partition `T.subtree v ∩ L` across `T.children v`.
    have hpart : T.subtree v ∩ L = (T.children v).biUnion (fun c => T.subtree c ∩ L) := by
      rw [T.subtree_eq_insert_biUnion_children hv_mem]
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_biUnion]
      constructor
      · rintro ⟨rfl | ⟨c, hc, hxc⟩, hxL⟩
        · exact (hv_nL hxL).elim
        · exact ⟨c, hc, hxc, hxL⟩
      · rintro ⟨c, hc, hxc, hxL⟩
        exact ⟨Or.inr ⟨c, hc, hxc⟩, hxL⟩
    have hpw_disj : Set.PairwiseDisjoint (↑(T.children v) : Set ℕ) (fun c => T.subtree c ∩ L) := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (T.subtree_child_disjoint hc₁ hc₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hcard_sum : (T.subtree v ∩ L).card = ∑ c ∈ T.children v, (T.subtree c ∩ L).card := by
      rw [hpart, Finset.card_biUnion hpw_disj]
    have hv_leD : (T.subtree v ∩ L).card ≤ D := by
      calc (T.subtree v ∩ L).card
          = ∑ c ∈ T.children v, (T.subtree c ∩ L).card := hcard_sum
        _ ≤ ∑ _c ∈ T.children v, 1 := Finset.sum_le_sum (fun c hc => hc_le1 c hc)
        _ = (T.children v).card := by simp
        _ ≤ D := hdeg v hv_mem hv_nL
    -- Find two distinct children `c₁, c₂ ∈ T.children v` each containing a leaf `a, b ∈ L`.
    let active := (T.children v).filter (fun c => (T.subtree c ∩ L).Nonempty)
    have hactive_ge2 : 2 ≤ active.card := by
      have hsum_act : ∑ c ∈ T.children v, (T.subtree c ∩ L).card ≤ active.card := by
        calc ∑ c ∈ T.children v, (T.subtree c ∩ L).card
            = ∑ c ∈ active, (T.subtree c ∩ L).card := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro c hc hna
              simp only [Finset.mem_filter, not_and, Finset.not_nonempty_iff_eq_empty] at hna
              rw [hna hc, Finset.card_empty]
          _ ≤ ∑ _c ∈ active, 1 := Finset.sum_le_sum (fun c hc => hc_le1 c (Finset.mem_filter.mp hc).1)
          _ = active.card := by simp
      omega
    obtain ⟨c₁, hc₁_a, c₂, hc₂_a, hc_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < active.card)
    have hc₁ : c₁ ∈ T.children v := (Finset.mem_filter.mp hc₁_a).1
    have hc₂ : c₂ ∈ T.children v := (Finset.mem_filter.mp hc₂_a).1
    obtain ⟨a, ha_in⟩ := (Finset.mem_filter.mp hc₁_a).2
    obtain ⟨b, hb_in⟩ := (Finset.mem_filter.mp hc₂_a).2
    have ha_sub : a ∈ T.subtree c₁ := (Finset.mem_inter.mp ha_in).1
    have ha_L : a ∈ L := (Finset.mem_inter.mp ha_in).2
    have hb_sub : b ∈ T.subtree c₂ := (Finset.mem_inter.mp hb_in).1
    have hb_L : b ∈ L := (Finset.mem_inter.mp hb_in).2
    have hab_ne : a ≠ b := fun h => by
      subst h
      exact Finset.disjoint_left.mp (T.subtree_child_disjoint hc₁ hc₂ hc_ne) ha_sub hb_sub
    -- Build the leaf-to-leaf path `P₀` inside `T.subtree v`: `pathUp c₁ a ++ [v] ++ (pathUp c₂ b).reverse`.
    have hP1 := T.pathUp_props ((T.mem_subtree_iff).mp ha_sub).1 ((T.mem_subtree_iff).mp ha_sub).2
    have hP2 := T.pathUp_props ((T.mem_subtree_iff).mp hb_sub).1 ((T.mem_subtree_iff).mp hb_sub).2
    rcases hP1 with ⟨hP1_ne, hP1_head, hP1_last, hP1_mem, hP1_step⟩
    rcases hP2 with ⟨hP2_ne, hP2_head, hP2_last, hP2_mem, hP2_step⟩
    let L1 := T.pathUp c₁ a
    let L2 := T.pathUp c₂ b
    let P₀ : List ℕ := L1 ++ (v :: L2.reverse)
    have hL1_pos : 0 < L1.length := List.length_pos_of_ne_nil hP1_ne
    have hL2_pos : 0 < L2.length := List.length_pos_of_ne_nil hP2_ne
    have hP₀_len : P₀.length = L1.length + 1 + L2.length := by
      simp only [P₀, List.length_append, List.length_cons, List.length_reverse]; omega
    have hP₀_get_lt : ∀ (i : ℕ) (hi : i < L1.length),
        P₀[i]'(by omega) = L1[i]'hi := fun i hi => by
      simp only [P₀, List.getElem_append_left hi]
    have hP₀_get_mid : P₀[L1.length]'(by omega) = v := by
      simp only [P₀, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
    have hP₀_get_gt : ∀ (k : ℕ) (hk : k < L2.length),
        P₀[L1.length + 1 + k]'(by omega) = L2[L2.length - 1 - k]'(by omega) := fun k hk => by
      simp only [P₀, List.getElem_append_right (by omega : L1.length ≤ L1.length + 1 + k)]
      have hs : L1.length + 1 + k - L1.length = k + 1 := by omega
      simp only [hs, List.getElem_cons_succ, List.getElem_reverse]
    have hP₀_in_sub : ∀ w ∈ P₀, w ∈ T.subtree v := by
      intro w hw
      simp only [P₀, List.mem_append, List.mem_cons, List.mem_reverse] at hw
      rcases hw with h1 | rfl | h2
      · exact T.subtree_subset_of_isAnc (by rw [← ((T.mem_children_iff).mp hc₁).2.2]; exact T.isAnc_par ((T.mem_children_iff).mp hc₁).1 ((T.mem_children_iff).mp hc₁).2.1) (hP1_mem w h1).1
      · exact T.self_mem_subtree hv_mem
      · exact T.subtree_subset_of_isAnc (by rw [← ((T.mem_children_iff).mp hc₂).2.2]; exact T.isAnc_par ((T.mem_children_iff).mp hc₂).1 ((T.mem_children_iff).mp hc₂).2.1) (hP2_mem w h2).1
    have hP₀_path : T.IsTreeLeafPath L P₀ a b := by
      have hL1_len_eq : (T.pathUp c₁ a).length = L1.length := rfl
      have hL2_len_eq : (T.pathUp c₂ b).length = L2.length := rfl
      refine ⟨ha_L, hb_L, hab_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [P₀]
      · dsimp only [P₀, L1]
        rw [List.head?_append_of_ne_nil _ hP1_ne]
        exact hP1_head
      · dsimp only [P₀]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_cons, List.getLast?_reverse, hP2_head]
        rfl
      · intro w hw; exact ((T.mem_subtree_iff).mp (hP₀_in_sub w hw)).1
      · intro i hi hi0 hi1 hwL
        by_cases h1 : i < L1.length
        · rw [hP₀_get_lt i h1] at hwL
          have hst := hP1_step (i - 1) (by omega)
          have hpar : T.par (L1[i - 1]'(by omega)) = L1[i]'h1 := by
            have hs : i - 1 + 1 = i := by omega
            simpa [hs] using hst.2.2
          have hc : L1[i - 1]'(by omega) ∈ T.children (L1[i]'h1) :=
            (T.mem_children_iff).mpr ⟨hst.1, hst.2.1, hpar⟩
          rw [hL_leaf _ hwL] at hc; exact Finset.notMem_empty _ hc
        · by_cases h2 : i = L1.length
          · subst h2; rw [hP₀_get_mid] at hwL; exact hv_nL hwL
          · let k := i - L1.length - 1
            have hk : k < L2.length := by omega
            have hi_eq : i = L1.length + 1 + k := by omega
            have heq : P₀[i]'hi = L2[L2.length - 1 - k]'(by omega) := by
              simpa [hi_eq] using hP₀_get_gt k hk
            rw [heq] at hwL
            have hidx_pos : 0 < L2.length - 1 - k := by omega
            have hst := hP2_step (L2.length - 1 - k - 1) (by omega)
            have hpar : T.par (L2[L2.length - 1 - k - 1]'(by omega)) = L2[L2.length - 1 - k]'(by omega) := by
              have hs : L2.length - 1 - k - 1 + 1 = L2.length - 1 - k := by omega
              simpa [hs] using hst.2.2
            have hc : L2[L2.length - 1 - k - 1]'(by omega) ∈ T.children (L2[L2.length - 1 - k]'(by omega)) :=
              (T.mem_children_iff).mpr ⟨hst.1, hst.2.1, hpar⟩
            rw [hL_leaf _ hwL] at hc; exact Finset.notMem_empty _ hc
      · intro i hi
        by_cases h1 : i + 1 < L1.length
        · rw [hP₀_get_lt i (by omega), hP₀_get_lt (i + 1) h1]
          exact Or.inl ⟨(hP1_step i h1).2.1, (hP1_step i h1).2.2⟩
        · by_cases h2 : i + 1 = L1.length
          · have hlast : L1[L1.length - 1]'(by omega) = c₁ := by
              rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hP1_last
              exact Option.some.inj hP1_last
            have heq1 : P₀[i] = c₁ := by
              rw [hP₀_get_lt i (by omega)]
              have hi_eq : i = L1.length - 1 := by omega
              simpa [hi_eq] using hlast
            have heq2 : P₀[i + 1] = v := by simpa [h2] using hP₀_get_mid
            rw [heq1, heq2]
            exact Or.inl ⟨((T.mem_children_iff).mp hc₁).2.1, ((T.mem_children_iff).mp hc₁).2.2⟩
          · by_cases h3 : i = L1.length
            · have hlast : L2[L2.length - 1]'(by omega) = c₂ := by
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hP2_last
                exact Option.some.inj hP2_last
              have heq1 : P₀[i] = v := by simpa [h3] using hP₀_get_mid
              have heq2 : P₀[i + 1] = c₂ := by
                have hgt0 := hP₀_get_gt 0 hL2_pos
                have hs : i + 1 = L1.length + 1 + 0 := by omega
                simpa [hs] using hgt0.trans (by simpa using hlast)
              rw [heq1, heq2]
              exact Or.inr ⟨((T.mem_children_iff).mp hc₂).2.1, ((T.mem_children_iff).mp hc₂).2.2⟩
            · let k := i - L1.length - 1
              have hk : k + 1 < L2.length := by omega
              have hs1 : i = L1.length + 1 + k := by omega
              have hs2 : i + 1 = L1.length + 1 + (k + 1) := by omega
              have heq1 : P₀[i] = L2[L2.length - 1 - k]'(by omega) := by
                simpa [hs1] using hP₀_get_gt k (by omega)
              have heq2 : P₀[i + 1] = L2[L2.length - 1 - (k + 1)]'(by omega) := by
                simpa [hs2] using hP₀_get_gt (k + 1) hk
              rw [heq1, heq2]
              let idx := L2.length - 1 - (k + 1)
              have hidx : idx + 1 < L2.length := by omega
              have hidx_eq : L2.length - 1 - k = idx + 1 := by omega
              have hstep := hP2_step idx hidx
              refine Or.inr ⟨hstep.2.1, ?_⟩
              simpa only [idx, hidx_eq] using hstep.2.2
    -- Now split on `v = T.root` vs `v ≠ T.root`.
    by_cases hvr : v = T.root
    · subst hvr
      rw [T.subtree_root, Finset.inter_eq_right.mpr hL_sub] at hv_leD
      have hdiv1 : L.card / D = 1 := by
        have h1 : 1 ≤ L.card / D := Nat.div_pos (by omega) (by omega)
        have h2 : L.card / D ≤ 1 := by
          have : L.card < 2 * D := by omega
          exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
        omega
      rw [hdiv1]
      exact ⟨fun _ => P₀, fun _ => a, fun _ => b, fun _ => hP₀_path,
        fun m₁ m₂ hne => (hne (Fin.ext (by omega))).elim⟩
    · -- `v ≠ T.root`: recurse on `T' = T.deleteSubtree v hvr` and `L' = L \ T.subtree v`!
      let T' := T.deleteSubtree v hvr
      let L' := L \ T.subtree v
      have hsub_ne : (T.subtree v).Nonempty := ⟨v, T.self_mem_subtree hv_mem⟩
      have hcard_lt : T'.nodes.card < n := by
        rw [← hcard]
        change (T.nodes \ T.subtree v).card < T.nodes.card
        have hsub : T.subtree v ⊆ T.nodes := Finset.filter_subset _ _
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have hpos : 0 < (T.subtree v).card := Finset.card_pos.mpr hsub_ne
        have hle : (T.subtree v).card ≤ T.nodes.card := Finset.card_le_card hsub
        omega
      have hL'_sub : L' ⊆ T'.nodes := Finset.sdiff_subset_sdiff hL_sub (Finset.Subset.refl _)
      have hroot'_nL' : T'.root ∉ L' := fun h => hroot_nL (Finset.mem_sdiff.mp h).1
      have hL'_leaf : ∀ x ∈ L', T'.children x = ∅ := by
        intro x hx
        have hsub := T.deleteSubtree_children_subset v hvr x
        rw [hL_leaf x (Finset.mem_sdiff.mp hx).1] at hsub
        exact Finset.subset_empty.mp hsub
      have hdeg' : ∀ u ∈ T'.nodes, u ∉ L' → (T'.children u).card ≤ D := by
        intro u hu hu_nL'
        have hu_T : u ∈ T.nodes := (Finset.mem_sdiff.mp hu).1
        have hu_nsub : u ∉ T.subtree v := (Finset.mem_sdiff.mp hu).2
        have hu_nL : u ∉ L := fun h => hu_nL' (Finset.mem_sdiff.mpr ⟨h, hu_nsub⟩)
        exact le_trans (Finset.card_le_card (T.deleteSubtree_children_subset v hvr u)) (hdeg u hu_T hu_nL)
      obtain ⟨P', a', b', hP'_path, hP'_disj⟩ :=
        ih T'.nodes.card hcard_lt T' L' rfl hL'_sub hroot'_nL' hL'_leaf hdeg'
      have hL'_card : L.card ≤ L'.card + D := by
        have h1 : L.card = L'.card + (T.subtree v ∩ L).card := by
          have := Finset.card_sdiff_add_card_inter L (T.subtree v)
          rw [Finset.inter_comm] at this
          dsimp only [L']; omega
        omega
      have hdiv_le : L.card / D ≤ L'.card / D + 1 := by
        have h1 : L.card / D ≤ (L'.card + D) / D := Nat.div_le_div_right hL'_card
        rw [Nat.add_div_right _ (by omega)] at h1
        exact h1
      let P : Fin (L.card / D) → List ℕ := fun m =>
        if h : m.1 = 0 then P₀ else P' ⟨m.1 - 1, by omega⟩
      let af : Fin (L.card / D) → ℕ := fun m =>
        if h : m.1 = 0 then a else a' ⟨m.1 - 1, by omega⟩
      let bf : Fin (L.card / D) → ℕ := fun m =>
        if h : m.1 = 0 then b else b' ⟨m.1 - 1, by omega⟩
      have hlift : ∀ (k : Fin (L'.card / D)), T.IsTreeLeafPath L (P' k) (a' k) (b' k) := by
        intro k
        rcases hP'_path k with ⟨ha', hb', hab', hne', hhd', htl', hmem', hint', hst'⟩
        refine ⟨(Finset.mem_sdiff.mp ha').1, (Finset.mem_sdiff.mp hb').1, hab', hne', hhd', htl',
          fun w hw => (Finset.mem_sdiff.mp (hmem' w hw)).1,
          fun i hi hi0 hi1 hwL => hint' i hi hi0 hi1 (Finset.mem_sdiff.mpr ⟨hwL, (Finset.mem_sdiff.mp (hmem' _ (List.getElem_mem hi))).2⟩),
          hst'⟩
      refine ⟨P, af, bf, ?_, ?_⟩
      · intro m
        dsimp only [P, af, bf]
        split_ifs with h0
        · exact hP₀_path
        · exact hlift ⟨m.1 - 1, by omega⟩
      · intro m₁ m₂ hne w hw₁ hw₂
        dsimp only [P] at hw₁ hw₂
        split_ifs at hw₁ hw₂ with h1 h2 h2
        · exact hne (Fin.ext (by omega))
        · exact (Finset.mem_sdiff.mp ((hP'_path ⟨m₂.1 - 1, by omega⟩).2.2.2.2.2.2.1 w hw₂)).2 (hP₀_in_sub w hw₁)
        · exact (Finset.mem_sdiff.mp ((hP'_path ⟨m₁.1 - 1, by omega⟩).2.2.2.2.2.2.1 w hw₁)).2 (hP₀_in_sub w hw₂)
        · exact hP'_disj ⟨m₁.1 - 1, by omega⟩ ⟨m₂.1 - 1, by omega⟩
            (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))) w hw₁ hw₂

end RootedTree

/-! ## Section 3: Main Theorem — `[KPS, Lemma 5.7]` -/

/-- Absorbing `k` vertex-disjoint interior paths inside `M.branchSet (q * q)` into `cellA m`
turns `grid q q` plus matching edges `(cellA m, cellB m)` into a minor of `G`. -/
lemma gridPlusMatching_minor_of_apexModel {q k : ℕ} {G : Graph} {M : MinorModel}
    (hM : M.IsModel (apexGrid q) G)
    (cellA cellB : Fin k → Fin (q * q))
    (hAA_inj : Function.Injective cellA)
    (midP : Fin k → List ℕ)
    (hmid_sub : ∀ m, ∀ w ∈ midP m, w ∈ M.branchSet (q * q))
    (hmid_conn : ∀ m, G.IsConnectedSet ({v | v ∈ midP m} ∪ M.branchSet (cellA m).1))
    (hmid_adj : ∀ m, ∃ v ∈ {v | v ∈ midP m} ∪ M.branchSet (cellA m).1,
      ∃ z ∈ M.branchSet (cellB m).1, G.adj.Adj v z)
    (hmid_disj : ∀ m₁ m₂ : Fin k, m₁ ≠ m₂ → ∀ w, w ∈ midP m₁ → w ∉ midP m₂) :
    ({ n := q * q
       edges := (grid q q).edges ++ (List.finRange k).map (fun m => ((cellA m).1, (cellB m).1)) } : Graph).HasMinor G := by
  classical
  let H_match : Graph := {
    n := q * q
    edges := (grid q q).edges ++ (List.finRange k).map (fun m => ((cellA m).1, (cellB m).1))
  }
  have hH_val : H_match.IsValid := by
    intro e he
    simp only [H_match, List.mem_append, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with hg | ⟨m, rfl⟩
    · exact grid_isValid q q e hg
    · exact ⟨(cellA m).2, (cellB m).2⟩
  let B : Fin H_match.n → List ℕ := fun x =>
    if hm : ∃ m : Fin k, (cellA m).1 = x.1 then
      M.branch.getD x.1 [] ++ midP (Classical.choose hm)
    else
      M.branch.getD x.1 []
  have hB_at_A : ∀ m : Fin k, B (cellA m) = M.branch.getD (cellA m).1 [] ++ midP m := by
    intro m
    have hex : ∃ m' : Fin k, (cellA m').1 = (cellA m).1 := ⟨m, rfl⟩
    dsimp only [B]
    simp only [hex, ↓reduceDIte]
    have huniq : Classical.choose hex = m := hAA_inj (Fin.ext (Classical.choose_spec hex))
    rw [huniq]
  have hM_grid_adj : ∀ {a b}, (grid q q).adj.Adj a b →
      ∃ va ∈ M.branchSet a, ∃ vb ∈ M.branchSet b, G.adj.Adj va vb := by
    intro a b hab
    have hab' := apexGrid_adj_grid hab
    rcases hab' with ⟨hne, e, he, hjoins⟩
    rw [List.mem_iff_getElem] at he
    rcases he with ⟨j, hj, rfl⟩
    have hedge : (apexGrid q).edge ⟨j, hj⟩ = (apexGrid q).edges[j]'hj := rfl
    have hval := apexGrid_isValid q ((apexGrid q).edge ⟨j, hj⟩) (List.getElem_mem hj)
    obtain ⟨hm, va, hva, vb, hvb, hgj⟩ := hM.2.2.2.2.2 ⟨j, hj⟩
    have hne' : ((apexGrid q).edge ⟨j, hj⟩).1 ≠ ((apexGrid q).edge ⟨j, hj⟩).2 := by
      rw [hedge]; rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro heq <;> exact hne (by omega)
    have hvne : va ≠ vb := fun h => by
      subst h; exact Set.disjoint_left.mp (hM.2.2.2.2.1 _ hval.1 _ hval.2 hne') hva hvb
    have hadj : G.adj.Adj va vb := ⟨hvne, G.edge ⟨M.edge.getD j 0, hm⟩, List.getElem_mem hm, hgj⟩
    rw [hedge] at hva hvb
    rcases hjoins with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨va, h1 ▸ hva, vb, h2 ▸ hvb, hadj⟩
    · exact ⟨vb, h2 ▸ hvb, va, h1 ▸ hva, hadj.symm⟩
  have hlt_apex : ∀ x : Fin H_match.n, x.1 < (apexGrid q).n := fun x =>
    Nat.lt_succ_of_lt x.2
  obtain ⟨MG, hMG, _⟩ := exists_minorModel_of_branches (H := H_match) (G := G) hH_val B
    (fun x v hv => by
      dsimp only [B] at hv
      split_ifs at hv with hm
      · rw [List.mem_append] at hv
        rcases hv with h1 | h2
        · exact hM.2.2.1 x.1 (hlt_apex x) v h1
        · exact hM.2.2.1 (q * q) (Nat.lt_succ_self _) v (hmid_sub _ v h2)
      · exact hM.2.2.1 x.1 (hlt_apex x) v hv)
    (fun x => by
      dsimp only [B]
      split_ifs with hm
      · have hEq : (cellA (Classical.choose hm)).1 = x.1 := Classical.choose_spec hm
        have hc := hmid_conn (Classical.choose hm)
        rw [hEq] at hc
        convert hc using 1
        ext v; simp only [Set.mem_ofPred_eq, List.mem_append, Set.mem_union, MinorModel.branchSet]
        exact or_comm
      · exact hM.2.2.2.1 x.1 (hlt_apex x))
    (fun x₁ x₂ hne => by
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      have hcls : ∀ (x : Fin H_match.n), v ∈ B x →
          v ∈ M.branchSet x.1 ∨ ∃ m : Fin k, (cellA m).1 = x.1 ∧ v ∈ midP m := by
        intro x hv
        dsimp only [B] at hv
        split_ifs at hv with hm
        · rw [List.mem_append] at hv
          rcases hv with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨Classical.choose hm, Classical.choose_spec hm, h2⟩
        · exact Or.inl hv
      rcases hcls x₁ hv₁ with h1 | ⟨m₁, hm₁, h1⟩ <;> rcases hcls x₂ hv₂ with h2 | ⟨m₂, hm₂, h2⟩
      · exact Set.disjoint_left.mp
          (hM.2.2.2.2.1 x₁.1 (hlt_apex x₁) x₂.1 (hlt_apex x₂) (fun h => hne (Fin.ext h))) h1 h2
      · exact Set.disjoint_left.mp
          (hM.2.2.2.2.1 x₁.1 (hlt_apex x₁) (q * q) (Nat.lt_succ_self _) (Nat.ne_of_lt x₁.2))
          h1 (hmid_sub m₂ v h2)
      · exact Set.disjoint_left.mp
          (hM.2.2.2.2.1 (q * q) (Nat.lt_succ_self _) x₂.1 (hlt_apex x₂) (Nat.ne_of_gt x₂.2))
          (hmid_sub m₁ v h1) h2
      · have hmne : m₁ ≠ m₂ := fun h => hne (Fin.ext (by rw [← hm₁, ← hm₂, h]))
        exact hmid_disj m₁ m₂ hmne v h1 h2)
    (fun j => by
      have hmem := List.getElem_mem j.2
      change H_match.edge j ∈ H_match.edges at hmem
      simp only [H_match, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hmem
      have hbase_mem : ∀ (x : Fin H_match.n) (v : ℕ), v ∈ M.branchSet x.1 → v ∈ B x := by
        intro x v hv
        change v ∈ M.branch.getD x.1 [] at hv
        dsimp only [B]; split_ifs
        · exact List.mem_append_left _ hv
        · exact hv
      rcases hmem with hg | ⟨m, hm⟩
      · have hne_g := (grid_isSimple q q).2.1 _ hg
        have hv_g := grid_isValid q q _ hg
        have hadj_g : (grid q q).adj.Adj (H_match.edge j).1 (H_match.edge j).2 :=
          ⟨hne_g, H_match.edge j, hg, Or.inl ⟨rfl, rfl⟩⟩
        obtain ⟨va, hva, vb, hvb, hadj⟩ := hM_grid_adj hadj_g
        exact ⟨hv_g.1, hv_g.2, va, hbase_mem ⟨_, hv_g.1⟩ va hva, vb, hbase_mem ⟨_, hv_g.2⟩ vb hvb, hadj⟩
      · have h1 : (H_match.edge j).1 = (cellA m).1 := congrArg Prod.fst hm.symm
        have h2 : (H_match.edge j).2 = (cellB m).1 := congrArg Prod.snd hm.symm
        obtain ⟨va, hva, vb, hvb, hadj⟩ := hmid_adj m
        refine ⟨h1 ▸ (cellA m).2, h2 ▸ (cellB m).2, va, ?_, vb, ?_, hadj⟩
        · have hfin : (⟨(H_match.edge j).1, h1 ▸ (cellA m).2⟩ : Fin H_match.n) = cellA m :=
            Fin.ext h1
          rw [hfin, hB_at_A m, List.mem_append]
          rcases hva with hmid_v | hbr_v
          · exact Or.inr hmid_v
          · exact Or.inl hbr_v
        · exact hbase_mem ⟨(H_match.edge j).2, h2 ▸ (cellB m).2⟩ vb (by dsimp only; rwa [h2]))
  exact ⟨MG, hMG⟩

end MinorDecomp
