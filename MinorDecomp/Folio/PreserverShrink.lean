module

public import MinorDecomp.Folio.Exchange
public import MinorDecomp.Folio.GenericFolio
public import MinorDecomp.Lean.Defs
public import Mathlib.Computability.Partrec
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Folio preserver shrinking: foundations & separation replacement

This file provides the foundational graph operations and separation replacement lemma used for
Lemma 6.13 of Korhonen, Pilipczuk, and Stamoulis (*Minor Containment and Disjoint Paths in
Almost-Linear Time*, `arXiv:2404.03958v1`, pp. 53–54), used in Section 14 of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026):

1. **Simple shadow, relabeling, and minimal `(Finset.range k, δ)`-folio preservers**:
   `folioSimpleShadow`, `induceSorted`, `normalizeForNames`, `deleteVertReindex`, `PreservesRange`,
   `IsMinimalPreserver`, and `exists_minimalPreserver`.
2. **Separation replacement (`minimalPreserver_separation_le`)**:
   In a vertex-minimal simple `(Finset.range k, δ)`-folio preserver `H`, for any separation
   `(A, B)` of `H` with `Finset.range k ⊆ A` and separator `S = A ∩ B`, any valid graph `P'` on
   `S.card` terminals realizing the same named adjacencies on `S` and detail-`δ` folio on `S` as
   `H[B]` satisfies `B.card ≤ P'.n` (via `lemma_14_2_folio`).
-/

namespace MinorDecomp

@[expose] public section

/-! ## Section 1: Simple shadow, sorted induced subgraphs, and relabeling -/

/-- Simple shadow of a graph `G`: keeps `G.n` vertices and retains one canonical copy `(u, v)`
(`u < v < G.n`) for every adjacency `G.adj.Adj u v`. -/
noncomputable def folioSimpleShadow (G : Graph) : Graph where
  n := G.n
  edges :=
    letI := Classical.decRel G.adj.Adj
    ((List.range G.n).flatMap fun u =>
      (List.range G.n).filterMap fun v =>
        if u < v ∧ G.adj.Adj u v then some (u, v) else none)

lemma mem_folioSimpleShadow_edges {G : Graph} {e : ℕ × ℕ} :
    e ∈ (folioSimpleShadow G).edges ↔ e.1 < e.2 ∧ e.2 < G.n ∧ G.adj.Adj e.1 e.2 := by
  classical
  simp only [folioSimpleShadow, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    split_ifs at h with huv
    · cases h; exact ⟨huv.1, hv, huv.2⟩
  · rintro ⟨h1, h2, hadj⟩
    refine ⟨e.1, by omega, e.2, h2, ?_⟩
    simp only [h1, hadj, and_self, ↓reduceIte]

theorem folioSimpleShadow_isSimple (G : Graph) : (folioSimpleShadow G).IsSimple := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases mem_folioSimpleShadow_edges.mp he with ⟨h1, h2, _⟩
    exact ⟨by change e.1 < G.n; omega, h2⟩
  · intro e he
    rcases mem_folioSimpleShadow_edges.mp he with ⟨h1, _, _⟩
    omega
  · classical
    unfold folioSimpleShadow
    simp only [List.map_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro u _
      have hnd_fm : ((List.range G.n).filterMap fun v =>
          if u < v ∧ G.adj.Adj u v then some (u, v) else none).Nodup := by
        refine (List.nodup_range).filterMap (fun v₁ v₂ e h1 h2 => ?_)
        split_ifs at h1 h2
        · simp only [Option.mem_def, Option.some.injEq] at h1 h2
          exact (Prod.mk.inj (h1.trans h2.symm)).2
        · exact absurd h2 (Option.not_mem_none e)
        · exact absurd h1 (Option.not_mem_none e)
        · exact absurd h1 (Option.not_mem_none e)
      refine List.Nodup.map_on (fun e₁ he₁ e₂ he₂ heq => ?_) hnd_fm
      simp only [List.mem_filterMap, List.mem_range] at he₁ he₂
      rcases he₁ with ⟨v₁, _, h1⟩; rcases he₂ with ⟨v₂, _, h2⟩
      split_ifs at h1 h2
      cases h1; cases h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h3, h4⟩
      · rfl
      · omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_range] at hi hj
      simp only [List.getElem_range]
      intro e he1 he2
      simp only [List.mem_map, List.mem_filterMap, List.mem_range] at he1 he2
      rcases he1 with ⟨e1, ⟨v1, _, h1⟩, rfl⟩
      rcases he2 with ⟨e2, ⟨v2, _, h2⟩, heq⟩
      split_ifs at h1 h2
      cases h1; cases h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h3, _⟩ | ⟨h3, h4⟩ <;> omega

theorem folioSimpleShadow_adj {G : Graph} (hG : G.IsValid) : (folioSimpleShadow G).adj = G.adj := by
  ext u v
  constructor
  · rintro ⟨_, e, he, hj⟩
    rcases mem_folioSimpleShadow_edges.mp he with ⟨_, _, hadj⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm
  · intro hadj
    have hlt := hG.adj_lt hadj
    have hne := G.adj.ne_of_adj hadj
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨hne, (u, v), mem_folioSimpleShadow_edges.mpr ⟨h, hlt.2, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (v, u), mem_folioSimpleShadow_edges.mpr ⟨h, hlt.1, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem folio_eq_of_n_adj {G₁ G₂ : Graph} (hn : G₁.n = G₂.n) (hadj : G₁.adj = G₂.adj)
    (X : Finset ℕ) (δ : ℕ) : folio G₁ X δ = folio G₂ X δ := by
  rw [folio_eq_iff]
  intro R _
  constructor
  · rintro ⟨M⟩
    refine ⟨RowModel.mkOfAdj M.branch (fun u v hv => hn ▸ M.branch_subset u v hv)
      (fun u => by dsimp only [Graph.IsConnectedSet]; rw [← hadj]; exact M.branch_connected u)
      M.branch_disjoint M.branch_inter_names fun u v huv => ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
    exact ⟨a, ha, b, hb, hadj ▸ hab⟩
  · rintro ⟨M⟩
    refine ⟨RowModel.mkOfAdj M.branch (fun u v hv => hn.symm ▸ M.branch_subset u v hv)
      (fun u => by dsimp only [Graph.IsConnectedSet]; rw [hadj]; exact M.branch_connected u)
      M.branch_disjoint M.branch_inter_names fun u v huv => ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
    exact ⟨a, ha, b, hb, hadj.symm ▸ hab⟩

theorem folioSimpleShadow_folio {G : Graph} (hG : G.IsValid) (X : Finset ℕ) (δ : ℕ) :
    folio (folioSimpleShadow G) X δ = folio G X δ :=
  folio_eq_of_n_adj (G₁ := folioSimpleShadow G) (G₂ := G) rfl (folioSimpleShadow_adj hG) X δ

private lemma finset_sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hle := (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·))) i j hi hj hij
  have hne : (S.sort (· ≤ ·))[i] ≠ (S.sort (· ≤ ·))[j] :=
    fun h => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff (S.sort_nodup (· ≤ ·))).mp h)
  omega

/-- Sorted list of a `Finset ℕ` gives `i` at index `i` whenever `Finset.range k ⊆ S`. -/
lemma sort_getD_eq_self_of_range_subset {S : Finset ℕ} {k : ℕ} (hsub : Finset.range k ⊆ S)
    {i : ℕ} (hi : i < k) : (S.sort (· ≤ ·)).getD i 0 = i := by
  set L := S.sort (· ≤ ·)
  have hlen : L.length = S.card := S.length_sort (· ≤ ·)
  have hmem_iff : ∀ x, x ∈ L ↔ x ∈ S := fun x => S.mem_sort (· ≤ ·)
  have hsorted : L.Pairwise (· < ·) := finset_sort_pairwise_lt S
  have hki : k ≤ L.length := by
    rw [hlen]; simpa using Finset.card_le_card hsub
  have hle : ∀ j (hj : j < L.length), j ≤ L[j]'hj := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := (List.pairwise_iff_getElem.mp hsorted) j (j + 1) (by omega) hj (by omega)
      omega
  have hself : ∀ m, m < k → ∀ (hm : m < L.length), L[m]'hm = m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hmk hm
      have hmem_m : m ∈ L := (hmem_iff m).mpr (hsub (Finset.mem_range.mpr hmk))
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem_m
      have hj_le : j ≤ m := by have := hle j hj; omega
      have hm_le : m ≤ j := by
        by_contra hlt
        have hjm : j < m := by omega
        have hprev : L[j]'hj = j := ih j hjm (by omega) hj
        omega
      have hjm_eq : j = m := by omega
      subst hjm_eq; exact hjeq
  have hlt : i < L.length := by omega
  rw [List.getD_eq_getElem L 0 hlt]
  exact hself i hi hlt

/-- Induced subgraph of `G` on a `Finset ℕ` `S`, indexed by `0, …, S.card - 1` via `S.sort (· ≤ ·)`. -/
noncomputable def induceSorted (G : Graph) (S : Finset ℕ) : Graph :=
  let L := S.sort (· ≤ ·)
  letI := Classical.decRel G.adj.Adj
  { n := L.length
    edges := (List.range L.length).flatMap fun i =>
      (List.range L.length).filterMap fun j =>
        if i < j ∧ G.adj.Adj (L.getD i 0) (L.getD j 0) then some (i, j) else none }

lemma induceSorted_n (G : Graph) (S : Finset ℕ) : (induceSorted G S).n = S.card :=
  S.length_sort (· ≤ ·)

lemma mem_induceSorted_edges {G : Graph} {S : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ (induceSorted G S).edges ↔
      e.1 < e.2 ∧ e.2 < S.card ∧
      G.adj.Adj ((S.sort (· ≤ ·)).getD e.1 0) ((S.sort (· ≤ ·)).getD e.2 0) := by
  classical
  simp only [induceSorted, List.mem_flatMap, List.mem_range, List.mem_filterMap, Finset.length_sort]
  constructor
  · rintro ⟨i, _, j, hj, h⟩
    split_ifs at h with hij
    · cases h; exact ⟨hij.1, hj, hij.2⟩
  · rintro ⟨h1, h2, hadj⟩
    exact ⟨e.1, by omega, e.2, h2, by simp only [h1, hadj, and_self, ↓reduceIte]⟩

theorem induceSorted_isSimple (G : Graph) (S : Finset ℕ) : (induceSorted G S).IsSimple := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases mem_induceSorted_edges.mp he with ⟨h1, h2, _⟩
    rw [induceSorted_n]; exact ⟨by omega, h2⟩
  · intro e he
    rcases mem_induceSorted_edges.mp he with ⟨h1, _, _⟩
    omega
  · classical
    unfold induceSorted
    simp only [List.map_flatMap]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      have hnd_fm : ((List.range (S.sort (· ≤ ·)).length).filterMap fun j =>
          if i < j ∧ G.adj.Adj ((S.sort (· ≤ ·)).getD i 0) ((S.sort (· ≤ ·)).getD j 0) then
            some (i, j) else none).Nodup := by
        refine (List.nodup_range).filterMap (fun j₁ j₂ e h1 h2 => ?_)
        split_ifs at h1 h2
        · simp only [Option.mem_def, Option.some.injEq] at h1 h2
          exact (Prod.mk.inj (h1.trans h2.symm)).2
        · exact absurd h2 (Option.not_mem_none e)
        · exact absurd h1 (Option.not_mem_none e)
        · exact absurd h1 (Option.not_mem_none e)
      refine List.Nodup.map_on (fun e₁ he₁ e₂ he₂ heq => ?_) hnd_fm
      simp only [List.mem_filterMap, List.mem_range] at he₁ he₂
      rcases he₁ with ⟨j₁, _, h1⟩; rcases he₂ with ⟨j₂, _, h2⟩
      split_ifs at h1 h2; cases h1; cases h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨h3, h4⟩
      · rfl
      · omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_range] at hi hj
      simp only [List.getElem_range]
      intro e he1 he2
      simp only [List.mem_map, List.mem_filterMap, List.mem_range] at he1 he2
      rcases he1 with ⟨e1, ⟨j1, _, h1⟩, rfl⟩
      rcases he2 with ⟨e2, ⟨j2, _, h2⟩, heq⟩
      split_ifs at h1 h2; cases h1; cases h2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h3, _⟩ | ⟨h3, h4⟩ <;> omega

theorem induceSorted_adj {G : Graph} {S : Finset ℕ} {i j : ℕ} :
    (induceSorted G S).adj.Adj i j ↔
      i < S.card ∧ j < S.card ∧
      G.adj.Adj ((S.sort (· ≤ ·)).getD i 0) ((S.sort (· ≤ ·)).getD j 0) := by
  constructor
  · rintro ⟨_, e, he, hj⟩
    rcases mem_induceSorted_edges.mp he with ⟨h1, h2, hadj⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, h2, hadj⟩
    · exact ⟨h2, by omega, hadj.symm⟩
  · rintro ⟨hi, hj, hadj⟩
    have hne : i ≠ j := fun h => by subst h; exact G.adj.loopless.irrefl _ hadj
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨hne, (i, j), mem_induceSorted_edges.mpr ⟨h, hj, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hne, (j, i), mem_induceSorted_edges.mpr ⟨h, hi, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Deleting a vertex `v < G.n` from `G` and reindexing `{0, …, G.n - 1} \ {v}` in increasing
order onto `{0, …, G.n - 2}`. Any `i < v` stays fixed at `i`. -/
noncomputable def deleteVertReindex (G : Graph) (v : ℕ) : Graph :=
  induceSorted G ((Finset.range G.n).erase v)

lemma deleteVertReindex_n {G : Graph} {v : ℕ} (hv : v < G.n) :
    (deleteVertReindex G v).n = G.n - 1 := by
  unfold deleteVertReindex
  rw [induceSorted_n, Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range]

lemma deleteVertReindex_isSimple (G : Graph) (v : ℕ) : (deleteVertReindex G v).IsSimple :=
  induceSorted_isSimple G _

lemma deleteVertReindex_sort_getD {n v i : ℕ} (hv : v < n) (hi : i < n - 1) :
    (((Finset.range n).erase v).sort (· ≤ ·)).getD i 0 = if i < v then i else i + 1 := by
  set S := (Finset.range n).erase v
  set L := S.sort (· ≤ ·)
  have hcard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range]
  have hlen : L.length = n - 1 := by rw [Finset.length_sort, hcard]
  let f : ℕ → ℕ := fun j => if j < v then j else j + 1
  let L' : List ℕ := (List.range (n - 1)).map f
  have hL'_sorted : L'.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [L', List.length_map, List.length_range] at ha hb
    simp only [L', List.getElem_map, List.getElem_range, f]
    split_ifs <;> omega
  have hL_sorted : L.Pairwise (· < ·) := finset_sort_pairwise_lt S
  have hmem_eq : ∀ x, x ∈ L ↔ x ∈ L' := by
    intro x
    rw [Finset.mem_sort]
    simp only [S, Finset.mem_erase, Finset.mem_range, L', List.mem_map, List.mem_range, f]
    constructor
    · rintro ⟨hne, hxn⟩
      by_cases hlt : x < v
      · exact ⟨x, by omega, by simp [hlt]⟩
      · exact ⟨x - 1, by omega, by split_ifs <;> omega⟩
    · rintro ⟨j, hj, rfl⟩
      split_ifs <;> omega
  have hEq : L = L' := by
    have haux : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
        (∀ x, x ∈ a ↔ x ∈ b) → a = b := by
      intro a; induction a with
      | nil =>
        intro b _ _ h; cases b with
        | nil => rfl
        | cons y _ => exact absurd ((h y).mpr List.mem_cons_self) (List.not_mem_nil)
      | cons x xs ih =>
        intro b ha hb h; cases b with
        | nil => exact absurd ((h x).mp List.mem_cons_self) (List.not_mem_nil)
        | cons y ys =>
          rw [List.pairwise_cons] at ha hb
          have hxy : x = y := by
            rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with rfl | hxy
            · rfl
            · rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with rfl | hyx
              · rfl
              · have := ha.1 y hyx; have := hb.1 x hxy; omega
          subst hxy; congr 1
          apply ih ha.2 hb.2
          intro z; constructor <;> intro hz
          · rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem x hz)) with rfl | h'
            · exact absurd (ha.1 _ hz) (Nat.lt_irrefl _)
            · exact h'
          · rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem x hz)) with rfl | h'
            · exact absurd (hb.1 _ hz) (Nat.lt_irrefl _)
            · exact h'
    exact haux hL_sorted hL'_sorted hmem_eq
  rw [hEq, List.getD_eq_getElem _ _ (by simp [L', hi])]
  simp [L', f]

/-- Relabeling a valid graph `G` along a bijection `e : Fin G.n ≃ Fin G.n` (or putting a nodup list
`X` of length `k` at `0, …, k - 1`) preserves `folio` via `X.idxOf`. -/
noncomputable def normalizeForNames (G : Graph) (X : List ℕ) : Graph :=
  let rest := (List.range G.n).filter fun v => decide (v ∉ X)
  let order := X ++ rest
  letI := Classical.decRel G.adj.Adj
  { n := order.length
    edges := (List.range order.length).flatMap fun i =>
      (List.range order.length).filterMap fun j =>
        if i < j ∧ G.adj.Adj (order.getD i 0) (order.getD j 0) then some (i, j) else none }

theorem normalizeForNames_spec {G : Graph} (_hG : G.IsValid) {X : List ℕ}
    (hnd : X.Nodup) (hXlt : ∀ v ∈ X, v < G.n) (δ : ℕ) :
    let G₀ := normalizeForNames G X
    G₀.IsSimple ∧ G₀.n = G.n ∧ X.length ≤ G₀.n ∧
    (∀ i < X.length, ∀ j < X.length,
      G₀.adj.Adj i j ↔ G.adj.Adj (X.getD i 0) (X.getD j 0)) ∧
    folio G₀ (Finset.range X.length) δ =
      folioVia G (Finset.range X.length) (fun i => X.getD i 0) (by
        intro a ha b hb hEq
        dsimp only at hEq
        have ha' : a < X.length := Finset.mem_range.mp ha
        have hb' : b < X.length := Finset.mem_range.mp hb
        rw [List.getD_eq_getElem X 0 ha', List.getD_eq_getElem X 0 hb'] at hEq
        exact (List.Nodup.getElem_inj_iff hnd).mp hEq) δ := by
  classical
  set rest := (List.range G.n).filter fun v => decide (v ∉ X)
  set order := X ++ rest
  have hord_nd : order.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_range.filter _, fun a ha b hb heq => ?_⟩
    subst heq; simp [rest] at hb; exact hb.2 ha
  have hord_mem : ∀ v, v ∈ order ↔ v < G.n := by
    intro v
    simp only [order, rest, List.mem_append, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro (hv | ⟨hv, _⟩)
      · exact hXlt v hv
      · exact hv
    · intro hv
      by_cases h : v ∈ X
      · exact Or.inl h
      · exact Or.inr ⟨hv, h⟩
  have hord_len : order.length = G.n := by
    have hto : order.toFinset = Finset.range G.n := by
      ext v; simp [hord_mem]
    rw [← List.toFinset_card_of_nodup hord_nd, hto, Finset.card_range]
  have hX_le : X.length ≤ order.length := by simp [order]
  have hmem_e : ∀ e, e ∈ (normalizeForNames G X).edges ↔
      e.1 < e.2 ∧ e.2 < order.length ∧ G.adj.Adj (order.getD e.1 0) (order.getD e.2 0) := by
    intro e
    simp only [normalizeForNames, List.mem_flatMap, List.mem_range, List.mem_filterMap]
    constructor
    · rintro ⟨i, _, j, hj, h⟩; split_ifs at h with hij; cases h; exact ⟨hij.1, hj, hij.2⟩
    · rintro ⟨h1, h2, hadj⟩
      refine ⟨e.1, ?_, e.2, h2, ?_⟩
      · change e.1 < order.length; omega
      · change (if e.1 < e.2 ∧ G.adj.Adj (order.getD e.1 0) (order.getD e.2 0) then
            some (e.1, e.2) else none) = some e
        simp only [h1, hadj, and_self, ↓reduceIte]
  have hsimp : (normalizeForNames G X).IsSimple := by
    refine ⟨fun e he => by
        rcases (hmem_e e).mp he with ⟨h1, h2, _⟩
        change e.1 < order.length ∧ e.2 < order.length
        exact ⟨by omega, h2⟩,
      fun e he => by rcases (hmem_e e).mp he with ⟨h1, _, _⟩; omega, ?_⟩
    unfold normalizeForNames; simp only [List.map_flatMap]; rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      have hnd_fm : ((List.range order.length).filterMap fun j =>
          if i < j ∧ G.adj.Adj (order.getD i 0) (order.getD j 0) then some (i, j) else none).Nodup := by
        refine List.nodup_range.filterMap fun j₁ j₂ e h1 h2 => ?_
        split_ifs at h1 h2
        · simp only [Option.mem_def, Option.some.injEq] at h1 h2
          exact (Prod.mk.inj (h1.trans h2.symm)).2
        · exact absurd h2 (Option.not_mem_none e)
        · exact absurd h1 (Option.not_mem_none e)
        · exact absurd h1 (Option.not_mem_none e)
      refine List.Nodup.map_on (fun e₁ he₁ e₂ he₂ heq => ?_) hnd_fm
      simp only [List.mem_filterMap, List.mem_range] at he₁ he₂
      rcases he₁ with ⟨j₁, _, h1⟩; rcases he₂ with ⟨j₂, _, h2⟩
      split_ifs at h1 h2; cases h1; cases h2
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨h3, h4⟩; rfl; omega
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      rw [List.length_range] at hi hj
      simp only [List.getElem_range]
      intro e he1 he2
      simp only [List.mem_map, List.mem_filterMap, List.mem_range] at he1 he2
      rcases he1 with ⟨e1, ⟨j1, _, h1⟩, rfl⟩; rcases he2 with ⟨e2, ⟨j2, _, h2⟩, heq⟩
      split_ifs at h1 h2; cases h1; cases h2
      rw [Sym2.eq_iff] at heq; rcases heq with ⟨h3, _⟩ | ⟨h3, h4⟩ <;> omega
  have hadj_iff : ∀ i j, (normalizeForNames G X).adj.Adj i j ↔
      i < order.length ∧ j < order.length ∧ G.adj.Adj (order.getD i 0) (order.getD j 0) := by
    intro i j; constructor
    · rintro ⟨_, e, he, hj⟩
      rcases (hmem_e e).mp he with ⟨h1, h2, hadj⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by omega, h2, hadj⟩
      · exact ⟨h2, by omega, hadj.symm⟩
    · rintro ⟨hi, hj, hadj⟩
      have hne : i ≠ j := fun h => by subst h; exact G.adj.loopless.irrefl _ hadj
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨hne, (i, j), (hmem_e _).mpr ⟨h, hj, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hne, (j, i), (hmem_e _).mpr ⟨h, hi, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hord_getD_X : ∀ i < X.length, order.getD i 0 = X.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem order 0 (by omega), List.getD_eq_getElem X 0 hi]
    exact List.getElem_append_left hi
  have hord_inj : ∀ i < order.length, ∀ j < order.length, order.getD i 0 = order.getD j 0 → i = j := by
    intro i hi j hj hEq
    rw [List.getD_eq_getElem order 0 hi, List.getD_eq_getElem order 0 hj] at hEq
    exact (List.Nodup.getElem_inj_iff hord_nd).mp hEq
  have hidx_lt : ∀ v < G.n, order.idxOf v < order.length := fun v hv =>
    List.idxOf_lt_length_of_mem ((hord_mem v).mpr hv)
  have hgetD_idx : ∀ v < G.n, order.getD (order.idxOf v) 0 = v := fun v hv => by
    rw [List.getD_eq_getElem order 0 (hidx_lt v hv)]
    exact List.getElem_idxOf _
  have hidx_getD : ∀ i < order.length, order.idxOf (order.getD i 0) = i := fun i hi => by
    rw [List.getD_eq_getElem order 0 hi]; exact List.Nodup.idxOf_getElem hord_nd i hi
  have hgetD_lt : ∀ i < order.length, order.getD i 0 < G.n := fun i hi => by
    rw [List.getD_eq_getElem order 0 hi]; exact (hord_mem _).mp (List.getElem_mem hi)
  refine ⟨hsimp, hord_len, hX_le, fun i hi j hj => ?_, ?_⟩
  · rw [hadj_iff, hord_getD_X i hi, hord_getD_X j hj]
    exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
  · -- Folio isomorphism via the bijection `i ↦ order.getD i 0` (`v ↦ order.idxOf v`)
    rw [← folioVia_id, folioVia_eq_iff]
    intro R _
    rw [Row.map_id_hasModel_iff]
    constructor
    · rintro ⟨M⟩
      refine ⟨RowModel.mkOfAdj (fun u => (M.branch u).image fun i => order.getD i 0) ?_ ?_ ?_ ?_ ?_⟩
      · intro u v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        exact hgetD_lt i (M.branch_subset u i hi)
      · intro u
        have hconn := M.branch_connected u
        rcases hconn.nonempty with ⟨⟨i₀, hi₀⟩⟩
        have : Nonempty (((M.branch u).image fun i => order.getD i 0 : Finset ℕ) : Set ℕ) :=
          ⟨⟨order.getD i₀ 0, Finset.mem_image_of_mem _ hi₀⟩⟩
        refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨ia, hia, ha_eq⟩
        rcases Finset.mem_image.mp b.2 with ⟨ib, hib, hb_eq⟩
        rcases hconn.preconnected ⟨ia, hia⟩ ⟨ib, hib⟩ with ⟨w⟩
        suffices ∀ {x y : (M.branch u : Set ℕ)}
            (_ : ((normalizeForNames G X).adj.induce (M.branch u : Set ℕ)).Walk x y),
            (G.adj.induce ((M.branch u).image (fun i => order.getD i 0) : Set ℕ)).Reachable
              ⟨order.getD x.1 0, Finset.mem_image_of_mem _ x.2⟩
              ⟨order.getD y.1 0, Finset.mem_image_of_mem _ y.2⟩ by
          have ha' : (⟨order.getD ia 0, Finset.mem_image_of_mem _ hia⟩ :
              ((M.branch u).image (fun i => order.getD i 0) : Set ℕ)) = a := Subtype.ext ha_eq
          have hb' : (⟨order.getD ib 0, Finset.mem_image_of_mem _ hib⟩ :
              ((M.branch u).image (fun i => order.getD i 0) : Set ℕ)) = b := Subtype.ext hb_eq
          rw [← ha', ← hb']; exact this w
        intro x y p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x₁ x₂ x₃ hadj _ ih =>
          have hstep : (G.adj.induce ((M.branch u).image (fun i => order.getD i 0) : Set ℕ)).Adj
              ⟨order.getD x₁.1 0, Finset.mem_image_of_mem _ x₁.2⟩
              ⟨order.getD x₂.1 0, Finset.mem_image_of_mem _ x₂.2⟩ :=
            ((hadj_iff x₁.1 x₂.1).mp hadj).2.2
          exact hstep.reachable.trans ih
      · intro u v huv
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨j, hj, heq⟩
        have hij := hord_inj j (M.branch_subset v j hj) i (M.branch_subset u i hi) heq
        subst hij
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) hi hj
      · intro u
        ext v
        simp only [Finset.mem_inter, Finset.mem_image, Row.map]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, hjeq⟩⟩
          have hj_lt : j < X.length := Finset.mem_range.mp hj
          have hij : i = j := hord_inj i (M.branch_subset u i hi) j (by omega)
            (hjeq.symm.trans (hord_getD_X j hj_lt).symm)
          subst hij
          have hi_lab : i ∈ R.label u := by
            rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hi, hj⟩
          exact ⟨i, hi_lab, (hord_getD_X i hj_lt).symm⟩
        · rintro ⟨i, hi_lab, rfl⟩
          have hi_rng : i ∈ Finset.range X.length := R.label_subset u hi_lab
          have hi_lt : i < X.length := Finset.mem_range.mp hi_rng
          have hi_br : i ∈ M.branch u :=
            (Finset.mem_inter.mp (M.branch_inter_names u ▸ hi_lab)).1
          exact ⟨⟨i, hi_br, hord_getD_X i hi_lt⟩, ⟨i, hi_rng, rfl⟩⟩
      · intro u v huv
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        exact ⟨order.getD a 0, Finset.mem_image_of_mem _ ha,
          order.getD b 0, Finset.mem_image_of_mem _ hb, ((hadj_iff a b).mp hab).2.2⟩
    · rintro ⟨M⟩
      refine ⟨RowModel.mkOfAdj (fun u => (M.branch u).image fun v => order.idxOf v) ?_ ?_ ?_ ?_ ?_⟩
      · intro u i hi
        rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
        exact hidx_lt v (M.branch_subset u v hv)
      · intro u
        have hconn := M.branch_connected u
        rcases hconn.nonempty with ⟨⟨v₀, hv₀⟩⟩
        have : Nonempty (((M.branch u).image fun v => order.idxOf v : Finset ℕ) : Set ℕ) :=
          ⟨⟨order.idxOf v₀, Finset.mem_image_of_mem _ hv₀⟩⟩
        refine ⟨fun a b => ?_⟩
        rcases Finset.mem_image.mp a.2 with ⟨va, hva, ha_eq⟩
        rcases Finset.mem_image.mp b.2 with ⟨vb, hvb, hb_eq⟩
        rcases hconn.preconnected ⟨va, hva⟩ ⟨vb, hvb⟩ with ⟨w⟩
        suffices ∀ {x y : (M.branch u : Set ℕ)}
            (_ : (G.adj.induce (M.branch u : Set ℕ)).Walk x y),
            ((normalizeForNames G X).adj.induce ((M.branch u).image (fun v => order.idxOf v) : Set ℕ)).Reachable
              ⟨order.idxOf x.1, Finset.mem_image_of_mem _ x.2⟩
              ⟨order.idxOf y.1, Finset.mem_image_of_mem _ y.2⟩ by
          have ha' : (⟨order.idxOf va, Finset.mem_image_of_mem _ hva⟩ :
              ((M.branch u).image (fun v => order.idxOf v) : Set ℕ)) = a := Subtype.ext ha_eq
          have hb' : (⟨order.idxOf vb, Finset.mem_image_of_mem _ hvb⟩ :
              ((M.branch u).image (fun v => order.idxOf v) : Set ℕ)) = b := Subtype.ext hb_eq
          rw [← ha', ← hb']; exact this w
        intro x y p
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x₁ x₂ x₃ hadj _ ih =>
          have hx₁_lt := M.branch_subset u x₁.1 x₁.2
          have hx₂_lt := M.branch_subset u x₂.1 x₂.2
          have hstep : ((normalizeForNames G X).adj.induce ((M.branch u).image (fun v => order.idxOf v) : Set ℕ)).Adj
              ⟨order.idxOf x₁.1, Finset.mem_image_of_mem _ x₁.2⟩
              ⟨order.idxOf x₂.1, Finset.mem_image_of_mem _ x₂.2⟩ := by
            change (normalizeForNames G X).adj.Adj (order.idxOf x₁.1) (order.idxOf x₂.1)
            exact (hadj_iff _ _).mpr ⟨hidx_lt _ hx₁_lt, hidx_lt _ hx₂_lt, by
              rw [hgetD_idx _ hx₁_lt, hgetD_idx _ hx₂_lt]; exact hadj⟩
          exact hstep.reachable.trans ih
      · intro u v huv
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        rcases Finset.mem_image.mp hi1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hi2 with ⟨y, hy, heq⟩
        have hxy : x = y := by
          rw [← hgetD_idx x (M.branch_subset u x hx), ← hgetD_idx y (M.branch_subset v y hy), heq]
        subst hxy
        exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) hx hy
      · intro u
        ext i
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hi_rng⟩
          have hi_lt : order.idxOf v < X.length := Finset.mem_range.mp hi_rng
          have hv_eq : v = X.getD (order.idxOf v) 0 := by
            rw [← hord_getD_X _ hi_lt, hgetD_idx v (M.branch_subset u v hv)]
          have hv_in : v ∈ M.branch u ∩ (Finset.range X.length).image (fun j => X.getD j 0) :=
            Finset.mem_inter.mpr ⟨hv, Finset.mem_image.mpr ⟨order.idxOf v, hi_rng, hv_eq.symm⟩⟩
          rw [M.branch_inter_names u] at hv_in
          simp only [Row.map, Finset.mem_image] at hv_in
          rcases hv_in with ⟨j, hj_lab, hjeq⟩
          have hj_lt : j < X.length := Finset.mem_range.mp (R.label_subset u hj_lab)
          have hij : j = order.idxOf v := by
            have := hjeq.trans hv_eq
            rw [List.getD_eq_getElem X 0 hj_lt, List.getD_eq_getElem X 0 hi_lt] at this
            exact (List.Nodup.getElem_inj_iff hnd).mp this
          exact hij ▸ hj_lab
        · intro hi_lab
          have hi_rng : i ∈ Finset.range X.length := R.label_subset u hi_lab
          have hi_lt : i < X.length := Finset.mem_range.mp hi_rng
          have hv_in : X.getD i 0 ∈ (R.map (fun j => X.getD j 0) (by
              intro a ha b hb hEq
              dsimp only at hEq
              have ha' : a < X.length := Finset.mem_range.mp ha
              have hb' : b < X.length := Finset.mem_range.mp hb
              rw [List.getD_eq_getElem X 0 ha', List.getD_eq_getElem X 0 hb'] at hEq
              exact (List.Nodup.getElem_inj_iff hnd).mp hEq)).label u :=
            Finset.mem_image.mpr ⟨i, hi_lab, rfl⟩
          rw [← M.branch_inter_names u] at hv_in
          refine ⟨⟨X.getD i 0, (Finset.mem_inter.mp hv_in).1, ?_⟩, hi_rng⟩
          rw [← hord_getD_X i hi_lt]; exact hidx_getD i (by omega)
      · intro u v huv
        obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
        have ha_lt := M.branch_subset u a ha
        have hb_lt := M.branch_subset v b hb
        refine ⟨order.idxOf a, Finset.mem_image_of_mem _ ha,
          order.idxOf b, Finset.mem_image_of_mem _ hb, (hadj_iff _ _).mpr ⟨hidx_lt a ha_lt, hidx_lt b hb_lt, ?_⟩⟩
        rw [hgetD_idx a ha_lt, hgetD_idx b hb_lt]; exact hab

/-! ## Section 2: Vertex-minimal `(Finset.range k, δ)`-folio preservers & separation replacement -/

/-- `H` is a simple graph realizing the same named adjacencies on `Finset.range k` and the same
detail-`δ` folio on `Finset.range k` as `G₀`. -/
def PreservesRange (G₀ : Graph) (k δ : ℕ) (H : Graph) : Prop :=
  H.IsSimple ∧ k ≤ H.n ∧
  (∀ i < k, ∀ j < k, H.adj.Adj i j ↔ G₀.adj.Adj i j) ∧
  folio H (Finset.range k) δ = folio G₀ (Finset.range k) δ

/-- `H` is a vertex-minimal simple `(Finset.range k, δ)`-folio preserver of `G₀`. -/
def IsMinimalPreserver (G₀ : Graph) (k δ : ℕ) (H : Graph) : Prop :=
  PreservesRange G₀ k δ H ∧ ∀ H', PreservesRange G₀ k δ H' → H.n ≤ H'.n

theorem exists_minimalPreserver {G₀ : Graph} (hG₀ : G₀.IsValid) {k : ℕ} (hk : k ≤ G₀.n) (δ : ℕ) :
    ∃ H : Graph, IsMinimalPreserver G₀ k δ H := by
  classical
  have hex : ∃ m : ℕ, ∃ H : Graph, PreservesRange G₀ k δ H ∧ H.n = m :=
    ⟨G₀.n, folioSimpleShadow G₀,
      ⟨folioSimpleShadow_isSimple G₀, hk, fun i _ j _ => by rw [folioSimpleShadow_adj hG₀],
       folioSimpleShadow_folio hG₀ (Finset.range k) δ⟩, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨H, hH, hHn⟩ := Nat.find_spec hex
  exact ⟨H, hH, fun H' hH' => by rw [hHn]; exact Nat.find_min' hex ⟨H', hH', rfl⟩⟩

/-- **Separation replacement lemma**: in a vertex-minimal simple `(Finset.range k, δ)`-folio
preserver `H`, if `(A, B)` is a separation of `H` with `Finset.range k ⊆ A` and separator
`S = A ∩ B`, then any valid graph `P'` (`S.card ≤ P'.n`) realizing the same named adjacencies and
detail-`δ` folio on `S` (indexed by `S.sort (· ≤ ·)`) as `induceSorted H B` satisfies
`B.card ≤ P'.n`. -/
theorem minimalPreserver_separation_le {G₀ H : Graph} {k δ : ℕ}
    (hmin : IsMinimalPreserver G₀ k δ H)
    {A B : Finset ℕ} (hsep : H.IsSeparation A B) (hkA : Finset.range k ⊆ A)
    {P' : Graph} (hP'v : P'.IsValid) (hP'n : (A ∩ B).card ≤ P'.n)
    (hP'adj : ∀ i < (A ∩ B).card, ∀ j < (A ∩ B).card,
      P'.adj.Adj i j ↔
        H.adj.Adj (((A ∩ B).sort (· ≤ ·)).getD i 0) (((A ∩ B).sort (· ≤ ·)).getD j 0))
    (hP'folio :
      folioVia P' (A ∩ B) (fun v => ((A ∩ B).sort (· ≤ ·)).idxOf v) (by
        intro a ha b hb heq
        have ha' : a ∈ (A ∩ B).sort (· ≤ ·) := (A ∩ B).mem_sort (· ≤ ·) |>.mpr ha
        have hb' : b ∈ (A ∩ B).sort (· ≤ ·) := (A ∩ B).mem_sort (· ≤ ·) |>.mpr hb
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha')
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb')
        rw [← h1, ← h2]; simp [heq]) δ =
      folioVia (induceSorted H B) (A ∩ B) (fun v => (B.sort (· ≤ ·)).idxOf v) (by
        intro a ha b hb heq
        have ha' : a ∈ B.sort (· ≤ ·) := B.mem_sort (· ≤ ·) |>.mpr (Finset.mem_of_mem_inter_right ha)
        have hb' : b ∈ B.sort (· ≤ ·) := B.mem_sort (· ≤ ·) |>.mpr (Finset.mem_of_mem_inter_right hb)
        have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha')
        have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb')
        rw [← h1, ← h2]; simp [heq]) δ) :
    B.card ≤ P'.n := by
  classical
  set S := A ∩ B
  set LA := A.sort (· ≤ ·)
  set LB := B.sort (· ≤ ·)
  set LS := S.sort (· ≤ ·)
  have hLA_len : LA.length = A.card := A.length_sort (· ≤ ·)
  have hLB_len : LB.length = B.card := B.length_sort (· ≤ ·)
  have hLS_len : LS.length = S.card := S.length_sort (· ≤ ·)
  have hLA_nd : LA.Nodup := A.sort_nodup (· ≤ ·)
  have hLB_nd : LB.Nodup := B.sort_nodup (· ≤ ·)
  have hLS_nd : LS.Nodup := S.sort_nodup (· ≤ ·)
  -- Context graph `C = induceSorted H A` with `Finset.range k` fixed at `0 .. k - 1`.
  let C : Graph := induceSorted H A
  have hCv : C.IsValid := (induceSorted_isSimple H A).1
  have hCn : C.n = A.card := induceSorted_n H A
  -- Terminal set inside `C` is `S_C = S.image (LA.idxOf ·) ⊆ Finset.range A.card`.
  let S_C : Finset ℕ := S.image fun v => LA.idxOf v
  have hSC_sub : S_C ⊆ Finset.range C.n := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
    rw [Finset.mem_range, hCn, ← hLA_len]
    exact List.idxOf_lt_length_of_mem ((A.mem_sort (· ≤ ·)).mpr (Finset.mem_of_mem_inter_left hv))
  have hLA_idx_getD : ∀ i < A.card, LA.idxOf (LA.getD i 0) = i := fun i hi => by
    rw [List.getD_eq_getElem LA 0 (by omega)]
    exact List.Nodup.idxOf_getElem hLA_nd i (by omega)
  have hLA_getD_idx : ∀ v ∈ A, LA.getD (LA.idxOf v) 0 = v := fun v hv => by
    have hm : v ∈ LA := (A.mem_sort (· ≤ ·)).mpr hv
    rw [List.getD_eq_getElem LA 0 (List.idxOf_lt_length_of_mem hm)]
    exact List.getElem_idxOf _
  have hLB_getD_idx : ∀ v ∈ B, LB.getD (LB.idxOf v) 0 = v := fun v hv => by
    have hm : v ∈ LB := (B.mem_sort (· ≤ ·)).mpr hv
    rw [List.getD_eq_getElem LB 0 (List.idxOf_lt_length_of_mem hm)]
    exact List.getElem_idxOf _
  have hLS_getD_idx : ∀ v ∈ S, LS.getD (LS.idxOf v) 0 = v := fun v hv => by
    have hm : v ∈ LS := (S.mem_sort (· ≤ ·)).mpr hv
    rw [List.getD_eq_getElem LS 0 (List.idxOf_lt_length_of_mem hm)]
    exact List.getElem_idxOf _
  have hLA_inj : ∀ i < A.card, ∀ j < A.card, LA.getD i 0 = LA.getD j 0 → i = j := fun i hi j hj h => by
    rw [List.getD_eq_getElem LA 0 (by omega), List.getD_eq_getElem LA 0 (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hLA_nd).mp h
  have hLB_inj : ∀ i < B.card, ∀ j < B.card, LB.getD i 0 = LB.getD j 0 → i = j := fun i hi j hj h => by
    rw [List.getD_eq_getElem LB 0 (by omega), List.getD_eq_getElem LB 0 (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hLB_nd).mp h
  have hLS_inj : ∀ i < S.card, ∀ j < S.card, LS.getD i 0 = LS.getD j 0 → i = j := fun i hi j hj h => by
    rw [List.getD_eq_getElem LS 0 (by omega), List.getD_eq_getElem LS 0 (by omega)] at h
    exact (List.Nodup.getElem_inj_iff hLS_nd).mp h
  -- Define two single-piece families `P₁` (`induceSorted H B`) and `P₂` (`P'`) on `ports := fun _ : Fin 1 => S_C`.
  let ports : Fin 1 → Finset ℕ := fun _ => S_C
  let P₁ : ∀ i : Fin 1, Piece (ports i) := fun _ =>
    { graph := induceSorted H B
      portVert := fun x => LB.idxOf (LA.getD x 0)
      valid := (induceSorted_isSimple H B).1
      portVert_lt := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hv), induceSorted_n, ← hLB_len]
        exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr (Finset.mem_of_mem_inter_right hv))
      portVert_inj := by
        intro x hx y hy heq
        dsimp only at heq
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        rw [hLA_getD_idx u (Finset.mem_of_mem_inter_left hu),
            hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)] at heq
        have huv : u = v := by
          rw [← hLB_getD_idx u (Finset.mem_of_mem_inter_right hu),
              ← hLB_getD_idx v (Finset.mem_of_mem_inter_right hv), heq]
        rw [huv] }
  let P₂ : ∀ i : Fin 1, Piece (ports i) := fun _ =>
    { graph := P'
      portVert := fun x => LS.idxOf (LA.getD x 0)
      valid := hP'v
      portVert_lt := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)]
        have hlt : LS.idxOf v < LS.length := List.idxOf_lt_length_of_mem ((S.mem_sort (· ≤ ·)).mpr hv)
        omega
      portVert_inj := by
        intro x hx y hy heq
        dsimp only at heq
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        rw [hLA_getD_idx u (Finset.mem_of_mem_inter_left hu),
            hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)] at heq
        have huv : u = v := by
          rw [← hLS_getD_idx u hu, ← hLS_getD_idx v hv, heq]
        rw [huv] }
  -- Show `(P₁ 0).folio δ = (P₂ 0).folio δ` from `hP'folio` by renaming `S_C` ↔ `S` along `LA.getD · 0`.
  have hfolio_P : ∀ i : Fin 1, (P₁ i).folio δ = (P₂ i).folio δ := by
    intro i; fin_cases i
    unfold Piece.folio
    rw [folioVia_eq_iff]
    intro R hdet
    have hinj_LA : Set.InjOn (fun x => LA.getD x 0) (S_C : Set ℕ) := by
      intro x hx y hy heq
      dsimp only at heq
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      rw [hLA_getD_idx u (Finset.mem_of_mem_inter_left hu),
          hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)] at heq
      rw [heq]
    have hSC_img : S_C.image (fun x => LA.getD x 0) = S := by
      ext v; simp only [S_C, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        rwa [hLA_getD_idx u (Finset.mem_of_mem_inter_left hu)]
      · intro hv
        exact ⟨LA.idxOf v, ⟨v, hv, rfl⟩, hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)⟩
    let R_S : Row S :=
      { n := R.n
        graph := R.graph
        label := fun u => (R.label u).image fun x => LA.getD x 0
        label_subset := fun u => by
          rw [← hSC_img]; exact Finset.image_subset_image (R.label_subset u)
        label_disjoint := fun u v huv => by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          rcases Finset.mem_image.mp hz1 with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨y, hy, heq⟩
          have hxy := hinj_LA (R.label_subset v hy) (R.label_subset u hx) heq
          subst hxy; exact Finset.disjoint_left.mp (R.label_disjoint u v huv) hx hy }
    have hR_S_det : R_S.detail ≤ δ := by
      have heq : R_S.detail = R.detail := by
        unfold Row.detail; congr 1; ext u; simp [R_S]
      omega
    have himg1 : S_C.image (P₁ 0).portVert = S.image (fun v => LB.idxOf v) := by
      ext z; simp only [S_C, P₁, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, by rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)]⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨LA.idxOf v, ⟨v, hv, rfl⟩, by rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)]⟩
    have himg2 : S_C.image (P₂ 0).portVert = S.image (fun v => LS.idxOf v) := by
      ext z; simp only [S_C, P₂, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, by rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)]⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨LA.idxOf v, ⟨v, hv, rfl⟩, by rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hv)]⟩
    have hinj_LB : Set.InjOn (fun v => LB.idxOf v) (S : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have h := congrArg (fun idx => LB.getD idx 0) heq
      rwa [hLB_getD_idx a (Finset.mem_of_mem_inter_right ha),
           hLB_getD_idx b (Finset.mem_of_mem_inter_right hb)] at h
    have hinj_LS : Set.InjOn (fun v => LS.idxOf v) (S : Set ℕ) := by
      intro a ha b hb heq
      dsimp only at heq
      have h := congrArg (fun idx => LS.getD idx 0) heq
      rwa [hLS_getD_idx a ha, hLS_getD_idx b hb] at h
    have hlab1 : ∀ u, (R.map (P₁ 0).portVert (P₁ 0).portVert_inj).label u =
        (R_S.map (fun v => LB.idxOf v) hinj_LB).label u := fun u => by
      ext z; simp only [Row.map, R_S, P₁, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨LA.getD x 0, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    have hlab2 : ∀ u, (R.map (P₂ 0).portVert (P₂ 0).portVert_inj).label u =
        (R_S.map (fun v => LS.idxOf v) hinj_LS).label u := fun u => by
      ext z; simp only [Row.map, R_S, P₂, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨LA.getD x 0, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    have hmod1 : (R.map (P₁ 0).portVert (P₁ 0).portVert_inj).HasModel (induceSorted H B) ↔
        (R_S.map (fun v => LB.idxOf v) hinj_LB).HasModel (induceSorted H B) := by
      constructor
      · rintro ⟨M⟩
        exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
          (fun u => (congrArg (M.branch u ∩ ·) himg1.symm).trans
            ((M.branch_inter_names u).trans (hlab1 u)))
          (fun u v huv => M.exists_adj_join huv)⟩
      · rintro ⟨M⟩
        exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
          (fun u => (congrArg (M.branch u ∩ ·) himg1).trans
            ((M.branch_inter_names u).trans (hlab1 u).symm))
          (fun u v huv => M.exists_adj_join huv)⟩
    have hmod2 : (R.map (P₂ 0).portVert (P₂ 0).portVert_inj).HasModel P' ↔
        (R_S.map (fun v => LS.idxOf v) hinj_LS).HasModel P' := by
      constructor
      · rintro ⟨M⟩
        exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
          (fun u => (congrArg (M.branch u ∩ ·) himg2.symm).trans
            ((M.branch_inter_names u).trans (hlab2 u)))
          (fun u v huv => M.exists_adj_join huv)⟩
      · rintro ⟨M⟩
        exact ⟨RowModel.mkOfAdj M.branch M.branch_subset M.branch_connected M.branch_disjoint
          (fun u => (congrArg (M.branch u ∩ ·) himg2).trans
            ((M.branch_inter_names u).trans (hlab2 u).symm))
          (fun u v huv => M.exists_adj_join huv)⟩
    have hiff := (folioVia_eq_iff.mp hP'folio) R_S hR_S_det
    exact hmod1.trans (hiff.symm.trans hmod2.symm)
  -- Build an `Assembly` showing `H` (relabeled so `A` is at `0 .. A.card - 1`) is equivalent to `assemble C ports P₁`!
  let G₁ := assemble C ports P₁
  let G₂ := assemble C ports P₂
  let hA₁ := assemble_assembly hCv ports P₁ (fun i => by fin_cases i; exact hSC_sub)
  let hA₂ := assemble_assembly hCv ports P₂ (fun i => by fin_cases i; exact hSC_sub)
  have hk_range_C : Finset.range k ⊆ Finset.range C.n := by
    intro i hi; rw [Finset.mem_range, hCn]
    have hcard := Finset.card_le_card hkA; rw [Finset.card_range] at hcard
    have := Finset.mem_range.mp hi; omega
  have hfolio_12 : folio G₁ (Finset.range k) δ = folio G₂ (Finset.range k) δ :=
    lemma_14_2_folio hA₁ hA₂ hk_range_C hfolio_P
  let φ : ℕ → ℕ := fun w =>
    if w < C.n then LA.getD w 0
    else LB.getD ((P₁ 0).privList.getD (w - C.n) 0) 0
  have hP₁_priv_len : (P₁ 0).privList.length = B.card - S.card := by
    have hmem : ∀ idx, idx ∈ (P₁ 0).privList ↔ idx < B.card ∧ LB.getD idx 0 ∉ S := by
      intro idx
      rw [Piece.mem_privList, induceSorted_n]
      constructor
      · rintro ⟨hidx, hno⟩
        refine ⟨hidx, fun hvS => hno ⟨LA.idxOf (LB.getD idx 0), ?_, ?_⟩⟩
        · exact Finset.mem_image.mpr ⟨LB.getD idx 0, hvS, rfl⟩
        · dsimp only [P₁]
          rw [hLA_getD_idx _ (Finset.mem_of_mem_inter_left hvS),
              List.getD_eq_getElem LB 0 (by omega), List.Nodup.idxOf_getElem hLB_nd idx (by omega)]
      · rintro ⟨hidx, hnotS⟩
        refine ⟨hidx, ?_⟩
        rintro ⟨x, hx, heq⟩
        rcases Finset.mem_image.mp hx with ⟨v, hvS, rfl⟩
        dsimp only [P₁] at heq
        rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hvS)] at heq
        have hv_eq : LB.getD idx 0 = v := by
          rw [← heq]; exact hLB_getD_idx v (Finset.mem_of_mem_inter_right hvS)
        exact hnotS (hv_eq ▸ hvS)
    have hbij : (P₁ 0).privList.toFinset.card = (B \ S).card := by
      refine Finset.card_bij (fun idx _ => LB.getD idx 0) ?_ ?_ ?_
      · intro idx hidx
        have ⟨hlt, hnotS⟩ := (hmem idx).mp (List.mem_toFinset.mp hidx)
        refine Finset.mem_sdiff.mpr ⟨?_, hnotS⟩
        have hltL : idx < LB.length := hLB_len.symm ▸ hlt
        rw [List.getD_eq_getElem LB 0 hltL]
        exact (B.mem_sort (· ≤ ·)).mp (List.getElem_mem hltL)
      · intro a ha b hb heq
        have ha' := ((hmem a).mp (List.mem_toFinset.mp ha)).1
        have hb' := ((hmem b).mp (List.mem_toFinset.mp hb)).1
        exact hLB_inj a ha' b hb' heq
      · intro v hv
        obtain ⟨hvB, hvnotS⟩ := Finset.mem_sdiff.mp hv
        have hlt : LB.idxOf v < B.card := by
          rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr hvB)
        refine ⟨LB.idxOf v, List.mem_toFinset.mpr ((hmem _).mpr ⟨hlt, ?_⟩), hLB_getD_idx v hvB⟩
        rwa [hLB_getD_idx v hvB]
    rw [← List.toFinset_card_of_nodup (P₁ 0).privList_nodup, hbij,
        Finset.card_sdiff_of_subset Finset.inter_subset_right]
  have hG₁_n : G₁.n = H.n := by
    change C.n + ∑ j : Fin 1, (P₁ j).privList.length = H.n
    simp only [Fin.sum_univ_one, hCn, hP₁_priv_len]
    have hcu := Finset.card_union_add_card_inter A B
    rw [hsep.1, Finset.card_range] at hcu
    change H.n + S.card = A.card + B.card at hcu
    have hle : S.card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  -- Prove `φ` is a graph isomorphism `G₁ ≃ H` fixing `0 .. k - 1`.
  have hP₁n : (P₁ 0).graph.n = B.card := induceSorted_n H B
  have hφ_lt : ∀ w < G₁.n, φ w < H.n := by
    intro w hw; dsimp only [φ]
    split_ifs with hwC
    · have hwL : w < LA.length := by rw [hLA_len, ← hCn]; exact hwC
      have hm : LA.getD w 0 ∈ A := by
        rw [List.getD_eq_getElem LA 0 hwL]
        exact (A.mem_sort (· ≤ ·)).mp (List.getElem_mem hwL)
      exact Finset.mem_range.mp (hsep.subset_range_left hm)
    · have hlt : w - C.n < (P₁ 0).privList.length := by
        have : G₁.n = C.n + (P₁ 0).privList.length := by simp [G₁, assemble, assembleVerts]
        omega
      have hidx_mem : (P₁ 0).privList.getD (w - C.n) 0 ∈ (P₁ 0).privList := by
        rw [List.getD_eq_getElem _ 0 hlt]; exact List.getElem_mem hlt
      have hidx_lt : (P₁ 0).privList.getD (w - C.n) 0 < B.card :=
        hP₁n ▸ ((P₁ 0).mem_privList.mp hidx_mem).1
      have hidx_ltL : (P₁ 0).privList.getD (w - C.n) 0 < LB.length := hLB_len.symm ▸ hidx_lt
      have hm : LB.getD ((P₁ 0).privList.getD (w - C.n) 0) 0 ∈ B := by
        rw [List.getD_eq_getElem LB 0 hidx_ltL]
        exact (B.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_ltL)
      exact Finset.mem_range.mp (hsep.subset_range_right hm)
  have hφ_priv_notA : ∀ w < G₁.n, ¬ w < C.n → φ w ∈ B \ A := by
    intro w hw hwC
    dsimp only [φ]; simp only [hwC, ↓reduceIte]
    have hlt : w - C.n < (P₁ 0).privList.length := by
      have : G₁.n = C.n + (P₁ 0).privList.length := by simp [G₁, assemble, assembleVerts]
      omega
    have hidx_mem : (P₁ 0).privList.getD (w - C.n) 0 ∈ (P₁ 0).privList := by
      rw [List.getD_eq_getElem _ 0 hlt]; exact List.getElem_mem hlt
    have ⟨hidx_lt0, hno⟩ := (P₁ 0).mem_privList.mp hidx_mem
    have hidx_lt : (P₁ 0).privList.getD (w - C.n) 0 < B.card := hP₁n ▸ hidx_lt0
    have hidx_ltL : (P₁ 0).privList.getD (w - C.n) 0 < LB.length := hLB_len.symm ▸ hidx_lt
    have hmB : LB.getD ((P₁ 0).privList.getD (w - C.n) 0) 0 ∈ B := by
      rw [List.getD_eq_getElem LB 0 hidx_ltL]
      exact (B.mem_sort (· ≤ ·)).mp (List.getElem_mem hidx_ltL)
    refine Finset.mem_sdiff.mpr ⟨hmB, fun hmA =>
      hno ⟨LA.idxOf (LB.getD ((P₁ 0).privList.getD (w - C.n) 0) 0), ?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_inter.mpr ⟨hmA, hmB⟩, rfl⟩
    · dsimp only [P₁]
      rw [hLA_getD_idx _ hmA, List.getD_eq_getElem LB 0 hidx_ltL,
          List.Nodup.idxOf_getElem hLB_nd _ hidx_ltL]
  have hφ_inj : ∀ u < G₁.n, ∀ v < G₁.n, φ u = φ v → u = v := by
    intro u hu v hv heq
    by_cases huC : u < C.n <;> by_cases hvC : v < C.n
    · dsimp only [φ] at heq; simp only [huC, hvC, ↓reduceIte] at heq
      exact hLA_inj u (hCn ▸ huC) v (hCn ▸ hvC) heq
    · have huL : u < LA.length := by rw [hLA_len, ← hCn]; exact huC
      have h1 : φ u ∈ A := by
        dsimp only [φ]; simp only [huC, ↓reduceIte]
        rw [List.getD_eq_getElem LA 0 huL]
        exact (A.mem_sort (· ≤ ·)).mp (List.getElem_mem huL)
      exact absurd (heq ▸ h1) (Finset.mem_sdiff.mp (hφ_priv_notA v hv hvC)).2
    · have hvL : v < LA.length := by rw [hLA_len, ← hCn]; exact hvC
      have h2 : φ v ∈ A := by
        dsimp only [φ]; simp only [hvC, ↓reduceIte]
        rw [List.getD_eq_getElem LA 0 hvL]
        exact (A.mem_sort (· ≤ ·)).mp (List.getElem_mem hvL)
      exact absurd (heq.symm ▸ h2) (Finset.mem_sdiff.mp (hφ_priv_notA u hu huC)).2
    · dsimp only [φ] at heq; simp only [huC, hvC, ↓reduceIte] at heq
      have hG1_eq : G₁.n = C.n + (P₁ 0).privList.length := by simp [G₁, assemble, assembleVerts]
      have hlu : u - C.n < (P₁ 0).privList.length := by omega
      have hlv : v - C.n < (P₁ 0).privList.length := by omega
      have hmem_u : (P₁ 0).privList.getD (u - C.n) 0 ∈ (P₁ 0).privList := by
        rw [List.getD_eq_getElem _ 0 hlu]; exact List.getElem_mem hlu
      have hmem_v : (P₁ 0).privList.getD (v - C.n) 0 ∈ (P₁ 0).privList := by
        rw [List.getD_eq_getElem _ 0 hlv]; exact List.getElem_mem hlv
      have hmu : (P₁ 0).privList.getD (u - C.n) 0 < B.card := hP₁n ▸ ((P₁ 0).mem_privList.mp hmem_u).1
      have hmv : (P₁ 0).privList.getD (v - C.n) 0 < B.card := hP₁n ▸ ((P₁ 0).mem_privList.mp hmem_v).1
      have hidx_eq := hLB_inj _ hmu _ hmv heq
      rw [List.getD_eq_getElem _ 0 hlu, List.getD_eq_getElem _ 0 hlv] at hidx_eq
      have hsub_eq := (List.Nodup.getElem_inj_iff (P₁ 0).privList_nodup).mp hidx_eq
      omega
  have hφ_emb : ∀ b < B.card, φ (hA₁.emb 0 b) = LB.getD b 0 := by
    intro b hb
    by_cases hport : ∃ p ∈ S_C, (P₁ 0).portVert p = b
    · rcases hport with ⟨p, hp, rfl⟩
      rw [hA₁.emb_port 0 p hp]
      have hpC : p < C.n := Finset.mem_range.mp (hSC_sub hp)
      dsimp only [φ]; simp only [hpC, ↓reduceIte]
      rcases Finset.mem_image.mp hp with ⟨v, hvS, rfl⟩
      dsimp only [P₁]
      rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hvS),
          hLB_getD_idx v (Finset.mem_of_mem_inter_right hvS)]
    · have hpriv : b ∈ (P₁ 0).privList := (P₁ 0).mem_privList.mpr ⟨by rwa [induceSorted_n], hport⟩
      have hemb_eq : hA₁.emb 0 b = C.n + (P₁ 0).privList.idxOf b := by
        change assembleEmb C ports P₁ 0 b = _
        unfold assembleEmb; dsimp only [ports]
        simp only [hport, ↓reduceDIte]
        simp [assembleOffset]
      rw [hemb_eq]
      have hnotC : ¬ C.n + (P₁ 0).privList.idxOf b < C.n := by omega
      dsimp only [φ]; simp only [hnotC, ↓reduceIte, Nat.add_sub_cancel_left]
      have hlt := List.idxOf_lt_length_of_mem hpriv
      rw [List.getD_eq_getElem _ 0 hlt, List.getElem_idxOf hlt]
  have hφ_adj : ∀ u < G₁.n, ∀ v < G₁.n, G₁.adj.Adj u v ↔ H.adj.Adj (φ u) (φ v) := by
    intro u hu v hv
    rw [hA₁.adj_iff u v]
    constructor
    · rintro (hC | ⟨i, a, ha, b, hb, hab, rfl, rfl⟩)
      · change C.adj.Adj u v at hC
        rcases induceSorted_adj.mp hC with ⟨huA, hvA, hadj⟩
        have huC : u < C.n := hCn.symm ▸ huA
        have hvC : v < C.n := hCn.symm ▸ hvA
        dsimp only [φ]; simp only [huC, hvC, ↓reduceIte]; exact hadj
      · have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        rw [hP₁n] at ha hb
        rw [hφ_emb a ha, hφ_emb b hb]
        exact (induceSorted_adj.mp hab).2.2
    · intro hadj
      by_cases huC : u < C.n <;> by_cases hvC : v < C.n
      · left; change C.adj.Adj u v
        dsimp only [φ] at hadj; simp only [huC, hvC, ↓reduceIte] at hadj
        exact induceSorted_adj.mpr ⟨hCn ▸ huC, hCn ▸ hvC, hadj⟩
      · have hvBA := hφ_priv_notA v hv hvC
        have huL : u < LA.length := by rw [hLA_len, ← hCn]; exact huC
        have huA : φ u ∈ A := by
          dsimp only [φ]; simp only [huC, ↓reduceIte]
          rw [List.getD_eq_getElem LA 0 huL]
          exact (A.mem_sort (· ≤ ·)).mp (List.getElem_mem huL)
        have huB : φ u ∈ B := by
          by_contra huB
          exact hsep.2 (φ u) (Finset.mem_sdiff.mpr ⟨huA, huB⟩) (φ v) hvBA hadj
        have hvB : φ v ∈ B := (Finset.mem_sdiff.mp hvBA).1
        have ha_lt : LB.idxOf (φ u) < B.card := by
          rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr huB)
        have hb_lt : LB.idxOf (φ v) < B.card := by
          rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr hvB)
        right; refine ⟨0, LB.idxOf (φ u), by rwa [induceSorted_n], LB.idxOf (φ v), by rwa [induceSorted_n], ?_, ?_, ?_⟩
        · exact induceSorted_adj.mpr ⟨ha_lt, hb_lt, by rw [hLB_getD_idx _ huB, hLB_getD_idx _ hvB]; exact hadj⟩
        · exact hφ_inj _ (hA₁.emb_lt 0 _ (by rwa [induceSorted_n])) u hu (by rw [hφ_emb _ ha_lt, hLB_getD_idx _ huB])
        · exact hφ_inj _ (hA₁.emb_lt 0 _ (by rwa [induceSorted_n])) v hv (by rw [hφ_emb _ hb_lt, hLB_getD_idx _ hvB])
      · have huBA := hφ_priv_notA u hu huC
        have hvL : v < LA.length := by rw [hLA_len, ← hCn]; exact hvC
        have hvA : φ v ∈ A := by
          dsimp only [φ]; simp only [hvC, ↓reduceIte]
          rw [List.getD_eq_getElem LA 0 hvL]
          exact (A.mem_sort (· ≤ ·)).mp (List.getElem_mem hvL)
        have hvB : φ v ∈ B := by
          by_contra hvB
          exact hsep.2 (φ v) (Finset.mem_sdiff.mpr ⟨hvA, hvB⟩) (φ u) huBA hadj.symm
        have huB : φ u ∈ B := (Finset.mem_sdiff.mp huBA).1
        have ha_lt : LB.idxOf (φ u) < B.card := by
          rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr huB)
        have hb_lt : LB.idxOf (φ v) < B.card := by
          rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr hvB)
        right; refine ⟨0, LB.idxOf (φ u), by rwa [induceSorted_n], LB.idxOf (φ v), by rwa [induceSorted_n], ?_, ?_, ?_⟩
        · exact induceSorted_adj.mpr ⟨ha_lt, hb_lt, by rw [hLB_getD_idx _ huB, hLB_getD_idx _ hvB]; exact hadj⟩
        · exact hφ_inj _ (hA₁.emb_lt 0 _ (by rwa [induceSorted_n])) u hu (by rw [hφ_emb _ ha_lt, hLB_getD_idx _ huB])
        · exact hφ_inj _ (hA₁.emb_lt 0 _ (by rwa [induceSorted_n])) v hv (by rw [hφ_emb _ hb_lt, hLB_getD_idx _ hvB])
      · have huB : φ u ∈ B := (Finset.mem_sdiff.mp (hφ_priv_notA u hu huC)).1
        have hvB : φ v ∈ B := (Finset.mem_sdiff.mp (hφ_priv_notA v hv hvC)).1
        have ha_lt : LB.idxOf (φ u) < B.card := by
          rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr huB)
        have hb_lt : LB.idxOf (φ v) < B.card := by
          rw [← hLB_len]; exact List.idxOf_lt_length_of_mem ((B.mem_sort (· ≤ ·)).mpr hvB)
        right; refine ⟨0, LB.idxOf (φ u), by rwa [induceSorted_n], LB.idxOf (φ v), by rwa [induceSorted_n], ?_, ?_, ?_⟩
        · exact induceSorted_adj.mpr ⟨ha_lt, hb_lt, by rw [hLB_getD_idx _ huB, hLB_getD_idx _ hvB]; exact hadj⟩
        · exact hφ_inj _ (hA₁.emb_lt 0 _ (by rwa [induceSorted_n])) u hu (by rw [hφ_emb _ ha_lt, hLB_getD_idx _ huB])
        · exact hφ_inj _ (hA₁.emb_lt 0 _ (by rwa [induceSorted_n])) v hv (by rw [hφ_emb _ hb_lt, hLB_getD_idx _ hvB])
  have hφ_fix : ∀ i < k, φ i = i := fun i hi => by
    have hiC : i < C.n := Finset.mem_range.mp (hk_range_C (Finset.mem_range.mpr hi))
    dsimp only [φ]; simp only [hiC, ↓reduceIte]; exact sort_getD_eq_self_of_range_subset hkA hi
  have hφ_surj : ∀ y < H.n, ∃ w < G₁.n, φ w = y := by
    have hbij : (Finset.range G₁.n).image φ = Finset.range H.n := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        exact Finset.mem_range.mpr (hφ_lt w (Finset.mem_range.mp hw))
      · rw [Finset.card_image_of_injOn (fun a ha b hb h => hφ_inj a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) h),
            Finset.card_range, Finset.card_range, hG₁_n]
    intro y hy
    have hy' : y ∈ (Finset.range G₁.n).image φ := hbij.symm ▸ Finset.mem_range.mpr hy
    rcases Finset.mem_image.mp hy' with ⟨w, hw, rfl⟩
    exact ⟨w, Finset.mem_range.mp hw, rfl⟩
  have hfolio_1H : folio G₁ (Finset.range k) δ = folio H (Finset.range k) δ := by
    rw [folio_eq_iff]; intro R _
    constructor
    · rintro ⟨M⟩
      refine ⟨RowModel.mkOfAdj (fun u => (M.branch u).image φ)
        (fun u y hy => by rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩; exact hφ_lt w (M.branch_subset u w hw))
        (fun u => by
          have hconn := M.branch_connected u
          rcases hconn.nonempty with ⟨⟨w₀, hw₀⟩⟩
          have : Nonempty (((M.branch u).image φ : Finset ℕ) : Set ℕ) :=
            ⟨⟨φ w₀, Finset.mem_image_of_mem _ hw₀⟩⟩
          refine ⟨fun a b => ?_⟩
          rcases Finset.mem_image.mp a.2 with ⟨wa, hwa, ha_eq⟩
          rcases Finset.mem_image.mp b.2 with ⟨wb, hwb, hb_eq⟩
          rcases hconn.preconnected ⟨wa, hwa⟩ ⟨wb, hwb⟩ with ⟨p⟩
          suffices ∀ {x y : (M.branch u : Set ℕ)}
              (_ : (G₁.adj.induce (M.branch u : Set ℕ)).Walk x y),
              (H.adj.induce ((M.branch u).image φ : Set ℕ)).Reachable
                ⟨φ x.1, Finset.mem_image_of_mem _ x.2⟩
                ⟨φ y.1, Finset.mem_image_of_mem _ y.2⟩ by
            have ha' : (⟨φ wa, Finset.mem_image_of_mem _ hwa⟩ : ((M.branch u).image φ : Set ℕ)) = a :=
              Subtype.ext ha_eq
            have hb' : (⟨φ wb, Finset.mem_image_of_mem _ hwb⟩ : ((M.branch u).image φ : Set ℕ)) = b :=
              Subtype.ext hb_eq
            rw [← ha', ← hb']; exact this p
          intro x y p; induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj _ ih =>
            have hstep : (H.adj.induce ((M.branch u).image φ : Set ℕ)).Adj
                ⟨φ x₁.1, Finset.mem_image_of_mem _ x₁.2⟩
                ⟨φ x₂.1, Finset.mem_image_of_mem _ x₂.2⟩ :=
              (hφ_adj _ (M.branch_subset u _ x₁.2) _ (M.branch_subset u _ x₂.2)).mp hadj
            exact hstep.reachable.trans ih)
        (fun u v huv => by
          rw [Finset.disjoint_left]; intro y hy1 hy2
          rcases Finset.mem_image.mp hy1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hy2 with ⟨b, hb, heq⟩
          have := hφ_inj b (M.branch_subset v b hb) a (M.branch_subset u a ha) heq
          subst this; exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) ha hb)
        (fun u => by
          ext i; simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hi⟩
            have hw_eq : w = φ w := hφ_inj w (M.branch_subset u w hw) (φ w)
              (by have := Finset.mem_range.mp hi; have := hmin.1.2.1; omega)
              (hφ_fix (φ w) (Finset.mem_range.mp hi)).symm
            rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hw_eq ▸ hw, hi⟩
          · intro hi
            have hi_rng := R.label_subset u hi
            have hi_br := (Finset.mem_inter.mp (M.branch_inter_names u ▸ hi)).1
            exact ⟨⟨i, hi_br, hφ_fix i (Finset.mem_range.mp hi_rng)⟩, hi_rng⟩)
        (fun u v huv => by
          obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
          exact ⟨φ a, Finset.mem_image_of_mem _ ha, φ b, Finset.mem_image_of_mem _ hb,
            (hφ_adj a (M.branch_subset u a ha) b (M.branch_subset v b hb)).mp hab⟩)⟩
    · rintro ⟨M⟩
      choose ψ hψ_lt hψ_eq using hφ_surj
      let ψ0 : ℕ → ℕ := fun y => if hy : y < H.n then ψ y hy else 0
      have hψ0_eq : ∀ y < H.n, φ (ψ0 y) = y := fun y hy => by simp [ψ0, hy, hψ_eq]
      have hψ0_lt : ∀ y < H.n, ψ0 y < G₁.n := fun y hy => by simp [ψ0, hy, hψ_lt]
      have hψ0_fix : ∀ i < k, ψ0 i = i := fun i hi =>
        hφ_inj _ (hψ0_lt i (by have := hmin.1.2.1; omega)) i (by have := hmin.1.2.1; omega)
          ((hψ0_eq i (by have := hmin.1.2.1; omega)).trans (hφ_fix i hi).symm)
      refine ⟨RowModel.mkOfAdj (fun u => (M.branch u).image ψ0)
        (fun u w hw => by rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩; exact hψ0_lt y (M.branch_subset u y hy))
        (fun u => by
          have hconn := M.branch_connected u
          rcases hconn.nonempty with ⟨⟨y₀, hy₀⟩⟩
          have : Nonempty (((M.branch u).image ψ0 : Finset ℕ) : Set ℕ) :=
            ⟨⟨ψ0 y₀, Finset.mem_image_of_mem _ hy₀⟩⟩
          refine ⟨fun a b => ?_⟩
          rcases Finset.mem_image.mp a.2 with ⟨ya, hya, ha_eq⟩
          rcases Finset.mem_image.mp b.2 with ⟨yb, hyb, hb_eq⟩
          rcases hconn.preconnected ⟨ya, hya⟩ ⟨yb, hyb⟩ with ⟨p⟩
          suffices ∀ {x y : (M.branch u : Set ℕ)}
              (_ : (H.adj.induce (M.branch u : Set ℕ)).Walk x y),
              (G₁.adj.induce ((M.branch u).image ψ0 : Set ℕ)).Reachable
                ⟨ψ0 x.1, Finset.mem_image_of_mem _ x.2⟩
                ⟨ψ0 y.1, Finset.mem_image_of_mem _ y.2⟩ by
            have ha' : (⟨ψ0 ya, Finset.mem_image_of_mem _ hya⟩ : ((M.branch u).image ψ0 : Set ℕ)) = a :=
              Subtype.ext ha_eq
            have hb' : (⟨ψ0 yb, Finset.mem_image_of_mem _ hyb⟩ : ((M.branch u).image ψ0 : Set ℕ)) = b :=
              Subtype.ext hb_eq
            rw [← ha', ← hb']; exact this p
          intro x y p; induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x₁ x₂ x₃ hadj _ ih =>
            have hstep : (G₁.adj.induce ((M.branch u).image ψ0 : Set ℕ)).Adj
                ⟨ψ0 x₁.1, Finset.mem_image_of_mem _ x₁.2⟩
                ⟨ψ0 x₂.1, Finset.mem_image_of_mem _ x₂.2⟩ :=
              (hφ_adj _ (hψ0_lt _ (M.branch_subset u _ x₁.2)) _ (hψ0_lt _ (M.branch_subset u _ x₂.2))).mpr
                (by rw [hψ0_eq _ (M.branch_subset u _ x₁.2), hψ0_eq _ (M.branch_subset u _ x₂.2)]; exact hadj)
            exact hstep.reachable.trans ih)
        (fun u v huv => by
          rw [Finset.disjoint_left]; intro w hw1 hw2
          rcases Finset.mem_image.mp hw1 with ⟨a, ha, rfl⟩
          rcases Finset.mem_image.mp hw2 with ⟨b, hb, heq⟩
          have hab : a = b := by
            rw [← hψ0_eq a (M.branch_subset u a ha), ← hψ0_eq b (M.branch_subset v b hb), heq]
          subst hab; exact Finset.disjoint_left.mp (M.branch_disjoint u v huv) ha hb)
        (fun u => by
          ext i; simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨y, hy, rfl⟩, hi⟩
            have hy_eq : y = ψ0 y := by
              calc y = φ (ψ0 y) := (hψ0_eq y (M.branch_subset u y hy)).symm
                _ = ψ0 y := hφ_fix _ (Finset.mem_range.mp hi)
            rw [← M.branch_inter_names u]; exact Finset.mem_inter.mpr ⟨hy_eq ▸ hy, hi⟩
          · intro hi
            have hi_rng := R.label_subset u hi
            have hi_br := (Finset.mem_inter.mp (M.branch_inter_names u ▸ hi)).1
            exact ⟨⟨i, hi_br, hψ0_fix i (Finset.mem_range.mp hi_rng)⟩, hi_rng⟩)
        (fun u v huv => by
          obtain ⟨a, ha, b, hb, hab⟩ := M.exists_adj_join huv
          exact ⟨ψ0 a, Finset.mem_image_of_mem _ ha, ψ0 b, Finset.mem_image_of_mem _ hb,
            (hφ_adj _ (hψ0_lt a (M.branch_subset u a ha)) _ (hψ0_lt b (M.branch_subset v b hb))).mpr
              (by rw [hψ0_eq a (M.branch_subset u a ha), hψ0_eq b (M.branch_subset v b hb)]; exact hab)⟩)⟩
  -- Now check `H' := folioSimpleShadow G₂` satisfies `PreservesRange G₀ k δ H'`!
  have hG₂_valid : G₂.IsValid := by
    intro e he
    simp only [G₂, assemble, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map] at he
    rcases he with heC | ⟨i, e', he', rfl⟩
    · have := hCv e heC
      have hle : C.n ≤ G₂.n := by simp [G₂, assemble, assembleVerts]
      omega
    · have := (P₂ i).valid e' he'
      exact ⟨hA₂.emb_lt i e'.1 this.1, hA₂.emb_lt i e'.2 this.2⟩
  let H' := folioSimpleShadow G₂
  have hH'_pres : PreservesRange G₀ k δ H' := by
    refine ⟨folioSimpleShadow_isSimple G₂, ?_, ?_, ?_⟩
    · change k ≤ G₂.n
      have hkC : k ≤ C.n := by
        rw [hCn]; simpa using Finset.card_le_card hkA
      have hCG2 : C.n ≤ G₂.n := by simp [G₂, assemble, assembleVerts]
      omega
    · intro i hi j hj
      rw [folioSimpleShadow_adj hG₂_valid, hA₂.adj_iff i j, ← hmin.1.2.2.1 i hi j hj]
      have hiC : i < C.n := Finset.mem_range.mp (hk_range_C (Finset.mem_range.mpr hi))
      have hjC : j < C.n := Finset.mem_range.mp (hk_range_C (Finset.mem_range.mpr hj))
      have hiA : i < A.card := hCn ▸ hiC
      have hjA : j < A.card := hCn ▸ hjC
      have hLAi : LA.getD i 0 = i := sort_getD_eq_self_of_range_subset hkA hi
      have hLAj : LA.getD j 0 = j := sort_getD_eq_self_of_range_subset hkA hj
      constructor
      · rintro (hC | ⟨idx, a, ha, b, hb, hab, hea, heb⟩)
        · change C.adj.Adj i j at hC
          have := (induceSorted_adj.mp hC).2.2
          rwa [hLAi, hLAj] at this
        · have hidx0 : idx = 0 := Subsingleton.elim idx 0
          subst hidx0
          have ha_ctx : hA₂.emb 0 a ∈ (Context.ofGraph C hCv).verts := by
            rw [hea]; exact Finset.mem_range.mpr hiC
          have hb_ctx : hA₂.emb 0 b ∈ (Context.ofGraph C hCv).verts := by
            rw [heb]; exact Finset.mem_range.mpr hjC
          rcases (hA₂.emb_mem_ctx 0 a ha).mp ha_ctx with ⟨pa, hpa, rfl⟩
          rcases (hA₂.emb_mem_ctx 0 b hb).mp hb_ctx with ⟨pb, hpb, rfl⟩
          rw [hA₂.emb_port 0 pa hpa] at hea
          rw [hA₂.emb_port 0 pb hpb] at heb
          rw [hea] at hpa hab
          rw [heb] at hpb hab
          rcases Finset.mem_image.mp hpa with ⟨ua, hua, hua_eq⟩
          rcases Finset.mem_image.mp hpb with ⟨ub, hub, hub_eq⟩
          have hua_i : ua = i := by
            have h := hLA_getD_idx ua (Finset.mem_of_mem_inter_left hua)
            rw [hua_eq, hLAi] at h; exact h.symm
          have hub_j : ub = j := by
            have h := hLA_getD_idx ub (Finset.mem_of_mem_inter_left hub)
            rw [hub_eq, hLAj] at h; exact h.symm
          rw [hua_i] at hua
          rw [hub_j] at hub
          dsimp only [P₂] at hab
          rw [hLAi, hLAj] at hab
          have ha_lt : LS.idxOf i < S.card := by
            rw [← hLS_len]; exact List.idxOf_lt_length_of_mem ((S.mem_sort (· ≤ ·)).mpr hua)
          have hb_lt : LS.idxOf j < S.card := by
            rw [← hLS_len]; exact List.idxOf_lt_length_of_mem ((S.mem_sort (· ≤ ·)).mpr hub)
          have := (hP'adj _ ha_lt _ hb_lt).mp hab
          rwa [hLS_getD_idx i hua, hLS_getD_idx j hub] at this
      · intro hadj
        left; change C.adj.Adj i j
        exact induceSorted_adj.mpr ⟨hiA, hjA, by rwa [hLAi, hLAj]⟩
    · rw [folioSimpleShadow_folio hG₂_valid, ← hfolio_12, hfolio_1H, hmin.1.2.2.2]
  have hle : H.n ≤ H'.n := hmin.2 H' hH'_pres
  have hP₂_priv_le : (P₂ 0).privList.length = P'.n - S.card := by
    have hmem : ∀ idx, idx ∈ (P₂ 0).privList ↔ idx < P'.n ∧ S.card ≤ idx := by
      intro idx
      rw [Piece.mem_privList]
      constructor
      · rintro ⟨hidx, hno⟩
        refine ⟨hidx, ?_⟩
        by_contra hlt
        have hlt' : idx < S.card := by omega
        have hltL : idx < LS.length := hLS_len.symm ▸ hlt'
        have hvS : LS.getD idx 0 ∈ S := by
          rw [List.getD_eq_getElem LS 0 hltL]
          exact (S.mem_sort (· ≤ ·)).mp (List.getElem_mem hltL)
        refine hno ⟨LA.idxOf (LS.getD idx 0), Finset.mem_image.mpr ⟨_, hvS, rfl⟩, ?_⟩
        dsimp only [P₂]
        rw [hLA_getD_idx _ (Finset.mem_of_mem_inter_left hvS),
            List.getD_eq_getElem LS 0 hltL, List.Nodup.idxOf_getElem hLS_nd idx hltL]
      · rintro ⟨hidx, hge⟩
        refine ⟨hidx, ?_⟩
        rintro ⟨x, hx, heq⟩
        rcases Finset.mem_image.mp hx with ⟨v, hvS, rfl⟩
        dsimp only [P₂] at heq
        rw [hLA_getD_idx v (Finset.mem_of_mem_inter_left hvS)] at heq
        have hlt : LS.idxOf v < LS.length := List.idxOf_lt_length_of_mem ((S.mem_sort (· ≤ ·)).mpr hvS)
        omega
    have hto : (P₂ 0).privList.toFinset = Finset.Ico S.card P'.n := by
      ext idx; simp [hmem, and_comm]
    rw [← List.toFinset_card_of_nodup (P₂ 0).privList_nodup, hto, Nat.card_Ico]
  have hH'_n : H'.n = A.card + (P'.n - S.card) := by
    change C.n + ∑ j : Fin 1, (P₂ j).privList.length = _
    simp [hCn, hP₂_priv_le]
  have hcu := Finset.card_union_add_card_inter A B
  rw [hsep.1, Finset.card_range] at hcu
  have hSB : S.card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  change H.n + S.card = A.card + B.card at hcu
  omega


end

end MinorDecomp
