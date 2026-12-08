module

public import MinorDecomp.Lean.Bodlaender
import MinorDecomp.Lean.BodlTree
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.4 for the decomposition the program writes

Korhonen's Lemma 5.4 (`lem:bodlputbacksimplsmalldeg`): let `I` be an
independent set of `I_k`-simplicial vertices of degree `< k`, and let `𝒯` be a `k`-lean tree
decomposition of `G * I`. For each `v ∈ I` pick a node `t_v` whose bag contains `N(v)`, and add a
new node `t'_v` with bag `N[v]`, joined to `t_v`. The result is a `(k, k)`-unbreakable tree
decomposition of `G` with adhesion size `< k`.

The program builds one particular decomposition, `smallLiftTD`: the bags of `𝒯` mapped to `G` by
`φ`, then the bag `w :: N w` for the `i`-th vertex `w` of the list `Il`, joined to the node
`tws[i]`. Here `smallLiftTD_spec` proves the lemma for it, following the proof of the paper.

`nbr_subset_image_of_query` gives the hypothesis on `tws` from the answer of the query of
Lemma 3.16: `N(w)` maps to a clique of `G * I`, so some bag holds its image.
-/

@[expose] public section

namespace MinorDecomp

/-- The decomposition of Lemma 5.4 as the program writes it: the bags of `D` mapped by
`φ = phl[·]`, then the bag `w :: N w` for the `i`-th vertex `w` of `Il`, as node `D.k + i`,
joined to node `tws[i]`. -/
def smallLiftTD (phl : List ℕ) (N : ℕ → List ℕ) (Il tws : List ℕ) (D : TreeDecomp) :
    TreeDecomp where
  bags := D.bags.map (List.map fun x => phl.getD x 0) ++ Il.map fun w => w :: N w
  treeEdges := D.treeEdges ++ (List.range Il.length).map fun i => (tws.getD i 0, D.k + i)

end MinorDecomp

end

public section

namespace MinorDecomp

section

variable {phl : List ℕ} {N : ℕ → List ℕ} {Il tws : List ℕ} {D : TreeDecomp}

lemma smallLiftTD_k : (smallLiftTD phl N Il tws D).k = D.k + Il.length := by
  simp [smallLiftTD, TreeDecomp.k]

private lemma getD_old {t : ℕ} (ht : t < D.k) :
    (smallLiftTD phl N Il tws D).bags.getD t [] =
      (D.bags.getD t []).map fun x => phl.getD x 0 := by
  have ht' : t < D.bags.length := ht
  simp only [smallLiftTD]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using ht'),
    List.getElem_map, List.getD_eq_getElem _ _ ht']

private lemma getD_new {i : ℕ} (hi : i < Il.length) :
    (smallLiftTD phl N Il tws D).bags.getD (D.k + i) [] =
      Il.getD i 0 :: N (Il.getD i 0) := by
  have hk : D.k = D.bags.length := rfl
  simp only [smallLiftTD]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_map, List.getD_eq_getElem _ _ hi]
  simp [hk]

lemma smallLiftTD_bag_old {t : ℕ} (ht : t < D.k) :
    (smallLiftTD phl N Il tws D).bag t = (D.bag t).image fun x => phl.getD x 0 := by
  classical
  simp only [TreeDecomp.bag]
  rw [getD_old ht]
  ext x; simp

lemma smallLiftTD_bag_new {i : ℕ} (hi : i < Il.length) :
    (smallLiftTD phl N Il tws D).bag (D.k + i) =
      insert (Il.getD i 0) (N (Il.getD i 0)).toFinset := by
  classical
  simp only [TreeDecomp.bag]
  rw [getD_new hi, List.toFinset_cons]

/-- The tree of `smallLiftTD`: the tree of `D`, and each new node `D.k + i` joined to
`tws[i]`. -/
lemma smallLiftTD_adj {s t : Fin (smallLiftTD phl N Il tws D).k} :
    (smallLiftTD phl N Il tws D).tree.Adj s t ↔ s ≠ t ∧
      ((∃ e ∈ D.treeEdges, Joins e s t) ∨
        ∃ i < Il.length, Joins (tws.getD i 0, D.k + i) s t) := by
  simp only [TreeDecomp.tree, smallLiftTD, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨hne, e, he | ⟨i, hi, rfl⟩, hj⟩
    · exact ⟨hne, Or.inl ⟨e, he, hj⟩⟩
    · exact ⟨hne, Or.inr ⟨i, hi, hj⟩⟩
  · rintro ⟨hne, ⟨e, he, hj⟩ | ⟨i, hi, hj⟩⟩
    · exact ⟨hne, e, Or.inl he, hj⟩
    · exact ⟨hne, _, Or.inr ⟨i, hi, rfl⟩, hj⟩

/-- The tree of `smallLiftTD` is a tree: it is connected, since each new node is joined to an old
one, and it has one edge less than nodes. -/
lemma smallLiftTD_isTree {G' : Graph} (hD : D.IsTreeDecomposition G')
    (htw : ∀ i < Il.length, tws.getD i 0 < D.k) :
    (smallLiftTD phl N Il tws D).tree.IsTree := by
  set D' := smallLiftTD phl N Il tws D with hD'
  have hk : D'.k = D.k + Il.length := smallLiftTD_k
  have hE : ∀ e ∈ D'.treeEdges, e.1 < D'.k ∧ e.2 < D'.k ∧ e.1 ≠ e.2 := by
    intro e he
    simp only [hD', smallLiftTD, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with he | ⟨i, hi, rfl⟩
    · have := hD.1 e he; omega
    · have := htw i hi; dsimp only; omega
  have hN : (D'.treeEdges.map fun e => s(e.1, e.2)).Nodup := by
    simp only [hD', smallLiftTD, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨hD.2.1, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj hij
      simp only [Function.comp, List.mem_range] at hij hi hj
      rcases Sym2.eq_iff.mp hij with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · have := htw j hj; omega
    · intro a ha b hb hab
      simp only [List.mem_map, List.mem_range, Function.comp] at ha hb
      obtain ⟨e, he, rfl⟩ := ha
      obtain ⟨i, hi, rfl⟩ := hb
      have h1 := hD.1 e he
      rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  have hlen : D'.treeEdges.length + 1 = D'.k := by
    have := TreeDecomp.treeEdges_length_succ hD
    simp only [hD', smallLiftTD, List.length_append, List.length_map, List.length_range] at hk ⊢
    omega
  refine TreeDecomp.isTree_of_connected hE hN ?_ hlen
  have hk0 : 0 < D.k := by
    obtain ⟨u⟩ := hD.2.2.1.connected.nonempty
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) u.2
  let emb : D.tree →g D'.tree :=
    ⟨fun z => ⟨z.1, by omega⟩, fun {u v} huv => smallLiftTD_adj.mpr ⟨fun h => huv.ne
      (Fin.ext (Fin.mk.inj_iff.mp h)), Or.inl (huv.2)⟩⟩
  have hbase : ∀ z : Fin D'.k, ∃ x : Fin D.k, D'.tree.Reachable z (emb x) := by
    intro z
    by_cases hz : z.1 < D.k
    · exact ⟨⟨z.1, hz⟩, SimpleGraph.Reachable.refl _⟩
    · have hi : z.1 - D.k < Il.length := by omega
      refine ⟨⟨tws.getD (z.1 - D.k) 0, htw _ hi⟩, SimpleGraph.Adj.reachable ?_⟩
      refine smallLiftTD_adj.mpr ⟨fun h => ?_, Or.inr ⟨z.1 - D.k, hi, Or.inr ⟨rfl, ?_⟩⟩⟩
      · have h2 : z.1 = tws.getD (z.1 - D.k) 0 := congrArg Fin.val h
        have := htw _ hi
        omega
      · show D.k + (z.1 - D.k) = z.1
        omega
  have : Nonempty (Fin D'.k) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨xa, hxa⟩ := hbase a
  obtain ⟨xb, hxb⟩ := hbase b
  obtain ⟨q⟩ := hD.2.2.1.connected xa xb
  exact (hxa.trans ⟨q.map emb⟩).trans hxb.symm

end

section Spec

variable {G G' : Graph} {k : ℕ} {phl : List ℕ} {N : ℕ → List ℕ} {Il tws : List ℕ}
  {D : TreeDecomp}

private lemma getD_mem_of_lt {i : ℕ} (hi : i < Il.length) : Il.getD i 0 ∈ Il := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-- An old bag of `smallLiftTD` holds no vertex of `I`. -/
private lemma notMem_I_of_old (he : G.IsElimIndep Il.toFinset G' (fun x => phl.getD x 0))
    (hD : D.IsTreeDecomposition G') {t : ℕ} (ht : t < D.k) {v : ℕ}
    (hv : v ∈ (D.bag t).image fun x => phl.getD x 0) : v ∉ Il := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  intro hI
  exact (Finset.mem_sdiff.mp (he.2.1 x (hD.2.2.2.2.1 ⟨t, ht⟩ x hx))).2 (List.mem_toFinset.mpr hI)

/-- A new bag `N[w]`, `w = Il[i]`, holds a vertex `v` of `I` only when `v = w`. -/
private lemma eq_of_mem_new (hG : G.IsValid) (hInd : G.IsIndepSet Il.toFinset)
    (hN : ∀ w ∈ Il, (N w).toFinset = G.nbrFinset w) {i : ℕ} (hi : i < Il.length) {v : ℕ}
    (hvI : v ∈ Il) (hv : v ∈ insert (Il.getD i 0) (N (Il.getD i 0)).toFinset) :
    v = Il.getD i 0 := by
  rcases Finset.mem_insert.mp hv with h | h
  · exact h
  · rw [hN _ (getD_mem_of_lt hi)] at h
    exact (hInd.2 _ (List.mem_toFinset.mpr (getD_mem_of_lt hi)) v (List.mem_toFinset.mpr hvI)
      ((Graph.mem_nbrFinset hG).mp h)).elim

lemma smallLiftTD_edges (hD : D.IsTreeDecomposition G')
    (htw : ∀ i < Il.length, tws.getD i 0 < D.k) :
    (∀ e ∈ (smallLiftTD phl N Il tws D).treeEdges,
      e.1 < (smallLiftTD phl N Il tws D).k ∧ e.2 < (smallLiftTD phl N Il tws D).k ∧
        e.1 ≠ e.2) ∧
    ((smallLiftTD phl N Il tws D).treeEdges.map fun e => s(e.1, e.2)).Nodup := by
  have hk : (smallLiftTD phl N Il tws D).k = D.k + Il.length := smallLiftTD_k
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [smallLiftTD, List.mem_append, List.mem_map, List.mem_range] at he
    rcases he with he | ⟨i, hi, rfl⟩
    · have := hD.1 e he; omega
    · have := htw i hi; dsimp only; omega
  · simp only [smallLiftTD, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨hD.2.1, ?_, ?_⟩
    · refine List.Nodup.map_on ?_ List.nodup_range
      intro i hi j hj hij
      simp only [Function.comp, List.mem_range] at hij hi hj
      rcases Sym2.eq_iff.mp hij with ⟨_, h⟩ | ⟨h, _⟩
      · omega
      · have := htw j hj; omega
    · intro a ha b hb hab
      simp only [List.mem_map, List.mem_range, Function.comp] at ha hb
      obtain ⟨e, he, rfl⟩ := ha
      obtain ⟨i, hi, rfl⟩ := hb
      have h1 := hD.1 e he
      rcases Sym2.eq_iff.mp hab with ⟨_, h⟩ | ⟨h, _⟩ <;> omega

/-- **The decomposition of Lemma 5.4 is a tree decomposition of `G`.** Each new bag `N[w]` is a
leaf joined to a bag holding `N(w)`, so the vertices of `N(w)` keep connected sets of bags, and
`w` lies in its own leaf only. -/
theorem smallLiftTD_isTreeDecomposition (hG : G.IsValid) (hInd : G.IsIndepSet Il.toFinset)
    (hnd : Il.Nodup) (he : G.IsElimIndep Il.toFinset G' (fun x => phl.getD x 0))
    (hN : ∀ w ∈ Il, (N w).toFinset = G.nbrFinset w) (hD : D.IsTreeDecomposition G')
    (htw : ∀ i < Il.length, tws.getD i 0 < D.k ∧
      G.nbrFinset (Il.getD i 0) ⊆ (D.bag (tws.getD i 0)).image fun x => phl.getD x 0) :
    (smallLiftTD phl N Il tws D).IsTreeDecomposition G := by
  classical
  set φ : ℕ → ℕ := fun x => phl.getD x 0 with hφ
  set D' := smallLiftTD phl N Il tws D with hD'
  have hk : D'.k = D.k + Il.length := smallLiftTD_k
  have htw1 : ∀ i < Il.length, tws.getD i 0 < D.k := fun i hi => (htw i hi).1
  obtain ⟨hE, hNd⟩ := smallLiftTD_edges (phl := phl) (N := N) hD htw1
  have hT : D'.tree.IsTree := smallLiftTD_isTree hD htw1
  have hold : ∀ {t : ℕ}, t < D.k → D'.bag t = (D.bag t).image φ := fun ht => smallLiftTD_bag_old ht
  have hnew : ∀ {i : ℕ}, i < Il.length →
      D'.bag (D.k + i) = insert (Il.getD i 0) (N (Il.getD i 0)).toFinset :=
    fun hi => smallLiftTD_bag_new hi
  -- the preimage of a vertex outside `I`
  have hpre : ∀ v < G.n, v ∉ Il → ∃ x < G'.n, φ x = v := fun v hv hvI =>
    he.2.2.2.1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hv, fun h => hvI
      (List.mem_toFinset.mp h)⟩)
  have hold_iff : ∀ {t : ℕ}, t < D.k → ∀ {v x : ℕ}, x < G'.n → φ x = v →
      (v ∈ (D.bag t).image φ ↔ x ∈ D.bag t) := by
    intro t ht v x hx hfx
    constructor
    · intro hv
      obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp hv
      have : y = x := he.2.2.1 y (hD.2.2.2.2.1 ⟨t, ht⟩ y hy) x hx (hfy.trans hfx.symm)
      rwa [← this]
    · intro hxt; exact Finset.mem_image.mpr ⟨x, hxt, hfx⟩
  refine ⟨hE, hNd, hT, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hG'0 : G'.n = 0 := by
      by_contra hne
      have := Finset.mem_range.mp (Finset.mem_sdiff.mp (he.2.1 0 (Nat.pos_of_ne_zero hne))).1
      omega
    have hIl : Il.length = 0 := by
      by_contra hne
      have := Finset.mem_range.mp (hInd.1 (List.mem_toFinset.mpr
        (getD_mem_of_lt (Nat.pos_of_ne_zero hne))))
      omega
    have := hD.2.2.2.1 hG'0
    omega
  · intro t v hv
    by_cases ht : t.1 < D.k
    · rw [hold ht] at hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mp (Finset.mem_sdiff.mp (he.2.1 x (hD.2.2.2.2.1 ⟨t.1, ht⟩ x hx))).1
    · have hi : t.1 - D.k < Il.length := by omega
      rw [show t.1 = D.k + (t.1 - D.k) by omega, hnew hi] at hv
      rcases Finset.mem_insert.mp hv with h | h
      · rw [h]; exact Finset.mem_range.mp (hInd.1 (List.mem_toFinset.mpr (getD_mem_of_lt hi)))
      · rw [hN _ (getD_mem_of_lt hi)] at h
        exact Finset.mem_range.mp (G.nbrFinset_subset_range _ h)
  · intro v hv
    by_cases hvI : v ∈ Il
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvI
      refine ⟨⟨D.k + i, by omega⟩, ?_⟩
      rw [hnew hi, List.getD_eq_getElem _ _ hi]
      exact Finset.mem_insert_self _ _
    · obtain ⟨x, hx, hfx⟩ := hpre v hv hvI
      obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 x hx
      refine ⟨⟨t.1, by omega⟩, ?_⟩
      rw [hold t.2]
      exact Finset.mem_image.mpr ⟨x, ht, hfx⟩
  · intro e heG
    by_cases hloop : e.1 = e.2
    · obtain ⟨t, ht⟩ := (show ∀ v < G.n, ∃ t : Fin D'.k, v ∈ D'.bag t from by
        intro v hv
        by_cases hvI : v ∈ Il
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvI
          refine ⟨⟨D.k + i, by omega⟩, ?_⟩
          rw [hnew hi, List.getD_eq_getElem _ _ hi]
          exact Finset.mem_insert_self _ _
        · obtain ⟨x, hx, hfx⟩ := hpre v hv hvI
          obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 x hx
          refine ⟨⟨t.1, by omega⟩, ?_⟩
          rw [hold t.2]
          exact Finset.mem_image.mpr ⟨x, ht, hfx⟩) e.1 (hG e heG).1
      exact ⟨t, ht, hloop ▸ ht⟩
    · have hadj : G.adj.Adj e.1 e.2 := ⟨hloop, e, heG, Or.inl ⟨rfl, rfl⟩⟩
      have hleaf : ∀ {a b : ℕ}, G.adj.Adj a b → a ∈ Il →
          ∃ t : Fin D'.k, a ∈ D'.bag t ∧ b ∈ D'.bag t := by
        intro a b hab haI
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haI
        refine ⟨⟨D.k + i, by omega⟩, ?_, ?_⟩
        · rw [hnew hi, List.getD_eq_getElem _ _ hi]; exact Finset.mem_insert_self _ _
        · rw [hnew hi, List.getD_eq_getElem _ _ hi]
          refine Finset.mem_insert_of_mem ?_
          rw [hN _ (List.getElem_mem hi)]
          exact (Graph.mem_nbrFinset hG).mpr hab
      by_cases h1 : e.1 ∈ Il
      · exact hleaf hadj h1
      · by_cases h2 : e.2 ∈ Il
        · obtain ⟨t, ht1, ht2⟩ := hleaf hadj.symm h2
          exact ⟨t, ht2, ht1⟩
        · obtain ⟨x, hx, hfx⟩ := hpre e.1 (hG e heG).1 h1
          obtain ⟨y, hy, hfy⟩ := hpre e.2 (hG e heG).2 h2
          have hxy : x ≠ y := fun h => hloop (by rw [← hfx, ← hfy, h])
          obtain ⟨_, e', he', hj'⟩ := (he.2.2.2.2 x y).mpr
            ⟨hx, hy, hxy, Or.inl (by rw [hfx, hfy]; exact hadj)⟩
          obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e' he'
          refine ⟨⟨t.1, by omega⟩, ?_, ?_⟩ <;> rw [hold t.2]
          · rcases hj' with ⟨h1', _⟩ | ⟨_, h2'⟩
            · exact Finset.mem_image.mpr ⟨x, h1' ▸ ht1, hfx⟩
            · exact Finset.mem_image.mpr ⟨x, h2' ▸ ht2, hfx⟩
          · rcases hj' with ⟨_, h2'⟩ | ⟨h1', _⟩
            · exact Finset.mem_image.mpr ⟨y, h2' ▸ ht2, hfy⟩
            · exact Finset.mem_image.mpr ⟨y, h1' ▸ ht1, hfy⟩
  · intro v hv
    by_cases hvI : v ∈ Il
    · -- `v ∈ I` lies only in its own leaf
      obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hvI
      let tv : Fin D'.k := ⟨D.k + i, by omega⟩
      have htv : v ∈ D'.bag tv := by
        show v ∈ D'.bag (D.k + i)
        rw [hnew hi, List.getD_eq_getElem _ _ hi, hvi]; exact Finset.mem_insert_self _ _
      have honly : ∀ t : Fin D'.k, v ∈ D'.bag t → t = tv := by
        intro t ht
        by_cases htd : t.1 < D.k
        · rw [hold htd] at ht
          exact (notMem_I_of_old he hD htd ht hvI).elim
        · have hj : t.1 - D.k < Il.length := by omega
          rw [show t.1 = D.k + (t.1 - D.k) by omega, hnew hj] at ht
          have hveq := eq_of_mem_new hG hInd hN hj hvI ht
          rw [List.getD_eq_getElem _ _ hj] at hveq
          have hij : i = t.1 - D.k :=
            (List.Nodup.getElem_inj_iff hnd).mp (hvi.trans hveq)
          exact Fin.ext (by simp only [tv]; omega)
      have : Nonempty {t : Fin D'.k | v ∈ D'.bag t} := ⟨⟨tv, htv⟩⟩
      refine ⟨fun a b => ?_⟩
      have ha : a = ⟨tv, htv⟩ := Subtype.ext (honly a.1 a.2)
      have hb : b = ⟨tv, htv⟩ := Subtype.ext (honly b.1 b.2)
      rw [ha, hb]
    · obtain ⟨x, hx, hfx⟩ := hpre v hv hvI
      have hconnx := hD.2.2.2.2.2.2.2 x hx
      have hbase : ∀ t : Fin D.k, v ∈ D'.bag (⟨t.1, by omega⟩ : Fin D'.k) ↔ x ∈ D.bag t := by
        intro t
        show v ∈ D'.bag t.1 ↔ _
        rw [hold t.2]; exact hold_iff t.2 hx hfx
      obtain ⟨t₀, ht₀⟩ := hD.2.2.2.2.2.1 x hx
      have : Nonempty {t : Fin D'.k | v ∈ D'.bag t} := ⟨⟨⟨t₀.1, by omega⟩, (hbase t₀).mpr ht₀⟩⟩
      refine ⟨fun a b => ?_⟩
      have hto_base : ∀ z : {t : Fin D'.k | v ∈ D'.bag t},
          ∃ (y : Fin D.k) (hy : v ∈ D'.bag (⟨y.1, by omega⟩ : Fin D'.k)),
            (D'.tree.induce {t : Fin D'.k | v ∈ D'.bag t}).Reachable z ⟨⟨y.1, by omega⟩, hy⟩ := by
        intro z
        by_cases hz : z.1.1 < D.k
        · exact ⟨⟨z.1.1, hz⟩, z.2, SimpleGraph.Reachable.refl _⟩
        · have hj : z.1.1 - D.k < Il.length := by omega
          have hz2 : v ∈ D'.bag z.1.1 := z.2
          rw [show z.1.1 = D.k + (z.1.1 - D.k) by omega, hnew hj] at hz2
          have hvN : v ∈ G.nbrFinset (Il.getD (z.1.1 - D.k) 0) := by
            rcases Finset.mem_insert.mp hz2 with hveq | h
            · exact (hvI (hveq ▸ getD_mem_of_lt hj)).elim
            · rwa [hN _ (getD_mem_of_lt hj)] at h
          let p : Fin D.k := ⟨tws.getD (z.1.1 - D.k) 0, (htw _ hj).1⟩
          have hvp : v ∈ D'.bag (⟨p.1, by omega⟩ : Fin D'.k) := by
            show v ∈ D'.bag p.1
            rw [hold p.2]; exact (htw _ hj).2 hvN
          have hadj : D'.tree.Adj z.1 ⟨p.1, by omega⟩ := by
            refine smallLiftTD_adj.mpr ⟨fun h => ?_, Or.inr ⟨z.1.1 - D.k, hj, Or.inr ⟨rfl, ?_⟩⟩⟩
            · have h2 : z.1.1 = p.1 := congrArg Fin.val h
              have := p.2
              omega
            · show D.k + (z.1.1 - D.k) = z.1.1
              omega
          exact ⟨p, hvp, SimpleGraph.Adj.reachable hadj⟩
      obtain ⟨ya, hya, hra⟩ := hto_base a
      obtain ⟨yb, hyb, hrb⟩ := hto_base b
      obtain ⟨q⟩ := hconnx ⟨ya, (hbase ya).mp hya⟩ ⟨yb, (hbase yb).mp hyb⟩
      let indHom : (D.tree.induce {t : Fin D.k | x ∈ D.bag t.1}) →g
          (D'.tree.induce {t : Fin D'.k | v ∈ D'.bag t}) :=
        ⟨fun u => ⟨⟨u.1.1, by omega⟩, (hbase u.1).mpr u.2⟩,
          fun {u₁ u₂} hu => smallLiftTD_adj.mpr ⟨fun h => hu.ne (Subtype.ext (Fin.ext
            (Fin.mk.inj_iff.mp h))), Or.inl hu.2⟩⟩
      exact (hra.trans ⟨q.map indHom⟩).trans hrb.symm

/-- **The adhesions of the decomposition of Lemma 5.4 have size `< k`.** An old edge keeps its
adhesion up to `φ`, and the adhesion of a new edge is `N(w)`, of size `< k`. -/
theorem smallLiftTD_adhesion
    (hSimp : ∀ w ∈ Il, G.IsIkSimplicial k w ∧ (G.nbrFinset w).card < k)
    (he : G.IsElimIndep Il.toFinset G' (fun x => phl.getD x 0))
    (hN : ∀ w ∈ Il, (N w).toFinset = G.nbrFinset w) (hlean : D.IsLean G' k)
    (htw : ∀ i < Il.length, tws.getD i 0 < D.k) :
    ∀ s t : Fin (smallLiftTD phl N Il tws D).k, (smallLiftTD phl N Il tws D).tree.Adj s t →
      ((smallLiftTD phl N Il tws D).bag s ∩ (smallLiftTD phl N Il tws D).bag t).card < k := by
  classical
  have hD : D.IsTreeDecomposition G' := hlean.1
  have hk : (smallLiftTD phl N Il tws D).k = D.k + Il.length := smallLiftTD_k
  -- an old bag meets a new bag `N[w]` inside `N(w)`
  have hmix : ∀ {s i : ℕ}, s < D.k → i < Il.length →
      ((D.bag s).image (fun x => phl.getD x 0) ∩
        insert (Il.getD i 0) (N (Il.getD i 0)).toFinset).card < k := by
    intro s i hs hi
    have hsub : (D.bag s).image (fun x => phl.getD x 0) ∩
        insert (Il.getD i 0) (N (Il.getD i 0)).toFinset ⊆ G.nbrFinset (Il.getD i 0) := by
      intro v hv
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hv).2 with h | h
      · exact (notMem_I_of_old he hD hs (Finset.mem_inter.mp hv).1 (h ▸ getD_mem_of_lt hi)).elim
      · rwa [hN _ (getD_mem_of_lt hi)] at h
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (hSimp _ (getD_mem_of_lt hi)).2
  intro s t hst
  obtain ⟨hne, ⟨e, he', hj⟩ | ⟨i, hi, hj⟩⟩ := smallLiftTD_adj.mp hst
  · have h1 := hD.1 e he'
    have hs : s.1 < D.k := by rcases hj with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    have ht : t.1 < D.k := by rcases hj with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    rw [smallLiftTD_bag_old hs, smallLiftTD_bag_old ht]
    have hsub : (D.bag s.1).image (fun x => phl.getD x 0) ∩
        (D.bag t.1).image (fun x => phl.getD x 0) ⊆
          (D.bag s.1 ∩ D.bag t.1).image (fun x => phl.getD x 0) := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
      obtain ⟨y, hy, hfy⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
      have hxy : y = x :=
        he.2.2.1 y (hD.2.2.2.2.1 ⟨t.1, ht⟩ y hy) x (hD.2.2.2.2.1 ⟨s.1, hs⟩ x hx) hfy
      exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxy ▸ hy⟩, rfl⟩
    have hadjD : D.tree.Adj ⟨s.1, hs⟩ ⟨t.1, ht⟩ :=
      ⟨fun h => hne (Fin.ext (Fin.mk.inj_iff.mp h)), e, he', hj⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (D.bag s.1 ∩ D.bag t.1).card := Finset.card_image_le
      _ < k := hlean.2.1 ⟨s.1, hs⟩ ⟨t.1, ht⟩ hadjD
  · have htwi := htw i hi
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only at h1 h2
      rw [← h1, ← h2, smallLiftTD_bag_old htwi, smallLiftTD_bag_new hi]
      exact hmix htwi hi
    · dsimp only at h1 h2
      rw [← h1, ← h2, smallLiftTD_bag_old htwi, smallLiftTD_bag_new hi, Finset.inter_comm]
      exact hmix htwi hi

/-- **The decomposition of Lemma 5.4 is `(k, k)`-unbreakable.** By Lemma 5.3 each `N[w]` lies on
one side of a cut of order `< k`. So a new bag cannot be broken, and a cut that breaks an old bag
would give a cut of `G * I` that breaks the same bag of `D`, which is `(k, k)`-unbreakable by
Observation 3.3. -/
theorem smallLiftTD_unbreakable (hG : G.IsValid) (hInd : G.IsIndepSet Il.toFinset)
    (hSimp : ∀ w ∈ Il, G.IsIkSimplicial k w ∧ (G.nbrFinset w).card < k)
    (he : G.IsElimIndep Il.toFinset G' (fun x => phl.getD x 0))
    (hN : ∀ w ∈ Il, (N w).toFinset = G.nbrFinset w) (hlean : D.IsLean G' k) :
    (smallLiftTD phl N Il tws D).IsUnbreakable G k k := by
  classical
  have hD : D.IsTreeDecomposition G' := hlean.1
  have hk : (smallLiftTD phl N Il tws D).k = D.k + Il.length := smallLiftTD_k
  intro t A B hAB hord
  have hside : ∀ w ∈ Il.toFinset, G.closedNbrFinset w ⊆ A ∨ G.closedNbrFinset w ⊆ B :=
    fun w hw => Graph.improved_clique_subset_separation hG
      (Finset.insert_subset (hInd.1 hw) (G.nbrFinset_subset_range w))
      ((hSimp w (List.mem_toFinset.mp hw)).1.closedNbr_clique hG) hAB hord
  by_cases ht : t.1 < D.k
  · rw [smallLiftTD_bag_old ht]
    obtain ⟨hAB', _, hcard'⟩ := he.pullback_separation hG hAB hside
    let A' := (Finset.range G'.n).filter fun x => phl.getD x 0 ∈ A
    let B' := (Finset.range G'.n).filter fun x => phl.getD x 0 ∈ B
    have hord' : (A' ∩ B').card < k := by
      rw [hcard']; exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset) hord
    have hcardX : ∀ X : Finset ℕ, (X ∩ (D.bag t.1).image fun x => phl.getD x 0).card ≤
        (((Finset.range G'.n).filter fun x => phl.getD x 0 ∈ X) ∩ D.bag t.1).card := by
      intro X
      have hsub : X ∩ (D.bag t.1).image (fun x => phl.getD x 0) ⊆
          (((Finset.range G'.n).filter fun x => phl.getD x 0 ∈ X) ∩ D.bag t.1).image
            (fun x => phl.getD x 0) := by
        intro v hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).2
        exact Finset.mem_image.mpr ⟨x, Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hD.2.2.2.2.1 ⟨t.1, ht⟩ x hx),
            (Finset.mem_inter.mp hv).1⟩, hx⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    rcases (hlean.isUnbreakable le_rfl) ⟨t.1, ht⟩ A' B' hAB' hord' with h1 | h2
    · exact Or.inl (lt_of_le_of_lt (hcardX A) h1)
    · exact Or.inr (lt_of_le_of_lt (hcardX B) h2)
  · have hi : t.1 - D.k < Il.length := by omega
    have hwI := getD_mem_of_lt hi
    rw [show t.1 = D.k + (t.1 - D.k) by omega, smallLiftTD_bag_new hi, hN _ hwI]
    change (A ∩ G.closedNbrFinset _).card < k ∨ (B ∩ G.closedNbrFinset _).card < k
    rcases hside _ (List.mem_toFinset.mpr hwI) with hwA | hwB
    · right
      have hsub : B ∩ G.closedNbrFinset (Il.getD (t.1 - D.k) 0) ⊆ A ∩ B := fun v hv =>
        Finset.mem_inter.mpr ⟨hwA (Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hord
    · left
      have hsub : A ∩ G.closedNbrFinset (Il.getD (t.1 - D.k) 0) ⊆ A ∩ B := fun v hv =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).1, hwB (Finset.mem_inter.mp hv).2⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) hord

/-- **Korhonen, Lemma 5.4 (`lem:bodlputbacksimplsmalldeg`), for the decomposition the program
writes.** Let `I` (the list `Il`, without repeats) be an independent set of `I_k`-simplicial
vertices of degree `< k`, let `G'` with `φ = phl[·]` be `G * I`, and let `D` be a `k`-lean tree
decomposition of `G'`. If node `tws[i]` of `D` has `N(Il[i])` in its bag (mapped by `φ`), then
`smallLiftTD` is a `(k, k)`-unbreakable tree decomposition of `G` with adhesion size `< k`. -/
theorem smallLiftTD_spec (hG : G.IsValid) (hInd : G.IsIndepSet Il.toFinset) (hnd : Il.Nodup)
    (hSimp : ∀ w ∈ Il, G.IsIkSimplicial k w ∧ (G.nbrFinset w).card < k)
    (he : G.IsElimIndep Il.toFinset G' (fun x => phl.getD x 0))
    (hN : ∀ w ∈ Il, (N w).toFinset = G.nbrFinset w) (hlean : D.IsLean G' k)
    (htw : ∀ i < Il.length, tws.getD i 0 < D.k ∧
      G.nbrFinset (Il.getD i 0) ⊆ (D.bag (tws.getD i 0)).image fun x => phl.getD x 0) :
    (smallLiftTD phl N Il tws D).IsTreeDecomposition G ∧
      (smallLiftTD phl N Il tws D).IsUnbreakable G k k ∧
      ∀ s t : Fin (smallLiftTD phl N Il tws D).k, (smallLiftTD phl N Il tws D).tree.Adj s t →
        ((smallLiftTD phl N Il tws D).bag s ∩ (smallLiftTD phl N Il tws D).bag t).card < k :=
  ⟨smallLiftTD_isTreeDecomposition hG hInd hnd he hN hlean.1 htw,
    smallLiftTD_unbreakable hG hInd hSimp he hN hlean,
    smallLiftTD_adhesion hSimp he hN hlean fun i hi => (htw i hi).1⟩

/-- **The bag of a vertex of `I`, from the query of Lemma 3.16.** Let `w ∈ I` and let `ψ` map
each neighbour `u` of `w` to its vertex of `G * I` (`φ (ψ u) = u`). The image of `N(w)` is a
clique of `G * I`, so some bag of `D` holds it. If `r` is the answer of the query for this image
(its bag holds the image when some bag does), then `N(w)` lies in the bag of `r`, mapped by
`φ`. -/
theorem nbr_subset_image_of_query (hG : G.IsValid)
    (he : G.IsElimIndep Il.toFinset G' (fun x => phl.getD x 0)) (hD : D.IsTreeDecomposition G')
    {w : ℕ} (hw : w ∈ Il) {Nw : List ℕ} (hNw : Nw.toFinset = G.nbrFinset w) {ψ : ℕ → ℕ}
    (hψ : ∀ u ∈ Nw, ψ u < G'.n ∧ phl.getD (ψ u) 0 = u) {r : ℕ}
    (hr : ∀ t : Fin D.k, (∀ v ∈ Nw.map ψ, v ∈ D.bag t) → ∀ v ∈ Nw.map ψ, v ∈ D.bag r) :
    G.nbrFinset w ⊆ (D.bag r).image fun x => phl.getD x 0 := by
  classical
  have hclique : ∀ x ∈ (Nw.map ψ).toFinset, ∀ y ∈ (Nw.map ψ).toFinset, x ≠ y → G'.adj.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    have huN : u ∈ G.nbrFinset w := hNw ▸ List.mem_toFinset.mpr hu
    have hu'N : u' ∈ G.nbrFinset w := hNw ▸ List.mem_toFinset.mpr hu'
    refine (he.2.2.2.2 _ _).mpr ⟨(hψ u hu).1, (hψ u' hu').1, hxy, Or.inr ⟨w,
      List.mem_toFinset.mpr hw, ?_, ?_⟩⟩
    · beta_reduce; rw [(hψ u hu).2]; exact (Graph.mem_nbrFinset hG).mp huN
    · beta_reduce; rw [(hψ u' hu').2]; exact (Graph.mem_nbrFinset hG).mp hu'N
  have hsub : (Nw.map ψ).toFinset ⊆ Finset.range G'.n := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact Finset.mem_range.mpr (hψ u hu).1
  obtain ⟨t, ht⟩ := hD.exists_bag_containing_clique hsub hclique
  have hall := hr t (fun v hv => ht (List.mem_toFinset.mpr hv))
  intro u hu
  have huN : u ∈ Nw := List.mem_toFinset.mp (hNw ▸ hu)
  refine Finset.mem_image.mpr ⟨ψ u, hall _ (List.mem_map.mpr ⟨u, huN, rfl⟩), (hψ u huN).2⟩

end Spec

end MinorDecomp
