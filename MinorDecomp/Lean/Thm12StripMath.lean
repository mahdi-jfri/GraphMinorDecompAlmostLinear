module

public import MinorDecomp.Lean.BodlRecMath
public import MinorDecomp.Lean.BodlSmallMath
public import MinorDecomp.Lean.UnbrLeanMergeEquiv
public import MinorDecomp.Lean.SBDMath
import MinorDecomp.Wram.FastArithHook

/-!
# Theorem 1.2: the vertices without edges

The proof of Theorem 1.2 (Section 4.1) runs Main Lemma 4.8 on the hypergraph
`H(G)`, whose hyperedges are the vertices and the edges of `G`. Main Lemma 4.8 asks for a normal
hypergraph: every vertex in at least two hyperedges. A vertex of `G` without edges lies in one
hyperedge of `H(G)` only, so `H(G)` is not normal when `G` has such a vertex.

We remove these vertices first and put them back at the end, as Lemma 5.4 does for the vertices
of small degree. Let `I` be the list of vertices without edges (`isoList`).

* `stripG G k` is `G` without `I`, with the other vertices renamed to `0, …, n₀ - 1` in
  increasing order (the graph `G * I` that `elBuild` writes). It is simple, it has the edges of
  `G`, and none of its vertices is without edges (`stripG_isSimple`, `stripG_m`,
  `stripG_noIso`).
* `stripT G T` is `T` with `I` removed from every bag and the other vertices renamed. When `T`
  is a `(2k, k)`-unbreakable tree decomposition of `G` with adhesion size at most `2k`, so is
  `stripT G T` for `stripG G k` (`stripT_isTreeDecomposition`, `stripT_isUnbreakable`,
  `stripT_adh`).
* `liftTD G D₀` is `D₀` with the vertices renamed back, and a leaf `{w}` for each `w ∈ I`,
  joined to node `0`. If `D₀` is a `k`-lean tree decomposition of `stripG G k`, then `liftTD G D₀`
  is a `k`-lean tree decomposition of `G` (`liftTD_isLean`). A new leaf meets no other bag, so a
  separator of size `< |X₁|` for a set `X₁` in a new leaf is empty, and the first edge of the path
  from that leaf has an empty adhesion. Two old nodes use the leanness of `D₀`.
-/

@[expose] public section

open MinorDecomp.Wram

namespace MinorDecomp

/-! ## The vertices without edges -/

/-- The vertices of `G` without edges, in increasing order. -/
def isoList (G : Graph) : List ℕ :=
  (List.range G.n).filter fun v => decide (incNbrList G v = [])

lemma mem_isoList {G : Graph} {v : ℕ} : v ∈ isoList G ↔ v < G.n ∧ incNbrList G v = [] := by
  simp [isoList]

lemma nodup_isoList (G : Graph) : (isoList G).Nodup := List.nodup_range.filter _

lemma isoList_lt {G : Graph} {v : ℕ} (hv : v ∈ isoList G) : v < G.n := (mem_isoList.mp hv).1

/-- A vertex without edges has no neighbour. -/
lemma not_adj_of_mem_isoList {G : Graph} {v u : ℕ} (hv : v ∈ isoList G) : ¬ G.adj.Adj v u := by
  rintro ⟨_, e, he, hj⟩
  have hu : u ∈ incNbrList G v := mem_incNbrList_iff.mpr ⟨e, he, hj⟩
  rw [(mem_isoList.mp hv).2] at hu
  simp at hu

/-- The ends of an edge are not in `isoList G`. -/
lemma not_mem_isoList_of_edge {G : Graph} {e : ℕ × ℕ} (he : e ∈ G.edges) :
    e.1 ∉ isoList G ∧ e.2 ∉ isoList G := by
  constructor
  · intro h
    have hu : e.2 ∈ incNbrList G e.1 := mem_incNbrList_iff.mpr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    rw [(mem_isoList.mp h).2] at hu
    simp at hu
  · intro h
    have hu : e.1 ∈ incNbrList G e.2 := mem_incNbrList_iff.mpr ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
    rw [(mem_isoList.mp h).2] at hu
    simp at hu

lemma isIndepSet_isoList (G : Graph) : G.IsIndepSet (isoList G).toFinset :=
  ⟨fun _ hv => Finset.mem_range.mpr (isoList_lt (List.mem_toFinset.mp hv)),
    fun _ hu _ _ => not_adj_of_mem_isoList (List.mem_toFinset.mp hu)⟩

lemma nbrFinset_of_mem_isoList {G : Graph} {w : ℕ} (hw : w ∈ isoList G) : G.nbrFinset w = ∅ := by
  classical
  ext u
  simp only [Graph.nbrFinset, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  exact fun _ => not_adj_of_mem_isoList hw

/-! ## The renaming `φ` and its inverse `ψ` -/

section Rename

variable {G : Graph}

/-- The number of vertices with edges. -/
abbrev stripN (G : Graph) : ℕ := (elPhi G.n (isoList G)).length

/-- The old name `φ x` of the new vertex `x`. -/
abbrev stripPhi (G : Graph) (x : ℕ) : ℕ := (elPhi G.n (isoList G)).getD x 0

/-- The new name `ψ v` of the old vertex `v`. -/
abbrev stripPsi (G : Graph) (v : ℕ) : ℕ := (elPsiL G.n (isoList G)).getD v 0

lemma stripPhi_mem {x : ℕ} (hx : x < stripN G) : stripPhi G x < G.n ∧ stripPhi G x ∉ isoList G := by
  have h : stripPhi G x ∈ elPhi G.n (isoList G) := by
    simp only [stripPhi]; rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx
  exact mem_elPhi.mp h

lemma stripPhi_inj {x y : ℕ} (hx : x < stripN G) (hy : y < stripN G)
    (h : stripPhi G x = stripPhi G y) : x = y := by
  simp only [stripPhi] at h
  rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at h
  exact (nodup_elPhi G.n (isoList G)).getElem_inj_iff.mp h

lemma stripPsi_spec {v : ℕ} (hv : v < G.n) (hvl : v ∉ isoList G) :
    stripPsi G v < stripN G ∧ stripPhi G (stripPsi G v) = v :=
  el_psi hv hvl

lemma stripPsi_phi {x : ℕ} (hx : x < stripN G) : stripPsi G (stripPhi G x) = x := by
  obtain ⟨h1, h2⟩ := stripPhi_mem hx
  obtain ⟨h3, h4⟩ := stripPsi_spec h1 h2
  exact stripPhi_inj h3 hx h4

/-- Every vertex with edges is `φ x` for some `x`. -/
lemma exists_stripPhi {v : ℕ} (hv : v < G.n) (hvl : v ∉ isoList G) :
    ∃ x < stripN G, stripPhi G x = v :=
  ⟨stripPsi G v, (stripPsi_spec hv hvl).1, (stripPsi_spec hv hvl).2⟩

/-- `φ` is injective on every set of new vertices. -/
lemma stripPhi_injOn {X : Finset ℕ} (hX : ∀ x ∈ X, x < stripN G) :
    Set.InjOn (stripPhi G) X := fun x hx y hy h => stripPhi_inj (hX x hx) (hX y hy) h

/-- A set of new vertices that `φ` maps into `Y` has at most `|Y|` elements. -/
lemma card_le_of_stripPhi {X Y : Finset ℕ} (hX : ∀ x ∈ X, x < stripN G)
    (hXY : ∀ x ∈ X, stripPhi G x ∈ Y) : X.card ≤ Y.card :=
  Finset.card_le_card_of_injOn (stripPhi G) hXY (stripPhi_injOn hX)

end Rename

/-! ## The graph without the vertices without edges -/

/-- `G` without the vertices without edges, renamed by `ψ`: the graph `G * I` that `elBuild`
writes for `I = isoList G`. -/
def stripG (G : Graph) (k : ℕ) : Graph := gsGraph G (elPhi G.n (isoList G)) k

section StripG

variable {G : Graph} {k : ℕ}

lemma stripG_n : (stripG G k).n = stripN G := rfl

/-- No vertex of `I` has a neighbour, so `G * I` gets no new edges. -/
lemma gsTri_isoList : gsTri G (elPhi G.n (isoList G)) k = [] := by
  unfold gsTri
  refine List.flatMap_eq_nil_iff.mpr fun w hw => ?_
  unfold gsTriW
  split_ifs with hlow
  · have hwl : w ∈ isoList G := by
      by_contra hn
      exact hlow.1 (mem_elPhi.mpr ⟨List.mem_range.mp hw, hn⟩)
    rw [(mem_isoList.mp hwl).2]
    simp [gsPairs]
  · rfl

lemma stripG_edges : (stripG G k).edges = gsOld G (elPhi G.n (isoList G)) := by
  simp [stripG, gsGraph, gsTri_isoList]

/-- `G * I` has the edges of `G`: both ends of every edge have edges. -/
lemma stripG_m (hG : G.IsValid) : (stripG G k).m = G.m := by
  have hf : G.edges.filter (fun e => decide (e.1 ∈ elPhi G.n (isoList G) ∧
      e.2 ∈ elPhi G.n (isoList G))) = G.edges := by
    refine List.filter_eq_self.mpr fun e he => ?_
    have h1 := not_mem_isoList_of_edge he
    have h2 := hG e he
    simp only [decide_eq_true_eq]
    exact ⟨mem_elPhi.mpr ⟨h2.1, h1.1⟩, mem_elPhi.mpr ⟨h2.2, h1.2⟩⟩
  simp only [Graph.m, stripG_edges, gsOld, List.length_map]
  rw [hf]

lemma stripG_elim (hG : G.IsSimple) :
    G.IsElimIndep (isoList G).toFinset (stripG G k) (stripPhi G) :=
  el_isElimIndep hG (isIndepSet_isoList G) fun w hw => by
    rw [(mem_isoList.mp hw).2]; simp

/-- Two new vertices are adjacent when their old names are. -/
lemma stripG_adj (hG : G.IsSimple) {x y : ℕ} :
    (stripG G k).adj.Adj x y ↔ x < stripN G ∧ y < stripN G ∧ x ≠ y ∧
      G.adj.Adj (stripPhi G x) (stripPhi G y) := by
  rw [(stripG_elim hG).2.2.2.2]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine or_iff_left fun ⟨w, hw, hwx, _⟩ => ?_
  exact not_adj_of_mem_isoList (List.mem_toFinset.mp hw) hwx

lemma stripG_isValid (hG : G.IsSimple) : (stripG G k).IsValid := (stripG_elim hG).1

lemma stripG_isSimple (hG : G.IsSimple) : (stripG G k).IsSimple := by
  classical
  wr_set φl := elPhi G.n (isoList G) with hφl
  have hidx : ∀ a ∈ φl, ∀ b ∈ φl, φl.idxOf a = φl.idxOf b → a = b := by
    intro a ha b hb h
    have ha' := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
    have hb' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
    rw [← ha', ← hb']
    simp only [h]
  wr_set L := G.edges.filter (fun e => decide (e.1 ∈ φl ∧ e.2 ∈ φl)) with hL
  have hLmem : ∀ e ∈ L, e ∈ G.edges ∧ e.1 ∈ φl ∧ e.2 ∈ φl := by
    intro e he
    have := List.mem_filter.mp he
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, this.2⟩
  have hE : (stripG G k).edges = L.map fun e => (φl.idxOf e.1, φl.idxOf e.2) := by
    rw [stripG_edges]; rfl
  refine ⟨stripG_isValid hG, fun e he => ?_, ?_⟩
  · rw [hE] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2, h3⟩ := hLmem e' he'
    exact fun h => hG.2.1 e' h1 (hidx _ h2 _ h3 h)
  · rw [hE, List.map_map]
    have hsub : (L.map fun e => s(e.1, e.2)).Nodup :=
      hG.2.2.sublist ((List.filter_sublist).map _)
    have hLnd : L.Nodup := hsub.of_map _
    refine hLnd.map_on fun x hx y hy hxy => ?_
    refine List.inj_on_of_nodup_map hsub hx hy ?_
    obtain ⟨_, hx1, hx2⟩ := hLmem x hx
    obtain ⟨_, hy1, hy2⟩ := hLmem y hy
    simp only [Function.comp, Sym2.eq_iff] at hxy ⊢
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hidx _ hx1 _ hy1 h1, hidx _ hx2 _ hy2 h2⟩
    · exact Or.inr ⟨hidx _ hx1 _ hy2 h1, hidx _ hx2 _ hy1 h2⟩

/-- Every vertex of `G * I` lies on an edge. -/
lemma stripG_noIso (hG : G.IsSimple) {x : ℕ} (hx : x < (stripG G k).n) :
    ∃ e ∈ (stripG G k).edges, x = e.1 ∨ x = e.2 := by
  obtain ⟨hv, hvl⟩ := stripPhi_mem (G := G) hx
  have hne : incNbrList G (stripPhi G x) ≠ [] := fun h => hvl (mem_isoList.mpr ⟨hv, h⟩)
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨e, he, hj⟩ := mem_incNbrList_iff.mp hu
  have hφx : (elPhi G.n (isoList G)).idxOf (stripPhi G x) = x :=
    bm_idxOf_getD_of_nodup (nodup_elPhi _ _) hx
  have hends := not_mem_isoList_of_edge he
  have hval := hG.1 e he
  refine ⟨((elPhi G.n (isoList G)).idxOf e.1, (elPhi G.n (isoList G)).idxOf e.2), ?_, ?_⟩
  · rw [stripG_edges]
    refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
    simp only [decide_eq_true_eq]
    exact ⟨mem_elPhi.mpr ⟨hval.1, hends.1⟩, mem_elPhi.mpr ⟨hval.2, hends.2⟩⟩
  · rcases hj with ⟨h1, _⟩ | ⟨_, h2⟩
    · left; simp only; rw [h1, hφx]
    · right; simp only; rw [h2, hφx]

/-- With at least one edge, `G * I` has at least two vertices. -/
lemma two_le_stripN (hG : G.IsSimple) (hm : 1 ≤ G.m) : 2 ≤ stripN G := by
  classical
  have he : G.edges[0]'hm ∈ G.edges := List.getElem_mem hm
  have hends := not_mem_isoList_of_edge he
  have hval := hG.1 _ he
  have hne := hG.2.1 _ he
  have h1 : (G.edges[0]'hm).1 ∈ elPhi G.n (isoList G) := mem_elPhi.mpr ⟨hval.1, hends.1⟩
  have h2 : (G.edges[0]'hm).2 ∈ elPhi G.n (isoList G) := mem_elPhi.mpr ⟨hval.2, hends.2⟩
  have hsub : ({(G.edges[0]'hm).1, (G.edges[0]'hm).2} : Finset ℕ) ⊆
      (elPhi G.n (isoList G)).toFinset := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact List.mem_toFinset.mpr h1
    · exact List.mem_toFinset.mpr h2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne, List.toFinset_card_of_nodup (nodup_elPhi _ _)] at hc
  exact hc

end StripG

/-- `H(G)` is normal when every vertex of `G` lies on an edge: the vertex `v` lies in the
hyperedge `v` and in the hyperedge of an edge at `v`. -/
lemma HGraph.ofGraphNat_isNormal {G : Graph} (hG : G.IsValid)
    (hno : ∀ v < G.n, ∃ e ∈ G.edges, v = e.1 ∨ v = e.2) : (HGraph.ofGraphNat G).IsNormal := by
  classical
  intro v hv
  rw [HGraph.ofGraphNat_verts hG, Finset.mem_range] at hv
  obtain ⟨e, he, hve⟩ := hno v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  refine Finset.one_lt_card.mpr ⟨v, ?_, G.n + j, ?_, by wr_omega⟩
  · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [HGraph.ofGraphNat, Finset.mem_range]; wr_omega
    · simp [HGraph.ofGraphNat, hv]
  · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [HGraph.ofGraphNat, Finset.mem_range, Graph.m]; wr_omega
    · have hget : G.edges.getD (G.n + j - G.n) (0, 0) = G.edges[j] := by
        rw [show G.n + j - G.n = j by wr_omega, List.getD_eq_getElem _ _ hj]
      simp only [HGraph.ofGraphNat, show ¬ G.n + j < G.n by wr_omega, ite_false, hget]
      rcases hve with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-! ## The decomposition without the vertices without edges -/

/-- `T` with the vertices without edges removed from every bag and the others renamed by `ψ`. -/
def stripT (G : Graph) (T : TreeDecomp) : TreeDecomp :=
  ⟨T.bags.map fun b => (b.filter fun v => decide (incNbrList G v ≠ [])).map (stripPsi G),
    T.treeEdges⟩

section StripT

variable {G : Graph} {T : TreeDecomp}

lemma stripT_k : (stripT G T).k = T.k := by simp [stripT, TreeDecomp.k]

lemma stripT_treeEdges : (stripT G T).treeEdges = T.treeEdges := rfl

/-- **The bags of `stripT G T`:** `x` is in the new bag of `t` when `x` is a new vertex and `φ x`
is in the bag of `t`. -/
lemma mem_stripT_bag (hT : ∀ t : Fin T.k, ∀ v ∈ T.bag t, v < G.n) {t x : ℕ} :
    x ∈ (stripT G T).bag t ↔ x < stripN G ∧ stripPhi G x ∈ T.bag t := by
  have hget : (stripT G T).bags.getD t [] =
      ((T.bags.getD t []).filter fun v => decide (incNbrList G v ≠ [])).map (stripPsi G) := by
    simp only [stripT, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases T.bags[t]? <;> rfl
  simp only [TreeDecomp.bag, hget, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨v, ⟨hvb, hvne⟩, rfl⟩
    have htk : t < T.k := by
      by_contra h
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        simp [TreeDecomp.k] at h; wr_omega)] at hvb
    have hvn : v < G.n := hT ⟨t, htk⟩ v (List.mem_toFinset.mpr hvb)
    have hvl : v ∉ isoList G := fun h => hvne (mem_isoList.mp h).2
    obtain ⟨h1, h2⟩ := stripPsi_spec hvn hvl
    exact ⟨h1, by rw [h2]; exact hvb⟩
  · rintro ⟨hx, hb⟩
    obtain ⟨h1, h2⟩ := stripPhi_mem (G := G) hx
    refine ⟨stripPhi G x, ⟨hb, fun h => h2 (mem_isoList.mpr ⟨h1, h⟩)⟩,
      stripPsi_phi hx⟩

/-- The renaming of the nodes, between `T` and `stripT G T`. -/
def stripTEquiv (G : Graph) (T : TreeDecomp) : Fin T.k ≃ Fin (stripT G T).k :=
  finCongr stripT_k.symm

lemma stripTEquiv_val (i : Fin T.k) : (stripTEquiv G T i).1 = i.1 := rfl

lemma stripT_adj (i j : Fin T.k) :
    (stripT G T).tree.Adj (stripTEquiv G T i) (stripTEquiv G T j) ↔ T.tree.Adj i j := by
  simp only [TreeDecomp.tree, stripT_treeEdges, stripTEquiv_val]
  refine and_congr_left fun _ => ?_
  constructor
  · intro h hij; exact h (by rw [hij])
  · intro h hij; exact h (Fin.ext (by simpa [stripTEquiv_val] using congrArg Fin.val hij))

/-- **`stripT G T` is a tree decomposition of `stripG G k`**, when `G` has an edge. -/
theorem stripT_isTreeDecomposition {k : ℕ} (hG : G.IsSimple) (hT : T.IsTreeDecomposition G)
    (hm : 1 ≤ G.m) : (stripT G T).IsTreeDecomposition (stripG G k) := by
  have hb := hT.2.2.2.2.1
  wr_set σ := stripTEquiv G T
  have hadj := stripT_adj (G := G) (T := T)
  have hσb : ∀ (i : Fin T.k) x, x ∈ (stripT G T).bag (σ i) ↔
      x < stripN G ∧ stripPhi G x ∈ T.bag i := fun i x => by
    rw [show ((σ i : Fin (stripT G T).k) : ℕ) = (i : ℕ) from rfl]
    exact mem_stripT_bag hb
  have hk := stripT_k (G := G) (T := T)
  refine ⟨fun e he => ?_, hT.2.1, (TreeDecomp.treeIsoOfEquiv σ hadj).isTree_iff.mp hT.2.2.1,
    fun h0 => ?_, fun t x hx => ?_, fun x hx => ?_, fun e he => ?_, fun x hx => ?_⟩
  · rw [stripT_treeEdges] at he; rw [hk]; exact hT.1 e he
  · have := two_le_stripN hG hm; rw [stripG_n] at h0; wr_omega
  · exact ((mem_stripT_bag hb).mp hx).1
  · rw [stripG_n] at hx
    obtain ⟨h1, _⟩ := stripPhi_mem (G := G) hx
    obtain ⟨t, ht⟩ := hT.2.2.2.2.2.1 _ h1
    exact ⟨σ t, (hσb t x).mpr ⟨hx, ht⟩⟩
  · have hne : e.1 ≠ e.2 := (stripG_isSimple (k := k) hG).2.1 e he
    have hadjG : (stripG G k).adj.Adj e.1 e.2 := ⟨hne, e, he, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨h1, h2, _, hφ⟩ := (stripG_adj hG).mp hadjG
    obtain ⟨_, e', he', hj⟩ := hφ
    obtain ⟨t, ht1, ht2⟩ := hT.2.2.2.2.2.2.1 e' he'
    refine ⟨σ t, (hσb t _).mpr ⟨h1, ?_⟩, (hσb t _).mpr ⟨h2, ?_⟩⟩
    · rcases hj with ⟨h, _⟩ | ⟨_, h⟩ <;> rw [← h] <;> assumption
    · rcases hj with ⟨_, h⟩ | ⟨h, _⟩ <;> rw [← h] <;> assumption
  · rw [stripG_n] at hx
    obtain ⟨h1, _⟩ := stripPhi_mem (G := G) hx
    let isoV : T.tree.induce {t : Fin T.k | stripPhi G x ∈ T.bag t} ≃g
        (stripT G T).tree.induce {t : Fin (stripT G T).k | x ∈ (stripT G T).bag t} :=
      { toFun := fun t => ⟨σ t.1, (hσb t.1 x).mpr ⟨hx, t.2⟩⟩
        invFun := fun t => ⟨σ.symm t.1, by
          have h := t.2
          change x ∈ (stripT G T).bag t.1 at h
          rw [← σ.apply_symm_apply t.1] at h
          exact ((hσb _ x).mp h).2⟩
        left_inv := fun t => Subtype.ext (σ.symm_apply_apply t.1)
        right_inv := fun t => Subtype.ext (σ.apply_symm_apply t.1)
        map_rel_iff' := fun {a b} => hadj a.1 b.1 }
    exact isoV.connected_iff.mp (hT.2.2.2.2.2.2.2 _ h1)

/-- **The adhesions of `stripT G T` are no larger than those of `T`.** -/
theorem stripT_adh (hT : T.IsTreeDecomposition G) {a : ℕ}
    (hadh : ∀ s t : Fin T.k, T.tree.Adj s t → (T.bag s ∩ T.bag t).card ≤ a) :
    ∀ s t : Fin (stripT G T).k, (stripT G T).tree.Adj s t →
      ((stripT G T).bag s ∩ (stripT G T).bag t).card ≤ a := by
  have hb := hT.2.2.2.2.1
  wr_set σ := stripTEquiv G T
  intro s t hst
  obtain ⟨s', rfl⟩ := σ.surjective s
  obtain ⟨t', rfl⟩ := σ.surjective t
  have h' := hadh s' t' ((stripT_adj s' t').mp hst)
  refine le_trans (card_le_of_stripPhi (G := G) (Y := T.bag s' ∩ T.bag t') ?_ ?_) h'
  · intro x hx
    exact ((mem_stripT_bag hb).mp (Finset.mem_inter.mp hx).1).1
  · intro x hx
    have h1 := (mem_stripT_bag hb).mp (Finset.mem_inter.mp hx).1
    have h2 := (mem_stripT_bag hb).mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩

/-- **`stripT G T` is `(s, k')`-unbreakable when `T` is.** A separation `(A₀, B₀)` of
`stripG G k` gives the separation `(φ(A₀) ∪ I, φ(B₀))` of `G` of the same order, and `φ` maps
the parts of a new bag into the parts of the old bag. -/
theorem stripT_isUnbreakable {k s k' : ℕ} (hG : G.IsSimple) (hT : T.IsTreeDecomposition G)
    (hU : T.IsUnbreakable G s k') : (stripT G T).IsUnbreakable (stripG G k) s k' := by
  classical
  have hb := hT.2.2.2.2.1
  wr_set σ := stripTEquiv G T
  intro t A0 B0 hsep hord
  obtain ⟨t', rfl⟩ := σ.surjective t
  have hA0 : ∀ x ∈ A0, x < stripN G := fun x hx =>
    Finset.mem_range.mp (hsep.subset_range_left hx)
  have hB0 : ∀ x ∈ B0, x < stripN G := fun x hx =>
    Finset.mem_range.mp (hsep.subset_range_right hx)
  wr_set A := A0.image (stripPhi G) ∪ (isoList G).toFinset with hA
  wr_set B := B0.image (stripPhi G) with hB
  have hmemA : ∀ x ∈ A0, stripPhi G x ∈ A := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have hmemB : ∀ x ∈ B0, stripPhi G x ∈ B := fun x hx => Finset.mem_image_of_mem _ hx
  -- the order of `(A, B)` is that of `(A₀, B₀)`
  have hAB : (A ∩ B).card < k' := by
    refine lt_of_le_of_lt ?_ hord
    have hsub : A ∩ B ⊆ (A0 ∩ B0).image (stripPhi G) := by
      intro v hv
      obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
      obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.mp hvB
      rcases Finset.mem_union.mp hvA with h | h
      · obtain ⟨a, ha0, hab⟩ := Finset.mem_image.mp h
        have := stripPhi_inj (hA0 a ha0) (hB0 b hb0) hab
        subst this
        exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨ha0, hb0⟩)
      · exact absurd (List.mem_toFinset.mp h) (stripPhi_mem (hB0 b hb0)).2
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  -- `(A, B)` is a separation of `G`
  have hsepG : G.IsSeparation A B := by
    refine ⟨?_, fun u hu v hv huv => ?_⟩
    · ext v
      simp only [hA, hB, Finset.mem_union, Finset.mem_range]
      constructor
      · rintro ((h | h) | h)
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
          exact (stripPhi_mem (hA0 a ha)).1
        · exact isoList_lt (List.mem_toFinset.mp h)
        · obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp h
          exact (stripPhi_mem (hB0 b hb')).1
      · intro hv
        by_cases hvl : v ∈ isoList G
        · exact Or.inl (Or.inr (List.mem_toFinset.mpr hvl))
        · obtain ⟨x, hx, rfl⟩ := exists_stripPhi hv hvl
          have hxr : x ∈ A0 ∪ B0 := by rw [hsep.1]; exact Finset.mem_range.mpr hx
          rcases Finset.mem_union.mp hxr with h | h
          · exact Or.inl (Or.inl (Finset.mem_image_of_mem _ h))
          · exact Or.inr (Finset.mem_image_of_mem _ h)
    · obtain ⟨huA, huB⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨hvB, hvA⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.mp hvB
      have hul : u ∉ isoList G := fun h => not_adj_of_mem_isoList h huv
      rcases Finset.mem_union.mp huA with h | h
      · obtain ⟨a, ha0, rfl⟩ := Finset.mem_image.mp h
        have haB : a ∉ B0 := fun h' => huB (hmemB a h')
        have hbA : b ∉ A0 := fun h' => hvA (hmemA b h')
        have hne : a ≠ b := fun h' => haB (h' ▸ hb0)
        exact hsep.2 a (Finset.mem_sdiff.mpr ⟨ha0, haB⟩) b (Finset.mem_sdiff.mpr ⟨hb0, hbA⟩)
          ((stripG_adj hG).mpr ⟨hA0 a ha0, hB0 b hb0, hne, huv⟩)
      · exact hul (List.mem_toFinset.mp h)
  have hσb : ∀ x, x ∈ (stripT G T).bag (σ t') ↔ x < stripN G ∧ stripPhi G x ∈ T.bag t' :=
    fun x => by
      rw [show ((σ t' : Fin (stripT G T).k) : ℕ) = (t' : ℕ) from rfl]
      exact mem_stripT_bag hb
  rcases hU t' A B hsepG hAB with h | h
  · left
    refine lt_of_le_of_lt (card_le_of_stripPhi (G := G) (Y := A ∩ T.bag t') ?_ ?_) h
    · intro x hx; exact hA0 x (Finset.mem_inter.mp hx).1
    · intro x hx
      exact Finset.mem_inter.mpr ⟨hmemA x (Finset.mem_inter.mp hx).1,
        ((hσb x).mp (Finset.mem_inter.mp hx).2).2⟩
  · right
    refine lt_of_le_of_lt (card_le_of_stripPhi (G := G) (Y := B ∩ T.bag t') ?_ ?_) h
    · intro x hx; exact hB0 x (Finset.mem_inter.mp hx).1
    · intro x hx
      exact Finset.mem_inter.mpr ⟨hmemB x (Finset.mem_inter.mp hx).1,
        ((hσb x).mp (Finset.mem_inter.mp hx).2).2⟩

end StripT

/-! ## Putting the vertices back -/

/-- `D₀` with the vertices renamed by `φ`, and a leaf `{w}` for each vertex `w` without edges,
joined to node `0`. This is what `smOut` writes with the empty neighbour lists of `I`. -/
abbrev liftTD (G : Graph) (D0 : TreeDecomp) : TreeDecomp :=
  smallLiftTD (elPhi G.n (isoList G)) (incNbrList G) (isoList G)
    (List.replicate (isoList G).length 0) D0

/-- Every vertex on a walk of a valid graph is a vertex, if the walk ends at one. -/
lemma walk_support_lt {G : Graph} (hG : G.IsValid) {u v : ℕ} (p : G.adj.Walk u v)
    (hv : v < G.n) : ∀ z ∈ p.support, z < G.n := by
  induction p with
  | nil => intro z hz; rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rwa [hz]
  | cons h q ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact (hG.adj_lt h).1
    · exact ih hv z hz

section Lift

variable {G : Graph} {k k' : ℕ} {D0 : TreeDecomp}

lemma liftTD_k : (liftTD G D0).k = D0.k + (isoList G).length := smallLiftTD_k

lemma liftTD_bag_new {i : ℕ} (hi : i < (isoList G).length) :
    (liftTD G D0).bag (D0.k + i) = {(isoList G).getD i 0} := by
  rw [smallLiftTD_bag_new hi, (mem_isoList.mp (getD_mem_of_lt hi)).2]
  rfl

/-- The bag of a new node `t ≥ D₀.k` is `{w}`, for the vertex `w` of number `t - D₀.k`. -/
lemma liftTD_bag_new' {t : ℕ} (ht : D0.k ≤ t) (hi : t - D0.k < (isoList G).length) :
    (liftTD G D0).bag t = {(isoList G).getD (t - D0.k) 0} := by
  have h := liftTD_bag_new (G := G) (D0 := D0) hi
  rwa [Nat.add_sub_cancel' ht] at h

/-- A new leaf shares no vertex with any other node. -/
lemma liftTD_inter_new (hD0 : D0.IsTreeDecomposition (stripG G k')) {t u : Fin (liftTD G D0).k}
    (ht : D0.k ≤ t.1) (hut : u ≠ t) : (liftTD G D0).bag t ∩ (liftTD G D0).bag u = ∅ := by
  have hk : (liftTD G D0).k = D0.k + (isoList G).length := liftTD_k
  have hi : t.1 - D0.k < (isoList G).length := by have := t.2; wr_omega
  have htb : (liftTD G D0).bag t = {(isoList G).getD (t.1 - D0.k) 0} := liftTD_bag_new' ht hi
  rw [htb, Finset.singleton_inter_of_notMem]
  intro hw
  by_cases hu : u.1 < D0.k
  · rw [smallLiftTD_bag_old hu] at hw
    obtain ⟨x, hx, hxw⟩ := Finset.mem_image.mp hw
    have hxn : x < stripN G := hD0.2.2.2.2.1 ⟨u.1, hu⟩ x hx
    exact (stripPhi_mem (G := G) hxn).2 (by simp only [stripPhi]; rw [hxw]; exact getD_mem_of_lt hi)
  · have hj : u.1 - D0.k < (isoList G).length := by have := u.2; wr_omega
    have hub : (liftTD G D0).bag u = {(isoList G).getD (u.1 - D0.k) 0} :=
      liftTD_bag_new' (by wr_omega) hj
    rw [hub, Finset.mem_singleton] at hw
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hw
    have := (nodup_isoList G).getElem_inj_iff.mp hw
    exact hut (Fin.ext (by wr_omega))

/-- From a new leaf `t` to any other node there is a path adhesion that is empty: the first edge
of the path leaves `t`. -/
lemma liftTD_pathAdh_new (hD0 : D0.IsTreeDecomposition (stripG G k'))
    (hT : (liftTD G D0).tree.IsTree) {t t' : Fin (liftTD G D0).k} (ht : D0.k ≤ t.1)
    (hne : t ≠ t') :
    (liftTD G D0).IsPathAdhesion t t' ∅ ∧ (liftTD G D0).IsPathAdhesion t' t ∅ := by
  obtain ⟨p⟩ := hT.connected.preconnected t t'
  wr_set q := p.toPath with hq
  have hqp : q.1.IsPath := q.2
  cases hc : q.1 with
  | nil => exact absurd rfl hne
  | @cons _ u _ h r =>
    have hu : u ≠ t := fun h' => (h' ▸ h).ne rfl
    have hA : (liftTD G D0).bag t ∩ (liftTD G D0).bag u = ∅ := liftTD_inter_new hD0 ht hu
    have he : s(t, u) ∈ (SimpleGraph.Walk.cons h r).edges := by simp
    rw [hc] at hqp
    refine ⟨⟨_, hqp, t, u, he, hA.symm⟩, ⟨_, hqp.reverse, t, u, ?_, hA.symm⟩⟩
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
    exact he

/-- **Putting the vertices without edges back keeps a lean decomposition lean.** -/
theorem liftTD_isLean (hG : G.IsSimple) (hk : 1 ≤ k) (hD0 : D0.IsLean (stripG G k') k) :
    (liftTD G D0).IsLean G k := by
  classical
  have hD0t := hD0.1
  have hK : 0 < D0.k := RootedOrder.k_pos hD0t.2.2.1
  have he := stripG_elim (k := k') hG
  have hN : ∀ w ∈ isoList G, (incNbrList G w).toFinset = G.nbrFinset w := fun w hw => by
    rw [(mem_isoList.mp hw).2, nbrFinset_of_mem_isoList hw]; rfl
  have htw : ∀ i < (isoList G).length,
      (List.replicate (isoList G).length 0).getD i 0 < D0.k ∧
        G.nbrFinset ((isoList G).getD i 0) ⊆
          (D0.bag ((List.replicate (isoList G).length 0).getD i 0)).image
            fun x => (elPhi G.n (isoList G)).getD x 0 := fun i hi => by
    refine ⟨by simp [List.getD_eq_getElem?_getD, hi, hK], ?_⟩
    rw [nbrFinset_of_mem_isoList (getD_mem_of_lt hi)]
    exact Finset.empty_subset _
  have hSimp : ∀ w ∈ isoList G, G.IsIkSimplicial k w ∧ (G.nbrFinset w).card < k :=
    fun w hw => by
      rw [Graph.IsIkSimplicial, nbrFinset_of_mem_isoList hw]
      exact ⟨⟨isoList_lt hw, by simp⟩, by simp; wr_omega⟩
  have hTD : (liftTD G D0).IsTreeDecomposition G :=
    smallLiftTD_isTreeDecomposition hG.1 (isIndepSet_isoList G) (nodup_isoList G) he hN hD0t htw
  refine ⟨hTD, smallLiftTD_adhesion hSimp he hN hD0 fun i hi => (htw i hi).1, ?_⟩
  intro t₁ t₂ X₁ X₂ hX₁ hX₂ S hS hcard
  have hTr : (liftTD G D0).tree.IsTree := hTD.2.2.1
  -- a set in a new leaf has at most one vertex
  have hsmall : ∀ (t : Fin (liftTD G D0).k) (X : Finset ℕ), D0.k ≤ t.1 →
      X ⊆ (liftTD G D0).bag t → X.card ≤ 1 := fun t X ht hX => by
    have hi : t.1 - D0.k < (isoList G).length := by
      have := t.2; have := liftTD_k (G := G) (D0 := D0)
      wr_omega
    have htb : (liftTD G D0).bag t = {(isoList G).getD (t.1 - D0.k) 0} := liftTD_bag_new' ht hi
    rw [htb] at hX
    exact (Finset.card_le_card hX).trans (by simp)
  by_cases h₁ : D0.k ≤ t₁.1
  · -- `t₁` is a new leaf: the separator is empty
    have hS0 : S.card = 0 := by
      have := hsmall t₁ X₁ h₁ hX₁
      have := lt_of_lt_of_le hcard (min_le_of_right_le (min_le_left _ _))
      wr_omega
    by_cases h12 : t₁ = t₂
    · subst h12
      exfalso
      have hc1 : 0 < X₁.card := by
        have := lt_of_lt_of_le hcard (min_le_of_right_le (min_le_left _ _)); wr_omega
      have hc2 : 0 < X₂.card := by
        have := lt_of_lt_of_le hcard (min_le_of_right_le (min_le_right _ _)); wr_omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hc1
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hc2
      have hab : a = b := by
        have h1 := hX₁ ha
        have h2 := hX₂ hb
        have hi : t₁.1 - D0.k < (isoList G).length := by
          have := t₁.2; have := liftTD_k (G := G) (D0 := D0)
          wr_omega
        have htb : (liftTD G D0).bag t₁ = {(isoList G).getD (t₁.1 - D0.k) 0} :=
          liftTD_bag_new' h₁ hi
        rw [htb, Finset.mem_singleton] at h1 h2
        rw [h1, h2]
      subst hab
      obtain ⟨z, hz, hzS⟩ := hS.2 a ha a hb SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil
      rw [Finset.card_eq_zero] at hS0
      rw [hS0] at hzS
      exact Finset.notMem_empty z hzS
    · exact ⟨∅, (liftTD_pathAdh_new hD0t hTr h₁ h12).1, by simp⟩
  by_cases h₂ : D0.k ≤ t₂.1
  · -- `t₂` is a new leaf
    have hS0 : S.card = 0 := by
      have := hsmall t₂ X₂ h₂ hX₂
      have := lt_of_lt_of_le hcard (min_le_of_right_le (min_le_right _ _))
      wr_omega
    have h12 : t₂ ≠ t₁ := fun h => h₁ (h ▸ h₂)
    exact ⟨∅, (liftTD_pathAdh_new hD0t hTr h₂ h12).2, by simp⟩
  -- both nodes are old: use the leanness of `D₀`
  push Not at h₁ h₂
  have hKle : D0.k ≤ (liftTD G D0).k := by
    have := liftTD_k (G := G) (D0 := D0)
    wr_omega
  let g : D0.tree →g (liftTD G D0).tree :=
    ⟨Fin.castLE hKle, fun {i j} h => smallLiftTD_adj.mpr
      ⟨fun hij => h.ne (Fin.ext (by simpa using congrArg Fin.val hij)),
        Or.inl (h.2.imp fun e he => he)⟩⟩
  have hginj : Function.Injective g := fun i j h => Fin.ext (by
    simpa [g] using congrArg Fin.val h)
  obtain ⟨a, rfl⟩ : ∃ a : Fin D0.k, g a = t₁ := ⟨⟨t₁.1, h₁⟩, Fin.ext rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin D0.k, g b = t₂ := ⟨⟨t₂.1, h₂⟩, Fin.ext rfl⟩
  have hbagg : ∀ c : Fin D0.k, (liftTD G D0).bag (g c) = (D0.bag c).image (stripPhi G) :=
    fun c => smallLiftTD_bag_old c.2
  have hbn : ∀ (c : Fin D0.k), ∀ x ∈ D0.bag c, x < stripN G := fun c x hx =>
    hD0t.2.2.2.2.1 c x hx
  -- the sets and the separator, pulled back by `φ`
  wr_set Y₁ := (Finset.range (stripN G)).filter fun x => stripPhi G x ∈ X₁
  wr_set Y₂ := (Finset.range (stripN G)).filter fun x => stripPhi G x ∈ X₂
  wr_set S' := (Finset.range (stripN G)).filter fun x => stripPhi G x ∈ S
  have hY : ∀ (c : Fin D0.k) (X : Finset ℕ), X ⊆ (liftTD G D0).bag (g c) →
      ((Finset.range (stripN G)).filter fun x => stripPhi G x ∈ X) ⊆ D0.bag c ∧
        X.card ≤ ((Finset.range (stripN G)).filter fun x => stripPhi G x ∈ X).card := by
    intro c X hX
    rw [hbagg] at hX
    constructor
    · intro x hx
      obtain ⟨hxr, hxX⟩ := Finset.mem_filter.mp hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hX hxX)
      rw [stripPhi_inj (hbn c y hy) (Finset.mem_range.mp hxr) hyx] at hy
      exact hy
    · have hsub : X ⊆ ((Finset.range (stripN G)).filter fun x => stripPhi G x ∈ X).image
          (stripPhi G) := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hX hv)
        exact Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbn c y hy), hv⟩)
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨hY₁, hc₁⟩ := hY a X₁ hX₁
  obtain ⟨hY₂, hc₂⟩ := hY b X₂ hX₂
  have hcS : S'.card ≤ S.card :=
    card_le_of_stripPhi (fun x hx => Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      fun x hx => (Finset.mem_filter.mp hx).2
  have hG0v := stripG_isValid (k := k') hG
  have hsep' : (stripG G k').IsSeparator Y₁ Y₂ S' := by
    refine Graph.isSeparator_iff_walk.mpr ⟨fun x hx => ?_, fun u hu v hv p => ?_⟩
    · rw [stripG_n]; exact Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
    · let f : (stripG G k').adj →g G.adj :=
        ⟨stripPhi G, fun {x y} h => ((stripG_adj hG).mp h).2.2.2⟩
      obtain ⟨z, hz, hzS⟩ := (Graph.isSeparator_iff_walk.mp hS).2 _
        (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2 (p.map f)
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hvn : v < (stripG G k').n := by
        rw [stripG_n]; exact Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      exact ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := walk_support_lt hG0v p hvn y hy; rwa [stripG_n] at this), hzS⟩⟩
  have hcard' : S'.card < min k (min Y₁.card Y₂.card) := by
    have h1 := lt_of_lt_of_le hcard (min_le_left _ _)
    have h2 := lt_of_lt_of_le hcard (min_le_of_right_le (min_le_left _ _))
    have h3 := lt_of_lt_of_le hcard (min_le_of_right_le (min_le_right _ _))
    have hc₁' : X₁.card ≤ Y₁.card := hc₁
    have hc₂' : X₂.card ≤ Y₂.card := hc₂
    simp only [lt_min_iff]
    wr_omega
  obtain ⟨A0, ⟨p, hp, u, v, huv, rfl⟩, hA0⟩ := hD0.2.2 a b Y₁ Y₂ hY₁ hY₂ S' hsep' hcard'
  refine ⟨(liftTD G D0).bag (g u) ∩ (liftTD G D0).bag (g v),
    ⟨p.map g, hp.map hginj, g u, g v, ?_, rfl⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_map]
    exact List.mem_map.mpr ⟨s(u, v), huv, rfl⟩
  · rw [hbagg, hbagg]
    have hsub : (D0.bag u).image (stripPhi G) ∩ (D0.bag v).image (stripPhi G) ⊆
        (D0.bag u ∩ D0.bag v).image (stripPhi G) := by
      intro z hz
      obtain ⟨hzu, hzv⟩ := Finset.mem_inter.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzu
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hzv
      rw [stripPhi_inj (hbn v y hy) (hbn u x hx) hyx] at hy
      exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hx, hy⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hA0.trans hcS))

end Lift

end MinorDecomp
