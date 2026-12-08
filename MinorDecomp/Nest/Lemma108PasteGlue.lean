module

public import MinorDecomp.Nest.Lemma108PasteAns
public import MinorDecomp.Nest.DiskSplitHyp
public import MinorDecomp.Surface.CylEncode
import MinorDecomp.Wram.FastArithHook

/-!
# The glue of the paste of Lemma 10.8, as a surface rendition

The entry `pasteEntry` of the program of Lemma 10.8 pastes the answers of the two children into
the two holes of the disk `D` of the split (as in the proof of Lemma 10.2). It
does so with the paste into a cell of Lemma 10.1, twice. For this it reads the disk as a surface
rendition `l108GlueRend`: the map of `D`, with a cell on the outer face (its terminals and vertices
are the society vertices, it has no edges), a cell on each hole (its terminals are the society
vertices of the child, its vertices and edges are those of the child in `G`), and the cells of `D`.

* `SocietyEmbed.IsListedBy`: two lists give the embedding of a child on its vertices and edges.
  `SocietyEmbed.ofLists` is the embedding read from the lists.
* `l108GlueRend`, `l108GlueRep`: the glue rendition, and the format of the glue: the deleted
  vertices, the words of the glue rendition and the four lists, as parts (`encParts`).
* `l108GlueRend_isRenditionOn`: the glue rendition is a surface rendition of `G - Z`, where `Z` is
  the set of deleted vertices.
* `l108_child_bordered`: the answer of a child, moved into `G` by the lists, is a bordered
  rendition of the hole, after the deletion of the image of the deleted vertices of the child.
-/

namespace MinorDecomp

@[expose] public section

/-! ## Embeddings given by lists -/

/-- The lists `vl` and `el` give the embedding `emb` on the vertices and the edges of the child. -/
def SocietyEmbed.IsListedBy {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) (vl el : List ℕ) : Prop :=
  vl.length = S_c.graph.n ∧ el.length = S_c.graph.m ∧
    (∀ u < S_c.graph.n, vl.getD u 0 = emb.vEmb u) ∧ ∀ i < S_c.graph.m, el.getD i 0 = emb.eEmb i

/-- The embedding read from the lists `vl` and `el` that give `emb`. -/
def SocietyEmbed.ofLists {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) {vl el : List ℕ} (h : emb.IsListedBy vl el)
    (hS : S_c.IsValid) : SocietyEmbed S_c G V E Ω where
  vEmb u := vl.getD u 0
  eEmb i := el.getD i 0
  hv_inj a ha b hb hab := emb.hv_inj ha hb (by
    simp only at hab; rw [← h.2.2.1 a ha, ← h.2.2.1 b hb]; exact hab)
  hv_img v := by
    rw [emb.hv_img]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, (h.2.2.1 u hu).trans e⟩,
      fun ⟨u, hu, e⟩ => ⟨u, hu, (h.2.2.1 u hu).symm.trans e⟩⟩
  hv_lt u hu := (h.2.2.1 u hu) ▸ emb.hv_lt u hu
  he_inj a ha b hb hab := emb.he_inj ha hb (by
    simp only at hab; rw [← h.2.2.2 a ha, ← h.2.2.2 b hb]; exact hab)
  he_img j := by
    rw [emb.he_img]
    exact ⟨fun ⟨u, hu, e⟩ => ⟨u, hu, (h.2.2.2 u hu).trans e⟩,
      fun ⟨u, hu, e⟩ => ⟨u, hu, (h.2.2.2 u hu).symm.trans e⟩⟩
  he_lt i hi := (h.2.2.2 i hi) ▸ emb.he_lt i hi
  he_ends i hi := by
    have he : (⟨el.getD i 0, (h.2.2.2 i hi) ▸ emb.he_lt i hi⟩ : Fin G.m) =
        ⟨emb.eEmb i, emb.he_lt i hi⟩ := Fin.ext (h.2.2.2 i hi)
    have hends : (S_c.graph.edge ⟨i, hi⟩).1 < S_c.graph.n ∧
        (S_c.graph.edge ⟨i, hi⟩).2 < S_c.graph.n := hS.1 _ (List.getElem_mem hi)
    rw [he, emb.he_ends i hi, h.2.2.1 _ hends.1, h.2.2.1 _ hends.2]
  hsites := by
    rw [← emb.hsites]
    exact List.map_congr_left fun u hu => h.2.2.1 u (hS.2.2 u hu)

theorem SocietyEmbed.mem_vl_iff {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {emb : SocietyEmbed S_c G V E Ω} {vl el : List ℕ} (h : emb.IsListedBy vl el) (v : ℕ) :
    v ∈ vl ↔ v ∈ V := by
  rw [emb.hv_img, List.mem_iff_getElem]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [h.1] at hu
    exact ⟨u, hu, by rw [← h.2.2.1 u hu, List.getD_eq_getElem _ _ (h.1 ▸ hu)]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, h.1 ▸ hu, by rw [← h.2.2.1 u hu, List.getD_eq_getElem _ _ (h.1 ▸ hu)]⟩

theorem SocietyEmbed.mem_el_iff {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    {emb : SocietyEmbed S_c G V E Ω} {vl el : List ℕ} (h : emb.IsListedBy vl el) (j : ℕ) :
    j ∈ el ↔ j ∈ E := by
  rw [emb.he_img, List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [h.2.1] at hi
    exact ⟨i, hi, by rw [← h.2.2.2 i hi, List.getD_eq_getElem _ _ (h.2.1 ▸ hi)]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, h.2.1 ▸ hi, by rw [← h.2.2.2 i hi, List.getD_eq_getElem _ _ (h.2.1 ▸ hi)]⟩

/-- An edge of the child in `G` has its ends among the vertices of the child in `G`. -/
theorem SocietyEmbed.edge_ends_mem {S_c : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (emb : SocietyEmbed S_c G V E Ω) (hS : S_c.IsValid) {j : ℕ} (hj : j ∈ E) :
    ∃ h : j < G.m, (G.edge ⟨j, h⟩).1 ∈ V ∧ (G.edge ⟨j, h⟩).2 ∈ V := by
  obtain ⟨i, hi, rfl⟩ := (emb.he_img j).mp hj
  refine ⟨emb.he_lt i hi, ?_, ?_⟩
  · rw [emb.he_ends i hi]
    exact (emb.hv_img _).mpr ⟨_, (hS.1 _ (List.getElem_mem hi)).1, rfl⟩
  · rw [emb.he_ends i hi]
    exact (emb.hv_img _).mpr ⟨_, (hS.1 _ (List.getElem_mem hi)).2, rfl⟩

/-! ## The glue rendition and the format of the glue -/

/-- The cell on a face `f` with terminals and vertices `Ω`, and no edges. -/
def l108OuterCell (Ω : List ℕ) (f : ℕ) : Cell := ⟨Ω, Ω, [], f⟩

/-- **The glue rendition**: the map of the disk `D`, with the cells on the outer face, on hole 2
and on hole 1, then the cells of `D`. The cell on hole `i` has the society vertices `Ωᵢ` of child
`i` as terminals, and the lists `vlᵢ` and `elᵢ` as vertices and edges. -/
def l108GlueRend {G : Graph} {V E : Set ℕ} {Ω : List ℕ} {V₁ E₁ : Set ℕ} {Ω₁ : List ℕ}
    {V₂ E₂ : Set ℕ} {Ω₂ : List ℕ} (D : TwoHoleDisk G V E Ω V₁ E₁ Ω₁ V₂ E₂ Ω₂)
    (vl₁ el₁ vl₂ el₂ : List ℕ) : SurfaceRendition :=
  ⟨D.map, l108OuterCell Ω D.outer.1 :: ⟨Ω₂, vl₂, el₂, D.hole₂.1⟩ :: ⟨Ω₁, vl₁, el₁, D.hole₁.1⟩ ::
    D.cells⟩

/-- **The format of the glue** of the program of Lemma 10.8 (the `GlueRep` of `DiskSplitContract`).
The society `S` is valid, and the glue is written as six parts: a list `Zl` of the deleted
vertices, the words of the glue rendition, and the lists that give the two embeddings. -/
def l108GlueRep : ∀ (S S₁ S₂ : Society) (Z_del : Finset ℕ) {V₁ E₁ V₂ E₂ : Set ℕ}
    {Ω₁ Ω₂ : List ℕ},
    SocietyEmbed S₁ S.graph V₁ E₁ Ω₁ → SocietyEmbed S₂ S.graph V₂ E₂ Ω₂ →
    TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Z_del}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂ → List ℕ → Prop :=
  fun S _ _ Z_del _ _ _ _ _ _ emb₁ emb₂ D glueEnc =>
    S.IsValid ∧ ∃ Zl vl₁ el₁ vl₂ el₂ : List ℕ, Zl.Nodup ∧ Zl.toFinset = Z_del ∧
      emb₁.IsListedBy vl₁ el₁ ∧ emb₂.IsListedBy vl₂ el₂ ∧
      glueEnc = encParts [Zl, (l108GlueRend D vl₁ el₁ vl₂ el₂).words, vl₁, el₁, vl₂, el₂]

/-! ## Helpers on lists of cells -/

/-- A symmetric relation that holds for all pairs at two positions of a list that comes from
`List.Pairwise`. -/
theorem l108_pairwise_get {α : Type*} {r : α → α → Prop} (hsymm : ∀ a b, r a b → r b a)
    {l : List α} (h : l.Pairwise r) (i j : Fin l.length) (hij : i ≠ j) : r l[i] l[j] := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h' | h'
  · exact List.pairwise_iff_getElem.mp h _ _ _ _ h'
  · exact hsymm _ _ (List.pairwise_iff_getElem.mp h _ _ _ _ h')

theorem l108_pairwise_of_get {α : Type*} {r : α → α → Prop} {l : List α}
    (h : ∀ i j : Fin l.length, i ≠ j → r l[i] l[j]) : l.Pairwise r :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    h ⟨i, hi⟩ ⟨j, hj⟩ (fun e => by simp only [Fin.mk.injEq] at e; wr_omega)

/-- The edge `j` is in exactly one cell of `l`. -/
def l108UniqueIn (l : List Cell) (j : ℕ) : Prop :=
  ∃ i : Fin l.length, j ∈ l[i].edges ∧ ∀ i' : Fin l.length, j ∈ l[i'].edges → i' = i

theorem l108UniqueIn_cons_not {a : Cell} {l : List Cell} {j : ℕ} (ha : j ∉ a.edges)
    (h : l108UniqueIn l j) : l108UniqueIn (a :: l) j := by
  obtain ⟨i, hi, hu⟩ := h
  refine ⟨i.succ, by simpa using hi, fun i' hi' => ?_⟩
  cases i' using Fin.cases with
  | zero => exact absurd (by simpa using hi') ha
  | succ i' => rw [hu i' (by simpa using hi')]

theorem l108UniqueIn_cons_mem {a : Cell} {l : List Cell} {j : ℕ} (ha : j ∈ a.edges)
    (h : ∀ x ∈ l, j ∉ x.edges) : l108UniqueIn (a :: l) j := by
  refine ⟨⟨0, by simp⟩, by simpa using ha, fun i' hi' => ?_⟩
  cases i' using Fin.cases with
  | zero => rfl
  | succ i' => exact absurd (by simpa using hi') (h _ (List.getElem_mem i'.2))

theorem l108UniqueIn_of_cons {a : Cell} {l : List Cell} {j : ℕ} (ha : j ∉ a.edges)
    (h : l108UniqueIn (a :: l) j) : l108UniqueIn l j := by
  obtain ⟨i, hi, hu⟩ := h
  cases i using Fin.cases with
  | zero => exact absurd (by simpa using hi) ha
  | succ i =>
    exact ⟨i, by simpa using hi, fun i' hi' =>
      Fin.succ_injective _ (hu i'.succ (by simpa using hi'))⟩

/-- The labels of the vertices of a face are nodes. -/
theorem NodeMap.isNode_of_appearsAround {M : NodeMap} {x₀ : Fin M.F} {ω : List ℕ}
    (h : M.AppearsAround x₀ ω) {v : ℕ} (hv : v ∈ ω) : M.IsNode v := by
  obtain ⟨x, _, pos, _, _, hlab⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨_, hlab ⟨i, hi⟩⟩

/-! ## The glue rendition is a surface rendition of `G - Z` -/

section Glue

variable {S S₁ S₂ : Society} {Z_del : Finset ℕ} {V₁ E₁ V₂ E₂ : Set ℕ} {Ω₁ Ω₂ : List ℕ}

set_option maxHeartbeats 1000000 in
/-- **The glue rendition is a surface rendition of `G - Z`**, where `G` is the graph of `S` and
`Z` the set of deleted vertices. Each condition comes from a field of `TwoHoleDisk`. -/
theorem l108GlueRend_isRenditionOn (hS : S.IsValid) (hS₁ : S₁.IsValid) (hS₂ : S₂.IsValid)
    {emb₁ : SocietyEmbed S₁ S.graph V₁ E₁ Ω₁} {emb₂ : SocietyEmbed S₂ S.graph V₂ E₂ Ω₂}
    (D : TwoHoleDisk S.graph
      {v | v < S.graph.n ∧ v ∉ Z_del}
      {j | j < S.graph.m ∧ ∃ h : j < S.graph.m,
        (S.graph.edge ⟨j, h⟩).1 ∉ Z_del ∧ (S.graph.edge ⟨j, h⟩).2 ∉ Z_del}
      S.sites V₁ E₁ Ω₁ V₂ E₂ Ω₂)
    {vl₁ el₁ vl₂ el₂ : List ℕ} (h₁ : emb₁.IsListedBy vl₁ el₁) (h₂ : emb₂.IsListedBy vl₂ el₂) :
    (l108GlueRend D vl₁ el₁ vl₂ el₂).IsRenditionOn S.graph
      (Finset.range S.graph.n \ Z_del) := by
  classical
  have hV : ∀ v, v ∈ Finset.range S.graph.n \ Z_del ↔ v < S.graph.n ∧ v ∉ Z_del := by
    intro v; simp
  have hsite_node : ∀ v ∈ S.sites, D.map.IsNode v :=
    fun v hv => NodeMap.isNode_of_appearsAround D.houter hv
  have hΩ1_node : ∀ v ∈ Ω₁, D.map.IsNode v :=
    fun v hv => NodeMap.isNode_of_appearsAround D.hhole₁ hv
  have hΩ2_node : ∀ v ∈ Ω₂, D.map.IsNode v :=
    fun v hv => NodeMap.isNode_of_appearsAround D.hhole₂ hv
  have hnodeV : ∀ v, D.map.IsNode v → v < S.graph.n ∧ v ∉ Z_del := fun v hv => D.hnodes v hv
  have hv1 := SocietyEmbed.mem_vl_iff h₁
  have hv2 := SocietyEmbed.mem_vl_iff h₂
  have he1 := SocietyEmbed.mem_el_iff h₁
  have he2 := SocietyEmbed.mem_el_iff h₂
  have hV1V : ∀ v ∈ V₁, v < S.graph.n ∧ v ∉ Z_del := fun v hv => D.hV1_sub hv
  have hV2V : ∀ v ∈ V₂, v < S.graph.n ∧ v ∉ Z_del := fun v hv => D.hV2_sub hv
  refine ⟨D.hvalid, fun v hv => (hV v).mpr (hnodeV v hv), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the cells
    intro c hc
    simp only [l108GlueRend, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact ⟨hS.2.1, fun v hv => hv, fun v hv => (hV v).mpr (hnodeV v (hsite_node v hv)),
        D.outer.2, D.houter⟩
    · exact ⟨D.hΩ₂_nd, fun v hv => (hv2 v).mpr (D.hΩ2_sub v hv),
        fun v hv => (hV v).mpr (hV2V v ((hv2 v).mp hv)), D.hole₂.2, D.hhole₂⟩
    · exact ⟨D.hΩ₁_nd, fun v hv => (hv1 v).mpr (D.hΩ1_sub v hv),
        fun v hv => (hV v).mpr (hV1V v ((hv1 v).mp hv)), D.hole₁.2, D.hhole₁⟩
    · obtain ⟨hnd, hpv, hvV, hap⟩ := D.hcells c hc
      exact ⟨hnd, hpv, fun v hv => (hV v).mpr (hvV v hv), hap⟩
  · -- distinct faces
    refine l108_pairwise_get (r := fun (c c' : Cell) => ∀ (h : c.face < D.map.F)
      (h' : c'.face < D.map.F), ¬ D.map.SameFace ⟨c.face, h⟩ ⟨c'.face, h'⟩)
      (fun a b hab h h' hs => hab h' h (Map.sameFace_symm hs)) ?_
    simp only [l108GlueRend, l108OuterCell, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun _ _ => D.houter_ne_h2, fun _ _ => D.houter_ne_h1,
      fun c hc h h' hs => D.hcell_ne_outer c hc h' (Map.sameFace_symm hs)⟩,
      ⟨fun _ _ hs => D.hh1_ne_h2 (Map.sameFace_symm hs),
      fun c hc h h' hs => D.hcell_ne_h2 c hc h' (Map.sameFace_symm hs)⟩,
      fun c hc h h' hs => D.hcell_ne_h1 c hc h' (Map.sameFace_symm hs),
      l108_pairwise_of_get fun i j hij h h' => D.hcell_disj i j hij h h'⟩
  · -- the edges of each cell
    intro c hc j hj
    simp only [l108GlueRend, l108OuterCell, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · simp at hj
    · obtain ⟨h, h1, h2⟩ := emb₂.edge_ends_mem hS₂ ((he2 j).mp hj)
      exact ⟨h, (hv2 _).mpr h1, (hv2 _).mpr h2⟩
    · obtain ⟨h, h1, h2⟩ := emb₁.edge_ends_mem hS₁ ((he1 j).mp hj)
      exact ⟨h, (hv1 _).mpr h1, (hv1 _).mpr h2⟩
    · obtain ⟨h, -, -, -, h1, h2⟩ := D.hcell_edges c hc j hj
      exact ⟨h, h1, h2⟩
  · -- each edge of `G - Z` is in exactly one cell
    intro j hj1 hj2
    rw [hV] at hj1 hj2
    show l108UniqueIn (l108GlueRend D vl₁ el₁ vl₂ el₂).cells j.1
    simp only [l108GlueRend]
    refine l108UniqueIn_cons_not (by simp [l108OuterCell]) ?_
    by_cases hj2E : j.1 ∈ E₂
    · refine l108UniqueIn_cons_mem ((he2 _).mpr hj2E) ?_
      simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨fun h => Set.disjoint_left.mp D.hE12_disj ((he1 _).mp h) hj2E, fun c hc h => ?_⟩
      obtain ⟨_, _, _, h2, _⟩ := D.hcell_edges c hc j.1 h
      exact h2 hj2E
    refine l108UniqueIn_cons_not (fun h => hj2E ((he2 _).mp h)) ?_
    by_cases hj1E : j.1 ∈ E₁
    · refine l108UniqueIn_cons_mem ((he1 _).mpr hj1E) fun c hc h => ?_
      obtain ⟨_, _, h1, _⟩ := D.hcell_edges c hc j.1 h
      exact h1 hj1E
    refine l108UniqueIn_cons_not (fun h => hj1E ((he1 _).mp h)) ?_
    exact D.hedge_cov j.1 ⟨j.2, j.2, hj1.2, hj2.2⟩ hj1E hj2E
  · -- each vertex is a node or in a cell
    intro v hv
    rw [hV] at hv
    rcases D.hvert_cov v hv with h | ⟨c, hc, hvc⟩ | h | h
    · exact Or.inl h
    · exact Or.inr ⟨c, by simp [l108GlueRend, hc], hvc⟩
    · exact Or.inr ⟨⟨Ω₁, vl₁, el₁, D.hole₁.1⟩, by simp [l108GlueRend], (hv1 v).mpr h⟩
    · exact Or.inr ⟨⟨Ω₂, vl₂, el₂, D.hole₂.1⟩, by simp [l108GlueRend], (hv2 v).mpr h⟩
  · -- a node in a cell is a terminal
    intro c hc v hv hn
    simp only [l108GlueRend, l108OuterCell, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · exact hv
    · exact D.hnode_V2 v ((hv2 v).mp hv) hn
    · exact D.hnode_V1 v ((hv1 v).mp hv) hn
    · exact D.hcell_node_port c hc v hv hn
  · -- a vertex in two cells is a node
    refine l108_pairwise_get (r := fun (c c' : Cell) => ∀ v ∈ c.verts, v ∈ c'.verts → D.map.IsNode v)
      (fun a b hab v hb ha => hab v ha hb) ?_
    simp only [l108GlueRend, l108OuterCell, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun v hv _ => hsite_node v hv, fun v hv _ => hsite_node v hv,
      fun c _ v hv _ => hsite_node v hv⟩,
      ⟨fun v hv hv' => absurd ((hv1 v).mp hv')
        (Set.disjoint_right.mp D.hV12_disj ((hv2 v).mp hv)),
      fun c hc v hv hv' => hΩ2_node v (D.hcell_V2 c hc v hv' ((hv2 v).mp hv))⟩,
      fun c hc v hv hv' => hΩ1_node v (D.hcell_V1 c hc v hv' ((hv1 v).mp hv)),
      l108_pairwise_of_get fun i j hij v hi hj => D.hcell_shared i j hij v hi hj⟩

end Glue

end

end MinorDecomp
