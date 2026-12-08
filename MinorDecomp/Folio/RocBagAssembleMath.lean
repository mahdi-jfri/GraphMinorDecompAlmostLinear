module

public import MinorDecomp.Folio.RocTableOps
public import MinorDecomp.Folio.RocBagLoop
public import MinorDecomp.Folio.RowsOrClique
import MinorDecomp.Wram.FastArithHook

/-!
# Bag assembly mathematics for the rows-or-clique step of Lemma 14.1 (`RocBagAssembleMath`)

This file defines the concrete graph `rocAssembledGraph` constructed at each bag `u` during the
postorder pass of **the rows-or-clique step of Lemma 14.1** (Section 14) of M. Hajiaghayi
and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of November 27,
2026), and proves its structural properties:

1. **Concrete assembly (`rocAssembledGraph`):**
   Given bag vertices `B` (nodup), owned original edges `ownedE`, child terminal lists `chSeps`
   (`⊆ B`), and child bounded graphs `chGraphs` (`|sc_i| ≤ H_i.n ≤ eMax`):
   - Context vertices `B` occupy `0, …, B.length - 1`.
   - Each child `i` places its terminal vertices `0, …, |sc_i| - 1` at `B.idxOf (sc_i[v])` and its
     private vertices `|sc_i|, …, H_i.n - 1` contiguously at `[base_i, base_i + (H_i.n - |sc_i|))`,
     where `base_i` is computed by `rocChBases B.length chSeps chGraphs`.
   - Context edges are `ownedE` remapped via `B.idxOf`; child edges are `H_i.edges` remapped via
     `rocChVertMap`.
2. **Gluing interface (`rocAssembledGraph_assembly`, `rocAssembledGraph_bagAssemblyView`):**
   Constructs `Assembly J (Context.ofGraph (rocBagCtxGraph G B ownedE) _) ports P_rep` and packages
   `J` + saved table `tbl` into `BagAssemblyView G d' eMax`.
3. **Component size, folio transfer, `m`-linkedness, and `RocBagPeelCond`:**
   - `rocAssembledGraph_comp_card_le`: every connected component of `J - B` lies inside a single
     child's private vertices, hence has size at most `eMax`.
   - `rocAssembledGraph_folio_eq`: by `lemma_14_2_folio`, substituting bounded child graphs `H_i`
     preserving detail-`d'` folios preserves `folio J S_ren d'`.
   - `rocAssembledGraph_linked`: by `lemma_14_2_terminal` and
     `hasDisjointPaths_of_terminalFolio_eq`, substituting child graphs preserves `m`-linkedness of
     `addCliqueGraph J S_ren` on `B`.
   - `rocAssembledGraph_peelCond`: combines these into `RocBagPeelCond h m eMax J B_ren S_ren`.
-/

@[expose] public section

namespace MinorDecomp

/-! ## Section 1: Concrete bag assembly (`rocChBases`, `rocAssembledGraph`) -/

/-- Private vertex count `H.n - sc.length` of child `i`. -/
def rocChPriv (chSeps : List (List ℕ)) (chGraphs : List Graph) (i : ℕ) : ℕ :=
  (chGraphs.getD i ⟨0, []⟩).n - (chSeps.getD i []).length

/-- Base offset in `J` of child `i`'s private vertices: `bLen + ∑_{j < i} (H_j.n - |sc_j|)`. -/
def rocChBaseAt (bLen : ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph) (i : ℕ) : ℕ :=
  bLen + ((List.range i).map (rocChPriv chSeps chGraphs)).sum

/-- List of private-vertex base offsets for all children `0, …, chGraphs.length - 1`. -/
def rocChBases (bLen : ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph) : List ℕ :=
  (List.range chGraphs.length).map (rocChBaseAt bLen chSeps chGraphs)

theorem rocChBases_length (bLen : ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph) :
    (rocChBases bLen chSeps chGraphs).length = chGraphs.length := by
  simp [rocChBases]

theorem rocChBases_getD (bLen : ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph)
    {i : ℕ} (hi : i < chGraphs.length) :
    (rocChBases bLen chSeps chGraphs).getD i 0 = rocChBaseAt bLen chSeps chGraphs i := by
  unfold rocChBases
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem rocChBaseAt_zero (bLen : ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph) :
    rocChBaseAt bLen chSeps chGraphs 0 = bLen := by
  simp [rocChBaseAt]

theorem rocChBaseAt_succ (bLen : ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph) (i : ℕ) :
    rocChBaseAt bLen chSeps chGraphs (i + 1) =
      rocChBaseAt bLen chSeps chGraphs i + rocChPriv chSeps chGraphs i := by
  unfold rocChBaseAt
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  wr_omega

theorem rocChBaseAt_mono (bLen : ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph)
    {i j : ℕ} (hij : i ≤ j) :
    rocChBaseAt bLen chSeps chGraphs i ≤ rocChBaseAt bLen chSeps chGraphs j := by
  induction j with
  | zero =>
    have h0 : i = 0 := by wr_omega
    rw [h0]
  | succ k ih =>
    by_cases h : i ≤ k
    · exact le_trans (ih h) (by rw [rocChBaseAt_succ]; wr_omega)
    · have hk1 : i = k + 1 := by wr_omega
      rw [hk1]

/-- Vertex embedding of child graph `H_i` into the assembled bag graph `J`:
terminals `v < sc.length` map to `B.idxOf (sc[v])`, private vertices `v ≥ sc.length` map to
`base + (v - sc.length)`. -/
def rocChVertMap (B sc : List ℕ) (base v : ℕ) : ℕ :=
  if v < sc.length then B.idxOf (sc.getD v 0) else base + (v - sc.length)

/-- Remapped owned context edges of bag `u` (indexed in `0..B.length - 1`). -/
def rocBagCtxEdges (G : Graph) (B ownedE : List ℕ) : List (ℕ × ℕ) :=
  ownedE.map fun eid =>
    let e := G.edges.getD eid (0, 0)
    (B.idxOf e.1, B.idxOf e.2)

/-- Context graph on `0..B.length - 1` carrying the owned original edges of bag `u`. -/
def rocBagCtxGraph (G : Graph) (B ownedE : List ℕ) : Graph where
  n := B.length
  edges := rocBagCtxEdges G B ownedE

theorem rocBagCtxGraph_isValid {G : Graph} {B ownedE : List ℕ}
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B) :
    (rocBagCtxGraph G B ownedE).IsValid := by
  intro e he
  simp only [rocBagCtxGraph, rocBagCtxEdges, List.mem_map] at he
  obtain ⟨eid, heid, rfl⟩ := he
  exact ⟨List.idxOf_lt_length_of_mem (hOE eid heid).2.1,
    List.idxOf_lt_length_of_mem (hOE eid heid).2.2⟩

/-- Remapped edges of child `i` inside `J`. -/
def rocChOneEdges (B : List ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph)
    (bLen i : ℕ) : List (ℕ × ℕ) :=
  let sc := chSeps.getD i []
  let H := chGraphs.getD i ⟨0, []⟩
  let base := rocChBaseAt bLen chSeps chGraphs i
  H.edges.map fun e => (rocChVertMap B sc base e.1, rocChVertMap B sc base e.2)

/-- All remapped child edges of bag `u`. -/
def rocChRemapEdges (B : List ℕ) (chSeps : List (List ℕ)) (chGraphs : List Graph) :
    List (ℕ × ℕ) :=
  (List.range chGraphs.length).flatMap (rocChOneEdges B chSeps chGraphs B.length)

/-- Assembled bag graph `J_u` built from bag vertices `B`, owned edges `ownedE`, and bounded child
graphs `chGraphs` glued along `chSeps` (the rows-or-clique step of Lemma 14.1). -/
def rocAssembledGraph (G : Graph) (B ownedE : List ℕ)
    (chSeps : List (List ℕ)) (chGraphs : List Graph) : Graph where
  n := rocChBaseAt B.length chSeps chGraphs chGraphs.length
  edges := rocBagCtxEdges G B ownedE ++ rocChRemapEdges B chSeps chGraphs

theorem rocAssembledGraph_n_ge (G : Graph) (B ownedE : List ℕ)
    (chSeps : List (List ℕ)) (chGraphs : List Graph) :
    B.length ≤ (rocAssembledGraph G B ownedE chSeps chGraphs).n := by
  simp [rocAssembledGraph, rocChBaseAt]

theorem rocChVertMap_lt {B : List ℕ} {chSeps : List (List ℕ)} {chGraphs : List Graph}
    (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    (hchLen : chGraphs.length = chSeps.length)
    {i : ℕ} (hi : i < chGraphs.length)
    {v : ℕ} (hv : v < (chGraphs.getD i ⟨0, []⟩).n) :
    rocChVertMap B (chSeps.getD i []) (rocChBaseAt B.length chSeps chGraphs i) v <
      rocChBaseAt B.length chSeps chGraphs chGraphs.length := by
  unfold rocChVertMap
  split_ifs with hlt
  · have hsc_mem : chSeps.getD i [] ∈ chSeps := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem (by wr_omega)
    have hv_mem : (chSeps.getD i []).getD v 0 ∈ B := by
      apply (hchSeps _ hsc_mem).2
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    have hidx : B.idxOf ((chSeps.getD i []).getD v 0) < B.length := List.idxOf_lt_length_of_mem hv_mem
    have hle : B.length ≤ rocChBaseAt B.length chSeps chGraphs chGraphs.length := by
      unfold rocChBaseAt; wr_omega
    wr_omega
  · have hsucc : rocChBaseAt B.length chSeps chGraphs (i + 1) ≤
        rocChBaseAt B.length chSeps chGraphs chGraphs.length :=
      rocChBaseAt_mono B.length chSeps chGraphs (by wr_omega)
    rw [rocChBaseAt_succ] at hsucc
    unfold rocChPriv at hsucc
    wr_omega

theorem rocAssembledGraph_isValid {G : Graph} {B ownedE : List ℕ}
    {chSeps : List (List ℕ)} {chGraphs : List Graph}
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B)
    (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    (hchLen : chGraphs.length = chSeps.length)
    (hchVal : ∀ i (hi : i < chGraphs.length), (chGraphs[i]'hi).IsValid) :
    (rocAssembledGraph G B ownedE chSeps chGraphs).IsValid := by
  intro e he
  simp only [rocAssembledGraph, List.mem_append] at he
  rcases he with hctx | hch
  · have h1 := rocBagCtxGraph_isValid hOE e hctx
    have hle : B.length ≤ rocChBaseAt B.length chSeps chGraphs chGraphs.length := by
      unfold rocChBaseAt; wr_omega
    exact ⟨lt_of_lt_of_le h1.1 hle, lt_of_lt_of_le h1.2 hle⟩
  · simp only [rocChRemapEdges, rocChOneEdges, List.mem_flatMap, List.mem_range, List.mem_map] at hch
    obtain ⟨i, hi, e', he', rfl⟩ := hch
    have hH_eq : chGraphs.getD i ⟨0, []⟩ = chGraphs[i]'hi := List.getD_eq_getElem _ _ hi
    have hlt := hchVal i hi e' (hH_eq ▸ he')
    exact ⟨rocChVertMap_lt hchSeps hchLen hi (hH_eq.symm ▸ hlt.1),
      rocChVertMap_lt hchSeps hchLen hi (hH_eq.symm ▸ hlt.2)⟩

theorem rocAssembledGraph_size_le (G : Graph) (B ownedE : List ℕ)
    (chSeps : List (List ℕ)) (chGraphs : List Graph) :
    (rocAssembledGraph G B ownedE chSeps chGraphs).size ≤
      B.length + ownedE.length +
        ((List.range chGraphs.length).map fun i => (chGraphs.getD i ⟨0, []⟩).size).sum := by
  unfold Graph.size rocAssembledGraph Graph.m rocBagCtxEdges rocChRemapEdges rocChOneEdges rocChBaseAt
  simp only [List.length_append, List.length_map, List.length_flatMap]
  have h1 : ((List.range chGraphs.length).map (rocChPriv chSeps chGraphs)).sum +
      ((List.range chGraphs.length).map fun i => (chGraphs.getD i ⟨0, []⟩).edges.length).sum ≤
      ((List.range chGraphs.length).map fun i => (chGraphs.getD i ⟨0, []⟩).n +
        (chGraphs.getD i ⟨0, []⟩).edges.length).sum := by
    have hadd : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map f).sum + (l.map g).sum = (l.map fun i => f i + g i).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons]; wr_omega
    rw [hadd]
    exact List.sum_le_sum fun i _ => by unfold rocChPriv; wr_omega
  wr_omega

/-! ## Section 2: `Assembly` structure and `BagAssemblyView` -/

/-- Terminal set of child `i` inside `0..B.length - 1`: `(chSeps[i]).map B.idxOf`. -/
def rocChPorts (B : List ℕ) (chSeps : List (List ℕ)) (i : Fin chSeps.length) : Finset ℕ :=
  ((chSeps[i.1]'i.2).map fun v => B.idxOf v).toFinset

/-- Replaced piece `P_rep i` built from child bounded graph `chGraphs[i]` with terminal map
`p ↦ (chSeps[i]).idxOf (B.getD p 0)`. -/
def rocChPiece (B : List ℕ) (_hB_nd : B.Nodup)
    (chSeps : List (List ℕ)) (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    (chGraphs : List Graph) (hchLen : chGraphs.length = chSeps.length)
    (hchGraphs : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsValid ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n)
    (i : Fin chSeps.length) : Piece (rocChPorts B chSeps i) where
  graph := chGraphs[i.1]'(by wr_omega)
  portVert := fun p => (chSeps[i.1]'i.2).idxOf (B.getD p 0)
  valid := (hchGraphs i.1 (by wr_omega)).1
  portVert_lt := fun p hp => by
    simp only [rocChPorts, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    have hvB : v ∈ B := (hchSeps _ (List.getElem_mem i.2)).2 v hv
    rw [getD_idxOf_of_mem hvB]
    have hlt := List.idxOf_lt_length_of_mem hv
    have hge := (hchGraphs i.1 (by wr_omega)).2
    rw [List.getD_eq_getElem _ _ i.2] at hge
    wr_omega
  portVert_inj := by
    intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_coe, rocChPorts, List.mem_toFinset, List.mem_map] at hp₁ hp₂
    obtain ⟨v₁, hv₁, rfl⟩ := hp₁
    obtain ⟨v₂, hv₂, rfl⟩ := hp₂
    have hv1B := (hchSeps _ (List.getElem_mem i.2)).2 v₁ hv₁
    have hv2B := (hchSeps _ (List.getElem_mem i.2)).2 v₂ hv₂
    dsimp only at hEq
    rw [getD_idxOf_of_mem hv1B, getD_idxOf_of_mem hv2B] at hEq
    have hv12 := injOn_idxOf_toFinset (hchSeps _ (List.getElem_mem i.2)).1
      (List.mem_toFinset.mpr hv₁) (List.mem_toFinset.mpr hv₂) hEq
    rw [hv12]

/-- Explicit `Assembly` proving that `rocAssembledGraph G B ownedE chSeps chGraphs` is the gluing
of the child pieces `rocChPiece` to the bag context `rocBagCtxGraph G B ownedE`. -/
def rocAssembledGraph_assembly {G : Graph} {B ownedE : List ℕ} (hB_nd : B.Nodup)
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B)
    {chSeps : List (List ℕ)} (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    {chGraphs : List Graph} (hchLen : chGraphs.length = chSeps.length)
    (hchGraphs : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsValid ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n) :
    Assembly (rocAssembledGraph G B ownedE chSeps chGraphs)
      (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE))
      (rocChPorts B chSeps)
      (rocChPiece B hB_nd chSeps hchSeps chGraphs hchLen hchGraphs) where
  ports_subset := fun i p hp => by
    simp only [rocChPorts, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem ((hchSeps _ (List.getElem_mem i.2)).2 v hv))
  ctx_lt := fun v hv =>
    lt_of_lt_of_le (Finset.mem_range.mp hv) (rocAssembledGraph_n_ge G B ownedE chSeps chGraphs)
  emb := fun i v =>
    rocChVertMap B (chSeps[i.1]'i.2) (rocChBaseAt B.length chSeps chGraphs i.1) v
  emb_lt := fun i v hv => by
    have h := rocChVertMap_lt hchSeps hchLen (i := i.1) (by wr_omega)
      (by rwa [List.getD_eq_getElem _ _ (by wr_omega)])
    rwa [List.getD_eq_getElem _ _ i.2] at h
  emb_inj := fun i u hu v hv hEq => by
    have hbase_ge : B.length ≤ rocChBaseAt B.length chSeps chGraphs i.1 := by
      unfold rocChBaseAt; wr_omega
    dsimp only [rocChVertMap] at hEq
    split_ifs at hEq with hu_lt hv_lt hv_lt
    · have hu_mem : (chSeps[i.1]'i.2).getD u 0 ∈ B :=
        (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ hu_lt]; exact List.getElem_mem hu_lt)
      have hv_mem : (chSeps[i.1]'i.2).getD v 0 ∈ B :=
        (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ hv_lt]; exact List.getElem_mem hv_lt)
      have hget_eq := injOn_idxOf_toFinset hB_nd (List.mem_toFinset.mpr hu_mem) (List.mem_toFinset.mpr hv_mem) hEq
      exact injOn_getD_of_nodup (hchSeps _ (List.getElem_mem i.2)).1
        (Finset.mem_range.mpr hu_lt) (Finset.mem_range.mpr hv_lt) hget_eq
    · have hu_mem : (chSeps[i.1]'i.2).getD u 0 ∈ B :=
        (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ hu_lt]; exact List.getElem_mem hu_lt)
      have hidx_lt := List.idxOf_lt_length_of_mem hu_mem
      wr_omega
    · have hv_mem : (chSeps[i.1]'i.2).getD v 0 ∈ B :=
        (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ hv_lt]; exact List.getElem_mem hv_lt)
      have hidx_lt := List.idxOf_lt_length_of_mem hv_mem
      wr_omega
    · wr_omega
  emb_port := fun i p hp => by
    simp only [rocChPorts, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    have hvB := (hchSeps _ (List.getElem_mem i.2)).2 v hv
    dsimp only [rocChPiece, rocChVertMap]
    rw [getD_idxOf_of_mem hvB]
    have hlt := List.idxOf_lt_length_of_mem hv
    simp only [hlt, ↓reduceIte, getD_idxOf_of_mem hv]
  emb_mem_ctx := fun i v hv => by
    have hbase_ge : B.length ≤ rocChBaseAt B.length chSeps chGraphs i.1 := by
      unfold rocChBaseAt; wr_omega
    simp only [Context.ofGraph, rocBagCtxGraph, Finset.mem_range, rocChVertMap, rocChPiece]
    constructor
    · intro hltB
      split_ifs at hltB with hlt
      · refine ⟨B.idxOf ((chSeps[i.1]'i.2).getD v 0), ?_, ?_⟩
        · simp only [rocChPorts, List.mem_toFinset, List.mem_map]
          exact ⟨(chSeps[i.1]'i.2).getD v 0,
            by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt, rfl⟩
        · have hvB : (chSeps[i.1]'i.2).getD v 0 ∈ B :=
            (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt)
          rw [getD_idxOf_of_mem hvB]
          exact idxOf_getD_of_nodup (hchSeps _ (List.getElem_mem i.2)).1 hlt
      · wr_omega
    · rintro ⟨p, hp, rfl⟩
      simp only [rocChPorts, List.mem_toFinset, List.mem_map] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      have hxB := (hchSeps _ (List.getElem_mem i.2)).2 x hx
      rw [getD_idxOf_of_mem hxB]
      have hlt := List.idxOf_lt_length_of_mem hx
      simp only [hlt, ↓reduceIte, getD_idxOf_of_mem hx]
      exact List.idxOf_lt_length_of_mem hxB
  private_disjoint := fun i j hij u hu v hv hEq => by
    have hbi_ge : B.length ≤ rocChBaseAt B.length chSeps chGraphs i.1 := by unfold rocChBaseAt; wr_omega
    have hbj_ge : B.length ≤ rocChBaseAt B.length chSeps chGraphs j.1 := by unfold rocChBaseAt; wr_omega
    simp only [Context.ofGraph, rocBagCtxGraph, Finset.mem_range]
    dsimp only [rocChVertMap] at hEq ⊢
    by_cases hu_lt : u < (chSeps[i.1]'i.2).length
    · simp only [hu_lt, ↓reduceIte]
      exact List.idxOf_lt_length_of_mem ((hchSeps _ (List.getElem_mem i.2)).2 _
        (by rw [List.getD_eq_getElem _ _ hu_lt]; exact List.getElem_mem hu_lt))
    · by_cases hv_lt : v < (chSeps[j.1]'j.2).length
      · simp only [hu_lt, hv_lt, ↓reduceIte] at hEq
        have hvB : (chSeps[j.1]'j.2).getD v 0 ∈ B :=
          (hchSeps _ (List.getElem_mem j.2)).2 _ (by rw [List.getD_eq_getElem _ _ hv_lt]; exact List.getElem_mem hv_lt)
        have hlt := List.idxOf_lt_length_of_mem hvB
        wr_omega
      · simp only [hu_lt, hv_lt, ↓reduceIte] at hEq
        exfalso
        have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
        have hu_lt' : u < (chGraphs.getD i.1 ⟨0, []⟩).n := by
          rwa [List.getD_eq_getElem _ _ (by wr_omega)]
        have hv_lt' : v < (chGraphs.getD j.1 ⟨0, []⟩).n := by
          rwa [List.getD_eq_getElem _ _ (by wr_omega)]
        have hsci : (chSeps.getD i.1 []).length = (chSeps[i.1]'i.2).length := by
          rw [List.getD_eq_getElem _ _ i.2]
        have hscj : (chSeps.getD j.1 []).length = (chSeps[j.1]'j.2).length := by
          rw [List.getD_eq_getElem _ _ j.2]
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hm := rocChBaseAt_mono B.length chSeps chGraphs (show i.1 + 1 ≤ j.1 by wr_omega)
          rw [rocChBaseAt_succ, rocChPriv, hsci] at hm; wr_omega
        · have hm := rocChBaseAt_mono B.length chSeps chGraphs (show j.1 + 1 ≤ i.1 by wr_omega)
          rw [rocChBaseAt_succ, rocChPriv, hscj] at hm; wr_omega
  vert_cover := fun w hw => by
    simp only [Context.ofGraph, rocBagCtxGraph, Finset.mem_range]
    by_cases hwB : w < B.length
    · exact Or.inl hwB
    · right
      -- Find unique child `i` with `base_i ≤ w < base_{i+1}` by induction on `k ≤ chGraphs.length`!
      have hfind : ∀ k ≤ chGraphs.length,
          w < rocChBaseAt B.length chSeps chGraphs k →
          ∃ i : Fin chSeps.length, i.1 < k ∧
            rocChBaseAt B.length chSeps chGraphs i.1 ≤ w ∧
            w < rocChBaseAt B.length chSeps chGraphs (i.1 + 1) := by
        intro k
        induction k with
        | zero => intro _ hlt; rw [rocChBaseAt_zero] at hlt; wr_omega
        | succ k ih =>
          intro hk hlt
          by_cases hlt' : w < rocChBaseAt B.length chSeps chGraphs k
          · obtain ⟨i, hi, h1, h2⟩ := ih (by wr_omega) hlt'
            exact ⟨i, by wr_omega, h1, h2⟩
          · exact ⟨⟨k, by wr_omega⟩, Nat.lt_succ_self k, by dsimp; wr_omega, hlt⟩
      obtain ⟨i, _, hlo, hhi⟩ := hfind chGraphs.length le_rfl hw
      rw [rocChBaseAt_succ, rocChPriv, List.getD_eq_getElem _ _ (by wr_omega),
        List.getD_eq_getElem _ _ i.2] at hhi
      let v := (chSeps[i.1]'i.2).length + (w - rocChBaseAt B.length chSeps chGraphs i.1)
      have hv_lt : v < (chGraphs[i.1]'(by wr_omega)).n := by wr_omega
      refine ⟨i, v, hv_lt, ?_⟩
      dsimp only [rocChVertMap, v]
      have hnot : ¬ ((chSeps[i.1]'i.2).length + (w - rocChBaseAt B.length chSeps chGraphs i.1) <
          (chSeps[i.1]'i.2).length) := by wr_omega
      simp only [hnot, ↓reduceIte]; wr_omega
  adj_iff := fun u v => by
    simp only [Context.ofGraph, Graph.adj, rocAssembledGraph, rocBagCtxGraph, List.mem_append]
    constructor
    · rintro ⟨hne, e, hctx | hch, hj⟩
      · exact Or.inl ⟨hne, e, hctx, hj⟩
      · right
        simp only [rocChRemapEdges, rocChOneEdges, List.mem_flatMap, List.mem_range, List.mem_map] at hch
        obtain ⟨i, hi, e', he', rfl⟩ := hch
        have hi' : i < chSeps.length := by wr_omega
        have hH : chGraphs.getD i ⟨0, []⟩ = chGraphs[i]'hi := List.getD_eq_getElem _ _ hi
        have hS : chSeps.getD i [] = chSeps[i]'hi' := List.getD_eq_getElem _ _ hi'
        have he'_in : e' ∈ (chGraphs[i]'hi).edges := hH ▸ he'
        have hlt := (hchGraphs i hi).1 e' he'_in
        rw [hS] at hj
        rcases hj with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · have hne' : e'.1 ≠ e'.2 := fun h => hne (by rw [← hu, ← hv, h])
          exact ⟨⟨i, hi'⟩, e'.1, hlt.1, e'.2, hlt.2, ⟨hne', e', he'_in, Or.inl ⟨rfl, rfl⟩⟩, hu, hv⟩
        · have hne' : e'.2 ≠ e'.1 := fun h => hne (by rw [← hu, ← hv, h])
          exact ⟨⟨i, hi'⟩, e'.2, hlt.2, e'.1, hlt.1, ⟨hne', e', he'_in, Or.inr ⟨rfl, rfl⟩⟩, hu, hv⟩
    · rintro (⟨hne, e, he, hj⟩ | ⟨i, a, ha, b, hb, ⟨hne', e', he', hj'⟩, rfl, rfl⟩)
      · exact ⟨hne, e, Or.inl he, hj⟩
      · have hi : i.1 < chGraphs.length := by wr_omega
        have hH : chGraphs.getD i.1 ⟨0, []⟩ = chGraphs[i.1]'hi := List.getD_eq_getElem _ _ hi
        have hS : chSeps.getD i.1 [] = chSeps[i.1]'i.2 := List.getD_eq_getElem _ _ i.2
        have hne : rocChVertMap B (chSeps[i.1]'i.2) (rocChBaseAt B.length chSeps chGraphs i.1) a ≠
            rocChVertMap B (chSeps[i.1]'i.2) (rocChBaseAt B.length chSeps chGraphs i.1) b := by
          intro hEq
          have hbase_ge : B.length ≤ rocChBaseAt B.length chSeps chGraphs i.1 := by unfold rocChBaseAt; wr_omega
          dsimp only [rocChVertMap] at hEq
          split_ifs at hEq with ha_lt hb_lt hb_lt
          · have haB : (chSeps[i.1]'i.2).getD a 0 ∈ B :=
              (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ ha_lt]; exact List.getElem_mem ha_lt)
            have hbB : (chSeps[i.1]'i.2).getD b 0 ∈ B :=
              (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ hb_lt]; exact List.getElem_mem hb_lt)
            have h1 := injOn_idxOf_toFinset hB_nd (List.mem_toFinset.mpr haB) (List.mem_toFinset.mpr hbB) hEq
            exact hne' (injOn_getD_of_nodup (hchSeps _ (List.getElem_mem i.2)).1
              (Finset.mem_range.mpr ha_lt) (Finset.mem_range.mpr hb_lt) h1)
          · have haB : (chSeps[i.1]'i.2).getD a 0 ∈ B :=
              (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ ha_lt]; exact List.getElem_mem ha_lt)
            have := List.idxOf_lt_length_of_mem haB; wr_omega
          · have hbB : (chSeps[i.1]'i.2).getD b 0 ∈ B :=
              (hchSeps _ (List.getElem_mem i.2)).2 _ (by rw [List.getD_eq_getElem _ _ hb_lt]; exact List.getElem_mem hb_lt)
            have := List.idxOf_lt_length_of_mem hbB; wr_omega
          · wr_omega
        refine ⟨hne, (rocChVertMap B (chSeps[i.1]'i.2) (rocChBaseAt B.length chSeps chGraphs i.1) e'.1,
          rocChVertMap B (chSeps[i.1]'i.2) (rocChBaseAt B.length chSeps chGraphs i.1) e'.2), Or.inr ?_, ?_⟩
        · simp only [rocChRemapEdges, rocChOneEdges, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨i.1, hi, e', hH.symm ▸ he', by rw [hS]⟩
        · rcases hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩

/-- Package `rocAssembledGraph` together with a saved folio table `tbl` into `BagAssemblyView`. -/
def rocAssembledGraph_bagAssemblyView {G : Graph} {d' eMax : ℕ}
    {B ownedE S : List ℕ} (hB_nd : B.Nodup) (hB_lt : ∀ v ∈ B, v < G.n)
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B)
    (hS_nd : S.Nodup) (hS_sub : ∀ v ∈ S, v ∈ B)
    {chSeps : List (List ℕ)} (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    {chGraphs : List Graph} (hchLen : chGraphs.length = chSeps.length)
    (hchGraphs : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsSimple ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n ∧
      (chGraphs[i]'hi).n ≤ eMax)
    {tbl : List (ConcreteRow × RowWitness)}
    (hS_ren_nd : (S.map fun v => B.idxOf v).Nodup)
    (htbl : IsFolioTable (rocAssembledGraph G B ownedE chSeps chGraphs)
      (S.map fun v => B.idxOf v) hS_ren_nd d' tbl) :
    BagAssemblyView G d' eMax where
  B := B
  hB_nd := hB_nd
  hB_lt := hB_lt
  ownedE := ownedE
  hOE_lt := hOE
  S := S
  hS_nd := hS_nd
  hS_sub := hS_sub
  chSeps := chSeps
  hchSeps := hchSeps
  chGraphs := chGraphs
  hchLen := hchLen
  hchGraphs := hchGraphs
  chBases := rocChBases B.length chSeps chGraphs
  hchBasesLen := by rw [rocChBases_length, hchLen]
  J := rocAssembledGraph G B ownedE chSeps chGraphs
  hJ_val := rocAssembledGraph_isValid hOE hchSeps hchLen (fun i hi => (hchGraphs i hi).1.1)
  hJ_n := rocAssembledGraph_n_ge G B ownedE chSeps chGraphs
  hJ_ctx_edge := fun eid heid => by
    by_cases heq : (G.edges.getD eid (0, 0)).1 = (G.edges.getD eid (0, 0)).2
    · exact Or.inr heq
    · left
      have hne : B.idxOf (G.edges.getD eid (0, 0)).1 ≠ B.idxOf (G.edges.getD eid (0, 0)).2 :=
        fun h => heq (injOn_idxOf_toFinset hB_nd
          (List.mem_toFinset.mpr (hOE eid heid).2.1) (List.mem_toFinset.mpr (hOE eid heid).2.2) h)
      refine ⟨hne, (B.idxOf (G.edges.getD eid (0, 0)).1, B.idxOf (G.edges.getD eid (0, 0)).2),
        List.mem_append_left _ ?_, Or.inl ⟨rfl, rfl⟩⟩
      exact List.mem_map.mpr ⟨eid, heid, rfl⟩
  hJ_ch_emb := fun i hi => by
    have hbase_eq : (rocChBases B.length chSeps chGraphs).getD i 0 =
        rocChBaseAt B.length chSeps chGraphs i := rocChBases_getD B.length chSeps chGraphs hi
    have hbase_ge : B.length ≤ rocChBaseAt B.length chSeps chGraphs i := by unfold rocChBaseAt; wr_omega
    have hbase_ub : rocChBaseAt B.length chSeps chGraphs i +
        ((chGraphs[i]'hi).n - (chSeps.getD i []).length) ≤
        (rocAssembledGraph G B ownedE chSeps chGraphs).n := by
      have hm := rocChBaseAt_mono B.length chSeps chGraphs (show i + 1 ≤ chGraphs.length by wr_omega)
      rw [rocChBaseAt_succ, rocChPriv, List.getD_eq_getElem _ _ hi] at hm
      exact hm
    refine ⟨hbase_eq.symm ▸ hbase_ge, hbase_eq.symm ▸ hbase_ub, ?_⟩
    intro a b hab
    let hA := rocAssembledGraph_assembly hB_nd hOE hchSeps hchLen
      (fun j hj => ⟨(hchGraphs j hj).1.1, (hchGraphs j hj).2.1⟩)
    have hlt := (hchGraphs i hi).1.1
    have hab_lt : a < (chGraphs[i]'hi).n ∧ b < (chGraphs[i]'hi).n := by
      obtain ⟨_, e, he, hj⟩ := hab
      have he_lt := hlt e he
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact he_lt
      · exact ⟨he_lt.2, he_lt.1⟩
    have hadj := hA.adj_of_piece ⟨i, by wr_omega⟩ hab_lt.1 hab_lt.2 hab
    have hS_eq : chSeps.getD i [] = chSeps[i]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
    dsimp only [hA, rocAssembledGraph_assembly, rocChVertMap] at hadj
    change (rocAssembledGraph G B ownedE chSeps chGraphs).adj.Adj
      (if a < (chSeps.getD i []).length then B.idxOf ((chSeps.getD i []).getD a 0)
        else (rocChBases B.length chSeps chGraphs).getD i 0 + (a - (chSeps.getD i []).length))
      (if b < (chSeps.getD i []).length then B.idxOf ((chSeps.getD i []).getD b 0)
        else (rocChBases B.length chSeps chGraphs).getD i 0 + (b - (chSeps.getD i []).length))
    rw [hbase_eq, hS_eq]
    exact hadj
  hchBases := fun i hi => by
    rw [rocChBases_getD B.length chSeps chGraphs hi]; rfl
  hJ_n_eq := rfl
  hJ_edges := by
    change rocBagCtxEdges G B ownedE ++ rocChRemapEdges B chSeps chGraphs = _
    congr 1
    unfold rocChRemapEdges rocChOneEdges
    refine List.flatMap_congr fun i hi => ?_
    have hi_lt : i < chGraphs.length := List.mem_range.mp hi
    rw [rocChBases_getD B.length chSeps chGraphs hi_lt]
    rfl
  tbl := tbl
  hS_ren_nd := hS_ren_nd
  htbl := htbl

/-! ## Section 3: Component-size bound, folio transfer, `m`-linkedness, and `RocBagPeelCond` -/

/-- Every connected component of `J - B_ren` lies inside a single child's private vertices, hence
has cardinality at most `eMax` (the rows-or-clique step of Lemma 14.1). -/
theorem rocAssembledGraph_comp_card_le {G : Graph} {B ownedE : List ℕ} (hB_nd : B.Nodup)
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B)
    {chSeps : List (List ℕ)} (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    {chGraphs : List Graph} (hchLen : chGraphs.length = chSeps.length) {eMax : ℕ}
    (hchGraphs : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsValid ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n ∧
      (chGraphs[i]'hi).n ≤ eMax)
    (C : Finset ℕ)
    (hC_sub : C ⊆ Finset.range (rocAssembledGraph G B ownedE chSeps chGraphs).n \ Finset.range B.length)
    (hC_conn : (rocAssembledGraph G B ownedE chSeps chGraphs).IsConnectedSet (C : Set ℕ)) :
    C.card ≤ eMax := by
  let J := rocAssembledGraph G B ownedE chSeps chGraphs
  have hA := rocAssembledGraph_assembly hB_nd hOE hchSeps hchLen
    (fun i hi => ⟨(hchGraphs i hi).1, (hchGraphs i hi).2.1⟩)
  obtain ⟨⟨v₀, hv₀⟩⟩ := hC_conn.nonempty
  have hv₀_mem := Finset.mem_sdiff.mp (hC_sub hv₀)
  have hv₀_notctx : v₀ ∉ (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE)).verts :=
    hv₀_mem.2
  rcases hA.vert_cover v₀ (Finset.mem_range.mp hv₀_mem.1) with hctx | ⟨i₀, x₀, hx₀, hEq₀⟩
  · exact absurd hctx hv₀_notctx
  · -- Every `w ∈ C` is reachable from `v₀` inside `C` (missing `B`), so every vertex on the walk
    -- stays inside piece `i₀`!
    have hC_in_i0 : ∀ w ∈ C, ∃ x < (rocChPiece B hB_nd chSeps hchSeps chGraphs hchLen
        (fun i hi => ⟨(hchGraphs i hi).1, (hchGraphs i hi).2.1⟩) i₀).graph.n,
        hA.emb i₀ x = w := by
      intro w hw
      obtain ⟨walk⟩ := hC_conn.preconnected ⟨v₀, hv₀⟩ ⟨w, hw⟩
      suffices h : ∀ {a b : (C : Set ℕ)} (_ : (J.adj.induce (C : Set ℕ)).Walk a b),
          (∃ x < (chGraphs[i₀.1]'(by wr_omega)).n, hA.emb i₀ x = a.1) →
          ∃ x < (chGraphs[i₀.1]'(by wr_omega)).n, hA.emb i₀ x = b.1 from
        h walk ⟨x₀, hx₀, hEq₀⟩
      intro a b p
      induction p with
      | nil => exact id
      | @cons a₁ a₂ a₃ hadj _ ih =>
        rintro ⟨x₁, hx₁, hEq₁⟩
        apply ih
        have ha₁_notctx : a₁.1 ∉ (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE)).verts :=
          (Finset.mem_sdiff.mp (hC_sub a₁.2)).2
        have hstep : J.adj.Adj a₁.1 a₂.1 := hadj
        rcases (hA.adj_iff a₁.1 a₂.1).mp hstep with hctx | ⟨j, y₁, hy₁, y₂, hy₂, _, h1, h2⟩
        · exact absurd ((Context.ofGraph _ _).adj_verts a₁.1 a₂.1 hctx).1 ha₁_notctx
        · have hj_eq : j = i₀ := by
            by_contra hne
            exact ha₁_notctx (h1 ▸ hA.private_disjoint j i₀ hne y₁ hy₁ x₁ hx₁ (h1.trans hEq₁.symm))
          subst hj_eq
          exact ⟨y₂, hy₂, h2⟩
    have hsub_img : C ⊆ (Finset.range (chGraphs[i₀.1]'(by wr_omega)).n).image (hA.emb i₀) := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := hC_in_i0 w hw
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx)
    calc C.card ≤ ((Finset.range (chGraphs[i₀.1]'(by wr_omega)).n).image (hA.emb i₀)).card :=
          Finset.card_le_card hsub_img
      _ ≤ (Finset.range (chGraphs[i₀.1]'(by wr_omega)).n).card := Finset.card_image_le
      _ = (chGraphs[i₀.1]'(by wr_omega)).n := Finset.card_range _
      _ ≤ eMax := (hchGraphs i₀.1 (by wr_omega)).2.2

/-- Folio equality between `rocAssembledGraph` and any true assembly `A_true` sharing the same
bag context `rocBagCtxGraph G B ownedE` and matching detail-`d'` child piece folios
(the rows-or-clique step of Lemma 14.1). -/
theorem rocAssembledGraph_folio_eq {G G_true : Graph} {B ownedE S : List ℕ} (hB_nd : B.Nodup)
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B)
    (hS_sub : ∀ v ∈ S, v ∈ B)
    {chSeps : List (List ℕ)} (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    {chGraphs : List Graph} (hchLen : chGraphs.length = chSeps.length)
    (hchGraphs : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsValid ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n)
    {P_true : ∀ i : Fin chSeps.length, Piece (rocChPorts B chSeps i)}
    (A_true : Assembly G_true
      (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE))
      (rocChPorts B chSeps) P_true)
    {d' : ℕ}
    (hch_fol : ∀ i : Fin chSeps.length,
      (rocChPiece B hB_nd chSeps hchSeps chGraphs hchLen hchGraphs i).folio d' =
        (P_true i).folio d') :
    folio (rocAssembledGraph G B ownedE chSeps chGraphs) (S.map fun v => B.idxOf v).toFinset d' =
      folio G_true (S.map fun v => B.idxOf v).toFinset d' := by
  have hS_ren_sub : (S.map fun v => B.idxOf v).toFinset ⊆
      (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE)).verts := by
    intro p hp
    simp only [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (hS_sub v hv))
  exact lemma_14_2_folio
    (rocAssembledGraph_assembly hB_nd hOE hchSeps hchLen hchGraphs) A_true hS_ren_sub hch_fol

/-- Lifting an `Assembly G C ports P` to `addCliqueGraph G S_ren` over the clique-augmented
context `addCliqueGraph C S_ren` (for `m`-linkedness transfer in the rows-or-clique step of Lemma
14.1). -/
private def assemblyAddClique {G C : Graph} (hC : C.IsValid)
    {ι : Type} {ports : ι → Finset ℕ} {P : ∀ i : ι, Piece (ports i)}
    (A : Assembly G (Context.ofGraph C hC) ports P)
    {S_ren : Finset ℕ} (hS : S_ren ⊆ Finset.range C.n) :
    Assembly (addCliqueGraph G S_ren)
      (Context.ofGraph (addCliqueGraph C S_ren) (addCliqueGraph_isValid hC S_ren))
      ports P where
  ports_subset := A.ports_subset
  ctx_lt := A.ctx_lt
  emb := A.emb
  emb_lt := A.emb_lt
  emb_inj := A.emb_inj
  emb_port := A.emb_port
  emb_mem_ctx := A.emb_mem_ctx
  private_disjoint := A.private_disjoint
  vert_cover := A.vert_cover
  adj_iff := fun u v => by
    rw [addCliqueGraph_adj_iff, A.adj_iff]
    change _ ↔ (addCliqueGraph C S_ren).adj.Adj u v ∨ _
    rw [addCliqueGraph_adj_iff]
    constructor
    · rintro ((h1 | hP) | ⟨hne, huS, hvS, _, _⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr hP
      · exact Or.inl (Or.inr ⟨hne, huS, hvS, Finset.mem_range.mp (hS huS), Finset.mem_range.mp (hS hvS)⟩)
    · rintro ((h1 | ⟨hne, huS, hvS, huC, hvC⟩) | hP)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr ⟨hne, huS, hvS, A.ctx_lt u (Finset.mem_range.mpr huC),
          A.ctx_lt v (Finset.mem_range.mpr hvC)⟩
      · exact Or.inl (Or.inr hP)

/-- `m`-linkedness transfer across child replacement (the rows-or-clique step of Lemma 14.1):
if `addCliqueGraph G_true S_ren` is `m`-linked on `Finset.range B.length`, and every child bounded
graph `H_i` has the same detail-`d'` folio as `P_true i`, then `addCliqueGraph J S_ren` is
`m`-linked on `Finset.range B.length`. -/
theorem rocAssembledGraph_linked {G G_true : Graph} (hG_true : G_true.IsValid)
    {B ownedE S : List ℕ} (hB_nd : B.Nodup)
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B)
    (hS_sub : ∀ v ∈ S, v ∈ B)
    {chSeps : List (List ℕ)} (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    {chGraphs : List Graph} (hchLen : chGraphs.length = chSeps.length)
    (hchGraphs : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsValid ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n)
    {P_true : ∀ i : Fin chSeps.length, Piece (rocChPorts B chSeps i)}
    (A_true : Assembly G_true
      (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE))
      (rocChPorts B chSeps) P_true)
    {d' m : ℕ}
    (hch_fol : ∀ i : Fin chSeps.length,
      (rocChPiece B hB_nd chSeps hchSeps chGraphs hchLen hchGraphs i).folio d' =
        (P_true i).folio d')
    (hlinked : ∀ Z₁ Z₂ : Finset ℕ, Z₁ ⊆ Finset.range B.length → Z₂ ⊆ Finset.range B.length →
      Z₁.card = m → Z₂.card = m →
      (addCliqueGraph G_true (S.map fun v => B.idxOf v).toFinset).HasDisjointPaths Z₁ Z₂ m) :
    ∀ Z₁ Z₂ : Finset ℕ, Z₁ ⊆ Finset.range B.length → Z₂ ⊆ Finset.range B.length →
      Z₁.card = m → Z₂.card = m →
      (addCliqueGraph (rocAssembledGraph G B ownedE chSeps chGraphs)
        (S.map fun v => B.idxOf v).toFinset).HasDisjointPaths Z₁ Z₂ m := by
  intro Z₁ Z₂ hZ₁ hZ₂ hZ₁c hZ₂c
  wr_set S_ren := (S.map fun v => B.idxOf v).toFinset
  have hS_sub_B : S_ren ⊆ Finset.range (rocBagCtxGraph G B ownedE).n := by
    intro p hp
    simp only [S_ren, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (hS_sub v hv))
  have hA_rep := rocAssembledGraph_assembly hB_nd hOE hchSeps hchLen hchGraphs
  have hterm_piece : ∀ i : Fin chSeps.length,
      (P_true i).terminalFolio =
      (rocChPiece B hB_nd chSeps hchSeps chGraphs hchLen hchGraphs i).terminalFolio := by
    intro i
    have h1 := (hch_fol i).symm
    unfold Piece.folio at h1
    rw [folioVia_eq_iff] at h1
    unfold Piece.terminalFolio
    rw [terminalFolioVia_eq_iff]
    intro R hR
    exact h1 R (by rw [hR.2]; exact Nat.zero_le d')
  have hterm_eq :
      terminalFolio (addCliqueGraph G_true S_ren) (Z₁ ∪ Z₂) =
      terminalFolio (addCliqueGraph (rocAssembledGraph G B ownedE chSeps chGraphs) S_ren) (Z₁ ∪ Z₂) :=
    lemma_14_2_terminal
      (assemblyAddClique (rocBagCtxGraph_isValid hOE) A_true hS_sub_B)
      (assemblyAddClique (rocBagCtxGraph_isValid hOE) hA_rep hS_sub_B)
      (Finset.union_subset hZ₁ hZ₂) hterm_piece
  exact hasDisjointPaths_of_terminalFolio_eq
    (addCliqueGraph_isValid hG_true S_ren)
    (fun v hv => Finset.mem_range.mpr (A_true.ctx_lt v (hZ₁ hv)))
    hterm_eq (hlinked Z₁ Z₂ hZ₁ hZ₂ hZ₁c hZ₂c)

/-- Full `RocBagPeelCond` certificate for `rocAssembledGraph`, directly feeding
`rocProcessBag_of_contracts` (`MinorDecomp/Folio/RocBagLoop.lean`). -/
theorem rocAssembledGraph_peelCond {G G_true : Graph} (hG_true : G_true.IsValid)
    {h m d' eMax : ℕ} (hh2 : 2 ≤ h) (hrm : rowsOrCliqueR h + (m - 1) / 2 < m)
    {B ownedE S : List ℕ} (hB_nd : B.Nodup)
    (hOE : ∀ eid ∈ ownedE, eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B)
    (hS_sub : ∀ v ∈ S, v ∈ B) (hSm : S.length < m)
    {chSeps : List (List ℕ)} (hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B)
    {chGraphs : List Graph} (hchLen : chGraphs.length = chSeps.length)
    (hchGraphs : ∀ i (hi : i < chGraphs.length),
      (chGraphs[i]'hi).IsValid ∧ (chSeps.getD i []).length ≤ (chGraphs[i]'hi).n ∧
      (chGraphs[i]'hi).n ≤ eMax)
    {P_true : ∀ i : Fin chSeps.length, Piece (rocChPorts B chSeps i)}
    (A_true : Assembly G_true
      (Context.ofGraph (rocBagCtxGraph G B ownedE) (rocBagCtxGraph_isValid hOE))
      (rocChPorts B chSeps) P_true)
    (hch_fol : ∀ i : Fin chSeps.length,
      (rocChPiece B hB_nd chSeps hchSeps chGraphs hchLen
        (fun j hj => ⟨(hchGraphs j hj).1, (hchGraphs j hj).2.1⟩) i).folio d' =
        (P_true i).folio d')
    (hlinked : ∀ Z₁ Z₂ : Finset ℕ, Z₁ ⊆ Finset.range B.length → Z₂ ⊆ Finset.range B.length →
      Z₁.card = m → Z₂.card = m →
      (addCliqueGraph G_true (S.map fun v => B.idxOf v).toFinset).HasDisjointPaths Z₁ Z₂ m) :
    RocBagPeelCond h m eMax (rocAssembledGraph G B ownedE chSeps chGraphs)
      (Finset.range B.length) (S.map fun v => B.idxOf v).toFinset := by
  refine ⟨hh2, ?_, ?_, ?_, hrm, ?_, ?_⟩
  · intro v hv
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hv)
      (rocAssembledGraph_n_ge G B ownedE chSeps chGraphs))
  · intro p hp
    simp only [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    exact Finset.mem_range.mpr (List.idxOf_lt_length_of_mem (hS_sub v hv))
  · calc (S.map fun v => B.idxOf v).toFinset.card
        ≤ (S.map fun v => B.idxOf v).length := List.toFinset_card_le _
      _ = S.length := List.length_map _
      _ < m := hSm
  · exact rocAssembledGraph_comp_card_le hB_nd hOE hchSeps hchLen hchGraphs
  · exact rocAssembledGraph_linked hG_true hB_nd hOE hS_sub hchSeps hchLen
      (fun j hj => ⟨(hchGraphs j hj).1, (hchGraphs j hj).2.1⟩) A_true hch_fol hlinked

end MinorDecomp
