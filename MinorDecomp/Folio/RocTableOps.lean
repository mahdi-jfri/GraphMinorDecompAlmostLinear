module

public import MinorDecomp.Folio.RowsOrCliqueDefs
public import MinorDecomp.Folio.Preserver
public import MinorDecomp.Folio.Exchange
public import WordRAM.Std.Adjacency
import MinorDecomp.Wram.FastArithHook

/-!
# Table operations interface for the rows-or-clique step of Lemma 14.1 (`TableOpsContract`)

This file defines the minimal Word-RAM contract `TableOpsContract` for the two table operations
from Section 14 of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear
Time* (version of November 27, 2026), used by the postorder pass and top-down root trace of the
rows-or-clique step of Lemma 14.1:

1. **Bounded realizing graph of a table (`tableToGraphSpec`):**
   Given `a = |S|`, detail `d'`, the encoded concrete row table `encodeConcreteRows rows` of `(G, S)`
   at detail `d'`, and the `a × a` named-adjacency matrix `namedAdjMatrix G S`, returns a simple
   graph `H` with `a ≤ H.n ≤ eBound (a, d')` matching both the named adjacencies and the detail-`d'`
   folio of `(G, S)`. Non-vacuously witnessed for every valid `(G, S, d')` by `[KPS, Lemma 6.13]`
   (`kps_lemma_6_13`, `MinorDecomp/Folio/Preserver.lean`).
2. **One-bag exchange restriction (`liftBagStepSpec`, Lemma 14.2):**
   Given bag `u`'s assembled graph `J_u` (from bag vertices `B_u`, owned original edges `ownedE_u`,
   and child bounded graphs `H_c`), bag `u`'s saved model-mode table `tbl_u`, and a single requested
   row `(R_u, brIds, jnIds)` on `S_u`, reads `tbl_u` once in linear time and emits:
   - context vertex records `ctxV` (`(gBr, origV)` with `origV ∈ B_u`),
   - context branch-tree edge records `ctxE` (`(gBr, origE)` with `origE ∈ ownedE_u`),
   - context joining edge records `ctxJ` (`(gJn, origE)` with `origE ∈ ownedE_u`),
   - at most one child request `(cIdx, R_c, brIds_c, jnIds_c)` per child `c` of `u`,
   satisfying the compositional gluing property `IsBagLiftStep`.
3. **Reusable counting and almost-linear sum bounds:**
   - `rocRowCountBound a d`: explicit computable upper bound on `entries.length` for any
     `IsFolioTable G X hnd d entries` (`folioTable_length_le`).
   - `almostLinear_bag_sum`: superadditivity of `AlmostLinear` over bags whose sizes sum to `S`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Named adjacency matrix and `tableToGraphSpec` -/

/-- The `|S| × |S|` named-adjacency matrix of `(G, S)` in row-major order: entry `i * |S| + j`
is `1` if `G.adj.Adj (S.getD i 0) (S.getD j 0)` and `0` otherwise. -/
noncomputable def namedAdjMatrix (G : Graph) (S : List ℕ) : List ℕ :=
  letI := Classical.propDecidable
  (List.range S.length).flatMap fun i =>
    (List.range S.length).map fun j =>
      if G.adj.Adj (S.getD i 0) (S.getD j 0) then 1 else 0

theorem namedAdjMatrix_length (G : Graph) (S : List ℕ) :
    (namedAdjMatrix G S).length = S.length * S.length := by
  unfold namedAdjMatrix
  rw [List.length_flatMap]
  have hmap : ((List.range S.length).map fun i =>
      ((List.range S.length).map fun j =>
        @ite ℕ (G.adj.Adj (S.getD i 0) (S.getD j 0)) (Classical.propDecidable _) 1 0).length) =
      List.replicate S.length S.length := by
    apply List.ext_getElem
    · simp
    · intro i hi _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Named input for `tableToGraphSpec`. -/
structure TableToGraphInput where
  G : Graph
  S : List ℕ
  hnd : S.Nodup
  d' : ℕ
  rows : List ConcreteRow
  tblPtr : ℕ
  adjPtr : ℕ
  hp : ℕ
  r : ℕ

/-- Word-RAM specification of the first table operation:
from `a = |S|`, detail `d'`, `encodeConcreteRows rows` (`IsFolioRows G S hnd d' rows`), and
`namedAdjMatrix G S`, returns a simple graph `H` of order `a ≤ H.n ≤ eBound (a, d')` matching
the named adjacencies and detail-`d'` folio of `(G, S)`. -/
def tableToGraphSpec (w : ℕ) (eBound C_tg : ℕ × ℕ → ℕ) : Spec TableToGraphInput where
  pre := fun inp args =>
    let tbl := encodeConcreteRows inp.rows
    let adj := namedAdjMatrix inp.G inp.S
    let bud := C_tg (inp.S.length, inp.d') * (tbl.length + inp.S.length * inp.S.length + 1)
    ⌜args = [inp.S.length, inp.d', inp.tblPtr, inp.adjPtr, inp.hp] ∧
      inp.G.IsValid ∧ (∀ v ∈ inp.S, v < inp.G.n) ∧
      IsFolioRows inp.G inp.S inp.hnd inp.d' inp.rows ∧
      inp.tblPtr + tbl.length < 2 ^ w ∧
      inp.adjPtr + adj.length < 2 ^ w ∧
      inp.hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list inp.tblPtr tbl *
    Assn.list inp.adjPtr adj *
    Assn.free inp.hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v => ⨆ (outPtr : ℕ) (H : Graph),
    let tbl := encodeConcreteRows inp.rows
    let adj := namedAdjMatrix inp.G inp.S
    let bud := C_tg (inp.S.length, inp.d') * (tbl.length + inp.S.length * inp.S.length + 1)
    ⌜args = [inp.S.length, inp.d', inp.tblPtr, inp.adjPtr, inp.hp] ∧
      inp.hp + 2 ≤ outPtr ∧ outPtr + H.encode.length ≤ v ∧ v ≤ inp.hp + bud ∧
      H.IsSimple ∧ inp.S.length ≤ H.n ∧ H.n ≤ eBound (inp.S.length, inp.d') ∧
      (∀ i < inp.S.length, ∀ j < inp.S.length,
        H.adj.Adj i j ↔ inp.G.adj.Adj (inp.S.getD i 0) (inp.S.getD j 0)) ∧
      folioVia H inp.S.toFinset (fun u => inp.S.idxOf u) (injOn_idxOf_toFinset inp.hnd) inp.d' =
        folio inp.G inp.S.toFinset inp.d'⌝ *
    Assn.list inp.tblPtr tbl *
    Assn.list inp.adjPtr adj *
    (inp.hp ↦ outPtr) * (inp.hp + 1 ↦ H.encode.length) *
    Assn.block (inp.hp + 2) (outPtr - (inp.hp + 2)) *
    Assn.list outPtr H.encode *
    Assn.block (outPtr + H.encode.length) (v - (outPtr + H.encode.length)) *
    Assn.free v inp.r

/-- Non-vacuity of `tableToGraphSpec`: `[KPS, Lemma 6.13]` (`kps_lemma_6_13`) supplies a realizing
simple graph `H` with `eBound = fun p => folioPreserverBound p.1 p.2` for every valid `(G, S, d')`. -/
theorem tableToGraph_post_satisfiable {G : Graph} (hG : G.IsValid) {S : List ℕ}
    (hnd : S.Nodup) (hSlt : ∀ v ∈ S, v < G.n) (d' : ℕ) :
    ∃ H : Graph,
      H.IsSimple ∧ S.length ≤ H.n ∧ H.n ≤ folioPreserverBound S.length d' ∧
      (∀ i < S.length, ∀ j < S.length,
        H.adj.Adj i j ↔ G.adj.Adj (S.getD i 0) (S.getD j 0)) ∧
      folioVia H S.toFinset (fun u => S.idxOf u) (injOn_idxOf_toFinset hnd) d' =
        folio G S.toFinset d' := by
  obtain ⟨H, hS, hge, hle, hadj, _, hfol⟩ := kps_lemma_6_13 hG hnd hSlt d'
  exact ⟨H, hS, hge, hle, hadj, hfol⟩

/-! ## Section 2: Compositional branch-spanning realization & one-bag exchange step -/

/-- A single top-down lift request on a bag's separator: a concrete row `row` together with global
branch identifiers `brIds` (`< numBr` active, `= numBr` padding) and global join identifiers `jnIds`
(`< numJn` active, `= numJn` unused). -/
structure LiftReq where
  row : ConcreteRow
  brIds : List ℕ
  jnIds : List ℕ

/-- Word encoding of a `LiftReq`. -/
def LiftReq.encode (req : LiftReq) : List ℕ :=
  req.row.encode ++ encList req.brIds ++ encList req.jnIds

/-- Validity of a `LiftReq` on `a` names, detail `d'`, global branch count `numBr`, and global
join count `numJn`. -/
def LiftReq.IsValid (a d' numBr numJn : ℕ) (req : LiftReq) : Prop :=
  req.row.IsValid a ∧ req.row.detail ≤ d' ∧
  req.brIds.length = req.row.graph.n ∧
  req.jnIds.length = req.row.graph.m ∧
  (∀ x ∈ req.brIds, x ≤ numBr) ∧
  (∀ j ∈ req.jnIds, j ≤ numJn)

/-- Word encoding of a list of pairs `(a, b)`: length followed by flattened `(a, b)` cells. -/
def rocEncPairs (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.length :: edgeCells ps

/-- Output of a single bag exchange step (`liftBagStep`, Lemma 14.2):
context vertex/branch-edge/join-edge emissions plus at most one child request per child bag. -/
structure BagLiftOut where
  ctxV : List (ℕ × ℕ)
  ctxE : List (ℕ × ℕ)
  ctxJ : List (ℕ × ℕ)
  childTasks : List (ℕ × LiftReq)

/-- Word encoding of a `BagLiftOut`. -/
def BagLiftOut.encode (out : BagLiftOut) : List ℕ :=
  rocEncPairs out.ctxV ++ rocEncPairs out.ctxE ++ rocEncPairs out.ctxJ ++
  [out.childTasks.length] ++
  out.childTasks.flatMap fun p => p.1 :: p.2.encode

/-- `IsBranchSpanning G subV subE S hnd req numBr numJn vPairs ePairs jPairs` states that the
collected `(branchId, origV)`, `(branchId, origE)`, `(joinId, origE)` lists realize `req.row`
within original vertex set `subV ⊆ V(G)` and original edge set `subE ⊆ E(G)`:
there is a valid per-local-branch vertex/edge/join family `(vSet, eSet, jEdge)` inside `(subV, subE)`
whose active entries match `(vPairs, ePairs, jPairs)`. -/
def IsBranchSpanning (G : Graph) (subV subE : Finset ℕ) (S : List ℕ) (_hnd : S.Nodup)
    (req : LiftReq) (numBr numJn : ℕ)
    (vPairs ePairs jPairs : List (ℕ × ℕ)) : Prop :=
  ∃ (hR : req.row.IsValid S.length)
    (vSet : Fin req.row.graph.n → Finset ℕ)
    (eSet : Fin req.row.graph.n → Finset ℕ)
    (jEdge : Fin req.row.graph.m → ℕ),
    (∀ x, vSet x ⊆ subV) ∧
    (∀ x, vSet x ∩ S.toFinset = ((req.row.labels.getD x.1 []).map fun i => S.getD i 0).toFinset) ∧
    (∀ x y, x ≠ y → Disjoint (vSet x) (vSet y)) ∧
    (∀ x, ∀ eid ∈ eSet x, eid ∈ subE ∧ eid < G.m ∧
      (G.edges.getD eid (0, 0)).1 ∈ vSet x ∧ (G.edges.getD eid (0, 0)).2 ∈ vSet x) ∧
    (∀ x, ((branchTreeGraph G (eSet x).toList).induce (vSet x : Set ℕ)).Connected) ∧
    (∀ e : Fin req.row.graph.m,
      jEdge e ∈ subE ∧ jEdge e < G.m ∧
      ∃ a ∈ vSet ⟨(req.row.graph.edge e).1, (hR.1.1 _ (List.getElem_mem e.2)).1⟩,
      ∃ b ∈ vSet ⟨(req.row.graph.edge e).2, (hR.1.1 _ (List.getElem_mem e.2)).2⟩,
        Joins (G.edges.getD (jEdge e) (0, 0)) a b) ∧
    (∀ p ∈ vPairs, p.1 < numBr) ∧
    (∀ g < numBr, ∀ v, (g, v) ∈ vPairs ↔
      ∃ x : Fin req.row.graph.n, req.brIds.getD x.1 numBr = g ∧ v ∈ vSet x) ∧
    (∀ p ∈ ePairs, p.1 < numBr) ∧
    (∀ g < numBr, ∀ eid, (g, eid) ∈ ePairs ↔
      ∃ x : Fin req.row.graph.n, req.brIds.getD x.1 numBr = g ∧ eid ∈ eSet x) ∧
    (∀ e : Fin req.row.graph.m, req.jnIds.getD e.1 numJn < numJn →
      (req.jnIds.getD e.1 numJn, jEdge e) ∈ jPairs) ∧
    (∀ p ∈ jPairs, p.1 < numJn ∧
      ∃ e : Fin req.row.graph.m, req.jnIds.getD e.1 numJn = p.1 ∧
        p.2 ∈ subE ∧ p.2 < G.m ∧
        ∃ a ∈ vSet ⟨(req.row.graph.edge e).1, (hR.1.1 _ (List.getElem_mem e.2)).1⟩,
        ∃ b ∈ vSet ⟨(req.row.graph.edge e).2, (hR.1.1 _ (List.getElem_mem e.2)).2⟩,
          Joins (G.edges.getD p.2 (0, 0)) a b)

/-- Concrete assembly view of a single bag `u` of the rooted tree decomposition:
bag vertices `B_u`, owned original edges `ownedE_u`, parent separator `S_u ⊆ B_u`,
child terminal lists `chSeps` (`⊆ B_u`), child bounded graphs `chGraphs`, child private-vertex
offsets `chBases`, assembled bag graph `J_u`, and saved model-mode table `tbl_u` on
`(J_u, S_u_ren)`. -/
structure BagAssemblyView (G : Graph) (d' eMax : ℕ) where
  B : List ℕ
  hB_nd : B.Nodup
  hB_lt : ∀ v ∈ B, v < G.n
  ownedE : List ℕ
  hOE_lt : ∀ eid ∈ ownedE, eid < G.m ∧
    (G.edges.getD eid (0, 0)).1 ∈ B ∧ (G.edges.getD eid (0, 0)).2 ∈ B
  S : List ℕ
  hS_nd : S.Nodup
  hS_sub : ∀ v ∈ S, v ∈ B
  chSeps : List (List ℕ)
  hchSeps : ∀ sc ∈ chSeps, sc.Nodup ∧ ∀ v ∈ sc, v ∈ B
  chGraphs : List Graph
  hchLen : chGraphs.length = chSeps.length
  hchGraphs : ∀ i (hi : i < chGraphs.length),
    let H := chGraphs[i]'hi
    let sc := chSeps.getD i []
    H.IsSimple ∧ sc.length ≤ H.n ∧ H.n ≤ eMax
  chBases : List ℕ
  hchBasesLen : chBases.length = chSeps.length
  J : Graph
  hJ_val : J.IsValid
  hJ_n : B.length ≤ J.n
  /-- Exact vertex/edge semantics of `J`: `B` occupies `0..B.length-1`, each child `i` occupies
  its terminals `sc.map B.idxOf` and private range `[chBases[i], chBases[i] + H.n - sc.length)`,
  with disjoint private ranges and edges supplied by `ownedE` and `chGraphs`. -/
  hJ_ctx_edge : ∀ eid ∈ ownedE,
    J.adj.Adj (B.idxOf (G.edges.getD eid (0, 0)).1) (B.idxOf (G.edges.getD eid (0, 0)).2) ∨
    (G.edges.getD eid (0, 0)).1 = (G.edges.getD eid (0, 0)).2
  hJ_ch_emb : ∀ i (hi : i < chGraphs.length),
    let H := chGraphs[i]'hi
    let sc := chSeps.getD i []
    let base := chBases.getD i 0
    B.length ≤ base ∧ base + (H.n - sc.length) ≤ J.n ∧
    ∀ a b, H.adj.Adj a b →
      let φ (v : ℕ) := if v < sc.length then B.idxOf (sc.getD v 0) else base + (v - sc.length)
      J.adj.Adj (φ a) (φ b)
  hchBases : ∀ i (_hi : i < chGraphs.length),
    chBases.getD i 0 = B.length +
      ((List.range i).map fun j => (chGraphs.getD j ⟨0, []⟩).n - (chSeps.getD j []).length).sum
  hJ_n_eq : J.n = B.length +
      ((List.range chGraphs.length).map fun j =>
        (chGraphs.getD j ⟨0, []⟩).n - (chSeps.getD j []).length).sum
  hJ_edges : J.edges =
      (ownedE.map fun eid =>
        let e := G.edges.getD eid (0, 0)
        (B.idxOf e.1, B.idxOf e.2)) ++
      (List.range chGraphs.length).flatMap fun i =>
        let sc := chSeps.getD i []
        let H := chGraphs.getD i ⟨0, []⟩
        let base := chBases.getD i 0
        let φ (v : ℕ) := if v < sc.length then B.idxOf (sc.getD v 0) else base + (v - sc.length)
        H.edges.map fun e => (φ e.1, φ e.2)
  tbl : List (ConcreteRow × RowWitness)
  hS_ren_nd : (S.map fun v => B.idxOf v).Nodup
  htbl : IsFolioTable J (S.map fun v => B.idxOf v) hS_ren_nd d' tbl

/-- Validity of one bag's exchange step `out : BagLiftOut` for request `req` on bag view `V`:
every child index is distinct and `< deg`, every child request is valid and realized in `H_c`,
context emissions are bounded by `|B|` and `|ownedE|`, and `out` satisfies the compositional
gluing property (Lemma 14.2). -/
def IsBagLiftStep {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    (req : LiftReq) (numBr numJn : ℕ) (out : BagLiftOut) : Prop :=
  (out.childTasks.map Prod.fst).Nodup ∧
  (∀ p ∈ out.childTasks,
    p.1 < V.chSeps.length ∧
    let sc := V.chSeps.getD p.1 []
    let H := V.chGraphs.getD p.1 ⟨0, []⟩
    p.2.IsValid sc.length d' numBr numJn ∧
    ∃ (hnd : sc.Nodup) (hR : p.2.row.IsValid sc.length),
      ((p.2.row.toRow sc hnd hR).map (fun v => sc.idxOf v) (injOn_idxOf_toFinset hnd)).HasModel H) ∧
  (∀ p ∈ out.ctxV, p.1 < numBr ∧ p.2 ∈ V.B) ∧
  out.ctxV.length ≤ V.B.length ∧
  (∀ p ∈ out.ctxE, p.1 < numBr ∧ p.2 ∈ V.ownedE) ∧
  out.ctxE.length ≤ V.ownedE.length ∧
  (∀ p ∈ out.ctxJ, p.1 < numJn ∧ p.2 ∈ V.ownedE) ∧
  out.ctxJ.length ≤ V.ownedE.length ∧
  -- Compositional gluing (Lemma 14.2): given any valid subtree realizations of the child tasks on
  -- disjoint private subtrees `(subV i, subE i)`, combining with `(ctxV, ctxE, ctxJ)` yields a
  -- valid `IsBranchSpanning` realization on `(V.B ∪ ⋃ subV i, V.ownedE ∪ ⋃ subE i)`.
  (∀ (subV subE : ℕ → Finset ℕ)
     (vChild eChild jChild : ℕ → List (ℕ × ℕ)),
     (∀ i < V.chSeps.length, subV i ⊆ Finset.range G.n ∧ subE i ⊆ Finset.range G.m ∧
       (V.chSeps.getD i []).toFinset ⊆ subV i ∧
       subV i ∩ V.B.toFinset = (V.chSeps.getD i []).toFinset ∧
       Disjoint (subE i) V.ownedE.toFinset) →
     (∀ i < V.chSeps.length, ∀ j < V.chSeps.length, i ≠ j →
       subV i ∩ subV j ⊆ V.B.toFinset ∧ Disjoint (subE i) (subE j)) →
     (∀ p ∈ out.childTasks, ∀ hnd : (V.chSeps.getD p.1 []).Nodup,
       IsBranchSpanning G (subV p.1) (subE p.1) (V.chSeps.getD p.1 []) hnd
         p.2 numBr numJn (vChild p.1) (eChild p.1) (jChild p.1)) →
     let allV : Finset ℕ := V.B.toFinset ∪ (Finset.range V.chSeps.length).biUnion subV
     let allE : Finset ℕ := V.ownedE.toFinset ∪ (Finset.range V.chSeps.length).biUnion subE
     IsBranchSpanning G allV allE V.S V.hS_nd req numBr numJn
       (out.ctxV ++ out.childTasks.flatMap fun p => vChild p.1)
       (out.ctxE ++ out.childTasks.flatMap fun p => eChild p.1)
       (out.ctxJ ++ out.childTasks.flatMap fun p => jChild p.1))

/-- Heap assertion for the read-only bag descriptor read by `liftBagStep`:
a 13-word header at `descPtr` pointing to `B`, `ownedE`, `S`, child separator CSR `(scOff, scVal)`
(storing bag-local vertex indices `sc_i.map B.idxOf`), `chBases`, child graph pointer array
`chGPtrs` (each pointing to `H_i.encode`), `J.encode`, and `encodeFolioTable tbl`. -/
def bagDescAssn (descPtr : ℕ) {G : Graph} {d' eMax : ℕ} (V : BagAssemblyView G d' eMax)
    (bPtr oePtr sPtr scOffPtr scValPtr basePtr chGPtrArr jPtr tblPtr : ℕ)
    (chGPtrs : List ℕ) : Assn :=
  Assn.list descPtr [V.B.length, bPtr, V.ownedE.length, oePtr, V.S.length, sPtr,
    V.chSeps.length, scOffPtr, scValPtr, basePtr, chGPtrArr, jPtr, tblPtr] *
  Assn.list bPtr V.B *
  Assn.list oePtr V.ownedE *
  Assn.list sPtr V.S *
  Assn.adj scOffPtr scValPtr V.chSeps.length (fun i => (V.chSeps.getD i []).map V.B.idxOf) *
  Assn.list basePtr V.chBases *
  Assn.list chGPtrArr chGPtrs *
  ((List.range V.chGraphs.length).map fun i =>
    Assn.list (chGPtrs.getD i 0) (V.chGraphs.getD i ⟨0, []⟩).encode).prod *
  Assn.list jPtr V.J.encode *
  Assn.list tblPtr (encodeFolioTable V.tbl)

/-- Named input for `liftBagStepSpec`. -/
structure LiftBagStepInput where
  G : Graph
  d' : ℕ
  eMax : ℕ
  V : BagAssemblyView G d' eMax
  req : LiftReq
  numBr : ℕ
  numJn : ℕ
  gPtr : ℕ
  descPtr : ℕ
  bPtr : ℕ
  oePtr : ℕ
  sPtr : ℕ
  scOffPtr : ℕ
  scValPtr : ℕ
  basePtr : ℕ
  chGPtrArr : ℕ
  jPtr : ℕ
  tblPtr : ℕ
  chGPtrs : List ℕ
  reqPtr : ℕ
  hp : ℕ
  r : ℕ

/-- Word-size bounds for the sub-arrays referenced by the 13-word descriptor in `bagDescAssn`. -/
def BagDescWordBounds (w : ℕ) (inp : LiftBagStepInput) : Prop :=
  inp.bPtr + inp.V.B.length < 2 ^ w ∧
  inp.oePtr + inp.V.ownedE.length < 2 ^ w ∧
  inp.sPtr + inp.V.S.length < 2 ^ w ∧
  inp.scOffPtr + (inp.V.chSeps.length + 1) < 2 ^ w ∧
  inp.scValPtr + start (fun i => (inp.V.chSeps.getD i []).map inp.V.B.idxOf) inp.V.chSeps.length < 2 ^ w ∧
  inp.basePtr + inp.V.chBases.length < 2 ^ w ∧
  inp.chGPtrArr + inp.chGPtrs.length < 2 ^ w ∧
  (∀ i < inp.V.chGraphs.length,
    inp.chGPtrs.getD i 0 + (inp.V.chGraphs.getD i ⟨0, []⟩).encode.length < 2 ^ w) ∧
  inp.jPtr + inp.V.J.encode.length < 2 ^ w ∧
  inp.tblPtr + (encodeFolioTable inp.V.tbl).length < 2 ^ w ∧
  1 < 2 ^ w

/-- Word-RAM specification of the one-bag exchange step (`liftBagStep`, Lemma 14.2): linear in
`V.J.size + (encodeFolioTable V.tbl).length + V.chSeps.length + 1` with computable parameter factor
`C_lift (|S|, d', eMax)`. -/
def liftBagStepSpec (w : ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ) : Spec LiftBagStepInput where
  pre := fun inp args =>
    let tblLen := (encodeFolioTable inp.V.tbl).length
    let bud := C_lift (inp.V.S.length, inp.d', inp.eMax) *
      (inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1)
    ⌜args = [inp.d', inp.eMax, inp.numBr, inp.numJn, inp.gPtr, inp.descPtr, inp.reqPtr, inp.hp] ∧
      inp.G.IsValid ∧
      inp.chGPtrs.length = inp.V.chGraphs.length ∧
      inp.req.IsValid inp.V.S.length inp.d' inp.numBr inp.numJn ∧
      (∃ hR : inp.req.row.IsValid inp.V.S.length,
        (inp.req.row.toRow (inp.V.S.map fun v => inp.V.B.idxOf v) inp.V.hS_ren_nd
          (by simpa using hR)).HasModel inp.V.J) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.descPtr + 13 < 2 ^ w ∧
      BagDescWordBounds w inp ∧
      inp.reqPtr + inp.req.encode.length < 2 ^ w ∧
      inp.hp + bud + inp.r < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    bagDescAssn inp.descPtr inp.V inp.bPtr inp.oePtr inp.sPtr inp.scOffPtr inp.scValPtr
      inp.basePtr inp.chGPtrArr inp.jPtr inp.tblPtr inp.chGPtrs *
    Assn.list inp.reqPtr inp.req.encode *
    Assn.free inp.hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v => ⨆ (outPtr : ℕ) (out : BagLiftOut),
    let tblLen := (encodeFolioTable inp.V.tbl).length
    let bud := C_lift (inp.V.S.length, inp.d', inp.eMax) *
      (inp.V.J.size + tblLen + inp.V.chSeps.length + inp.req.encode.length + 1)
    ⌜args = [inp.d', inp.eMax, inp.numBr, inp.numJn, inp.gPtr, inp.descPtr, inp.reqPtr, inp.hp] ∧
      inp.hp + 2 ≤ outPtr ∧ outPtr + out.encode.length ≤ v ∧ v ≤ inp.hp + bud ∧
      IsBagLiftStep inp.V inp.req inp.numBr inp.numJn out⌝ *
    Assn.list inp.gPtr inp.G.encode *
    bagDescAssn inp.descPtr inp.V inp.bPtr inp.oePtr inp.sPtr inp.scOffPtr inp.scValPtr
      inp.basePtr inp.chGPtrArr inp.jPtr inp.tblPtr inp.chGPtrs *
    Assn.list inp.reqPtr inp.req.encode *
    (inp.hp ↦ outPtr) * (inp.hp + 1 ↦ out.encode.length) *
    Assn.block (inp.hp + 2) (outPtr - (inp.hp + 2)) *
    Assn.list outPtr out.encode *
    Assn.block (outPtr + out.encode.length) (v - (outPtr + out.encode.length)) *
    Assn.free v inp.r

/-! ## Section 3: `TableOpsContract` -/

/-- **Word-RAM module contract for Section 14 table operations (`TableOpsContract`):**
one deterministic `Module String` providing:
1. `tableToGraphEntry`: bounded realizing graph of a detail-`d'` table + named adjacencies, with
   computable order bound `eBound (a, d')` and computable time factor `C_tg (a, d')`;
2. `liftBagStepEntry`: one-bag exchange restriction (Lemma 14.2),
   with computable time factor `C_lift (|S|, d', eMax)`. -/
def TableOpsContract : Prop :=
  ∃ (eBound C_tg : ℕ × ℕ → ℕ) (C_lift : ℕ × ℕ × ℕ → ℕ),
    Computable eBound ∧ Computable C_tg ∧ Computable C_lift ∧
    ∃ (mod : Module String) (tableToGraphEntry liftBagStepEntry : String),
      mod.NoRand ∧ mod.names.Nodup ∧
      tableToGraphEntry ∈ mod.names ∧ liftBagStepEntry ∈ mod.names ∧
      ∀ (w : ℕ) (prog : Program) (idx : String → ℕ), mod.Placed prog idx →
        Meets w prog (idx tableToGraphEntry) (tableToGraphSpec w eBound C_tg) ∧
        Meets w prog (idx liftBagStepEntry) (liftBagStepSpec w C_lift)

/-! ## Section 4: Computable row-count bound and `AlmostLinear` bag-sum superadditivity -/

/-- Elementary computable upper bound on the number of distinct detail-`≤ d` rows on `a` names:
every valid row has at most `n ≤ a + d` vertices, at most `2 ^ (n * n)` adjacency matrices, and
at most `(n + 1) ^ a` assignments of the `a` names to vertices or the unused slot. -/
def rocRowCountBound (a d : ℕ) : ℕ :=
  let n := a + d
  (n + 1) * 2 ^ (n * n) * (n + 1) ^ a

theorem computable_rocRowCountBound :
    Computable (fun x : ℕ × ℕ => rocRowCountBound x.1 x.2) := by
  have hpow : Computable (fun p : ℕ × ℕ => p.1 ^ p.2) := by
    have hrec := Computable.nat_rec
      (f := fun p : ℕ × ℕ => p.2)
      (g := fun _ : ℕ × ℕ => 1)
      (h := fun (p : ℕ × ℕ) (r : ℕ × ℕ) => r.2 * p.1)
      Computable.snd (Computable.const 1)
      (Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.fst))
    refine hrec.of_eq fun ⟨a, b⟩ => ?_
    induction b with
    | zero => rfl
    | succ b ih => dsimp only at ih ⊢; rw [ih, pow_succ]
  have hn : Computable (fun x : ℕ × ℕ => x.1 + x.2) :=
    Primrec.nat_add.to_comp.comp Computable.fst Computable.snd
  have hn1 : Computable (fun x : ℕ × ℕ => x.1 + x.2 + 1) :=
    Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have hpow2 : Computable (fun x : ℕ × ℕ => 2 ^ ((x.1 + x.2) * (x.1 + x.2))) :=
    hpow.comp (Computable.pair (Computable.const 2) (Primrec.nat_mul.to_comp.comp hn hn))
  have hpowa : Computable (fun x : ℕ × ℕ => (x.1 + x.2 + 1) ^ x.1) :=
    hpow.comp (Computable.pair hn1 Computable.fst)
  exact (Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp hn1 hpow2) hpowa).of_eq fun ⟨_, _⟩ => rfl

/-- Any valid concrete row of detail `≤ d` on `a` names has at most `a + d` vertices. -/
theorem ConcreteRow.graph_n_le_of_detail {a d : ℕ} {R : ConcreteRow}
    (hR : R.IsValid a) (hdet : R.detail ≤ d) : R.graph.n ≤ a + d := by
  let named := (Finset.range R.graph.n).filter fun u => !(R.labels.getD u []).isEmpty
  let unnamed := (Finset.range R.graph.n).filter fun u => (R.labels.getD u []).isEmpty
  have hunion : named ∪ unnamed = Finset.range R.graph.n := by
    ext u; simp [named, unnamed]; tauto
  have hdisj : Disjoint named unnamed := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [named, unnamed, Finset.mem_filter, Bool.not_eq_true'] at h1 h2
    rw [h2.2] at h1; exact absurd h1.2 (by decide)
  have hsum : named.card + unnamed.card = R.graph.n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hunnamed_eq : unnamed.card = R.detail := by
    unfold ConcreteRow.detail
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext u; simp [unnamed]
  have hnamed_le : named.card ≤ a := by
    have hpick : ∀ u ∈ named, ∃ i ∈ R.labels.getD u [], i < a := by
      intro u hu
      simp only [named, Finset.mem_filter, Finset.mem_range, Bool.not_eq_true'] at hu
      rcases hl : R.labels.getD u [] with _ | ⟨i, tl⟩
      · have hne := hu.2; rw [List.getD_eq_getElem?_getD] at hl; simp [hl] at hne
      · exact ⟨i, by simp, (hR.2.2.1 u hu.1).2 i (by rw [hl]; simp)⟩
    classical
    let f : ℕ → ℕ := fun u => if h : u ∈ named then (hpick u h).choose else 0
    have hmap : ∀ u ∈ named, f u ∈ Finset.range a := fun u hu => by
      simp only [f, hu, ↓reduceDIte, Finset.mem_range]
      exact (hpick u hu).choose_spec.2
    have hinj : Set.InjOn f (named : Set ℕ) := by
      intro u hu v hv hEq
      by_contra hne
      have hu' : u ∈ named := hu
      have hv' : v ∈ named := hv
      simp only [f, hu', hv', ↓reduceDIte] at hEq
      have hu_lt : u < R.graph.n := Finset.mem_range.mp (Finset.mem_filter.mp hu').1
      have hv_lt : v < R.graph.n := Finset.mem_range.mp (Finset.mem_filter.mp hv').1
      have hdis := hR.2.2.2 u hu_lt v hv_lt hne
      exact Finset.disjoint_left.mp hdis
        (List.mem_toFinset.mpr (hpick u hu').choose_spec.1)
        (List.mem_toFinset.mpr (hEq ▸ (hpick v hv').choose_spec.1))
    calc named.card ≤ (Finset.range a).card := Finset.card_le_card_of_injOn f hmap hinj
      _ = a := Finset.card_range a
  wr_omega

/-- Every deduplicated detail-`d` row list on `a = |X|` names has length at most
`rocRowCountBound X.length d`. -/
theorem roc_isFolioRows_length_le {G : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {rows : List ConcreteRow} (hrows : IsFolioRows G X hnd d rows) :
    rows.length ≤ rocRowCountBound X.length d := by
  classical
  wr_set a := X.length
  wr_set n := a + d
  -- Map each index `idx < rows.length` injectively into `(Fin (n + 1)) × (Fin n × Fin n → Bool) × (Fin a → Fin (n + 1))`
  let K := Fin (n + 1) × (Fin n × Fin n → Bool) × (Fin a → Fin (n + 1))
  let encodeIdx (idx : Fin rows.length) : K :=
    let R := rows[idx.1]'idx.2
    have hR := (hrows.1 R (List.getElem_mem idx.2)).1
    have hdet := (hrows.1 R (List.getElem_mem idx.2)).2.1
    have hn_le : R.graph.n ≤ n := R.graph_n_le_of_detail hR hdet
    (⟨R.graph.n, by wr_omega⟩,
     fun p => decide (R.graph.adj.Adj p.1.1 p.2.1),
     fun i =>
       if hex : ∃ u : Fin R.graph.n, i.1 ∈ R.labels.getD u.1 [] then
         ⟨hex.choose.1, by wr_omega⟩
       else ⟨n, by wr_omega⟩)
  have hinj : Function.Injective encodeIdx := by
    intro idx₁ idx₂ hEq
    by_contra hne
    have hne_val : idx₁.1 ≠ idx₂.1 := Fin.val_ne_of_ne hne
    wr_set R₁ := rows[idx₁.1]'idx₁.2
    wr_set R₂ := rows[idx₂.1]'idx₂.2
    have hR₁ := (hrows.1 R₁ (List.getElem_mem idx₁.2)).1
    have hR₂ := (hrows.1 R₂ (List.getElem_mem idx₂.2)).1
    have hdet₁ := (hrows.1 R₁ (List.getElem_mem idx₁.2)).2.1
    have hdet₂ := (hrows.1 R₂ (List.getElem_mem idx₂.2)).2.1
    have hn₁ : R₁.graph.n ≤ n := R₁.graph_n_le_of_detail hR₁ hdet₁
    have hn₂ : R₂.graph.n ≤ n := R₂.graph_n_le_of_detail hR₂ hdet₂
    have hn_eq : R₁.graph.n = R₂.graph.n := by
      have h1 := congrArg (fun k : K => k.1.1) hEq
      simpa [encodeIdx, R₁, R₂] using h1
    have hadj_eq : ∀ u v, u < R₁.graph.n → v < R₁.graph.n →
        (R₁.graph.adj.Adj u v ↔ R₂.graph.adj.Adj u v) := by
      intro u v hu hv
      have h2 := congrArg (fun k : K => k.2.1 (⟨u, by wr_omega⟩, ⟨v, by wr_omega⟩)) hEq
      simpa [encodeIdx, R₁, R₂] using h2
    have hlab_eq : ∀ u (hu : u < R₁.graph.n) i (hi : i < a),
        i ∈ R₁.labels.getD u [] ↔ i ∈ R₂.labels.getD u [] := by
      intro u hu i hi
      have h3 := congrArg (fun k : K => (k.2.2 ⟨i, hi⟩).1) hEq
      dsimp only [encodeIdx] at h3
      change (if hex : ∃ u : Fin R₁.graph.n, i ∈ R₁.labels.getD u.1 [] then
          (⟨hex.choose.1, by wr_omega⟩ : Fin (n + 1)) else ⟨n, by wr_omega⟩).1 =
        (if hex : ∃ u : Fin R₂.graph.n, i ∈ R₂.labels.getD u.1 [] then
          (⟨hex.choose.1, by wr_omega⟩ : Fin (n + 1)) else ⟨n, by wr_omega⟩).1 at h3
      by_cases hex₁ : ∃ u' : Fin R₁.graph.n, i ∈ R₁.labels.getD u'.1 [] <;>
        by_cases hex₂ : ∃ u' : Fin R₂.graph.n, i ∈ R₂.labels.getD u'.1 []
      · simp only [hex₁, hex₂, ↓reduceDIte] at h3
        constructor
        · intro hmem
          have hch₁ : hex₁.choose.1 = u := by
            by_contra hne_u
            exact Finset.disjoint_left.mp (hR₁.2.2.2 hex₁.choose.1 hex₁.choose.2 u hu hne_u)
              (List.mem_toFinset.mpr hex₁.choose_spec) (List.mem_toFinset.mpr hmem)
          exact (h3.symm.trans hch₁) ▸ hex₂.choose_spec
        · intro hmem
          have hch₂ : hex₂.choose.1 = u := by
            by_contra hne_u
            exact Finset.disjoint_left.mp (hR₂.2.2.2 hex₂.choose.1 hex₂.choose.2 u (by wr_omega) hne_u)
              (List.mem_toFinset.mpr hex₂.choose_spec) (List.mem_toFinset.mpr hmem)
          exact (h3.trans hch₂) ▸ hex₁.choose_spec
      · simp only [hex₁, hex₂, ↓reduceDIte] at h3
        have hlt₁ : hex₁.choose.1 < n := by have := hex₁.choose.2; wr_omega
        wr_omega
      · simp only [hex₁, hex₂, ↓reduceDIte] at h3
        have hlt₂ : hex₂.choose.1 < n := by have := hex₂.choose.2; wr_omega
        wr_omega
      · exact ⟨fun h => absurd ⟨⟨u, hu⟩, h⟩ hex₁, fun h => absurd ⟨⟨u, by wr_omega⟩, h⟩ hex₂⟩
    -- Hence `R₁.toRow` and `R₂.toRow` are isomorphic via `finCongr hn_eq`!
    have hiso : RowIso (R₁.toRow X hnd hR₁) (R₂.toRow X hnd hR₂) := by
      refine ⟨⟨finCongr hn_eq, ?_⟩, ?_⟩
      · intro u v
        exact (hadj_eq u.1 v.1 u.2 v.2).symm
      · intro u
        have hu1 : u.1 < R₁.graph.n := u.2
        have hu2 : u.1 < R₂.graph.n := hn_eq ▸ hu1
        ext x
        simp only [ConcreteRow.toRow, List.mem_toFinset, List.mem_map]
        change (∃ i ∈ R₂.labels.getD u.1 [], X.getD i 0 = x) ↔
          (∃ i ∈ R₁.labels.getD u.1 [], X.getD i 0 = x)
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, (hlab_eq u.1 hu1 i ((hR₂.2.2.1 u.1 hu2).2 i hi)).mpr hi, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨i, (hlab_eq u.1 hu1 i ((hR₁.2.2.1 u.1 hu1).2 i hi)).mp hi, rfl⟩
    exact hrows.2.1 idx₁.1 idx₁.2 idx₂.1 idx₂.2 hne_val hR₁ hR₂ (Quotient.sound ⟨hiso⟩)
  have hcard : Fintype.card (Fin rows.length) ≤ Fintype.card K :=
    Fintype.card_le_of_injective encodeIdx hinj
  simpa [K, rocRowCountBound, n, a, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.mul_assoc] using hcard

theorem folioTable_length_le {G : Graph} {X : List ℕ} {hnd : X.Nodup} {d : ℕ}
    {entries : List (ConcreteRow × RowWitness)} (h : IsFolioTable G X hnd d entries) :
    entries.length ≤ rocRowCountBound X.length d := by
  simpa using roc_isFolioRows_length_le h.toIsFolioRows

/-- Superadditivity of an `AlmostLinear` bound over a list of subproblem sizes `ns` whose sum is
bounded by `S` and whose count is bounded by `S`:
`∑_{n ∈ ns} T q n ≤ 3 * C q k * (S + 2) ^ (1 + 1 / (k + 1))`. -/
theorem sum_almostLinear_le {α : Type*} [Primcodable α] {T : α → ℕ → ℕ}
    {C : α → ℕ → ℕ}
    (hbound : ∀ p N k, (T p N : ℝ) ≤ (C p k : ℝ) * ((N : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)))
    (p : α) (ns : List ℕ) (S k : ℕ) (hsum : ns.sum ≤ S) (hlen : ns.length ≤ S) :
    (((ns.map (T p)).sum : ℕ) : ℝ) ≤
      ((3 * C p k : ℕ) : ℝ) * ((S : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
  have hstep : ∀ m ∈ ns,
      (T p m : ℝ) ≤ (C p k : ℝ) * ((m : ℝ) + 2) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
    intro m hm
    have hm_le : m ≤ S := le_trans (List.le_sum_of_mem hm) hsum
    have h1 := hbound p m k
    have hsplit : ((m : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) =
        ((m : ℝ) + 2) * ((m : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      rw [Real.rpow_add (by positivity), Real.rpow_one]
    have hmono : ((m : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) ≤ ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
      apply Real.rpow_le_rpow (by positivity)
      · exact_mod_cast Nat.add_le_add_right hm_le 2
      · positivity
    rw [hsplit] at h1
    calc (T p m : ℝ) ≤ (C p k : ℝ) * (((m : ℝ) + 2) * ((m : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) := h1
      _ ≤ (C p k : ℝ) * (((m : ℝ) + 2) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) := by
          gcongr
      _ = (C p k : ℝ) * ((m : ℝ) + 2) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by ring
  have hsum_real : ∀ (l : List ℕ),
      (∀ m ∈ l, (T p m : ℝ) ≤ (C p k : ℝ) * ((m : ℝ) + 2) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) →
      (((l.map (T p)).sum : ℕ) : ℝ) ≤
        (C p k : ℝ) * ((l.sum : ℝ) + 2 * (l.length : ℝ)) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha := hall a List.mem_cons_self
      have htl := ih fun m hm => hall m (List.mem_cons_of_mem _ hm)
      wr_linarith
  have h1 := hsum_real ns hstep
  have hS3 : (ns.sum : ℝ) + 2 * (ns.length : ℝ) ≤ 3 * ((S : ℝ) + 2) := by
    have hs : (ns.sum : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hsum
    have hl : (ns.length : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hlen
    wr_linarith
  have hrpow : ((S : ℝ) + 2) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) =
      ((S : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  calc (((ns.map (T p)).sum : ℕ) : ℝ)
      ≤ (C p k : ℝ) * ((ns.sum : ℝ) + 2 * (ns.length : ℝ)) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := h1
    _ ≤ (C p k : ℝ) * (3 * ((S : ℝ) + 2)) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1)) := by
        gcongr
    _ = ((3 * C p k : ℕ) : ℝ) * (((S : ℝ) + 2) * ((S : ℝ) + 2) ^ (1 / ((k : ℝ) + 1))) := by
        push_cast; ring
    _ = ((3 * C p k : ℕ) : ℝ) * ((S : ℝ) + 2) ^ (1 + 1 / ((k : ℝ) + 1)) := by rw [hrpow]

end MinorDecomp
