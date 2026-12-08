module

public import MinorDecomp.Lean.BodlSmallOut
public import MinorDecomp.Lean.Centroid
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.4 as a program

**Korhonen, Lemma 5.4** (`lem:bodlputbacksimplsmalldeg`): given a graph `G`, an
independent set `I` of `I_k`-simplicial vertices of degree `< k`, and a `k`-lean tree
decomposition `D` of `G * I`, one can find in `O(‖G‖ + ‖D‖)` time a `(k, k)`-unbreakable tree
decomposition of `G` with adhesion size `< k`.

The paper's proof attaches, for each `w ∈ I`, a new leaf bag `N[w]` to a node of `D` whose bag
holds `N(w)`, found with the data structure of Lemma 3.16. `smLift` does this: `lfPrep` builds the
incidence lists of `G`, loads `D` into the structure of Lemma 3.16 and asks the queries, and then
`smOut` writes the new decomposition `smallLiftTD φ N I T D`. Its correctness is
`smallLiftTD_spec`.

The graph `G * I` is given by the map `φ = phl[·]` from its vertices to those of `G` and by the
map `ψ = psl[·]` back, on the vertices of `G` outside `I`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The size of the work area of `smLift`. -/
def smLiftZ (G : Graph) (D : TreeDecomp) (n' KI : ℕ) : ℕ := lfPrepZ G D n' KI + (D.k + 1)

/-- The cost of `smLift`: linear in `‖G‖`, in `|D.encode|`, in `|V(G * I)|` and in `|I|`. -/
def smLiftCost (G : Graph) (D : TreeDecomp) (n' KI : ℕ) : ℕ :=
  400 * G.m + 40 * G.n + 600 * D.encode.length + 20 * n' + 300 * KI + 1200

/-- **Korhonen, Lemma 5.4.** The graph `G` at `ge`, the maps `ψ` at `ps` and `φ` at `ph`, the
decomposition `D` of `G * I` (with `n2` vertices) at `dd`, and the `KI` vertices of `I` at `pI`.
The new decomposition is written at `ob`; the result is its length. -/
wram_def smLift (prep out : ℕ) (ge, ps, ph, dd, n2, pI, KI, W, ob) {
  tw := prep(ge, ps, dd, n2, pI, KI, W)
  n := mem[ge]
  r := out(ph, dd, pI, KI, W, W + n + 1, tw, tw + KI, ob)
  return r
}

/-- The argument of `smLift`: the graph `G`, the graph `G' = G * I` with the maps `φ = phl[·]` and
`ψ = psl[·]`, the list `Il` of the vertices of `I`, the integer `k`, the decomposition `D` of `G'`,
and the size `L` of the output area. -/
structure SmLiftArg where
  G : Graph
  G' : Graph
  phl : List ℕ
  psl : List ℕ
  Il : List ℕ
  k : ℕ
  D : TreeDecomp
  L : ℕ

/-- The facts that `smLift` needs: `I` is an independent set of `I_k`-simplicial vertices of degree
`< k`, `G'` with `φ` is `G * I`, `ψ` maps back, and `D` is a `k`-lean tree decomposition of `G'`. -/
structure SmLiftArg.Ok (x : SmLiftArg) : Prop where
  simple : x.G.IsSimple
  nodup : x.Il.Nodup
  indep : x.G.IsIndepSet x.Il.toFinset
  simp : ∀ w ∈ x.Il, x.G.IsIkSimplicial x.k w ∧ (x.G.nbrFinset w).card < x.k
  elim : x.G.IsElimIndep x.Il.toFinset x.G' (fun y => x.phl.getD y 0)
  lean : x.D.IsLean x.G' x.k
  len_phl : x.phl.length = x.G'.n
  len_psl : x.psl.length = x.G.n
  psi : ∀ v < x.G.n, v ∉ x.Il → x.psl.getD v 0 < x.G'.n ∧ x.phl.getD (x.psl.getD v 0) 0 = v

/-- The spec of `smLift` (Lemma 5.4). Post: a `(k, k)`-unbreakable tree decomposition `D'` of `G`
with adhesion size `< k`, written at `ob`, with `|D'.encode| ≤ |D.encode| + 2|E(G)| + 4|I|`. -/
def smLiftSpec (w : ℕ) : Spec SmLiftArg where
  pre := fun x args => ⨆ (ge : ℕ) (ps : ℕ) (ph : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [ge, ps, ph, dd, x.G'.n, pI, x.Il.length, W, ob] ∧ x.Ok ∧
      x.D.encode.length + 2 * x.G.m + 4 * x.Il.length ≤ x.L ∧ ge + 1 + 1 < 2 ^ w ∧
      dd + x.D.encode.length < 2 ^ w ∧ W + smLiftZ x.G x.D x.G'.n x.Il.length < 2 ^ w ∧
      ob + x.L < 2 ^ w ∧ x.D.k + x.Il.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list ph x.phl * Assn.list dd x.D.encode *
      Assn.list pI x.Il * Assn.list W (List.replicate (smLiftZ x.G x.D x.G'.n x.Il.length) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (ps : ℕ) (ph : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ)
      (D' : TreeDecomp),
    ⌜args = [ge, ps, ph, dd, x.G'.n, pI, x.Il.length, W, ob] ∧ r = D'.encode.length ∧
      D'.IsTreeDecomposition x.G ∧ D'.IsUnbreakable x.G x.k x.k ∧
      (∀ s t : Fin D'.k, D'.tree.Adj s t → (D'.bag s ∩ D'.bag t).card < x.k) ∧
      D'.encode.length ≤ x.D.encode.length + 2 * x.G.m + 4 * x.Il.length⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list ph x.phl * Assn.list dd x.D.encode *
      Assn.list pI x.Il * Assn.block W (smLiftZ x.G x.D x.G'.n x.Il.length) *
      Assn.list ob (D'.encode ++ List.replicate (x.L - D'.encode.length) 0)

/-- The leaf bags are two words longer than the neighbour lists. -/
lemma length_smCells (F : ℕ → List ℕ) (Il : List ℕ) :
    (smCells F Il).length = lfDegSum F Il Il.length + Il.length + Il.length := by
  unfold lfDegSum
  rw [List.take_length]
  induction Il with
  | nil => simp [smCells]
  | cons a l ih =>
    simp only [smCells, List.map_cons, List.flatMap_cons, List.length_append, List.sum_cons,
      List.length_cons, encList] at ih ⊢
    wr_omega

/-- The neighbour lists of a simple graph are its neighbourhoods. -/
lemma toFinset_incNbrList {G : Graph} (hG : G.IsSimple) {w : ℕ} (hw : w < G.n) :
    (incNbrList G w).toFinset = G.nbrFinset w := by
  ext u
  rw [List.mem_toFinset, ((isAdjList_incNbrList hG) w hw).2, Graph.mem_nbrFinset hG.1]

/-- The neighbours of a vertex of `I` lie outside `I`, so `ψ` maps them to `G * I`. -/
lemma SmLiftArg.Ok.psi_nbr {x : SmLiftArg} (h : x.Ok) {w : ℕ} (hw : w ∈ x.Il) {u : ℕ}
    (hu : u ∈ incNbrList x.G w) :
    x.psl.getD u 0 < x.G'.n ∧ x.phl.getD (x.psl.getD u 0) 0 = u := by
  have hwn : w < x.G.n := by
    have := h.indep.1 (List.mem_toFinset.mpr hw); simpa using this
  have hadj : x.G.adj.Adj w u := ((isAdjList_incNbrList h.simple) w hwn).2 u |>.mp hu
  refine h.psi u (incNbrList_lt h.simple.1 hu) fun huI => ?_
  exact h.indep.2 w (List.mem_toFinset.mpr hw) u (List.mem_toFinset.mpr huI) hadj

private lemma sl_join (W a b : ℕ) (G : Graph) (hG : G.IsValid)
    (ha : a = G.n + 1 + (G.m + G.m) + (G.m + G.m)) (T Z : List ℕ) :
    incAssn W (W + G.n + 1) (W + G.n + 1 + (G.m + G.m)) G * Assn.block (W + a) b *
        Assn.list (W + (a + b)) T * Assn.list (W + (a + b) + T.length) Z ≤
      Assn.block W (a + b + T.length + Z.length) := by
  subst ha
  have h1 := length_offsets G.n (incNbrList G)
  have h2 := length_targets_incNbrList hG
  have h3 := length_targets_incEidList hG
  have e : incAssn W (W + G.n + 1) (W + G.n + 1 + (G.m + G.m)) G =
      Assn.list W (offsets G.n (incNbrList G) ++ targets G.n (incNbrList G) ++
        targets G.n (incEidList G)) := by
    rw [incAssn_eq_lists, Assn.list_append, Assn.list_append, List.length_append, h1, h2]
    simp only [Nat.add_assoc]
  rw [e, Assn.block_add W (_ + b + T.length), Assn.block_add W (_ + b), Assn.block_add W _ b,
    show W + (G.n + 1 + (G.m + G.m) + (G.m + G.m) + b + T.length) =
      W + (G.n + 1 + (G.m + G.m) + (G.m + G.m) + b) + T.length by wr_omega]
  exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.list_le_block (by simp only [List.length_append, h1, h2, h3])) le_rfl)
    (Assn.list_le_block rfl)) (Assn.list_le_block rfl)

set_option maxHeartbeats 4000000 in
theorem smLift_meets {w : ℕ} {p : Program} {f prep out : ℕ}
    (hp : p.procs[f]? = some (smLift prep out))
    (hprep : Meets w p prep ((lfPrepSpec w).withCost fun x _ =>
      lfPrepCost x.G x.D x.G'.n x.Il.length))
    (hout : Meets w p out ((smOutSpec w).withCost fun x _ => smOutCost x)) :
    Meets w p f ((smLiftSpec w).withCost fun x _ =>
      smLiftCost x.G x.D x.G'.n x.Il.length) := by
  sep_enter x with hok hL hge hdd hW hob hKI hw1
  have hG := hok.simple.1
  have hIl : ∀ u ∈ x.Il, u < x.G.n := fun u hu => by
    have := hok.indep.1 (List.mem_toFinset.mpr hu); simpa using this
  have hIn : ∀ u ∈ x.Il, ∀ v ∈ incNbrList x.G u, x.psl.getD v 0 < x.G'.n :=
    fun u hu v hv => (hok.psi_nbr hu hv).1
  have hdeg := lfDegSum_le_start (incNbrList x.G) hok.nodup hIl
  rw [start_incNbrList_eq hG] at hdeg
  unfold smLiftZ at hW ⊢
  sep_apply list_replicate_split W (lfPrepZ x.G x.D x.G'.n x.Il.length) (x.D.k + 1)
  sep_step from (⟨x.G, x.G', x.D, x.psl, x.Il⟩ : LfPrepArg)
  subst htw
  rw [encode_eq_cons]
  sep_step
  rw [← encode_eq_cons]
  simp only [List.getElem_cons_zero] at hn
  subst hn
  -- the decomposition that `smOut` writes, and its properties
  have htw : ∀ i < x.Il.length, T.getD i 0 < x.D.k ∧
      x.G.nbrFinset (x.Il.getD i 0) ⊆ (x.D.bag (T.getD i 0)).image fun y => x.phl.getD y 0 := by
    intro i hi
    have hq := h_2 i hi
    have hw : x.Il.getD i 0 ∈ x.Il := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact ⟨hq.1, nbr_subset_image_of_query hG hok.elim hok.lean.1 hw
      (toFinset_incNbrList hok.simple (hIl _ hw)) (ψ := fun u => x.psl.getD u 0)
      (fun u hu => hok.psi_nbr hw hu) hq.2⟩
  have hspec := smallLiftTD_spec hG hok.indep hok.nodup hok.simp hok.elim
    (fun w hw => toFinset_incNbrList hok.simple (hIl w hw)) hok.lean htw
  have hEnc := smallLiftTD_encode x.phl (incNbrList x.G) x.Il T x.D
  have hLF := length_lfFlat_nil_ex x.phl x.Il x.D.bags
  have hLFe := lfFlat_nil_ex x.phl x.Il x.D.bags
  have hcl : (x.D.treeEdges.flatMap fun p => [p.1, p.2]).length =
      x.D.treeEdges.length + x.D.treeEdges.length := by
    have := length_encPairs x.D.treeEdges
    simp only [encPairs, List.length_cons] at this
    wr_omega
  have hsc := length_smCells (incNbrList x.G) x.Il
  have hlen : (smallLiftTD x.phl (incNbrList x.G) x.Il T x.D).encode.length =
      x.D.encode.length + (smCells (incNbrList x.G) x.Il).length + (x.Il.length + x.Il.length) := by
    have hEl : x.D.encode.length =
        (encLists x.D.bags).length + (encPairs x.D.treeEdges).length := by
      rw [show x.D.encode = encLists x.D.bags ++ encPairs x.D.treeEdges from rfl,
        List.length_append]
    have hP := length_encPairs x.D.treeEdges
    rw [hEnc, ← hLFe]
    simp only [List.length_append, List.length_singleton, hcl, length_smEdgeCells]
    wr_omega
  have hbl : ∀ b ∈ x.D.bags, ∀ y ∈ b, y < x.phl.length := fun b hb y hy => by
    rw [hok.len_phl]; exact TreeDecomp.bags_lt hok.lean.1 b hb y hy
  sep_apply incAssn_eq W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G
  rw [show W + lfPrepZ x.G x.D x.G'.n x.Il.length = W + lfPrepB x.G x.D x.G'.n + x.Il.length by
    unfold lfPrepZ; wr_omega]
  have hst := start_incNbrList_eq hG
  have hZ : lfPrepB x.G x.D x.G'.n = x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) +
      ((x.G.m + x.G.m) + tdLoadZ x.D x.G'.n) := rfl
  sep_step from (⟨x.phl, x.Il, x.D, x.G.n, incNbrList x.G, T, x.L⟩ : SmOutArg)
  sep_apply (incAssn_eq W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G).symm
  rw [hZ]
  sep_apply sl_join W (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m))
    ((x.G.m + x.G.m) + tdLoadZ x.D x.G'.n) x.G hG rfl T (List.replicate (x.D.k + 1) 0)
  rw [show x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + ((x.G.m + x.G.m) + tdLoadZ x.D x.G'.n) +
      T.length + (List.replicate (x.D.k + 1) 0).length =
    lfPrepZ x.G x.D x.G'.n x.Il.length + (x.D.k + 1) by
    simp only [lfPrepZ, hZ, List.length_replicate, h_1],
    show lfPrepZ x.G x.D x.G'.n x.Il.length + (x.D.k + 1) = smLiftZ x.G x.D x.G'.n x.Il.length
      from rfl]
  sep_step
  all_goals first
    | exact hspec.1
    | exact hspec.2.1
    -- adhesion bound from `smallLiftTD_spec`
    | exact hspec.2.2
    | exact hok.len_psl
    | exact hok.lean.1
    | exact hok.nodup
    | (unfold smOutCost smLiftCost lfPrepCost tdLoadCost incBuildCost; rw [hsc]; push_cast; wr_omega)

end MinorDecomp
