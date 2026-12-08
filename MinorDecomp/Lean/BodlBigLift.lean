module

public import MinorDecomp.Lean.BodlBigOut
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.5 as a program

**Korhonen, Lemma 5.5** (`lem:bodlputbacksimplbigdeg`): given a graph `G`, an
independent set `I` of `I_k`-simplicial vertices of degree `≥ k`, and a `k`-lean tree
decomposition `D` of `G * I`, one can find in `O(‖G‖ + ‖D‖)` time a `(k, k)`-unbreakable tree
decomposition of `G` with adhesion size `< k`.

The paper's proof puts each `w ∈ I` into the bag of a node of `D` whose bag holds `N(w)`, found with
the data structure of Lemma 3.16. `bgLift` does this: `lfPrep` builds the incidence lists of `G`,
loads `D` into the structure of Lemma 3.16 and asks the queries, and then `bgOut` writes the new
decomposition `bigLiftTD φ (bgEx I T K) D`. Its correctness is `bigLiftTD_spec`.

As for Lemma 5.4, the graph `G * I` is given by the map `φ = phl[·]` from its vertices to those of
`G` and by the map `ψ = psl[·]` back, on the vertices of `G` outside `I`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The new decomposition is at most `2|I|` words longer than `D`: each `w ∈ I` adds one word to
one bag, and the number of nodes and the tree edges stay. -/
lemma length_bigLiftTD_bgEx_le (phl Il T : List ℕ) (D : TreeDecomp)
    (hTk : ∀ i < T.length, T.getD i 0 < D.k) :
    (bigLiftTD phl (bgEx Il T D.k) D).encode.length ≤ D.encode.length + T.length + T.length := by
  have hHv := bgH_isValid hTk
  have hLFl := length_lfFlat phl Il (incEidList (bgH T D.k)) D.bags (le_refl _)
  rw [List.take_length] at hLFl
  have hst : start (incEidList (bgH T D.k)) D.bags.length ≤ T.length + T.length := by
    have h1 := start_mono (incEidList (bgH T D.k)) (show D.bags.length ≤ D.k + 1 by
      rw [show D.k = D.bags.length from rfl]; wr_omega)
    have h2 : start (incEidList (bgH T D.k)) (D.k + 1) = T.length + T.length := by
      rw [start_incEidList_eq, show D.k + 1 = (bgH T D.k).n from rfl,
        start_incNbrList_eq hHv, bgH_m]
    wr_omega
  have hEl : D.encode.length = (encLists D.bags).length + (encPairs D.treeEdges).length := by
    rw [show D.encode = encLists D.bags ++ encPairs D.treeEdges from rfl, List.length_append]
  have hEl2 : (encLists D.bags).length = 1 + (D.bags.flatMap encList).length := by
    simp [encLists]; wr_omega
  rw [bigLiftTD_encode]
  simp only [List.length_append, List.length_singleton]
  wr_omega

/-- The size of the work area of `bgLift`. -/
def bgLiftZ (G : Graph) (D : TreeDecomp) (n' KI : ℕ) : ℕ := lfPrepZ G D n' KI + bgOutZ D.k KI

/-- The cost of `bgLift`: linear in `‖G‖`, in `|D.encode|`, in `|V(G * I)|` and in `|I|`. -/
def bgLiftCost (G : Graph) (D : TreeDecomp) (n' KI : ℕ) : ℕ :=
  400 * G.m + 40 * G.n + 650 * D.encode.length + 20 * n' + 700 * KI + 1300

/-- **Korhonen, Lemma 5.5.** The graph `G` at `ge`, the maps `ψ` at `ps` and `φ` at `ph`, the
decomposition `D` of `G * I` (with `n2` vertices) at `dd`, and the `KI` vertices of `I` at `pI`.
The new decomposition is written at `ob`; the result is its length. -/
wram_def bgLift (prep out : ℕ) (ge, ps, ph, dd, n2, pI, KI, W, ob) {
  tw := prep(ge, ps, dd, n2, pI, KI, W)
  r := out(ph, dd, pI, KI, tw, tw + KI, ob)
  return r
}

/-- The argument of `bgLift`: the graph `G`, the graph `G' = G * I` with the maps `φ = phl[·]` and
`ψ = psl[·]`, the list `Il` of the vertices of `I`, the integer `k`, the decomposition `D` of `G'`,
and the size `L` of the output area. -/
structure BgLiftArg where
  G : Graph
  G' : Graph
  phl : List ℕ
  psl : List ℕ
  Il : List ℕ
  k : ℕ
  D : TreeDecomp
  L : ℕ

/-- The facts that `bgLift` needs: `I` is an independent set of `I_k`-simplicial vertices of degree
`≥ k`, `G'` with `φ` is `G * I`, `ψ` maps back, and `D` is a `k`-lean tree decomposition of `G'`. -/
structure BgLiftArg.Ok (x : BgLiftArg) : Prop where
  simple : x.G.IsSimple
  nodup : x.Il.Nodup
  indep : x.G.IsIndepSet x.Il.toFinset
  simp : ∀ w ∈ x.Il, x.G.IsIkSimplicial x.k w ∧ x.k ≤ (x.G.nbrFinset w).card
  elim : x.G.IsElimIndep x.Il.toFinset x.G' (fun y => x.phl.getD y 0)
  lean : x.D.IsLean x.G' x.k
  len_phl : x.phl.length = x.G'.n
  len_psl : x.psl.length = x.G.n
  psi : ∀ v < x.G.n, v ∉ x.Il → x.psl.getD v 0 < x.G'.n ∧ x.phl.getD (x.psl.getD v 0) 0 = v

/-- The spec of `bgLift` (Lemma 5.5). Post: a `(k, k)`-unbreakable tree decomposition `D'` of `G`
with adhesion size `< k`, written at `ob`, with `|D'.encode| ≤ |D.encode| + 2|I|`. -/
def bgLiftSpec (w : ℕ) : Spec BgLiftArg where
  pre := fun x args => ⨆ (ge : ℕ) (ps : ℕ) (ph : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [ge, ps, ph, dd, x.G'.n, pI, x.Il.length, W, ob] ∧ x.Ok ∧
      x.D.encode.length + 2 * x.Il.length ≤ x.L ∧ ge + 1 + 1 < 2 ^ w ∧
      dd + x.D.encode.length < 2 ^ w ∧ W + bgLiftZ x.G x.D x.G'.n x.Il.length < 2 ^ w ∧
      ob + x.L < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list ph x.phl * Assn.list dd x.D.encode *
      Assn.list pI x.Il * Assn.list W (List.replicate (bgLiftZ x.G x.D x.G'.n x.Il.length) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ge : ℕ) (ps : ℕ) (ph : ℕ) (dd : ℕ) (pI : ℕ) (W : ℕ) (ob : ℕ)
      (D' : TreeDecomp),
    ⌜args = [ge, ps, ph, dd, x.G'.n, pI, x.Il.length, W, ob] ∧ r = D'.encode.length ∧
      D'.IsTreeDecomposition x.G ∧ D'.IsUnbreakable x.G x.k x.k ∧
      (∀ s t : Fin D'.k, D'.tree.Adj s t → (D'.bag s ∩ D'.bag t).card < x.k) ∧
      D'.encode.length ≤ x.D.encode.length + 2 * x.Il.length⌝ *
    Assn.list ge x.G.encode * Assn.list ps x.psl * Assn.list ph x.phl * Assn.list dd x.D.encode *
      Assn.list pI x.Il * Assn.block W (bgLiftZ x.G x.D x.G'.n x.Il.length) *
      Assn.list ob (D'.encode ++ List.replicate (x.L - D'.encode.length) 0)

/-- The neighbours of a vertex of `I` lie outside `I`, so `ψ` maps them to `G * I`. -/
lemma BgLiftArg.Ok.psi_nbr {x : BgLiftArg} (h : x.Ok) {w : ℕ} (hw : w ∈ x.Il) {u : ℕ}
    (hu : u ∈ incNbrList x.G w) :
    x.psl.getD u 0 < x.G'.n ∧ x.phl.getD (x.psl.getD u 0) 0 = u := by
  have hwn : w < x.G.n := by
    have := h.indep.1 (List.mem_toFinset.mpr hw); simpa using this
  have hadj : x.G.adj.Adj w u := ((isAdjList_incNbrList h.simple) w hwn).2 u |>.mp hu
  refine h.psi u (incNbrList_lt h.simple.1 hu) fun huI => ?_
  exact h.indep.2 w (List.mem_toFinset.mpr hw) u (List.mem_toFinset.mpr huI) hadj

private lemma bl_join (W a b : ℕ) (G : Graph) (hG : G.IsValid)
    (ha : a = G.n + 1 + (G.m + G.m) + (G.m + G.m)) (T : List ℕ) (c : ℕ) :
    incAssn W (W + G.n + 1) (W + G.n + 1 + (G.m + G.m)) G * Assn.block (W + a) b *
        Assn.list (W + (a + b)) T * Assn.block (W + (a + b) + T.length) c ≤
      Assn.block W (a + b + T.length + c) := by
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
    (Assn.list_le_block rfl)) le_rfl

set_option maxHeartbeats 4000000 in
theorem bgLift_meets {w : ℕ} {p : Program} {f prep out : ℕ}
    (hp : p.procs[f]? = some (bgLift prep out))
    (hprep : Meets w p prep ((lfPrepSpec w).withCost fun x _ =>
      lfPrepCost x.G x.D x.G'.n x.Il.length))
    (hout : Meets w p out ((bgOutSpec w).withCost fun x _ => bgOutCost x.D x.Il.length)) :
    Meets w p f ((bgLiftSpec w).withCost fun x _ =>
      bgLiftCost x.G x.D x.G'.n x.Il.length) := by
  sep_enter x with hok hL hge hdd hW hob hw1
  have hG := hok.simple.1
  have hIl : ∀ u ∈ x.Il, u < x.G.n := fun u hu => by
    have := hok.indep.1 (List.mem_toFinset.mpr hu); simpa using this
  have hIn : ∀ u ∈ x.Il, ∀ v ∈ incNbrList x.G u, x.psl.getD v 0 < x.G'.n :=
    fun u hu v hv => (hok.psi_nbr hu hv).1
  unfold bgLiftZ at hW ⊢
  sep_apply list_replicate_split W (lfPrepZ x.G x.D x.G'.n x.Il.length) (bgOutZ x.D.k x.Il.length)
  sep_step from (⟨x.G, x.G', x.D, x.psl, x.Il⟩ : LfPrepArg)
  subst htw
  -- the decomposition that `bgOut` writes, and its properties
  have hTk : ∀ i < T.length, T.getD i 0 < x.D.k := fun i hi => (h_2 i (by wr_omega)).1
  have hpar : ∀ v ∈ x.Il, T.getD (x.Il.idxOf v) 0 < x.D.k ∧
      x.G.nbrFinset v ⊆ (x.D.bag (T.getD (x.Il.idxOf v) 0)).image fun y => x.phl.getD y 0 := by
    intro v hv
    have hi := List.idxOf_lt_length_of_mem hv
    have hq := h_2 _ hi
    have hvi : x.Il.getD (x.Il.idxOf v) 0 = v := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
    rw [hvi] at hq
    exact ⟨hq.1, nbr_subset_image_of_query hG hok.elim hok.lean.1 hv
      (toFinset_incNbrList hok.simple (hIl _ hv)) (ψ := fun u => x.psl.getD u 0)
      (fun u hu => hok.psi_nbr hv hu) hq.2⟩
  have hex : ∀ t < x.D.k, ∀ v, v ∈ bgEx x.Il T x.D.k t ↔
      v ∈ x.Il ∧ T.getD (x.Il.idxOf v) 0 = t :=
    fun t ht v => mem_bgEx ht h_1 hok.nodup v
  have hspec := bigLiftTD_spec hG hok.indep hok.simp hok.elim hok.lean hpar hex
  have hlen := length_bigLiftTD_bgEx_le x.phl x.Il T x.D hTk
  have hbl : ∀ b ∈ x.D.bags, ∀ y ∈ b, y < x.phl.length := fun b hb y hy => by
    rw [hok.len_phl]; exact TreeDecomp.bags_lt hok.lean.1 b hb y hy
  rw [show W + lfPrepZ x.G x.D x.G'.n x.Il.length = W + lfPrepB x.G x.D x.G'.n + x.Il.length by
    unfold lfPrepZ; wr_omega]
  have hZ : lfPrepB x.G x.D x.G'.n = x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) +
      ((x.G.m + x.G.m) + tdLoadZ x.D x.G'.n) := rfl
  have hKe : x.D.k ≤ x.D.encode.length := by
    have h1 := length_le_flatMap_encList x.D.bags
    have h2 : x.D.encode = encLists x.D.bags ++ encPairs x.D.treeEdges := rfl
    rw [h2, List.length_append]
    simp only [encLists, List.length_cons]
    rw [show x.D.k = x.D.bags.length from rfl]
    wr_omega
  sep_step from (⟨x.phl, x.Il, x.D, T, x.L⟩ : BgOutArg)
  rw [hZ]
  sep_apply bl_join W (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m))
    ((x.G.m + x.G.m) + tdLoadZ x.D x.G'.n) x.G hG rfl T (bgOutZ x.D.k x.Il.length)
  rw [show x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + ((x.G.m + x.G.m) + tdLoadZ x.D x.G'.n) +
      T.length + bgOutZ x.D.k x.Il.length =
    lfPrepZ x.G x.D x.G'.n x.Il.length + bgOutZ x.D.k x.Il.length by
    simp only [lfPrepZ, hZ, h_1],
    show lfPrepZ x.G x.D x.G'.n x.Il.length + bgOutZ x.D.k x.Il.length =
      bgLiftZ x.G x.D x.G'.n x.Il.length from rfl]
  sep_step
  all_goals first
    | exact hspec.1
    | exact hspec.2.1
    | exact hok.len_psl
    | exact hok.lean.1
    | exact hok.nodup
    | wr_omega
    | (unfold lfPrepZ at hW; wr_omega)
    | (unfold bgOutCost bgLiftCost lfPrepCost tdLoadCost incBuildCost; push_cast; wr_omega)

end MinorDecomp
