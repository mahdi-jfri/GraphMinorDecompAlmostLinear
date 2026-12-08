module

public import MinorDecomp.Lean.BodlShrinkOut
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.11 as a program

**Korhonen, Lemma 5.11** (`lem:leantdreducetotalsize`): given a graph `G` and a
`k`-lean tree decomposition `D` of `G`, one can find in time `O(‖G‖ + ‖D‖)` a `k`-lean tree
decomposition of `G` of size `O(k · |V(G)|)`.

The program `shrink` follows the proof of the paper. It roots the tree at node `0` and computes
the order `ord`, the parents and the first places `top` of Lemma 3.16 (`tdLoad`). A node other than
the root is unnecessary when its bag lies inside the bag of its parent. By `shNec_iff_hit`, node
`ord[i]` with `i ≠ 0` is necessary exactly when some vertex of its bag has first place `i`, so one
pass over the bags finds the necessary nodes (`shRid`). Contracting each unnecessary node into its
parent gives the decomposition `shrinkTD`: the bags of the necessary nodes, without repeats
(`shBags`), and an edge from each necessary node to the nearest necessary node above it
(`shEdges`).

The proof is for this exact decomposition: `shrinkTD_ok` checks the conditions `ShrinkOk`, and
then `ShrinkOk.isLean` and `ShrinkOk.encode_le` give that it is `k`-lean and has at most
`(k + 4)(n + 1)` words.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## The decomposition that `shrink` writes -/

/-- The test of `shRid` finds the necessary nodes. -/
lemma shQ_eq_nec {G : Graph} {D : TreeDecomp} {ord par top : List ℕ}
    (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par) (hC : CliqData G D ord top) :
    ∀ t ∈ ord, shQ ord (bagFn D.bags) top t = decide (shNec D par t) := by
  intro t ht
  have htk := hR.ord_lt t ht
  wr_set i := ord.idxOf t with hi
  have hik : i < D.k := hR.idxOf_lt ⟨t, htk⟩
  have hti : ord.getD i 0 = t := hR.getD_idxOf ⟨t, htk⟩
  by_cases hi0 : i = 0
  · have h0 : t = 0 := by rw [← hti, hi0]; exact hR.ord_zero
    have hn : shNec D par t := Or.inl h0
    simp only [shQ, ← hi, hi0, beq_self_eq_true, Bool.true_or, decide_eq_true hn]
  · have hq : shQ ord (bagFn D.bags) top t = shHit (bagFn D.bags t) top i := by
      simp only [shQ, ← hi, beq_eq_false_iff_ne.mpr hi0, Bool.false_or]
    rw [hq, Bool.eq_iff_iff, decide_eq_true_iff]
    have := shNec_iff_hit hD hR hC hik hi0
    rw [hti] at this
    exact this.symm

/-- The marks of `shRid` are its test. -/
lemma shMarked_shNfL {P : ℕ → Bool} {ord : List ℕ} {K t : ℕ} (htK : t < K)
    (hti : ord.idxOf t < K) : shMarked (shNfL P ord K K) t = P t := by
  rw [shMarked, shNfL_getD P K htK hti]
  cases P t <;> rfl

/-- The numbering, the marks and the bags of `shrink` meet `ShrinkOk`. -/
lemma shrinkTD_ok {G : Graph} {D : TreeDecomp} {ord par top : List ℕ}
    (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par) (hC : CliqData G D ord top) :
    ShrinkOk D ord par
      (fun t => (shRidRun (shQ ord (bagFn D.bags) top) par ord D.k D.k).2.getD t 0)
      (fun t => shKeep (bagFn D.bags t)) :=
  have hok := shRidRun_ok hR (shQ_eq_nec hD hR hC)
  ⟨hR, hok.1, hok.2, fun t _ => by rw [shKeep_toFinset]; rfl, fun t _ => shKeep_nodup _⟩

/-- The marked nodes are the necessary nodes. -/
lemma shMarked_filter {G : Graph} {D : TreeDecomp} {ord par top : List ℕ}
    (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par) (hC : CliqData G D ord top)
    (l : List ℕ) (hl : ∀ t ∈ l, t ∈ ord) :
    l.filter (shMarked (shNfL (shQ ord (bagFn D.bags) top) ord D.k D.k)) =
      l.filter fun t => decide (shNec D par t) := by
  apply List.filter_congr
  intro t ht
  have hto := hl t ht
  have htk := hR.ord_lt t hto
  rw [shMarked_shNfL htk (hR.idxOf_lt ⟨t, htk⟩), shQ_eq_nec hD hR hC t hto]

/-- **The words of `shrink`.** The number of necessary nodes, the words of `shBags`, and the edges
of `shEdges` together are the encoding of `shrinkTD`. -/
lemma shrinkTD_encode {G : Graph} {D : TreeDecomp} {ord par top : List ℕ}
    (hD : D.IsTreeDecomposition G) (hR : RootedOrder D ord par) (hC : CliqData G D ord top) :
    (shrinkTD D ord par
        (fun t => (shRidRun (shQ ord (bagFn D.bags) top) par ord D.k D.k).2.getD t 0)
        (fun t => shKeep (bagFn D.bags t))).encode =
      (shRidRun (shQ ord (bagFn D.bags) top) par ord D.k D.k).1 ::
        shBagsOut ord (bagFn D.bags) (shNfL (shQ ord (bagFn D.bags) top) ord D.k D.k) D.k ++
      encPairs (shEdgesOf ord par (shNfL (shQ ord (bagFn D.bags) top) ord D.k D.k)
        (shRidRun (shQ ord (bagFn D.bags) top) par ord D.k D.k).2 D.k) := by
  have hT := hD.2.2.1
  have hlen := hR.ord_len
  have htake : ord.take D.k = ord := List.take_of_length_le (by wr_omega)
  have hN : shNodes D ord par = ord.filter (shQ ord (bagFn D.bags) top) := by
    unfold shNodes
    exact List.filter_congr fun t ht => (shQ_eq_nec hD hR hC t ht).symm
  have hM := shMarked_filter hD hR hC ord fun t ht => ht
  have hMt := shMarked_filter hD hR hC (ord.drop 1) fun t ht => List.mem_of_mem_drop ht
  -- the tail of the necessary nodes is the necessary nodes after `ord[0]`
  have htail : (shNodes D ord par).tail = (ord.drop 1).filter fun t => decide (shNec D par t) := by
    obtain ⟨a, l, hal⟩ : ∃ a l, ord = a :: l :=
      List.exists_cons_of_length_pos (by rw [hlen]; exact RootedOrder.k_pos hT)
    have ha : a = 0 := by have := hR.ord_zero; rw [hal] at this; simpa using this
    subst ha
    have h0 : shNec D par 0 := Or.inl rfl
    simp [shNodes, hal, h0]
  rw [TreeDecomp.encode, encLists, shrinkTD, shRidRun_fst, htake, ← hN, shBagsOut, htake, hM,
    shEdgesOf, htake, hMt, ← htail, List.flatMap_map, List.length_map, List.cons_append]
  rfl

/-! ## The program -/

/-- **Lemma 5.11.** Read the decomposition at `dd` of a graph with `n` vertices, and write the
contracted decomposition at `ob`, using the work area at `W`. The result is its number of words. -/
wram_def shrink (tdl bga rid bags edges : ℕ) (dd, n, W, ob) {
  K := mem[dd]
  o := tdl(dd, n, W)
  bo := o + K + K + n
  bb := bo + K + 1
  s := bga(dd, K, bo, bb)
  nf := bb + s
  R := nf + K
  mk := R + K
  c := rid(o, o + K, bo, bb, o + K + K, K, nf, R)
  mem[ob] := c
  q := bags(o, bo, bb, mk, nf, K, ob + 1)
  e := edges(o, o + K, nf, R, K, ob + 1 + q)
  return 1 + q + e
}

/-- The size of the work area of `shrink`: that of `tdLoad`, then the bag arrays, the marks, the
numbers and the mark array of `shBag`. -/
def shZ (D : TreeDecomp) (n : ℕ) : ℕ :=
  tdLoadZ D n + (D.k + 1 + (encLists D.bags).length + D.k + D.k + n)

/-- The cost of `shrink`. -/
def shrinkCost (D : TreeDecomp) (n : ℕ) : ℕ := 800 * D.encode.length + 20 * n + 600

/-- Input of `shrink`: the graph, its `k`-lean decomposition, and the size of the output area. -/
structure ShrinkArg where
  G : Graph
  D : TreeDecomp
  k : ℕ
  L : ℕ

/-- **The spec of Lemma 5.11.** Pre: `D` is a `k`-lean tree decomposition of `G`, written at `dd`,
with an output area of at least `‖D‖` words. Post: a `k`-lean tree decomposition `D'` of `G` with at
most `(k + 4)(n + 1)` words is written at `ob`. -/
def shrinkSpec (w : ℕ) : Spec ShrinkArg where
  pre := fun x args => ⨆ (dd : ℕ) (W : ℕ) (ob : ℕ),
    ⌜args = [dd, x.G.n, W, ob] ∧ x.D.IsLean x.G x.k ∧ x.D.encode.length ≤ x.L ∧
      dd + x.D.encode.length < 2 ^ w ∧ W + shZ x.D x.G.n < 2 ^ w ∧ ob + x.L < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list dd x.D.encode * Assn.list W (List.replicate (shZ x.D x.G.n) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (dd : ℕ) (W : ℕ) (ob : ℕ) (D' : TreeDecomp),
    ⌜args = [dd, x.G.n, W, ob] ∧ r = D'.encode.length ∧ D'.IsLean x.G x.k ∧
      D'.encode.length ≤ (x.k + 4) * (x.G.n + 1)⌝ *
    Assn.list dd x.D.encode * Assn.block W (shZ x.D x.G.n) *
      Assn.list ob (D'.encode ++ List.replicate (x.L - D'.encode.length) 0)

private lemma sh_split (W A K n S s : ℕ) (hS : S ≤ s) :
    Assn.list W (List.replicate (A + (K + K + n) + (K + 1 + s + K + K + n)) 0) =
      Assn.list W (List.replicate (A + (K + K + n)) 0) *
      Assn.list (W + A + K + K + n) (List.replicate (K + 1) 0) *
      Assn.list (W + A + K + K + n + K + 1) (List.replicate S 0) *
      Assn.list (W + A + K + K + n + K + 1 + S) (List.replicate (s - S) 0) *
      Assn.list (W + A + K + K + n + K + 1 + s) (List.replicate K 0) *
      Assn.list (W + A + K + K + n + K + 1 + s + K) (List.replicate K 0) *
      Assn.list (W + A + K + K + n + K + 1 + s + K + K) (List.replicate n 0) := by
  rw [show A + (K + K + n) + (K + 1 + s + K + K + n) =
      A + (K + K + n) + (K + 1) + S + (s - S) + K + K + n by wr_omega,
    list_replicate_split W (A + (K + K + n) + (K + 1) + S + (s - S) + K + K) n,
    list_replicate_split W (A + (K + K + n) + (K + 1) + S + (s - S) + K) K,
    list_replicate_split W (A + (K + K + n) + (K + 1) + S + (s - S)) K,
    list_replicate_split W (A + (K + K + n) + (K + 1) + S) (s - S),
    list_replicate_split W (A + (K + K + n) + (K + 1)) S,
    list_replicate_split W (A + (K + K + n)) (K + 1),
    show W + (A + (K + K + n) + (K + 1) + S + (s - S) + K + K) =
      W + A + K + K + n + K + 1 + s + K + K by wr_omega,
    show W + (A + (K + K + n) + (K + 1) + S + (s - S) + K) =
      W + A + K + K + n + K + 1 + s + K by wr_omega,
    show W + (A + (K + K + n) + (K + 1) + S + (s - S)) = W + A + K + K + n + K + 1 + s by wr_omega,
    show W + (A + (K + K + n) + (K + 1) + S) = W + A + K + K + n + K + 1 + S by wr_omega,
    show W + (A + (K + K + n) + (K + 1)) = W + A + K + K + n + K + 1 by wr_omega,
    show W + (A + (K + K + n)) = W + A + K + K + n by wr_omega]

private lemma sh_block_merge {a b n m : ℕ} (h : b = a + n) :
    Assn.block a n * Assn.block b m = Assn.block a (n + m) := by
  subst h; rw [Assn.block_add]

private lemma sh_join (W A K n S s : ℕ) (hS : S ≤ s) (l1 l2 l3 l4 l5 l7 l8 : List ℕ)
    (h1 : l1.length = K) (h2 : l2.length = K) (h3 : l3.length = n) (h4 : l4.length = K + 1)
    (h5 : l5.length = S) (h7 : l7.length = K) (h8 : l8.length = K) :
    Assn.block W A * Assn.list (W + A) l1 * Assn.list (W + A + K) l2 *
        Assn.list (W + A + K + K) l3 * Assn.list (W + A + K + K + n) l4 *
        Assn.list (W + A + K + K + n + K + 1) l5 *
        Assn.list (W + A + K + K + n + K + 1 + S) (List.replicate (s - S) 0) *
        Assn.list (W + A + K + K + n + K + 1 + s) l7 *
        Assn.list (W + A + K + K + n + K + 1 + s + K) l8 *
        Assn.list (W + A + K + K + n + K + 1 + s + K + K) (List.replicate n 0) ≤
      Assn.block W (A + (K + K + n) + (K + 1 + s + K + K + n)) := by
  calc _ ≤ Assn.block W A * Assn.block (W + A) K * Assn.block (W + A + K) K *
        Assn.block (W + A + K + K) n * Assn.block (W + A + K + K + n) (K + 1) *
        Assn.block (W + A + K + K + n + K + 1) S *
        Assn.block (W + A + K + K + n + K + 1 + S) (s - S) *
        Assn.block (W + A + K + K + n + K + 1 + s) K *
        Assn.block (W + A + K + K + n + K + 1 + s + K) K *
        Assn.block (W + A + K + K + n + K + 1 + s + K + K) n := by
        refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
          (Assn.list_le_block h1)) (Assn.list_le_block h2)) (Assn.list_le_block h3))
          (Assn.list_le_block h4)) (Assn.list_le_block h5))
          (Assn.list_le_block (List.length_replicate ..))) (Assn.list_le_block h7))
          (Assn.list_le_block h8)) (Assn.list_le_block (List.length_replicate ..))
    _ = _ := by
        rw [sh_block_merge rfl, sh_block_merge (by wr_omega), sh_block_merge (by wr_omega),
          sh_block_merge (by wr_omega), sh_block_merge (by wr_omega), sh_block_merge (by wr_omega),
          sh_block_merge (by wr_omega), sh_block_merge (by wr_omega), sh_block_merge (by wr_omega)]
        congr 1
        wr_omega

lemma sh_length_filter_flatMap_le (l : List ℕ) (p : ℕ → Bool) (f : ℕ → List ℕ) (g : ℕ → ℕ)
    (hfg : ∀ t ∈ l, (f t).length ≤ g t) : ((l.filter p).flatMap f).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := hfg a (List.mem_cons_self ..)
    have ih' := ih fun t ht => hfg t (List.mem_cons_of_mem _ ht)
    rw [List.filter_cons]
    split <;> simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] <;>
      wr_omega

lemma sh_par_lt {D : TreeDecomp} {ord par : List ℕ} (hR : RootedOrder D ord par) :
    ∀ t ∈ par, t < D.k := by
  intro t ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hjk : j < D.k := hR.par_len ▸ hj
  have := hR.par_lt ⟨j, hjk⟩
  rwa [List.getD_eq_getElem _ _ hj] at this

lemma sh_sum_map_succ (l : List ℕ) (g : ℕ → ℕ) :
    (l.map fun t => g t + 1).sum = (l.map g).sum + l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; wr_omega

private lemma sh_out_join (ob c L1 : ℕ) (BO EP : List ℕ) (h : BO.length + EP.length ≤ L1) :
    Assn.list ob ((List.replicate 1 0).set 0 c) * Assn.list (ob + 1) BO *
        Assn.list (ob + 1 + BO.length) (EP ++ List.replicate (L1 - BO.length - EP.length) 0) =
      Assn.list ob ((c :: BO ++ EP) ++ List.replicate (1 + L1 - (c :: BO ++ EP).length) 0) := by
  rw [Assn.list_append ob (c :: BO ++ EP), Assn.list_append ob (c :: BO),
    Assn.list_append (ob + 1 + BO.length) EP]
  simp only [List.length_cons, List.length_append]
  rw [show ob + (BO.length + 1) = ob + 1 + BO.length by wr_omega,
    show ob + (BO.length + 1 + EP.length) = ob + 1 + BO.length + EP.length by wr_omega,
    show 1 + L1 - (BO.length + 1 + EP.length) = L1 - BO.length - EP.length by wr_omega,
    show (List.replicate 1 0).set 0 c = [c] from rfl,
    show c :: BO = [c] ++ BO from rfl, Assn.list_append ob [c] BO, List.length_singleton]
  simp only [mul_assoc]

set_option maxHeartbeats 8000000 in
theorem shrink_meets {w : ℕ} {p : Program} {f tdl bga rid bags edges : ℕ}
    (hp : p.procs[f]? = some (shrink tdl bga rid bags edges))
    (htdl : Meets w p tdl ((tdLoadSpec w).withCost fun x _ => tdLoadCost x.2 x.1.n))
    (hba : Meets w p bga ((tdBagArrSpec w).withCost fun x _ =>
      60 * (encLists x.1).length + 30))
    (hrid : Meets w p rid ((shRidSpec w).withCost fun x _ => shRidCost x))
    (hbags : Meets w p bags ((shBagsSpec w).withCost fun x _ => shBagsCost x))
    (hedges : Meets w p edges ((shEdgesSpec w).withCost fun x _ => 70 * x.K + 30)) :
    Meets w p f ((shrinkSpec w).withCost fun x _ => shrinkCost x.D x.G.n) := by
  sep_enter x with hlean hLd hdd hW hob hw1
  have hD := hlean.1
  have hT := hD.2.2.1
  have fK0 := RootedOrder.k_pos hT
  have fKb : x.D.k = x.D.bags.length := rfl
  have fEn : x.D.encode = encLists x.D.bags ++ encPairs x.D.treeEdges := rfl
  have fEl : (encLists x.D.bags).length = 1 + (x.D.bags.flatMap encList).length := by
    simp [encLists]; wr_omega
  have fSK := start_bagFn_take x.D.bags (le_refl x.D.bags.length)
  rw [List.take_length] at fSK
  have fSK' : start (bagFn x.D.bags) x.D.k + x.D.k = (List.flatMap encList x.D.bags).length := fSK
  have fPl := length_encPairs x.D.treeEdges
  have fm := TreeDecomp.treeEdges_length_succ hD
  have fELen : x.D.encode.length = (encLists x.D.bags).length + (encPairs x.D.treeEdges).length := by
    rw [fEn, List.length_append]
  have fSs : start (bagFn x.D.bags) x.D.k ≤ (encLists x.D.bags).length := by
    rw [fKb]; wr_omega
  -- split the work area and the output area
  rw [show shZ x.D x.G.n = tdLoadA x.D + (x.D.k + x.D.k + x.G.n) +
    (x.D.k + 1 + (encLists x.D.bags).length + x.D.k + x.D.k + x.G.n) from rfl]
  sep_apply sh_split W (tdLoadA x.D) x.D.k x.G.n (start (bagFn x.D.bags) x.D.k)
    (encLists x.D.bags).length fSs
  rw [show tdLoadA x.D + (x.D.k + x.D.k + x.G.n) = tdLoadZ x.D x.G.n from rfl]
  obtain ⟨L1, fL1⟩ : ∃ L1, x.L = 1 + L1 := ⟨x.L - 1, by wr_omega⟩
  rw [fL1]
  sep_apply list_replicate_split ob 1 L1
  -- `K := mem[dd]`
  have fK0' : ∀ h, x.D.encode[0]'h = x.D.k := fun h => by
    simp [TreeDecomp.encode, encLists]; rfl
  sep_step
  rw [fK0'] at hK
  subst hK
  -- `tdLoad`
  sep_step from ((x.G, x.D) : Graph × TreeDecomp)
  subst ho
  have hR := h_1
  have hC := h_2
  have fBn : ∀ t < x.D.k, ∀ v ∈ bagFn x.D.bags t, v < x.G.n := fun t ht v hv =>
    hD.2.2.2.2.1 ⟨t, ht⟩ v (List.mem_toFinset.mpr hv)
  have fBT : ∀ t < x.D.k, ∀ v ∈ bagFn x.D.bags t, v < top.length := fun t ht v hv => by
    rw [hC.len_top]; exact fBn t ht v hv
  have fpK := sh_par_lt hR
  have fsum := hR.sum_map_eq_start (bagFn x.D.bags)
  have fsum1 := sh_sum_map_succ ord fun t => (bagFn x.D.bags t).length
  rw [fsum, hR.ord_len] at fsum1
  have fBO : (shBagsOut ord (bagFn x.D.bags)
      (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k) x.D.k).length ≤
      start (bagFn x.D.bags) x.D.k + x.D.k := by
    rw [← fsum1, shBagsOut, List.take_of_length_le (by rw [hR.ord_len])]
    refine sh_length_filter_flatMap_le _ _ _ _ fun t _ => ?_
    rw [encList, List.length_cons]
    have := length_shKeep_le (bagFn x.D.bags t)
    wr_omega
  have fRl := length_shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k
  have fNl := length_shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k
  have fEP := length_encPairs (shEdgesOf ord par (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k
    x.D.k) (shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k).2 x.D.k)
  have fEPl := length_shEdgesOf_le ord par (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k
    x.D.k) (shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k).2 x.D.k
  have hok := shrinkTD_ok hD hR hC
  have henc := shrinkTD_encode hD hR hC
  -- the bag arrays
  sep_step
  sep_step
  rw [fEn, fKb]
  sep_step from ((x.D.bags, encPairs x.D.treeEdges) : List (List ℕ) × List ℕ)
  rw [← fEn, ← fKb]
  subst hs
  sep_step
  sep_step
  sep_step
  -- the numbers
  sep_step from (⟨x.D.k, ord, par, bagFn x.D.bags, top⟩ : ShRidIn)
  subst hc
  sep_step
  -- the bags
  sep_step from (⟨x.D.k, ord, par, bagFn x.D.bags, x.G.n,
    shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k,
    (shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k).2, L1⟩ : ShOutIn)
  subst hq
  sep_apply Assn.list_append (ob + 1) (shBagsOut ord (bagFn x.D.bags)
    (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k) x.D.k)
  -- the edges
  sep_step from (⟨x.D.k, ord, par, bagFn x.D.bags, x.G.n,
    shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k,
    (shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k).2,
    L1 - (shBagsOut ord (bagFn x.D.bags)
      (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k) x.D.k).length⟩ : ShOutIn)
  subst he
  -- put the pieces together
  sep_apply sh_out_join ob (shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k).1 L1
    (shBagsOut ord (bagFn x.D.bags)
      (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k) x.D.k)
    (encPairs (shEdgesOf ord par (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k)
      (shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k).2 x.D.k)) (by wr_omega)
  rw [← henc, ← fL1]
  sep_apply (adj_eq (W + tdLoadA x.D + x.D.k + x.D.k + x.G.n)
    (W + tdLoadA x.D + x.D.k + x.D.k + x.G.n + x.D.k + 1) x.D.k (bagFn x.D.bags)).symm
  sep_apply sh_join W (tdLoadA x.D) x.D.k x.G.n (start (bagFn x.D.bags) x.D.k)
    (encLists x.D.bags).length fSs ord par top (offsets x.D.k (bagFn x.D.bags))
    (targets x.D.k (bagFn x.D.bags)) (shNfL (shQ ord (bagFn x.D.bags) top) ord x.D.k x.D.k)
    (shRidRun (shQ ord (bagFn x.D.bags) top) par ord x.D.k x.D.k).2 hR.ord_len hR.par_len
    hC.len_top (length_offsets _ _) (length_targets _ _) fNl fRl
  rw [show tdLoadA x.D + (x.D.k + x.D.k + x.G.n) +
      (x.D.k + 1 + (encLists x.D.bags).length + x.D.k + x.D.k + x.G.n) = shZ x.D x.G.n from rfl]
  sep_step
  all_goals first
    | exact hok.isLean hlean
    | exact hok.encode_le hlean
    | exact hR.ord_nodup
    | exact hR.ord_len
    | exact hR.par_len
    | exact hR.ord_lt
    | wr_omega
    | (unfold shZ at hW; wr_omega)
    | (unfold shZ tdLoadZ at hW; wr_omega)
    | (rw [henc]; simp only [List.length_cons, List.length_append]; wr_omega)
    | (simp only [shrinkCost, tdLoadCost, shRidCost, shBagsCost]; rw [fsum]; push_cast; wr_omega)

end MinorDecomp
