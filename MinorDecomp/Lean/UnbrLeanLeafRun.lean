module

public import MinorDecomp.Lean.UnbrLeanLeafPrep
public import MinorDecomp.Lean.UnbrLeanMergeTD
import MinorDecomp.Lean.Bodlaender
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# One leaf of Main Lemma 4.9

For leaf `i` of the star decomposition of Lemma 15.12, with the leaf list `Y`, Main Lemma 4.9 runs
Lemma 15.13 on the graph `mlLeafGraph N Y R` of the leaf. Here `R` is the root bag. The result
`D` is a `k`-lean tree decomposition of the leaf graph. Its root node `r` is the last node whose
bag holds the adhesion `Y ∩ R` (as positions, `mlAdh Y R`).

`mlLeafOK_of_lean` proves the facts on the entry `(Y, D.sorted |Y|, r)` that `mergeTD_isLean`
needs (Lemma 15.8). `mlLeafRun` is the program for one leaf. Its cost does not depend on `n`: a
leaf has fewer than `s` vertices.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The facts on one entry -/

/-- The facts on the entry `L = (Y, D, r)` of a leaf with list `Y` that Lemma 15.8
(`mergeTD_isLean`) needs: `D` is `k`-lean for the leaf graph, `r` is a node, and the bag of `r`
holds the adhesion `Y ∩ R`. -/
def MlLeafOK (N : ℕ → List ℕ) (k : ℕ) (R : Finset ℕ) (Y : List ℕ)
    (L : List ℕ × TreeDecomp × ℕ) : Prop :=
  L.1 = Y ∧ L.2.1.IsLean (mlLeafGraph N Y R) k ∧ L.2.2 < L.2.1.k ∧
    Y.toFinset ∩ R ⊆ (L.2.1.bag L.2.2).image fun u => Y.getD u 0

lemma TreeDecomp.IsTreeDecomposition.k_pos {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) : 0 < D.k :=
  Fin.pos_iff_nonempty.mpr hD.2.2.1.1.nonempty

/-- The adhesion `mlAdh Y R` is a clique of the leaf graph: two of its positions have their
vertices in `R`, so they pass `mlTest`. -/
lemma mlAdh_clique {N : ℕ → List ℕ} {Y : List ℕ} {R : Finset ℕ} :
    ∀ u ∈ mlAdh Y R, ∀ v ∈ mlAdh Y R, u ≠ v → (mlLeafGraph N Y R).adj.Adj u v := by
  intro u hu v hv huv
  simp only [mlAdh, Finset.mem_filter, Finset.mem_range] at hu hv
  have ht : ∀ a b, Y.getD a 0 ∈ R → Y.getD b 0 ∈ R → mlTest N Y R a b = true := by
    intro a b ha hb
    unfold mlTest
    rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true hb)]
  rw [mlLeafGraph_adj]
  refine ⟨huv, hu.1, hv.1, ?_⟩
  split_ifs
  · exact ht u v hu.2 hv.2
  · exact ht v u hv.2 hu.2

/-- **The entry of a leaf** (for Lemma 15.8): the run of Lemma 15.13 on the leaf graph, sorted,
with the last node whose bag holds the adhesion. -/
theorem mlLeafOK_of_lean {N : ℕ → List ℕ} {k : ℕ} {R : Finset ℕ} {Y : List ℕ} {D : TreeDecomp}
    (hD : D.IsLean (mlLeafGraph N Y R) k) :
    MlLeafOK N k R Y (Y, D.sorted Y.length, mlLastGood D (mlAdh Y R) Y.length D.k) := by
  have hk := hD.1.k_pos
  have hsub : mlAdh Y R ⊆ Finset.range (mlLeafGraph N Y R).n := Finset.filter_subset _ _
  obtain ⟨t, ht⟩ := hD.1.exists_bag_containing_clique hsub mlAdh_clique
  have hgood : mlGoodTo D (mlAdh Y R) (mlLastGood D (mlAdh Y R) Y.length D.k) Y.length :=
    mlLastGood_good D _ _ D.k ⟨t, t.2, fun u _ hu => ht hu⟩
  have hlt := mlLastGood_lt D (mlAdh Y R) Y.length D.k hk
  refine ⟨rfl, TreeDecomp.sorted_isLean hD, by rw [TreeDecomp.sorted_k]; exact hlt, ?_⟩
  intro v hv
  rw [Finset.mem_inter, List.mem_toFinset] at hv
  obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hv.1
  have huA : u ∈ mlAdh Y R := by
    simp only [mlAdh, Finset.mem_filter, Finset.mem_range]
    exact ⟨hu, by rw [List.getD_eq_getElem _ _ hu]; exact hv.2⟩
  simp only
  rw [TreeDecomp.sorted_bag D _ hlt]
  exact Finset.mem_image.mpr ⟨u, Finset.mem_inter.mpr ⟨hgood u hu huA, Finset.mem_range.mpr hu⟩,
    List.getD_eq_getElem _ _ hu⟩

/-- The bags of the entry, as `mlRun` writes them. -/
lemma flatMap_mgBags (D : TreeDecomp) (Y : List ℕ) (r : ℕ) :
    (mgBags (Y, D.sorted Y.length, r)).flatMap encList = mlBagsPre D Y.length Y D.k := by
  simp [mgBags, TreeDecomp.sorted, mlBagsPre, mlBag, List.flatMap_map]

/-- The tree edges of the entry with the edge to the root, moved by `o`. -/
def mlEntryEdges (o : ℕ) (L : List ℕ × TreeDecomp × ℕ) : List (ℕ × ℕ) :=
  (0, o + L.2.2) :: L.2.1.treeEdges.map fun e => (o + e.1, o + e.2)

lemma edgeCells_mlEntryEdges (o : ℕ) (D : TreeDecomp) (n : ℕ) (Y : List ℕ) (r : ℕ) :
    edgeCells (mlEntryEdges o (Y, D.sorted n, r)) =
      [0, o + r] ++ mlEdgeCells o (mlEdgesPre D D.k) := by
  rw [mlEdgesPre_k D n]
  simp [mlEntryEdges, edgeCells, mlEdgeCells, List.flatMap_map]

lemma mergeEdges_append (L : List ℕ × TreeDecomp × ℕ) :
    ∀ (Ls : List (List ℕ × TreeDecomp × ℕ)) (o : ℕ),
      mergeEdges (Ls ++ [L]) o = mergeEdges Ls o ++ mlEntryEdges (o + (mgKs Ls).sum) L
  | [], o => by simp [mergeEdges, mlEntryEdges, mgKs]
  | L' :: Ls, o => by
    simp only [List.cons_append, mergeEdges, mergeEdges_append L Ls (o + L'.2.1.k),
      List.append_assoc]
    rw [show (mgKs (L' :: Ls)).sum = L'.2.1.k + (mgKs Ls).sum by simp [mgKs], Nat.add_assoc]

lemma mgKs_append (Ls : List (List ℕ × TreeDecomp × ℕ)) (L : List ℕ × TreeDecomp × ℕ) :
    (mgKs (Ls ++ [L])).sum = (mgKs Ls).sum + L.2.1.k := by
  simp [mgKs]

/-! ## The program for one leaf -/

lemma mlKeep_length (rem : List ℕ) (i : ℕ) (X : List ℕ) :
    mlKeep rem i X X.length = X.filter fun v => rem.getD v 0 ≤ i + 1 := by
  simp [mlKeep]

lemma getD_lpLeaves_mlKeep {Xs : List (List ℕ)} {rem : List ℕ} {i : ℕ} (hi : i < Xs.length) :
    (lpLeaves Xs rem).getD i [] = mlKeep rem i (Xs.getD i []) (Xs.getD i []).length := by
  rw [getD_lpLeaves hi, mlKeep_length]

lemma mlLeafGCost_mono {c s : ℕ} (h : c ≤ s) : mlLeafGCost c ≤ mlLeafGCost s := by
  unfold mlLeafGCost; gcongr

lemma length_encode (H : Graph) : H.encode.length = H.m + H.m + 2 := by
  rw [Wram.encode_eq_cons, List.length_cons, List.length_cons, length_edgeCells]
  show 2 * H.edges.length + 1 + 1 = H.edges.length + H.edges.length + 2
  wr_omega

/-- One leaf: copy it out (`mlPrep`), write its graph (`mlLeafG`), run Lemma 15.13 on it
(`mlRun`) with the nodes moved by `oc`, write the tree edge from the root `0` to the node `oc + r`
that holds the adhesion, and clear the work areas. -/
wram_def mlLeafRun (pr lg rn fl : ℕ)
    (st, ofs, rm, xm, o, nb, i, ys, am, ge, s, k, P, W, ob, oe, oc, rv) {
  c := pr(st, ofs, rm, xm, i, ys, am)
  m := lg(ys, xm, o, nb, c, ge)
  K := rn(ge, c, m, s, k, P, W, ys, am, ob, oe + 2, oc, rv)
  r := mem[rv + 3]
  mem[oe + 1] := oc + r
  z := fl(ge, m + m + 2, 0)
  z := fl(ys, c, 0)
  z := fl(am, c, 0)
  return K
}

/-- The argument of `mlLeafRun`: the graph `G` with its adjacency lists `N`, the numbers `s`, `k`
and `P`, the root bag `R`, the data `Xs`, `rem`, `T₁`, `T₂` of `lpMain`, the leaf `i`, the free
lengths `Lb`, `Le` of the two output areas, the shift `oc` of the nodes, the four cells, and the
list `Y` of the leaf. -/
structure MlLeafRunArg where
  G : Graph
  N : ℕ → List ℕ
  s : ℕ
  k : ℕ
  P : ℕ
  R : Finset ℕ
  Xs : List (List ℕ)
  rem : List ℕ
  i : ℕ
  T₁ : List ℕ
  T₂ : List ℕ
  Lb : ℕ
  Le : ℕ
  oc : ℕ
  rv0 : List ℕ
  Y : List ℕ

/-- The spec of `mlLeafRun`. Post: an entry `L` for the leaf with the facts `MlLeafOK`; its bags
are written at `ob`, and its tree edges (with the edge to the root, moved by `oc`) at `oe`. The
result is the number of nodes of `L`. -/
def mlLeafRunSpec (w : ℕ) : Spec MlLeafRunArg where
  pre := fun x args => ⨆ (st : ℕ) (ofs : ℕ) (rm : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (ys : ℕ) (am : ℕ)
      (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ),
    ⌜args = [st, ofs, rm, xm, o, nb, x.i, ys, am, ge, x.s, x.k, x.P, W, ob, oe, x.oc, rv] ∧
      x.Y = mlKeep x.rem x.i (x.Xs.getD x.i []) (x.Xs.getD x.i []).length ∧ x.G.IsAdjList x.N ∧
      (starTD (lpRoot x.G.n x.R) (lpLeaves x.Xs x.rem)).IsTreeDecomposition x.G ∧
      x.i < x.Xs.length ∧ (∀ v ∈ x.Xs.getD x.i [], v < x.G.n) ∧ (x.Xs.getD x.i []).Nodup ∧
      (x.Xs.getD x.i []).length < x.s ∧ x.rem.length = x.G.n ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      2 * bagPot x.k (Finset.range x.s) + 1 ≤ x.P ∧ x.rv0.length = 4 ∧ x.P * x.s ≤ x.Lb ∧
      2 * (x.P * x.P) + 2 ≤ x.Le ∧ W + mlZ x.s (x.s * x.s) x.P x.s x.k < 2 ^ w ∧
      MlWords w x.s x.P x.s x.k ∧ ge + (2 * (x.s * x.s) + 2) < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧
      oe + x.Le < 2 ^ w ∧ x.oc + x.P < 2 ^ w ∧ rv + 4 < 2 ^ w ∧ x.i + 2 < 2 ^ w⌝ *
    Assn.list st (x.Xs.flatten ++ x.T₁) * Assn.list ofs (lpOfs x.Xs ++ x.T₂) *
      Assn.list rm x.rem * Assn.list xm (wsMarks x.G.n x.R) * Assn.adj o nb x.G.n x.N *
      Assn.list ys (List.replicate x.s 0) * Assn.list am (List.replicate x.s 0) *
      Assn.list ge (List.replicate (2 * (x.s * x.s) + 2) 0) *
      Assn.list W (List.replicate (mlZ x.s (x.s * x.s) x.P x.s x.k) 0) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0) *
      Assn.list rv x.rv0
  post := fun x args r => ⨆ (st : ℕ) (ofs : ℕ) (rm : ℕ) (xm : ℕ) (o : ℕ) (nb : ℕ) (ys : ℕ)
      (am : ℕ) (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (rv : ℕ) (L : List ℕ × TreeDecomp × ℕ),
    ⌜args = [st, ofs, rm, xm, o, nb, x.i, ys, am, ge, x.s, x.k, x.P, W, ob, oe, x.oc, rv] ∧
      r = L.2.1.k ∧ MlLeafOK x.N x.k x.R x.Y L ∧ L.2.1.k ≤ x.P ∧
      ((mgBags L).flatMap encList).length ≤ x.P * x.s ∧
      L.2.1.treeEdges.length ≤ x.P * x.P⌝ *
    Assn.list st (x.Xs.flatten ++ x.T₁) * Assn.list ofs (lpOfs x.Xs ++ x.T₂) *
      Assn.list rm x.rem * Assn.list xm (wsMarks x.G.n x.R) * Assn.adj o nb x.G.n x.N *
      Assn.list ys (List.replicate x.s 0) * Assn.list am (List.replicate x.s 0) *
      Assn.list ge (List.replicate (2 * (x.s * x.s) + 2) 0) *
      Assn.list W (List.replicate (mlZ x.s (x.s * x.s) x.P x.s x.k) 0) *
      Assn.list ob ((mgBags L).flatMap encList ++
        List.replicate (x.Lb - ((mgBags L).flatMap encList).length) 0) *
      Assn.list oe (edgeCells (mlEntryEdges x.oc L) ++
        List.replicate (x.Le - 2 * (mlEntryEdges x.oc L).length) 0) *
      Assn.list rv [L.2.1.k, ((mgBags L).flatMap encList).length, L.2.1.treeEdges.length, L.2.2]

/-- The cost of one leaf. It depends on `s`, `k` and `P` only. -/
def mlLeafRunCost (s k P : ℕ) : ℕ :=
  50 * s + mlLeafGCost s + mlRunCost s (s * s) P s k + 28 * (s * s) + 28 * s + 200

set_option maxHeartbeats 4000000 in
theorem mlLeafRun_meets {w : ℕ} {p : Program} {f pr lg rn fl : ℕ}
    (hp : p.procs[f]? = some (mlLeafRun pr lg rn fl))
    (hpr : Meets w p pr ((mlPrepSpec w).withCost fun x _ => 50 * (x.Xs.getD x.i []).length + 40))
    (hlg : Meets w p lg ((mlLeafGSpec w).withCost fun x _ => mlLeafGCost x.Y.length))
    (hrn : Meets w p rn ((mlRunSpec w).withCost fun x _ => mlRunCost x.H.n x.H.m x.P x.s x.k))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((mlLeafRunSpec w).withCost fun x _ => mlLeafRunCost x.s x.k x.P) := by
  sep_enter x with hYdef hN hT hi hXn hnd hsz hrem hk hks hP hrv hLb hLe hW hMW hge hob hoe hoc
    hrvw hiw
  unfold mlLeafRunCost
  -- the leaf list
  have hYeq : x.Y = (lpLeaves x.Xs x.rem).getD x.i [] := by
    rw [hYdef]; exact (getD_lpLeaves_mlKeep hi).symm
  have hYsub : ∀ v ∈ x.Y, v ∈ x.Xs.getD x.i [] := by
    intro v hv
    rw [hYdef, mlKeep_length] at hv
    exact List.mem_of_mem_filter hv
  have hYlen : x.Y.length < x.s := by
    have := length_mlKeep_le x.rem x.i (x.Xs.getD x.i []) (x.Xs.getD x.i []).length
    rw [hYdef]; wr_omega
  have hYn : ∀ v ∈ x.Y, v < x.G.n := fun v hv => hXn v (hYsub v hv)
  have hYnd : x.Y.Nodup := by
    rw [hYdef, mlKeep_length]; exact hnd.filter _
  have hdeg : ∀ u < x.Y.length, x.Y.getD u 0 ∉ x.R →
      (x.N (x.Y.getD u 0)).length ≤ x.Y.length := by
    intro u hu hR
    have hmem : x.Y.getD u 0 ∈ (lpLeaves x.Xs x.rem).getD x.i [] := by
      rw [← hYeq, List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu
    have hnr : x.Y.getD u 0 ∉ lpRoot x.G.n x.R := by
      simp only [lpRoot, List.mem_filter, decide_eq_true_eq]; exact fun h => hR h.2
    have := ml_nbr_length_le hT hN (by simpa using hi) hmem hnr
    rwa [← hYeq] at this
  have hc1 := mlLeafGCost_mono hYlen.le
  have hcc : x.Y.length * x.Y.length ≤ x.s * x.s := Nat.mul_le_mul hYlen.le hYlen.le
  sep_step from (⟨x.Xs, x.rem, x.R, x.G.n, x.i, x.T₁, x.T₂, x.s⟩ : MlPrepArg)
  rw [← hYdef] at hc ⊢
  subst hc
  sep_apply (Assn.list_append ys x.Y (List.replicate (x.s - x.Y.length) 0))
  have hF : MlLeafFacts ⟨x.G.n, x.N, x.Y, x.R, 2 * (x.s * x.s) + 2⟩ := ⟨hYn, hdeg⟩
  sep_step from (⟨x.G.n, x.N, x.Y, x.R, 2 * (x.s * x.s) + 2⟩ : MlLeafArg)
  subst hm
  have hel := length_encode (mlLeafGraph x.N x.Y x.R)
  have hmm : (mlLeafGraph x.N x.Y x.R).m ≤ x.Y.length * x.Y.length :=
    length_mlEdgesTo_le x.N x.Y x.R x.Y.length x.Y.length
  sep_apply (Assn.list_append ge (mlLeafGraph x.N x.Y x.R).encode
    (List.replicate (2 * (x.s * x.s) + 2 - (2 + 2 * (mlLeafGraph x.N x.Y x.R).m)) 0))
  have hz := mlZ_mono (P := x.P) (s := x.s) (k := x.k) hYlen.le
    (show (mlLeafGraph x.N x.Y x.R).m ≤ x.s * x.s by wr_omega)
  sep_apply (assn_list_replicate_split W (mlZ x.Y.length (mlLeafGraph x.N x.Y x.R).m x.P x.s x.k)
    (mlZ x.s (x.s * x.s) x.P x.s x.k)
    (mlZ x.s (x.s * x.s) x.P x.s x.k - mlZ x.Y.length (mlLeafGraph x.N x.Y x.R).m x.P x.s x.k) 0
    (by wr_omega))
  sep_apply (assn_list_replicate_split oe 2 x.Le (x.Le - 2) 0 (by wr_omega))
  rw [map_mlMk]
  sep_apply (Assn.list_append am (wsMarks x.Y.length (mlAdh x.Y x.R))
    (List.replicate (x.s - x.Y.length) 0))
  have hc2 : mlRunCost (mlLeafGraph x.N x.Y x.R).n (mlLeafGraph x.N x.Y x.R).m x.P x.s x.k ≤
      mlRunCost x.s (x.s * x.s) x.P x.s x.k :=
    mlRunCost_mono hYlen.le (show (mlLeafGraph x.N x.Y x.R).m ≤ x.s * x.s by wr_omega)
  have hbp := bagPot_range_mono (k := x.k) hYlen.le
  have hS : (mlLeafGraph x.N x.Y x.R).IsSimple := mlLeafGraph_isSimple
  have hU : (mlLeafGraph x.N x.Y x.R).IsUnbreakable x.s x.k := isUnbreakable_of_lt hYlen
  have hP' : 2 * bagPot x.k (Finset.range (mlLeafGraph x.N x.Y x.R).n) + 1 ≤ x.P := by
    show 2 * bagPot x.k (Finset.range x.Y.length) + 1 ≤ x.P; wr_omega
  have hLb' : x.P * ((mlLeafGraph x.N x.Y x.R).n + 1) ≤ x.Lb :=
    le_trans (Nat.mul_le_mul_left _ (show x.Y.length + 1 ≤ x.s by wr_omega)) hLb
  have hLe' : 2 * (x.P * x.P) ≤ x.Le - 2 := by wr_omega
  have hW' : W + mlZ (mlLeafGraph x.N x.Y x.R).n (mlLeafGraph x.N x.Y x.R).m x.P x.s x.k <
      2 ^ w := by show W + mlZ x.Y.length _ x.P x.s x.k < 2 ^ w; wr_omega
  have hMW' : MlWords w (mlLeafGraph x.N x.Y x.R).n x.P x.s x.k := by
    refine ⟨?_, hMW.2⟩
    have h1 := hMW.1
    unfold SlFits at h1 ⊢
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (by show x.Y.length + x.P + 2 ≤ x.s + x.P + 2; wr_omega)) h1
  have hge' : ge + 2 < 2 ^ w := by wr_omega
  have hoe' : oe + 2 + (x.Le - 2) < 2 ^ w := by wr_omega
  sep_step from (⟨mlLeafGraph x.N x.Y x.R, x.s, x.k, x.P, x.Y, mlAdh x.Y x.R, x.oc, x.Lb, x.Le - 2,
    x.rv0⟩ : MlRunArg)
  have hpos := h.1.k_pos
  have hrlt := mlLastGood_lt D (mlAdh x.Y x.R) (mlLeafGraph x.N x.Y x.R).n D.k hpos
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hr
  subst hr
  have hst : x.oc + mlLastGood D (mlAdh x.Y x.R) (mlLeafGraph x.N x.Y x.R).n D.k < 2 ^ w := by
    have : bagPot x.k (Finset.range (mlLeafGraph x.N x.Y x.R).n) ≤ bagPot x.k (Finset.range x.s) :=
      hbp
    wr_omega
  sep_step
  have hwl : (wsMarks (mlLeafGraph x.N x.Y x.R).n (mlAdh x.Y x.R)).length = x.Y.length :=
    length_wsMarks _ _
  sep_step from (((mlLeafGraph x.N x.Y x.R).encode, 0) : List ℕ × ℕ)
  sep_step from ((x.Y, 0) : List ℕ × ℕ)
  sep_step from ((wsMarks (mlLeafGraph x.N x.Y x.R).n (mlAdh x.Y x.R), 0) : List ℕ × ℕ)
  -- the facts of the entry
  have hKP : D.k ≤ x.P := by
    have : bagPot x.k (Finset.range (mlLeafGraph x.N x.Y x.R).n) ≤ bagPot x.k (Finset.range x.s) :=
      hbp
    wr_omega
  have hOK := mlLeafOK_of_lean h
  have hbl : (mlBagsPre D x.Y.length x.Y D.k).length ≤ x.P * x.s :=
    (length_mlBagsPre_le _ _ _ _).trans (Nat.mul_le_mul hKP (by wr_omega))
  have hel2 : (mlEdgesPre D D.k).length ≤ x.P * x.P :=
    (length_mlEdgesPre_le D D.k).trans (Nat.mul_le_mul hKP hKP)
  -- put the areas back together
  rw [← h_1, length_wsMarks]
  sep_apply (assn_list_replicate_join ge (mlLeafGraph x.N x.Y x.R).encode.length
    (2 * (x.s * x.s) + 2 - (2 + 2 * (mlLeafGraph x.N x.Y x.R).m)) (2 * (x.s * x.s) + 2) 0
    (by wr_omega))
  sep_apply (assn_list_replicate_join ys x.Y.length (x.s - x.Y.length) x.s 0 (by wr_omega))
  sep_apply (assn_list_replicate_join am x.Y.length (x.s - x.Y.length) x.s 0 (by wr_omega))
  sep_apply (assn_list_replicate_join W (mlZ x.Y.length (mlLeafGraph x.N x.Y x.R).m x.P x.s x.k)
    (mlZ x.s (x.s * x.s) x.P x.s x.k - mlZ x.Y.length (mlLeafGraph x.N x.Y x.R).m x.P x.s x.k)
    (mlZ x.s (x.s * x.s) x.P x.s x.k) 0 (by wr_omega))
  have joe : Assn.list oe ((List.replicate 2 0).set 1
        (x.oc + mlLastGood D (mlAdh x.Y x.R) x.Y.length D.k)) *
      Assn.list (oe + 2) (mlEdgeCells x.oc (mlEdgesPre D D.k) ++
        List.replicate (x.Le - 2 - 2 * (mlEdgesPre D D.k).length) 0) =
      Assn.list oe (edgeCells (mlEntryEdges x.oc
          (x.Y, D.sorted x.Y.length, mlLastGood D (mlAdh x.Y x.R) x.Y.length D.k)) ++
        List.replicate (x.Le - 2 * (mlEntryEdges x.oc
          (x.Y, D.sorted x.Y.length, mlLastGood D (mlAdh x.Y x.R) x.Y.length D.k)).length) 0) := by
    rw [edgeCells_mlEntryEdges, List.append_assoc,
      Assn.list_append oe [0, x.oc + mlLastGood D (mlAdh x.Y x.R) x.Y.length D.k]]
    have : (mlEntryEdges x.oc
        (x.Y, D.sorted x.Y.length, mlLastGood D (mlAdh x.Y x.R) x.Y.length D.k)).length =
        (mlEdgesPre D D.k).length + 1 := by
      simp [mlEntryEdges, ← mlEdgesPre_k D x.Y.length]
    rw [this, show x.Le - 2 * ((mlEdgesPre D D.k).length + 1) =
      x.Le - 2 - 2 * (mlEdgesPre D D.k).length by wr_omega]
    rfl
  sep_apply joe
  rw [← h_1] at hc2
  have hKP' : (D.sorted x.Y.length).k ≤ x.P := by rw [TreeDecomp.sorted_k]; exact hKP
  have hel3 : (D.sorted x.Y.length).treeEdges.length ≤ x.P * x.P := by
    rw [← mlEdgesPre_k D x.Y.length]; exact hel2
  have hbl' : (List.flatMap encList (mgBags (x.Y, D.sorted x.Y.length,
      mlLastGood D (mlAdh x.Y x.R) x.Y.length D.k))).length ≤ x.P * x.s := by
    rw [flatMap_mgBags]; exact hbl
  rw [← flatMap_mgBags D x.Y (mlLastGood D (mlAdh x.Y x.R) x.Y.length D.k)]
  sep_step
  all_goals rw [TreeDecomp.sorted_k, ← mlEdgesPre_k D x.Y.length]

end MinorDecomp
