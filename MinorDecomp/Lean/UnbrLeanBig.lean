module

public import MinorDecomp.Lean.UnbrLeanTopAux
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.9 for a large graph

The proof of Main Lemma 4.9 (after Lemma 15.13) has two cases. This file does the case
`|V(G)| ≥ (2s)^{k+2}`.

1. Lemma 15.12 (`lpMain`) finds a big-star-`k`-lean star decomposition: a root bag `R` and leaves
   with fewer than `s` vertices each.
2. For each leaf `X`, the graph `G ◁ (X, V(G) \ X ∪ (X ∩ R))` has fewer than `s` vertices, so it is
   `(s, k)`-unbreakable, and Lemma 15.13 gives a `k`-lean tree decomposition of it (`mlLeaves`).
3. Lemma 15.8 (`mergeTD_isLean`) puts the pieces together into a `k`-lean tree decomposition of
   `G` (`mlMerge_isLean`).

`mlBigCore` does the three steps, and writes the result as `encLists D.bags` and
`encPairs D.treeEdges`. Its cost is `lpMainCost + n · mlLeafRunCost s k P + O(n)`, which is
`s^{O(k)} n`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Step 3: Lemma 15.8 on the pieces -/

/-- The pieces found by `mlLeaves` merge into a `k`-lean tree decomposition of `G`, by Lemma 15.8
(`mergeTD_isLean`). The graph of leaf `i` is `mlLeafGraph N Y R` for the leaf `Y`, which is the
clique-cut graph that Lemma 15.8 asks for (`mlLeafGraph_isCliqueCut`). -/
theorem mlMerge_isLean {G : Graph} {N : ℕ → List ℕ} {s k : ℕ} (hks : k ≤ s) (hk : 1 ≤ k)
    (hunbr : G.IsUnbreakable s k) (hbig : (2 * s) ^ (k + 2) ≤ G.n) (hN : G.IsAdjList N)
    {R : Finset ℕ} (hR : R ⊆ Finset.range G.n) {Xs : List (List ℕ)} {rem : List ℕ}
    (hstar : (starTD (lpRoot G.n R) (lpLeaves Xs rem)).IsBigStarLean G s k
      (starTD.root (lpRoot G.n R) (lpLeaves Xs rem)))
    (hXn : ∀ i < Xs.length, ∀ u ∈ Xs.getD i [], u < G.n)
    (hnd : ∀ i < Xs.length, (Xs.getD i []).Nodup)
    (Ls : List (List ℕ × TreeDecomp × ℕ)) (hL : Ls.length = Xs.length)
    (hOK : ∀ j (hj : j < Ls.length), MlLeafOK N k R ((lpLeaves Xs rem).getD j []) Ls[j]) :
    (mergeTD (lpRoot G.n R) Ls).IsLean G k := by
  have hRr := toFinset_lpRoot hR
  refine mergeTD_isLean hks hk hunbr hbig hstar Ls (by rw [length_lpLeaves]; exact hL)
    (fun i => mlLeafGraph N ((lpLeaves Xs rem).getD i []) R) ?_ (fun i hi => (hOK i hi).2.1)
    (fun i hi => (hOK i hi).2.2.1) ?_
  · intro i hi
    have hiX : i < Xs.length := hL ▸ hi
    rw [hRr, (hOK i hi).1]
    rw [getD_lpLeaves hiX]
    refine mlLeafGraph_isCliqueCut hN ((hnd i hiX).filter _) ?_
    intro v hv
    exact hXn i hiX v (List.mem_of_mem_filter hv)
  · intro i hi
    rw [hRr, (hOK i hi).1]
    exact (hOK i hi).2.2.2

/-- The bags of the merged decomposition, as `mlRootOut` and `mlLeaves` write them. -/
lemma encLists_mergeTD (r : List ℕ) (Ls : List (List ℕ × TreeDecomp × ℕ)) :
    encLists (mergeTD r Ls).bags = (1 + (mgKs Ls).sum) :: (encList r ++ mlBagCells Ls) := by
  have hk := mergeTD_k r Ls
  simp only [TreeDecomp.k] at hk
  rw [encLists, hk]
  simp only [mergeTD, List.flatMap_cons, mlBagCells]

/-- The leaves of Lemma 15.12 fill at most `s n` cells of the store. -/
lemma ml_flatten_length_le {Xs : List (List ℕ)} {s n : ℕ}
    (hsz : ∀ i < Xs.length, (Xs.getD i []).length < s) (hn : Xs.length ≤ n) :
    Xs.flatten.length ≤ s * n := by
  rw [List.length_flatten]
  have h : ∀ x ∈ Xs.map List.length, x ≤ s := by
    intro x hx
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hX
    have := hsz i hi
    rw [List.getD_eq_getElem _ _ hi] at this
    wr_omega
  have := List.sum_le_length_nsmul _ _ h
  rw [List.length_map, smul_eq_mul] at this
  have h2 : Xs.length * s ≤ n * s := Nat.mul_le_mul_right _ hn
  rw [Nat.mul_comm s n]
  wr_omega

/-- A block next to a list makes a longer block. -/
lemma ml_block_join_list {a n₁ n : ℕ} {l : List ℕ} (hl : n₁ + l.length = n) :
    Assn.block a n₁ * Assn.list (a + n₁) l ≤ Assn.block a n := by
  rw [← hl, Assn.block_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block rfl)

/-- The bags area: the number of bags, the root bag, then the bags of the leaves. -/
lemma ml_bags_join (ob K : ℕ) (r cells : List ℕ) (z : ℕ) :
    Assn.list ob ((List.replicate 1 0).set 0 K) * Assn.list (ob + 1) (encList r) *
      Assn.list (ob + r.length + 2) (cells ++ List.replicate z 0) =
    Assn.list ob (K :: (encList r ++ cells) ++ List.replicate z 0) := by
  rw [show ob + r.length + 2 = ob + 1 + (encList r).length by
      simp only [encList, List.length_cons]; wr_omega,
    show K :: (encList r ++ cells) ++ List.replicate z 0 =
      [K] ++ (encList r ++ (cells ++ List.replicate z 0)) by simp,
    Assn.list_append ob [K], Assn.list_append (ob + [K].length) (encList r), mul_assoc]
  rfl

/-! ## The program -/

/-- The size of the work area of `mlBigCore`, in the order of its arrays. -/
def mlCoreZ (n s k P : ℕ) : ℕ :=
  n + (n + (n + (s + (s + (2 * s + (s + ((s * n + s) + ((n + 1) + (n + ((n + s * n) + (s + (s +
    ((2 * (s * s) + 2) + (4 + (n * lpW s + mlZ s (s * s) P s k)))))))))))))))

set_option maxHeartbeats 1000000 in
/-- The work area, cut into the arrays of `mlBigCore`. -/
lemma mlCoreZ_split (W zA zB dP obP vl so st ofs rm qs ys am ge rv W2 n s k P : ℕ)
    (hzA : zA = W + n) (hzB : zB = zA + n) (hdP : dP = zB + n) (hobP : obP = dP + s)
    (hvl : vl = obP + s) (hso : so = vl + 2 * s) (hst : st = so + s)
    (hofs : ofs = st + (s * n + s)) (hrm : rm = ofs + (n + 1)) (hqs : qs = rm + n)
    (hys : ys = qs + (n + s * n)) (ham : am = ys + s) (hge : ge = am + s)
    (hrv : rv = ge + (2 * (s * s) + 2)) (hW2 : W2 = rv + 4 + n * lpW s) :
    Assn.list W (List.replicate (mlCoreZ n s k P) 0) =
      Assn.list W (wsMarks n ∅) * (Assn.list zA (wsMarks n ∅) * (Assn.list zB (wsMarks n ∅) *
      (Assn.list dP (List.replicate s 0) * (Assn.list obP (List.replicate s 0) *
      (Assn.list vl (List.replicate (2 * s) 0) * (Assn.list so (List.replicate s 0) *
      (Assn.list st (List.replicate (s * n + s) 0) * (Assn.list ofs (List.replicate (n + 1) 0) *
      (Assn.list rm (List.replicate n 0) * (Assn.list qs (List.replicate (n + s * n) 0) *
      (Assn.list ys (List.replicate s 0) * (Assn.list am (List.replicate s 0) *
      (Assn.list ge (List.replicate (2 * (s * s) + 2) 0) * (Assn.list rv (List.replicate 4 0) *
      (Assn.list (rv + 4) (List.replicate (n * lpW s) 0) *
      Assn.list W2 (List.replicate (mlZ s (s * s) P s k) 0)))))))))))))))) := by
  unfold mlCoreZ
  rw [wsMarks_empty, assn_list_replicate_split W n _ _ 0 rfl, ← hzA,
    assn_list_replicate_split zA n _ _ 0 rfl, ← hzB, assn_list_replicate_split zB n _ _ 0 rfl,
    ← hdP, assn_list_replicate_split dP s _ _ 0 rfl, ← hobP,
    assn_list_replicate_split obP s _ _ 0 rfl, ← hvl, assn_list_replicate_split vl (2 * s) _ _ 0 rfl,
    ← hso, assn_list_replicate_split so s _ _ 0 rfl, ← hst,
    assn_list_replicate_split st (s * n + s) _ _ 0 rfl, ← hofs,
    assn_list_replicate_split ofs (n + 1) _ _ 0 rfl, ← hrm, assn_list_replicate_split rm n _ _ 0 rfl,
    ← hqs, assn_list_replicate_split qs (n + s * n) _ _ 0 rfl, ← hys,
    assn_list_replicate_split ys s _ _ 0 rfl, ← ham, assn_list_replicate_split am s _ _ 0 rfl, ← hge,
    assn_list_replicate_split ge (2 * (s * s) + 2) _ _ 0 rfl, ← hrv,
    assn_list_replicate_split rv 4 _ _ 0 rfl, assn_list_replicate_split (rv + 4) (n * lpW s) _ _ 0 rfl,
    ← hW2]

/-- The arrays of `mlBigCore`, whatever they hold, make up its work area again. -/
lemma mlCoreZ_join {W zA zB dP obP vl so st ofs rm qs ys am ge rv W2 n s k P : ℕ}
    (hzA : zA = W + n) (hzB : zB = zA + n) (hdP : dP = zB + n) (hobP : obP = dP + s)
    (hvl : vl = obP + s) (hso : so = vl + 2 * s) (hst : st = so + s)
    (hofs : ofs = st + (s * n + s)) (hrm : rm = ofs + (n + 1)) (hqs : qs = rm + n)
    (hys : ys = qs + (n + s * n)) (ham : am = ys + s) (hge : ge = am + s)
    (hrv : rv = ge + (2 * (s * s) + 2)) (hW2 : W2 = rv + 4 + n * lpW s)
    {l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 : List ℕ}
    (h1 : l1.length = n) (h2 : l2.length = n) (h3 : l3.length = n) (h4 : l4.length = s)
    (h5 : l5.length = s) (h6 : l6.length = 2 * s) (h7 : l7.length = s)
    (h8 : l8.length = s * n + s) (h9 : l9.length = n + 1) (h10 : l10.length = n)
    (h11 : l11.length = n + s * n) (h12 : l12.length = s) (h13 : l13.length = s)
    (h14 : l14.length = 2 * (s * s) + 2) (h15 : l15.length = 4) :
    Assn.list W l1 * (Assn.list zA l2 * (Assn.list zB l3 * (Assn.list dP l4 *
      (Assn.list obP l5 * (Assn.list vl l6 * (Assn.list so l7 * (Assn.list st l8 *
      (Assn.list ofs l9 * (Assn.list rm l10 * (Assn.list qs l11 * (Assn.list ys l12 *
      (Assn.list am l13 * (Assn.list ge l14 * (Assn.list rv l15 *
      (Assn.block (rv + 4) (n * lpW s) *
        Assn.list W2 (List.replicate (mlZ s (s * s) P s k) 0)))))))))))))))) ≤
    Assn.block W (mlCoreZ n s k P) := by
  unfold mlCoreZ
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hzA h1)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hzB h2)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hdP h3)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hobP h4)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hvl h5)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hso h6)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hst h7)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hofs h8)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hrm h9)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hqs h10)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hys h11)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block ham h12)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hge h13)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block hrv h14)
  refine le_trans (Assn.mul_le_mul_of_le le_rfl ?_) (ml_join_block rfl h15)
  rw [hW2]
  exact ml_block_join_list (by simp)

/-- Steps 1–3 of Main Lemma 4.9 for a large graph, on its adjacency lists. -/
wram_def mlBigCore (lpm rt lvs : ℕ) (o, nb, n, s, k, P, W, ob, oe) {
  zA := W + n
  zB := zA + n
  dP := zB + n
  obP := dP + s
  vl := obP + s
  so := vl + 2 * s
  st := so + s
  ofs := st + (s * n + s)
  rm := ofs + (n + 1)
  qs := rm + n
  ys := qs + (n + s * n)
  am := ys + s
  ge := am + s
  rv := ge + (2 * (s * s) + 2)
  h := rv + 4
  W2 := h + n * (6 * (s * (s + s)) + 18 * (s + s) + 8)
  T := lpm(o, nb, s, k, W, zA, zB, dP, obP, vl, so, st, ofs, rm, qs, h, n)
  r := rt(W, n, ob + 1)
  K := lvs(st, ofs, rm, W, o, nb, T, ys, am, ge, s, k, P, W2, ob + r + 2, oe + 1, rv)
  e := mem[rv + 1]
  mem[oe] := e
  mem[ob] := K
  return K
}

/-- The argument of `mlBigCore`: the graph and its adjacency lists, `s`, `k`, the room `P` for
the nodes of one leaf, and the sizes of the two output areas. -/
structure MlCoreArg where
  G : Graph
  N : ℕ → List ℕ
  s : ℕ
  k : ℕ
  P : ℕ
  Lb : ℕ
  Le : ℕ

/-- The spec of `mlBigCore`. Pre: `G` is `(s, k)`-unbreakable with at least `(2s)^{k+2}`
vertices, and `P > 2 · bagPot k (range s)`. Post: a `k`-lean tree decomposition `D` of `G`, with
at most `1 + nP` nodes, written as `encLists D.bags` and `encPairs D.treeEdges`; the work area is
left as a block. -/
def mlBigCoreSpec (w : ℕ) : Spec MlCoreArg where
  pre := fun x args => ⨆ (o : ℕ) (nb : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ),
    ⌜args = [o, nb, x.G.n, x.s, x.k, x.P, W, ob, oe] ∧ x.G.IsValid ∧ x.G.IsAdjList x.N ∧
      x.G.IsUnbreakable x.s x.k ∧ (2 * x.s) ^ (x.k + 2) ≤ x.G.n ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      2 * bagPot x.k (Finset.range x.s) + 1 ≤ x.P ∧
      x.G.n + 2 + x.G.n * (x.P * x.s) ≤ x.Lb ∧ 1 + x.G.n * (2 * (x.P * x.P) + 2) ≤ x.Le ∧
      MlWords w x.s x.P x.s x.k ∧ W + mlCoreZ x.G.n x.s x.k x.P < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧
      oe + x.Le < 2 ^ w ∧ 1 + x.G.n * x.P < 2 ^ w⌝ *
    Assn.adj o nb x.G.n x.N * Assn.list W (List.replicate (mlCoreZ x.G.n x.s x.k x.P) 0) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0)
  post := fun x args r => ⨆ (o : ℕ) (nb : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (D : TreeDecomp),
    ⌜args = [o, nb, x.G.n, x.s, x.k, x.P, W, ob, oe] ∧ D.IsLean x.G x.k ∧ r = D.k ∧
      D.k ≤ 1 + x.G.n * x.P⌝ *
    Assn.adj o nb x.G.n x.N * Assn.block W (mlCoreZ x.G.n x.s x.k x.P) *
      Assn.list ob (encLists D.bags ++ List.replicate (x.Lb - (encLists D.bags).length) 0) *
      Assn.list oe (encPairs D.treeEdges ++
        List.replicate (x.Le - (encPairs D.treeEdges).length) 0)

/-- The cost of `mlBigCore`. -/
def mlBigCoreCost (n s k P : ℕ) : ℕ :=
  n * lpW s + lpIterCost s k * (n + s * n) + 40 * n + 100 + (40 * n + 40) +
    (n * (mlLeafRunCost s k P + 80) + 60) + 300

set_option maxHeartbeats 4000000 in
theorem mlBigCore_meets {w : ℕ} {p : Program} {f lpm rt lvs : ℕ}
    (hp : p.procs[f]? = some (mlBigCore lpm rt lvs))
    (hlpm : Meets w p lpm ((lpMainSpec w).withCost lpMainCost))
    (hrt : Meets w p rt ((mlRootOutSpec w).withCost fun x _ => 40 * x.1 + 40))
    (hlvs : Meets w p lvs ((mlLeavesSpec w).withCost fun x _ =>
      x.Xs.length * (mlLeafRunCost x.s x.k x.P + 80) + 60)) :
    Meets w p f ((mlBigCoreSpec w).withCost fun x _ => mlBigCoreCost x.G.n x.s x.k x.P) := by
  sep_enter x with hG hN hunbr hbig hk hks hP hLb hLe hMW hW hob hoe hnP
  have hn1 : 1 ≤ x.G.n := le_trans (Nat.one_le_pow _ _ (by wr_omega)) hbig
  have hlwle : x.s * (x.s + x.s) ≤ lpW x.s := by unfold lpW alW; wr_omega
  have hlw : lpW x.s ≤ x.G.n * lpW x.s := Nat.le_mul_of_pos_left _ hn1
  unfold mlCoreZ at hW
  have hW' : W + x.G.n + x.G.n + x.G.n + x.s + x.s + 2 * x.s + x.s + (x.s * x.G.n + x.s) +
      (x.G.n + 1) + x.G.n + (x.G.n + x.s * x.G.n) + x.s + x.s + (2 * (x.s * x.s) + 2) + 4 +
      x.G.n * lpW x.s + mlZ x.s (x.s * x.s) x.P x.s x.k < 2 ^ w := by wr_omega
  clear hW
  have hW'' := hW'
  unfold lpW alW at hW''
  have hb2 : 6 * (x.s * (x.s + x.s)) + 18 * (x.s + x.s) + 8 < 2 ^ w := by
    unfold lpW alW at hlw hW'; wr_omega
  have hb3 : x.G.n * (6 * (x.s * (x.s + x.s)) + 18 * (x.s + x.s) + 8) < 2 ^ w := by
    unfold lpW alW at hW'; wr_omega
  have hb1 : x.s * (x.s + x.s) < 2 ^ w := by wr_omega
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply mlCoreZ_split W zA zB dP obP vl so st ofs rm qs ys am ge rv W2 x.G.n x.s x.k x.P
    hzA hzB hdP hobP hvl hso hst hofs hrm hqs hys ham hge hrv hW2
  refine SE.ml_tank_at 16 (rv + 4) (x.G.n * lpW x.s) rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  sep_step from (⟨x.G, x.N, x.s, x.k, List.replicate (x.G.n + x.s * x.G.n) 0,
    List.replicate x.s 0, List.replicate x.s 0, List.replicate (2 * x.s) 0, List.replicate x.s 0,
    List.replicate (x.s * x.G.n + x.s) 0, x.G.n * lpW x.s⟩ : LpMainArg)
  have hfl := ml_flatten_length_le h_5 h_7
  have hTD := h_1.1
  have hrl := length_lpRoot_le x.G.n R
  have hXPs : Xs.length * (x.P * x.s) ≤ x.G.n * (x.P * x.s) := Nat.mul_le_mul_right _ h_7
  have hXPe : Xs.length * (2 * (x.P * x.P) + 2) ≤ x.G.n * (2 * (x.P * x.P) + 2) :=
    Nat.mul_le_mul_right _ h_7
  have hXP : Xs.length * x.P ≤ x.G.n * x.P := Nat.mul_le_mul_right _ h_7
  sep_apply assn_list_replicate_split ob 1 _ (x.Lb - 1) 0 (by wr_omega)
  sep_apply assn_list_replicate_split oe 1 _ (x.Le - 1) 0 (by wr_omega)
  sep_step from ((x.G.n, R, x.Lb - 1) : ℕ × Finset ℕ × ℕ)
  sep_apply (Assn.list_append (ob + 1) (encList (lpRoot x.G.n R))
    (List.replicate (x.Lb - 1 - ((lpRoot x.G.n R).length + 1)) 0))
  rw [show ob + 1 + (encList (lpRoot x.G.n R)).length = ob + (lpRoot x.G.n R).length + 2 by
    simp only [encList, List.length_cons]; wr_omega]
  sep_step from (⟨x.G, x.N, x.s, x.k, x.P, R, Xs, rem,
    (List.replicate (x.s * x.G.n + x.s) 0).drop Xs.flatten.length,
    (List.replicate (x.G.n + 1) 0).drop (Xs.length + 1),
    x.Lb - 1 - ((lpRoot x.G.n R).length + 1), x.Le - 1, List.replicate 4 0⟩ : MlLeavesArg)
  subst hr hK
  sep_step
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at he
  subst he
  sep_step
  sep_step
  sep_apply ml_bags_join ob (1 + (mgKs Ls).sum) (lpRoot x.G.n R) (mlBagCells Ls)
    (x.Lb - 1 - ((lpRoot x.G.n R).length + 1) - (mlBagCells Ls).length)
  rw [← encLists_mergeTD]
  have hX : (encPairs (mergeTD (lpRoot x.G.n R) Ls).treeEdges).length =
      1 + 2 * (mergeEdges Ls 1).length := by
    show ((mergeEdges Ls 1).length :: edgeCells (mergeEdges Ls 1)).length = _
    rw [List.length_cons, length_edgeCells]; wr_omega
  have hY : (encLists (mergeTD (lpRoot x.G.n R) Ls).bags).length =
      (lpRoot x.G.n R).length + 2 + (mlBagCells Ls).length := by
    rw [encLists_mergeTD]; simp only [encList, List.length_cons, List.length_append]; wr_omega
  have je : Assn.list oe ((List.replicate 1 0).set 0 (mergeEdges Ls 1).length) *
      Assn.list (oe + 1) (edgeCells (mergeEdges Ls 1) ++
        List.replicate (x.Le - 1 - 2 * (mergeEdges Ls 1).length) 0) =
      Assn.list oe (encPairs (mergeTD (lpRoot x.G.n R) Ls).treeEdges ++
        List.replicate (x.Le - (encPairs (mergeTD (lpRoot x.G.n R) Ls).treeEdges).length) 0) := by
    rw [hX, show x.Le - (1 + 2 * (mergeEdges Ls 1).length) =
      x.Le - 1 - 2 * (mergeEdges Ls 1).length by wr_omega]
    exact (Assn.list_append oe [(mergeEdges Ls 1).length] _).symm
  sep_apply je
  rw [show x.Lb - 1 - ((lpRoot x.G.n R).length + 1) - (mlBagCells Ls).length =
    x.Lb - (encLists (mergeTD (lpRoot x.G.n R) Ls).bags).length by rw [hY]; wr_omega]
  -- the work area
  have hXl : Xs.length * lpW x.s ≤ x.G.n * lpW x.s := Nat.mul_le_mul_right _ h_7
  sep_apply ml_tank_le_free_gc (rv + 4 + Xs.length * lpW x.s)
    (x.G.n * lpW x.s - Xs.length * lpW x.s)
  sep_apply (ml_block_join_list (a := rv + 4) (n₁ := Xs.length * lpW x.s) (n := x.G.n * lpW x.s)
    (l := List.replicate (x.G.n * lpW x.s - Xs.length * lpW x.s) 0) (by simp; wr_omega))
  sep_apply (mlCoreZ_join (k := x.k) (P := x.P) hzA hzB hdP hobP hvl hso hst hofs hrm hqs hys ham
    hge hrv hW2 (length_wsMarks _ _) (length_wsMarks _ _) (length_wsMarks _ _) h_8 h_9 h_10 h_11
    (by rw [List.length_append, List.length_drop, List.length_replicate]; wr_omega)
    (by rw [List.length_append, List.length_drop, List.length_replicate, length_lpOfs]; wr_omega) h_6 (by rw [h_12]; simp) (List.length_replicate (n := x.s))
    (List.length_replicate (n := x.s)) List.length_replicate rfl)
  have hOK := mlMerge_isLean hks hk hunbr hbig hN h_2 h_1 h_3 h_4 Ls h h_13
  have hcL : Xs.length * (mlLeafRunCost x.s x.k x.P + 80) ≤
      x.G.n * (mlLeafRunCost x.s x.k x.P + 80) := Nat.mul_le_mul_right _ h_7
  sep_step
  all_goals first
    | exact (mergeTD_k _ _).symm
    | (rw [mergeTD_k]; wr_omega)
    | (simp only [mlBigCoreCost, lpMainCost]; zify at hcL; push_cast; wr_linarith)

end MinorDecomp
