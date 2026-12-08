module

public import MinorDecomp.Lean.UnbrLeanBig
public import MinorDecomp.Lean.UnbrLeanSmall
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.9 as a program

**Korhonen, Main Lemma 4.9** (`lem:main4`): given a graph `G` and numbers
`s ≥ k ≥ 1` such that `G` is `(s, k)`-unbreakable, one can find a `k`-lean tree decomposition of
`G` in time `s^{O(k)} ‖G‖`.

The proof (after Lemma 15.13) has two cases, and `ml49` follows it.

* If `|V(G)| < (2s)^{k+2}`, Lemma 15.13 is run on `G` (`mlSmall`).
* Otherwise `mlBig` builds the adjacency lists of `G` and runs `mlBigCore`: Lemma 15.12, then
  Lemma 15.13 on the graph of each leaf, then Lemma 15.8.

The test `(2s)^{k+2} ≤ |V(G)|` uses the capped power `mlCapF`, so no word grows beyond
`2s(n + 1)`. The output is `D` written as `encLists D.bags` and `encPairs D.treeEdges`, which
together are `TreeDecomp.encode D`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## The large case on the encoded graph -/

/-- Build the adjacency lists of `G`, then run `mlBigCore`. -/
wram_def mlBig (ibd core : ℕ) (ge, n, m, s, k, P, W, ob, oe) {
  z := ibd(ge, W)
  K := core(W, W + n + 1, n, s, k, P, W + n + 1 + (m + m) + (m + m), ob, oe)
  return K
}

/-- The argument of `mlBig`. -/
structure MlBigArg where
  G : Graph
  s : ℕ
  k : ℕ
  P : ℕ
  Lb : ℕ
  Le : ℕ

/-- The spec of `mlBig`: as `mlBigCoreSpec`, on the encoded simple graph. -/
def mlBigSpec (w : ℕ) : Spec MlBigArg where
  pre := fun x args => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ),
    ⌜args = [ge, x.G.n, x.G.m, x.s, x.k, x.P, W, ob, oe] ∧ x.G.IsSimple ∧
      x.G.IsUnbreakable x.s x.k ∧ (2 * x.s) ^ (x.k + 2) ≤ x.G.n ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧
      2 * bagPot x.k (Finset.range x.s) + 1 ≤ x.P ∧
      x.G.n + 2 + x.G.n * (x.P * x.s) ≤ x.Lb ∧ 1 + x.G.n * (2 * (x.P * x.P) + 2) ≤ x.Le ∧
      MlWords w x.s x.P x.s x.k ∧ W + (mlI x.G.n x.G.m + mlCoreZ x.G.n x.s x.k x.P) < 2 ^ w ∧
      ge + 2 < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧ oe + x.Le < 2 ^ w ∧ 1 + x.G.n * x.P < 2 ^ w⌝ *
    Assn.list ge x.G.encode *
      Assn.list W (List.replicate (mlI x.G.n x.G.m + mlCoreZ x.G.n x.s x.k x.P) 0) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0)
  post := fun x args r => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.G.n, x.G.m, x.s, x.k, x.P, W, ob, oe] ∧ D.IsLean x.G x.k ∧ r = D.k ∧
      D.k ≤ 1 + x.G.n * x.P⌝ *
    Assn.list ge x.G.encode *
      Assn.block W (mlI x.G.n x.G.m + mlCoreZ x.G.n x.s x.k x.P) *
      Assn.list ob (encLists D.bags ++ List.replicate (x.Lb - (encLists D.bags).length) 0) *
      Assn.list oe (encPairs D.treeEdges ++
        List.replicate (x.Le - (encPairs D.treeEdges).length) 0)

/-- The cost of `mlBig`. -/
def mlBigCost (n m s k P : ℕ) : ℕ :=
  incBuildCost n m + mlI n m + mlBigCoreCost n s k P + 50

set_option maxHeartbeats 4000000 in
theorem mlBig_meets {w : ℕ} {p : Program} {f ibd core : ℕ}
    (hp : p.procs[f]? = some (mlBig ibd core))
    (hibd : Meets w p ibd ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hcore : Meets w p core ((mlBigCoreSpec w).withCost fun x _ =>
      mlBigCoreCost x.G.n x.s x.k x.P)) :
    Meets w p f ((mlBigSpec w).withCost fun x _ => mlBigCost x.G.n x.G.m x.s x.k x.P) := by
  sep_enter x with hS hunbr hbig hk hks hP hLb hLe hMW hW hge hob hoe hnP
  have hV : x.G.IsValid := hS.1
  sep_apply assn_list_replicate_split W (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + 0)
    (mlI x.G.n x.G.m + mlCoreZ x.G.n x.s x.k x.P) (mlCoreZ x.G.n x.s x.k x.P) 0 rfl
  refine SE.ml_tank_at 1 W (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + 0) rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  unfold mlI at hW
  sep_step from ((x.G, 0) : Graph × ℕ)
  sep_apply Wram.incAssn_eq W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G
  rw [show W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) + 0) =
    W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m) by wr_omega]
  have hadj : x.G.IsAdjList (incNbrList x.G) := isAdjList_incNbrList hS
  sep_step from (⟨x.G, incNbrList x.G, x.s, x.k, x.P, x.Lb, x.Le⟩ : MlCoreArg)
  sep_apply (Wram.incAssn_eq W (W + x.G.n + 1) (W + x.G.n + 1 + (x.G.m + x.G.m)) x.G).symm
  sep_apply ml_incAssn_join W hV
  sep_apply ml_tank_le_free_gc (W + (x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m))) 0
  sep_apply (ml_join_block (a := W) (b := W + x.G.n + 1 + (x.G.m + x.G.m) + (x.G.m + x.G.m))
    (n₁ := mlI x.G.n x.G.m) (n₂ := mlCoreZ x.G.n x.s x.k x.P)
    (l := offsets x.G.n (incNbrList x.G) ++ targets x.G.n (incNbrList x.G) ++
      targets x.G.n (incEidList x.G)) (by unfold mlI; wr_omega) (ml_length_inc hV))
  sep_step
  unfold mlBigCost mlI
  push_cast
  wr_omega

/-! ## The two cases -/

/-- The room `P` for the nodes of the decomposition of one leaf, in the large case. -/
def mlPb (s k : ℕ) : ℕ := 2 * 4 ^ (4 * k) * (s + 1) + 1

/-- The room `P` for the nodes of the decomposition, in the small case. -/
def mlPs (n k : ℕ) : ℕ := 2 * 4 ^ (4 * k) * (n + 1) + 1

lemma bagPot_lt_mlP (n k : ℕ) : 2 * bagPot k (Finset.range n) + 1 ≤ 2 * 4 ^ (4 * k) * (n + 1) + 1 := by
  have := bagPot_range_le n k
  have h : 2 * (4 ^ (4 * k) * (n + 1)) = 2 * 4 ^ (4 * k) * (n + 1) := by ring
  wr_omega

/-- The size of the work area of `ml49`. -/
def ml49Z (n m s k : ℕ) : ℕ :=
  if (2 * s) ^ (k + 2) ≤ n then mlI n m + mlCoreZ n s k (mlPb s k)
  else mlSmallZ n m (mlPs n k) s k

/-- The room for the bags, in the case that the test picks. In both cases it is at most
`s^{O(k)} (n + 1)`: in the small case `n < (2s)^{k+2}`. -/
def ml49Lb (n s k : ℕ) : ℕ :=
  if (2 * s) ^ (k + 2) ≤ n then n + 2 + n * (mlPb s k * s) else 1 + mlPs n k * (n + 1)

/-- The room for the tree edges, in the case that the test picks. -/
def ml49Le (n s k : ℕ) : ℕ :=
  if (2 * s) ^ (k + 2) ≤ n then 1 + n * (2 * (mlPb s k * mlPb s k) + 2)
  else 1 + 2 * (mlPs n k * mlPs n k)

/-- The word facts that `ml49` needs: the capped power fits, and the facts of the case. -/
def Ml49Words (w n s k : ℕ) : Prop :=
  (n + 1) * (s + s) < 2 ^ w ∧
    if (2 * s) ^ (k + 2) ≤ n then MlWords w s (mlPb s k) s k ∧ 1 + n * mlPb s k < 2 ^ w
    else MlWords w n (mlPs n k) s k

/-- **Main Lemma 4.9.** Test `(2s)^{k+2} ≤ |V(G)|` and run the case. -/
wram_def ml49 (cap big small : ℕ) (ge, n, m, s, k, W, ob, oe) {
  t := cap(n + 1, s + s, k + 2)
  q := 1
  for j in 0 .. 4 * k {
    q := q * 4
  }
  z := 0
  if t < n + 1 {
    z := big(ge, n, m, s, k, 2 * q * (s + 1) + 1, W, ob, oe)
  } else {
    z := small(ge, n, m, s, k, 2 * q * (n + 1) + 1, W, ob, oe)
  }
  return z
}

/-- The argument of `ml49`: the graph, `s`, `k`, and the sizes of the two output areas. -/
structure Ml49Arg where
  G : Graph
  s : ℕ
  k : ℕ
  Lb : ℕ
  Le : ℕ

/-- The spec of `ml49` (Main Lemma 4.9). Pre: `G` is simple and `(s, k)`-unbreakable, and
`1 ≤ k ≤ s`. Post: a `k`-lean tree decomposition `D` of `G`, written as `encLists D.bags` and
`encPairs D.treeEdges`; the work area is left as a block. -/
def ml49Spec (w : ℕ) : Spec Ml49Arg where
  pre := fun x args => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ),
    ⌜args = [ge, x.G.n, x.G.m, x.s, x.k, W, ob, oe] ∧ x.G.IsSimple ∧
      x.G.IsUnbreakable x.s x.k ∧ 1 ≤ x.k ∧ x.k ≤ x.s ∧ ml49Lb x.G.n x.s x.k ≤ x.Lb ∧
      ml49Le x.G.n x.s x.k ≤ x.Le ∧ Ml49Words w x.G.n x.s x.k ∧
      W + ml49Z x.G.n x.G.m x.s x.k < 2 ^ w ∧ ge + 2 < 2 ^ w ∧ ob + x.Lb < 2 ^ w ∧
      oe + x.Le < 2 ^ w⌝ *
    Assn.list ge x.G.encode * Assn.list W (List.replicate (ml49Z x.G.n x.G.m x.s x.k) 0) *
      Assn.list ob (List.replicate x.Lb 0) * Assn.list oe (List.replicate x.Le 0)
  post := fun x args r => ⨆ (ge : ℕ) (W : ℕ) (ob : ℕ) (oe : ℕ) (D : TreeDecomp),
    ⌜args = [ge, x.G.n, x.G.m, x.s, x.k, W, ob, oe] ∧ D.IsLean x.G x.k ∧ r = D.k ∧
      D.k ≤ 1 + x.G.n * mlPb x.s x.k + mlPs x.G.n x.k⌝ *
    Assn.list ge x.G.encode * Assn.block W (ml49Z x.G.n x.G.m x.s x.k) *
      Assn.list ob (encLists D.bags ++ List.replicate (x.Lb - (encLists D.bags).length) 0) *
      Assn.list oe (encPairs D.treeEdges ++
        List.replicate (x.Le - (encPairs D.treeEdges).length) 0)

/-- The cost of `ml49`: the test, then the case. -/
def ml49Cost (n m s k : ℕ) : ℕ :=
  30 * (k + 2) + 30 + 60 * (4 * k) +
    (if (2 * s) ^ (k + 2) ≤ n then mlBigCost n m s k (mlPb s k)
      else mlRunCost n m (mlPs n k) s k + 20 * n + 80) + 100

set_option maxHeartbeats 4000000 in
theorem ml49_meets {w : ℕ} {p : Program} {f cap big small : ℕ}
    (hp : p.procs[f]? = some (ml49 cap big small))
    (hcap : Meets w p cap ((mlCapSpec w).withCost fun x _ => 30 * x.2.2 + 30))
    (hbig : Meets w p big ((mlBigSpec w).withCost fun x _ => mlBigCost x.G.n x.G.m x.s x.k x.P))
    (hsmall : Meets w p small ((mlSmallSpec w).withCost fun x _ =>
      mlRunCost x.G.n x.G.m x.P x.s x.k + 20 * x.G.n + 80)) :
    Meets w p f ((ml49Spec w).withCost fun x _ => ml49Cost x.G.n x.G.m x.s x.k) := by
  sep_enter x with hS hunbr hk hks hLb hLe hMW hW hge hob hoe
  obtain ⟨hcw, hcase⟩ := hMW
  have h4 : 4 ^ (4 * x.k) * 4 < 2 ^ w := by
    by_cases hb : (2 * x.s) ^ (x.k + 2) ≤ x.G.n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hcase
      have := hcase.1.2.1
      unfold mlPb at this
      have h1 : 4 ^ (4 * x.k) ≤ 2 * 4 ^ (4 * x.k) * (x.s + 1) :=
        calc 4 ^ (4 * x.k) = 4 ^ (4 * x.k) * 1 := (Nat.mul_one _).symm
          _ ≤ 4 ^ (4 * x.k) * (2 * (x.s + 1)) := Nat.mul_le_mul_left _ (by wr_omega)
          _ = 2 * 4 ^ (4 * x.k) * (x.s + 1) := by ring
      wr_omega
    · rw [ite_eq_right hb] at hcase
      have := hcase.2.1
      unfold mlPs at this
      have h1 : 4 ^ (4 * x.k) ≤ 2 * 4 ^ (4 * x.k) * (x.G.n + 1) :=
        calc 4 ^ (4 * x.k) = 4 ^ (4 * x.k) * 1 := (Nat.mul_one _).symm
          _ ≤ 4 ^ (4 * x.k) * (2 * (x.G.n + 1)) := Nat.mul_le_mul_left _ (by wr_omega)
          _ = 2 * 4 ^ (4 * x.k) * (x.G.n + 1) := by ring
      wr_omega
  have h4' : 4 < 2 ^ w := by have := Nat.one_le_pow (4 * x.k) 4 (by norm_num); wr_omega
  have hk4 : 4 * x.k < 2 ^ w := by
    have := Nat.lt_pow_self (n := 4 * x.k) (a := 4) (by norm_num)
    wr_omega
  have hn1 : x.G.n + 1 < 2 ^ w := by
    have : (x.G.n + 1) * 1 ≤ (x.G.n + 1) * (x.s + x.s) := Nat.mul_le_mul_left _ (by wr_omega)
    wr_omega
  have hss : x.s + x.s < 2 ^ w := by
    have : 1 * (x.s + x.s) ≤ (x.G.n + 1) * (x.s + x.s) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_omega
  sep_step from ((x.G.n + 1, x.s + x.s, x.k + 2) : ℕ × ℕ × ℕ)
  sep_step
  sep_for fun j => ⟨[ge, x.G.n, x.G.m, x.s, x.k, W, ob, oe,
      mlCapF (x.G.n + 1) (x.s + x.s) (x.k + 2), 4 ^ j, j, 0], j ≤ 4 * x.k,
    40 * (4 * x.k - j) + (if (2 * x.s) ^ (x.k + 2) ≤ x.G.n then
      mlBigCost x.G.n x.G.m x.s x.k (mlPb x.s x.k)
      else mlRunCost x.G.n x.G.m (mlPs x.G.n x.k) x.s x.k + 20 * x.G.n + 80) + 40,
    [Assn.list ge x.G.encode, Assn.list W (List.replicate (ml49Z x.G.n x.G.m x.s x.k) 0),
      Assn.list ob (List.replicate x.Lb 0), Assn.list oe (List.replicate x.Le 0)]⟩
  · have hj4 : 4 ^ j * 4 ≤ 4 ^ (4 * x.k) * 4 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by wr_omega))
    sep_step
  · sep_step
    sep_step
    · have hb : (2 * x.s) ^ (x.k + 2) ≤ x.G.n := by
        have := (mlCapF_lt_iff (c := x.G.n + 1) (b := x.s + x.s) (by wr_omega) (x.k + 2)).mp hcond
        rw [two_mul]; wr_omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at hcase
      rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
      obtain ⟨hMW, hnP⟩ := hcase
      have hP4 := hMW.2.1
      have hPP : 2 * bagPot x.k (Finset.range x.s) + 1 ≤ mlPb x.s x.k := bagPot_lt_mlP x.s x.k
      unfold mlPb at hP4 hPP
      have hP2 : 2 * 4 ^ (4 * x.k) ≤ 2 * 4 ^ (4 * x.k) * (x.s + 1) :=
        Nat.le_mul_of_pos_right _ (by wr_omega)
      have hZ : ml49Z x.G.n x.G.m x.s x.k = mlI x.G.n x.G.m + mlCoreZ x.G.n x.s x.k (mlPb x.s x.k) := by
        rw [ml49Z, ite_eq_left_of_eq_true _ _ (eq_true hb)]
      rw [hZ] at hW
      rw [ml49Lb, ite_eq_left_of_eq_true _ _ (eq_true hb)] at hLb
      rw [ml49Le, ite_eq_left_of_eq_true _ _ (eq_true hb)] at hLe
      sep_apply (show Assn.list W (List.replicate (ml49Z x.G.n x.G.m x.s x.k) 0) =
        Assn.list W (List.replicate (mlI x.G.n x.G.m + mlCoreZ x.G.n x.s x.k (mlPb x.s x.k)) 0) by
          rw [hZ])
      sep_step from (⟨x.G, x.s, x.k, mlPb x.s x.k, x.Lb, x.Le⟩ : MlBigArg)
      sep_apply (show Assn.block W (mlI x.G.n x.G.m + mlCoreZ x.G.n x.s x.k (mlPb x.s x.k)) =
        Assn.block W (ml49Z x.G.n x.G.m x.s x.k) by rw [hZ])
      sep_step
    · have hb : ¬ (2 * x.s) ^ (x.k + 2) ≤ x.G.n := by
        have := (mlCapF_lt_iff (c := x.G.n + 1) (b := x.s + x.s) (by wr_omega) (x.k + 2)).not.mp (not_lt.mpr hcond)
        rw [two_mul]; wr_omega
      rw [ite_eq_right hb] at hcase
      rw [ite_eq_right hb]
      have hP4 := hcase.2.1
      have hPP : 2 * bagPot x.k (Finset.range x.G.n) + 1 ≤ mlPs x.G.n x.k :=
        bagPot_lt_mlP x.G.n x.k
      unfold mlPs at hP4 hPP
      have hP2 : 2 * 4 ^ (4 * x.k) ≤ 2 * 4 ^ (4 * x.k) * (x.G.n + 1) :=
        Nat.le_mul_of_pos_right _ (by wr_omega)
      have hZ : ml49Z x.G.n x.G.m x.s x.k = mlSmallZ x.G.n x.G.m (mlPs x.G.n x.k) x.s x.k := by
        rw [ml49Z, ite_eq_right hb]
      rw [hZ] at hW
      rw [ml49Lb, ite_eq_right hb] at hLb
      rw [ml49Le, ite_eq_right hb] at hLe
      sep_apply (show Assn.list W (List.replicate (ml49Z x.G.n x.G.m x.s x.k) 0) =
        Assn.list W (List.replicate (mlSmallZ x.G.n x.G.m (mlPs x.G.n x.k) x.s x.k) 0) by
          rw [hZ])
      sep_step from (⟨x.G, x.s, x.k, mlPs x.G.n x.k, x.Lb, x.Le⟩ : MlSmallArg)
      sep_apply (show Assn.block W (mlSmallZ x.G.n x.G.m (mlPs x.G.n x.k) x.s x.k) =
        Assn.block W (ml49Z x.G.n x.G.m x.s x.k) by rw [hZ])
      sep_step
  all_goals first
    | wr_omega
    | (unfold ml49Cost; push_cast; wr_omega)

end MinorDecomp
