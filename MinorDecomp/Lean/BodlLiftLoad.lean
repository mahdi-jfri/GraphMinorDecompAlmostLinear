module

public import MinorDecomp.Lean.BodlLiftArr
public import MinorDecomp.Lean.CliqTD
public import MinorDecomp.Lean.UnbrLeanSolveAdj
public import MinorDecomp.Lean.BodlTree
public import MinorDecomp.Lean.BodlUnc
import MinorDecomp.Wram.FastArithHook

/-!
# Loading a tree decomposition into the structure of Lemma 3.16

`tdLoad` reads a tree decomposition `D` of `G` from `D.encode` and builds the data structure of
Lemma 3.16 (`cliqInit`, `CliqTD.lean`). It writes the bags as adjacency arrays (`tdBagArr`), writes
the tree as a graph `bdTreeGraph D` and builds its incidence lists (`Wram.incBuild`), which are the
adjacency arrays of the tree (`treeAdj_incNbrList`), and then calls `cliqInit`. It takes
`O(|D.encode| + |V(G)|)` time. Its result is the order `ord` and the array `top` of Lemma 3.16;
the rest of its work area is left as scratch.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The tree of `D` as a graph. -/
def bdTreeGraph (D : TreeDecomp) : Graph := ⟨D.k, D.treeEdges⟩

lemma treeGraph_isSimple {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) :
    (bdTreeGraph D).IsSimple :=
  ⟨fun e he => ⟨(hD.1 e he).1, (hD.1 e he).2.1⟩, fun e he => (hD.1 e he).2.2, hD.2.1⟩

/-- The incidence lists of the tree are adjacency arrays of the tree. -/
lemma treeAdj_incNbrList {G : Graph} {D : TreeDecomp} (hD : D.IsTreeDecomposition G) :
    TreeAdj D (incNbrList (bdTreeGraph D)) := by
  have hS := treeGraph_isSimple hD
  refine ⟨fun u _ v hv => incNbrList_lt hS.1 hv, fun u v => ?_,
    fun u _ => ml_incNbrList_nodup hS u⟩
  rw [ml_mem_incNbrList_iff hS]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (Fin.ext h), h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (congrArg Fin.val h), h2⟩

/-- The words of `tdLoad` before the arrays of `cliqInit`: the bag arrays, the tree as a graph,
and its incidence lists. -/
def tdLoadA (D : TreeDecomp) : ℕ :=
  (D.k + 1) + start (bagFn D.bags) D.k + (1 + (D.treeEdges.length + D.treeEdges.length + 1)) +
    (D.k + 1 + (D.treeEdges.length + D.treeEdges.length) +
      (D.treeEdges.length + D.treeEdges.length))

/-- The size of the work area of `tdLoad`. -/
def tdLoadZ (D : TreeDecomp) (n : ℕ) : ℕ := tdLoadA D + (D.k + D.k + n)

/-- The cost of `tdLoad`. -/
def tdLoadCost (D : TreeDecomp) (n : ℕ) : ℕ := 400 * D.encode.length + 20 * n + 400

/-- Turn the clear cells `list a (replicate n 0)`, the atom at place `i`, into a tank, paying `n`
credits (as `SE.ml_tank_at` of `UnbrLeanSolve.lean`). -/
theorem SE.tl_tank_at {w : ℕ} {p : Program} {names : List String} {l : List ℕ}
    {c : ℤ} {Hs : List Assn} (i a n : ℕ) (hi : Hs[i]? = some (Assn.list a (List.replicate n 0)))
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : SE w p names l (c - (n : ℤ)) (Hs.set i (Assn.tank a n)) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  unfold SE at h ⊢
  have h1 : Hs = Hs.take i ++ Assn.list a (List.replicate n 0) :: Hs.drop (i + 1) := by
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have h2 : Hs.set i (Assn.tank a n) = Hs.take i ++ Assn.tank a n :: Hs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left_of_eq_true _ _ (eq_true hlt)]
  have heq : (fun ρ => ⌜ρ = argRegs l⌝ * $ c * Hs.prod) =
      (fun ρ => ⌜ρ = argRegs l⌝ * $ (c - (n : ℤ)) * (Hs.set i (Assn.tank a n)).prod) := by
    funext ρ
    rw [h2]
    conv_lhs => rw [h1]
    rw [List.prod_append, List.prod_cons, List.prod_append, List.prod_cons, Assn.tank, Assn.free]
    have hcr : $ c = $ (c - (n : ℤ)) * $ (n : ℤ) := by
      rw [← Assn.credits_add]; congr 1; wr_omega
    rw [hcr]; ac_rfl
  rwa [heq]

/-- A tank of no cells is nothing. -/
lemma tl_tank_zero (a : ℕ) : Assn.tank a 0 = 1 := by
  simp [Assn.tank, Assn.free]

private lemma tl_split5 (W a b c d e : ℕ) :
    Assn.list W (List.replicate (a + b + c + d + e) 0) =
      Assn.list W (List.replicate a 0) * Assn.list (W + a) (List.replicate b 0) *
        Assn.list (W + a + b) (List.replicate c 0) *
        Assn.list (W + a + b + c) (List.replicate d 0) *
        Assn.list (W + a + b + c + d) (List.replicate e 0) := by
  rw [list_replicate_split W (a + b + c + d) e, list_replicate_split W (a + b + c) d,
    list_replicate_split W (a + b) c, list_replicate_split W a b]
  simp only [Nat.add_assoc]

/-- The scratch of `tdLoad`: the bag arrays, the tree as a graph, and its incidence lists. -/
private lemma tl_join (W K S m : ℕ) (F T E : ℕ → List ℕ) (enc : List ℕ) (hS : start F K = S)
    (henc : enc.length = 1 + (m + m + 1)) (hT : start T K = m + m) (hE : start E K = m + m) :
    Assn.adj W (W + K + 1) K F * Assn.list (W + K + 1 + S) enc *
        Assn.adj (W + K + 1 + S + 1 + (m + m + 1)) (W + K + 1 + S + 1 + (m + m + 1) + K + 1) K T *
        Assn.list (W + K + 1 + S + 1 + (m + m + 1) + K + 1 + (m + m)) (targets K E) ≤
      Assn.block W (K + 1 + S + (1 + (m + m + 1)) + (K + 1 + (m + m) + (m + m))) := by
  unfold Assn.adj
  have e1 : (offsets K F).length = K + 1 := length_offsets K F
  have e2 : (targets K F).length = S := by rw [length_targets, hS]
  have e4 : (offsets K T).length = K + 1 := length_offsets K T
  have e5 : (targets K T).length = m + m := by rw [length_targets, hT]
  have e6 : (targets K E).length = m + m := by rw [length_targets, hE]
  have heq : Assn.list W (offsets K F) * Assn.list (W + K + 1) (targets K F) *
      Assn.list (W + K + 1 + S) enc *
      (Assn.list (W + K + 1 + S + 1 + (m + m + 1)) (offsets K T) *
        Assn.list (W + K + 1 + S + 1 + (m + m + 1) + K + 1) (targets K T)) *
      Assn.list (W + K + 1 + S + 1 + (m + m + 1) + K + 1 + (m + m)) (targets K E) =
      Assn.list W (offsets K F ++ targets K F ++ enc ++ offsets K T ++ targets K T ++
        targets K E) := by
    rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append,
      Assn.list_append]
    simp only [List.length_append, e1, e2, e4, e5, henc]
    simp only [Nat.add_assoc, mul_assoc]
  rw [heq]
  exact Assn.list_le_block (by simp only [List.length_append, e1, e2, e4, e5, e6, henc]; wr_omega)

/-- Load the decomposition at `dd` (of a graph with `n` vertices) into the structure of
Lemma 3.16, in the work area at `W`. The result is the address of `ord`. -/
wram_def tdLoad (bagArr cp ibd cini : ℕ) (dd, n, W) {
  K := mem[dd]
  p := bagArr(dd, K, W, W + K + 1)
  S := mem[W + K]
  X := W + K + 1 + S
  m := mem[dd + p]
  mem[X] := K
  z := cp(dd + p, X + 1, m + m + 1)
  h := X + 1 + (m + m + 1)
  z := ibd(X, h)
  h2 := h + K + 1 + (m + m) + (m + m)
  z := cini(h, h + K + 1, K, W, W + K + 1, n, h2)
  return h2
}

/-- The spec of `tdLoad`. Pre: `D` is a tree decomposition of `G`, written at `dd`. Post: the
structure of Lemma 3.16 for `D`: `ord` at the result `W + tdLoadA D` and `top` after `ord` and the
parent array. -/
def tdLoadSpec (w : ℕ) : Spec (Graph × TreeDecomp) where
  pre := fun (G, D) args => ⨆ (dd : ℕ) (W : ℕ),
    ⌜args = [dd, G.n, W] ∧ D.IsTreeDecomposition G ∧ dd + D.encode.length < 2 ^ w ∧
      W + tdLoadZ D G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dd D.encode * Assn.list W (List.replicate (tdLoadZ D G.n) 0)
  post := fun (G, D) args r => ⨆ (dd : ℕ) (W : ℕ) (ord : List ℕ) (par : List ℕ) (top : List ℕ),
    ⌜args = [dd, G.n, W] ∧ r = W + tdLoadA D ∧ RootedOrder D ord par ∧ CliqData G D ord top⌝ *
    Assn.list dd D.encode * Assn.block W (tdLoadA D) * Assn.list (W + tdLoadA D) ord *
      Assn.list (W + tdLoadA D + D.k) par * Assn.list (W + tdLoadA D + D.k + D.k) top

set_option maxHeartbeats 4000000 in
theorem tdLoad_meets {w : ℕ} {p : Program} {f bagArr cp ibd cini : ℕ}
    (hp : p.procs[f]? = some (tdLoad bagArr cp ibd cini))
    (hba : Meets w p bagArr ((tdBagArrSpec w).withCost fun x _ => 60 * (encLists x.1).length + 30))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hibd : Meets w p ibd ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hcini : Meets w p cini ((cliqInitSpec w).withCost fun x _ =>
      cliqInitCost x.G.n x.D.k (start (cliqBags x.D) x.D.k))) :
    Meets w p f ((tdLoadSpec w).withCost fun x _ => tdLoadCost x.2 x.1.n) := by
  sep_enter ⟨G, D⟩ with hD hdd hW hw1
  have hK : D.k = D.bags.length := rfl
  have hm := TreeDecomp.treeEdges_length_succ hD
  have hEn : D.encode = encLists D.bags ++ encPairs D.treeEdges := rfl
  have hEl : (encLists D.bags).length = 1 + (D.bags.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hSK := start_bagFn_take D.bags (le_refl D.bags.length)
  rw [List.take_length] at hSK
  have hP := length_encPairs D.treeEdges
  have hELen : D.encode.length = (encLists D.bags).length + (encPairs D.treeEdges).length := by
    rw [hEn, List.length_append]
  unfold tdLoadZ tdLoadA at hW ⊢
  sep_apply tl_split5 W (D.k + 1) (start (bagFn D.bags) D.k)
    (1 + (D.treeEdges.length + D.treeEdges.length + 1))
    (D.k + 1 + (D.treeEdges.length + D.treeEdges.length) +
      (D.treeEdges.length + D.treeEdges.length)) (D.k + D.k + G.n)
  sep_apply list_replicate_split (W + (D.k + 1) + start (bagFn D.bags) D.k) 1
    (D.treeEdges.length + D.treeEdges.length + 1)
  rw [hEn]
  have hK0 : (encLists D.bags ++ encPairs D.treeEdges)[0]'(by simp [encLists]) =
      D.bags.length := by simp [encLists]
  sep_step
  rw [hK0] at hK_1
  subst hK_1
  rw [hK]
  sep_step from ((D.bags, encPairs D.treeEdges) : List (List ℕ) × List ℕ)
  subst hp_1
  sep_apply (adj_eq W (W + D.bags.length + 1) D.bags.length (bagFn D.bags)).symm
  have hlo := length_offsets D.bags.length (bagFn D.bags)
  have hO : (offsets D.bags.length (bagFn D.bags))[D.bags.length]'(by wr_omega) =
      start (bagFn D.bags) D.bags.length := by
    rw [← List.getD_eq_getElem _ 0, offsets_getD (bagFn D.bags) (le_refl _)]
  sep_step
  rw [hO] at hS
  subst hS
  sep_step
  subst hX
  have hm0 : (encLists D.bags ++ encPairs D.treeEdges)[(encLists D.bags).length]'(by
      simp [encPairs]) = D.treeEdges.length := by
    rw [List.getElem_append_right (by simp)]; simp [encPairs]
  sep_step
  rw [hm0] at hm_1
  subst hm_1
  rw [show W + (D.bags.length + 1) + start (bagFn D.bags) D.bags.length =
    W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length by wr_omega]
  sep_step
  sep_apply Assn.list_append dd (encLists D.bags) (encPairs D.treeEdges)
  sep_step from ((encPairs D.treeEdges,
    List.replicate (D.treeEdges.length + D.treeEdges.length + 1) 0) : List ℕ × List ℕ)
  have hXe : Assn.list (W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length)
        ((List.replicate 1 0).set 0 D.bags.length) *
      Assn.list (W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length + 1)
        (encPairs D.treeEdges) =
      Assn.list (W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length)
        (bdTreeGraph D).encode := by
    simp [Graph.encode, bdTreeGraph, TreeDecomp.k]
  sep_apply hXe
  sep_apply (Assn.list_append dd (encLists D.bags) (encPairs D.treeEdges)).symm
  sep_step
  subst hh
  rw [show W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length +
      (1 + (D.treeEdges.length + D.treeEdges.length + 1)) =
    W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length + 1 +
      (D.treeEdges.length + D.treeEdges.length + 1) by wr_omega]
  rw [show D.bags.length + 1 + (D.treeEdges.length + D.treeEdges.length) +
      (D.treeEdges.length + D.treeEdges.length) =
    (bdTreeGraph D).n + 1 + ((bdTreeGraph D).m + (bdTreeGraph D).m) +
      ((bdTreeGraph D).m + (bdTreeGraph D).m) + 0 from rfl]
  refine SE.tl_tank_at 1 _ _ rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  have hTGv : (bdTreeGraph D).IsValid := (treeGraph_isSimple hD).1
  sep_step from ((bdTreeGraph D, 0) : Graph × ℕ)
  sep_step
  subst hh2
  have hTA := treeAdj_incNbrList hD
  sep_apply incAssn_eq (W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length + 1 +
      (D.treeEdges.length + D.treeEdges.length + 1))
    (W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length + 1 +
      (D.treeEdges.length + D.treeEdges.length + 1) + (bdTreeGraph D).n + 1)
    (W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length + 1 +
      (D.treeEdges.length + D.treeEdges.length + 1) + (bdTreeGraph D).n + 1 +
        ((bdTreeGraph D).m + (bdTreeGraph D).m)) (bdTreeGraph D)
  sep_apply adj_eq W (W + D.bags.length + 1) D.bags.length (bagFn D.bags)
  rw [show Assn.adj W (W + D.bags.length + 1) D.bags.length (bagFn D.bags) =
    Assn.adj W (W + D.k + 1) D.k (cliqBags D) from rfl]
  rw [show (bdTreeGraph D).n = D.k from rfl]
  rw [show W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length + 1 +
      (D.treeEdges.length + D.treeEdges.length + 1) +
        (D.k + 1 + ((bdTreeGraph D).m + (bdTreeGraph D).m) + ((bdTreeGraph D).m + (bdTreeGraph D).m) + 0) =
    W + D.bags.length + 1 + start (bagFn D.bags) D.bags.length + 1 +
      (D.treeEdges.length + D.treeEdges.length + 1) + D.bags.length + 1 +
        (D.treeEdges.length + D.treeEdges.length) + (D.treeEdges.length + D.treeEdges.length) by
    simp only [bdTreeGraph, Graph.m, TreeDecomp.k]; wr_omega]
  rw [show D.bags.length + D.bags.length + G.n = D.k + D.k + G.n + 0 from rfl]
  refine SE.tl_tank_at 0 _ _ rfl ?_
  simp only [List.set_cons_zero]
  sep_step from (⟨G, D, incNbrList (bdTreeGraph D), 0⟩ : CliqInitIn)
  rw [show D.bags.length = D.k from rfl, show (bdTreeGraph D).m = D.treeEdges.length from rfl]
  have hTGv' := hTGv
  have hSt : start (incNbrList (bdTreeGraph D)) D.k = D.treeEdges.length + D.treeEdges.length :=
    start_incNbrList_eq hTGv
  have hSe : start (incEidList (bdTreeGraph D)) D.k = D.treeEdges.length + D.treeEdges.length := by
    rw [start_incEidList_eq]; exact hSt
  have hencl : (bdTreeGraph D).encode.length = 1 + (D.treeEdges.length + D.treeEdges.length + 1) := by
    simp [Graph.encode, bdTreeGraph, hP]; wr_omega
  sep_apply tl_join W D.k (start (bagFn D.bags) D.k) D.treeEdges.length (cliqBags D)
    (incNbrList (bdTreeGraph D)) (incEidList (bdTreeGraph D)) (bdTreeGraph D).encode rfl hencl hSt hSe
  rw [show W + D.k + 1 + start (bagFn D.bags) D.k + 1 + (D.treeEdges.length + D.treeEdges.length + 1) +
      D.k + 1 + (D.treeEdges.length + D.treeEdges.length) +
        (D.treeEdges.length + D.treeEdges.length) =
    W + (D.k + 1 + start (bagFn D.bags) D.k + (1 + (D.treeEdges.length + D.treeEdges.length + 1)) +
      (D.k + 1 + (D.treeEdges.length + D.treeEdges.length) +
        (D.treeEdges.length + D.treeEdges.length))) by wr_omega]
  rw [← hEn]
  sep_step
  simp only [tdLoadA]
  sep_entail
  all_goals
    have hSS : start (bagFn D.bags) D.k = start (bagFn D.bags) D.bags.length := rfl
    have hcb : start (cliqBags D) D.k = start (bagFn D.bags) D.bags.length := rfl
    first
      | wr_omega
      | (simp only [tdLoadCost, incBuildCost, cliqInitCost]; push_cast; wr_omega)

end MinorDecomp
