module

public import MinorDecomp.Lean.BodlShrinkRid
import MinorDecomp.Wram.FastArithHook

/-!
# Lemma 5.11: writing the new decomposition

Two loops over the nodes in the order `ord`, after `shRid` has marked the necessary nodes in `nf`
and numbered them in `R`:

* `shBags` writes the bag of each marked node without repeats (with `shBag`), in the order
  `ord`. This is the list of bags of `shrinkTD`, without its length.
* `shEdges` writes, for each marked node `t` other than the first, the edge `(R[par t], R[t])`,
  with the number of edges in front. This is the list of tree edges of `shrinkTD`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-- The marked nodes: `nfl[t] = 1`. -/
def shMarked (nfl : List ℕ) (t : ℕ) : Bool := nfl.getD t 0 == 1

/-! ## The bags -/

/-- The words that `shBags` writes for the first `i` nodes of `ord`. -/
def shBagsOut (ord : List ℕ) (B : ℕ → List ℕ) (nfl : List ℕ) (i : ℕ) : List ℕ :=
  ((ord.take i).filter (shMarked nfl)).flatMap fun t => encList (shKeep (B t))

lemma shBagsOut_succ (ord : List ℕ) (B : ℕ → List ℕ) (nfl : List ℕ) {i : ℕ}
    (hi : i < ord.length) :
    shBagsOut ord B nfl (i + 1) = shBagsOut ord B nfl i ++
      (if shMarked nfl (ord.getD i 0) then encList (shKeep (B (ord.getD i 0))) else []) := by
  rw [shBagsOut, shBagsOut, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.filter_append, List.flatMap_append, List.getD_eq_getElem _ _ hi]
  congr 1
  by_cases h : shMarked nfl ord[i] = true <;> simp [h]

/-- A bound on the words written for the first `i` nodes. -/
def shBagsMax (ord : List ℕ) (B : ℕ → List ℕ) (i : ℕ) : ℕ :=
  ((ord.take i).map fun t => (B t).length + 1).sum

lemma shBagsMax_succ (ord : List ℕ) (B : ℕ → List ℕ) {i : ℕ} (hi : i < ord.length) :
    shBagsMax ord B (i + 1) = shBagsMax ord B i + ((B (ord.getD i 0)).length + 1) := by
  rw [shBagsMax, shBagsMax, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    List.getD_eq_getElem _ _ hi]

lemma shBagsMax_le (ord : List ℕ) (B : ℕ → List ℕ) (i : ℕ) :
    shBagsMax ord B i ≤ (ord.map fun t => (B t).length + 1).sum :=
  ((List.take_sublist i ord).map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- Write the bags of the marked nodes, in the order `ord`, without repeats. -/
wram_def shBags (bag : ℕ) (ordP, bo, bb, mk, nf, K, ob) {
  q := 0
  for i in 0 .. K {
    t := mem[ordP + i]
    if mem[nf + t] == 1 {
      r := bag(bo, bb, mk, t, ob + q)
      q := q + r
      r := 0
    }
    t := 0
  }
  return q
}

/-- Input of `shBags` and `shEdges`. -/
structure ShOutIn where
  K : ℕ
  ord : List ℕ
  par : List ℕ
  B : ℕ → List ℕ
  n : ℕ
  nfl : List ℕ
  Rl : List ℕ
  L : ℕ

/-- The spec of `shBags`. -/
def shBagsSpec (w : ℕ) : Spec ShOutIn where
  pre := fun x args => ⨆ (ordP : ℕ) (bo : ℕ) (bb : ℕ) (mk : ℕ) (nf : ℕ) (ob : ℕ),
    ⌜args = [ordP, bo, bb, mk, nf, x.K, ob] ∧ x.ord.length = x.K ∧ (∀ t ∈ x.ord, t < x.K) ∧
      x.nfl.length = x.K ∧ (∀ t < x.K, ∀ v ∈ x.B t, v < x.n) ∧
      (x.ord.map fun t => (x.B t).length + 1).sum ≤ x.L ∧ ob + x.L < 2 ^ w ∧
      mk + x.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ordP x.ord * Assn.adj bo bb x.K x.B * Assn.list mk (List.replicate x.n 0) *
    Assn.list nf x.nfl * Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ordP : ℕ) (bo : ℕ) (bb : ℕ) (mk : ℕ) (nf : ℕ) (ob : ℕ),
    ⌜args = [ordP, bo, bb, mk, nf, x.K, ob] ∧ r = (shBagsOut x.ord x.B x.nfl x.K).length⌝ *
    Assn.list ordP x.ord * Assn.adj bo bb x.K x.B * Assn.list mk (List.replicate x.n 0) *
    Assn.list nf x.nfl * Assn.list ob (shBagsOut x.ord x.B x.nfl x.K ++
      List.replicate (x.L - (shBagsOut x.ord x.B x.nfl x.K).length) 0)

/-- The cost of `shBags`. -/
def shBagsCost (x : ShOutIn) : ℕ := 90 * (x.ord.map fun t => (x.B t).length).sum + 150 * x.K + 30

set_option maxHeartbeats 1000000 in
theorem shBags_meets {w : ℕ} {p : Program} {f bag : ℕ} (hp : p.procs[f]? = some (shBags bag))
    (hbag : Meets w p bag ((shBagSpec w).withCost fun x _ => 90 * (x.2.1 x.2.2.2.1).length + 90)) :
    Meets w p f ((shBagsSpec w).withCost fun x _ => shBagsCost x) := by
  sep_enter x with hol hoK hnl hBn hL hob hmk hw1
  let rowSum : ℕ → ℕ := fun i => ((x.ord.take i).map fun t => (x.B t).length).sum
  wr_set S := (x.ord.map fun t => (x.B t).length).sum with hS
  have hsum_le : ∀ i, rowSum i ≤ S := fun i =>
    ((List.take_sublist i x.ord).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hsK := hsum_le x.K
  have hmax := shBagsMax_le x.ord x.B
  sep_step
  sep_apply (show Assn.list ob (List.replicate x.L 0) = Assn.list ob
      (shBagsOut x.ord x.B x.nfl 0 ++
        List.replicate (x.L - (shBagsOut x.ord x.B x.nfl 0).length) 0) by
    simp [shBagsOut])
  sep_for fun i => ⟨[ordP, bo, bb, mk, nf, x.K, ob, (shBagsOut x.ord x.B x.nfl i).length,
      i, 0, 0], (shBagsOut x.ord x.B x.nfl i).length ≤ shBagsMax x.ord x.B i,
    90 * (S - rowSum i) + 130 * (x.K - i) + 10,
    [Assn.list ordP x.ord, Assn.adj bo bb x.K x.B, Assn.list mk (List.replicate x.n 0),
      Assn.list nf x.nfl, Assn.list ob (shBagsOut x.ord x.B x.nfl i ++
        List.replicate (x.L - (shBagsOut x.ord x.B x.nfl i).length) 0)]⟩
  · have hil : i < x.ord.length := by wr_omega
    have hoi : x.ord[i]'hil = x.ord.getD i 0 := (List.getD_eq_getElem _ _ hil).symm
    have hti : x.ord.getD i 0 < x.K := hoK _ (by rw [← hoi]; exact List.getElem_mem hil)
    have hsucc : rowSum (i + 1) = rowSum i + (x.B (x.ord.getD i 0)).length := by
      simp only [rowSum]
      rw [List.take_add_one, List.getElem?_eq_getElem hil, Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hoi]
    have hle := hsum_le (i + 1)
    have hM := shBagsMax_succ x.ord x.B hil
    have hMK := hmax (i + 1)
    have hMKK := hmax x.K
    have hOut := shBagsOut_succ x.ord x.B x.nfl hil
    have hnt : x.nfl[x.ord.getD i 0]'(by wr_omega) = x.nfl.getD (x.ord.getD i 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hKl := length_shKeep_le (x.B (x.ord.getD i 0))
    sep_step
    rw [hoi] at ht
    subst ht
    sep_step
    · have hQ : shMarked x.nfl (x.ord.getD i 0) = true := by
        simp only [shMarked, beq_iff_eq]; rw [← hnt]; exact hcond
      simp only [hQ, ↓reduceIte] at hOut
      have hlen1 : (shBagsOut x.ord x.B x.nfl (i + 1)).length =
          (shBagsOut x.ord x.B x.nfl i).length + ((shKeep (x.B (x.ord.getD i 0))).length + 1) := by
        rw [hOut, List.length_append, encList, List.length_cons]
      sep_apply Assn.list_append ob (shBagsOut x.ord x.B x.nfl i)
      sep_step
      -- bag vertices are in range
      have hBi : ∀ v ∈ x.B (x.ord.getD i 0), v < x.n := hBn _ hti
      sep_step from (⟨x.K, x.B, x.n, x.ord.getD i 0,
        x.L - (shBagsOut x.ord x.B x.nfl i).length⟩ : ℕ × (ℕ → List ℕ) × ℕ × ℕ × ℕ)
      have jb : Assn.list ob (shBagsOut x.ord x.B x.nfl i) *
          Assn.list (ob + (shBagsOut x.ord x.B x.nfl i).length)
            (encList (shKeep (x.B (x.ord.getD i 0))) ++
              List.replicate (x.L - (shBagsOut x.ord x.B x.nfl i).length -
                ((shKeep (x.B (x.ord.getD i 0))).length + 1)) 0) =
          Assn.list ob (shBagsOut x.ord x.B x.nfl (i + 1) ++
            List.replicate (x.L - (shBagsOut x.ord x.B x.nfl (i + 1)).length) 0) := by
        rw [← Assn.list_append, hlen1, hOut, List.append_assoc, Nat.sub_sub]
      sep_apply jb
      rw [hlen1] at *
      sep_run
    · have hQ : shMarked x.nfl (x.ord.getD i 0) = false := by
        simp only [shMarked, beq_eq_false_iff_ne]; rw [← hnt]; exact hcond
      rw [hQ] at hOut
      simp only [Bool.false_eq_true, ite_false, List.append_nil] at hOut
      rw [hOut]
      sep_run
  · sep_run
  all_goals first | wr_omega | (simp; done) | (simp only [shBagsCost]; wr_omega)

/-! ## The tree edges -/

/-- The edges that `shEdges` writes for the marked nodes among `ord[1], …, ord[i-1]`. -/
def shEdgesOf (ord par nfl Rl : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (((ord.take i).drop 1).filter (shMarked nfl)).map fun t => (Rl.getD (par.getD t 0) 0, Rl.getD t 0)

lemma shEdgesOf_succ (ord par nfl Rl : List ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < ord.length) :
    shEdgesOf ord par nfl Rl (i + 1) = shEdgesOf ord par nfl Rl i ++
      (if shMarked nfl (ord.getD i 0) then
        [(Rl.getD (par.getD (ord.getD i 0) 0) 0, Rl.getD (ord.getD i 0) 0)] else []) := by
  rw [shEdgesOf, shEdgesOf, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.drop_append_of_le_length (by simp; wr_omega), List.filter_append, List.map_append,
    List.getD_eq_getElem _ _ hi]
  congr 1
  by_cases h : shMarked nfl ord[i] = true <;> simp [h]

lemma length_shEdgesOf_le (ord par nfl Rl : List ℕ) (i : ℕ) :
    (shEdgesOf ord par nfl Rl i).length ≤ i - 1 := by
  rw [shEdgesOf, List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  simp only [List.length_drop, List.length_take]
  wr_omega

/-- The words of the edges. -/
def shCells (E : List (ℕ × ℕ)) : List ℕ := E.flatMap fun e => [e.1, e.2]

lemma length_shCells (E : List (ℕ × ℕ)) : (shCells E).length = E.length + E.length := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [shCells] at ih ⊢; wr_omega

lemma shCells_append (E F : List (ℕ × ℕ)) : shCells (E ++ F) = shCells E ++ shCells F := by
  simp [shCells]

/-- Write the tree edges `(R[par t], R[t])` of the marked nodes `t` other than `ord[0]`, with their
number in front. -/
wram_def shEdges (ordP, parP, nf, R, K, ob) {
  m := 0
  for i in 1 .. K {
    t := mem[ordP + i]
    if mem[nf + t] == 1 {
      mem[ob + 1 + m + m] := mem[R + mem[parP + t]]
      mem[ob + 2 + m + m] := mem[R + t]
      m := m + 1
    }
    t := 0
  }
  mem[ob] := m
  return 1 + m + m
}

/-- The spec of `shEdges`. -/
def shEdgesSpec (w : ℕ) : Spec ShOutIn where
  pre := fun x args => ⨆ (ordP : ℕ) (parP : ℕ) (nf : ℕ) (R : ℕ) (ob : ℕ),
    ⌜args = [ordP, parP, nf, R, x.K, ob] ∧ 0 < x.K ∧ x.ord.length = x.K ∧
      (∀ t ∈ x.ord, t < x.K) ∧ x.par.length = x.K ∧ (∀ t ∈ x.par, t < x.K) ∧
      x.nfl.length = x.K ∧ x.Rl.length = x.K ∧ x.K + x.K ≤ x.L + 1 ∧ ob + x.L < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list ordP x.ord * Assn.list parP x.par * Assn.list nf x.nfl * Assn.list R x.Rl *
    Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ordP : ℕ) (parP : ℕ) (nf : ℕ) (R : ℕ) (ob : ℕ),
    ⌜args = [ordP, parP, nf, R, x.K, ob] ∧
      r = (encPairs (shEdgesOf x.ord x.par x.nfl x.Rl x.K)).length⌝ *
    Assn.list ordP x.ord * Assn.list parP x.par * Assn.list nf x.nfl * Assn.list R x.Rl *
    Assn.list ob (encPairs (shEdgesOf x.ord x.par x.nfl x.Rl x.K) ++
      List.replicate (x.L - (encPairs (shEdgesOf x.ord x.par x.nfl x.Rl x.K)).length) 0)

lemma encPairs_eq_shCells (E : List (ℕ × ℕ)) : encPairs E = E.length :: shCells E := rfl

set_option maxHeartbeats 1000000 in
theorem shEdges_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some shEdges) :
    Meets w p f ((shEdgesSpec w).withCost fun x _ => 70 * x.K + 30) := by
  sep_enter x with hK0 hol hoK hpl hpK hnl hRl hL hob hw1
  obtain ⟨L', hL'⟩ : ∃ L', x.L = L' + 1 := ⟨x.L - 1, by wr_omega⟩
  sep_step
  sep_apply (show Assn.list ob (List.replicate x.L 0) = Assn.list ob
      ((0 :: shCells (shEdgesOf x.ord x.par x.nfl x.Rl 1)) ++
        List.replicate (L' - (shCells (shEdgesOf x.ord x.par x.nfl x.Rl 1)).length) 0) by
    simp [shEdgesOf, shCells, hL', List.replicate_succ])
  sep_for fun i => ⟨[ordP, parP, nf, R, x.K, ob, (shEdgesOf x.ord x.par x.nfl x.Rl i).length,
      i, 0], 1 ≤ i,
    60 * (x.K - i) + 10,
    [Assn.list ordP x.ord, Assn.list parP x.par, Assn.list nf x.nfl, Assn.list R x.Rl,
      Assn.list ob ((0 :: shCells (shEdgesOf x.ord x.par x.nfl x.Rl i)) ++
        List.replicate (L' - (shCells (shEdgesOf x.ord x.par x.nfl x.Rl i)).length) 0)]⟩
  · have hil : i < x.ord.length := by wr_omega
    have hoi : x.ord[i]'hil = x.ord.getD i 0 := (List.getD_eq_getElem _ _ hil).symm
    have hti : x.ord.getD i 0 < x.K := hoK _ (by rw [← hoi]; exact List.getElem_mem hil)
    have hE := shEdgesOf_succ x.ord x.par x.nfl x.Rl (by wr_omega) hil
    have hEl := length_shEdgesOf_le x.ord x.par x.nfl x.Rl i
    have hCl := length_shCells (shEdgesOf x.ord x.par x.nfl x.Rl i)
    have hnt : x.nfl[x.ord.getD i 0]'(by wr_omega) = x.nfl.getD (x.ord.getD i 0) 0 :=
      (List.getD_eq_getElem _ _ _).symm
    have hpt : x.par.getD (x.ord.getD i 0) 0 < x.K := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hpK _ (List.getElem_mem _)
    sep_step
    rw [hoi] at ht
    subst ht
    sep_step
    · have hQ : shMarked x.nfl (x.ord.getD i 0) = true := by
        simp only [shMarked, beq_iff_eq]; rw [← hnt]; exact hcond
      simp only [hQ, ↓reduceIte] at hE
      have e1 : x.par.getD (x.ord.getD i 0) 0 = x.par[x.ord.getD i 0]'(by wr_omega) :=
        List.getD_eq_getElem _ _ _
      have e2 : x.Rl.getD (x.par[x.ord.getD i 0]'(by wr_omega)) 0 =
          x.Rl[x.par[x.ord.getD i 0]'(by wr_omega)]'(by rw [hRl, ← e1]; exact hpt) :=
        List.getD_eq_getElem _ _ _
      have e3 : x.Rl.getD (x.ord.getD i 0) 0 = x.Rl[x.ord.getD i 0]'(by wr_omega) :=
        List.getD_eq_getElem _ _ _
      rw [hE, shCells_append, e1, e2, e3]
      sep_step
      sep_step
      rw [lf_set_append_zeros' _ _ _ _ (by simp; wr_omega) (by wr_omega)]
      sep_step
      sep_step
      rw [lf_set_append_zeros' _ _ _ _ (by simp; wr_omega) (by wr_omega)]
      have hfin : (0 :: shCells (shEdgesOf x.ord x.par x.nfl x.Rl i) ++
            [x.Rl[x.par[x.ord.getD i 0]'(by wr_omega)]'(by rw [hRl, ← e1]; exact hpt)]) ++
            [x.Rl[x.ord.getD i 0]'(by wr_omega)] ++
            List.replicate (L' - (shCells (shEdgesOf x.ord x.par x.nfl x.Rl i)).length - 1 - 1) 0 =
          (0 :: (shCells (shEdgesOf x.ord x.par x.nfl x.Rl i) ++
            shCells [(x.Rl[x.par[x.ord.getD i 0]'(by wr_omega)]'(by rw [hRl, ← e1]; exact hpt),
              x.Rl[x.ord.getD i 0]'(by wr_omega))])) ++
            List.replicate (L' - (shCells (shEdgesOf x.ord x.par x.nfl x.Rl i) ++
              shCells [(x.Rl[x.par[x.ord.getD i 0]'(by wr_omega)]'(by rw [hRl, ← e1]; exact hpt),
                x.Rl[x.ord.getD i 0]'(by wr_omega))]).length) 0 := by
        simp only [shCells, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.length_append, List.length_cons, List.length_nil, List.cons_append,
          List.append_assoc]
        congr 4
      rw [hfin]
      sep_run
    · have hQ : shMarked x.nfl (x.ord.getD i 0) = false := by
        simp only [shMarked, beq_eq_false_iff_ne]; rw [← hnt]; exact hcond
      rw [hQ] at hE
      simp only [Bool.false_eq_true, ite_false, List.append_nil] at hE
      rw [hE]
      sep_run
  · have hEl := length_shEdgesOf_le x.ord x.par x.nfl x.Rl x.K
    have hCl := length_shCells (shEdgesOf x.ord x.par x.nfl x.Rl x.K)
    have hfin : ((0 :: shCells (shEdgesOf x.ord x.par x.nfl x.Rl x.K)) ++
        List.replicate (L' - (shCells (shEdgesOf x.ord x.par x.nfl x.Rl x.K)).length) 0).set 0
          (shEdgesOf x.ord x.par x.nfl x.Rl x.K).length =
        encPairs (shEdgesOf x.ord x.par x.nfl x.Rl x.K) ++ List.replicate
          (x.L - (encPairs (shEdgesOf x.ord x.par x.nfl x.Rl x.K)).length) 0 := by
      rw [encPairs_eq_shCells, List.cons_append, List.set_cons_zero, List.cons_append,
        List.length_cons, hL', Nat.add_sub_add_right]
    sep_step
    rw [hfin]
    sep_run
    simp only [encPairs_eq_shCells, List.length_cons, length_shCells]; wr_omega
  all_goals first | wr_omega | simp [shEdgesOf]

end MinorDecomp
