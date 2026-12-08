module

public import MinorDecomp.Lean.BodlSmallLift
public import MinorDecomp.Lean.BodlBigMath
import MinorDecomp.Wram.FastArithHook

/-!
# Writing the decomposition of Lemma 5.5

In Lemma 5.5 each `w ∈ I` goes into the bag of the node `T[i]` that the query gave. To write the
bags in one pass, the program needs, for each node `t`, the list of the `i` with `T[i] = t`. It gets
these lists as the incidence lists of a star `bgH T K`: the graph on `K + 1` vertices with one
edge `(T[i], K)` for each `i`. Edge `i` is incident with the node `T[i]`, so the edge numbers at
`t < K` are the wanted list (`mem_incEidList_bgH`). Building these incidence lists takes
`O(K + |I|)` time (`Wram.incBuild`).

`bgOut` writes this star, builds its incidence lists, then writes the bags with `lfBags` and copies
the tree edges of `D`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

/-! ## The star of the answers -/

/-- The star with one edge `(T[i], K)` for each `i`. -/
def bgH (T : List ℕ) (K : ℕ) : Graph := ⟨K + 1, (List.range T.length).map fun i => (T.getD i 0, K)⟩

/-- The pairs `[T[i], K]`, as the star writes its edges. -/
def bgPairCells (T : List ℕ) (K : ℕ) : List ℕ :=
  (List.range T.length).flatMap fun i => [T.getD i 0, K]

lemma bgH_encode (T : List ℕ) (K : ℕ) :
    (bgH T K).encode = [K + 1, T.length] ++ bgPairCells T K := by
  simp [bgH, Graph.encode, encPairs, bgPairCells, List.flatMap_map]

lemma bgH_m (T : List ℕ) (K : ℕ) : (bgH T K).m = T.length := by simp [bgH, Graph.m]

lemma bgH_isValid {T : List ℕ} {K : ℕ} (hT : ∀ i < T.length, T.getD i 0 < K) :
    (bgH T K).IsValid := by
  intro e he
  simp only [bgH, List.mem_map, List.mem_range] at he
  obtain ⟨i, hi, rfl⟩ := he
  exact ⟨by have := hT i hi; simp only [bgH]; wr_omega, by simp [bgH]⟩

/-- The edge numbers at a node `t < K` of the star are the `i` with `T[i] = t`. -/
lemma mem_incEidList_bgH {T : List ℕ} {K t j : ℕ} (ht : t < K) :
    j ∈ incEidList (bgH T K) t ↔ j < T.length ∧ T.getD j 0 = t := by
  simp only [incEidList, List.mem_map, Prod.exists, exists_eq_right, mem_incidences_iff,
    bgH_m, Joins]
  constructor
  · rintro ⟨v, hj, h⟩
    have he : (bgH T K).edges.getD j (0, 0) = (T.getD j 0, K) := by
      simp [bgH, List.getD_eq_getElem?_getD, hj]
    rw [he] at h
    simp only at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨hj, h1⟩
    · wr_omega
  · rintro ⟨hj, h⟩
    have he : (bgH T K).edges.getD j (0, 0) = (T.getD j 0, K) := by
      simp [bgH, List.getD_eq_getElem?_getD, hj]
    exact ⟨K, hj, by rw [he]; exact Or.inl ⟨h, rfl⟩⟩

/-- The vertices of `I` that go into the bag of node `t`. -/
def bgEx (Il T : List ℕ) (K : ℕ) (t : ℕ) : List ℕ :=
  (incEidList (bgH T K) t).map fun j => Il.getD j 0

lemma mem_bgEx {Il T : List ℕ} {K t : ℕ} (ht : t < K) (hTl : T.length = Il.length)
    (hnd : Il.Nodup) (v : ℕ) :
    v ∈ bgEx Il T K t ↔ v ∈ Il ∧ T.getD (Il.idxOf v) 0 = t := by
  simp only [bgEx, List.mem_map, mem_incEidList_bgH ht]
  constructor
  · rintro ⟨j, ⟨hj, hjt⟩, rfl⟩
    have hjI : j < Il.length := by wr_omega
    rw [List.getD_eq_getElem _ _ hjI, hnd.idxOf_getElem]
    exact ⟨List.getElem_mem hjI, hjt⟩
  · rintro ⟨hv, hvt⟩
    refine ⟨Il.idxOf v, ⟨by rw [hTl]; exact List.idxOf_lt_length_of_mem hv, hvt⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv), List.getElem_idxOf]

/-- The words of `(bigLiftTD φ (bgEx I T K) D).encode`: what `lfBags` writes with the lists of the
star, between the number of nodes and the tree edges. -/
lemma bigLiftTD_encode (phl Il T : List ℕ) (D : TreeDecomp) :
    (bigLiftTD phl (bgEx Il T D.k) D).encode =
      [D.k] ++ lfFlat phl Il (incEidList (bgH T D.k)) D.bags D.bags.length ++
        encPairs D.treeEdges := by
  simp only [TreeDecomp.encode, encLists, bigLiftTD, lfFlat, lfBagsPre, lfOut, bgEx,
    List.length_map, List.length_range, TreeDecomp.k]
  rfl

/-! ## Writing the star -/

/-- Write the pairs `[T[i], K]` for `i < KI`, with `T` at `tw`. -/
wram_def bgPairs (tw, KI, K, ob) {
  for i in 0 .. KI {
    mem[ob + i + i] := mem[tw + i]
    mem[ob + i + i + 1] := K
  }
  return 0
}

lemma length_bgPairCells_take (T : List ℕ) (K i : ℕ) (hi : i ≤ T.length) :
    ((List.range i).flatMap fun j => [T.getD j 0, K]).length = i + i := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (by wr_omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    wr_omega

lemma length_bgPairCells (T : List ℕ) (K : ℕ) :
    (bgPairCells T K).length = T.length + T.length :=
  length_bgPairCells_take T K T.length (le_refl _)

/-- The spec of `bgPairs`. -/
def bgPairsSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (T, K) args => ⨆ (tw : ℕ) (ob : ℕ),
    ⌜args = [tw, T.length, K, ob] ∧ ob + (T.length + T.length) < 2 ^ w ∧ K < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list tw T * Assn.list ob (List.replicate (T.length + T.length) 0)
  post := fun (T, K) args r => ⨆ (tw : ℕ) (ob : ℕ),
    ⌜args = [tw, T.length, K, ob] ∧ r = 0⌝ *
    Assn.list tw T * Assn.list ob (bgPairCells T K)

set_option maxHeartbeats 1000000 in
theorem bgPairs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some bgPairs) :
    Meets w p f ((bgPairsSpec w).withCost fun x _ => 40 * x.1.length + 20) := by
  sep_enter ⟨T, K⟩ with hob hK hw1
  sep_apply (show Assn.list ob (List.replicate (T.length + T.length) 0) = Assn.list ob
      ((List.range 0).flatMap (fun j => [T.getD j 0, K]) ++
        List.replicate (T.length + T.length - (0 + 0)) 0) by simp)
  sep_for fun i => ⟨[tw, T.length, K, ob, i], i ≤ T.length, 25 * (T.length - i) + 5,
    [Assn.list tw T,
      Assn.list ob ((List.range i).flatMap (fun j => [T.getD j 0, K]) ++
        List.replicate (T.length + T.length - (i + i)) 0)]⟩
  · have hi : i < T.length := by wr_omega
    have hl := length_bgPairCells_take T K i (by wr_omega)
    have hT : T[i] = T.getD i 0 := (List.getD_eq_getElem _ _ hi).symm
    sep_step
    rw [lf_set_append_zeros' _ _ _ _ hl (by wr_omega)]
    sep_step
    rw [lf_set_append_zeros' _ _ _ _ (by simp only [List.length_append, hl,
        List.length_singleton]) (by wr_omega), hT,
      show (List.range i).flatMap (fun j => [T.getD j 0, K]) ++ [T.getD i 0] ++ [K] =
        (List.range (i + 1)).flatMap (fun j => [T.getD j 0, K]) by
        rw [List.range_succ, List.flatMap_append]; simp,
      show T.length + T.length - (i + i) - 1 - 1 = T.length + T.length - ((i + 1) + (i + 1)) by
        wr_omega]
  · rw [show T.length + T.length - (T.length + T.length) = 0 by wr_omega, List.replicate_zero,
      List.append_nil]
    sep_run

/-! ## Finding the tree edges -/

private lemma bo_getElem_last (a : ℕ) (P : List ℕ) (l : ℕ)
    (h : 1 + P.length < (a :: (P ++ [l])).length) : (a :: (P ++ [l]))[1 + P.length] = l := by
  simp [show 1 + P.length = P.length + 1 by wr_omega]

/-- Skip the `K` bags at `dd`; the result is the place of the words after them. -/
wram_def tdSkip (dd, K) {
  p := 1
  for t in 0 .. K {
    l := mem[dd + p]
    p := p + l + 1
    l := 0
  }
  return p
}

/-- The spec of `tdSkip`: the bags `ls` with the words `E` after them. -/
def tdSkipSpec (w : ℕ) : Spec (List (List ℕ) × List ℕ) where
  pre := fun (ls, E) args => ⨆ (dd : ℕ),
    ⌜args = [dd, ls.length] ∧ dd + (encLists ls ++ E).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dd (encLists ls ++ E)
  post := fun (ls, E) args r => ⨆ (dd : ℕ),
    ⌜args = [dd, ls.length] ∧ r = (encLists ls).length⌝ * Assn.list dd (encLists ls ++ E)

set_option maxHeartbeats 1000000 in
theorem tdSkip_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some tdSkip) :
    Meets w p f ((tdSkipSpec w).withCost fun x _ => 30 * (encLists x.1).length + 20) := by
  sep_enter ⟨ls, E⟩ with hdd hw1
  have hEl : (encLists ls).length = 1 + (ls.flatMap encList).length := by
    simp [encLists]; wr_omega
  have hKf := length_le_flatMap_encList ls
  sep_step
  sep_for fun t => ⟨[dd, ls.length, 1 + ((ls.take t).flatMap encList).length, t, 0],
    t ≤ ls.length,
    20 * ((ls.flatMap encList).length - ((ls.take t).flatMap encList).length) + 5,
    [Assn.list dd (encLists ls ++ E)]⟩
  · have ht : t < ls.length := by wr_omega
    have hsplit := encLists_split ls ht E
    have hPs := length_flatMap_encList_take_succ ls ht
    have hPle := length_flatMap_encList_take_le ls (t + 1)
    have hread : ((ls.length :: ((ls.take t).flatMap encList ++ [ls[t].length])) ++ ls[t] ++
          ((ls.drop (t + 1)).flatMap encList ++ E))[1 +
            ((ls.take t).flatMap encList).length]'(by simp; wr_omega) = ls[t].length := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      exact bo_getElem_last _ _ _ _
    rw [hsplit]
    sep_step
    rw [hread] at hl
    subst hl
    rw [← hsplit]
    sep_step
    sep_step
  · rw [List.take_length]
    sep_run

/-! ## The output -/

/-- The offsets of the edge numbers are those of the neighbours. -/
lemma bo_offsets_eid (n : ℕ) (G : Graph) : offsets n (incNbrList G) = offsets n (incEidList G) := by
  have h : start (incEidList G) = start (incNbrList G) := funext (start_incEidList_eq G)
  rw [offsets, offsets, h]

/-- The star and its incidence lists make one block. -/
lemma bo_join (X a : ℕ) (H : Graph) (hH : H.IsValid) (ha : H.encode.length = a) :
    Assn.list X H.encode * incAssn (X + a) (X + a + H.n + 1) (X + a + H.n + 1 + (H.m + H.m)) H ≤
      Assn.block X (a + (H.n + 1 + (H.m + H.m) + (H.m + H.m))) := by
  have h1 := length_offsets H.n (incNbrList H)
  have h2 := length_targets_incNbrList hH
  have h3 := length_targets_incEidList hH
  have e : Assn.list X H.encode * incAssn (X + a) (X + a + H.n + 1)
      (X + a + H.n + 1 + (H.m + H.m)) H =
      Assn.list X (H.encode ++ offsets H.n (incNbrList H) ++ targets H.n (incNbrList H) ++
        targets H.n (incEidList H)) := by
    rw [incAssn_eq_lists, Assn.list_append, Assn.list_append, Assn.list_append]
    simp only [List.length_append, h1, h2, ha, mul_assoc, Nat.add_assoc]
  rw [e]
  exact Assn.list_le_block (by simp only [List.length_append, h1, h2, h3, ha]; wr_omega)

/-- The size of the work area of `bgOut`: the star, then its incidence lists. -/
def bgOutZ (K KI : ℕ) : ℕ := 1 + 1 + (KI + KI) + (K + 1 + 1 + (KI + KI) + (KI + KI))

/-- The cost of `bgOut`. -/
def bgOutCost (D : TreeDecomp) (KI : ℕ) : ℕ := 200 * D.encode.length + 500 * KI + 40 * D.k + 400

/-- Write `(bigLiftTD φ (bgEx I T K) D).encode` at `ob`: `ph` holds `φ`, `dd` holds `D.encode`,
`pI` holds the `KI` vertices of `I`, `tw` holds `T`, and `X` is a work area. The result is the
number of words written. -/
wram_def bgOut (bags cp pairs ibd skp : ℕ) (ph, dd, pI, KI, tw, X, ob) {
  K := mem[dd]
  mem[X] := K + 1
  mem[X + 1] := KI
  z := pairs(tw, KI, K, X + 2)
  h := X + 2 + (KI + KI)
  z := ibd(X, h)
  mem[ob] := K
  q := bags(ph, dd, K, h, h + K + 2 + (KI + KI), pI, ob + 1)
  p := skp(dd, K)
  e := mem[dd + p]
  z := cp(dd + p, ob + 1 + q, e + e + 1)
  return 1 + q + e + e + 1
}

/-- The argument of `bgOut`: the map `φ = phl[·]`, the vertices `Il`, the decomposition `D`, the
answers `T`, and the size `L` of the output area. -/
structure BgOutArg where
  phl : List ℕ
  Il : List ℕ
  D : TreeDecomp
  T : List ℕ
  L : ℕ

/-- The spec of `bgOut`. -/
def bgOutSpec (w : ℕ) : Spec BgOutArg where
  pre := fun x args => ⨆ (ph : ℕ) (dd : ℕ) (pI : ℕ) (tw : ℕ) (X : ℕ) (ob : ℕ),
    ⌜args = [ph, dd, pI, x.Il.length, tw, X, ob] ∧ (∀ b ∈ x.D.bags, ∀ y ∈ b, y < x.phl.length) ∧
      x.T.length = x.Il.length ∧ (∀ i < x.T.length, x.T.getD i 0 < x.D.k) ∧
      (bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode.length ≤ x.L ∧ ob + x.L < 2 ^ w ∧
      dd + x.D.encode.length < 2 ^ w ∧ X + bgOutZ x.D.k x.Il.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ph x.phl * Assn.list dd x.D.encode * Assn.list pI x.Il * Assn.list tw x.T *
      Assn.list X (List.replicate (bgOutZ x.D.k x.Il.length) 0) *
      Assn.list ob (List.replicate x.L 0)
  post := fun x args r => ⨆ (ph : ℕ) (dd : ℕ) (pI : ℕ) (tw : ℕ) (X : ℕ) (ob : ℕ),
    ⌜args = [ph, dd, pI, x.Il.length, tw, X, ob] ∧
      r = (bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode.length⌝ *
    Assn.list ph x.phl * Assn.list dd x.D.encode * Assn.list pI x.Il * Assn.list tw x.T *
      Assn.block X (bgOutZ x.D.k x.Il.length) *
      Assn.list ob ((bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode ++
        List.replicate (x.L - (bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode.length) 0)

set_option maxHeartbeats 4000000 in
theorem bgOut_meets {w : ℕ} {p : Program} {f bags cp pairs ibd skp : ℕ}
    (hp : p.procs[f]? = some (bgOut bags cp pairs ibd skp))
    (hbags : Meets w p bags ((lfBagsSpec w).withCost fun x _ =>
      120 * ((encLists x.ls).length + start x.ex x.ls.length) + 40))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    (hpairs : Meets w p pairs ((bgPairsSpec w).withCost fun x _ => 40 * x.1.length + 20))
    (hibd : Meets w p ibd ((incBuildSpec w).withCost fun x _ => incBuildCost x.1.n x.1.m))
    (hskip : Meets w p skp ((tdSkipSpec w).withCost fun x _ => 30 * (encLists x.1).length + 20)) :
    Meets w p f ((bgOutSpec w).withCost fun x _ => bgOutCost x.D x.Il.length) := by
  sep_enter x with hbl hT hTk hL hob hdd hX hw1
  have hEn : x.D.encode = encLists x.D.bags ++ encPairs x.D.treeEdges := rfl
  have hK0 : ∀ h, x.D.encode[0]'h = x.D.k := fun h => by
    simp [TreeDecomp.encode, encLists]; rfl
  have hEpos : 0 < x.D.encode.length := by simp [TreeDecomp.encode, encLists]
  have hHv := bgH_isValid hTk
  have hHm := bgH_m x.T x.D.k
  have hHenc := bgH_encode x.T x.D.k
  have hEnc := bigLiftTD_encode x.phl x.Il x.T x.D
  have hLFl := length_lfFlat x.phl x.Il (incEidList (bgH x.T x.D.k)) x.D.bags (le_refl _)
  rw [List.take_length] at hLFl
  have hst : start (incEidList (bgH x.T x.D.k)) x.D.bags.length ≤ x.T.length + x.T.length := by
    have h1 := start_mono (incEidList (bgH x.T x.D.k)) (show x.D.bags.length ≤ x.D.k + 1 by
      rw [show x.D.k = x.D.bags.length from rfl]; wr_omega)
    have h2 : start (incEidList (bgH x.T x.D.k)) (x.D.k + 1) = x.T.length + x.T.length := by
      rw [start_incEidList_eq, show x.D.k + 1 = (bgH x.T x.D.k).n from rfl,
        start_incNbrList_eq hHv, hHm]
    wr_omega
  have hEl : x.D.encode.length = (encLists x.D.bags).length + (encPairs x.D.treeEdges).length := by
    rw [hEn, List.length_append]
  have hP := length_encPairs x.D.treeEdges
  have hlen : (bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode.length =
      1 + (lfFlat x.phl x.Il (incEidList (bgH x.T x.D.k)) x.D.bags x.D.bags.length).length +
        (encPairs x.D.treeEdges).length := by
    rw [hEnc]; simp only [List.length_append, List.length_singleton]
  have hEl2 : (encLists x.D.bags).length = 1 + (x.D.bags.flatMap encList).length := by
    simp [encLists]; wr_omega
  sep_step
  rw [hK0] at hK
  subst hK
  unfold bgOutZ at hX ⊢
  sep_apply (show Assn.list X (List.replicate (1 + 1 + (x.Il.length + x.Il.length) +
      (x.D.k + 1 + 1 + (x.Il.length + x.Il.length) + (x.Il.length + x.Il.length))) 0) =
      Assn.list X (List.replicate 1 0) * Assn.list (X + 1) (List.replicate 1 0) *
      Assn.list (X + 2) (List.replicate (x.T.length + x.T.length) 0) *
      Assn.list (X + 2 + (x.Il.length + x.Il.length))
        (List.replicate ((bgH x.T x.D.k).n + 1 + ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m) +
          ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m)) 0) by
    rw [hHm, hT, show (bgH x.T x.D.k).n = x.D.k + 1 from rfl, list_replicate_split X (1 + 1 + _),
      list_replicate_split X (1 + 1), list_replicate_split X 1 1,
      show X + (1 + 1 + (x.Il.length + x.Il.length)) = X + 2 + (x.Il.length + x.Il.length) by
        wr_omega])
  sep_step
  sep_step
  sep_step from ((x.T, x.D.k) : List ℕ × ℕ)
  sep_step
  subst hh
  sep_apply (show Assn.list X ((List.replicate 1 0).set 0 (x.D.k + 1)) *
      Assn.list (X + 1) ((List.replicate 1 0).set 0 x.Il.length) *
      Assn.list (X + 2) (bgPairCells x.T x.D.k) = Assn.list X (bgH x.T x.D.k).encode by
    rw [hHenc, ← hT, show (List.replicate 1 0).set 0 (x.D.k + 1) = [x.D.k + 1] from rfl,
      show (List.replicate 1 0).set 0 x.T.length = [x.T.length] from rfl,
      show [x.D.k + 1, x.T.length] ++ bgPairCells x.T x.D.k =
        [x.D.k + 1] ++ [x.T.length] ++ bgPairCells x.T x.D.k from rfl,
      Assn.list_append, Assn.list_append]
    rfl)
  refine SE.tl_tank_at 4 (X + 2 + (x.Il.length + x.Il.length)) ((bgH x.T x.D.k).n + 1 +
    ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m) + ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m) + 0) rfl ?_
  simp only [List.set_cons_succ, List.set_cons_zero]
  have hk : x.D.k = x.D.bags.length := rfl
  have hHn : (bgH x.T x.D.k).n = x.D.k + 1 := rfl
  sep_step from ((bgH x.T x.D.k, 0) : Graph × ℕ)
  sep_apply tl_tank_zero _
  sep_apply (show Assn.list ob (List.replicate x.L 0) = Assn.list ob (List.replicate 1 0) *
      Assn.list (ob + 1) (List.replicate (x.L - 1) 0) by
    rw [← list_replicate_split]; congr 2; wr_omega)
  sep_step
  sep_apply incAssn_eq_lists (X + 2 + (x.Il.length + x.Il.length))
    (X + 2 + (x.Il.length + x.Il.length) + (bgH x.T x.D.k).n + 1)
    (X + 2 + (x.Il.length + x.Il.length) + (bgH x.T x.D.k).n + 1 +
      ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m)) (bgH x.T x.D.k)
  rw [bo_offsets_eid]
  rw [show X + 2 + (x.Il.length + x.Il.length) + (bgH x.T x.D.k).n + 1 +
      ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m) =
    X + 2 + (x.Il.length + x.Il.length) + x.D.k + 2 + (x.Il.length + x.Il.length) by
    rw [hHm, hT, hHn]; wr_omega]
  sep_apply adj_eq (X + 2 + (x.Il.length + x.Il.length))
    (X + 2 + (x.Il.length + x.Il.length) + x.D.k + 2 + (x.Il.length + x.Il.length))
    (bgH x.T x.D.k).n (incEidList (bgH x.T x.D.k))
  rw [hEn]
  have hexl : ∀ t < x.D.bags.length, ∀ j ∈ incEidList (bgH x.T x.D.k) t, j < x.Il.length := by
    intro t ht j hj
    rw [mem_incEidList_bgH (by wr_omega)] at hj
    wr_omega
  have hbk : x.D.bags.length ≤ (bgH x.T x.D.k).n := by rw [hHn]; wr_omega
  sep_step from (⟨x.phl, x.Il, incEidList (bgH x.T x.D.k), (bgH x.T x.D.k).n, x.D.bags,
    encPairs x.D.treeEdges, x.L - 1⟩ : LfBagsArg)
  subst hq
  generalize hLFg : lfFlat x.phl x.Il (incEidList (bgH x.T x.D.k)) x.D.bags x.D.bags.length = LF
    at *
  sep_step from ((x.D.bags, encPairs x.D.treeEdges) : List (List ℕ) × List ℕ)
  subst hp_1
  have hm0 : ∀ h, (encLists x.D.bags ++ encPairs x.D.treeEdges)[(encLists x.D.bags).length]'h =
      x.D.treeEdges.length := by
    intro h
    rw [List.getElem_append_right (by wr_omega)]
    simp [encPairs]
  sep_step
  rw [hm0] at he
  subst he
  sep_apply Assn.list_append dd (encLists x.D.bags) (encPairs x.D.treeEdges)
  sep_apply Assn.list_append (ob + 1) LF (List.replicate (x.L - 1 - LF.length) 0)
  rw [show x.L - 1 - LF.length = (encPairs x.D.treeEdges).length +
      (x.L - (bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode.length) by wr_omega,
    List.replicate_add, Assn.list_append (ob + 1 + LF.length), List.length_replicate]
  sep_step from ((encPairs x.D.treeEdges,
    List.replicate (encPairs x.D.treeEdges).length 0) : List ℕ × List ℕ)
  sep_apply (Assn.list_append dd (encLists x.D.bags) (encPairs x.D.treeEdges)).symm
  rw [← hEn]
  sep_apply (show Assn.list ob ((List.replicate 1 0).set 0 x.D.k) * Assn.list (ob + 1) LF *
      Assn.list (ob + 1 + LF.length) (encPairs x.D.treeEdges) *
      Assn.list (ob + 1 + LF.length + (encPairs x.D.treeEdges).length)
        (List.replicate (x.L - (bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode.length) 0) =
    Assn.list ob ((bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode ++
      List.replicate (x.L - (bigLiftTD x.phl (bgEx x.Il x.T x.D.k) x.D).encode.length) 0) by
    rw [hEnc, show (List.replicate 1 0).set 0 x.D.k = [x.D.k] from rfl]
    simp only [Assn.list_append, List.length_append, List.length_singleton, Nat.add_assoc])
  sep_apply (adj_eq (X + 2 + (x.Il.length + x.Il.length))
    (X + 2 + (x.Il.length + x.Il.length) + x.D.k + 2 + (x.Il.length + x.Il.length))
    (bgH x.T x.D.k).n (incEidList (bgH x.T x.D.k))).symm
  rw [← bo_offsets_eid, show X + 2 + (x.Il.length + x.Il.length) + x.D.k + 2 +
      (x.Il.length + x.Il.length) = X + 2 + (x.Il.length + x.Il.length) + (bgH x.T x.D.k).n + 1 +
        ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m) by rw [hHm, hT, hHn]; wr_omega]
  sep_apply (incAssn_eq_lists (X + 2 + (x.Il.length + x.Il.length))
    (X + 2 + (x.Il.length + x.Il.length) + (bgH x.T x.D.k).n + 1)
    (X + 2 + (x.Il.length + x.Il.length) + (bgH x.T x.D.k).n + 1 +
      ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m)) (bgH x.T x.D.k)).symm
  rw [show X + 2 + (x.Il.length + x.Il.length) = X + (2 + (x.Il.length + x.Il.length)) by wr_omega]
  sep_apply bo_join X (2 + (x.Il.length + x.Il.length)) (bgH x.T x.D.k) hHv
    (by rw [hHenc]; simp only [List.length_append, List.length_cons, List.length_nil,
      length_bgPairCells, hT])
  rw [show 2 + (x.Il.length + x.Il.length) + ((bgH x.T x.D.k).n + 1 +
      ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m) + ((bgH x.T x.D.k).m + (bgH x.T x.D.k).m)) =
    1 + 1 + (x.Il.length + x.Il.length) + (x.D.k + 1 + 1 + (x.Il.length + x.Il.length) +
      (x.Il.length + x.Il.length)) by rw [hHm, hT, hHn],
    show 1 + 1 + (x.Il.length + x.Il.length) + (x.D.k + 1 + 1 + (x.Il.length + x.Il.length) +
      (x.Il.length + x.Il.length)) = bgOutZ x.D.k x.Il.length from rfl]
  sep_step
  all_goals (unfold bgOutCost incBuildCost; rw [hHm, hHn]; push_cast; wr_omega)

end MinorDecomp
