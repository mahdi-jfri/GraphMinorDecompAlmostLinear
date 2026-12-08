module

public import MinorDecomp.Lean.BodlLiftLoad
import MinorDecomp.Wram.FastArithHook

/-!
# The queries of Lemmas 5.4 and 5.5

For each `w ∈ I`, the programs of Lemmas 5.4 and 5.5 need a node of the decomposition of `G * I`
whose bag holds `N(w)`. They ask the query of Lemma 3.16 (`cliqQuery`) for the list of the
neighbours of `w`, each renamed to its vertex of `G * I` by the map `ψ`.

* `lfMapNb` renames all the neighbour lists at once: it writes `ψ(v)` for each word `v` of the
  incidence lists of `G`. The neighbours of `w` then lie at the same place as before.
* `lfQueries` asks one query for each `w ∈ I` and writes the answers.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Renaming the neighbour lists -/

/-- Write `ps[v]` for each of the `M` words `v` at `nb`. -/
wram_def lfMapNb (nb, ps, A, M) {
  for j in 0 .. M {
    v := mem[nb + j]
    mem[A + j] := mem[ps + v]
    v := 0
  }
  return 0
}

/-- The spec of `lfMapNb`: the words `L` and the map `psl`. -/
def lfMapNbSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun (L, psl) args => ⨆ (nb : ℕ) (ps : ℕ) (A : ℕ),
    ⌜args = [nb, ps, A, L.length] ∧ (∀ v ∈ L, v < psl.length) ∧ A + L.length < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list nb L * Assn.list ps psl * Assn.list A (List.replicate L.length 0)
  post := fun (L, psl) args r => ⨆ (nb : ℕ) (ps : ℕ) (A : ℕ),
    ⌜args = [nb, ps, A, L.length] ∧ r = 0⌝ *
    Assn.list nb L * Assn.list ps psl * Assn.list A (L.map fun v => psl.getD v 0)

theorem lfMapNb_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some lfMapNb) :
    Meets w p f ((lfMapNbSpec w).withCost fun x _ => 30 * x.1.length + 20) := by
  sep_enter ⟨L, psl⟩ with hL hA hw1
  sep_apply (show Assn.list A (List.replicate L.length 0) =
    Assn.list A ((L.take 0).map (fun v => psl.getD v 0) ++ List.replicate (L.length - 0) 0) by
      simp)
  sep_for fun j => ⟨[nb, ps, A, L.length, j, 0], j ≤ L.length, 20 * (L.length - j) + 5,
    [Assn.list nb L, Assn.list ps psl,
      Assn.list A ((L.take j).map (fun v => psl.getD v 0) ++ List.replicate (L.length - j) 0)]⟩
  · have hj : j < L.length := by wr_omega
    have hvl : L[j] < psl.length := hL _ (List.getElem_mem hj)
    have hps : psl[L[j]] = psl.getD L[j] 0 := (List.getD_eq_getElem _ _ hvl).symm
    have htk : ((L.take j).map (fun v => psl.getD v 0)).length = j := by simp; wr_omega
    have hnext : (L.take (j + 1)).map (fun v => psl.getD v 0) =
        (L.take j).map (fun v => psl.getD v 0) ++ [psl.getD L[j] 0] := by
      rw [List.take_succ_eq_append_getElem hj, List.map_append]; simp
    have hU : j < ((L.take j).map (fun v => psl.getD v 0) ++
        List.replicate (L.length - j) 0).length := by simp; wr_omega
    sep_step
    sep_step
    sep_step
    rw [hps, lf_set_append_zeros' _ _ _ _ htk (by wr_omega), ← hnext,
      show L.length - j - 1 = L.length - (j + 1) by wr_omega]
  · rw [List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_run

/-! ## The queries -/

/-- The neighbours of `u` lie between the neighbours of the vertices before `u` and those after
it. -/
lemma targets_split3 (F : ℕ → List ℕ) {n u : ℕ} (hu : u < n) :
    targets n F = targets u F ++ F u ++
      ((List.range (n - (u + 1))).map ((u + 1) + ·)).flatMap F := by
  have h : List.range (u + 1 + (n - (u + 1))) = _ := List.range_add
  rw [show u + 1 + (n - (u + 1)) = n by wr_omega] at h
  rw [targets, h, List.flatMap_append, ← targets, targets_succ]

/-- The sum of the degrees of the first `i` vertices of `Il`. -/
def lfDegSum (F : ℕ → List ℕ) (Il : List ℕ) (i : ℕ) : ℕ :=
  ((Il.take i).map fun w => (F w).length).sum

lemma lfDegSum_succ (F : ℕ → List ℕ) (Il : List ℕ) {i : ℕ} (hi : i < Il.length) :
    lfDegSum F Il (i + 1) = lfDegSum F Il i + (F Il[i]).length := by
  unfold lfDegSum
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp

lemma lfDegSum_le (F : ℕ → List ℕ) (Il : List ℕ) (i : ℕ) :
    lfDegSum F Il i ≤ lfDegSum F Il Il.length := by
  unfold lfDegSum
  rw [List.take_length]
  exact ((List.take_sublist i Il).map _).sum_le_sum (fun _ _ => Nat.zero_le _)

/-- For distinct vertices `Il`, the degrees sum to at most all the degrees. -/
lemma lfDegSum_le_start (F : ℕ → List ℕ) {Il : List ℕ} {n : ℕ} (hnd : Il.Nodup)
    (hlt : ∀ w ∈ Il, w < n) : lfDegSum F Il Il.length ≤ start F n := by
  classical
  unfold lfDegSum start
  rw [List.take_length, ← List.sum_toFinset _ hnd, ← List.sum_toFinset _ List.nodup_range]
  refine Finset.sum_le_sum_of_subset ?_
  intro w hw
  rw [List.mem_toFinset] at hw ⊢
  exact List.mem_range.mpr (hlt w hw)

lemma lf_getD_set (L : List ℕ) {i : ℕ} (j r : ℕ) (hi : i < L.length) :
    (L.set i r).getD j 0 = if j = i then r else L.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [Ne.symm h, h]

/-- The renamed neighbours of `u`, as one atom between the others. -/
lemma lf_split_targets (A : ℕ) (F : ℕ → List ℕ) {n u : ℕ} (hu : u < n) :
    Assn.list A (targets n F) = Assn.list A (targets u F) * Assn.list (A + start F u) (F u) *
      Assn.list (A + start F u + (F u).length)
        (((List.range (n - (u + 1))).map ((u + 1) + ·)).flatMap F) := by
  rw [targets_split3 F hu, Assn.list_append, Assn.list_append, length_targets]
  simp only [List.length_append, length_targets, Nat.add_assoc]

/-- What a query answers for the list `W`. -/
def QueryOk (D : TreeDecomp) (W : List ℕ) (r : ℕ) : Prop :=
  r < D.k ∧ ∀ t : Fin D.k, (∀ v ∈ W, v ∈ D.bag t) → ∀ v ∈ W, v ∈ D.bag r

/-- Ask the query of Lemma 3.16 for the neighbours of each of the `KI` vertices at `pI`, and
write the answers at `tw`. -/
wram_def lfQueries (cq : ℕ) (off, A, top, ord, pI, KI, tw) {
  for i in 0 .. KI {
    u := mem[pI + i]
    lo := mem[off + u]
    hi := mem[off + u + 1]
    r := cq(top, ord, A + lo, hi - lo)
    mem[tw + i] := r
    u := 0
    lo := 0
    hi := 0
    r := 0
  }
  return 0
}

/-- The argument of `lfQueries`: the graph `G'` and its decomposition `D` with the data `ord` and
`top` of Lemma 3.16, the renamed neighbour lists `F` on `n` vertices, and the list `Il`. -/
structure LfQueriesArg where
  G' : Graph
  D : TreeDecomp
  ord : List ℕ
  top : List ℕ
  n : ℕ
  F : ℕ → List ℕ
  Il : List ℕ

/-- The spec of `lfQueries`. Post: the answers `T`, one for each vertex of `Il`. -/
def lfQueriesSpec (w : ℕ) : Spec LfQueriesArg where
  pre := fun x args => ⨆ (off : ℕ) (A : ℕ) (topP : ℕ) (ordP : ℕ) (pI : ℕ) (tw : ℕ),
    ⌜args = [off, A, topP, ordP, pI, x.Il.length, tw] ∧ x.D.IsTreeDecomposition x.G' ∧
      CliqData x.G' x.D x.ord x.top ∧ (∀ u ∈ x.Il, u < x.n) ∧
      (∀ u ∈ x.Il, ∀ v ∈ x.F u, v < x.G'.n) ∧ A + start x.F x.n < 2 ^ w ∧
      tw + x.Il.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.adj off A x.n x.F * Assn.list topP x.top * Assn.list ordP x.ord * Assn.list pI x.Il *
      Assn.list tw (List.replicate x.Il.length 0)
  post := fun x args r => ⨆ (off : ℕ) (A : ℕ) (topP : ℕ) (ordP : ℕ) (pI : ℕ) (tw : ℕ)
      (T : List ℕ),
    ⌜args = [off, A, topP, ordP, pI, x.Il.length, tw] ∧ r = 0 ∧ T.length = x.Il.length ∧
      ∀ i < x.Il.length, QueryOk x.D (x.F (x.Il.getD i 0)) (T.getD i 0)⌝ *
    Assn.adj off A x.n x.F * Assn.list topP x.top * Assn.list ordP x.ord * Assn.list pI x.Il *
      Assn.list tw T

set_option maxHeartbeats 2000000 in
theorem lfQueries_meets {w : ℕ} {p : Program} {f cq : ℕ} (hp : p.procs[f]? = some (lfQueries cq))
    (hcq : Meets w p cq ((cliqQuerySpec w).withCost fun x _ => 30 * x.2.2.2.2.length + 25)) :
    Meets w p f ((lfQueriesSpec w).withCost fun x _ =>
      40 * lfDegSum x.F x.Il x.Il.length + 110 * x.Il.length + 30) := by
  sep_enter x with hD hC hIl hF hA htw hw1
  sep_apply (adj_eq off A x.n x.F).symm
  have hlo := length_offsets x.n x.F
  sep_apply (show Assn.list tw (List.replicate x.Il.length 0) =
    Assn.list tw (List.replicate (x.Il.length - 0) 0) by simp)
  sep_for (fun i (T : List ℕ) => ⟨[off, A, topP, ordP, pI, x.Il.length, tw, i, 0, 0, 0, 0],
      i ≤ x.Il.length ∧ T.length ≤ x.Il.length ∧ x.Il.length ≤ T.length ∧
        ∀ j < i, QueryOk x.D (x.F (x.Il.getD j 0)) (T.getD j 0),
    40 * (lfDegSum x.F x.Il x.Il.length - lfDegSum x.F x.Il i) + 100 * (x.Il.length - i) + 10,
    [Assn.list tw T, Assn.list off (offsets x.n x.F), Assn.list A (targets x.n x.F),
      Assn.list topP x.top, Assn.list ordP x.ord, Assn.list pI x.Il]⟩) with T
  · have hi : i < x.Il.length := by wr_omega
    have hu : x.Il[i] < x.n := hIl _ (List.getElem_mem hi)
    have hgi : x.Il.getD i 0 = x.Il[i] := List.getD_eq_getElem _ _ hi
    have hO0 : (offsets x.n x.F)[x.Il[i]]'(by wr_omega) = start x.F x.Il[i] := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega)]
    have hO1 : (offsets x.n x.F)[x.Il[i] + 1]'(by wr_omega) =
        start x.F x.Il[i] + (x.F x.Il[i]).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD x.F (by wr_omega), start_succ]
    have hsw := start_mono x.F (show x.Il[i] ≤ x.n by wr_omega)
    have hsd := lfDegSum_succ x.F x.Il hi
    have hsl := lfDegSum_le x.F x.Il (i + 1)
    sep_step
    subst hu_1
    sep_step
    sep_step
    rw [hO0] at hlo_2
    rw [hO1] at hhi_1
    subst hlo_2 hhi_1
    sep_apply lf_split_targets A x.F hu
    have hFw : ∀ v ∈ x.F x.Il[i], v < x.G'.n := fun v hv => hF _ (List.getElem_mem hi) v hv
    sep_step from ((x.G', x.D, x.ord, x.top, x.F x.Il[i]) :
      Graph × TreeDecomp × List ℕ × List ℕ × List ℕ)
    sep_apply (lf_split_targets A x.F hu).symm
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    intro j hj
    rw [lf_getD_set _ _ _ (by wr_omega)]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, hgi]
      exact ⟨h, h_1⟩
    · simp only [hji, ↓reduceIte]; exact hinv_3 j (by wr_omega)
  · sep_apply adj_eq off A x.n x.F
    sep_run

end MinorDecomp
