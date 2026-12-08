module

public import MinorDecomp.Lean.DownSicKey
public import MinorDecomp.Lean.DownWLPartState
public import WordRAM.Std.Adjacency
public import MinorDecomp.Lean.TangleUnbr
import MinorDecomp.Wram.FastArithHook

/-!
# Grouping the internal components by their boundaries (for Lemma 9.2)

Lemma 9.2 (`lem:algdownwlsemicon`) groups the internal components of the hyperedges `A` of a
torso other than `e_p` by their boundaries. After the labels of the internal components are
known (Lemma 3.13), three loops do the grouping:

1. `scKeys` writes, for each label `l`, the word of the vertices of `e_p` that lie in a
   hyperedge of `A` with label `l` (`keyArr`);
2. `scPairs` writes the pairs `(key of the component of A[i], A[i])` (`pairList`), so that the
   adjacency arrays of these pairs (`adjBuild`) list `A` grouped by key;
3. `scEnds` reads the offsets of these arrays and writes the ends of the non-empty groups
   (`bucketsOf`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

open DownWL

/-! ## The words of the labels -/

/-- The vertex `u` lies in a hyperedge `A[j]` with `j < i` and label `l`. -/
def keyPred (H : HGraph ℕ ℕ) (A lab : List ℕ) (i l : ℕ) (u : ℕ) : Bool :=
  (List.range i).any fun j => lab.getD j 0 == l && decide (u ∈ H.inc (A.getD j 0))

/-- The words of the labels below `n` after the first `i` hyperedges of `A`. -/
def keyArr (H : HGraph ℕ ℕ) (vsp A lab : List ℕ) (n i : ℕ) : List ℕ :=
  (List.range n).map fun l => posKey vsp (keyPred H A lab i l)

lemma keyPred_zero (H : HGraph ℕ ℕ) (A lab : List ℕ) (l : ℕ) :
    keyPred H A lab 0 l = fun _ => false := by
  funext u; simp [keyPred]

lemma keyPred_succ (H : HGraph ℕ ℕ) (A lab : List ℕ) (i l u : ℕ) :
    keyPred H A lab (i + 1) l u =
      (keyPred H A lab i l u || (lab.getD i 0 == l && decide (u ∈ H.inc (A.getD i 0)))) := by
  simp [keyPred, List.range_succ, List.any_append]

lemma keyArr_zero (H : HGraph ℕ ℕ) (vsp A lab : List ℕ) (n : ℕ) :
    keyArr H vsp A lab n 0 = List.replicate n 0 := by
  unfold keyArr
  simp only [keyPred_zero, posKey_false]
  apply List.ext_getElem <;> simp

@[simp] lemma length_keyArr (H : HGraph ℕ ℕ) (vsp A lab : List ℕ) (n i : ℕ) :
    (keyArr H vsp A lab n i).length = n := by simp [keyArr]

lemma getD_keyArr (H : HGraph ℕ ℕ) (vsp A lab : List ℕ) {n l : ℕ} (i : ℕ) (hl : l < n) :
    (keyArr H vsp A lab n i).getD l 0 = posKey vsp (keyPred H A lab i l) := by
  simp [keyArr, List.getD_eq_getElem?_getD, hl]

/-- One step of `scKeys`: the word of the label of `A[i]` gets the vertices of `A[i]`. -/
lemma keyArr_succ (H : HGraph ℕ ℕ) (vsp A lab : List ℕ) {n i : ℕ} (hl : lab.getD i 0 < n) :
    (keyArr H vsp A lab n i).set (lab.getD i 0)
        ((keyArr H vsp A lab n i).getD (lab.getD i 0) 0 |||
          posKey vsp fun u => decide (u ∈ H.inc (A.getD i 0))) =
      keyArr H vsp A lab n (i + 1) := by
  apply List.ext_getElem
  · simp
  · intro l h1 h2
    simp only [length_keyArr] at h2
    rw [List.getElem_set]
    have hk : (keyArr H vsp A lab n (i + 1))[l] = posKey vsp (keyPred H A lab (i + 1) l) := by
      simp [keyArr]
    rw [hk]
    split_ifs with hli
    · subst hli
      rw [getD_keyArr _ _ _ _ _ hl, posKey_or]
      exact posKey_congr fun u _ => by rw [keyPred_succ]; simp
    · have hk0 : (keyArr H vsp A lab n i)[l]'(by simp; exact h2) =
          posKey vsp (keyPred H A lab i l) := by
        simp [keyArr]
      rw [hk0]
      exact posKey_congr fun u _ => by
        have : (lab.getD i 0 == l) = false := beq_false_of_ne hli
        rw [keyPred_succ, this, Bool.false_and, Bool.or_false]

/-! ## The pairs -/

/-- The pairs `(K[lab[j]], A[j])` for `j < i`. -/
def pairList (K A lab : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range i).map fun j => (K.getD (lab.getD j 0) 0, A.getD j 0)

@[simp] lemma length_pairList (K A lab : List ℕ) (i : ℕ) : (pairList K A lab i).length = i := by
  simp [pairList]

lemma pairList_succ (K A lab : List ℕ) (i : ℕ) :
    pairList K A lab (i + 1) = pairList K A lab i ++ [(K.getD (lab.getD i 0) 0, A.getD i 0)] := by
  simp [pairList, List.range_succ]

lemma edgeCells_append (E F : List (ℕ × ℕ)) : edgeCells (E ++ F) = edgeCells E ++ edgeCells F := by
  simp [edgeCells]

lemma edgeCells_length (E : List (ℕ × ℕ)) : (edgeCells E).length = 2 * E.length := by
  rw [length_edgeCells]; wr_omega

/-- Two writes at the end of the written part of a list of zeros. -/
lemma set_two_replicate (X : List ℕ) (m a c : ℕ) :
    ((X ++ List.replicate (m + 2) 0).set X.length a).set (X.length + 1) c =
      (X ++ [a, c]) ++ List.replicate m 0 := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self,
    List.set_append_right _ _ (by simp), show X.length + 1 - X.length = 1 by wr_omega]
  simp [List.replicate_succ]

/-! ## The groups -/

/-- The non-empty lists among `G 0, …, G (u - 1)`. -/
def bucketsOf (G : ℕ → List ℕ) (u : ℕ) : List (List ℕ) :=
  ((List.range u).map G).filter fun C => !C.isEmpty

lemma bucketsOf_succ (G : ℕ → List ℕ) (u : ℕ) :
    bucketsOf G (u + 1) = bucketsOf G u ++ (if (G u).isEmpty then [] else [G u]) := by
  unfold bucketsOf
  rw [List.range_succ, List.map_append, List.filter_append]
  congr 1
  by_cases h : (G u).isEmpty <;> simp [h]

lemma flatten_bucketsOf (G : ℕ → List ℕ) (u : ℕ) : (bucketsOf G u).flatten = targets u G := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [bucketsOf_succ, targets_succ, List.flatten_append, ih]
    by_cases h : (G u).isEmpty
    · simp [h, List.isEmpty_iff.mp h]
    · simp [h]

lemma length_flatten_bucketsOf (G : ℕ → List ℕ) (u : ℕ) :
    (bucketsOf G u).flatten.length = start G u := by
  rw [flatten_bucketsOf, length_targets]

lemma mem_bucketsOf {G : ℕ → List ℕ} {u : ℕ} {C : List ℕ} (h : C ∈ bucketsOf G u) :
    ∃ z < u, C = G z ∧ C ≠ [] := by
  unfold bucketsOf at h
  obtain ⟨hm, hne⟩ := List.mem_filter.mp h
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
  refine ⟨z, List.mem_range.mp hz, rfl, ?_⟩
  intro h0; simp [h0] at hne

lemma length_bucketsOf_le (G : ℕ → List ℕ) (u : ℕ) : (bucketsOf G u).length ≤ u := by
  unfold bucketsOf
  exact (List.length_filter_le _ _).trans (by simp)

lemma length_bucketsOf_le_flatten (G : ℕ → List ℕ) (u : ℕ) :
    (bucketsOf G u).length ≤ (bucketsOf G u).flatten.length := by
  have hne : ∀ C ∈ bucketsOf G u, C ≠ [] := fun C hC => by
    obtain ⟨_, _, _, h⟩ := mem_bucketsOf hC; exact h
  generalize bucketsOf G u = D at hne ⊢
  induction D with
  | nil => simp
  | cons C D ih =>
    have h1 := List.length_pos_of_ne_nil (hne C List.mem_cons_self)
    have h2 := ih fun C' h => hne C' (List.mem_cons_of_mem _ h)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    wr_omega

/-- The adjacency lists of a list of pairs list their second entries, grouped by the first. -/
lemma targets_adjOf_perm {E : List (ℕ × ℕ)} {n : ℕ} (hE : ∀ x ∈ E, x.1 < n) :
    (targets n (adjOf E)).Perm (E.map Prod.snd) := by
  induction E with
  | nil =>
    have : targets n (adjOf []) = [] := by simp [targets, adjOf]
    rw [this]; rfl
  | cons x E ih =>
    have hx := hE x List.mem_cons_self
    have hE' : ∀ y ∈ E, y.1 < n := fun y hy => hE y (List.mem_cons_of_mem _ hy)
    have hstep : ∀ m, x.1 < m →
        (targets m (adjOf (x :: E))).Perm (x.2 :: targets m (adjOf E)) := by
      intro m hm
      induction m with
      | zero => wr_omega
      | succ m ihm =>
        rw [targets_succ, targets_succ]
        by_cases hxm : x.1 = m
        · have hleft : targets m (adjOf (x :: E)) = targets m (adjOf E) := by
            simp only [targets]
            apply List.flatMap_congr
            intro u hu
            have hun : u < m := List.mem_range.mp hu
            simp only [adjOf, List.filter_cons]
            have : decide (x.1 = u) = false := by simp; wr_omega
            simp [this]
          have hb : adjOf (x :: E) m = x.2 :: adjOf E m := by
            simp [adjOf, List.filter_cons, hxm]
          rw [hleft, hb]
          exact List.perm_middle
        · have hb : adjOf (x :: E) m = adjOf E m := by
            simp [adjOf, List.filter_cons, hxm]
          rw [hb]
          exact (ihm (by wr_omega)).append_right _
    exact (hstep n hx).trans ((ih hE').cons _)

/-! ## The loop over the labels -/

/-- For each `i < |A|`, `or` the word of `V(A[i]) ∩ V(e_p)` into the word of the label of
`A[i]`. -/
wram_def scKeys (ekP : ℕ) (descP, aP, n, ep, labP, kP) {
  for i in 0 .. n {
    e := mem[aP + i]
    x := ekP(descP, e, ep)
    l := mem[labP + i]
    y := mem[kP + l]
    mem[kP + l] := y ||| x
  }
  return 0
}

def scKeysSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × ℕ × List ℕ) where
  pre := fun (L, S, A, ep, lab) args => ⨆ (aP : ℕ) (labP : ℕ) (kP : ℕ),
    ⌜args = [L.descP, aP, A.length, ep, labP, kP] ∧ KeyOk w L S ep ∧
      (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧ A.length ≤ lab.length ∧
      (∀ i < A.length, lab.getD i 0 < A.length) ∧
      aP + A.length < 2 ^ w ∧ kP + A.length < 2 ^ w⌝ *
    hgAssn L S * Assn.list aP A * Assn.list labP lab * Assn.list kP (List.replicate A.length 0)
  post := fun (L, S, A, ep, lab) args r => ⨆ (aP : ℕ) (labP : ℕ) (kP : ℕ),
    ⌜args = [L.descP, aP, A.length, ep, labP, kP] ∧ r = 0⌝ *
    hgAssn L S * Assn.list aP A * Assn.list labP lab *
    Assn.list kP (keyArr S.toHGraph (slotVerts S ep) A lab A.length A.length)

lemma lsSumInc_drop {H : HGraph ℕ ℕ} {A : List ℕ} {i : ℕ} (hi : i < A.length) :
    lsSumInc H (A.drop i) = (H.inc A[i]).card + lsSumInc H (A.drop (i + 1)) := by
  unfold lsSumInc
  rw [List.drop_eq_getElem_cons hi, List.map_cons, List.sum_cons]

theorem scKeys_meets {w : ℕ} {p : Program} {f ekP : ℕ}
    (hp : p.procs[f]? = some (scKeys ekP))
    (hek : Meets w p ekP ((scEdgeKeySpec w).withCost fun x _ =>
      (40 * (x.2.1.toHGraph.inc x.2.2.2).card + 100) * (x.2.1.toHGraph.inc x.2.2.1).card + 60)) :
    Meets w p f ((scKeysSpec w).withCost fun x _ =>
      (40 * (x.2.1.toHGraph.inc x.2.2.2.1).card + 100) * lsSumInc x.2.1.toHGraph x.2.2.1 +
        100 * x.2.2.1.length + 20) := by
  sep_enter ⟨L, S, A, ep, lab⟩ with hok hsub hlab hlt haP hkP
  have hok' := hok
  obtain ⟨hV, he, hbw, hdesc, -, -, -, -⟩ := hok'
  wr_set b := (S.toHGraph.inc ep).card with hb_def
  wr_set vsp := slotVerts S ep with hvsp
  have hkw : ∀ Q : ℕ → Bool, posKey vsp Q < 2 ^ b := fun Q =>
    lt_of_lt_of_le (posKey_lt _ _) (by rw [hvsp, length_slotVerts hV he])
  rw [← keyArr_zero S.toHGraph vsp A lab A.length]
  sep_for (fun i (q : ℕ × ℕ × ℕ × ℕ) =>
      ⟨[L.descP, aP, A.length, ep, labP, kP, i, q.1, q.2.1, q.2.2.1, q.2.2.2], i ≤ A.length,
        (40 * b + 100) * lsSumInc S.toHGraph (A.drop i) + 90 * (A.length - i) + 10,
      [hgAssn L S, Assn.list aP A, Assn.list labP lab,
        Assn.list kP (keyArr S.toHGraph vsp A lab A.length i)]⟩) with ⟨e0, x0, l0, y0⟩
  · have hAi : A[i] ∈ S.toHGraph.edges := hsub _ (List.getElem_mem hhi)
    have hil : i < lab.length := by wr_omega
    have hlg : lab[i] = lab.getD i 0 := (List.getD_eq_getElem _ _ hil).symm
    have hl := hlt i hhi
    have hAg : A[i] = A.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
    have hds := lsSumInc_drop (H := S.toHGraph) hhi
    have hset := keyArr_succ S.toHGraph vsp A lab hl
    have hlk : lab.getD i 0 < (keyArr S.toHGraph vsp A lab A.length i).length := by
      rw [length_keyArr]; exact hl
    have hg1 : (keyArr S.toHGraph vsp A lab A.length i).getD (lab.getD i 0) 0 < 2 ^ b := by
      rw [getD_keyArr _ _ _ _ _ hl]; exact hkw _
    have hor : (keyArr S.toHGraph vsp A lab A.length i).getD (lab.getD i 0) 0 |||
        posKey vsp (fun u => decide (u ∈ S.toHGraph.inc (A.getD i 0))) < 2 ^ w :=
      lt_trans (Nat.or_lt_two_pow hg1 (hkw _)) hbw
    sep_step
    sep_step from (L, S, A[i], ep)
    sep_step
    rw [hlg] at *
    sep_step
    sep_step
    sep_run
    all_goals first
      | (rw [hx, hy, ← List.getD_eq_getElem _ 0 hlk, hAg]; exact hset)
      | (rw [hds]; push_cast; wr_nlinarith)
  · rw [List.drop_length]
    sep_run
  · simp only [List.drop_zero, Nat.sub_zero]; push_cast; ring_nf; wr_omega

/-! ## The loop that writes the pairs -/

/-- For each `i < |A|`, write the pair `(K[lab[i]], A[i])`. -/
wram_def scPairs (aP, n, labP, kP, pP) {
  for i in 0 .. n {
    l := mem[labP + i]
    y := mem[kP + l]
    mem[pP + 2 * i] := y
    e := mem[aP + i]
    mem[pP + 2 * i + 1] := e
  }
  return 0
}

def scPairsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (K, A, lab) args => ⨆ (aP : ℕ) (labP : ℕ) (kP : ℕ) (pP : ℕ),
    ⌜args = [aP, A.length, labP, kP, pP] ∧ A.length ≤ lab.length ∧
      (∀ i < A.length, lab.getD i 0 < K.length) ∧
      aP + A.length < 2 ^ w ∧ kP + K.length < 2 ^ w ∧ pP + 2 * A.length + 1 < 2 ^ w⌝ *
    Assn.list aP A * Assn.list labP lab * Assn.list kP K *
      Assn.list pP (List.replicate (2 * A.length) 0)
  post := fun (K, A, lab) args r => ⨆ (aP : ℕ) (labP : ℕ) (kP : ℕ) (pP : ℕ),
    ⌜args = [aP, A.length, labP, kP, pP] ∧ r = 0⌝ *
    Assn.list aP A * Assn.list labP lab * Assn.list kP K *
      Assn.list pP (edgeCells (pairList K A lab A.length))

lemma set_two_replicate' {X : List ℕ} {j : ℕ} (hj : X.length = j) (m a c : ℕ) :
    ((X ++ List.replicate (m + 2) 0).set j a).set (j + 1) c =
      (X ++ [a, c]) ++ List.replicate m 0 := by
  subst hj; exact set_two_replicate X m a c

theorem scPairs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some scPairs) :
    Meets w p f ((scPairsSpec w).withCost fun x _ => 50 * x.2.1.length + 20) := by
  sep_enter ⟨K, A, lab⟩ with hlab hlt haP hkP hpP
  have h0 : List.replicate (2 * A.length) 0 =
      edgeCells (pairList K A lab 0) ++ List.replicate (2 * (A.length - 0)) 0 := by
    simp [pairList, edgeCells]
  rw [h0]
  sep_for (fun i (q : ℕ × ℕ × ℕ) =>
      ⟨[aP, A.length, labP, kP, pP, i, q.1, q.2.1, q.2.2], i ≤ A.length,
        40 * (A.length - i) + 10,
      [Assn.list aP A, Assn.list labP lab, Assn.list kP K,
        Assn.list pP (edgeCells (pairList K A lab i) ++
          List.replicate (2 * (A.length - i)) 0)]⟩) with ⟨l0, y0, e0⟩
  · have hil : i < lab.length := by wr_omega
    have hlg : lab[i] = lab.getD i 0 := (List.getD_eq_getElem _ _ hil).symm
    have hl := hlt i hhi
    have hAg : A[i] = A.getD i 0 := (List.getD_eq_getElem _ _ hhi).symm
    have hXl : (edgeCells (pairList K A lab i)).length = 2 * i := by
      rw [edgeCells_length, length_pairList]
    have hrep : 2 * (A.length - i) = 2 * (A.length - (i + 1)) + 2 := by wr_omega
    rw [hrep]
    have hlen2 : (edgeCells (pairList K A lab i) ++
        List.replicate (2 * (A.length - (i + 1)) + 2) 0).length = 2 * A.length := by
      simp only [List.length_append, hXl, List.length_replicate]; wr_omega
    have hKg : K[lab.getD i 0]'hl = K.getD (lab.getD i 0) 0 := (List.getD_eq_getElem _ _ hl).symm
    have hfin := set_two_replicate' hXl (2 * (A.length - (i + 1))) (K.getD (lab.getD i 0) 0)
      (A.getD i 0)
    have hnext : edgeCells (pairList K A lab (i + 1)) ++
        List.replicate (2 * (A.length - (i + 1))) 0 =
        (edgeCells (pairList K A lab i) ++ [K.getD (lab.getD i 0) 0, A.getD i 0]) ++
          List.replicate (2 * (A.length - (i + 1))) 0 := by
      rw [pairList_succ, edgeCells_append]; rfl
    sep_step
    rw [hlg] at *
    sep_step
    sep_step
    sep_step
    sep_step
    sep_run
    all_goals first
      | (rw [hy, hnext, ← hfin, hKg, hAg])
      | wr_omega
  · rw [Nat.sub_self, Nat.mul_zero, List.replicate_zero, List.append_nil]
    sep_run

/-! ## The loop over the groups -/

/-- Write the ends of the non-empty lists of the adjacency arrays with offsets at `hd`, and
return their number. -/
wram_def scEnds (hd, nb, outP) {
  cnt := 0
  for u in 0 .. nb {
    s0 := mem[hd + u]
    s1 := mem[hd + u + 1]
    if s0 < s1 {
      mem[outP + cnt] := s1
      cnt := cnt + 1
    } else {
    }
  }
  return cnt
}

def scEndsSpec (w : ℕ) : Spec ((ℕ → List ℕ) × ℕ × List ℕ) where
  pre := fun (G, nb, o) args => ⨆ (hd : ℕ) (outP : ℕ),
    ⌜args = [hd, nb, outP] ∧ (bucketsOf G nb).length ≤ o.length ∧
      hd + nb + 1 < 2 ^ w ∧ outP + o.length < 2 ^ w⌝ *
    Assn.list hd (offsets nb G) * Assn.list outP o
  post := fun (G, nb, o) args r => ⨆ (hd : ℕ) (outP : ℕ),
    ⌜args = [hd, nb, outP] ∧ r = (bucketsOf G nb).length⌝ *
    Assn.list hd (offsets nb G) *
      Assn.list outP (pwEnds 0 (bucketsOf G nb) ++ o.drop (bucketsOf G nb).length)

lemma length_bucketsOf_mono (G : ℕ → List ℕ) {u v : ℕ} (h : u ≤ v) :
    (bucketsOf G u).length ≤ (bucketsOf G v).length := by
  induction v with
  | zero => rw [Nat.le_zero.mp h]
  | succ v ih =>
    rcases Nat.lt_or_ge u (v + 1) with h1 | h1
    · have := ih (by wr_omega)
      rw [bucketsOf_succ, List.length_append]; wr_omega
    · rw [show u = v + 1 by wr_omega]

lemma set_len_append_drop {L zs : List ℕ} {i : ℕ} (hL : L.length = i) (hi : i < zs.length)
    (v : ℕ) : (L ++ zs.drop i).set i v = (L ++ [v]) ++ zs.drop (i + 1) := by
  rw [List.set_append_right _ _ (by wr_omega), hL, Nat.sub_self, List.drop_eq_getElem_cons hi,
    List.set_cons_zero]
  simp

theorem scEnds_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some scEnds) :
    Meets w p f ((scEndsSpec w).withCost fun x _ => 40 * x.2.1 + 30) := by
  sep_enter ⟨G, nb, o⟩ with hlen hhd hout
  sep_step
  have h0 : o = pwEnds 0 (bucketsOf G 0) ++ o.drop (bucketsOf G 0).length := by
    simp [bucketsOf]
  rw [h0]
  sep_for (fun u (q : ℕ × ℕ) =>
      ⟨[hd, nb, outP, (bucketsOf G u).length, u, q.1, q.2], u ≤ nb, 30 * (nb - u) + 10,
      [Assn.list hd (offsets nb G),
        Assn.list outP (pwEnds 0 (bucketsOf G u) ++ o.drop (bucketsOf G u).length)]⟩)
    with ⟨s0, s1⟩
  · have hl0 : (offsets nb G).getD u 0 = start G u := offsets_getD G (by wr_omega)
    have hl1 : (offsets nb G).getD (u + 1) 0 = start G (u + 1) := offsets_getD G (by wr_omega)
    have hlo : (offsets nb G).length = nb + 1 := length_offsets nb G
    have hg0 : (offsets nb G)[u]'(by wr_omega) = start G u := by
      rw [← List.getD_eq_getElem _ 0]; exact hl0
    have hg1 : (offsets nb G)[u + 1]'(by wr_omega) = start G (u + 1) := by
      rw [← List.getD_eq_getElem _ 0]; exact hl1
    have hss := start_succ G u
    have hmono := length_bucketsOf_mono G (show u + 1 ≤ nb by wr_omega)
    have hsu := bucketsOf_succ G u
    have hfl := length_flatten_bucketsOf G u
    sep_step
    rw [hg0] at *
    sep_step
    rw [hg1] at *
    sep_step
    · -- A non-empty list: write its end.
      have hne : (G u).isEmpty = false := by
        cases h : (G u) with
        | nil => simp [h] at hss; wr_omega
        | cons _ _ => rfl
      rw [hne] at hsu
      simp only [Bool.false_eq_true, ↓reduceIte] at hsu
      have hlt' : (bucketsOf G u).length < o.length := by
        rw [hsu, List.length_append] at hmono; simp at hmono; wr_omega
      have hpl : (pwEnds 0 (bucketsOf G u)).length = (bucketsOf G u).length := length_pwEnds _ _
      have hset := set_len_append_drop hpl hlt' (start G (u + 1))
      have hend : pwEnds 0 (bucketsOf G (u + 1)) =
          pwEnds 0 (bucketsOf G u) ++ [start G (u + 1)] := by
        rw [hsu, pwEnds_append, hfl]; simp [hss]
      have hlen1 : (bucketsOf G (u + 1)).length = (bucketsOf G u).length + 1 := by
        rw [hsu]; simp
      sep_step
      sep_step
      sep_run
      all_goals first
        | (subst_vars; rw [hset, hend, hlen1])
        | (rw [hlen1])
        | wr_omega
    · -- An empty list: nothing to write.
      have he : (G u).isEmpty = true := by
        cases h : (G u) with
        | nil => rfl
        | cons _ _ => simp [h] at hss; wr_omega
      rw [he] at hsu
      simp only [↓reduceIte, List.append_nil] at hsu
      sep_run
      all_goals first
        | rw [hsu]
        | wr_omega
  · sep_run

/-! ## The groups are the unions of internal components with the same boundary -/

/-- The facts on the labels of the internal components of `A` and on `e_p` that the grouping
uses. The last one says that the boundary of an internal component `K` of `A` is
`V(K) ∩ V(e_p)`. -/
structure GroupHyp (S : HGState) (A lab : List ℕ) (ep : ℕ) : Prop where
  valid : S.Valid
  ep_mem : ep ∈ S.toHGraph.edges
  sub : ∀ e ∈ A, e ∈ S.toHGraph.edges
  lab_le : ∀ i < A.length, lab.getD i 0 ≤ i
  lab_iff : ∀ i (hi : i < A.length), ∀ j (hj : j < A.length),
    lab.getD i 0 = lab.getD j 0 ↔ A[j]'hj ∈ S.toHGraph.intComp A.toFinset (A[i]'hi)
  bdK : ∀ e ∈ A, S.toHGraph.bd (S.toHGraph.intComp A.toFinset e) =
    S.toHGraph.edgeVerts (S.toHGraph.intComp A.toFinset e) ∩ S.toHGraph.inc ep

/-- The words of the labels at the end of `scKeys`. -/
def grpKeys (S : HGState) (A lab : List ℕ) (ep : ℕ) : List ℕ :=
  keyArr S.toHGraph (slotVerts S ep) A lab A.length A.length

/-- The pairs that `scPairs` writes. -/
def grpPairs (S : HGState) (A lab : List ℕ) (ep : ℕ) : List (ℕ × ℕ) :=
  pairList (grpKeys S A lab ep) A lab A.length

/-- The groups: the non-empty adjacency lists of the pairs, one for each word below
`2^{|V(e_p)|}`. -/
def grpParts (S : HGState) (A lab : List ℕ) (ep : ℕ) : List (List ℕ) :=
  bucketsOf (adjOf (grpPairs S A lab ep)) (2 ^ (S.toHGraph.inc ep).card)

namespace GroupHyp

variable {S : HGState} {A lab : List ℕ} {ep : ℕ}

lemma lab_lt (h : GroupHyp S A lab ep) {i : ℕ} (hi : i < A.length) : lab.getD i 0 < A.length :=
  lt_of_le_of_lt (h.lab_le i hi) hi

/-- The word of the label of `A[i]` is the word of the boundary of its internal component. -/
lemma key_eq (h : GroupHyp S A lab ep) {i : ℕ} (hi : i < A.length) :
    (grpKeys S A lab ep).getD (lab.getD i 0) 0 = posKey (slotVerts S ep) fun u =>
      decide (u ∈ S.toHGraph.bd (S.toHGraph.intComp A.toFinset A[i])) := by
  unfold grpKeys
  rw [getD_keyArr _ _ _ _ _ (h.lab_lt hi)]
  refine posKey_congr fun u hu => ?_
  have hup : u ∈ S.toHGraph.inc ep := (mem_slotVerts h.valid h.ep_mem u).mp hu
  rw [h.bdK _ (List.getElem_mem hi)]
  unfold keyPred
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range, Finset.mem_inter,
    and_iff_left hup]
  constructor
  · rintro ⟨j, hj, hl, hu'⟩
    have hjA : A.getD j 0 = A[j] := List.getD_eq_getElem _ _ hj
    rw [hjA] at hu'
    have hm := (h.lab_iff i hi j hj).mp hl.symm
    exact HGraph.mem_edgeVerts.mpr ⟨_, hm, hu'⟩
  · intro hv
    obtain ⟨f, hf, hvf⟩ := HGraph.mem_edgeVerts.mp hv
    have hfA : f ∈ A := List.mem_toFinset.mp (S.toHGraph.intComp_subset _ _ hf)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hfA
    refine ⟨j, hj, ((h.lab_iff i hi j hj).mpr hf).symm, ?_⟩
    rwa [List.getD_eq_getElem _ _ hj]

lemma bd_sub (h : GroupHyp S A lab ep) {e : ℕ} (he : e ∈ A) :
    S.toHGraph.bd (S.toHGraph.intComp A.toFinset e) ⊆ S.toHGraph.inc ep := by
  rw [h.bdK e he]; exact Finset.inter_subset_right

/-- Two hyperedges of `A` get the same word exactly when the boundaries of their internal
components are equal. -/
lemma key_eq_iff (h : GroupHyp S A lab ep) {i j : ℕ} (hi : i < A.length) (hj : j < A.length) :
    (grpKeys S A lab ep).getD (lab.getD i 0) 0 = (grpKeys S A lab ep).getD (lab.getD j 0) 0 ↔
      S.toHGraph.bd (S.toHGraph.intComp A.toFinset A[i]) =
        S.toHGraph.bd (S.toHGraph.intComp A.toFinset A[j]) := by
  rw [h.key_eq hi, h.key_eq hj, posKey_eq_iff]
  constructor
  · intro hk
    have hmem : ∀ u, u ∈ S.toHGraph.inc ep → ∃ t < (slotVerts S ep).length,
        (slotVerts S ep).getD t 0 = u := by
      intro u hu
      have hu' := (mem_slotVerts h.valid h.ep_mem u).mpr hu
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu'
      exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩
    ext u
    constructor
    · intro hu
      obtain ⟨t, ht, rfl⟩ := hmem u (h.bd_sub (List.getElem_mem hi) hu)
      have := hk t ht
      simp only [decide_eq_decide] at this
      exact this.mp hu
    · intro hu
      obtain ⟨t, ht, rfl⟩ := hmem u (h.bd_sub (List.getElem_mem hj) hu)
      have := hk t ht
      simp only [decide_eq_decide] at this
      exact this.mpr hu
  · intro hb t _
    rw [hb]

lemma key_lt (h : GroupHyp S A lab ep) {i : ℕ} (hi : i < A.length) :
    (grpKeys S A lab ep).getD (lab.getD i 0) 0 < 2 ^ (S.toHGraph.inc ep).card := by
  rw [h.key_eq hi, ← length_slotVerts h.valid h.ep_mem]; exact posKey_lt _ _

lemma mem_grpPairs {x : ℕ × ℕ} : x ∈ grpPairs S A lab ep ↔ ∃ i < A.length,
    x = ((grpKeys S A lab ep).getD (lab.getD i 0) 0, A.getD i 0) := by
  unfold grpPairs pairList
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

lemma pairs_fst_lt (h : GroupHyp S A lab ep) :
    ∀ x ∈ grpPairs S A lab ep, x.1 < 2 ^ (S.toHGraph.inc ep).card := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_grpPairs.mp hx
  exact h.key_lt hi

lemma pairs_snd (S : HGState) (A lab : List ℕ) (ep : ℕ) :
    (grpPairs S A lab ep).map Prod.snd = A := by
  unfold grpPairs pairList
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2

/-- The groups list `A`. -/
lemma parts_perm (h : GroupHyp S A lab ep) : (grpParts S A lab ep).flatten.Perm A := by
  unfold grpParts
  rw [flatten_bucketsOf]
  have := targets_adjOf_perm h.pairs_fst_lt
  rwa [pairs_snd] at this

lemma parts_ne {C : List ℕ} (hC : C ∈ grpParts S A lab ep) : C ≠ [] := by
  obtain ⟨_, _, _, hne⟩ := mem_bucketsOf hC; exact hne

lemma parts_length (S : HGState) (A lab : List ℕ) (ep : ℕ) :
    (grpParts S A lab ep).length ≤ 2 ^ (S.toHGraph.inc ep).card :=
  length_bucketsOf_le _ _

/-- Each group is the union of the internal components of `A` whose boundary is that of the
internal component of one of its hyperedges. -/
lemma parts_eq (h : GroupHyp S A lab ep) {C : List ℕ} (hC : C ∈ grpParts S A lab ep) :
    ∃ e ∈ A, C.toFinset = S.toHGraph.semiIntComp A.toFinset
      (S.toHGraph.bd (S.toHGraph.intComp A.toFinset e)) := by
  obtain ⟨z, -, rfl, hne⟩ := mem_bucketsOf hC
  have hmemC : ∀ x, x ∈ adjOf (grpPairs S A lab ep) z ↔ ∃ i < A.length,
      (grpKeys S A lab ep).getD (lab.getD i 0) 0 = z ∧ A.getD i 0 = x := by
    intro x
    unfold adjOf
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨y, ⟨hy, rfl⟩, rfl⟩
      obtain ⟨i, hi, rfl⟩ := mem_grpPairs.mp hy
      exact ⟨i, hi, rfl, rfl⟩
    · rintro ⟨i, hi, hz, rfl⟩
      exact ⟨_, ⟨mem_grpPairs.mpr ⟨i, hi, rfl⟩, hz⟩, rfl⟩
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨i0, hi0, hz0, rfl⟩ := (hmemC x0).mp hx0
  refine ⟨A[i0], List.getElem_mem hi0, ?_⟩
  ext x
  rw [List.mem_toFinset, hmemC, HGraph.semiIntComp, Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨i, hi, hz, rfl⟩
    rw [List.getD_eq_getElem _ _ hi]
    refine ⟨List.getElem_mem hi, (h.key_eq_iff hi hi0).mp ?_⟩
    rw [hz, ← hz0]
  · rintro ⟨hxA, hbd⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxA
    refine ⟨i, hi, ?_, List.getD_eq_getElem _ _ hi⟩
    rw [← hz0]
    exact (h.key_eq_iff hi hi0).mpr hbd

/-- **The groups of Lemma 9.2.** Each group is semi-internally connected, and its boundary lies
in `V(e_p)`. -/
lemma parts_sic (h : GroupHyp S A lab ep) {C : List ℕ} (hC : C ∈ grpParts S A lab ep) :
    S.toHGraph.IsSemiInternallyConnected C.toFinset ∧
      S.toHGraph.bd C.toFinset ⊆ S.toHGraph.inc ep := by
  obtain ⟨e, he, hCe⟩ := h.parts_eq hC
  have hAG : A.toFinset ⊆ S.toHGraph.edges := fun x hx => h.sub x (List.mem_toFinset.mp hx)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (parts_ne hC)
  have hxC : x ∈ C.toFinset := List.mem_toFinset.mpr hx
  rw [hCe] at hxC ⊢
  obtain ⟨hb, hs⟩ := HGraph.semiIntComp_props hAG ⟨x, hxC⟩
  refine ⟨hs, ?_⟩
  rw [hb]
  exact h.bd_sub he

end GroupHyp

end MinorDecomp
