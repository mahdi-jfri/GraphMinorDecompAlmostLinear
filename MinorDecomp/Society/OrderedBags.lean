module

public import MinorDecomp.Society.PathDecomp
public import MinorDecomp.Society.Uncrossing
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Ordered bags under a depth bound (Lemma 11.1)

This file formalizes the mathematical part of **Lemma 11.1 (Ordered bags under a depth bound)**
from Section 11 ("Ordered bags by dividing the boundary in half") of
M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

> Let `(F, Ω)` be a society whose graph `F` has `n` vertices and `m` edges. Let `d` be a
> nonnegative integer bounding its depth, and let `y_1, …, y_t` be its nonempty boundary order. One
> can construct a path decomposition `B_1, …, B_t` with `y_i ∈ B_i` at each index and
> `|B_i ∩ B_{i+1}| ≤ d`, because each consecutive intersection is a minimum cut between two
> boundary intervals and the depth bounds such cuts. The running time is
> `O((d + 1)(n + m + (d + 1)t) log(t + 1))` for a simple graph.
>
> The retained set `D` consists of the society vertices and all consecutive bag intersections. For
> each index `i`, let `D_i` be the retained vertices in `B_i`, and interpret an intersection beyond
> either end as empty. Then `D_i = D ∩ B_i = {y_i} ∪ (B_{i-1} ∩ B_i) ∪ (B_i ∩ B_{i+1})`. The first
> equality is the definition of the retained part of the bag. The second follows from connected
> occurrence: every other retained vertex occurs at another index and therefore crosses an adjacent
> bag intersection. Consequently `|D_i| ≤ 2d + 1`, by adding the one designated boundary vertex and
> the two intersections, each of size at most `d`. Let `P_i` be the vertices of `B_i` outside
> `D_i`. Every vertex of `P_i` occurs only at index `i`, and `N_F(P_i) ⊆ D_i`, because every edge
> at such a vertex must be covered by its unique bag.

## Main definitions
* `IsMinCutProvider`: specification of a minimum-cut oracle returning a cut split `(A, B)` of
  `(H, V)` separating `X` from `Z`, so that an algorithmic implementation can supply its own cut
  routine.
* `orderedBagsRec`, `orderedBags`: the recursive bisection construction of paragraph 2, passing the
  cut `S = A ∩ B` to both halves and omitting edges wholly in `S`.
* `leftAdhesion`, `rightAdhesion`, `retainedSet`, `retainedBag`, `privateBag`, `Graph.openNbr`:
  the retained set `D`, retained bag `D_i`, private set `P_i = B_i \ D_i`, and open neighbourhood
  `N_F(X)`.

## Main results
* `exists_isMinCutProvider`: every graph admits a minimum-cut provider (non-vacuity of the oracle
  hypothesis).
* `orderedBags_spec`: for any minimum-cut provider `cut`, `orderedBags cut F` satisfies all
  conclusions of Lemma 11.1.
* `lemma_11_1_ordered_bags`: **Lemma 11.1 (Ordered bags under a depth bound)** in mathematical form.
-/

namespace MinorDecomp

@[expose] public section

/-- A minimum-cut provider for the recursive bisection of Lemma 11.1: given a graph `H` on vertex
set `V ⊆ V(H)` (with all edges inside `V`) and terminal sets `X, Z ⊆ V`, returns a minimum
`(X, Z)`-cut split `(A, B)` of `(H, V)`. -/
def IsMinCutProvider (cut : Graph → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ) : Prop :=
  ∀ (H : Graph) (V X Z : Finset ℕ),
    V ⊆ Finset.range H.n → (∀ e ∈ H.edges, e.1 ∈ V ∧ e.2 ∈ V) →
    X ⊆ V → Z ⊆ V →
    H.IsCutSplit V X Z (cut H V X Z).1 (cut H V X Z).2

/-- The recursive bisection of Lemma 11.1 (Section 11): given a graph `H`, vertex
set `V`, nonempty boundary interval `Y`, and end sets `L, R`, return `[V]` when `|Y| ≤ 1`;
otherwise halve `Y` into `I, J`, split `(H, V)` by a minimum `(L ∪ I, J ∪ R)`-cut `(A, B)` with
`S = A ∩ B`, recurse on `(H[A] - E(S), A, I, L, S)` and `(H[B] - E(S), B, J, S, R)`, and
concatenate the resulting bag lists. -/
def orderedBagsRec (cut : Graph → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ)
    (H : Graph) (V : Finset ℕ) (Y : List ℕ) (L R : Finset ℕ) : List (Finset ℕ) :=
  if Y.length ≤ 1 then
    [V]
  else
    let k := Y.length / 2
    let I := Y.take k
    let J := Y.drop k
    let ab := cut H V (L ∪ I.toFinset) (J.toFinset ∪ R)
    let A := ab.1
    let B := ab.2
    let S := A ∩ B
    orderedBagsRec cut (H.restrictOmit A S) A I L S ++
      orderedBagsRec cut (H.restrictOmit B S) B J S R
termination_by Y.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

/-- Top-level call of the recursive bisection on a society `F` with initially empty end sets. -/
def orderedBags (cut : Graph → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ)
    (F : Society) : List (Finset ℕ) :=
  orderedBagsRec cut F.graph (Finset.range F.graph.n) F.sites ∅ ∅

/-- Left consecutive bag intersection `B_{i-1} ∩ B_i`, empty at `i = 0`. -/
def leftAdhesion (B : List (Finset ℕ)) (i : ℕ) : Finset ℕ :=
  if i = 0 then ∅ else B.getD (i - 1) ∅ ∩ B.getD i ∅

/-- Right consecutive bag intersection `B_i ∩ B_{i+1}`, empty at `i + 1 ≥ B.length`. -/
def rightAdhesion (B : List (Finset ℕ)) (i : ℕ) : Finset ℕ :=
  B.getD i ∅ ∩ B.getD (i + 1) ∅

/-- The retained set `D` of Lemma 11.1: all society vertices together with all
consecutive bag intersections `B_i ∩ B_{i+1}`. -/
def retainedSet (Ω : List ℕ) (B : List (Finset ℕ)) : Finset ℕ :=
  Ω.toFinset ∪ (Finset.range (B.length - 1)).biUnion fun i => B.getD i ∅ ∩ B.getD (i + 1) ∅

/-- The retained bag at index `i`:
`D_i = {y_i} ∪ (B_{i-1} ∩ B_i) ∪ (B_i ∩ B_{i+1})`, with empty end intersections. -/
def retainedBag (Ω : List ℕ) (B : List (Finset ℕ)) (i : ℕ) : Finset ℕ :=
  {Ω.getD i 0} ∪ leftAdhesion B i ∪ rightAdhesion B i

/-- The private vertices of bag `i`: `P_i = B_i \ D_i`. -/
def privateBag (Ω : List ℕ) (B : List (Finset ℕ)) (i : ℕ) : Finset ℕ :=
  B.getD i ∅ \ retainedBag Ω B i

/-- The open neighbourhood `N_G(X)` of a vertex set `X` in `G`: all vertices of `G` outside `X`
adjacent to at least one vertex of `X`. -/
noncomputable def Graph.openNbr (G : Graph) (X : Finset ℕ) : Finset ℕ :=
  letI := Classical.decPred fun u => u ∉ X ∧ ∃ v ∈ X, G.adj.Adj v u
  (Finset.range G.n).filter fun u => u ∉ X ∧ ∃ v ∈ X, G.adj.Adj v u

end

public section

lemma Graph.mem_openNbr {G : Graph} {X : Finset ℕ} {u : ℕ} :
    u ∈ G.openNbr X ↔ u < G.n ∧ u ∉ X ∧ ∃ v ∈ X, G.adj.Adj v u := by
  classical
  simp [Graph.openNbr]

/-- Existence of a minimum-cut provider (showing `IsMinCutProvider` is always satisfiable). -/
theorem exists_isMinCutProvider :
    ∃ cut : Graph → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ,
      IsMinCutProvider cut := by
  classical
  refine ⟨fun H V X Z =>
    if h : V ⊆ Finset.range H.n ∧ (∀ e ∈ H.edges, e.1 ∈ V ∧ e.2 ∈ V) ∧ X ⊆ V ∧ Z ⊆ V then
      let A := Classical.choose (H.exists_isCutSplit h.1 h.2.1 h.2.2.1 h.2.2.2)
      let B := Classical.choose (Classical.choose_spec (H.exists_isCutSplit h.1 h.2.1 h.2.2.1 h.2.2.2))
      (A, B)
    else (∅, ∅), ?_⟩
  intro H V X Z hV hE hX hZ
  have hcond : V ⊆ Finset.range H.n ∧ (∀ e ∈ H.edges, e.1 ∈ V ∧ e.2 ∈ V) ∧ X ⊆ V ∧ Z ⊆ V :=
    ⟨hV, hE, hX, hZ⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  exact Classical.choose_spec (Classical.choose_spec (H.exists_isCutSplit hV hE hX hZ))

/-! ## Inductive verification of `orderedBagsRec` -/

private lemma orderedBagsRec_spec_aux
    {cut : Graph → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ}
    (hcut : IsMinCutProvider cut) (d : ℕ) :
    ∀ (n : ℕ) (H : Graph) (V : Finset ℕ) (Y : List ℕ) (L R : Finset ℕ),
      Y.length = n →
      V ⊆ Finset.range H.n →
      (∀ e ∈ H.edges, e.1 ∈ V ∧ e.2 ∈ V) →
      Y ≠ [] →
      (∀ y ∈ Y, y ∈ V) →
      L ⊆ V →
      R ⊆ V →
      (∀ I J : List ℕ, I ≠ [] → J ≠ [] → I ++ J = Y →
        H.minCut (L ∪ I.toFinset) (J.toFinset ∪ R) ≤ d) →
      let Bs := orderedBagsRec cut H V Y L R
      Bs.length = Y.length ∧
      H.IsPathDecompositionOn V Bs ∧
      (∀ i : Fin Y.length, Y[i] ∈ Bs.getD i.1 ∅) ∧
      L ⊆ Bs.getD 0 ∅ ∧
      R ⊆ Bs.getD (Bs.length - 1) ∅ ∧
      PathAdhesionAtMost Bs d := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H V Y L R hlen hV hE hY_ne hY_sub hL hR hcuts
    by_cases hle1 : Y.length ≤ 1
    · -- Base case: singleton interval `Y = [y]`, return `[V]`.
      have hlen1 : Y.length = 1 := by
        have := List.length_pos_iff.mpr hY_ne
        omega
      have hBs : orderedBagsRec cut H V Y L R = [V] := by
        rw [orderedBagsRec]
        simp only [hle1, ↓reduceIte]
      dsimp only
      rw [hBs]
      refine ⟨by simp [hlen1], ?_, ?_, by simpa using hL, by simpa using hR, ?_⟩
      · refine ⟨List.cons_ne_nil _ _, fun i => by fin_cases i; exact Finset.Subset.refl V,
          fun v hv => ⟨⟨0, by simp⟩, by simpa using hv⟩,
          fun e he => ⟨⟨0, by simp⟩, by simpa using (hE e he).1, by simpa using (hE e he).2⟩,
          fun v i j l _ _ hi _ => by fin_cases i; fin_cases j; exact hi⟩
      · intro i
        have hi0 : i.1 = 0 := by omega
        simp only [hi0, List.getD_cons_zero]
        exact hY_sub Y[i] (List.getElem_mem i.2)
      · intro i hi
        simp at hi
    · -- Inductive step: halve `Y` into `I = Y.take k`, `J = Y.drop k`.
      let k := Y.length / 2
      let I := Y.take k
      let J := Y.drop k
      have hk_pos : 0 < k := by simp only [k]; omega
      have hk_lt : k < Y.length := by simp only [k]; omega
      have hI_len : I.length = k := by simp only [I, List.length_take]; omega
      have hJ_len : J.length = Y.length - k := by simp only [J, List.length_drop]
      have hI_ne : I ≠ [] := List.length_pos_iff.mp (by omega)
      have hJ_ne : J ≠ [] := List.length_pos_iff.mp (by omega)
      have hIJ : I ++ J = Y := List.take_append_drop k Y
      have hI_subV : I.toFinset ⊆ V := fun y hy =>
        hY_sub y (hIJ ▸ List.mem_append_left J (List.mem_toFinset.mp hy))
      have hJ_subV : J.toFinset ⊆ V := fun y hy =>
        hY_sub y (hIJ ▸ List.mem_append_right I (List.mem_toFinset.mp hy))
      have hXmV : L ∪ I.toFinset ⊆ V := Finset.union_subset hL hI_subV
      have hYmV : J.toFinset ∪ R ⊆ V := Finset.union_subset hJ_subV hR
      let ab := cut H V (L ∪ I.toFinset) (J.toFinset ∪ R)
      let A := ab.1
      let B := ab.2
      let S := A ∩ B
      have hsplit : H.IsCutSplit V (L ∪ I.toFinset) (J.toFinset ∪ R) A B :=
        hcut H V (L ∪ I.toFinset) (J.toFinset ∪ R) hV hE hXmV hYmV
      have hAV : A ⊆ V := by rw [← hsplit.1]; exact Finset.subset_union_left
      have hBV : B ⊆ V := by rw [← hsplit.1]; exact Finset.subset_union_right
      have hA_range : A ⊆ Finset.range (H.restrictOmit A S).n := hAV.trans hV
      have hB_range : B ⊆ Finset.range (H.restrictOmit B S).n := hBV.trans hV
      have hLA : L ⊆ A := Finset.subset_union_left.trans hsplit.2.1
      have hIA : I.toFinset ⊆ A := Finset.subset_union_right.trans hsplit.2.1
      have hJB : J.toFinset ⊆ B := Finset.subset_union_left.trans hsplit.2.2.1
      have hRB : R ⊆ B := Finset.subset_union_right.trans hsplit.2.2.1
      -- Cut bound passes to the left child by `uncrossing_left`.
      have hcutsL : ∀ I₁ I₂ : List ℕ, I₁ ≠ [] → I₂ ≠ [] → I₁ ++ I₂ = I →
          (H.restrictOmit A S).minCut (L ∪ I₁.toFinset) (I₂.toFinset ∪ S) ≤ d := by
        intro I₁ I₂ hI₁_ne hI₂_ne hI₁₂
        have hI₁_sub : I₁.toFinset ⊆ I.toFinset := fun y hy =>
          List.mem_toFinset.mpr (hI₁₂ ▸ List.mem_append_left I₂ (List.mem_toFinset.mp hy))
        have hI₂_sub : I₂.toFinset ⊆ I.toFinset := fun y hy =>
          List.mem_toFinset.mpr (hI₁₂ ▸ List.mem_append_right I₁ (List.mem_toFinset.mp hy))
        have hpar : H.minCut (L ∪ I₁.toFinset) ((I₂ ++ J).toFinset ∪ R) ≤ d :=
          hcuts I₁ (I₂ ++ J) hI₁_ne (by simp [hI₂_ne]) (by rw [← List.append_assoc, hI₁₂, hIJ])
        have hYz_eq : (I₂ ++ J).toFinset ∪ R = I₂.toFinset ∪ (J.toFinset ∪ R) := by
          rw [List.toFinset_append, Finset.union_assoc]
        rw [hYz_eq] at hpar
        have hunc := uncrossing_left hV hE hXmV hYmV
          (Finset.union_subset_union_right hI₁_sub)
          (Finset.union_subset (hI₂_sub.trans hI_subV) hYmV)
          Finset.subset_union_right
          hsplit hA_range (fun e he => Graph.restrictOmit_edges_in he)
          (fun _ _ _ _ hadj => Graph.restrictOmit_adj_le hadj)
          (Finset.union_subset (hI₂_sub.trans hIA) Finset.inter_subset_left)
          (Finset.union_subset
            (Finset.subset_union_left.trans Finset.subset_union_left)
            Finset.subset_union_right)
        exact le_trans hunc hpar
      -- Cut bound passes to the right child by `uncrossing_right`.
      have hcutsR : ∀ J₁ J₂ : List ℕ, J₁ ≠ [] → J₂ ≠ [] → J₁ ++ J₂ = J →
          (H.restrictOmit B S).minCut (S ∪ J₁.toFinset) (J₂.toFinset ∪ R) ≤ d := by
        intro J₁ J₂ hJ₁_ne hJ₂_ne hJ₁₂
        have hJ₁_sub : J₁.toFinset ⊆ J.toFinset := fun y hy =>
          List.mem_toFinset.mpr (hJ₁₂ ▸ List.mem_append_left J₂ (List.mem_toFinset.mp hy))
        have hJ₂_sub : J₂.toFinset ⊆ J.toFinset := fun y hy =>
          List.mem_toFinset.mpr (hJ₁₂ ▸ List.mem_append_right J₁ (List.mem_toFinset.mp hy))
        have hpar : H.minCut (L ∪ (I ++ J₁).toFinset) (J₂.toFinset ∪ R) ≤ d :=
          hcuts (I ++ J₁) J₂ (by simp [hI_ne]) hJ₂_ne (by rw [List.append_assoc, hJ₁₂, hIJ])
        have hXz_eq : L ∪ (I ++ J₁).toFinset = (L ∪ I.toFinset) ∪ J₁.toFinset := by
          rw [List.toFinset_append, Finset.union_assoc]
        rw [hXz_eq] at hpar
        have hunc := uncrossing_right hV hE hXmV hYmV
          (Finset.union_subset hXmV (hJ₁_sub.trans hJ_subV))
          Finset.subset_union_left
          (Finset.union_subset_union_left hJ₂_sub)
          hsplit hB_range (fun e he => Graph.restrictOmit_edges_in he)
          (fun _ _ _ _ hadj => Graph.restrictOmit_adj_le hadj)
          (Finset.union_subset Finset.inter_subset_right (hJ₁_sub.trans hJB))
          (Finset.union_subset
            Finset.subset_union_right
            (Finset.subset_union_right.trans Finset.subset_union_left))
        exact le_trans hunc hpar
      -- Apply the induction hypothesis to both children.
      have hIH_L := ih I.length (by omega) (H.restrictOmit A S) A I L S rfl
        hA_range (fun e he => Graph.restrictOmit_edges_in he) hI_ne
        (fun y hy => hIA (List.mem_toFinset.mpr hy)) hLA Finset.inter_subset_left hcutsL
      have hIH_R := ih J.length (by omega) (H.restrictOmit B S) B J S R rfl
        hB_range (fun e he => Graph.restrictOmit_edges_in he) hJ_ne
        (fun y hy => hJB (List.mem_toFinset.mpr hy)) Finset.inter_subset_right hRB hcutsR
      set BsL := orderedBagsRec cut (H.restrictOmit A S) A I L S
      set BsR := orderedBagsRec cut (H.restrictOmit B S) B J S R
      rcases hIH_L with ⟨hBsL_len, hPD_L, hsites_L, hL_first, hS_last, hadh_L⟩
      rcases hIH_R with ⟨hBsR_len, hPD_R, hsites_R, hS_first, hR_last, hadh_R⟩
      have hBs_eq : orderedBagsRec cut H V Y L R = BsL ++ BsR := by
        rw [orderedBagsRec]
        simp only [hle1, ↓reduceIte]
        rfl
      dsimp only
      rw [hBs_eq]
      have htot_len : (BsL ++ BsR).length = Y.length := by
        rw [List.length_append, hBsL_len, hBsR_len]
        omega
      have hS_card : S.card ≤ d := by
        rw [hsplit.2.2.2.2]
        exact hcuts I J hI_ne hJ_ne hIJ
      have hBsL_pos : 0 < BsL.length := by omega
      have hBsR_pos : 0 < BsR.length := by omega
      refine ⟨htot_len, ?_, ?_, ?_, ?_, ?_⟩
      · -- `H.IsPathDecompositionOn V (BsL ++ BsR)`
        refine ⟨List.length_pos_iff.mp (by omega), ?_, ?_, ?_, ?_⟩
        · intro i
          by_cases hi : i.1 < BsL.length
          · simp only [Fin.getElem_fin, List.getElem_append_left hi]
            exact (hPD_L.2.1 ⟨i.1, hi⟩).trans hAV
          · simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt hi)]
            have hi2 : i.1 < BsL.length + BsR.length := by simpa [List.length_append] using i.2
            exact (hPD_R.2.1 ⟨i.1 - BsL.length, by omega⟩).trans hBV
        · intro v hv
          have hv' : v ∈ A ∪ B := hsplit.1.symm ▸ hv
          rcases Finset.mem_union.mp hv' with hvA | hvB
          · obtain ⟨i, hi⟩ := hPD_L.2.2.1 v hvA
            refine ⟨⟨i.1, by rw [List.length_append]; omega⟩, ?_⟩
            simp only [Fin.getElem_fin, List.getElem_append_left i.2]
            exact hi
          · obtain ⟨j, hj⟩ := hPD_R.2.2.1 v hvB
            refine ⟨⟨BsL.length + j.1, by rw [List.length_append]; omega⟩, ?_⟩
            simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left]
            exact hj
        · -- Edge coverage: omitted edges wholly in `S` are covered by `BsL[BsL.length - 1]`.
          intro e he
          have heV := hE e he
          by_cases hbothS : e.1 ∈ S ∧ e.2 ∈ S
          · have hlast_idx : BsL.length - 1 < (BsL ++ BsR).length := by
              rw [List.length_append]; omega
            refine ⟨⟨BsL.length - 1, hlast_idx⟩, ?_, ?_⟩
            · simp only [Fin.getElem_fin, List.getElem_append_left (show BsL.length - 1 < BsL.length by omega)]
              have := hS_last hbothS.1
              rwa [List.getD_eq_getElem _ _ (by omega)] at this
            · simp only [Fin.getElem_fin, List.getElem_append_left (show BsL.length - 1 < BsL.length by omega)]
              have := hS_last hbothS.2
              rwa [List.getD_eq_getElem _ _ (by omega)] at this
          · by_cases hbothA : e.1 ∈ A ∧ e.2 ∈ A
            · have heL : e ∈ (H.restrictOmit A S).edges :=
                Graph.restrictOmit_edges_mem.mpr ⟨he, hbothA.1, hbothA.2, hbothS⟩
              obtain ⟨i, h1, h2⟩ := hPD_L.2.2.2.1 e heL
              refine ⟨⟨i.1, by rw [List.length_append]; omega⟩, ?_, ?_⟩
              · simp only [Fin.getElem_fin, List.getElem_append_left i.2]; exact h1
              · simp only [Fin.getElem_fin, List.getElem_append_left i.2]; exact h2
            · have hbothB : e.1 ∈ B ∧ e.2 ∈ B := by
                have h1 : e.1 ∈ A ∪ B := hsplit.1.symm ▸ heV.1
                have h2 : e.2 ∈ A ∪ B := hsplit.1.symm ▸ heV.2
                rcases Finset.mem_union.mp h1 with h1A | h1B <;>
                rcases Finset.mem_union.mp h2 with h2A | h2B
                · exact (hbothA ⟨h1A, h2A⟩).elim
                · by_cases h1B' : e.1 ∈ B
                  · exact ⟨h1B', h2B⟩
                  · by_cases h2A' : e.2 ∈ A
                    · exact (hbothA ⟨h1A, h2A'⟩).elim
                    · exfalso
                      have hne12 : e.1 ≠ e.2 := fun heq => h2A' (heq ▸ h1A)
                      exact hsplit.2.2.2.1 e.1 (Finset.mem_sdiff.mpr ⟨h1A, h1B'⟩)
                        e.2 (Finset.mem_sdiff.mpr ⟨h2B, h2A'⟩) ⟨hne12, e, he, Or.inl ⟨rfl, rfl⟩⟩
                · by_cases h2B' : e.2 ∈ B
                  · exact ⟨h1B, h2B'⟩
                  · by_cases h1A' : e.1 ∈ A
                    · exact (hbothA ⟨h1A', h2A⟩).elim
                    · exfalso
                      have hne21 : e.2 ≠ e.1 := fun heq => h1A' (heq ▸ h2A)
                      exact hsplit.2.2.2.1 e.2 (Finset.mem_sdiff.mpr ⟨h2A, h2B'⟩)
                        e.1 (Finset.mem_sdiff.mpr ⟨h1B, h1A'⟩) ⟨hne21, e, he, Or.inr ⟨rfl, rfl⟩⟩
                · exact ⟨h1B, h2B⟩
              have heR : e ∈ (H.restrictOmit B S).edges :=
                Graph.restrictOmit_edges_mem.mpr ⟨he, hbothB.1, hbothB.2, hbothS⟩
              obtain ⟨j, h1, h2⟩ := hPD_R.2.2.2.1 e heR
              refine ⟨⟨BsL.length + j.1, by rw [List.length_append]; omega⟩, ?_, ?_⟩
              · simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact h1
              · simp only [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right _ _),
                  Nat.add_sub_cancel_left]
                exact h2
        · -- Interval occurrence across the concatenation.
          intro v i j l hij hjl hvi hvl
          by_cases hl : l.1 < BsL.length
          · have hi : i.1 < BsL.length := by omega
            have hj : j.1 < BsL.length := by omega
            simp only [Fin.getElem_fin, List.getElem_append_left hi] at hvi
            simp only [Fin.getElem_fin, List.getElem_append_left hl] at hvl
            simp only [Fin.getElem_fin, List.getElem_append_left hj]
            exact hPD_L.2.2.2.2 v ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ hij hjl hvi hvl
          · by_cases hi : BsL.length ≤ i.1
            · have hj : BsL.length ≤ j.1 := by omega
              have hl' : BsL.length ≤ l.1 := by omega
              simp only [Fin.getElem_fin, List.getElem_append_right hi] at hvi
              simp only [Fin.getElem_fin, List.getElem_append_right hl'] at hvl
              simp only [Fin.getElem_fin, List.getElem_append_right hj]
              have hlen_app : (BsL ++ BsR).length = BsL.length + BsR.length := List.length_append
              exact hPD_R.2.2.2.2 v
                ⟨i.1 - BsL.length, by have := i.2; omega⟩
                ⟨j.1 - BsL.length, by have := j.2; omega⟩
                ⟨l.1 - BsL.length, by have := l.2; omega⟩
                (by change i.1 - BsL.length ≤ j.1 - BsL.length; omega)
                (by change j.1 - BsL.length ≤ l.1 - BsL.length; omega) hvi hvl
            · -- `i < BsL.length ≤ l`: so `v ∈ A ∩ B = S`.
              have hi_lt : i.1 < BsL.length := Nat.lt_of_not_le hi
              have hl_ge : BsL.length ≤ l.1 := Nat.le_of_not_lt hl
              simp only [Fin.getElem_fin, List.getElem_append_left hi_lt] at hvi
              simp only [Fin.getElem_fin, List.getElem_append_right hl_ge] at hvl
              have hlen_app : (BsL ++ BsR).length = BsL.length + BsR.length := List.length_append
              have hvA : v ∈ A := hPD_L.2.1 ⟨i.1, hi_lt⟩ hvi
              have hvB : v ∈ B := hPD_R.2.1 ⟨l.1 - BsL.length, by have := l.2; omega⟩ hvl
              have hvS : v ∈ S := Finset.mem_inter.mpr ⟨hvA, hvB⟩
              by_cases hj : j.1 < BsL.length
              · simp only [Fin.getElem_fin, List.getElem_append_left hj]
                have hv_last : v ∈ BsL[BsL.length - 1]'(by omega) := by
                  have := hS_last hvS
                  rwa [List.getD_eq_getElem _ _ (by omega)] at this
                exact hPD_L.2.2.2.2 v ⟨i.1, hi_lt⟩ ⟨j.1, hj⟩ ⟨BsL.length - 1, by omega⟩
                  hij (by change j.1 ≤ BsL.length - 1; omega) hvi hv_last
              · have hj_ge : BsL.length ≤ j.1 := Nat.le_of_not_lt hj
                simp only [Fin.getElem_fin, List.getElem_append_right hj_ge]
                have hv_first : v ∈ BsR[0]'hBsR_pos := by
                  have := hS_first hvS
                  rwa [List.getD_eq_getElem _ _ hBsR_pos] at this
                exact hPD_R.2.2.2.2 v ⟨0, hBsR_pos⟩
                  ⟨j.1 - BsL.length, by have := j.2; omega⟩
                  ⟨l.1 - BsL.length, by have := l.2; omega⟩
                  (Nat.zero_le _) (by change j.1 - BsL.length ≤ l.1 - BsL.length; omega) hv_first hvl
      · -- `Y[i] ∈ (BsL ++ BsR).getD i.1 ∅`
        intro i
        have hi_tot : i.1 < (BsL ++ BsR).length := by omega
        rw [List.getD_eq_getElem _ _ hi_tot]
        by_cases hi : i.1 < BsL.length
        · rw [List.getElem_append_left hi]
          have hiI : i.1 < I.length := by omega
          have hYi : Y[i] = I[i.1]'hiI := by
            simp only [Fin.getElem_fin, I, List.getElem_take]
          rw [hYi]
          have := hsites_L ⟨i.1, hiI⟩
          rwa [List.getD_eq_getElem _ _ hi] at this
        · have hi_ge : BsL.length ≤ i.1 := Nat.le_of_not_lt hi
          rw [List.getElem_append_right hi_ge]
          have hiJ : i.1 - BsL.length < J.length := by omega
          have hYi : Y[i] = J[i.1 - BsL.length]'hiJ := by
            simp only [Fin.getElem_fin, J, List.getElem_drop]
            congr 1; omega
          rw [hYi]
          have := hsites_R ⟨i.1 - BsL.length, hiJ⟩
          rwa [List.getD_eq_getElem _ _ (by omega)] at this
      · -- `L ⊆ (BsL ++ BsR).getD 0 ∅`
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left hBsL_pos]
        rwa [List.getD_eq_getElem _ _ hBsL_pos] at hL_first
      · -- `R ⊆ (BsL ++ BsR).getD ((BsL ++ BsR).length - 1) ∅`
        have hlast_lt : (BsL ++ BsR).length - 1 < (BsL ++ BsR).length := by omega
        have hlast_ge : BsL.length ≤ (BsL ++ BsR).length - 1 := by
          rw [List.length_append]; omega
        rw [List.getD_eq_getElem _ _ hlast_lt, List.getElem_append_right hlast_ge]
        have hsub : (BsL ++ BsR).length - 1 - BsL.length = BsR.length - 1 := by
          rw [List.length_append]; omega
        simp only [hsub]
        rwa [List.getD_eq_getElem _ _ (by omega)] at hR_last
      · -- `PathAdhesionAtMost (BsL ++ BsR) d`
        intro i hi
        by_cases hlt : i + 1 < BsL.length
        · rw [List.getElem_append_left (Nat.lt_of_succ_lt hlt), List.getElem_append_left hlt]
          exact hadh_L i hlt
        · by_cases hge : BsL.length ≤ i
          · rw [List.getElem_append_right hge, List.getElem_append_right (by omega)]
            have hidx : i + 1 - BsL.length = (i - BsL.length) + 1 := by omega
            have hRlt : (i - BsL.length) + 1 < BsR.length := by
              rw [List.length_append] at hi; omega
            have hcard := hadh_R (i - BsL.length) hRlt
            simpa only [hidx] using hcard
          · -- Join boundary: `i + 1 = BsL.length`, intersection is contained in `A ∩ B = S`.
            have hi_eq : i = BsL.length - 1 := by omega
            have hi1_eq : i + 1 = BsL.length := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hsubA : BsL[i]'(by omega) ⊆ A := hPD_L.2.1 ⟨i, by omega⟩
            have hsubB : BsR[i + 1 - BsL.length]'(by omega) ⊆ B :=
              hPD_R.2.1 ⟨i + 1 - BsL.length, by omega⟩
            have hsubS : BsL[i]'(by omega) ∩ BsR[i + 1 - BsL.length]'(by omega) ⊆ S :=
              Finset.inter_subset_inter hsubA hsubB
            exact le_trans (Finset.card_le_card hsubS) hS_card

/-! ## Prefix–suffix partitions of a society boundary -/

private lemma isIntervalPartition_of_append {Ω I J : List ℕ} (hnd : Ω.Nodup)
    (hI : I ≠ []) (hJ : J ≠ []) (hIJ : I ++ J = Ω) :
    IsIntervalPartition Ω I.toFinset J.toFinset := by
  have hlen : I.length + J.length = Ω.length := by
    rw [← hIJ, List.length_append]
  have hΩ_pos : 0 < Ω.length := by
    have := List.length_pos_iff.mpr hI; omega
  have hsegI : IsSegment Ω (I.toFinset : Set ℕ) := by
    refine ⟨0, I.length, by omega, ?_⟩
    ext v
    simp only [Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      have hjΩ : j < Ω.length := by omega
      rw [Nat.zero_add, Nat.mod_eq_of_lt hjΩ, List.getD_eq_getElem _ _ hjΩ]
      subst hIJ
      exact List.getElem_append_left hj
    · rintro ⟨j, hj, rfl⟩
      have hjΩ : j < Ω.length := by omega
      rw [Nat.zero_add, Nat.mod_eq_of_lt hjΩ, List.getD_eq_getElem _ _ hjΩ]
      subst hIJ
      rw [List.getElem_append_left hj]
      exact List.getElem_mem hj
  have hsegJ : IsSegment Ω (J.toFinset : Set ℕ) := by
    refine ⟨I.length, J.length, by omega, ?_⟩
    ext v
    simp only [Finset.mem_coe, List.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · intro hv
      rcases List.mem_iff_getElem.mp hv with ⟨j, hj, rfl⟩
      refine ⟨j, hj, ?_⟩
      have hjΩ : I.length + j < Ω.length := by omega
      rw [Nat.mod_eq_of_lt hjΩ, List.getD_eq_getElem _ _ hjΩ]
      subst hIJ
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    · rintro ⟨j, hj, rfl⟩
      have hjΩ : I.length + j < Ω.length := by omega
      rw [Nat.mod_eq_of_lt hjΩ, List.getD_eq_getElem _ _ hjΩ]
      subst hIJ
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact List.getElem_mem hj
  have hAne : I.toFinset.Nonempty := by
    cases I with
    | nil => exact (hI rfl).elim
    | cons a _ => exact ⟨a, by simp⟩
  have hBne : J.toFinset.Nonempty := by
    cases J with
    | nil => exact (hJ rfl).elim
    | cons b _ => exact ⟨b, by simp⟩
  have hdisj : Disjoint I.toFinset J.toFinset := by
    rw [Finset.disjoint_left]
    intro v hvI hvJ
    have hnd' : (I ++ J).Nodup := hIJ ▸ hnd
    exact (List.nodup_append.mp hnd').2.2 v (List.mem_toFinset.mp hvI) v
      (List.mem_toFinset.mp hvJ) rfl
  have hun : I.toFinset ∪ J.toFinset = Ω.toFinset := by
    rw [← List.toFinset_append, hIJ]
  exact ⟨hsegI, hsegJ, hAne, hBne, hdisj, hun⟩

/-! ## Retained sets, private bags and open neighbourhoods (paragraph 2 of Lemma 11.1) -/

/-- If `v ∈ B_i` also occurs in some bag `B_j` with `j ≠ i`, then `v` lies in an adjacent adhesion
at `i` (`leftAdhesion B i ∪ rightAdhesion B i`). -/
lemma mem_adj_adhesion_of_other_bag {G : Graph} {B : List (Finset ℕ)}
    (hB : G.IsPathDecomposition B) {v : ℕ} {i j : Fin B.length}
    (hi : v ∈ B[i]) (hj : v ∈ B[j]) (hne : j.1 ≠ i.1) :
    v ∈ leftAdhesion B i.1 ∪ rightAdhesion B i.1 := by
  rw [Finset.mem_union]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hi_pos : i.1 ≠ 0 := by omega
    unfold leftAdhesion
    simp only [hi_pos, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (show i.1 - 1 < B.length by omega),
      List.getD_eq_getElem _ _ i.2, Finset.mem_inter]
    refine ⟨?_, hi⟩
    exact hB.2.2.2.2.2 v j ⟨i.1 - 1, by omega⟩ i
      (by change j.1 ≤ i.1 - 1; omega) (by change i.1 - 1 ≤ i.1; omega) hj hi
  · right
    unfold rightAdhesion
    have hi1 : i.1 + 1 < B.length := by omega
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ hi1, Finset.mem_inter]
    refine ⟨hi, ?_⟩
    exact hB.2.2.2.2.2 v i ⟨i.1 + 1, hi1⟩ j
      (by change i.1 ≤ i.1 + 1; omega) (by change i.1 + 1 ≤ j.1; omega) hi hj

/-- Paragraph 2 of Lemma 11.1:
`D_i = D ∩ B_i = {y_i} ∪ (B_{i-1} ∩ B_i) ∪ (B_i ∩ B_{i+1})`. -/
theorem retainedBag_eq_inter {G : Graph} {Ω : List ℕ} {B : List (Finset ℕ)}
    (hB : G.IsPathDecomposition B) (hlen : B.length = Ω.length)
    (hsites : ∀ i : Fin Ω.length, Ω[i] ∈ B.getD i.1 ∅) (i : Fin Ω.length) :
    retainedBag Ω B i.1 = retainedSet Ω B ∩ B.getD i.1 ∅ := by
  have hiB : i.1 < B.length := by omega
  ext v
  simp only [retainedBag, retainedSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_inter,
    Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ((rfl | hvL) | hvR)
    · rw [List.getD_eq_getElem _ _ i.2]
      exact ⟨Or.inl (List.getElem_mem i.2), hsites i⟩
    · unfold leftAdhesion at hvL
      by_cases hi0 : i.1 = 0
      · simp [hi0] at hvL
      · simp only [hi0, ↓reduceIte, Finset.mem_inter] at hvL
        refine ⟨Or.inr ⟨i.1 - 1, by omega, ?_⟩, hvL.2⟩
        rw [Nat.sub_add_cancel (by omega)]
        exact hvL
    · unfold rightAdhesion at hvR
      rw [Finset.mem_inter] at hvR
      have hi1 : i.1 + 1 < B.length := by
        by_contra hge
        rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge)] at hvR
        exact Finset.notMem_empty v hvR.2
      exact ⟨Or.inr ⟨i.1, by omega, hvR⟩, hvR.1⟩
  · rintro ⟨hvD, hvBi⟩
    by_cases hvy : v = Ω.getD i.1 0
    · exact Or.inl (Or.inl hvy)
    · have hvBi' : v ∈ B[(⟨i.1, hiB⟩ : Fin B.length)] := by
        rwa [List.getD_eq_getElem _ _ hiB] at hvBi
      have hother : ∃ j : Fin B.length, v ∈ B[j] ∧ j.1 ≠ i.1 := by
        rcases hvD with hvΩ | ⟨k, hk, hvk⟩
        · rcases List.mem_iff_getElem.mp hvΩ with ⟨j, hj, rfl⟩
          have hne : j ≠ i.1 := by
            intro heq
            apply hvy
            rw [List.getD_eq_getElem _ _ i.2]
            simp only [heq]
          have hvBj := hsites ⟨j, hj⟩
          have hjB : j < B.length := by omega
          rw [List.getD_eq_getElem _ _ hjB] at hvBj
          exact ⟨⟨j, hjB⟩, hvBj, hne⟩
        · rw [List.getD_eq_getElem _ _ (by omega),
            List.getD_eq_getElem _ _ (by omega)] at hvk
          by_cases hki : k = i.1
          · exact ⟨⟨k + 1, by omega⟩, hvk.2, by dsimp; omega⟩
          · exact ⟨⟨k, by omega⟩, hvk.1, hki⟩
      rcases hother with ⟨j, hvBj, hne⟩
      have hadj := mem_adj_adhesion_of_other_bag hB hvBi' hvBj hne
      rcases Finset.mem_union.mp hadj with hL | hR
      · exact Or.inl (Or.inr hL)
      · exact Or.inr hR

/-- Paragraph 2 of Lemma 11.1: `|D_i| ≤ 2d + 1`. -/
theorem retainedBag_card_le {Ω : List ℕ} {B : List (Finset ℕ)} {d : ℕ}
    (hadh : PathAdhesionAtMost B d) (i : ℕ) :
    (retainedBag Ω B i).card ≤ 2 * d + 1 := by
  have hL : (leftAdhesion B i).card ≤ d := by
    unfold leftAdhesion
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ↓reduceIte]
      by_cases hi : i < B.length
      · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
        have h := hadh (i - 1) (by omega)
        have hsub : i - 1 + 1 = i := by omega
        simpa only [hsub] using h
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), Finset.inter_empty]
        simp
  have hR : (rightAdhesion B i).card ≤ d := by
    unfold rightAdhesion
    by_cases hi : i + 1 < B.length
    · rw [List.getD_eq_getElem _ _ (Nat.lt_of_succ_lt hi), List.getD_eq_getElem _ _ hi]
      exact hadh i hi
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi), Finset.inter_empty]
      simp
  unfold retainedBag
  have h1 := Finset.card_union_le ({Ω.getD i 0} ∪ leftAdhesion B i) (rightAdhesion B i)
  have h2 := Finset.card_union_le ({Ω.getD i 0} : Finset ℕ) (leftAdhesion B i)
  simp only [Finset.card_singleton] at h2
  omega

/-- Paragraph 2 of Lemma 11.1: every vertex of `P_i = B_i \ D_i` occurs only at `i`. -/
theorem privateBag_unique_occ {G : Graph} {Ω : List ℕ} {B : List (Finset ℕ)}
    (hB : G.IsPathDecomposition B) {i : Fin B.length} {v : ℕ}
    (hv : v ∈ privateBag Ω B i.1) {j : Fin B.length} (hj : v ∈ B[j]) : j.1 = i.1 := by
  by_contra hne
  rcases Finset.mem_sdiff.mp hv with ⟨hvBi, hvnotD⟩
  rw [List.getD_eq_getElem _ _ i.2] at hvBi
  have hadj := mem_adj_adhesion_of_other_bag hB hvBi hj hne
  apply hvnotD
  unfold retainedBag
  rcases Finset.mem_union.mp hadj with hL | hR
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hL)
  · exact Finset.mem_union_right _ hR

/-- Paragraph 2 of Lemma 11.1: `N_F(P_i) ⊆ D_i`. -/
theorem openNbr_privateBag_subset {G : Graph} {Ω : List ℕ} {B : List (Finset ℕ)}
    (hB : G.IsPathDecomposition B) (i : Fin B.length) :
    G.openNbr (privateBag Ω B i.1) ⊆ retainedBag Ω B i.1 := by
  intro u hu
  rcases Graph.mem_openNbr.mp hu with ⟨_, hu_notP, v, hvP, hadj⟩
  rcases hadj with ⟨_, e, he, hJ⟩
  obtain ⟨j, he1, he2⟩ := hB.2.2.2.2.1 e he
  have hv_and_u : v ∈ B[j] ∧ u ∈ B[j] := by
    rcases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he1, he2⟩
    · exact ⟨he2, he1⟩
  have hji : j.1 = i.1 := privateBag_unique_occ hB hvP hv_and_u.1
  have huBi : u ∈ B.getD i.1 ∅ := by
    rw [List.getD_eq_getElem _ _ i.2]
    have hj_eq : j = i := Fin.ext hji
    exact hj_eq ▸ hv_and_u.2
  by_contra hu_notD
  exact hu_notP (Finset.mem_sdiff.mpr ⟨huBi, hu_notD⟩)

/-! ## Main theorems: `orderedBags_spec` and `lemma_11_1_ordered_bags` -/

/-- Full specification of `orderedBags cut F` for any minimum-cut provider `cut`, proving all
structural conclusions of Lemma 11.1 by induction with the uncrossing lemma and Lemma 8.5. -/
theorem orderedBags_spec
    {cut : Graph → Finset ℕ → Finset ℕ → Finset ℕ → Finset ℕ × Finset ℕ}
    (hcut : IsMinCutProvider cut) {F : Society} {d : ℕ}
    (hF : F.IsValid) (hne : F.sites ≠ []) (hd : F.depth ≤ d) :
    let B := orderedBags cut F
    B.length = F.sites.length ∧
    F.graph.IsPathDecomposition B ∧
    (∀ i : Fin F.sites.length, F.sites[i] ∈ B.getD i.1 ∅) ∧
    PathAdhesionAtMost B d ∧
    (∀ i : Fin F.sites.length,
      retainedBag F.sites B i.1 = retainedSet F.sites B ∩ B.getD i.1 ∅) ∧
    (∀ i : Fin F.sites.length, (retainedBag F.sites B i.1).card ≤ 2 * d + 1) ∧
    (∀ i : Fin F.sites.length, ∀ v ∈ privateBag F.sites B i.1,
      ∀ j : Fin B.length, v ∈ B[j] → j.1 = i.1) ∧
    (∀ i : Fin F.sites.length,
      F.graph.openNbr (privateBag F.sites B i.1) ⊆ retainedBag F.sites B i.1) := by
  have hcuts : ∀ I J : List ℕ, I ≠ [] → J ≠ [] → I ++ J = F.sites →
      F.graph.minCut (∅ ∪ I.toFinset) (J.toFinset ∪ ∅) ≤ d := by
    intro I J hI hJ hIJ
    simp only [Finset.empty_union, Finset.union_empty]
    have hpart : IsIntervalPartition F.sites I.toFinset J.toFinset :=
      isIntervalPartition_of_append hF.2.1 hI hJ hIJ
    have hle_max : F.graph.minCut I.toFinset J.toFinset ≤ F.maxIntervalCut :=
      le_csSup F.bddAbove_intervalCuts ⟨I.toFinset, J.toFinset, hpart, rfl⟩
    rw [← lemma_8_5 hF] at hle_max
    exact le_trans hle_max hd
  have hspec := orderedBagsRec_spec_aux hcut d F.sites.length F.graph (Finset.range F.graph.n)
    F.sites ∅ ∅ rfl (Finset.Subset.refl _)
    (fun e he => ⟨Finset.mem_range.mpr (hF.1 e he).1, Finset.mem_range.mpr (hF.1 e he).2⟩)
    hne (fun y hy => Finset.mem_range.mpr (hF.2.2 y hy))
    (Finset.empty_subset _) (Finset.empty_subset _) hcuts
  dsimp only at hspec
  rcases hspec with ⟨hlen, hPD_on, hsites, _, _, hadh⟩
  have hn_ne0 : F.graph.n ≠ 0 := by
    cases h : F.sites with
    | nil => exact (hne h).elim
    | cons y _ =>
      have hy := hF.2.2 y (by simp [h])
      omega
  have hlen' : (orderedBags cut F).length = F.sites.length := hlen
  have hPD : F.graph.IsPathDecomposition (orderedBags cut F) :=
    Graph.IsPathDecomposition.of_on_range hPD_on (fun h0 => (hn_ne0 h0).elim)
  refine ⟨hlen', hPD, hsites, hadh,
    fun i => retainedBag_eq_inter hPD hlen' hsites i,
    fun i => retainedBag_card_le hadh i.1,
    fun i v hv j hj => privateBag_unique_occ hPD (i := ⟨i.1, by omega⟩) hv hj,
    fun i => openNbr_privateBag_subset hPD ⟨i.1, by omega⟩⟩

/-- **Lemma 11.1 (Ordered bags under a depth bound)** (Section 11):
Given a valid society `F` of depth at most `d` with nonempty boundary order `y_0, …, y_{t-1}`,
there exists a path decomposition `B_0, …, B_{t-1}` of `F.graph` with:
- `y_i ∈ B_i` for every `i`,
- `|B_i ∩ B_{i+1}| ≤ d` for every consecutive pair `i, i + 1`,
- `D_i = D ∩ B_i = {y_i} ∪ (B_{i-1} ∩ B_i) ∪ (B_i ∩ B_{i+1})` with empty end intersections and
  `|D_i| ≤ 2d + 1`,
- every vertex of `P_i = B_i \ D_i` occurs only at `i`, and
- `N_F(P_i) ⊆ D_i`. -/
theorem lemma_11_1_ordered_bags {F : Society} {d : ℕ} (hF : F.IsValid) (hne : F.sites ≠ [])
    (hd : F.depth ≤ d) :
    ∃ B : List (Finset ℕ),
      B.length = F.sites.length ∧
      F.graph.IsPathDecomposition B ∧
      (∀ i : Fin F.sites.length, F.sites[i] ∈ B.getD i.1 ∅) ∧
      PathAdhesionAtMost B d ∧
      (∀ i : Fin F.sites.length,
        retainedBag F.sites B i.1 = retainedSet F.sites B ∩ B.getD i.1 ∅) ∧
      (∀ i : Fin F.sites.length, (retainedBag F.sites B i.1).card ≤ 2 * d + 1) ∧
      (∀ i : Fin F.sites.length, ∀ v ∈ privateBag F.sites B i.1,
        ∀ j : Fin B.length, v ∈ B[j] → j.1 = i.1) ∧
      (∀ i : Fin F.sites.length,
        F.graph.openNbr (privateBag F.sites B i.1) ⊆ retainedBag F.sites B i.1) := by
  obtain ⟨cut, hcut⟩ := exists_isMinCutProvider
  exact ⟨orderedBags cut F, orderedBags_spec hcut hF hne hd⟩

end

end MinorDecomp
