module

public import MinorDecomp.Lean.BodlRecLift
public import MinorDecomp.Lean.Contract
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.1: small facts for the proofs of the driver

Lemmas that cut a clear area into pieces, two tactics for the side goals of the proofs, and a few
facts about the empty graph, independent sets and the code of a tree decomposition.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MinorDecomp.Wram

namespace MinorDecomp

lemma rb_at {a b : ℕ} (h : a = b) (l : List ℕ) : Assn.list a l = Assn.list b l := by rw [h]

lemma rb_rep {a b : ℕ} (W : ℕ) (h : a = b) :
    Assn.list W (List.replicate a 0) = Assn.list W (List.replicate b 0) := by rw [h]

/-- Cut a clear area into two pieces, the first of `a` words. -/
lemma rb_cut2 {W a b : ℕ} (h : a ≤ b) :
    Assn.list W (List.replicate b 0) =
      Assn.list W (List.replicate a 0) * Assn.list (W + a) (List.replicate (b - a) 0) := by
  rw [← rb_split, Nat.add_sub_cancel' h]

/-- Cut a clear area into three pieces at the given places. -/
lemma rb_cut3 {W a1 a2 a3 b2 b3 : ℕ} (h2 : b2 = W + a1) (h3 : b3 = b2 + a2) :
    Assn.list W (List.replicate (a1 + a2 + a3) 0) =
      Assn.list W (List.replicate a1 0) * Assn.list b2 (List.replicate a2 0) *
      Assn.list b3 (List.replicate a3 0) := by
  subst h2 h3
  rw [rb_split W (a1 + a2) a3, rb_split W a1 a2]
  simp only [Nat.add_assoc]

/-- Cut a clear area into six pieces at the given places. -/
lemma rb_cut6 {W a1 a2 a3 a4 a5 a6 b2 b3 b4 b5 b6 : ℕ}
    (h2 : b2 = W + a1) (h3 : b3 = b2 + a2) (h4 : b4 = b3 + a3) (h5 : b5 = b4 + a4)
    (h6 : b6 = b5 + a5) :
    Assn.list W (List.replicate (a1 + a2 + a3 + a4 + a5 + a6) 0) =
      Assn.list W (List.replicate a1 0) * Assn.list b2 (List.replicate a2 0) *
      Assn.list b3 (List.replicate a3 0) * Assn.list b4 (List.replicate a4 0) *
      Assn.list b5 (List.replicate a5 0) * Assn.list b6 (List.replicate a6 0) := by
  subst h2 h3 h4 h5 h6
  rw [rb_split W (a1 + a2 + a3 + a4 + a5) a6, rb_split W (a1 + a2 + a3 + a4) a5,
    rb_split W (a1 + a2 + a3) a4, rb_split W (a1 + a2) a3, rb_split W a1 a2]
  simp only [Nat.add_assoc]

/-- The first three cells of a clear area. -/
lemma rb_split3 (a r : ℕ) :
    Assn.list a (List.replicate (3 + r) 0) =
      (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * Assn.list (a + 3) (List.replicate r 0) := by
  rw [show 3 + r = 1 + (1 + (1 + r)) by wr_omega, List.replicate_add, Assn.list_append,
    List.replicate_add, Assn.list_append, List.replicate_add, Assn.list_append]
  simp [mul_assoc, Nat.add_assoc]

/-- The code `[1, 0, 0]` of the tree decomposition with one empty bag, followed by `l`. -/
lemma rb_out3 (a : ℕ) (l : List ℕ) :
    (a ↦ 1) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * Assn.list (a + 3) l =
      Assn.list a (emptyTreeDecomp.encode ++ l) := by
  rw [show emptyTreeDecomp.encode = [1, 0, 0] from rfl]
  simp [Assn.list_cons, mul_assoc, Nat.add_assoc]

/-- Turn the clear area at `a` of `n` words, wherever it is in the list of atoms, into a tank. -/
macro "rb_tank " a:term:max n:term:max : tactic => `(tactic| first
  | refine SE.tl_tank_at 0 $a $n rfl ?_ | refine SE.tl_tank_at 1 $a $n rfl ?_
  | refine SE.tl_tank_at 2 $a $n rfl ?_ | refine SE.tl_tank_at 3 $a $n rfl ?_
  | refine SE.tl_tank_at 4 $a $n rfl ?_ | refine SE.tl_tank_at 5 $a $n rfl ?_
  | refine SE.tl_tank_at 6 $a $n rfl ?_ | refine SE.tl_tank_at 7 $a $n rfl ?_
  | refine SE.tl_tank_at 8 $a $n rfl ?_ | refine SE.tl_tank_at 9 $a $n rfl ?_
  | refine SE.tl_tank_at 10 $a $n rfl ?_ | refine SE.tl_tank_at 11 $a $n rfl ?_
  | refine SE.tl_tank_at 12 $a $n rfl ?_ | refine SE.tl_tank_at 13 $a $n rfl ?_
  | refine SE.tl_tank_at 14 $a $n rfl ?_ | refine SE.tl_tank_at 15 $a $n rfl ?_)

/-- Run `t` on each goal that is not a program goal. -/
macro "rb_side " t:tacticSeq : tactic =>
  `(tactic| all_goals first | (show SE _ _ _ _ _ _ _ _; skip) | (try $t))

lemma length_flatMap_encList_ge (ls : List (List ℕ)) :
    ls.length ≤ (ls.flatMap encList).length := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [List.flatMap_cons, encList]; wr_omega

/-- The number of blocks of a tree decomposition is at most the length of its code. -/
lemma TreeDecomp.k_le_encode (D : TreeDecomp) : D.k ≤ D.encode.length := by
  have h1 := length_flatMap_encList_ge D.bags
  have h2 := length_encLists D.bags
  have h4 : D.encode.length = (encLists D.bags).length + (encPairs D.treeEdges).length := by
    simp [TreeDecomp.encode]
  unfold TreeDecomp.k
  wr_omega

/-- A part of an independent set is independent. -/
lemma isIndepSet_sub {G : Graph} {I J : List ℕ} (h : G.IsIndepSet I.toFinset)
    (hJ : ∀ v ∈ J, v ∈ I) : G.IsIndepSet J.toFinset := by
  have hs : J.toFinset ⊆ I.toFinset := fun v hv =>
    List.mem_toFinset.mpr (hJ v (List.mem_toFinset.mp hv))
  exact ⟨hs.trans h.1, fun u hu v hv => h.2 u (hs hu) v (hs hv)⟩

/-- The vertices of an independent set are vertices of the graph. -/
lemma lt_of_indep {G : Graph} {I : List ℕ} (h : G.IsIndepSet I.toFinset) :
    ∀ v ∈ I, v < G.n := fun v hv => by
  simpa using h.1 (List.mem_toFinset.mpr hv)

/-- A valid graph with no vertices is the empty graph. -/
lemma eq_emptyGraph {G : Graph} (hG : G.IsValid) (hn : G.n = 0) : G = emptyGraph := by
  obtain ⟨n, E⟩ := G
  simp only at hn
  subst hn
  have : E = [] := by
    rcases E with _ | ⟨e, E⟩
    · rfl
    · have := (hG e (by simp)).1; simp at this
  subst this
  rfl

end MinorDecomp
