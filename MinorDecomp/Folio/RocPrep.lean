module

public import MinorDecomp.TreeDecomp.BagOwnershipAlgo
public import MinorDecomp.Folio.RowsOrCliqueApex
public import MinorDecomp.Folio.RowsOrCliqueDefs
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Rows-or-clique preprocessing: clique addition, lean-TD unpacking, rooting, postorder, and
ownership

This file implements and verifies the deterministic linear-time Word-RAM preprocessing routines
for **the rows-or-clique step of Lemma 14.1** (Section 14)
of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time*
(version of November 27, 2026):

1. **Clique addition (`rocAddClique`):** constructs `addCliqueList G X` (adding all upper-triangle
   pairs `(X[i], X[j])`, `i < j`, to `G`) in `O(G.m + |X|^2 + 1)` time, and proves
   `isLean_addCliqueGraph_of_addCliqueList`.
2. **Tree-decomposition unpack & bag deduplication (`rocUnpackDedupTD`):** parses `D.encode` into
   CSR bags `Assn.adj bo bv k (bagFun D')` for `D' = dedupTD D` (preserving `IsLean` while making
   every bag list duplicate-free) and tree-edge array `edgeCells D'.treeEdges`, in
   `O(G.n + D.encode.length + 1)` time.
3. **Root bag location (`rocFindRootBag`):** finds a bag `r₀ < D'.k` containing `X` in
   `O(G.n + D'.k + totalBagSize D' + 1)` time.
4. **Postorder, children CSR, separators, and owned edges:**
   - `rocBuildPostorder`: stable counting sort by `k - 1 - dist[t]` via `countSortRec`, yielding a
     permutation `postOrd` of `0..k-1` in which every non-root child precedes its parent and `r₀`
     is last.
   - `rocBuildChildren`: children CSR `adjOf (childrenPairs par r₀ k)` via `adjBuild`.
   - `rocBuildSeps`: separator CSR `sepFun` (`X` at `r₀`, parent adhesion `{v ∈ B_u | high[v] ≠ u}`
     at `u ≠ r₀`).
   - `rocBuildOwnedEdges`: owned original-edge CSR `adjOf (ownedEdgePairs G dist high)` via
     `adjBuild`, assigning each edge `j < G.m` to the deeper of its endpoints' highest bags.
5. **Module (`rocPrepMod`):** deterministic linkable `Module String` bundling all preprocessing
   procedures.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Section 1: Pure clique addition (`addCliqueList`) -/

/-- Upper-triangle clique edges from `X[i]` to `X[i + 1], …, X[X.length - 1]`. -/
def rocCliquePairsFrom (X : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  (List.range (X.length - (i + 1))).map fun d => (X.getD i 0, X.getD (i + 1 + d) 0)

/-- All upper-triangle clique edges `(X[i], X[j])` with `0 ≤ i < j < X.length`. -/
def rocCliquePairs (X : List ℕ) : List (ℕ × ℕ) :=
  (List.range X.length).flatMap (rocCliquePairsFrom X)

/-- Graph obtained by appending all upper-triangle clique edges on `X` to `G`. -/
def addCliqueList (G : Graph) (X : List ℕ) : Graph where
  n := G.n
  edges := G.edges ++ rocCliquePairs X

lemma length_rocCliquePairsFrom (X : List ℕ) (i : ℕ) :
    (rocCliquePairsFrom X i).length = X.length - (i + 1) := by
  simp [rocCliquePairsFrom]

lemma length_rocCliquePairs_le (X : List ℕ) :
    (rocCliquePairs X).length ≤ X.length * X.length := by
  unfold rocCliquePairs
  rw [List.length_flatMap]
  have hle : ∀ i ∈ List.range X.length, (rocCliquePairsFrom X i).length ≤ X.length := fun i _ => by
    rw [length_rocCliquePairsFrom]; wr_omega
  calc ((List.range X.length).map fun i => (rocCliquePairsFrom X i).length).sum
      ≤ ((List.range X.length).map fun _ => X.length).sum := List.sum_le_sum fun i hi => hle i hi
    _ = X.length * X.length := by simp

lemma mem_rocCliquePairs_iff {X : List ℕ} {e : ℕ × ℕ} :
    e ∈ rocCliquePairs X ↔
      ∃ i j, i < j ∧ j < X.length ∧ e = (X.getD i 0, X.getD j 0) := by
  simp only [rocCliquePairs, rocCliquePairsFrom, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, d, hd, rfl⟩
    exact ⟨i, i + 1 + d, by wr_omega, by wr_omega, rfl⟩
  · rintro ⟨i, j, hij, hj, rfl⟩
    exact ⟨i, by wr_omega, j - (i + 1), by wr_omega, by rw [show i + 1 + (j - (i + 1)) = j by wr_omega]⟩

theorem addCliqueList_isValid {G : Graph} {X : List ℕ}
    (hG : G.IsValid) (hX : ∀ v ∈ X, v < G.n) : (addCliqueList G X).IsValid := by
  intro e he
  simp only [addCliqueList, List.mem_append] at he
  rcases he with h | h
  · exact hG e h
  · obtain ⟨i, j, hij, hj, rfl⟩ := mem_rocCliquePairs_iff.mp h
    have hi : i < X.length := by wr_omega
    rw [List.getD_eq_getElem X 0 hi, List.getD_eq_getElem X 0 hj]
    exact ⟨hX _ (List.getElem_mem hi), hX _ (List.getElem_mem hj)⟩

theorem addCliqueList_adj_eq {G : Graph} {X : List ℕ} (hX : ∀ v ∈ X, v < G.n) :
    (addCliqueList G X).adj = (addCliqueGraph G X.toFinset).adj := by
  ext u v
  rw [addCliqueGraph_adj_iff]
  constructor
  · rintro ⟨hne, e, he, hj⟩
    simp only [addCliqueList, List.mem_append] at he
    rcases he with h | h
    · exact Or.inl ⟨hne, e, h, hj⟩
    · right
      obtain ⟨i, j, hij, hjlt, rfl⟩ := mem_rocCliquePairs_iff.mp h
      have hilt : i < X.length := by wr_omega
      have hmi : X.getD i 0 ∈ X := by rw [List.getD_eq_getElem X 0 hilt]; exact List.getElem_mem hilt
      have hmj : X.getD j 0 ∈ X := by rw [List.getD_eq_getElem X 0 hjlt]; exact List.getElem_mem hjlt
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne, List.mem_toFinset.mpr hmi, List.mem_toFinset.mpr hmj, hX _ hmi, hX _ hmj⟩
      · exact ⟨hne, List.mem_toFinset.mpr hmj, List.mem_toFinset.mpr hmi, hX _ hmj, hX _ hmi⟩
  · rintro (⟨hne, e, he, hj⟩ | ⟨hne, huX, hvX, _, _⟩)
    · exact ⟨hne, e, List.mem_append_left _ he, hj⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp huX)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvX)
      have hij_ne : i ≠ j := fun h => hne (by subst h; rfl)
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · refine ⟨hne, (X[i], X[j]), List.mem_append_right _ ?_, Or.inl ⟨rfl, rfl⟩⟩
        rw [mem_rocCliquePairs_iff]
        exact ⟨i, j, hlt, hj, by rw [List.getD_eq_getElem X 0 hi, List.getD_eq_getElem X 0 hj]⟩
      · refine ⟨hne, (X[j], X[i]), List.mem_append_right _ ?_, Or.inr ⟨rfl, rfl⟩⟩
        rw [mem_rocCliquePairs_iff]
        exact ⟨j, i, hgt, hi, by rw [List.getD_eq_getElem X 0 hj, List.getD_eq_getElem X 0 hi]⟩

theorem isLean_addCliqueGraph_of_addCliqueList {G : Graph} {X : List ℕ} {D : TreeDecomp} {m : ℕ}
    (hX : ∀ v ∈ X, v < G.n) (hL : D.IsLean (addCliqueList G X) m) :
    D.IsLean (addCliqueGraph G X.toFinset) m := by
  have hadj : (addCliqueList G X).adj = (addCliqueGraph G X.toFinset).adj := addCliqueList_adj_eq hX
  have hTD : D.IsTreeDecomposition (addCliqueGraph G X.toFinset) := by
    refine ⟨hL.1.1, hL.1.2.1, hL.1.2.2.1, hL.1.2.2.2.1, hL.1.2.2.2.2.1, hL.1.2.2.2.2.2.1, ?_,
      hL.1.2.2.2.2.2.2.2⟩
    intro e he
    simp only [addCliqueGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      Finset.mem_toList, Finset.mem_filter, decide_eq_true_eq] at he
    rcases he with hG | ⟨u, ⟨huX, _⟩, v, ⟨⟨hvX, _⟩, hne⟩, rfl⟩
    · exact hL.1.2.2.2.2.2.2.1 e (List.mem_append_left _ hG)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp huX)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hvX)
      have hij_ne : i ≠ j := fun h => hne (by subst h; rfl)
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · have hmem : (X[i], X[j]) ∈ (addCliqueList G X).edges := by
          refine List.mem_append_right _ (mem_rocCliquePairs_iff.mpr ⟨i, j, hlt, hj, ?_⟩)
          rw [List.getD_eq_getElem X 0 hi, List.getD_eq_getElem X 0 hj]
        exact hL.1.2.2.2.2.2.2.1 _ hmem
      · have hmem : (X[j], X[i]) ∈ (addCliqueList G X).edges := by
          refine List.mem_append_right _ (mem_rocCliquePairs_iff.mpr ⟨j, i, hgt, hi, ?_⟩)
          rw [List.getD_eq_getElem X 0 hj, List.getD_eq_getElem X 0 hi]
        obtain ⟨t, ht1, ht2⟩ := hL.1.2.2.2.2.2.2.1 _ hmem
        exact ⟨t, ht2, ht1⟩
  refine ⟨hTD, hL.2.1, ?_⟩
  intro t₁ t₂ X₁ X₂ hX₁ hX₂ S hsep hlt
  have hsep' : (addCliqueList G X).IsSeparator X₁ X₂ S := by
    refine ⟨hsep.1, fun u hu v hv p hp => ?_⟩
    let hom : (addCliqueList G X).adj →g (addCliqueGraph G X.toFinset).adj :=
      ⟨id, fun h => hadj ▸ h⟩
    have hpinj : Function.Injective hom := Function.injective_id
    obtain ⟨w, hw, hwS⟩ := hsep.2 u hu v hv (p.map hom) (hp.map hpinj)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    rcases hw with ⟨w', hw', rfl⟩
    exact ⟨w', hw', hwS⟩
  exact hL.2.2 t₁ t₂ X₁ X₂ hX₁ hX₂ S hsep' hlt

theorem isTreeDecomp_of_addCliqueList {G : Graph} {X : List ℕ} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition (addCliqueList G X)) : D.IsTreeDecomposition G :=
  ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
    fun e he => hD.2.2.2.2.2.2.1 e (List.mem_append_left _ he), hD.2.2.2.2.2.2.2⟩

/-! ### Word-RAM clique addition (`rocEmitCliqueFrom`, `rocAddClique`) -/

private lemma list_set_two {xs ys : List ℕ} {a b : ℕ} (hlen : ys.length ≥ 2) :
    ((xs ++ ys).set xs.length a).set (xs.length + 1) b = (xs ++ [a, b]) ++ ys.drop 2 := by
  rcases ys with _ | ⟨y0, _ | ⟨y1, yr⟩⟩
  · simp at hlen
  · simp at hlen
  · simp [List.set_append_right]

private lemma graph_encode_eq (G : Graph) :
    G.encode = G.n :: G.m :: edgeCells G.edges := by
  simp only [Graph.encode, encPairs, Graph.m, edgeCells]

private lemma edgeCells_append (E₁ E₂ : List (ℕ × ℕ)) :
    edgeCells (E₁ ++ E₂) = edgeCells E₁ ++ edgeCells E₂ := by
  simp [edgeCells, List.flatMap_append]

private lemma rocCliquePairsFrom_take_succ {X : List ℕ} {i d : ℕ} (hd : d < X.length - (i + 1)) :
    edgeCells ((rocCliquePairsFrom X i).take (d + 1)) =
      edgeCells ((rocCliquePairsFrom X i).take d) ++ [X.getD i 0, X.getD (i + 1 + d) 0] := by
  have hlen : d < (rocCliquePairsFrom X i).length := by rw [length_rocCliquePairsFrom]; exact hd
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, edgeCells_append]
  simp only [rocCliquePairsFrom, List.getElem_map, List.getElem_range, edgeCells, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

private lemma range_prefix {a b : ℕ} (h : a ≤ b) : List.range a <+: List.range b :=
  ⟨(List.range (b - a)).map (a + ·), by rw [← List.range_add, Nat.add_sub_cancel' h]⟩

private lemma rocCliquePairs_take_succ {X : List ℕ} {i : ℕ} :
    edgeCells (((List.range (i + 1)).flatMap (rocCliquePairsFrom X))) =
      edgeCells ((List.range i).flatMap (rocCliquePairsFrom X)) ++ edgeCells (rocCliquePairsFrom X i) := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, edgeCells_append]

/-- Emit `(X[i], X[i + 1 + d])` for `d = 0 .. a - i - 2` at `dst + 2 * d`. -/
wram_def rocEmitCliqueFrom (xPtr, a, i, dst) {
  cnt := a - (i + 1)
  u := mem[xPtr + i]
  for d in 0 .. cnt {
    v := mem[xPtr + i + 1 + d]
    mem[dst + d + d] := u
    mem[dst + d + d + 1] := v
  }
  return cnt
}

def rocEmitCliqueFromSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ) where
  pre := fun (X, i, ys) args => ⨆ (xPtr : ℕ) (dst : ℕ),
    ⌜args = [xPtr, X.length, i, dst] ∧ i < X.length ∧
      ys.length = 2 * (X.length - (i + 1)) ∧
      xPtr + X.length < 2 ^ w ∧ dst + ys.length < 2 ^ w ∧ 2 < 2 ^ w⌝ *
    Assn.list xPtr X * Assn.list dst ys
  post := fun (X, i, _) args v => ⨆ (xPtr : ℕ) (dst : ℕ),
    ⌜args = [xPtr, X.length, i, dst] ∧ v = X.length - (i + 1)⌝ *
    Assn.list xPtr X * Assn.list dst (edgeCells (rocCliquePairsFrom X i))

theorem rocEmitCliqueFrom_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocEmitCliqueFrom) :
    Meets w p f ((rocEmitCliqueFromSpec w).withCost fun x _ => 60 * x.1.length + 35) := by
  sep_enter ⟨X, i, ys⟩ with hi hys hxW hdW hw2
  have hu_get : X[i]'hi = X.getD i 0 := (List.getD_eq_getElem X 0 hi).symm
  sep_run
  subst cnt
  sep_for (fun d (vv : ℕ) =>
    ⟨[xPtr, X.length, i, dst, X.length - (i + 1), X[i]'hi, d, vv], d ≤ X.length - (i + 1),
     45 * (X.length - (i + 1) - d) + 5,
     [Assn.list xPtr X,
      Assn.list dst (edgeCells ((rocCliquePairsFrom X i).take d) ++ ys.drop (2 * d))]⟩) with vv
  · have hlen_pref : (edgeCells ((rocCliquePairsFrom X i).take d)).length = 2 * d := by
      rw [length_edgeCells, List.length_take, length_rocCliquePairsFrom, Nat.min_eq_left (by wr_omega)]; wr_omega
    have hdrop : (ys.drop (2 * d)).length ≥ 2 := by simp [hys]; wr_omega
    have hv_lt : i + 1 + d < X.length := by wr_omega
    have hv_get : X[i + 1 + d]'hv_lt = X.getD (i + 1 + d) 0 := (List.getD_eq_getElem X 0 hv_lt).symm
    have hdd : d + d = 2 * d := by wr_omega
    have hid : i + d + 1 = i + 1 + d := by wr_omega
    sep_words
    sep_run
    rw [rocCliquePairsFrom_take_succ hhi, ← hu_get, ← hv_get, hv]
    have h2 : 2 * (d + 1) = 2 * d + 2 := by wr_omega
    rw [h2, ← List.drop_drop]
    have hset := list_set_two (xs := edgeCells ((rocCliquePairsFrom X i).take d))
      (ys := ys.drop (2 * d)) (a := X[i]'hi) (b := X[i + 1 + d]'hv_lt) hdrop
    simpa only [hlen_pref, hdd, hid, List.drop_drop, Nat.add_comm 2 (2 * d)] using hset
  · have htake : (rocCliquePairsFrom X i).take (X.length - (i + 1)) = rocCliquePairsFrom X i := by
      rw [List.take_of_length_le]; rw [length_rocCliquePairsFrom]
    have hdrop0 : ys.drop (2 * (X.length - (i + 1))) = [] := by
      rw [List.drop_eq_nil_iff]; wr_omega
    rw [htake, hdrop0, List.append_nil]
    sep_run

/-- Build `(addCliqueList G X).encode` at `dst` from `G.encode` at `gPtr` and `X` at `xPtr`. -/
wram_def rocAddClique (copyP emitP : ℕ) (gPtr, xPtr, a, dst) {
  n := mem[gPtr]
  m := mem[gPtr + 1]
  mem[dst] := n
  x := copyP(gPtr + 2, 0, dst + 2, 0, m + m)
  pos := 0
  for i in 0 .. a {
    c := emitP(xPtr, a, i, dst + 2 + m + m + pos + pos)
    pos := pos + c
  }
  mem[dst + 1] := m + pos
  return m + pos
}

def rocAddCliqueSpec (w : ℕ) : Spec (Graph × List ℕ × List ℕ) where
  pre := fun (G, X, ys) args => ⨆ (gPtr : ℕ) (xPtr : ℕ) (dst : ℕ),
    ⌜args = [gPtr, xPtr, X.length, dst] ∧
      ys.length = (addCliqueList G X).encode.length ∧
      gPtr + G.encode.length < 2 ^ w ∧
      xPtr + X.length < 2 ^ w ∧
      dst + ys.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list gPtr G.encode * Assn.list xPtr X * Assn.list dst ys
  post := fun (G, X, _) args v => ⨆ (gPtr : ℕ) (xPtr : ℕ) (dst : ℕ),
    ⌜args = [gPtr, xPtr, X.length, dst] ∧ v = (addCliqueList G X).m⌝ *
    Assn.list gPtr G.encode * Assn.list xPtr X * Assn.list dst (addCliqueList G X).encode

def rocAddCliqueCost (m a : ℕ) : ℕ :=
  70 * m + 75 * a * a + 110 * a + 150

theorem rocAddClique_meets {w : ℕ} {p : Program} {f copyP emitP : ℕ}
    (hp : p.procs[f]? = some (rocAddClique copyP emitP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hemit : Meets w p emitP ((rocEmitCliqueFromSpec w).withCost fun x _ => 60 * x.1.length + 35)) :
    Meets w p f ((rocAddCliqueSpec w).withCost fun x _ => rocAddCliqueCost x.1.m x.2.1.length) := by
  sep_enter ⟨G, X, ys⟩ with hys hgW hxW hdW hw4
  have hg_enc : G.encode = G.n :: G.m :: edgeCells G.edges := graph_encode_eq G
  have hadd_enc : (addCliqueList G X).encode =
      G.n :: (G.m + (rocCliquePairs X).length) :: (edgeCells G.edges ++ edgeCells (rocCliquePairs X)) := by
    rw [graph_encode_eq]; simp [addCliqueList, Graph.m, edgeCells_append]
  have hys_len : ys.length = 2 + 2 * G.m + 2 * (rocCliquePairs X).length := by
    rw [hys, hadd_enc]; simp [length_edgeCells, Graph.m]; wr_omega
  rcases ys with _ | ⟨y0, _ | ⟨y1, yrest⟩⟩
  · simp at hys_len; wr_omega
  · simp at hys_len; wr_omega
  · have hg_enc_len : G.encode.length = 2 + 2 * G.m := by
      rw [hg_enc]; simp [length_edgeCells]; unfold Graph.m; wr_omega
    have hyrest_len : yrest.length = 2 * G.m + 2 * (rocCliquePairs X).length := by simp at hys_len; wr_omega
    have hsplit_g : Assn.list gPtr G.encode =
        (gPtr ↦ G.n) * (gPtr + 1 ↦ G.m) * Assn.list (gPtr + 2) (edgeCells G.edges) := by
      rw [hg_enc]; simp only [Assn.list_cons, mul_assoc]
    have hsplit_y : Assn.list dst (y0 :: y1 :: yrest) =
        (dst ↦ y0) * (dst + 1 ↦ y1) * Assn.list (dst + 2) (yrest.take (2 * G.m)) *
        Assn.list (dst + 2 + 2 * G.m) (yrest.drop (2 * G.m)) := by
      have happ := List.take_append_drop (2 * G.m) yrest
      have htlen : (yrest.take (2 * G.m)).length = 2 * G.m := by rw [List.length_take]; wr_omega
      conv_lhs => rw [← happ]
      simp only [Assn.list_cons, Assn.list_append, htlen, mul_assoc]
    sep_apply hsplit_g
    sep_apply hsplit_y
    sep_step -- n := mem[gPtr]
    sep_step -- m := mem[gPtr + 1]
    sep_step -- mem[dst] := G.n
    have hed_len : (edgeCells G.edges).length = 2 * G.m := by
      rw [length_edgeCells]; unfold Graph.m; wr_omega
    have htk_len : (yrest.take (2 * G.m)).length = 2 * G.m := by rw [List.length_take]; wr_omega
    have hdrop_len : (yrest.drop (2 * G.m)).length = 2 * (rocCliquePairs X).length := by
      rw [List.length_drop]; wr_omega
    sep_step from (edgeCells G.edges, yrest.take (2 * G.m), 0, 0, 2 * G.m)
    · have hcopied : (yrest.take (2 * G.m)).take 0 ++ (((edgeCells G.edges).drop 0).take (2 * G.m) ++
          (yrest.take (2 * G.m)).drop (0 + 2 * G.m)) = edgeCells G.edges := by
        simp [List.take_of_length_le (by wr_omega : (edgeCells G.edges).length ≤ 2 * G.m),
          List.drop_eq_nil_iff.mpr (by wr_omega : (yrest.take (2 * G.m)).length ≤ 2 * G.m)]
      sep_apply (congrArg (Assn.list (dst + 2)) hcopied)
      sep_step -- pos := 0
      have hinit_split : Assn.list (dst + 2 + 2 * G.m) (yrest.drop (2 * G.m)) =
          Assn.list (dst + 2 + 2 * G.m) (edgeCells ((List.range 0).flatMap (rocCliquePairsFrom X))) *
          Assn.list (dst + 2 + 2 * G.m + 2 * ((List.range 0).flatMap (rocCliquePairsFrom X)).length)
            ((yrest.drop (2 * G.m)).drop (2 * ((List.range 0).flatMap (rocCliquePairsFrom X)).length)) := by
        simp [edgeCells]
      sep_apply hinit_split
      sep_for (fun i (st : ℕ × ℕ) =>
        let pref := (List.range i).flatMap (rocCliquePairsFrom X)
        let rem := (yrest.drop (2 * G.m)).drop (2 * pref.length)
        ⟨[gPtr, xPtr, X.length, dst, G.n, G.m, st.1, pref.length, i, st.2], i ≤ X.length,
         (X.length - i) * (60 * X.length + 60) + 25,
         [gPtr ↦ G.n, gPtr + 1 ↦ G.m, Assn.list (gPtr + 2) (edgeCells G.edges),
          Assn.list xPtr X, dst ↦ G.n, dst + 1 ↦ y1,
          Assn.list (dst + 2) (edgeCells G.edges),
          Assn.list (dst + 2 + 2 * G.m) (edgeCells pref),
          Assn.list (dst + 2 + 2 * G.m + 2 * pref.length) rem]⟩)
        with ⟨xv, cv⟩
      · wr_set pref := (List.range i).flatMap (rocCliquePairsFrom X)
        wr_set rem := (yrest.drop (2 * G.m)).drop (2 * pref.length)
        have hpref_sub : pref.length + (rocCliquePairsFrom X i).length ≤ (rocCliquePairs X).length := by
          have h1 : (List.range (i + 1)).flatMap (rocCliquePairsFrom X) <+: rocCliquePairs X := by
            unfold rocCliquePairs
            rcases range_prefix (show i + 1 ≤ X.length by wr_omega) with ⟨t, ht⟩
            exact ⟨t.flatMap (rocCliquePairsFrom X), by rw [← List.flatMap_append, ht]⟩
          have h2 := h1.length_le
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append] at h2
          exact h2
        rw [length_rocCliquePairsFrom] at hpref_sub
        have hrem_len : rem.length = 2 * ((rocCliquePairs X).length - pref.length) := by
          simp only [rem, List.length_drop, hdrop_len]; wr_omega
        have hseg_len : (rem.take (2 * (X.length - (i + 1)))).length = 2 * (X.length - (i + 1)) := by
          rw [List.length_take, hrem_len]; wr_omega
        have hrem_split : Assn.list (dst + 2 + 2 * G.m + 2 * pref.length) rem =
            Assn.list (dst + 2 + 2 * G.m + 2 * pref.length) (rem.take (2 * (X.length - (i + 1)))) *
            Assn.list (dst + 2 + 2 * G.m + 2 * pref.length + 2 * (X.length - (i + 1)))
              (rem.drop (2 * (X.length - (i + 1)))) := by
          conv_lhs => rw [← List.take_append_drop (2 * (X.length - (i + 1))) rem]
          rw [Assn.list_append, hseg_len]
        sep_apply hrem_split
        have haddr_eq : dst + 2 + G.m + G.m + pref.length + pref.length =
            dst + 2 + 2 * G.m + 2 * pref.length := by wr_omega
        sep_step from (X, i, rem.take (2 * (X.length - (i + 1))))
        · subst c
          have hpref_succ : ((List.range (i + 1)).flatMap (rocCliquePairsFrom X)).length =
              pref.length + (X.length - (i + 1)) := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
              length_rocCliquePairsFrom]
          have hmerge : Assn.list (dst + 2 + 2 * G.m) (edgeCells pref) *
              Assn.list (dst + 2 + 2 * G.m + 2 * pref.length) (edgeCells (rocCliquePairsFrom X i)) =
              Assn.list (dst + 2 + 2 * G.m) (edgeCells ((List.range (i + 1)).flatMap (rocCliquePairsFrom X))) := by
            rw [rocCliquePairs_take_succ, Assn.list_append, length_edgeCells,
              show pref.length + pref.length = 2 * pref.length by wr_omega]
          have hrem_eq : Assn.list (dst + 2 + 2 * G.m + 2 * pref.length + 2 * (X.length - (i + 1)))
              (rem.drop (2 * (X.length - (i + 1)))) =
              Assn.list (dst + 2 + 2 * G.m + 2 * ((List.range (i + 1)).flatMap (rocCliquePairsFrom X)).length)
                ((yrest.drop (2 * G.m)).drop (2 * ((List.range (i + 1)).flatMap (rocCliquePairsFrom X)).length)) := by
            simp only [rem, List.drop_drop, hpref_succ]
            congr 1; wr_omega; congr 1; wr_omega
          sep_apply hmerge
          sep_apply hrem_eq
          sep_step -- pos := pos + c
      · have hmp_lt : G.m + ((List.range X.length).flatMap (rocCliquePairsFrom X)).length < 2 ^ w := by
          change G.m + (rocCliquePairs X).length < 2 ^ w; wr_omega
        sep_step -- mem[dst + 1] := m + pos
        have hrem_nil : (yrest.drop (2 * G.m)).drop (2 * (rocCliquePairs X).length) = [] := by
          rw [List.drop_eq_nil_iff, hdrop_len]
        have hjoin_g : (gPtr ↦ G.n) * (gPtr + 1 ↦ G.m) * Assn.list (gPtr + 2) (edgeCells G.edges) =
            Assn.list gPtr G.encode := hsplit_g.symm
        have hjoin_dst : (dst ↦ G.n) *
            (dst + 1 ↦ G.m + ((List.range X.length).flatMap (rocCliquePairsFrom X)).length) *
            Assn.list (dst + 2) (edgeCells G.edges) *
            Assn.list (dst + 2 + 2 * G.m) (edgeCells ((List.range X.length).flatMap (rocCliquePairsFrom X))) *
            Assn.list (dst + 2 + 2 * G.m + 2 * ((List.range X.length).flatMap (rocCliquePairsFrom X)).length)
              ((yrest.drop (2 * G.m)).drop (2 * ((List.range X.length).flatMap (rocCliquePairsFrom X)).length)) =
            Assn.list dst (addCliqueList G X).encode := by
          change (dst ↦ G.n) * (dst + 1 ↦ G.m + (rocCliquePairs X).length) *
              Assn.list (dst + 2) (edgeCells G.edges) *
              Assn.list (dst + 2 + 2 * G.m) (edgeCells (rocCliquePairs X)) *
              Assn.list (dst + 2 + 2 * G.m + 2 * (rocCliquePairs X).length)
                ((yrest.drop (2 * G.m)).drop (2 * (rocCliquePairs X).length)) =
              Assn.list dst (addCliqueList G X).encode
          rw [hrem_nil, Assn.list_nil, mul_one, hadd_enc]
          simp only [Assn.list_cons, Assn.list_append, hed_len, mul_assoc]
        sep_apply hjoin_g
        sep_apply hjoin_dst
        sep_step -- return m + pos
        · change G.m + (rocCliquePairs X).length = (addCliqueList G X).m
          simp [addCliqueList, Graph.m]
      · unfold rocAddCliqueCost; simp only [Nat.sub_zero]; push_cast
        wr_nlinarith [Nat.cast_nonneg (α := ℤ) G.m, Nat.cast_nonneg (α := ℤ) X.length,
          mul_nonneg (Nat.cast_nonneg (α := ℤ) X.length) (Nat.cast_nonneg (α := ℤ) X.length)]

/-! ## Section 2: Pure bag deduplication (`rocDedupFirst`, `dedupTD`) -/

/-- Deduplicate `l` keeping the first occurrence of each element not already in `seen`. -/
def rocDedupFirstAux (seen : List ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: vs => if v ∈ seen then rocDedupFirstAux seen vs else v :: rocDedupFirstAux (v :: seen) vs

/-- Deduplicate `l` keeping the first occurrence of each element. -/
def rocDedupFirst (l : List ℕ) : List ℕ := rocDedupFirstAux [] l

/-- Deduplicate every bag list of `D`, preserving all bag sets and tree edges. -/
def dedupTD (D : TreeDecomp) : TreeDecomp where
  bags := D.bags.map rocDedupFirst
  treeEdges := D.treeEdges

lemma mem_rocDedupFirstAux {seen l : List ℕ} {x : ℕ} :
    x ∈ rocDedupFirstAux seen l ↔ x ∈ l ∧ x ∉ seen := by
  induction l generalizing seen with
  | nil => simp [rocDedupFirstAux]
  | cons v vs ih =>
    unfold rocDedupFirstAux
    split_ifs with hv
    · rw [ih]; constructor
      · rintro ⟨hx, hns⟩; exact ⟨List.mem_cons_of_mem _ hx, hns⟩
      · rintro ⟨hx, hns⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hv hns
        · exact ⟨hx', hns⟩
    · simp only [List.mem_cons, ih, not_or]
      constructor
      · rintro (rfl | ⟨hx, hne, hns⟩)
        · exact ⟨Or.inl rfl, hv⟩
        · exact ⟨Or.inr hx, hns⟩
      · rintro ⟨rfl | hx, hns⟩
        · exact Or.inl rfl
        · by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨hx, hxv, hns⟩

lemma rocDedupFirstAux_nodup (seen l : List ℕ) : (rocDedupFirstAux seen l).Nodup := by
  induction l generalizing seen with
  | nil => simp [rocDedupFirstAux]
  | cons v vs ih =>
    unfold rocDedupFirstAux
    split_ifs with hv
    · exact ih seen
    · rw [List.nodup_cons]
      refine ⟨fun hmem => (mem_rocDedupFirstAux.mp hmem).2 (List.mem_cons_self ..), ih (v :: seen)⟩

lemma rocDedupFirstAux_length_le (seen l : List ℕ) : (rocDedupFirstAux seen l).length ≤ l.length := by
  induction l generalizing seen with
  | nil => simp [rocDedupFirstAux]
  | cons v vs ih =>
    unfold rocDedupFirstAux
    split_ifs
    · have := ih seen; simp; wr_omega
    · have := ih (v :: seen); simp; wr_omega

lemma rocDedupFirstAux_append (seen l₁ l₂ : List ℕ) :
    rocDedupFirstAux seen (l₁ ++ l₂) =
      rocDedupFirstAux seen l₁ ++ rocDedupFirstAux (l₁.reverse ++ seen) l₂ := by
  induction l₁ generalizing seen with
  | nil => simp [rocDedupFirstAux]
  | cons v vs ih =>
    simp only [List.cons_append, rocDedupFirstAux]
    split_ifs with hv
    · rw [ih]
      congr 1
      have hiff : ∀ x, x ∈ (vs.reverse ++ seen) ↔ x ∈ ((v :: vs).reverse ++ seen) := fun x => by
        simp only [List.reverse_cons, List.mem_append, List.mem_singleton]
        constructor
        · rintro (h | h); exact Or.inl (Or.inl h); exact Or.inr h
        · rintro ((h | rfl) | h); exact Or.inl h; exact Or.inr hv; exact Or.inr h
      have hgen : ∀ (s₁ s₂ : List ℕ), (∀ x, x ∈ s₁ ↔ x ∈ s₂) → ∀ l, rocDedupFirstAux s₁ l = rocDedupFirstAux s₂ l := by
        intro s₁ s₂ hs l
        induction l generalizing s₁ s₂ with
        | nil => rfl
        | cons a as iha =>
          simp only [rocDedupFirstAux, hs a]
          split_ifs
          · exact iha s₁ s₂ hs
          · congr 1; exact iha (a :: s₁) (a :: s₂) (fun x => by simp [hs x])
      exact hgen _ _ hiff l₂
    · simp only [List.cons_append, List.reverse_cons, List.append_assoc, List.nil_append]
      rw [ih]

lemma mem_rocDedupFirst {l : List ℕ} {x : ℕ} : x ∈ rocDedupFirst l ↔ x ∈ l := by
  simpa [rocDedupFirst] using mem_rocDedupFirstAux (seen := []) (l := l) (x := x)

lemma rocDedupFirst_nodup (l : List ℕ) : (rocDedupFirst l).Nodup := rocDedupFirstAux_nodup [] l

lemma rocDedupFirst_length_le (l : List ℕ) : (rocDedupFirst l).length ≤ l.length :=
  rocDedupFirstAux_length_le [] l

lemma dedupTD_k (D : TreeDecomp) : (dedupTD D).k = D.k := by
  simp [dedupTD, TreeDecomp.k]

lemma dedupTD_bag_eq (D : TreeDecomp) (t : ℕ) : (dedupTD D).bag t = D.bag t := by
  ext v
  simp only [TreeDecomp.bag, List.mem_toFinset, dedupTD]
  by_cases ht : t < D.bags.length
  · rw [List.getD_eq_getElem _ _ (by simp [ht]), List.getD_eq_getElem _ _ ht, List.getElem_map]
    exact mem_rocDedupFirst
  · rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]

lemma dedupTD_bags_nodup (D : TreeDecomp) : ∀ t < (dedupTD D).k, ((dedupTD D).bags.getD t []).Nodup := by
  intro t ht
  rw [dedupTD_k] at ht
  have ht' : t < D.bags.length := ht
  simp only [dedupTD]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact ht'), List.getElem_map]
  exact rocDedupFirst_nodup _

lemma totalBagSize_eq_sum (D : TreeDecomp) : totalBagSize D = (D.bags.map List.length).sum := by
  unfold totalBagSize
  have h1 : ∀ j ≤ D.k, start (bagFun D) j = ((D.bags.take j).map List.length).sum := by
    intro j hj
    induction j with
    | zero => simp [start]
    | succ j ih =>
      have hj' : j < D.bags.length := by change j < D.k; wr_omega
      rw [start_succ, ih (by wr_omega), List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      simp only [bagFun]; rw [List.getD_eq_getElem _ _ hj']
  simpa [TreeDecomp.k] using h1 D.k le_rfl

lemma dedupTD_totalBagSize_le (D : TreeDecomp) : totalBagSize (dedupTD D) ≤ totalBagSize D := by
  conv_rhs => rw [totalBagSize_eq_sum]
  unfold totalBagSize
  have h1 : ∀ k ≤ D.k, start (bagFun (dedupTD D)) k ≤ ((D.bags.take k).map List.length).sum := by
    intro k hk
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have hk' : k < D.bags.length := by change k < D.k; wr_omega
      rw [start_succ, List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hbg : (bagFun (dedupTD D) k).length ≤ (D.bags[k]'hk').length := by
        simp only [bagFun, dedupTD]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk'), List.getElem_map]
        exact rocDedupFirst_length_le _
      have := ih (by wr_omega)
      wr_omega
  change start (bagFun (dedupTD D)) (dedupTD D).k ≤ (D.bags.map List.length).sum
  rw [dedupTD_k]
  have h := h1 D.k le_rfl
  rwa [show D.bags.take D.k = D.bags from List.take_length] at h

lemma totalBagSize_le_encode_length (D : TreeDecomp) : totalBagSize D ≤ D.encode.length := by
  rw [totalBagSize_eq_sum]
  unfold TreeDecomp.encode encLists
  simp only [List.length_append, List.length_cons, List.length_flatMap]
  have hle : (D.bags.map List.length).sum ≤ (D.bags.map fun l => (encList l).length).sum :=
    List.sum_le_sum fun l _ => by simp [encList]
  wr_omega

theorem dedupTD_isTreeDecomposition {G : Graph} {D : TreeDecomp}
    (hD : D.IsTreeDecomposition G) : (dedupTD D).IsTreeDecomposition G := by
  have hk : (dedupTD D).k = D.k := dedupTD_k D
  have htree : ∀ a b : Fin (dedupTD D).k,
      (dedupTD D).tree.Adj a b ↔ D.tree.Adj ⟨a.1, hk ▸ a.2⟩ ⟨b.1, hk ▸ b.2⟩ := fun a b => by
    simp [TreeDecomp.tree, dedupTD, Fin.ext_iff]
  let hiso : (dedupTD D).tree ≃g D.tree :=
    { toFun := fun t => ⟨t.1, hk ▸ t.2⟩
      invFun := fun t => ⟨t.1, hk.symm ▸ t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => (htree a b).symm }
  have h1 : ∀ e ∈ (dedupTD D).treeEdges, e.1 < (dedupTD D).k ∧ e.2 < (dedupTD D).k ∧ e.1 ≠ e.2 := by
    rw [hk]; exact hD.1
  refine ⟨h1, hD.2.1, ?_, by simpa [hk] using hD.2.2.2.1,
    fun t v hv => hD.2.2.2.2.1 ⟨t.1, hk ▸ t.2⟩ v (by rwa [dedupTD_bag_eq] at hv),
    fun v hv => let ⟨t, ht⟩ := hD.2.2.2.2.2.1 v hv; ⟨⟨t.1, hk.symm ▸ t.2⟩, by rwa [dedupTD_bag_eq]⟩,
    fun e he => let ⟨t, h1, h2⟩ := hD.2.2.2.2.2.2.1 e he;
      ⟨⟨t.1, hk.symm ▸ t.2⟩, by rwa [dedupTD_bag_eq], by rwa [dedupTD_bag_eq]⟩, ?_⟩
  · have hne : Nonempty (Fin (dedupTD D).k) := ⟨hiso.symm (Classical.choice hD.2.2.1.connected.nonempty)⟩
    refine ⟨{ nonempty := hne, preconnected := fun a b => ?_ }, fun u c hc => ?_⟩
    · obtain ⟨w⟩ := hD.2.2.1.connected (hiso a) (hiso b)
      exact ⟨(w.map hiso.symm.toHom).copy (hiso.left_inv a) (hiso.left_inv b)⟩
    · exact hD.2.2.1.isAcyclic (c.map hiso.toHom) (hc.map hiso.injective)
  · intro v hv
    have hconn := hD.2.2.2.2.2.2.2 v hv
    obtain ⟨⟨t₀, ht₀⟩⟩ := hconn.nonempty
    refine { nonempty := ⟨⟨⟨t₀.1, hk.symm ▸ t₀.2⟩, by simpa [dedupTD_bag_eq] using ht₀⟩⟩,
             preconnected := fun a b => ?_ }
    have ha' : v ∈ D.bag (hiso a.1).1 := by
      have : (hiso a.1).1 = a.1.1 := rfl
      rw [this, ← dedupTD_bag_eq]; exact a.2
    have hb' : v ∈ D.bag (hiso b.1).1 := by
      have : (hiso b.1).1 = b.1.1 := rfl
      rw [this, ← dedupTD_bag_eq]; exact b.2
    obtain ⟨w⟩ := hconn.preconnected ⟨hiso a.1, ha'⟩ ⟨hiso b.1, hb'⟩
    let emb : (D.tree.induce {t : Fin D.k | v ∈ D.bag t}) →g
        ((dedupTD D).tree.induce {t : Fin (dedupTD D).k | v ∈ (dedupTD D).bag t}) :=
      ⟨fun x => ⟨hiso.symm x.1, by
          change v ∈ (dedupTD D).bag (hiso.symm x.1).1
          have : (hiso.symm x.1).1 = x.1.1 := rfl
          rw [dedupTD_bag_eq, this]; exact x.2⟩,
       fun {x y} hxy => (htree (hiso.symm x.1) (hiso.symm y.1)).mpr hxy⟩
    exact ⟨(w.map emb).copy (Subtype.ext (hiso.left_inv a.1)) (Subtype.ext (hiso.left_inv b.1))⟩

theorem dedupTD_isLean {G : Graph} {D : TreeDecomp} {m : ℕ}
    (hL : D.IsLean G m) : (dedupTD D).IsLean G m := by
  have hk : (dedupTD D).k = D.k := dedupTD_k D
  have htree : ∀ a b : Fin (dedupTD D).k,
      (dedupTD D).tree.Adj a b ↔ D.tree.Adj ⟨a.1, hk ▸ a.2⟩ ⟨b.1, hk ▸ b.2⟩ := fun a b => by
    simp [TreeDecomp.tree, dedupTD, Fin.ext_iff]
  let hiso : (dedupTD D).tree ≃g D.tree :=
    ⟨⟨fun x => ⟨x.1, hk ▸ x.2⟩, fun x => ⟨x.1, hk.symm ▸ x.2⟩, fun _ => rfl, fun _ => rfl⟩,
     fun {a b} => (htree a b).symm⟩
  refine ⟨dedupTD_isTreeDecomposition hL.1, ?_, ?_⟩
  · intro s t hst
    rw [dedupTD_bag_eq, dedupTD_bag_eq]
    exact hL.2.1 ⟨s.1, hk ▸ s.2⟩ ⟨t.1, hk ▸ t.2⟩ ((htree s t).mp hst)
  · intro t₁ t₂ X₁ X₂ hX₁ hX₂ S hsep hlt
    rw [dedupTD_bag_eq] at hX₁ hX₂
    obtain ⟨A, ⟨p, hp, u, v, he, hA⟩, hcard⟩ :=
      hL.2.2 (hiso t₁) (hiso t₂) X₁ X₂ hX₁ hX₂ S hsep hlt
    have hpmap : (p.map hiso.symm.toHom).IsPath := hp.map hiso.symm.injective
    have hl : ∀ x, hiso.symm.toHom (hiso x) = x := fun x => hiso.left_inv x
    refine ⟨A, ⟨(p.map hiso.symm.toHom).copy (hl t₁) (hl t₂),
      by rw [SimpleGraph.Walk.isPath_copy]; exact hpmap, hiso.symm u, hiso.symm v, ?_, ?_⟩, hcard⟩
    · rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map]
      exact List.mem_map.mpr ⟨s(u, v), he, rfl⟩
    · rw [dedupTD_bag_eq, dedupTD_bag_eq]; exact hA

/-! ### Word-RAM unpack & deduplication (`rocDedupBag`, `rocUnpackDedupTD`) -/

/-- Stamp-array state after scanning `xs` during bag `t`: entries in `xs` hold `t`, others hold `seen0`. -/
def stampSeen (t : ℕ) (seen0 xs : List ℕ) : List ℕ :=
  xs.foldl (fun acc v => acc.set v t) seen0

lemma length_stampSeen (t : ℕ) (seen0 xs : List ℕ) : (stampSeen t seen0 xs).length = seen0.length := by
  induction xs generalizing seen0 with
  | nil => rfl
  | cons v vs ih =>
    simp only [stampSeen, List.foldl_cons] at ih ⊢
    exact (ih (seen0.set v t)).trans (List.length_set ..)

lemma stampSeen_getElem (t : ℕ) (seen0 xs : List ℕ) (v : ℕ) (hv : v < seen0.length) :
    (stampSeen t seen0 xs)[v]'(by rw [length_stampSeen]; exact hv) =
      if v ∈ xs then t else seen0[v]'hv := by
  induction xs generalizing seen0 with
  | nil => simp [stampSeen]
  | cons a as ih =>
    simp only [stampSeen, List.foldl_cons] at ih ⊢
    rw [ih (seen0.set a t) (by simpa using hv)]
    by_cases h1 : v ∈ as
    · simp [h1]
    · by_cases h2 : v = a
      · subst h2; simp [h1]
      · simp [h1, h2, List.getElem_set_ne (Ne.symm h2)]

lemma stampSeen_append (t : ℕ) (seen0 xs ys : List ℕ) :
    stampSeen t seen0 (xs ++ ys) = stampSeen t (stampSeen t seen0 xs) ys := by
  simp [stampSeen, List.foldl_append]

/-- Deduplicate one bag list of length `blen` at `src` into `dst + pos` using stamp `t` in `seenPtr`. -/
wram_def rocDedupBag (src, blen, t, seenPtr, dst, pos) {
  for j in 0 .. blen {
    v := mem[src + j]
    s := mem[seenPtr + v]
    if s == t {
      skip
    } else {
      mem[seenPtr + v] := t
      mem[dst + pos] := v
      pos := pos + 1
    }
  }
  return pos
}

def rocDedupBagSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (bag, t, seen0, ys, pos0) args => ⨆ (src : ℕ) (seenPtr : ℕ) (dst : ℕ),
    ⌜args = [src, bag.length, t, seenPtr, dst, pos0] ∧
      (∀ v ∈ bag, v < seen0.length) ∧
      (∀ v < seen0.length, seen0[v]! ≠ t) ∧
      bag.length ≤ ys.length ∧
      src + bag.length < 2 ^ w ∧
      seenPtr + seen0.length < 2 ^ w ∧
      dst + pos0 + ys.length < 2 ^ w ∧
      t < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list src bag * Assn.list seenPtr seen0 * Assn.list (dst + pos0) ys
  post := fun (bag, t, seen0, ys, pos0) args r => ⨆ (src : ℕ) (seenPtr : ℕ) (dst : ℕ),
    ⌜args = [src, bag.length, t, seenPtr, dst, pos0] ∧
      r = pos0 + (rocDedupFirst bag).length⌝ *
    Assn.list src bag *
    Assn.list seenPtr (stampSeen t seen0 bag) *
    Assn.list (dst + pos0) (rocDedupFirst bag ++ ys.drop (rocDedupFirst bag).length)

theorem rocDedupBag_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocDedupBag) :
    Meets w p f ((rocDedupBagSpec w).withCost fun x _ => 65 * x.1.length + 30) := by
  sep_enter ⟨bag, t, seen0, ys, pos0⟩ with hbag hseen0 hys hsrcW hseenW hdstW htW hw1
  sep_for (fun j (st : ℕ × ℕ) =>
    let pref := rocDedupFirst (bag.take j)
    ⟨[src, bag.length, t, seenPtr, dst, pos0 + pref.length, j, st.1, st.2], j ≤ bag.length,
     55 * (bag.length - j) + 10,
     [Assn.list src bag,
      Assn.list seenPtr (stampSeen t seen0 (bag.take j)),
      Assn.list (dst + pos0) (pref ++ ys.drop pref.length)]⟩) with ⟨vv, sv⟩
  · wr_set pref := rocDedupFirst (bag.take j)
    have hpref_le : pref.length ≤ j := by
      have h1 : (rocDedupFirst (bag.take j)).length ≤ (bag.take j).length := rocDedupFirst_length_le (bag.take j)
      rw [List.length_take] at h1
      change (rocDedupFirst (bag.take j)).length ≤ j; wr_omega
    have hv_lt : bag[j]'hhi < seen0.length := hbag _ (List.getElem_mem hhi)
    have hseen_len : (stampSeen t seen0 (bag.take j)).length = seen0.length :=
      length_stampSeen t seen0 (bag.take j)
    have hs_val : (stampSeen t seen0 (bag.take j))[bag[j]'hhi]'(by wr_omega) =
        if bag[j]'hhi ∈ bag.take j then t else seen0[bag[j]'hhi]'hv_lt :=
      stampSeen_getElem t seen0 (bag.take j) (bag[j]'hhi) hv_lt
    have htake_succ : bag.take (j + 1) = bag.take j ++ [bag[j]'hhi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some]
    have hseen0_ne : seen0[bag[j]'hhi]'hv_lt ≠ t := by
      have := hseen0 (bag[j]'hhi) hv_lt
      rwa [getElem!_pos seen0 (bag[j]'hhi) hv_lt] at this
    sep_words
    sep_step -- v := mem[src + j]
    sep_step; subst s -- s := mem[seenPtr + v]
    sep_step with heq
    · have hmem : bag[j]'hhi ∈ bag.take j := by
        by_contra hnm
        rw [hs_val, ite_neg' hnm] at heq
        exact hseen0_ne heq
      have hded_succ : rocDedupFirst (bag.take (j + 1)) = pref := by
        unfold rocDedupFirst
        rw [htake_succ, rocDedupFirstAux_append]
        simp [rocDedupFirstAux, hmem, pref, rocDedupFirst]
      have hstamp_succ : stampSeen t seen0 (bag.take j) = stampSeen t seen0 (bag.take (j + 1)) := by
        rw [htake_succ, stampSeen_append]
        change stampSeen t seen0 (bag.take j) = (stampSeen t seen0 (bag.take j)).set (bag[j]'hhi) t
        have hcur : (stampSeen t seen0 (bag.take j))[bag[j]'hhi]'(by wr_omega) = t := by
          rw [hs_val, ite_pos' hmem]
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          by_cases hkj : k = bag[j]'hhi
          · subst hkj; rw [List.getElem_set_self, hcur]
          · rw [List.getElem_set_ne (Ne.symm hkj)]
      sep_step -- skip
      · rw [hded_succ]
      · rw [hded_succ]
    · have hnotmem : bag[j]'hhi ∉ bag.take j := by
        intro hmem; rw [hs_val, ite_pos' hmem] at heq; exact heq rfl
      have hded_succ : rocDedupFirst (bag.take (j + 1)) = pref ++ [bag[j]'hhi] := by
        unfold rocDedupFirst
        rw [htake_succ, rocDedupFirstAux_append]
        simp [rocDedupFirstAux, hnotmem, pref, rocDedupFirst]
      have hstamp_succ : (stampSeen t seen0 (bag.take j)).set (bag[j]'hhi) t =
          stampSeen t seen0 (bag.take (j + 1)) := by
        rw [htake_succ, stampSeen_append]; rfl
      have hdrop_pos : 0 < (ys.drop pref.length).length := by rw [List.length_drop]; wr_omega
      have hys_upd : (pref ++ ys.drop pref.length).set pref.length (bag[j]'hhi) =
          (pref ++ [bag[j]'hhi]) ++ ys.drop (pref.length + 1) := by
        rcases hd : ys.drop pref.length with _ | ⟨y0, yr⟩
        · rw [hd] at hdrop_pos; simp at hdrop_pos
        · have hdd : ys.drop (pref.length + 1) = yr := by
            rw [← List.drop_drop, hd]; rfl
          rw [hdd, List.set_append]
          simp
      sep_step -- mem[seenPtr + v] := t
      sep_step -- mem[dst + pos] := v
      sep_step -- pos := pos + 1
      · rw [hded_succ, List.length_append, List.length_singleton]
        simpa only [show dst + (pos0 + pref.length) - (dst + pos0) = pref.length by wr_omega] using hys_upd
      · rw [hded_succ, List.length_append, List.length_singleton]; wr_omega
  · rw [List.take_length]
    sep_run

private lemma treeDecomp_encode_bag_getElem (D : TreeDecomp) {t : ℕ} (ht : t < D.k) :
    let off := 1 + ((D.bags.take t).flatMap encList).length
    ∃ hoff : off < D.encode.length,
      D.encode[off]'hoff = (D.bags[t]'ht).length ∧
      ∀ j (hj : j < (D.bags[t]'ht).length),
        ∃ hj' : off + 1 + j < D.encode.length,
          D.encode[off + 1 + j]'hj' = (D.bags[t]'ht)[j]'hj := by
  intro off
  have ht_len : t < D.bags.length := ht
  have hsplit : D.bags = D.bags.take t ++ (D.bags[t]'ht) :: D.bags.drop (t + 1) := by
    conv_lhs => rw [← List.take_append_drop t D.bags]
    congr 1
    rw [List.drop_eq_getElem_cons ht]
  have henc : D.encode =
      (D.k :: (D.bags.take t).flatMap encList) ++
      ((D.bags[t]'ht).length :: (D.bags[t]'ht)) ++
      ((D.bags.drop (t + 1)).flatMap encList ++ encPairs D.treeEdges) := by
    unfold TreeDecomp.encode encLists TreeDecomp.k
    conv_lhs => rw [hsplit]
    simp only [List.length_append, List.length_cons, List.length_take, List.length_drop,
      List.flatMap_append, List.flatMap_cons, encList, List.append_assoc, List.cons_append]
    congr 1; wr_omega
  have hpre_len : (D.k :: (D.bags.take t).flatMap encList).length = off := by
    simp only [List.length_cons, off]; wr_omega
  have hoff : off < D.encode.length := by
    rw [henc]; simp only [List.length_append, hpre_len, List.length_cons]; wr_omega
  refine ⟨hoff, ?_, ?_⟩
  · rw [List.getElem_of_eq henc hoff]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, hpre_len]; wr_omega),
      List.getElem_append_right (by wr_omega)]
    simp [hpre_len]
  · intro j hj
    have hj' : off + 1 + j < D.encode.length := by
      rw [henc]; simp only [List.length_append, hpre_len, List.length_cons]; wr_omega
    refine ⟨hj', ?_⟩
    rw [List.getElem_of_eq henc hj']
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_cons, hpre_len]; wr_omega),
      List.getElem_append_right (by wr_omega)]
    have hsub : off + 1 + j - off = j + 1 := by wr_omega
    simp [hpre_len, hsub]

private lemma treeDecomp_encode_split_bags (D : TreeDecomp) :
    D.encode = (D.k :: D.bags.flatMap encList) ++ (D.treeEdges.length :: edgeCells D.treeEdges) := by
  unfold TreeDecomp.encode encLists encPairs TreeDecomp.k edgeCells; rfl

/-- Unpack `D.encode` at `dPtr` into CSR arrays `(boPtr, bvPtr)` for `dedupTD D` and `tePtr` for
`edgeCells D.treeEdges`, writing `[D.k, totalBagSize (dedupTD D), D.treeEdges.length]` at `metaPtr`. -/
wram_def rocUnpackDedupTD (fillP dedupP copyP : ℕ)
    (n, dPtr, boPtr, bvPtr, tePtr, seenPtr, metaPtr) {
  k := mem[dPtr]
  x := fillP(seenPtr, n, k)
  srcPos := 1
  outPos := 0
  for t in 0 .. k {
    mem[boPtr + t] := outPos
    blen := mem[dPtr + srcPos]
    srcPos := srcPos + 1
    outPos := dedupP(dPtr + srcPos, blen, t, seenPtr, bvPtr, outPos)
    srcPos := srcPos + blen
  }
  mem[boPtr + k] := outPos
  teLen := mem[dPtr + srcPos]
  x := copyP(dPtr, srcPos + 1, tePtr, 0, teLen + teLen)
  mem[metaPtr] := k
  mem[metaPtr + 1] := outPos
  mem[metaPtr + 2] := teLen
  return 0
}

def rocUnpackDedupTDSpec (w : ℕ) :
    Spec (ℕ × TreeDecomp × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, D, bo0, bv0, te0, seen0, meta0) args =>
    ⨆ (dPtr : ℕ) (boPtr : ℕ) (bvPtr : ℕ) (tePtr : ℕ) (seenPtr : ℕ) (metaPtr : ℕ),
      ⌜args = [n, dPtr, boPtr, bvPtr, tePtr, seenPtr, metaPtr] ∧
        (∀ t < D.k, ∀ v ∈ D.bags.getD t [], v < n) ∧
        bo0.length = D.k + 1 ∧
        totalBagSize D ≤ bv0.length ∧
        te0.length = 2 * D.treeEdges.length ∧
        seen0.length = n ∧
        meta0.length = 3 ∧
        dPtr + D.encode.length < 2 ^ w ∧
        boPtr + bo0.length < 2 ^ w ∧
        bvPtr + bv0.length < 2 ^ w ∧
        tePtr + te0.length < 2 ^ w ∧
        seenPtr + n < 2 ^ w ∧
        metaPtr + 3 < 2 ^ w ∧
        D.k < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list dPtr D.encode *
      Assn.list boPtr bo0 *
      Assn.list bvPtr bv0 *
      Assn.list tePtr te0 *
      Assn.list seenPtr seen0 *
      Assn.list metaPtr meta0
  post := fun (n, D, _, bv0, _, _, _) args r =>
    let D' := dedupTD D
    ⨆ (dPtr : ℕ) (boPtr : ℕ) (bvPtr : ℕ) (tePtr : ℕ) (seenPtr : ℕ) (metaPtr : ℕ)
      (seenEnd : List ℕ),
      ⌜args = [n, dPtr, boPtr, bvPtr, tePtr, seenPtr, metaPtr] ∧
        r = 0 ∧ seenEnd.length = n⌝ *
      Assn.list dPtr D.encode *
      Assn.adj boPtr bvPtr D'.k (bagFun D') *
      Assn.list (bvPtr + totalBagSize D') (bv0.drop (totalBagSize D')) *
      Assn.list tePtr (edgeCells D'.treeEdges) *
      Assn.list seenPtr seenEnd *
      Assn.list metaPtr [D'.k, totalBagSize D', D'.treeEdges.length]

def rocUnpackDedupTDCost (n encLen : ℕ) : ℕ :=
  20 * n + 200 * encLen + 220

/-- Helper: running `stampSeen` sequentially for `t = 0, …, k - 1` starting from `List.replicate n D.k`. -/
def stampSeenBags (D : TreeDecomp) (n : ℕ) : ℕ → List ℕ
  | 0 => List.replicate n D.k
  | t + 1 => stampSeen t (stampSeenBags D n t) (D.bags.getD t [])

lemma length_stampSeenBags (D : TreeDecomp) (n t : ℕ) : (stampSeenBags D n t).length = n := by
  induction t with
  | zero => simp [stampSeenBags]
  | succ t ih => rw [stampSeenBags, length_stampSeen, ih]

lemma stampSeenBags_lt_or_eq (D : TreeDecomp) (n t : ℕ) :
    ∀ v (hv : v < n),
      (stampSeenBags D n t)[v]'(by rw [length_stampSeenBags]; exact hv) < t ∨
      (stampSeenBags D n t)[v]'(by rw [length_stampSeenBags]; exact hv) = D.k := by
  induction t with
  | zero => intro v hv; right; simp [stampSeenBags]
  | succ t ih =>
    intro v hv
    simp only [stampSeenBags]
    rw [stampSeen_getElem t (stampSeenBags D n t) (D.bags.getD t []) v (by rw [length_stampSeenBags]; exact hv)]
    split_ifs
    · left; wr_omega
    · rcases ih v hv with h1 | h2
      · left; wr_omega
      · right; exact h2

lemma stampSeenBags_ne_self (D : TreeDecomp) (n : ℕ) {t : ℕ} (ht : t < D.k) :
    ∀ v < n, (stampSeenBags D n t)[v]! ≠ t := by
  intro v hv
  have hlen : (stampSeenBags D n t).length = n := length_stampSeenBags D n t
  rw [getElem!_pos (stampSeenBags D n t) v (by wr_omega)]
  rcases stampSeenBags_lt_or_eq D n t v hv with h1 | h2 <;> wr_omega

private lemma offsets_take_step (f : ℕ → List ℕ) (k : ℕ) :
    offsets k f = (List.range k).map (start f) ++ [start f k] := by
  unfold offsets; rw [List.range_succ, List.map_append, List.map_singleton]

private lemma targets_take_succ (f : ℕ → List ℕ) (t : ℕ) :
    targets (t + 1) f = targets t f ++ f t := by
  unfold targets; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem rocUnpackDedupTD_meets {w : ℕ} {p : Program} {f fillP dedupP copyP : ℕ}
    (hp : p.procs[f]? = some (rocUnpackDedupTD fillP dedupP copyP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hdedup : Meets w p dedupP ((rocDedupBagSpec w).withCost fun x _ => 65 * x.1.length + 30))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15)) :
    Meets w p f ((rocUnpackDedupTDSpec w).withCost fun x _ =>
      rocUnpackDedupTDCost x.1 x.2.1.encode.length) := by
  sep_enter ⟨n, D, bo0, bv0, te0, seen0, meta0⟩ with hbags hbo0 hbv0 hte0 hseen0 hmeta0 hdW hboW hbvW hteW hseenW hmetaW hkW hw4
  wr_set D' := dedupTD D
  have hdk : D'.k = D.k := dedupTD_k D
  have hd0_lt : 0 < D.encode.length := by simp [TreeDecomp.encode, encLists]
  have hd0_val : D.encode[0]'hd0_lt = D.k := by simp [TreeDecomp.encode, encLists, TreeDecomp.k]
  sep_step; rw [hd0_val] at hk; subst k
  sep_step from (seen0, D.k)
  · sep_step -- srcPos := 1
    sep_step -- outPos := 0
    sep_for (fun t (st : ℕ × ℕ) =>
      let srcOff := 1 + ((D.bags.take t).flatMap encList).length
      let outOff := start (bagFun D') t
      let boCur := (List.range t).map (start (bagFun D')) ++ bo0.drop t
      let bvCur := targets t (bagFun D') ++ bv0.drop outOff
      ⟨[n, dPtr, boPtr, bvPtr, tePtr, seenPtr, metaPtr, D.k, st.1, srcOff, outOff, t, st.2, 0], t ≤ D.k,
       65 * (totalBagSize D - ((D.bags.take t).map List.length).sum) + 115 * (D.k - t) +
         25 * (2 * D.treeEdges.length) + 120,
       [Assn.list dPtr D.encode,
        Assn.list boPtr boCur,
        Assn.list bvPtr bvCur,
        Assn.list tePtr te0,
        Assn.list seenPtr (stampSeenBags D n t),
        Assn.list metaPtr meta0]⟩) with ⟨xv, blv⟩
    · wr_set srcOff := 1 + ((D.bags.take t).flatMap encList).length
      wr_set outOff := start (bagFun D') t
      wr_set boCur := (List.range t).map (start (bagFun D')) ++ bo0.drop t
      wr_set bvCur := targets t (bagFun D') ++ bv0.drop outOff
      have hhi' : t < D.bags.length := hhi
      have hbt_sum : ((D.bags.take t).map List.length).sum + (D.bags[t]'hhi').length ≤ totalBagSize D := by
        rw [totalBagSize_eq_sum]
        have h1 : D.bags = D.bags.take (t + 1) ++ D.bags.drop (t + 1) := (List.take_append_drop _ _).symm
        have h2 : ((D.bags.take (t + 1)).map List.length).sum ≤ (D.bags.map List.length).sum := by
          conv_rhs => rw [h1, List.map_append, List.sum_append]
          wr_omega
        rw [List.take_add_one, List.getElem?_eq_getElem hhi', Option.toList_some,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h2
        exact h2
      have hout_le : outOff ≤ ((D.bags.take t).map List.length).sum := by
        have h1 : ∀ j ≤ D.k, start (bagFun D') j ≤ ((D.bags.take j).map List.length).sum := by
          intro j hj; induction j with
          | zero => simp [start]
          | succ j ih =>
            have hj' : j < D.bags.length := by change j < D.k; wr_omega
            rw [start_succ, List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some,
              List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            have hbg : (bagFun D' j).length ≤ (D.bags[j]'hj').length := by
              simp only [bagFun, D', dedupTD]
              rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj'), List.getElem_map]
              exact rocDedupFirst_length_le _
            have := ih (by wr_omega); wr_omega
        exact h1 t (by wr_omega)
      have hbo_len : boCur.length = D.k + 1 := by
        simp only [boCur, List.length_append, List.length_map, List.length_range, List.length_drop]; wr_omega
      have hbo_set : boCur.set t outOff = (List.range (t + 1)).map (start (bagFun D')) ++ bo0.drop (t + 1) := by
        have hlen : ((List.range t).map (start (bagFun D'))).length = t := by simp
        have hdp : 0 < (bo0.drop t).length := by rw [List.length_drop]; wr_omega
        rcases hbd : bo0.drop t with _ | ⟨b0, br⟩
        · rw [hbd] at hdp; simp at hdp
        · have hdd : bo0.drop (t + 1) = br := by rw [← List.drop_drop, hbd]; rfl
          simp only [boCur, hbd, List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
            List.singleton_append, hdd, List.set_append, hlen, lt_irrefl, ↓reduceIte, Nat.sub_self,
            List.set_cons_zero]
          rfl
      obtain ⟨hsrc_lt, hblen_eq, hbag_cells⟩ := treeDecomp_encode_bag_getElem D hhi
      have htot_lt : srcOff + 1 + (D.bags[t]'hhi').length ≤ D.encode.length := by
        cases hbl : (D.bags[t]'hhi').length with
        | zero => wr_omega
        | succ m =>
          obtain ⟨hlast, _⟩ := hbag_cells m (by wr_omega)
          wr_omega
      have hbag_slice : D.encode =
          D.encode.take (srcOff + 1) ++ D.bags[t]'hhi' ++ D.encode.drop (srcOff + 1 + (D.bags[t]'hhi').length) := by
        have hmid : (D.encode.drop (srcOff + 1)).take (D.bags[t]'hhi').length = D.bags[t]'hhi' := by
          apply List.ext_getElem
          · simp only [List.length_take, List.length_drop]; wr_omega
          · intro j hj1 hj2
            obtain ⟨hj', hget⟩ := hbag_cells j hj2
            rw [List.getElem_take, List.getElem_drop]
            exact hget
        conv_lhs => rw [← List.take_append_drop (srcOff + 1) D.encode]
        rw [List.append_assoc]; congr 1
        conv_lhs => rw [← List.take_append_drop (D.bags[t]'hhi').length (D.encode.drop (srcOff + 1))]
        rw [hmid, List.drop_drop]
      have hsplit_d : Assn.list dPtr D.encode =
          Assn.list dPtr (D.encode.take (srcOff + 1)) *
          Assn.list (dPtr + (srcOff + 1)) (D.bags[t]'hhi') *
          Assn.list (dPtr + (srcOff + 1) + (D.bags[t]'hhi').length)
            (D.encode.drop (srcOff + 1 + (D.bags[t]'hhi').length)) := by
        have htlen : (D.encode.take (srcOff + 1)).length = srcOff + 1 := by
          rw [List.length_take]; wr_omega
        conv_lhs => rw [hbag_slice]
        rw [Assn.list_append, Assn.list_append, List.length_append, htlen]
        simp only [Nat.add_assoc]
      have hbv_split : Assn.list bvPtr bvCur =
          Assn.list bvPtr (targets t (bagFun D')) *
          Assn.list (bvPtr + outOff) (bv0.drop outOff) := by
        simp only [bvCur, Assn.list_append, length_targets, outOff]
      sep_step -- mem[boPtr + t] := outPos
      sep_step; rw [hblen_eq] at hblen; subst blen
      sep_step -- srcPos := srcPos + 1
      sep_apply hsplit_d
      sep_apply hbv_split
      have hbag_lt : ∀ v ∈ D.bags[t]'hhi', v < (stampSeenBags D n t).length := by
        intro v hv
        rw [length_stampSeenBags]
        have := hbags t hhi v
        rw [List.getD_eq_getElem _ _ hhi'] at this
        exact this hv
      have hseen_ne : ∀ v < (stampSeenBags D n t).length, (stampSeenBags D n t)[v]! ≠ t := by
        intro v hv
        rw [length_stampSeenBags] at hv
        exact stampSeenBags_ne_self D n hhi v hv
      have hdrop_ge : (D.bags[t]'hhi').length ≤ (bv0.drop outOff).length := by
        rw [List.length_drop]; wr_omega
      sep_step from (D.bags[t]'hhi', t, stampSeenBags D n t, bv0.drop outOff, outOff)
      · subst outPos
        have hbagD' : bagFun D' t = rocDedupFirst (D.bags[t]'hhi') := by
          simp only [bagFun, D', dedupTD]
          rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hhi'), List.getElem_map]
        have hout_succ : outOff + (rocDedupFirst (D.bags[t]'hhi')).length = start (bagFun D') (t + 1) := by
          rw [start_succ, hbagD']
        have hsrc_succ : srcOff + 1 + (D.bags[t]'hhi').length =
            1 + ((D.bags.take (t + 1)).flatMap encList).length := by
          simp only [srcOff, List.take_add_one, List.getElem?_eq_getElem hhi', Option.toList_some,
            List.flatMap_append, List.flatMap_singleton, List.length_append, encList, List.length_cons]
          wr_omega
        have hbv_join : Assn.list bvPtr (targets t (bagFun D')) *
            Assn.list (bvPtr + outOff)
              (rocDedupFirst (D.bags[t]'hhi') ++ (bv0.drop outOff).drop (rocDedupFirst (D.bags[t]'hhi')).length) =
            Assn.list bvPtr (targets (t + 1) (bagFun D') ++ bv0.drop (start (bagFun D') (t + 1))) := by
          rw [targets_take_succ, hbagD', List.append_assoc, List.drop_drop, hout_succ]
          conv_rhs => rw [Assn.list_append, length_targets]
        have hstamp_eq : stampSeen t (stampSeenBags D n t) (D.bags[t]'hhi') =
            stampSeenBags D n (t + 1) := by
          simp only [stampSeenBags, List.getD_eq_getElem _ _ hhi']
        sep_apply hsplit_d.symm
        sep_apply hbv_join
        sep_step -- srcPos := srcPos + blen
        · have hsum_succ : ((D.bags.take (t + 1)).map List.length).sum =
              ((D.bags.take t).map List.length).sum + (D.bags[t]'hhi').length := by
            rw [List.take_add_one, List.getElem?_eq_getElem hhi', Option.toList_some,
              List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          rw [hsum_succ]; push_cast; wr_omega
      · rw [length_stampSeenBags]; wr_omega
    · -- After loop over t = 0..k
      have htake_all : D.bags.take D.k = D.bags := List.take_of_length_le (le_refl _)
      have hbo_len_fin : ((List.range D.k).map (start (bagFun D')) ++ bo0.drop D.k).length = D.k + 1 := by
        simp only [List.length_append, List.length_map, List.length_range, List.length_drop]; wr_omega
      have hbo_fin : ((List.range D.k).map (start (bagFun D')) ++ bo0.drop D.k).set D.k (start (bagFun D') D.k) =
          offsets D.k (bagFun D') := by
        have hlen : ((List.range D.k).map (start (bagFun D'))).length = D.k := by simp
        have hdp : (bo0.drop D.k).length = 1 := by rw [List.length_drop]; wr_omega
        rcases hbd : bo0.drop D.k with _ | ⟨b0, _ | ⟨_, _⟩⟩
        · simp [hbd] at hdp
        · rw [offsets_take_step, List.set_append]; simp [hlen]
        · simp [hbd] at hdp
      wr_set teOff := 1 + (D.bags.flatMap encList).length
      have hpre_te : (D.k :: D.bags.flatMap encList).length = teOff := by simp only [List.length_cons, teOff]; wr_omega
      have hte_lt : teOff < D.encode.length := by
        rw [treeDecomp_encode_split_bags, List.length_append, hpre_te, List.length_cons]; wr_omega
      have hte_val : D.encode[teOff]'hte_lt = D.treeEdges.length := by
        rw [List.getElem_of_eq (treeDecomp_encode_split_bags D) hte_lt,
          List.getElem_append_right (by wr_omega)]
        simp [hpre_te]
      have hed_te_len : (edgeCells D.treeEdges).length = 2 * D.treeEdges.length := by
        rw [length_edgeCells]; wr_omega
      have hte_slice : (D.encode.drop (teOff + 1)).take (2 * D.treeEdges.length) = edgeCells D.treeEdges := by
        rw [treeDecomp_encode_split_bags]
        have h1 : (D.k :: D.bags.flatMap encList) ++ (D.treeEdges.length :: edgeCells D.treeEdges) =
            ((D.k :: D.bags.flatMap encList) ++ [D.treeEdges.length]) ++ edgeCells D.treeEdges := by simp
        have hlen1 : ((D.k :: D.bags.flatMap encList) ++ [D.treeEdges.length]).length = teOff + 1 := by
          simp only [List.length_append, List.length_singleton, hpre_te]
        rw [h1, List.drop_append, hlen1, Nat.sub_self, List.drop_zero,
          List.drop_eq_nil_of_le (by rw [hlen1]), List.nil_append, List.take_of_length_le hed_te_len.le]
      rcases meta0 with _ | ⟨m0, _ | ⟨m1, _ | ⟨m2, _ | _⟩⟩⟩
      · simp at hmeta0
      · simp at hmeta0
      · simp at hmeta0
      · sep_step -- mem[boPtr + k] := outPos
        rw [htake_all]
        sep_step; rw [hte_val] at hteLen; subst teLen
        sep_step from (D.encode, te0, teOff + 1, 0, 2 * D.treeEdges.length)
        · have hte_copied : te0.take 0 ++ ((D.encode.drop (teOff + 1)).take (2 * D.treeEdges.length) ++
              te0.drop (0 + 2 * D.treeEdges.length)) = edgeCells D.treeEdges := by
            simp [hte_slice, List.drop_eq_nil_iff.mpr (by wr_omega : te0.length ≤ 2 * D.treeEdges.length)]
          sep_apply (congrArg (Assn.list tePtr) hte_copied)
          sep_step -- mem[metaPtr] := k
          sep_step -- mem[metaPtr + 1] := outPos
          sep_step -- mem[metaPtr + 2] := teLen
          have hbv_unsplit : Assn.list bvPtr (targets D.k (bagFun D') ++ bv0.drop (start (bagFun D') D.k)) =
              Assn.list bvPtr (targets D'.k (bagFun D')) *
              Assn.list (bvPtr + totalBagSize D') (bv0.drop (totalBagSize D')) := by
            rw [Assn.list_append, length_targets, ← hdk]; rfl
          have hadj_fold : Assn.list boPtr (offsets D.k (bagFun D')) * Assn.list bvPtr (targets D'.k (bagFun D')) =
              Assn.adj boPtr bvPtr D'.k (bagFun D') := by
            rw [hdk, adj_eq]
          have hmeta_eq : [D.k, start (bagFun D') D.k, D.treeEdges.length] =
              [D'.k, totalBagSize D', D'.treeEdges.length] := by
            simp only [totalBagSize, ← hdk]; rfl
          sep_apply (congrArg (Assn.list boPtr) hbo_fin)
          sep_apply hbv_unsplit
          sep_apply hadj_fold
          sep_apply (congrArg (Assn.list metaPtr) hmeta_eq)
          have hslen : (stampSeenBags D n D.k).length = n := length_stampSeenBags D n D.k
          sep_step -- return 0
          · rw [totalBagSize_eq_sum]; simp only [sub_self, mul_zero]; push_cast; wr_omega
        · rw [treeDecomp_encode_split_bags, List.length_append, hpre_te, List.length_cons, hed_te_len]; wr_omega
      · simp at hmeta0
    · rw [hseen0]; rfl
    · have h1 : totalBagSize D ≤ D.encode.length := totalBagSize_le_encode_length D
      have h2 : D.k + 2 * D.treeEdges.length ≤ D.encode.length := by
        unfold TreeDecomp.encode encLists encPairs TreeDecomp.k
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
        have h3 : D.bags.length ≤ (D.bags.map fun l => (encList l).length).sum := by
          have : D.bags.length = (D.bags.map fun _ => 1).sum := by simp
          rw [this]; exact List.sum_le_sum fun l _ => by simp [encList]
        have h4 : (D.treeEdges.map fun _ => 0 + 1 + 1).sum = 2 * D.treeEdges.length := by
          simp [Nat.mul_comm]
        rw [h4]
        wr_omega
      unfold rocUnpackDedupTDCost; simp; wr_omega

/-! ## Section 3: Root bag finder (`rocFindRootBag`) -/

/-- Pure specification of `rocFindRootBag`: first bag index `< k` containing all elements of `X`
(assuming `X.Nodup` and every bag is `Nodup`), or `k` if none. -/
def findRootBagIdx (X : List ℕ) (k : ℕ) (bags : ℕ → List ℕ) : ℕ :=
  if X.isEmpty then 0
  else ((List.range k).find? fun t => decide (((bags t).filter fun v => decide (v ∈ X)).length = X.length)).getD k

lemma findRootBagIdx_spec {G : Graph} {D : TreeDecomp} {X : List ℕ}
    (hD : D.IsTreeDecomposition (addCliqueList G X))
    (hXnd : X.Nodup) (hXlt : ∀ v ∈ X, v < G.n)
    (hBnd : ∀ t < D.k, (D.bags.getD t []).Nodup) :
    findRootBagIdx X D.k (bagFun D) < D.k ∧
    X.toFinset ⊆ D.bag (findRootBagIdx X D.k (bagFun D)) := by
  have hk_pos : 0 < D.k := by
    have := hD.2.2.1.connected.nonempty
    exact Fin.pos (Classical.arbitrary (Fin D.k))
  unfold findRootBagIdx
  by_cases hXnil : X.isEmpty
  · rw [ite_eq_left hXnil]
    have hXe : X = [] := List.isEmpty_iff.mp hXnil
    subst hXe; exact ⟨hk_pos, Finset.empty_subset _⟩
  · rw [ite_eq_right hXnil]
    have hfilt_iff : ∀ t < D.k,
        ((bagFun D t).filter fun v => decide (v ∈ X)).length = X.length ↔ X.toFinset ⊆ D.bag t := by
      intro t ht
      have hnd_b : (bagFun D t).Nodup := hBnd t ht
      have hsub_eq : ((bagFun D t).filter fun v => decide (v ∈ X)).toFinset = D.bag t ∩ X.toFinset := by
        ext v; simp [TreeDecomp.bag, bagFun]
      rw [← List.toFinset_card_of_nodup (hnd_b.filter _), hsub_eq, ← List.toFinset_card_of_nodup hXnd]
      constructor
      · intro hcard
        have heq : D.bag t ∩ X.toFinset = X.toFinset :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by wr_omega)
        rw [← heq]; exact Finset.inter_subset_left
      · intro hsub
        rw [Finset.inter_eq_right.mpr hsub]
    -- Show a bag containing `X` exists via Helly / clique ownership on `addCliqueList G X`
    have hex : ∃ t < D.k, ((bagFun D t).filter fun v => decide (v ∈ X)).length = X.length := by
      have hclq : ∀ u ∈ X.toFinset, ∀ v ∈ X.toFinset, u ≠ v → (addCliqueList G X).adj.Adj u v := by
        intro u hu v hv hne
        rw [addCliqueList_adj_eq hXlt, addCliqueGraph_adj_iff]
        exact Or.inr ⟨hne, hu, hv, hXlt u (List.mem_toFinset.mp hu), hXlt v (List.mem_toFinset.mp hv)⟩
      let r0 : Fin D.k := ⟨0, hk_pos⟩
      have hXsub : ∀ v ∈ X.toFinset, v < (addCliqueList G X).n := fun v hv =>
        hXlt v (List.mem_toFinset.mp hv)
      have howner := (clique_subset_cliqueOwner hD r0 hXsub hclq).1
      refine ⟨(cliqueOwner hD r0 X.toFinset hXsub).1, (cliqueOwner hD r0 X.toFinset hXsub).2, ?_⟩
      exact (hfilt_iff _ (cliqueOwner hD r0 X.toFinset hXsub).2).mpr howner
    obtain ⟨t₀, ht₀, hpred⟩ := hex
    cases hf : (List.range D.k).find? (fun t => decide (((bagFun D t).filter fun v => decide (v ∈ X)).length = X.length)) with
    | none =>
      have := List.find?_eq_none.mp hf t₀ (List.mem_range.mpr ht₀)
      simp [hpred] at this
    | some t =>
      have hmem := List.mem_of_find?_eq_some hf
      have hsat := List.find?_some hf
      have ht : t < D.k := List.mem_range.mp hmem
      exact ⟨ht, (hfilt_iff t ht).mp (of_decide_eq_true hsat)⟩

/-- Count marked vertices in `bvPtr[lo .. hi)` using indicator array `markPtr`. -/
wram_def rocCountMarked (bvPtr, lo, hi, markPtr) {
  cnt := 0
  len := hi - lo
  for j in 0 .. len {
    v := mem[bvPtr + lo + j]
    m := mem[markPtr + v]
    if m == 0 {
      skip
    } else {
      cnt := cnt + 1
    }
  }
  return cnt
}

def rocCountMarkedSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (bv, lo, hi, mark) args => ⨆ (bvPtr : ℕ) (markPtr : ℕ),
    ⌜args = [bvPtr, lo, hi, markPtr] ∧
      lo ≤ hi ∧ hi ≤ bv.length ∧
      (∀ j, lo ≤ j → j < hi → bv.getD j 0 < mark.length) ∧
      bvPtr + bv.length < 2 ^ w ∧ markPtr + mark.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bvPtr bv * Assn.list markPtr mark
  post := fun (bv, lo, hi, mark) args r => ⨆ (bvPtr : ℕ) (markPtr : ℕ),
    ⌜args = [bvPtr, lo, hi, markPtr] ∧
      r = (((bv.drop lo).take (hi - lo)).filter fun v => decide (mark.getD v 0 ≠ 0)).length⌝ *
    Assn.list bvPtr bv * Assn.list markPtr mark

theorem rocCountMarked_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocCountMarked) :
    Meets w p f ((rocCountMarkedSpec w).withCost fun x _ => 55 * (x.2.2.1 - x.2.1) + 30) := by
  sep_enter ⟨bv, lo, hi, mark⟩ with hlo hhi hvlt hbvW hmW hw1
  wr_set seg := (bv.drop lo).take (hi - lo)
  have hseg_len : seg.length = hi - lo := by simp [seg]; wr_omega
  sep_run
  sep_for (fun j (st : ℕ × ℕ) =>
    let cnt := ((seg.take j).filter fun v => decide (mark.getD v 0 ≠ 0)).length
    ⟨[bvPtr, lo, hi, markPtr, cnt, hi - lo, j, st.1, st.2], j ≤ hi - lo,
     45 * (hi - lo - j) + 5,
     [Assn.list bvPtr bv, Assn.list markPtr mark]⟩) with ⟨vv, mv⟩
  · have hj_bv : lo + j < bv.length := by wr_omega
    have hseg_j : seg[j]'(by wr_omega) = bv[lo + j]'hj_bv := by
      simp [seg]
    have hv_m : bv[lo + j]'hj_bv < mark.length := by
      have := hvlt (lo + j) (by wr_omega) (by wr_omega)
      rwa [List.getD_eq_getElem _ _ hj_bv] at this
    have htake_s : seg.take (j + 1) = seg.take j ++ [bv[lo + j]'hj_bv] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some, hseg_j]
    have hm_get : mark[bv[lo + j]'hj_bv]'hv_m = mark.getD (bv[lo + j]'hj_bv) 0 :=
      (List.getD_eq_getElem _ _ hv_m).symm
    have hcnt_le : ((seg.take j).filter fun v => decide (mark.getD v 0 ≠ 0)).length ≤ j := by
      have := List.length_filter_le (fun v => decide (mark.getD v 0 ≠ 0)) (seg.take j)
      rw [List.length_take] at this; wr_omega
    sep_words
    sep_step; subst v
    sep_step; subst m
    sep_step with hm0
    · sep_step -- skip
      · rw [htake_s, List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
          decide_eq_false (by rw [← hm_get]; exact not_not.mpr hm0)]; simp
    · sep_step -- cnt := cnt + 1
      · rw [htake_s, List.filter_append, List.length_append, List.filter_cons, List.filter_nil,
          decide_eq_true (by rwa [← hm_get])]; simp
  · rw [show seg.take (hi - lo) = seg by rw [List.take_of_length_le]; wr_omega]
    sep_run

/-- Mark vertices of `X` in `markPtr` (`0..n-1`) and find the first bag containing all of `X`. -/
wram_def rocFindRootBag (fillP cntP : ℕ) (n, xPtr, a, k, boPtr, bvPtr, markPtr) {
  if a == 0 {
    return 0
  } else {
    skip
  }
  x := fillP(markPtr, n, 0)
  for i in 0 .. a {
    v := mem[xPtr + i]
    mem[markPtr + v] := 1
  }
  found := k
  for t in 0 .. k {
    lo := mem[boPtr + t]
    hi := mem[boPtr + t + 1]
    c := cntP(bvPtr, lo, hi, markPtr)
    if found == k {
      if c == a {
        found := t
      } else {
        skip
      }
    } else {
      skip
    }
  }
  return found
}

def rocFindRootBagSpec (w : ℕ) : Spec (ℕ × List ℕ × ℕ × (ℕ → List ℕ) × List ℕ) where
  pre := fun (n, X, k, bags, mark0) args =>
    ⨆ (xPtr : ℕ) (boPtr : ℕ) (bvPtr : ℕ) (markPtr : ℕ),
      ⌜args = [n, xPtr, X.length, k, boPtr, bvPtr, markPtr] ∧
        (∀ v ∈ X, v < n) ∧
        (∀ t < k, ∀ v ∈ bags t, v < n) ∧
        mark0.length = n ∧
        xPtr + X.length < 2 ^ w ∧
        boPtr + (k + 1) < 2 ^ w ∧
        bvPtr + start bags k < 2 ^ w ∧
        markPtr + n < 2 ^ w ∧
        k < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list xPtr X *
      Assn.adj boPtr bvPtr k bags *
      Assn.list markPtr mark0
  post := fun (n, X, k, bags, _) args r =>
    ⨆ (xPtr : ℕ) (boPtr : ℕ) (bvPtr : ℕ) (markPtr : ℕ) (markEnd : List ℕ),
      ⌜args = [n, xPtr, X.length, k, boPtr, bvPtr, markPtr] ∧
        r = findRootBagIdx X k bags ∧
        markEnd.length = n⌝ *
      Assn.list xPtr X *
      Assn.adj boPtr bvPtr k bags *
      Assn.list markPtr markEnd

def rocFindRootBagCost (n a k bTot : ℕ) : ℕ :=
  20 * n + 50 * a + 110 * k + 65 * bTot + 130

theorem rocFindRootBag_meets {w : ℕ} {p : Program} {f fillP cntP : ℕ}
    (hp : p.procs[f]? = some (rocFindRootBag fillP cntP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hcnt : Meets w p cntP ((rocCountMarkedSpec w).withCost fun x _ => 55 * (x.2.2.1 - x.2.1) + 30)) :
    Meets w p f ((rocFindRootBagSpec w).withCost fun x _ =>
      rocFindRootBagCost x.1 x.2.1.length x.2.2.1 (start x.2.2.2.1 x.2.2.1)) := by
  sep_enter ⟨n, X, k, bags, mark0⟩ with hXlt hblt hm0 hxW hboW hbvW hmW hkW hw1
  sep_step with ha0
  · have hXe : X = [] := List.eq_nil_of_length_eq_zero ha0
    -- empty `X` gives root bag index `0`
    have hfr : 0 = findRootBagIdx X k bags := by rw [hXe]; rfl
    sep_step -- return 0
    unfold rocFindRootBagCost; wr_omega
  · sep_step -- skip
    have hXne : X.isEmpty = false := by cases X <;> simp at ha0 ⊢
    sep_step from (mark0, 0) -- fill(markPtr, n, 0)
    · sep_for (fun i (st : ℕ × ℕ) =>
        ⟨[n, xPtr, X.length, k, boPtr, bvPtr, markPtr, st.1, i, st.2, 0, 0, 0, 0, 0], i ≤ X.length,
         35 * (X.length - i) + 105 * k + 65 * start bags k + 80,
         [Assn.list xPtr X,
          Assn.adj boPtr bvPtr k bags,
          Assn.list markPtr (stampSeen 1 (List.replicate n 0) (X.take i))]⟩) with ⟨xv, vv⟩
      · have hv_lt : X[i]'hhi < n := hXlt _ (List.getElem_mem hhi)
        have hml : (stampSeen 1 (List.replicate n 0) (X.take i)).length = n := by
          rw [length_stampSeen, List.length_replicate]
        sep_words
        sep_step -- v := mem[xPtr + i]
        sep_step -- mem[markPtr + v] := 1
        · rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, stampSeen_append]; rfl
      · wr_set mark := stampSeen 1 (List.replicate n 0) X
        have hmark_len : mark.length = n := by rw [length_stampSeen, List.length_replicate]
        have hmark_get : ∀ v < n, mark.getD v 0 ≠ 0 ↔ v ∈ X := by
          intro v hv
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          have h1 := stampSeen_getElem 1 (List.replicate n 0) X v (by simp [hv])
          simp only [List.getElem_replicate] at h1
          rw [h1]; split_ifs <;> simp [*]
        rw [List.take_length]
        sep_apply (adj_eq boPtr bvPtr k bags).symm
        sep_step -- found := k
        let pred : ℕ → Bool := fun t => decide (((bags t).filter fun v => decide (v ∈ X)).length = X.length)
        sep_for (fun t (st : ℕ × ℕ × ℕ) =>
          let fnd := ((List.range t).find? pred).getD k
          ⟨[n, xPtr, X.length, k, boPtr, bvPtr, markPtr, xv, X.length, vv, fnd, t, st.1, st.2.1, st.2.2],
           t ≤ k,
           95 * (k - t) + 60 * (start bags k - start bags t) + 20,
           [Assn.list xPtr X,
            Assn.list boPtr (offsets k bags),
            Assn.list bvPtr (targets k bags),
            Assn.list markPtr mark]⟩) with ⟨lov, hiv, cv⟩
        · wr_set fnd := ((List.range t).find? pred).getD k
          have hbo_len : (offsets k bags).length = k + 1 := length_offsets k bags
          have hlo_eq : (offsets k bags)[t]'(by wr_omega) = start bags t := by simp [offsets]
          have hhi_eq : (offsets k bags)[t + 1]'(by wr_omega) = start bags (t + 1) := by simp [offsets]
          have hst_le : start bags (t + 1) ≤ start bags k := start_mono bags (by wr_omega)
          have hbv_lt : ∀ j, start bags t ≤ j → j < start bags (t + 1) →
              (targets k bags).getD j 0 < mark.length := by
            intro j hj1 hj2
            have hmem : (targets k bags).getD j 0 ∈ bags t := by
              have hsl := targets_slice_eq (k := k) (bags := bags) hhi
              have hj' : j - start bags t < (bags t).length := by rw [start_succ] at hj2; wr_omega
              have hget : (bags t)[j - start bags t]'hj' ∈ bags t := List.getElem_mem hj'
              have hval : (targets k bags).getD j 0 = (bags t)[j - start bags t]'hj' := by
                rw [List.getD_eq_getElem _ _ (by rw [length_targets]; wr_omega)]
                have h1 := congrArg (fun l => l[j - start bags t]?) hsl
                rw [List.getElem?_eq_getElem hj',
                  List.getElem?_eq_getElem (by rw [hsl]; exact hj')] at h1
                have h2 := Option.some.inj h1
                simpa only [List.getElem_take, List.getElem_drop,
                  show start bags t + (j - start bags t) = j by wr_omega] using h2
              rw [hval]; exact hget
            rw [hmark_len]; exact hblt t hhi _ hmem
          have hfnd_lt_iff : fnd = k ↔ ((List.range t).find? pred).isNone := by
            cases hf : (List.range t).find? pred with
            | none => simp [fnd, hf]
            | some u =>
              have hu : u < t := List.mem_range.mp (List.mem_of_find?_eq_some hf)
              simp [fnd, hf]; wr_omega
          sep_words
          sep_step; subst lo; rw [hlo_eq]
          sep_step; subst hi; rw [hhi_eq]
          sep_step from (targets k bags, start bags t, start bags (t + 1), mark)
          · subst c
            rw [targets_slice_eq (k := k) (bags := bags) hhi]
            have hfilt_eq : ((bags t).filter fun v => decide (mark.getD v 0 ≠ 0)) =
                ((bags t).filter fun v => decide (v ∈ X)) := by
              apply List.filter_congr
              intro v hv; exact decide_eq_decide.mpr (hmark_get v (hblt t hhi v hv))
            rw [hfilt_eq]
            sep_step with hfnd_k
            · have hnone : (List.range t).find? pred = none :=
                Option.isNone_iff_eq_none.mp (hfnd_lt_iff.mp hfnd_k)
              sep_step with hca
              · have hpt : pred t = true := decide_eq_true hca
                have hnext : ((List.range (t + 1)).find? pred).getD k = t := by
                  rw [List.range_succ, List.find?_append, hnone, Option.none_or,
                    List.find?_singleton, hpt]; rfl
                sep_step -- found := t
                · rw [start_succ]; push_cast; wr_omega
              · have hpf : pred t = false := decide_eq_false hca
                have hnext : ((List.range (t + 1)).find? pred).getD k = k := by
                  rw [List.range_succ, List.find?_append, hnone, Option.none_or,
                    List.find?_singleton, hpf]; rfl
                sep_step -- skip
                · rw [start_succ]; push_cast; wr_omega
            · have hsome : ∃ u, (List.range t).find? pred = some u := by
                cases hf : (List.range t).find? pred with
                | none => exact absurd (hfnd_lt_iff.mpr (by simp [hf])) hfnd_k
                | some u => exact ⟨u, rfl⟩
              rcases hsome with ⟨u, hu⟩
              have hnext : ((List.range (t + 1)).find? pred).getD k = fnd := by
                rw [List.range_succ, List.find?_append, hu]; simp [fnd, hu]
              sep_step -- skip
              · rw [start_succ]; push_cast; wr_omega
          · rw [start_succ]; wr_omega
          · rw [length_targets]; exact hst_le
          · rw [length_targets]; wr_omega
        · sep_apply (adj_eq boPtr bvPtr k bags)
          sep_step -- return found
          · simp [findRootBagIdx, hXne, pred]
      · simp [hm0, stampSeen]
      · unfold rocFindRootBagCost; push_cast; wr_omega

/-! ## Section 4: Postorder, children CSR, separators CSR, and owned edges CSR -/

/-- Postorder record list `[k - 1 - dist[t], t]` for `t = 0, …, k - 1`. -/
def postorderRecs (k : ℕ) (dist : List ℕ) : List (List ℕ) :=
  (List.range k).map fun t => [k - 1 - dist.getD t 0, t]

/-- Postorder permutation of `0..k-1` sorted by decreasing tree distance from the root. -/
def postorderList (k : ℕ) (dist : List ℕ) : List ℕ :=
  (countSortList k 0 (postorderRecs k dist)).map fun r => r.getD 1 0

lemma uniform_postorderRecs (k : ℕ) (dist : List ℕ) : Uniform 2 (postorderRecs k dist) := by
  intro r hr; simp only [postorderRecs, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; rfl

lemma postorderRecs_keys_lt {k : ℕ} (hk : 0 < k) (dist : List ℕ) :
    ∀ r ∈ postorderRecs k dist, r.getD 0 0 < k := by
  intro r hr; simp only [postorderRecs, List.mem_map] at hr; rcases hr with ⟨_, _, rfl⟩; simp; wr_omega

theorem postorderList_perm {k : ℕ} (hk : 0 < k) (dist : List ℕ) :
    (postorderList k dist).Perm (List.range k) := by
  have hp := countSortList_perm (postorderRecs_keys_lt hk dist)
  have hmap := hp.map (fun r : List ℕ => r.getD 1 0)
  have hid : (postorderRecs k dist).map (fun r : List ℕ => r.getD 1 0) = List.range k := by
    simp [postorderRecs, List.map_map, Function.comp_def]
  rw [hid] at hmap
  exact hmap

theorem postorderList_length {k : ℕ} (hk : 0 < k) (dist : List ℕ) :
    (postorderList k dist).length = k := by
  rw [(postorderList_perm hk dist).length_eq, List.length_range]

theorem postorderList_nodup {k : ℕ} (hk : 0 < k) (dist : List ℕ) :
    (postorderList k dist).Nodup :=
  (postorderList_perm hk dist).nodup_iff.mpr List.nodup_range

theorem postorderList_dist_ge {k : ℕ} (hk : 0 < k) {dist : List ℕ}
    (hdist_lt : ∀ t < k, dist.getD t 0 < k) :
    (postorderList k dist).Pairwise fun u v => dist.getD v 0 ≤ dist.getD u 0 := by
  have htriv : (postorderRecs k dist).Pairwise fun _ _ => True :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
  have hst := countSortList_stable (B := k) (kf := 0) htriv
  have hmem_rec : ∀ r ∈ countSortList k 0 (postorderRecs k dist),
      r.getD 1 0 < k ∧ r.getD 0 0 = k - 1 - dist.getD (r.getD 1 0) 0 := by
    intro r hr
    have hmem := (countSortList_perm (postorderRecs_keys_lt hk dist)).subset hr
    simp only [postorderRecs, List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨t, ht, rfl⟩
    exact ⟨ht, rfl⟩
  unfold postorderList
  rw [List.pairwise_map]
  refine hst.imp_of_mem fun {a b} ha hb hrel => ?_
  have ⟨ha1, ha0⟩ := hmem_rec a ha
  have ⟨hb1, hb0⟩ := hmem_rec b hb
  have hda := hdist_lt _ ha1
  have hdb := hdist_lt _ hb1
  rcases hrel with hlt | ⟨heq, _⟩ <;> wr_omega

/-- In `postorderList`, every child strictly precedes its parent whenever `dist[parent] < dist[child]`. -/
theorem postorderList_child_before_parent {k : ℕ} (hk : 0 < k) {dist : List ℕ}
    (hdist_lt : ∀ t < k, dist.getD t 0 < k)
    {c p : ℕ} (hc : c < k) (hp : p < k) (hlt : dist.getD p 0 < dist.getD c 0) :
    (postorderList k dist).idxOf c < (postorderList k dist).idxOf p := by
  have hperm := postorderList_perm hk dist
  have hc_mem : c ∈ postorderList k dist := hperm.mem_iff.mpr (List.mem_range.mpr hc)
  have hp_mem : p ∈ postorderList k dist := hperm.mem_iff.mpr (List.mem_range.mpr hp)
  have hic : (postorderList k dist).idxOf c < (postorderList k dist).length :=
    List.idxOf_lt_length_of_mem hc_mem
  have hip : (postorderList k dist).idxOf p < (postorderList k dist).length :=
    List.idxOf_lt_length_of_mem hp_mem
  by_contra hge
  have hne : (postorderList k dist).idxOf c ≠ (postorderList k dist).idxOf p := by
    intro heq
    have h1 := List.getElem_idxOf hic
    have h2 := List.getElem_idxOf hip
    have hcp : c = p := by rw [← h1, ← h2]; congr 1
    subst hcp; wr_omega
  have hpw := List.pairwise_iff_getElem.mp (postorderList_dist_ge hk hdist_lt)
    _ _ hip hic (by wr_omega)
  rw [List.getElem_idxOf hip, List.getElem_idxOf hic] at hpw
  wr_omega

/-- The unique root (distance `0`) sits at the last index `k - 1` of `postorderList`. -/
theorem postorderList_last_eq_root {k root : ℕ} (hroot : root < k) {dist : List ℕ}
    (hdist_lt : ∀ t < k, dist.getD t 0 < k)
    (hdist_zero : ∀ t < k, dist.getD t 0 = 0 ↔ t = root) :
    (postorderList k dist)[k - 1]'(by rw [postorderList_length (by wr_omega)]; wr_omega) = root := by
  have hk : 0 < k := by wr_omega
  have hlen : (postorderList k dist).length = k := postorderList_length hk dist
  have hperm : (postorderList k dist).Perm (List.range k) := postorderList_perm hk dist
  have hnd : (postorderList k dist).Nodup := postorderList_nodup hk dist
  have hk1_lt : k - 1 < (postorderList k dist).length := by wr_omega
  generalize hu_eq : (postorderList k dist)[k - 1]'hk1_lt = u
  have hu_mem : u ∈ postorderList k dist := hu_eq ▸ List.getElem_mem hk1_lt
  have hu_lt : u < k := List.mem_range.mp (hperm.mem_iff.mp hu_mem)
  by_contra hne
  have hdu_pos : 0 < dist.getD u 0 := by
    have := (hdist_zero u hu_lt).not.mpr hne; wr_omega
  have hdr0 : dist.getD root 0 = 0 := (hdist_zero root hroot).mpr rfl
  have hidx_r := postorderList_child_before_parent hk hdist_lt hu_lt hroot (by wr_omega)
  have hidx_u : (postorderList k dist).idxOf u = k - 1 := by
    rw [← hu_eq]; exact List.Nodup.idxOf_getElem hnd (k - 1) hk1_lt
  have hr_lt' := List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr (List.mem_range.mpr hroot))
  wr_omega

/-- Build `postorderList k dist` at `outPtr` via `countSortRec`. -/
wram_def rocBuildPostorder (sortP : ℕ) (k, distPtr, recPtr, cntPtr, sortedPtr, outPtr) {
  for t in 0 .. k {
    d := mem[distPtr + t]
    mem[recPtr + t + t] := k - 1 - d
    mem[recPtr + t + t + 1] := t
  }
  x := sortP(recPtr, k, 2, 0, k, cntPtr, sortedPtr)
  for i in 0 .. k {
    u := mem[sortedPtr + i + i + 1]
    mem[outPtr + i] := u
  }
  return 0
}

def rocBuildPostorderSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (k, dist, rec0, cnt0, sort0, out0) args =>
    ⨆ (distPtr : ℕ) (recPtr : ℕ) (cntPtr : ℕ) (sortedPtr : ℕ) (outPtr : ℕ),
      ⌜args = [k, distPtr, recPtr, cntPtr, sortedPtr, outPtr] ∧
        0 < k ∧ dist.length = k ∧
        (∀ t < k, dist.getD t 0 < k) ∧
        rec0.length = 2 * k ∧ cnt0.length = k ∧ sort0.length = 2 * k ∧ out0.length = k ∧
        distPtr + k < 2 ^ w ∧ recPtr + 2 * k < 2 ^ w ∧
        cntPtr + k < 2 ^ w ∧ sortedPtr + 2 * k < 2 ^ w ∧
        outPtr + k < 2 ^ w ∧ 2 * k < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list distPtr dist *
      Assn.list recPtr rec0 *
      Assn.list cntPtr cnt0 *
      Assn.list sortedPtr sort0 *
      Assn.list outPtr out0
  post := fun (k, dist, _, _, _, _) args r =>
    ⨆ (distPtr : ℕ) (recPtr : ℕ) (cntPtr : ℕ) (sortedPtr : ℕ) (outPtr : ℕ)
      (cntEnd : List ℕ),
      ⌜args = [k, distPtr, recPtr, cntPtr, sortedPtr, outPtr] ∧ r = 0 ∧ cntEnd.length = k⌝ *
      Assn.list distPtr dist *
      Assn.list recPtr (postorderRecs k dist).flatten *
      Assn.list cntPtr cntEnd *
      Assn.list sortedPtr (countSortList k 0 (postorderRecs k dist)).flatten *
      Assn.list outPtr (postorderList k dist)

def rocBuildPostorderCost (k : ℕ) : ℕ := 360 * k + 280

theorem rocBuildPostorder_meets {w : ℕ} {p : Program} {f sortP : ℕ}
    (hp : p.procs[f]? = some (rocBuildPostorder sortP))
    (hsort : Meets w p sortP ((countSortRecSpec w).withCost fun x _ =>
      countSortRecCost x.1 x.2.1 x.2.2.2.1.length)) :
    Meets w p f ((rocBuildPostorderSpec w).withCost fun x _ => rocBuildPostorderCost x.1) := by
  sep_enter ⟨k, dist, rec0, cnt0, sort0, out0⟩ with hk hdl hdist_lt hr0 hc0 hs0 ho0 hdW hrW hcW hsW hoW h2kW hw4
  sep_for (fun t (dv : ℕ) =>
    let pref := ((List.range t).map fun j => [k - 1 - dist.getD j 0, j]).flatten
    ⟨[k, distPtr, recPtr, cntPtr, sortedPtr, outPtr, t, dv, 0, 0, 0], t ≤ k,
     50 * (k - t) + countSortRecCost k 2 k + 55 * k + 50,
     [Assn.list distPtr dist,
      Assn.list recPtr (pref ++ rec0.drop (2 * t)),
      Assn.list cntPtr cnt0,
      Assn.list sortedPtr sort0,
      Assn.list outPtr out0]⟩) with dv
  · wr_set pref := ((List.range t).map fun j => [k - 1 - dist.getD j 0, j]).flatten
    have hplen : pref.length = 2 * t := by
      have hgo : ∀ m, (((List.range m).map fun j => [k - 1 - dist.getD j 0, j]).flatten).length = 2 * m := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]; simp; wr_omega
      exact hgo t
    have hdrop : (rec0.drop (2 * t)).length ≥ 2 := by rw [List.length_drop]; wr_omega
    have hd_eq : dist[t]'(by wr_omega) = dist.getD t 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_words
    sep_step -- d := mem[distPtr + t]
    sep_step -- mem[recPtr + t + t] := k - 1 - d
    sep_step -- mem[recPtr + t + t + 1] := t
    · have hnext : ((List.range (t + 1)).map fun j => [k - 1 - dist.getD j 0, j]).flatten =
          pref ++ [k - 1 - dist.getD t 0, t] := by
        rw [List.range_succ, List.map_append, List.flatten_append]; simp [pref]
      rw [hnext, hd_eq, show 2 * (t + 1) = 2 * t + 2 by wr_omega, ← List.drop_drop]
      have hset := list_set_two (xs := pref) (ys := rec0.drop (2 * t))
        (a := k - 1 - dist.getD t 0) (b := t) hdrop
      simpa only [hplen, show t + t = 2 * t by wr_omega, List.drop_drop, Nat.add_comm 2 (2 * t)] using hset
  · have hr_nil : rec0.drop (2 * k) = [] := by rw [List.drop_eq_nil_iff]; wr_omega
    rw [hr_nil, List.append_nil]
    have hU : Uniform 2 (postorderRecs k dist) := uniform_postorderRecs k dist
    have hB : ∀ r ∈ postorderRecs k dist, r.getD 0 0 < k := postorderRecs_keys_lt hk dist
    have hplen : (postorderRecs k dist).length = k := by simp [postorderRecs]
    sep_step from (k, 2, 0, postorderRecs k dist, sort0, cnt0)
    · wr_set S := countSortList k 0 (postorderRecs k dist)
      have hSlen : S.length = k := by rw [countSortList_length hB, hplen]
      have hSU : Uniform 2 S := countSortList_uniform hU hB
      have hSflat : S.flatten.length = 2 * k := by
        have := hSU.length_flatten; rw [hSlen] at this; wr_omega
      sep_for (fun i (uv : ℕ) =>
        ⟨[k, distPtr, recPtr, cntPtr, sortedPtr, outPtr, k, dv, 0, i, uv], i ≤ k,
         40 * (k - i) + 15,
         [Assn.list distPtr dist,
          Assn.list recPtr (postorderRecs k dist).flatten,
          Assn.list cntPtr (csOffList k 0 (postorderRecs k dist) 0),
          Assn.list sortedPtr S.flatten,
          Assn.list outPtr ((postorderList k dist).take i ++ out0.drop i)]⟩) with uv
      · have hflat_get : S.flatten[i + i + 1]'(by wr_omega) = (S[i]'(by wr_omega)).getD 1 0 := by
          have h1 := hSU.getElem_flatten (i := i) (t := 1) (by wr_omega) (by wr_omega) (by wr_omega)
          have hri : (S[i]'(by wr_omega)).length = 2 := hSU _ (List.getElem_mem (by wr_omega))
          rw [List.getD_eq_getElem _ _ (by wr_omega)]
          simpa [show i * 2 + 1 = i + i + 1 by wr_omega] using h1
        have hpo_take : (postorderList k dist).take (i + 1) =
            (postorderList k dist).take i ++ [(S[i]'(by wr_omega)).getD 1 0] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [postorderList_length hk]; exact hhi),
            Option.toList_some]
          simp [postorderList, S]
        have hpt_len : ((postorderList k dist).take i).length = i := by
          rw [List.length_take, postorderList_length hk]; wr_omega
        have hod : 0 < (out0.drop i).length := by rw [List.length_drop]; wr_omega
        sep_words
        sep_step; subst u
        sep_step -- mem[outPtr + i] := u
        · rcases hd : out0.drop i with _ | ⟨o0, or_⟩
          · rw [hd] at hod; simp at hod
          · have hdd : out0.drop (i + 1) = or_ := by rw [← List.drop_drop, hd]; rfl
            rw [hpo_take, hflat_get, hdd, List.set_append]
            simp [hpt_len]
      · have ht_all : (postorderList k dist).take k = postorderList k dist :=
          List.take_of_length_le (by rw [postorderList_length hk])
        have ho_nil : out0.drop k = [] := by rw [List.drop_eq_nil_iff]; wr_omega
        have hcs_len : (csOffList k 0 (postorderRecs k dist) 0).length = k :=
          length_csOffList k 0 (postorderRecs k dist) 0
        rw [ht_all, ho_nil, List.append_nil]
        sep_run
      · rw [hplen]; push_cast; wr_omega
  · unfold rocBuildPostorderCost countSortRecCost; push_cast; wr_omega

/-! ### Children CSR (`rocBuildChildren`) -/

/-- Directed parent-to-child pairs `(par[t], t)` for all non-root nodes `t < k`, `t ≠ root`. -/
def childrenPairs (par : List ℕ) (root k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter fun t => decide (t ≠ root)).map fun t => (par.getD t 0, t)

/-- Children adjacency list of each bag `u < k`. -/
def childrenFun (par : List ℕ) (root k : ℕ) : ℕ → List ℕ :=
  adjOf (childrenPairs par root k)

lemma length_childrenPairs {par : List ℕ} {root k : ℕ} (hroot : root < k) :
    (childrenPairs par root k).length = k - 1 := by
  unfold childrenPairs
  rw [List.length_map]
  have hnd : ((List.range k).filter fun t => decide (t ≠ root)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : ((List.range k).filter fun t => decide (t ≠ root)).toFinset = (Finset.range k).erase root := by
    ext x; simp [and_comm]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr hroot), Finset.card_range]

theorem mem_childrenFun_iff {par : List ℕ} {root k u c : ℕ} :
    c ∈ childrenFun par root k u ↔ c < k ∧ c ≠ root ∧ par.getD c 0 = u := by
  simp only [childrenFun, adjOf, childrenPairs, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨⟨t, ⟨ht, hne⟩, hEq⟩, hpu⟩, rfl⟩
    injection hEq with h1 h2; subst h1; subst h2
    exact ⟨ht, hne, hpu⟩
  · rintro ⟨hc, hne, hp⟩
    exact ⟨(par.getD c 0, c), ⟨⟨c, ⟨hc, hne⟩, rfl⟩, hp⟩, rfl⟩

theorem childrenFun_nodup (par : List ℕ) (root k u : ℕ) : (childrenFun par root k u).Nodup := by
  unfold childrenFun adjOf childrenPairs
  have h1 : (((List.range k).filter fun t => decide (t ≠ root)).map fun t => (par.getD t 0, t)).Nodup :=
    (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2
  have h2 := h1.filter (fun e => decide (e.1 = u))
  exact h2.map_on fun a ha b hb hEq => by
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hEq

/-- Build directed `(par[t], t)` pairs for `t ≠ root` and call `adjBuild` to construct children CSR. -/
wram_def rocBuildChildren (adjP : ℕ) (k, root, parPtr, pairPtr, h) {
  pos := 0
  for t in 0 .. k {
    if t == root {
      skip
    } else {
      pt := mem[parPtr + t]
      mem[pairPtr + pos + pos] := pt
      mem[pairPtr + pos + pos + 1] := t
      pos := pos + 1
    }
  }
  hEnd := adjP(pairPtr, k, pos, h)
  return hEnd
}

def rocBuildChildrenSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (k, root, par, p0, rem) args =>
    ⨆ (parPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
      ⌜args = [k, root, parPtr, pairPtr, h] ∧
        root < k ∧ par.length = k ∧
        (∀ t < k, par.getD t 0 < k) ∧
        p0.length = 2 * (k - 1) ∧
        parPtr + k < 2 ^ w ∧
        pairPtr + 2 * (k - 1) < 2 ^ w ∧
        h + (k + 1 + (k - 1)) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list parPtr par *
      Assn.list pairPtr p0 *
      Assn.tank h (k + 1 + (k - 1) + rem)
  post := fun (k, root, par, _, rem) args hEnd =>
    ⨆ (parPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
      ⌜args = [k, root, parPtr, pairPtr, h] ∧
        hEnd = h + (k + 1) + (k - 1)⌝ *
      Assn.list parPtr par *
      Assn.list pairPtr (edgeCells (childrenPairs par root k)) *
      Assn.adj h (h + k + 1) k (childrenFun par root k) *
      Assn.tank (h + (k + 1 + (k - 1))) rem

def rocBuildChildrenCost (k : ℕ) : ℕ := 260 * k + 150

theorem rocBuildChildren_meets {w : ℕ} {p : Program} {f adjP : ℕ}
    (hp : p.procs[f]? = some (rocBuildChildren adjP))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((rocBuildChildrenSpec w).withCost fun x _ => rocBuildChildrenCost x.1) := by
  sep_enter ⟨k, root, par, p0, rem⟩ with hroot hparlen hparlt hp0 hparW hpairW hhW hw4
  sep_step -- pos := 0
  sep_for (fun t (ptv : ℕ) =>
    let pref := ((List.range t).filter fun j => decide (j ≠ root)).map fun j => (par.getD j 0, j)
    ⟨[k, root, parPtr, pairPtr, h, pref.length, t, ptv, 0], t ≤ k,
     50 * (k - t) + adjBuildCost k (k - 1) + 40,
     [Assn.list parPtr par,
      Assn.list pairPtr (edgeCells pref ++ p0.drop (2 * pref.length)),
      Assn.tank h (k + 1 + (k - 1) + rem)]⟩) with ptv
  · wr_set pref := ((List.range t).filter fun j => decide (j ≠ root)).map fun j => (par.getD j 0, j)
    have hpref_le : pref.length ≤ k - 1 := by
      have hsub : pref <+: childrenPairs par root k := by
        unfold childrenPairs
        rcases range_prefix (show t ≤ k by wr_omega) with ⟨rest, hr⟩
        exact ⟨((rest.filter fun j => decide (j ≠ root)).map fun j => (par.getD j 0, j)),
          by rw [← List.map_append, ← List.filter_append, hr]⟩
      have := hsub.length_le; rw [length_childrenPairs hroot] at this; exact this
    sep_step with heq
    · have hnext : (((List.range (t + 1)).filter fun j => decide (j ≠ root)).map fun j => (par.getD j 0, j)) = pref := by
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        simp [heq, pref]
      sep_step -- skip
      · rw [hnext]
      · rw [hnext]
    · have hpref_lt : pref.length < k - 1 := by
        have hsub : pref ++ [(par.getD t 0, t)] <+: childrenPairs par root k := by
          unfold childrenPairs
          rcases range_prefix (show t + 1 ≤ k by wr_omega) with ⟨rest, hr⟩
          refine ⟨((rest.filter fun j => decide (j ≠ root)).map fun j => (par.getD j 0, j)), ?_⟩
          have h1 : (List.range t).filter (fun j => decide (j ≠ root)) ++ [t] =
              (List.range (t + 1)).filter (fun j => decide (j ≠ root)) := by
            rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]; simp [heq]
          rw [← hr, List.filter_append, List.map_append, ← h1, List.map_append, List.map_singleton,
            List.append_assoc]
        have := hsub.length_le; rw [length_childrenPairs hroot, List.length_append, List.length_singleton] at this
        wr_omega
      have hdrop : (p0.drop (2 * pref.length)).length ≥ 2 := by rw [List.length_drop]; wr_omega
      have hplen : (edgeCells pref).length = 2 * pref.length := by rw [length_edgeCells]; wr_omega
      have hpar_eq : par[t]'(by wr_omega) = par.getD t 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hnext : (((List.range (t + 1)).filter fun j => decide (j ≠ root)).map fun j => (par.getD j 0, j)) =
          pref ++ [(par.getD t 0, t)] := by
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        simp [heq, pref]
      sep_words
      sep_step -- pt := mem[parPtr + t]
      sep_step -- mem[pairPtr + pos + pos] := pt
      sep_step -- mem[pairPtr + pos + pos + 1] := t
      sep_step -- pos := pos + 1
      · rw [hnext, edgeCells_append, List.length_append, List.length_singleton, hpar_eq,
          show 2 * (pref.length + 1) = 2 * pref.length + 2 by wr_omega, ← List.drop_drop]
        have hset := list_set_two (xs := edgeCells pref) (ys := p0.drop (2 * pref.length))
          (a := par.getD t 0) (b := t) hdrop
        rw [hplen] at hset
        simpa only [show pref.length + pref.length = 2 * pref.length by wr_omega,
          List.drop_drop, Nat.add_comm 2 (2 * pref.length), edgeCells, List.flatMap_cons,
          List.flatMap_nil, List.append_nil] using hset
      · have hlen := congrArg List.length hnext
        simp only [List.length_map, List.length_append, List.length_singleton] at hlen
        simpa [pref] using hlen.symm
  · have hlen_c : (childrenPairs par root k).length = k - 1 := length_childrenPairs hroot
    have hfold_c : ((List.range k).filter fun j => decide (j ≠ root)).map (fun j => (par.getD j 0, j)) =
        childrenPairs par root k := rfl
    have hnil : p0.drop (2 * (childrenPairs par root k).length) = [] := by
      rw [List.drop_eq_nil_iff, hlen_c]; wr_omega
    rw [hfold_c, hnil, List.append_nil]
    have hlt_c : ∀ e ∈ childrenPairs par root k, e.1 < k := by
      intro e he
      simp only [childrenPairs, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
      rcases he with ⟨t, ⟨ht, _⟩, rfl⟩
      exact hparlt t ht
    sep_step from (k, childrenPairs par root k, rem)
    · sep_step -- return hEnd
      · rw [hlen_c]; wr_omega
  · unfold rocBuildChildrenCost adjBuildCost; push_cast; wr_omega

/-! ### Separator CSR (`rocBuildSeps`) -/

/-- Separator vertex list `S_u` at bag `u`: `X` at `root`, and `{v ∈ bags u | high[v] ≠ u}` at `u ≠ root`. -/
def sepFun (X : List ℕ) (root : ℕ) (high : List ℕ) (bags : ℕ → List ℕ) (u : ℕ) : List ℕ :=
  if u = root then X else adhVertsOfBag u high (bags u)

theorem sepFun_nodup {X : List ℕ} {root k : ℕ} {high : List ℕ} {bags : ℕ → List ℕ}
    (hXnd : X.Nodup) (hBnd : ∀ u < k, (bags u).Nodup) {u : ℕ} (hu : u < k) :
    (sepFun X root high bags u).Nodup := by
  unfold sepFun; split_ifs
  · exact hXnd
  · exact adhVertsOfBag_nodup (hBnd u hu)

theorem sepFun_root (X : List ℕ) (root : ℕ) (high : List ℕ) (bags : ℕ → List ℕ) :
    sepFun X root high bags root = X := by
  simp [sepFun]

theorem sepFun_nonroot_toFinset {G : Graph} {D : TreeDecomp} {X : List ℕ}
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {par high : List ℕ}
    (hpar : IsParentArray D r par)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    {u : Fin D.k} (hu : u ≠ r) :
    (sepFun X r.1 high (bagFun D) u.1).toFinset = D.bag u.1 ∩ D.bag (par.getD u.1 0) := by
  have hne : u.1 ≠ r.1 := fun h => hu (Fin.ext h)
  simp only [sepFun, ite_eq_right hne]
  ext v; simp only [List.mem_toFinset]
  exact mem_adhVertsOfBag_iff hD r hpar hhigh hu v

theorem sepFun_length_lt {G : Graph} {D : TreeDecomp} {X : List ℕ} {m : ℕ}
    (hL : D.IsLean G m) (r : Fin D.k) {par high : List ℕ}
    (hpar : IsParentArray D r par)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hL.1 r v hv).1)
    (hXnd : X.Nodup) (hXlt : X.length < m)
    (hBnd : ∀ u < D.k, (D.bags.getD u []).Nodup)
    (u : Fin D.k) :
    (sepFun X r.1 high (bagFun D) u.1).length < m := by
  by_cases hu : u = r
  · subst hu; rw [sepFun_root]; exact hXlt
  · have hnd := sepFun_nodup (root := r.1) (high := high) (k := D.k) (bags := bagFun D) hXnd hBnd u.2
    rw [← List.toFinset_card_of_nodup hnd, sepFun_nonroot_toFinset hL.1 r hpar hhigh hu]
    obtain ⟨hp_lt, hadj, _⟩ := hpar.2 u hu
    have hcard := hL.2.1 u ⟨par.getD u.1 0, hp_lt⟩ hadj.symm
    exact hcard

theorem start_sepFun_le (X : List ℕ) (root : ℕ) (high : List ℕ) (bags : ℕ → List ℕ) (k : ℕ) :
    start (sepFun X root high bags) k ≤ X.length + start bags k := by
  induction k with
  | zero => simp [start]
  | succ k ih =>
    rw [start_succ, start_succ]
    by_cases heq : k = root
    · subst heq
      rw [sepFun_root]
      have h1 : ∀ j ≤ k, start (sepFun X k high bags) j ≤ start bags j := by
        intro j hj; induction j with
        | zero => simp [start]
        | succ j ihj =>
          rw [start_succ, start_succ]
          have hne : j ≠ k := by wr_omega
          have hsf : sepFun X k high bags j = adhVertsOfBag j high (bags j) := by
            simp [sepFun, hne]
          rw [hsf]
          have := length_adhVertsOfBag_le j high (bags j)
          have := ihj (by wr_omega); wr_omega
      have := h1 k le_rfl; wr_omega
    · have hsf : sepFun X root high bags k = adhVertsOfBag k high (bags k) := by
        simp [sepFun, heq]
      rw [hsf]
      have := length_adhVertsOfBag_le k high (bags k); wr_omega

/-- Copy vertices `v ∈ bvPtr[lo .. hi)` with `highPtr[v] ≠ u` into `dst + pos`, returning new `pos`. -/
wram_def rocFilterAdh (bvPtr, lo, hi, u, highPtr, dst, pos) {
  len := hi - lo
  for j in 0 .. len {
    v := mem[bvPtr + lo + j]
    hv := mem[highPtr + v]
    if hv == u {
      skip
    } else {
      mem[dst + pos] := v
      pos := pos + 1
    }
  }
  return pos
}

def rocFilterAdhSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (bv, lo, hi, u, high, ys, pos0) args => ⨆ (bvPtr : ℕ) (highPtr : ℕ) (dst : ℕ),
    ⌜args = [bvPtr, lo, hi, u, highPtr, dst, pos0] ∧
      lo ≤ hi ∧ hi ≤ bv.length ∧
      (∀ j, lo ≤ j → j < hi → bv.getD j 0 < high.length) ∧
      hi - lo ≤ ys.length ∧
      bvPtr + bv.length < 2 ^ w ∧
      highPtr + high.length < 2 ^ w ∧
      dst + pos0 + ys.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list bvPtr bv * Assn.list highPtr high * Assn.list (dst + pos0) ys
  post := fun (bv, lo, hi, u, high, ys, pos0) args r => ⨆ (bvPtr : ℕ) (highPtr : ℕ) (dst : ℕ),
    let res := adhVertsOfBag u high ((bv.drop lo).take (hi - lo))
    ⌜args = [bvPtr, lo, hi, u, highPtr, dst, pos0] ∧ r = pos0 + res.length⌝ *
    Assn.list bvPtr bv * Assn.list highPtr high *
    Assn.list (dst + pos0) (res ++ ys.drop res.length)

theorem rocFilterAdh_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocFilterAdh) :
    Meets w p f ((rocFilterAdhSpec w).withCost fun x _ => 60 * (x.2.2.1 - x.2.1) + 30) := by
  sep_enter ⟨bv, lo, hi, u, high, ys, pos0⟩ with hlo hhi hvlt hys hbvW hhW hdW hw1
  wr_set seg := (bv.drop lo).take (hi - lo)
  have hseg_len : seg.length = hi - lo := by simp [seg]; wr_omega
  sep_step -- len := hi - lo
  sep_for (fun j (st : ℕ × ℕ) =>
    let pref := adhVertsOfBag u high (seg.take j)
    ⟨[bvPtr, lo, hi, u, highPtr, dst, pos0 + pref.length, hi - lo, j, st.1, st.2], j ≤ hi - lo,
     50 * (hi - lo - j) + 5,
     [Assn.list bvPtr bv, Assn.list highPtr high,
      Assn.list (dst + pos0) (pref ++ ys.drop pref.length)]⟩) with ⟨vv, hvv⟩
  · wr_set pref := adhVertsOfBag u high (seg.take j)
    have hpref_le : pref.length ≤ j := by
      change (adhVertsOfBag u high (seg.take j)).length ≤ j
      have := length_adhVertsOfBag_le u high (seg.take j); rw [List.length_take] at this; wr_omega
    have hj_bv : lo + j < bv.length := by wr_omega
    have hseg_j : seg[j]'(by wr_omega) = bv[lo + j]'hj_bv := by simp [seg]
    have hv_h : bv[lo + j]'hj_bv < high.length := by
      have := hvlt (lo + j) (by wr_omega) (by wr_omega)
      rwa [List.getD_eq_getElem _ _ hj_bv] at this
    have htake_s : seg.take (j + 1) = seg.take j ++ [bv[lo + j]'hj_bv] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by wr_omega), Option.toList_some, hseg_j]
    have hh_get : high[bv[lo + j]'hj_bv]'hv_h = high.getD (bv[lo + j]'hj_bv) 0 :=
      (List.getD_eq_getElem _ _ hv_h).symm
    sep_words
    sep_step; subst v
    sep_step; subst hv
    sep_step with heq
    · have hadh_succ : adhVertsOfBag u high (seg.take (j + 1)) = pref := by
        rw [htake_s, adhVertsOfBag_append, adhVertsOfBag_singleton, ← hh_get, ite_eq_left heq, List.append_nil]
      sep_step -- skip
      · rw [hadh_succ]
      · rw [hadh_succ]
    · have hadh_succ : adhVertsOfBag u high (seg.take (j + 1)) = pref ++ [bv[lo + j]'hj_bv] := by
        rw [htake_s, adhVertsOfBag_append, adhVertsOfBag_singleton, ← hh_get, ite_eq_right heq]
      have hdrop_pos : 0 < (ys.drop pref.length).length := by rw [List.length_drop]; wr_omega
      have hys_upd : (pref ++ ys.drop pref.length).set pref.length (bv[lo + j]'hj_bv) =
          (pref ++ [bv[lo + j]'hj_bv]) ++ ys.drop (pref.length + 1) := by
        rcases hd : ys.drop pref.length with _ | ⟨y0, yr⟩
        · rw [hd] at hdrop_pos; simp at hdrop_pos
        · have hdd : ys.drop (pref.length + 1) = yr := by rw [← List.drop_drop, hd]; rfl
          rw [hdd, List.set_append]; simp
      sep_step -- mem[dst + pos] := v
      sep_step -- pos := pos + 1
      · rw [hadh_succ, List.length_append, List.length_singleton]
        simpa only [show dst + (pos0 + pref.length) - (dst + pos0) = pref.length by wr_omega] using hys_upd
      · rw [hadh_succ, List.length_append, List.length_singleton]; wr_omega
  · rw [show seg.take (hi - lo) = seg by rw [List.take_of_length_le]; wr_omega]
    sep_run

/-- Build separator CSR `(sepOffPtr, sepVertsPtr)` for `sepFun X root high bags`. -/
wram_def rocBuildSeps (copyP filtP : ℕ) (k, root, xPtr, a, boPtr, bvPtr, highPtr, sepOffPtr, sepVertsPtr) {
  pos := 0
  for u in 0 .. k {
    mem[sepOffPtr + u] := pos
    if u == root {
      x := copyP(xPtr, 0, sepVertsPtr, pos, a)
      pos := pos + a
    } else {
      lo := mem[boPtr + u]
      hi := mem[boPtr + u + 1]
      pos := filtP(bvPtr, lo, hi, u, highPtr, sepVertsPtr, pos)
      skip
    }
  }
  mem[sepOffPtr + k] := pos
  return pos
}

def rocBuildSepsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × (ℕ → List ℕ) × List ℕ × List ℕ × List ℕ) where
  pre := fun (k, root, X, bags, high, so0, sv0) args =>
    ⨆ (xPtr : ℕ) (boPtr : ℕ) (bvPtr : ℕ) (highPtr : ℕ) (soPtr : ℕ) (svPtr : ℕ),
      ⌜args = [k, root, xPtr, X.length, boPtr, bvPtr, highPtr, soPtr, svPtr] ∧
        (∀ u < k, ∀ v ∈ bags u, v < high.length) ∧
        so0.length = k + 1 ∧
        X.length + start bags k ≤ sv0.length ∧
        xPtr + X.length < 2 ^ w ∧
        boPtr + (k + 1) < 2 ^ w ∧
        bvPtr + start bags k < 2 ^ w ∧
        highPtr + high.length < 2 ^ w ∧
        soPtr + (k + 1) < 2 ^ w ∧
        svPtr + sv0.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list xPtr X *
      Assn.adj boPtr bvPtr k bags *
      Assn.list highPtr high *
      Assn.list soPtr so0 *
      Assn.list svPtr sv0
  post := fun (k, root, X, bags, high, _, sv0) args r =>
    let sf := sepFun X root high bags
    ⨆ (xPtr : ℕ) (boPtr : ℕ) (bvPtr : ℕ) (highPtr : ℕ) (soPtr : ℕ) (svPtr : ℕ),
      ⌜args = [k, root, xPtr, X.length, boPtr, bvPtr, highPtr, soPtr, svPtr] ∧
        r = start sf k⌝ *
      Assn.list xPtr X *
      Assn.adj boPtr bvPtr k bags *
      Assn.list highPtr high *
      Assn.adj soPtr svPtr k sf *
      Assn.list (svPtr + start sf k) (sv0.drop (start sf k))

def rocBuildSepsCost (k a bTot : ℕ) : ℕ := 100 * k + 30 * a + 70 * bTot + 100

theorem rocBuildSeps_meets {w : ℕ} {p : Program} {f copyP filtP : ℕ}
    (hp : p.procs[f]? = some (rocBuildSeps copyP filtP))
    (hcopy : Meets w p copyP ((copySliceSpec w).withCost fun x _ => 21 * x.2.2.2.2 + 15))
    (hfilt : Meets w p filtP ((rocFilterAdhSpec w).withCost fun x _ => 60 * (x.2.2.1 - x.2.1) + 30)) :
    Meets w p f ((rocBuildSepsSpec w).withCost fun x _ =>
      rocBuildSepsCost x.1 x.2.2.1.length (start x.2.2.2.1 x.1)) := by
  sep_enter ⟨k, root, X, bags, high, so0, sv0⟩ with hblt hso0 hsv0 hxW hboW hbvW hhW hsoW hsvW hw4
  wr_set sf := sepFun X root high bags
  sep_apply (adj_eq boPtr bvPtr k bags).symm
  sep_step -- pos := 0
  sep_for (fun u (st : ℕ × ℕ × ℕ) =>
    let pos := start sf u
    let soCur := (List.range u).map (start sf) ++ so0.drop u
    let svCur := targets u sf ++ sv0.drop pos
    ⟨[k, root, xPtr, X.length, boPtr, bvPtr, highPtr, soPtr, svPtr, pos, u, st.1, st.2.1, st.2.2],
     u ≤ k,
     85 * (k - u) + (if u ≤ root then 25 * X.length + 25 else 0) + 65 * (start bags k - start bags u) + 30,
     [Assn.list xPtr X,
      Assn.list boPtr (offsets k bags),
      Assn.list bvPtr (targets k bags),
      Assn.list highPtr high,
      Assn.list soPtr soCur,
      Assn.list svPtr svCur]⟩) with ⟨xv, lov, hiv⟩
  · wr_set pos := start sf u
    wr_set soCur := (List.range u).map (start sf) ++ so0.drop u
    wr_set svCur := targets u sf ++ sv0.drop pos
    have hpos_le : pos ≤ X.length + start bags u := start_sepFun_le X root high bags u
    have hpos_le_k : pos ≤ X.length + start bags k :=
      le_trans hpos_le (Nat.add_le_add_left (start_mono bags (by wr_omega)) _)
    have hso_len : soCur.length = k + 1 := by
      simp only [soCur, List.length_append, List.length_map, List.length_range, List.length_drop]; wr_omega
    have hso_set : soCur.set u pos = (List.range (u + 1)).map (start sf) ++ so0.drop (u + 1) := by
      have hlen : ((List.range u).map (start sf)).length = u := by simp
      have hdp : 0 < (so0.drop u).length := by rw [List.length_drop]; wr_omega
      rcases hbd : so0.drop u with _ | ⟨s0, sr⟩
      · rw [hbd] at hdp; simp at hdp
      · have hdd : so0.drop (u + 1) = sr := by rw [← List.drop_drop, hbd]; rfl
        simp only [soCur, hbd, List.range_succ, List.map_append, List.map_singleton,
          List.append_assoc, List.singleton_append, hdd, List.set_append, hlen, lt_irrefl,
          ↓reduceIte, Nat.sub_self, List.set_cons_zero]
        rfl
    sep_step -- mem[soPtr + u] := pos
    sep_step with hur
    · -- u = root
      have hsf_u : sf u = X := by simp [sf, sepFun, hur]
      have hpos_le_u : pos ≤ start bags u := by
        have h1 : ∀ j ≤ u, start sf j ≤ start bags j := by
          intro j hj; induction j with
          | zero => simp [start]
          | succ j ihj =>
            rw [start_succ, start_succ]
            have hne : j ≠ root := by wr_omega
            have hsfj : sf j = adhVertsOfBag j high (bags j) := by simp [sf, sepFun, hne]
            rw [hsfj]
            have := length_adhVertsOfBag_le j high (bags j)
            have := ihj (by wr_omega); wr_omega
        exact h1 u le_rfl
      have hsv_len : svCur.length = sv0.length := by
        simp only [svCur, List.length_append, length_targets, List.length_drop]; wr_omega
      have hpos_x_le : pos + X.length ≤ sv0.length := by
        have := start_mono bags (show u ≤ k by wr_omega); wr_omega
      sep_step from (X, svCur, 0, pos, X.length)
      · have hsv_copied : svCur.take pos ++ ((X.drop 0).take X.length ++ svCur.drop (pos + X.length)) =
            targets (u + 1) sf ++ sv0.drop (start sf (u + 1)) := by
          have hlen_t : (targets u sf).length = pos := length_targets u sf
          have ht1 : svCur.take pos = targets u sf := by
            simp only [svCur, List.take_append_of_le_length (le_of_eq hlen_t.symm),
              List.take_of_length_le (le_of_eq hlen_t)]
          have hd1 : svCur.drop (pos + X.length) = sv0.drop (pos + X.length) := by
            rw [show svCur = targets u sf ++ sv0.drop pos from rfl,
              List.drop_append, hlen_t, List.drop_eq_nil_of_le (by wr_omega), List.nil_append,
              Nat.add_sub_cancel_left, List.drop_drop, Nat.add_comm]
          rw [ht1, hd1, List.drop_zero, List.take_length, targets_take_succ, hsf_u, start_succ, hsf_u,
            List.append_assoc]
        sep_apply (congrArg (Assn.list svPtr) hsv_copied)
        sep_step -- pos := pos + a
        · have hbm := start_mono bags (show u ≤ u + 1 by wr_omega)
          split_ifs <;> push_cast <;> wr_omega
        · rw [start_succ, hsf_u]
    · -- u ≠ root
      have hsf_u : sf u = adhVertsOfBag u high (bags u) := by simp [sf, sepFun, hur]
      have hbo_len : (offsets k bags).length = k + 1 := length_offsets k bags
      have hlo_eq : (offsets k bags)[u]'(by wr_omega) = start bags u := by simp [offsets]
      have hhi_eq : (offsets k bags)[u + 1]'(by wr_omega) = start bags (u + 1) := by simp [offsets]
      have hst_le : start bags (u + 1) ≤ start bags k := start_mono bags (by wr_omega)
      have hsv_split : Assn.list svPtr svCur =
          Assn.list svPtr (targets u sf) * Assn.list (svPtr + pos) (sv0.drop pos) := by
        simp only [svCur, Assn.list_append, length_targets]; rfl
      have hbv_lt : ∀ j, start bags u ≤ j → j < start bags (u + 1) →
          (targets k bags).getD j 0 < high.length := by
        intro j hj1 hj2
        have hmem : (targets k bags).getD j 0 ∈ bags u := by
          have hsl := targets_slice_eq (k := k) (bags := bags) hhi
          have hj' : j - start bags u < (bags u).length := by rw [start_succ] at hj2; wr_omega
          have hget : (bags u)[j - start bags u]'hj' ∈ bags u := List.getElem_mem hj'
          have hval : (targets k bags).getD j 0 = (bags u)[j - start bags u]'hj' := by
            rw [List.getD_eq_getElem _ _ (by rw [length_targets]; wr_omega)]
            have h1 := congrArg (fun l => l[j - start bags u]?) hsl
            rw [List.getElem?_eq_getElem hj',
              List.getElem?_eq_getElem (by rw [hsl]; exact hj')] at h1
            have h2 := Option.some.inj h1
            simpa only [List.getElem_take, List.getElem_drop,
              show start bags u + (j - start bags u) = j by wr_omega] using h2
          rw [hval]; exact hget
        exact hblt u hhi _ hmem
      have hdrop_ge : start bags (u + 1) - start bags u ≤ (sv0.drop pos).length := by
        rw [List.length_drop, start_succ, Nat.add_sub_cancel_left]
        have := start_mono bags (show u + 1 ≤ k by wr_omega); rw [start_succ] at this; wr_omega
      sep_words
      sep_step; subst lo; rw [hlo_eq]
      sep_step; subst hi; rw [hhi_eq]
      sep_apply hsv_split
      sep_step from (targets k bags, start bags u, start bags (u + 1), u, high, sv0.drop pos, pos)
      · subst pos
        rw [targets_slice_eq (k := k) (bags := bags) hhi]
        have hsv_join : Assn.list svPtr (targets u sf) *
            Assn.list (svPtr + start sf u)
              (adhVertsOfBag u high (bags u) ++ (sv0.drop (start sf u)).drop (adhVertsOfBag u high (bags u)).length) =
            Assn.list svPtr (targets (u + 1) sf ++ sv0.drop (start sf (u + 1))) := by
          rw [targets_take_succ, hsf_u, start_succ, hsf_u, List.drop_drop, List.append_assoc]
          conv_rhs => rw [Assn.list_append, length_targets]
        sep_apply hsv_join
        sep_step -- skip
        · rw [start_succ]; split_ifs <;> push_cast <;> wr_omega
        · rw [hpos_1, targets_slice_eq (k := k) (bags := bags) hhi, start_succ, hsf_u]
      · rw [start_succ]; wr_omega
      · rw [length_targets]; exact hst_le
      · rw [length_targets]; wr_omega
  · have hso_len_fin : ((List.range k).map (start sf) ++ so0.drop k).length = k + 1 := by
      simp only [List.length_append, List.length_map, List.length_range, List.length_drop]; wr_omega
    have hso_fin : ((List.range k).map (start sf) ++ so0.drop k).set k (start sf k) = offsets k sf := by
      have hlen : ((List.range k).map (start sf)).length = k := by simp
      have hdp : (so0.drop k).length = 1 := by rw [List.length_drop]; wr_omega
      rcases hbd : so0.drop k with _ | ⟨s0, _ | ⟨_, _⟩⟩
      · simp [hbd] at hdp
      · rw [offsets_take_step, List.set_append]; simp [hlen]
      · simp [hbd] at hdp
    have hsv_split : Assn.list svPtr (targets k sf ++ sv0.drop (start sf k)) =
        Assn.list svPtr (targets k sf) * Assn.list (svPtr + start sf k) (sv0.drop (start sf k)) := by
      rw [Assn.list_append, length_targets]
    sep_step -- mem[sepOffPtr + k] := pos
    sep_apply (congrArg (Assn.list soPtr) hso_fin)
    sep_apply hsv_split
    sep_apply (adj_eq boPtr bvPtr k bags)
    sep_apply (adj_eq soPtr svPtr k sf)
    sep_step -- return pos
  · unfold rocBuildSepsCost; split_ifs <;> push_cast <;> wr_omega

/-! ### Owned original-edge CSR (`rocBuildOwnedEdges`) -/

/-- Owner bag of an edge `e`: the deeper of the highest bags of `e.1` and `e.2`. -/
def rocEdgeOwner (dist high : List ℕ) (e : ℕ × ℕ) : ℕ :=
  let ha := high.getD e.1 0
  let hb := high.getD e.2 0
  if dist.getD ha 0 < dist.getD hb 0 then hb else ha

/-- Directed pairs `(owner(e_j), j)` for `j = 0, …, G.m - 1`. -/
def ownedEdgePairs (G : Graph) (dist high : List ℕ) : List (ℕ × ℕ) :=
  (List.range G.m).map fun j => (rocEdgeOwner dist high (G.edges.getD j (0, 0)), j)

/-- Original edge identifiers owned by bag `u`. -/
def ownedEdgeIdsFun (G : Graph) (dist high : List ℕ) : ℕ → List ℕ :=
  adjOf (ownedEdgePairs G dist high)

lemma length_ownedEdgePairs (G : Graph) (dist high : List ℕ) :
    (ownedEdgePairs G dist high).length = G.m := by
  simp [ownedEdgePairs]

theorem mem_ownedEdgeIdsFun_iff {G : Graph} {dist high : List ℕ} {u j : ℕ} :
    j ∈ ownedEdgeIdsFun G dist high u ↔
      j < G.m ∧ rocEdgeOwner dist high (G.edges.getD j (0, 0)) = u := by
  simp only [ownedEdgeIdsFun, adjOf, ownedEdgePairs, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨⟨i, hi, hEq⟩, hpu⟩, rfl⟩
    injection hEq with h1 h2; subst h1; subst h2
    exact ⟨hi, hpu⟩
  · rintro ⟨hj, hown⟩
    exact ⟨(rocEdgeOwner dist high (G.edges.getD j (0, 0)), j), ⟨⟨j, hj, rfl⟩, hown⟩, rfl⟩

theorem ownedEdgeIdsFun_nodup (G : Graph) (dist high : List ℕ) (u : ℕ) :
    (ownedEdgeIdsFun G dist high u).Nodup := by
  unfold ownedEdgeIdsFun adjOf ownedEdgePairs
  have h1 : ((List.range G.m).map fun j => (rocEdgeOwner dist high (G.edges.getD j (0, 0)), j)).Nodup :=
    List.nodup_range.map fun _ _ h => (Prod.mk.inj h).2
  have h2 := h1.filter (fun e => decide (e.1 = u))
  exact h2.map_on fun a ha b hb hEq => by
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) hEq

/-- Both endpoints of edge `j` belong to its owner bag `rocEdgeOwner dist high (G.edges[j])`. -/
theorem rocEdgeOwner_mem_bag {G : Graph} {D : TreeDecomp} (hG : G.IsValid)
    (hD : D.IsTreeDecomposition G) (r : Fin D.k) {dist high : List ℕ}
    (hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t)
    (hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD r v hv).1)
    {j : ℕ} (hj : j < G.m) :
    let e := G.edges.getD j (0, 0)
    let own := rocEdgeOwner dist high e
    own < D.k ∧ e.1 ∈ D.bag own ∧ e.2 ∈ D.bag own := by
  have hmem_e : G.edges.getD j (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨h1, h2⟩ := hG _ hmem_e
  wr_set e := G.edges.getD j (0, 0)
  have hha : high.getD e.1 0 = (highestBag hD r e.1 h1).1 := hhigh e.1 h1
  have hhb : high.getD e.2 0 = (highestBag hD r e.2 h2).1 := hhigh e.2 h2
  have hda : dist.getD (high.getD e.1 0) 0 = D.tree.dist r (highestBag hD r e.1 h1) := by
    rw [hha]; exact hdist _
  have hdb : dist.getD (high.getD e.2 0) 0 = D.tree.dist r (highestBag hD r e.2 h2) := by
    rw [hhb]; exact hdist _
  obtain ⟨t_cov, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 e hmem_e
  have hanc1 : highestBag hD r e.1 h1 ∈ (treePath hD.2.2.1 r t_cov).support :=
    highestBag_isAncestor hD r h1 ht1
  have hanc2 : highestBag hD r e.2 h2 ∈ (treePath hD.2.2.1 r t_cov).support :=
    highestBag_isAncestor hD r h2 ht2
  unfold rocEdgeOwner; dsimp only
  rw [hda, hdb, hha, hhb]
  split_ifs with hlt
  · refine ⟨(highestBag hD r e.2 h2).2, ?_, highestBag_mem hD r h2⟩
    have hmid : highestBag hD r e.2 h2 ∈
        (treePath hD.2.2.1 (highestBag hD r e.1 h1) t_cov).support := by
      have hsp := treePath_split hD.2.2.1 hanc1
      have hmem_sp : highestBag hD r e.2 h2 ∈
          ((treePath hD.2.2.1 r (highestBag hD r e.1 h1)).append
            (treePath hD.2.2.1 (highestBag hD r e.1 h1) t_cov)).support := by
        rw [hsp]; exact hanc2
      rw [SimpleGraph.Walk.mem_support_append_iff] at hmem_sp
      rcases hmem_sp with hpre | hsuf
      · exfalso; have := dist_le_of_mem_treePath hD.2.2.1 hpre; wr_omega
      · exact hsuf
    exact treePath_subset_of_connected_induce hD.2.2.1 (hD.2.2.2.2.2.2.2 e.1 h1)
      (highestBag_mem hD r h1) ht1 _ hmid
  · refine ⟨(highestBag hD r e.1 h1).2, highestBag_mem hD r h1, ?_⟩
    have hmid : highestBag hD r e.1 h1 ∈
        (treePath hD.2.2.1 (highestBag hD r e.2 h2) t_cov).support := by
      have hsp := treePath_split hD.2.2.1 hanc2
      have hmem_sp : highestBag hD r e.1 h1 ∈
          ((treePath hD.2.2.1 r (highestBag hD r e.2 h2)).append
            (treePath hD.2.2.1 (highestBag hD r e.2 h2) t_cov)).support := by
        rw [hsp]; exact hanc1
      rw [SimpleGraph.Walk.mem_support_append_iff] at hmem_sp
      rcases hmem_sp with hpre | hsuf
      · have hle := dist_le_of_mem_treePath hD.2.2.1 hpre
        have heq := eq_of_mem_treePath_of_dist_ge hD.2.2.1 hpre (by wr_omega)
        rw [heq]; exact SimpleGraph.Walk.start_mem_support _
      · exact hsuf
    exact treePath_subset_of_connected_induce hD.2.2.1 (hD.2.2.2.2.2.2.2 e.2 h2)
      (highestBag_mem hD r h2) ht2 _ hmid

/-- Build `(owner(e_j), j)` pairs for all `j < G.m` and call `adjBuild` to construct owned-edge CSR. -/
wram_def rocBuildOwnedEdges (adjP : ℕ) (gPtr, k, distPtr, highPtr, pairPtr, h) {
  m := mem[gPtr + 1]
  for j in 0 .. m {
    a := mem[gPtr + 2 + j + j]
    b := mem[gPtr + 2 + j + j + 1]
    ha := mem[highPtr + a]
    hb := mem[highPtr + b]
    da := mem[distPtr + ha]
    db := mem[distPtr + hb]
    if da < db {
      own := hb
    } else {
      own := ha
    }
    mem[pairPtr + j + j] := own
    mem[pairPtr + j + j + 1] := j
  }
  hEnd := adjP(pairPtr, k, m, h)
  return hEnd
}

def rocBuildOwnedEdgesSpec (w : ℕ) : Spec (Graph × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (G, k, dist, high, p0, rem) args =>
    ⨆ (gPtr : ℕ) (distPtr : ℕ) (highPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
      ⌜args = [gPtr, k, distPtr, highPtr, pairPtr, h] ∧
        G.IsValid ∧ dist.length = k ∧ high.length = G.n ∧
        (∀ v < G.n, high.getD v 0 < k) ∧
        p0.length = 2 * G.m ∧
        gPtr + G.encode.length < 2 ^ w ∧
        distPtr + k < 2 ^ w ∧
        highPtr + G.n < 2 ^ w ∧
        pairPtr + 2 * G.m < 2 ^ w ∧
        h + (k + 1 + G.m) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list gPtr G.encode *
      Assn.list distPtr dist *
      Assn.list highPtr high *
      Assn.list pairPtr p0 *
      Assn.tank h (k + 1 + G.m + rem)
  post := fun (G, k, dist, high, _, rem) args hEnd =>
    ⨆ (gPtr : ℕ) (distPtr : ℕ) (highPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
      ⌜args = [gPtr, k, distPtr, highPtr, pairPtr, h] ∧
        hEnd = h + (k + 1) + G.m⌝ *
      Assn.list gPtr G.encode *
      Assn.list distPtr dist *
      Assn.list highPtr high *
      Assn.list pairPtr (edgeCells (ownedEdgePairs G dist high)) *
      Assn.adj h (h + k + 1) k (ownedEdgeIdsFun G dist high) *
      Assn.tank (h + (k + 1 + G.m)) rem

def rocBuildOwnedEdgesCost (k m : ℕ) : ℕ := 200 * k + 350 * m + 200

theorem rocBuildOwnedEdges_meets {w : ℕ} {p : Program} {f adjP : ℕ}
    (hp : p.procs[f]? = some (rocBuildOwnedEdges adjP))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p f ((rocBuildOwnedEdgesSpec w).withCost fun x _ =>
      rocBuildOwnedEdgesCost x.2.1 x.1.m) := by
  sep_enter ⟨G, k, dist, high, p0, rem⟩ with hG hdl hhl hhlt hp0 hgW hdW hhW hpairW htW hw4
  have hg_enc : G.encode = G.n :: G.m :: edgeCells G.edges := graph_encode_eq G
  have hsplit_g : Assn.list gPtr G.encode =
      (gPtr ↦ G.n) * (gPtr + 1 ↦ G.m) * Assn.list (gPtr + 2) (edgeCells G.edges) := by
    rw [hg_enc]; simp only [Assn.list_cons, mul_assoc]
  sep_apply hsplit_g
  sep_step -- m := mem[gPtr + 1]
  sep_for (fun j (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let pref := (ownedEdgePairs G dist high).take j
    ⟨[gPtr, k, distPtr, highPtr, pairPtr, h, G.m, j,
      st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2, 0], j ≤ G.m,
     95 * (G.m - j) + adjBuildCost k G.m + 40,
     [gPtr ↦ G.n, gPtr + 1 ↦ G.m, Assn.list (gPtr + 2) (edgeCells G.edges),
      Assn.list distPtr dist, Assn.list highPtr high,
      Assn.list pairPtr (edgeCells pref ++ p0.drop (2 * j)),
      Assn.tank h (k + 1 + G.m + rem)]⟩) with ⟨av, bv, hav, hbv, dav, dbv, ownv⟩
  · wr_set pref := (ownedEdgePairs G dist high).take j
    have hplen : (edgeCells pref).length = 2 * j := by
      rw [length_edgeCells, List.length_take, length_ownedEdgePairs, Nat.min_eq_left (by wr_omega)]; wr_omega
    have hdrop : (p0.drop (2 * j)).length ≥ 2 := by rw [List.length_drop]; wr_omega
    have hed_len : (edgeCells G.edges).length = 2 * G.m := by rw [length_edgeCells]; unfold Graph.m; wr_omega
    have ha_get : (edgeCells G.edges)[j + j]'(by wr_omega) = (G.edges.getD j (0, 0)).1 := by
      have := (edgeCells_getD (E := G.edges) hhi).1
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hb_get : (edgeCells G.edges)[j + j + 1]'(by wr_omega) = (G.edges.getD j (0, 0)).2 := by
      have := (edgeCells_getD (E := G.edges) hhi).2
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hmem_e : G.edges.getD j (0, 0) ∈ G.edges := by
      rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
    obtain ⟨ha_lt, hb_lt⟩ := hG _ hmem_e
    have hha_eq : high[(G.edges.getD j (0, 0)).1]'(by wr_omega) = high.getD (G.edges.getD j (0, 0)).1 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hhb_eq : high[(G.edges.getD j (0, 0)).2]'(by wr_omega) = high.getD (G.edges.getD j (0, 0)).2 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hha_lt : high.getD (G.edges.getD j (0, 0)).1 0 < k := hhlt _ ha_lt
    have hhb_lt : high.getD (G.edges.getD j (0, 0)).2 0 < k := hhlt _ hb_lt
    have hda_eq : dist[high.getD (G.edges.getD j (0, 0)).1 0]'(by wr_omega) =
        dist.getD (high.getD (G.edges.getD j (0, 0)).1 0) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hdb_eq : dist[high.getD (G.edges.getD j (0, 0)).2 0]'(by wr_omega) =
        dist.getD (high.getD (G.edges.getD j (0, 0)).2 0) 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have htake_s : (ownedEdgePairs G dist high).take (j + 1) =
        pref ++ [(rocEdgeOwner dist high (G.edges.getD j (0, 0)), j)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [length_ownedEdgePairs]; exact hhi),
        Option.toList_some]; simp [ownedEdgePairs, pref]
    sep_words
    sep_step; subst a; rw [ha_get]
    sep_step; subst b; rw [hb_get]
    sep_step; subst ha; rw [hha_eq]
    sep_step; subst hb; rw [hhb_eq]
    sep_step; subst da; rw [hda_eq]
    sep_step; subst db; rw [hdb_eq]
    sep_step with hlt
    · have hown : rocEdgeOwner dist high (G.edges.getD j (0, 0)) = high.getD (G.edges.getD j (0, 0)).2 0 := by
        unfold rocEdgeOwner; dsimp only; rw [ite_eq_left hlt]
      sep_step; subst own -- own := hb
      sep_step -- mem[pairPtr + j + j] := own
      sep_step -- mem[pairPtr + j + j + 1] := j
      · rw [htake_s, edgeCells_append, hown, show 2 * (j + 1) = 2 * j + 2 by wr_omega, ← List.drop_drop]
        have hset := list_set_two (xs := edgeCells pref) (ys := p0.drop (2 * j))
          (a := high.getD (G.edges.getD j (0, 0)).2 0) (b := j) hdrop
        rw [hplen] at hset
        simpa only [show j + j = 2 * j by wr_omega, List.drop_drop, Nat.add_comm 2 (2 * j),
          edgeCells, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hset
    · have hown : rocEdgeOwner dist high (G.edges.getD j (0, 0)) = high.getD (G.edges.getD j (0, 0)).1 0 := by
        unfold rocEdgeOwner; dsimp only; rw [ite_eq_right (by wr_omega)]
      sep_step; subst own -- own := ha
      sep_step -- mem[pairPtr + j + j] := own
      sep_step -- mem[pairPtr + j + j + 1] := j
      · rw [htake_s, edgeCells_append, hown, show 2 * (j + 1) = 2 * j + 2 by wr_omega, ← List.drop_drop]
        have hset := list_set_two (xs := edgeCells pref) (ys := p0.drop (2 * j))
          (a := high.getD (G.edges.getD j (0, 0)).1 0) (b := j) hdrop
        rw [hplen] at hset
        simpa only [show j + j = 2 * j by wr_omega, List.drop_drop, Nat.add_comm 2 (2 * j),
          edgeCells, List.flatMap_cons, List.flatMap_nil, List.append_nil] using hset
  · have htake_all : (ownedEdgePairs G dist high).take G.m = ownedEdgePairs G dist high := by
      rw [List.take_of_length_le (by rw [length_ownedEdgePairs])]
    have hnil : p0.drop (2 * G.m) = [] := by rw [List.drop_eq_nil_iff]; wr_omega
    rw [htake_all, hnil, List.append_nil]
    have hlt_o : ∀ e ∈ ownedEdgePairs G dist high, e.1 < k := by
      intro e he
      simp only [ownedEdgePairs, List.mem_map, List.mem_range] at he
      rcases he with ⟨j, hj, rfl⟩
      have hmem_e : G.edges.getD j (0, 0) ∈ G.edges := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      obtain ⟨h1, h2⟩ := hG _ hmem_e
      unfold rocEdgeOwner; dsimp only; split_ifs
      · exact hhlt _ h2
      · exact hhlt _ h1
    sep_apply (congrArg (Assn.tank h) (show k + 1 + G.m + rem = k + 1 + (ownedEdgePairs G dist high).length + rem by rw [length_ownedEdgePairs]))
    sep_step from (k, ownedEdgePairs G dist high, rem)
    · have htk_eq : Assn.tank (h + (k + 1 + (ownedEdgePairs G dist high).length)) rem =
          Assn.tank (h + (k + 1 + G.m)) rem := by rw [length_ownedEdgePairs]
      sep_apply htk_eq
      sep_apply hsplit_g.symm
      sep_step -- return hEnd
      · rw [length_ownedEdgePairs]; wr_omega
    · rw [length_ownedEdgePairs]
    · rw [length_ownedEdgePairs]; wr_omega
  · unfold rocBuildOwnedEdgesCost adjBuildCost; push_cast; wr_omega

/-! ## Section 5: Preprocessing module (`rocPrepMod`) -/

/-- Deterministic linkable Word-RAM module bundling all rows-or-clique preprocessing procedures.
Calls `fill`, `copySlice` (`arrayMod`), `adjBuild` (`adjMod`), and `countSortRec` (`countSortMod`). -/
def rocPrepMod : Module String := ⟨[
  ("rocEmitCliqueFrom", fun _ => rocEmitCliqueFrom),
  ("rocAddClique", fun idx => rocAddClique (idx "copySlice") (idx "rocEmitCliqueFrom")),
  ("rocDedupBag", fun _ => rocDedupBag),
  ("rocUnpackDedupTD", fun idx => rocUnpackDedupTD (idx "fill") (idx "rocDedupBag") (idx "copySlice")),
  ("rocCountMarked", fun _ => rocCountMarked),
  ("rocFindRootBag", fun idx => rocFindRootBag (idx "fill") (idx "rocCountMarked")),
  ("rocBuildPostorder", fun idx => rocBuildPostorder (idx "countSortRec")),
  ("rocBuildChildren", fun idx => rocBuildChildren (idx "adjBuild")),
  ("rocFilterAdh", fun _ => rocFilterAdh),
  ("rocBuildSeps", fun idx => rocBuildSeps (idx "copySlice") (idx "rocFilterAdh")),
  ("rocBuildOwnedEdges", fun idx => rocBuildOwnedEdges (idx "adjBuild"))
]⟩

theorem rocPrepMod_noRand : rocPrepMod.NoRand := by
  unfold rocPrepMod; wram_no_rand

end MinorDecomp
