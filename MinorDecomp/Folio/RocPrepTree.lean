module

public import MinorDecomp.Folio.RocPostorderMath
public import MinorDecomp.Folio.RocPrep
public import MinorDecomp.TreeDecomp.BagOwnershipAlgo
public import MinorDecomp.Lean.Contract
public import WordRAM.Std.Bfs
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Rooted lean tree decomposition & CSR preparation for the rows-or-clique step of Lemma 14.1
(`RocPrepTree`)

This file builds and verifies the deterministic Word-RAM preprocessing stage of **the rows-or-clique
step of Lemma 14.1** (Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **`rocClqEdgeWords`:** computes `a * (a - 1) = 2 * |rocCliquePairs X|` without underflow.
2. **`rocPrepLeanUnpack`:** adds the clique on `X` (`rocAddClique`), computes an `m`-lean tree
   decomposition `D` of `G + K_X` via `LeanContract.entry`, unpacks & deduplicates bags into CSR
   form `D' = dedupTD D` (`rocUnpackDedupTD`), and locates a root bag `r` containing `X`
   (`rocFindRootBag`).
3. **`rocRootTree`:** roots the decomposition tree at `r` via `doubleEdges` + `adjBuild` + `bfs`
   (`bfsDist_eq_tree_dist`), computes the parent array (`findParents`, `computeParents_isParent`),
   and computes each vertex's highest bag (`findHighest`, `computeHighest_eq_highestBag`).
4. **`rocPrepCsrs`:** builds the postorder traversal (`rocBuildPostorder`), children CSR
   (`rocBuildChildren`), parent-separator CSR (`rocBuildSeps`), and owned-edge CSR
   (`rocBuildOwnedEdges`), populating the 16-word read-only header `prepHdr`.
5. **`rocPrepTree`:** combines the three stages into one linear-time bump-allocated procedure
   producing `rocPrepTreeAssn`, together with `rocPrepTreeAssn_to_block` collapsing the entire
   heap footprint `[hp, v)` back into `Assn.block hp (v - hp)` once the postorder and root-trace
   passes finish.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure helpers & output bundle -/

/-- Exact formula `2 * (rocCliquePairs X).length = X.length * (X.length - 1)`. -/
theorem two_mul_length_rocCliquePairs (X : List ℕ) :
    2 * (rocCliquePairs X).length = X.length * (X.length - 1) := by
  unfold rocCliquePairs
  rw [List.length_flatMap]
  have hsum : ∀ n : ℕ, 2 * ((List.range n).map fun i => n - (i + 1)).sum = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      simp only [Function.comp_def, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      have h1 : 2 * (n + ((List.range n).map fun i => n - (i + 1)).sum) = 2 * n + n * (n - 1) := by
        rw [Nat.mul_add, ih]
      rw [h1]
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
  have hmap : ((List.range X.length).map fun i => (rocCliquePairsFrom X i).length) =
      (List.range X.length).map fun i => X.length - (i + 1) :=
    List.map_congr_left fun i _ => length_rocCliquePairsFrom X i
  rw [hmap]
  exact hsum X.length

/-- Exact encoded length of `addCliqueList G X`. -/
theorem addCliqueList_encode_length (G : Graph) (X : List ℕ) :
    (addCliqueList G X).encode.length = 2 + 2 * G.m + X.length * (X.length - 1) := by
  have h1 : (addCliqueList G X).encode =
      (addCliqueList G X).n :: (addCliqueList G X).m :: edgeCells (addCliqueList G X).edges := by
    unfold Graph.encode encPairs edgeCells Graph.m; rfl
  rw [h1, List.length_cons, List.length_cons, length_edgeCells]
  simp only [addCliqueList, List.length_append, Graph.m]
  have hcp := two_mul_length_rocCliquePairs X
  wr_omega

/-- Upper bound `D.k ≤ D.encode.length` for any tree decomposition `D`. -/
theorem treeDecomp_k_le_encode_length (D : TreeDecomp) : D.k ≤ D.encode.length := by
  unfold TreeDecomp.encode encLists TreeDecomp.k
  simp only [List.length_cons, List.length_append]
  have hge : D.bags.length ≤ (D.bags.flatMap encList).length := by
    induction D.bags with
    | nil => simp
    | cons b tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, encList]
      wr_omega
  wr_omega

private lemma block_merge {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Assn.block a (b - a) * Assn.block b (c - b) = Assn.block a (c - a) := by
  have h1 : a + (b - a) = b := by wr_omega
  have h2 : (b - a) + (c - b) = c - a := by wr_omega
  rw [← h2, Assn.block_add, h1]

private lemma list_le_block_sub {a b : ℕ} {l : List ℕ} (hl : a + l.length = b) :
    Assn.list a l ≤ Assn.block a (b - a) :=
  Assn.list_le_block (by wr_omega)

private lemma adj_le_block_contig {off k : ℕ} {f : ℕ → List ℕ} :
    Assn.adj off (off + (k + 1)) k f ≤ Assn.block off (k + 1 + start f k) := by
  rw [← adj_eq]
  calc Assn.list off (offsets k f) * Assn.list (off + (k + 1)) (targets k f)
      ≤ Assn.block off (k + 1) * Assn.block (off + (k + 1)) (start f k) :=
        Assn.mul_le_mul_of_le (Assn.list_le_block (length_offsets k f))
          (Assn.list_le_block (length_targets k f))
    _ = Assn.block off (k + 1 + start f k) := (Assn.block_add off (k + 1) (start f k)).symm

private lemma dists_unfold_roc (h n : ℕ) (G : ℕ → List ℕ) (s : ℕ) :
    Assn.dists h n G s = ⨆ (D : List ℕ), ⌜BfsDist n G s D⌝ * Assn.list h D := rfl

private lemma computeParents_getD_root {TE : List (ℕ × ℕ)} {dist par₀ : List ℕ} {root : ℕ}
    (hdist0 : dist.getD root 0 = 0)
    (hne : ∀ e ∈ TE, dist.getD e.1 0 ≠ dist.getD e.2 0)
    (hpar0 : par₀.getD root 0 = root)
    (hroot_lt : root < par₀.length) :
    (computeParents TE dist par₀).getD root 0 = root := by
  unfold computeParents
  induction TE generalizing par₀ with
  | nil => exact hpar0
  | cons e tl ih =>
    simp only [List.foldl_cons]
    have he_ne := hne e List.mem_cons_self
    apply ih (fun e' he' => hne e' (List.mem_cons_of_mem _ he'))
    · unfold parentStep
      split_ifs with h1
      · have hne2 : e.2 ≠ root := by intro h; subst h; wr_omega
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_set_ne hne2,
          ← List.getD_eq_getElem _ _ hroot_lt]; exact hpar0
      · have hne1 : e.1 ≠ root := by intro h; subst h; wr_omega
        rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_set_ne hne1,
          ← List.getD_eq_getElem _ _ hroot_lt]; exact hpar0
    · unfold parentStep; split_ifs <;> simp [hroot_lt]

/-- Write 4 consecutive words at `p`. -/
wram_def rocStore4 (p, a0, a1, a2, a3) {
  mem[p] := a0
  mem[p + 1] := a1
  mem[p + 2] := a2
  mem[p + 3] := a3
  return 0
}

def rocStore4Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (p, a0, a1, a2, a3, xs) args =>
    ⌜args = [p, a0, a1, a2, a3] ∧ xs.length = 4 ∧ p + 4 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list p xs
  post := fun (p, a0, a1, a2, a3, _) args r =>
    ⌜args = [p, a0, a1, a2, a3] ∧ r = 0⌝ *
    Assn.list p [a0, a1, a2, a3]

theorem rocStore4_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocStore4) :
    Meets w p f ((rocStore4Spec w).withCost fun _ _ => 40) := by
  sep_enter ⟨ptr, a0, a1, a2, a3, xs⟩ with hlen hpW hw4
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try wr_omega
  have hsp : Assn.list ptr [x0, x1, x2, x3] =
      (ptr ↦ x0) * (ptr + 1 ↦ x1) * (ptr + 2 ↦ x2) * (ptr + 3 ↦ x3) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hsp
  sep_run
  have hsp' : Assn.list ptr [a0, a1, a2, a3] =
      (ptr ↦ a0) * (ptr + 1 ↦ a1) * (ptr + 2 ↦ a2) * (ptr + 3 ↦ a3) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  rw [hsp']; sep_entail

/-- Write 5 consecutive words at `p`. -/
wram_def rocStore5 (p, a0, a1, a2, a3, a4) {
  mem[p] := a0
  mem[p + 1] := a1
  mem[p + 2] := a2
  mem[p + 3] := a3
  mem[p + 4] := a4
  return 0
}

def rocStore5Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (p, a0, a1, a2, a3, a4, xs) args =>
    ⌜args = [p, a0, a1, a2, a3, a4] ∧ xs.length = 5 ∧ p + 5 < 2 ^ w ∧ 5 < 2 ^ w⌝ *
    Assn.list p xs
  post := fun (p, a0, a1, a2, a3, a4, _) args r =>
    ⌜args = [p, a0, a1, a2, a3, a4] ∧ r = 0⌝ *
    Assn.list p [a0, a1, a2, a3, a4]

theorem rocStore5_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocStore5) :
    Meets w p f ((rocStore5Spec w).withCost fun _ _ => 50) := by
  sep_enter ⟨ptr, a0, a1, a2, a3, a4, xs⟩ with hlen hpW hw5
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try wr_omega
  have hsp : Assn.list ptr [x0, x1, x2, x3, x4] =
      (ptr ↦ x0) * (ptr + 1 ↦ x1) * (ptr + 2 ↦ x2) * (ptr + 3 ↦ x3) * (ptr + 4 ↦ x4) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hsp
  sep_run
  have hsp' : Assn.list ptr [a0, a1, a2, a3, a4] =
      (ptr ↦ a0) * (ptr + 1 ↦ a1) * (ptr + 2 ↦ a2) * (ptr + 3 ↦ a3) * (ptr + 4 ↦ a4) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  rw [hsp']; sep_entail

/-- Write 7 consecutive words at `p`. -/
wram_def rocStore7 (p, a0, a1, a2, a3, a4, a5, a6) {
  mem[p] := a0
  mem[p + 1] := a1
  mem[p + 2] := a2
  mem[p + 3] := a3
  mem[p + 4] := a4
  mem[p + 5] := a5
  mem[p + 6] := a6
  return 0
}

def rocStore7Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (p, a0, a1, a2, a3, a4, a5, a6, xs) args =>
    ⌜args = [p, a0, a1, a2, a3, a4, a5, a6] ∧ xs.length = 7 ∧ p + 7 < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list p xs
  post := fun (p, a0, a1, a2, a3, a4, a5, a6, _) args r =>
    ⌜args = [p, a0, a1, a2, a3, a4, a5, a6] ∧ r = 0⌝ *
    Assn.list p [a0, a1, a2, a3, a4, a5, a6]

theorem rocStore7_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocStore7) :
    Meets w p f ((rocStore7Spec w).withCost fun _ _ => 65) := by
  sep_enter ⟨ptr, a0, a1, a2, a3, a4, a5, a6, xs⟩ with hlen hpW hw7
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try wr_omega
  have hsp : Assn.list ptr [x0, x1, x2, x3, x4, x5, x6] =
      (ptr ↦ x0) * (ptr + 1 ↦ x1) * (ptr + 2 ↦ x2) * (ptr + 3 ↦ x3) *
      (ptr + 4 ↦ x4) * (ptr + 5 ↦ x5) * (ptr + 6 ↦ x6) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hsp
  sep_run
  have hsp' : Assn.list ptr [a0, a1, a2, a3, a4, a5, a6] =
      (ptr ↦ a0) * (ptr + 1 ↦ a1) * (ptr + 2 ↦ a2) * (ptr + 3 ↦ a3) *
      (ptr + 4 ↦ a4) * (ptr + 5 ↦ a5) * (ptr + 6 ↦ a6) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  rw [hsp']; sep_entail

private lemma highestBag_eq_of_bag_eq {G₁ G₂ : Graph} {D : TreeDecomp}
    (hD₁ : D.IsTreeDecomposition G₁) (hD₂ : D.IsTreeDecomposition G₂)
    (r : Fin D.k) {v : ℕ} (hv₁ : v < G₁.n) (hv₂ : v < G₂.n) :
    highestBag hD₁ r v hv₁ = highestBag hD₂ r v hv₂ := by
  have h1_mem := highestBag_mem hD₁ r hv₁
  have h2_mem := highestBag_mem hD₂ r hv₂
  have h1_anc := highestBag_isAncestor hD₁ r hv₁ h2_mem
  have h2_anc := highestBag_isAncestor hD₂ r hv₂ h1_mem
  have hd1 := dist_le_of_mem_treePath hD₁.2.2.1 h1_anc
  have hd2 := dist_le_of_mem_treePath hD₁.2.2.1 h2_anc
  exact eq_of_mem_treePath_of_dist_ge hD₁.2.2.1 h1_anc hd2

/-- Bundled mathematical output of `rocPrepTree` on `(G, X, m)`. -/
structure RocPrepTreeOut (G : Graph) (X : List ℕ) (m : ℕ) where
  D : TreeDecomp
  hLean : D.IsLean (addCliqueGraph G X.toFinset) m
  hD_G : D.IsTreeDecomposition G
  hBnd : ∀ t < D.k, (bagFun D t).Nodup
  r : Fin D.k
  hrX : X.toFinset ⊆ D.bag r.1
  dist : List ℕ
  par : List ℕ
  high : List ℕ
  hdistLen : dist.length = D.k
  hparLen : par.length = D.k
  hhighLen : high.length = G.n
  hdist : ∀ t : Fin D.k, dist.getD t.1 0 = D.tree.dist r t
  hpar : IsParentArray D r par
  hhigh : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD_G r v hv).1
  hhigh_lean : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hLean.1 r v hv).1
  boPtr : ℕ
  bvPtr : ℕ
  oeOff : ℕ
  oeVal : ℕ
  sepOff : ℕ
  sepVal : ℕ
  chOff : ℕ
  chVal : ℕ
  postPtr : ℕ
  hlayout :
    boPtr + (D.k + 1) = bvPtr ∧
    bvPtr + totalBagSize D ≤ postPtr ∧
    postPtr + D.k ≤ chOff ∧
    chOff + (D.k + 1) = chVal ∧
    chVal + (D.k - 1) = sepOff ∧
    sepOff + (D.k + 1) = sepVal ∧
    sepVal + start (sepFun X r.1 high (bagFun D)) D.k ≤ oeOff ∧
    oeOff + (D.k + 1) = oeVal

/-- Words `[0..4]` of the 16-word prepared-tree header at `hdrPtr = hp`. -/
def rocPrepHdr0 {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m) : List ℕ :=
  [out.D.k, out.r.1, totalBagSize out.D, out.boPtr, out.bvPtr]

/-- Words `[5..11]` of the 16-word prepared-tree header at `hdrPtr + 5`. -/
def rocPrepHdr1 {G : Graph} {X : List ℕ} {m : ℕ} (out : RocPrepTreeOut G X m) : List ℕ :=
  [out.oeOff, out.oeVal, out.sepOff, out.sepVal, out.chOff, out.chVal, out.postPtr]

/-- Words `[12..15]` of the 16-word prepared-tree header at `hdrPtr + 12`. -/
def rocPrepHdr2 (G : Graph) (xPtr : ℕ) (X : List ℕ) : List ℕ :=
  [G.n, G.m, xPtr, X.length]

/-- Scratch gap blocks inside `[hp, v)` complementary to the 6 kept data structures of
`rocPrepTree`. -/
def rocPrepTreeBlocks (hp v : ℕ) {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) : Assn :=
  Assn.block (hp + 16) (out.boPtr - (hp + 16)) *
  Assn.block (out.bvPtr + totalBagSize out.D) (out.postPtr - (out.bvPtr + totalBagSize out.D)) *
  Assn.block (out.postPtr + out.D.k) (out.chOff - (out.postPtr + out.D.k)) *
  Assn.block (out.sepVal + start (sepFun X out.r.1 out.high (bagFun out.D)) out.D.k)
    (out.oeOff - (out.sepVal + start (sepFun X out.r.1 out.high (bagFun out.D)) out.D.k)) *
  Assn.block (out.oeVal + G.m) (v - (out.oeVal + G.m))

/-- Full heap ownership of `rocPrepTree` on `[hp, v)`: 16-word header (in 5+7+4 chunks),
bag/owned-edge/separator/children CSRs, postorder array, and complementary scratch blocks. -/
def rocPrepTreeAssn (hp v xPtr : ℕ) {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) : Assn :=
  Assn.list hp (rocPrepHdr0 out) *
  Assn.list (hp + 5) (rocPrepHdr1 out) *
  Assn.list (hp + 12) (rocPrepHdr2 G xPtr X) *
  Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) *
  Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high) *
  Assn.adj out.sepOff out.sepVal out.D.k (sepFun X out.r.1 out.high (bagFun out.D)) *
  Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
  Assn.list out.postPtr (postorderList out.D.k out.dist) *
  rocPrepTreeBlocks hp v out

/-- Collapse the entire heap ownership of `rocPrepTree` on `[hp, v)` into `Assn.block hp (v - hp)`. -/
theorem rocPrepTreeAssn_to_block {hp v xPtr : ℕ} {G : Graph} {X : List ℕ} {m : ℕ}
    (hG : G.IsValid) (out : RocPrepTreeOut G X m)
    (hhp : hp + 16 ≤ out.boPtr) (hv : out.oeVal + G.m ≤ v) :
    rocPrepTreeAssn hp v xPtr out ≤ Assn.block hp (v - hp) := by
  rcases out.hlayout with ⟨hbo, hbv, hpo, hchO, hchV, hsepO, hsepV, hoeO⟩
  have hk_pos : 0 < out.D.k := Fin.pos out.r
  wr_set sf := sepFun X out.r.1 out.high (bagFun out.D)
  have hhdr : Assn.list hp (rocPrepHdr0 out) *
      Assn.list (hp + 5) (rocPrepHdr1 out) *
      Assn.list (hp + 12) (rocPrepHdr2 G xPtr X) ≤ Assn.block hp ((hp + 16) - hp) := by
    calc _ ≤ Assn.block hp ((hp + 5) - hp) *
          Assn.block (hp + 5) ((hp + 12) - (hp + 5)) *
          Assn.block (hp + 12) ((hp + 16) - (hp + 12)) :=
        Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (list_le_block_sub (by simp [rocPrepHdr0]))
          (list_le_block_sub (by simp [rocPrepHdr1])))
          (list_le_block_sub (by simp [rocPrepHdr2]))
      _ = _ := by rw [block_merge (by wr_omega) (by wr_omega), block_merge (by wr_omega) (by wr_omega)]
  have hbags : Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) ≤
      Assn.block out.boPtr ((out.bvPtr + totalBagSize out.D) - out.boPtr) := by
    have h1 := adj_le_block_contig (off := out.boPtr) (k := out.D.k) (f := bagFun out.D)
    rw [hbo] at h1
    have h2 : out.D.k + 1 + totalBagSize out.D = (out.bvPtr + totalBagSize out.D) - out.boPtr := by
      unfold totalBagSize; wr_omega
    rwa [← h2]
  have hpost : Assn.list out.postPtr (postorderList out.D.k out.dist) ≤
      Assn.block out.postPtr ((out.postPtr + out.D.k) - out.postPtr) :=
    list_le_block_sub (by rw [postorderList_length hk_pos])
  have hch_start : start (childrenFun out.par out.r.1 out.D.k) out.D.k = out.D.k - 1 := by
    have hlt : ∀ e ∈ childrenPairs out.par out.r.1 out.D.k, e.1 < out.D.k := by
      intro e he
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      have ht_lt : t < out.D.k := List.mem_range.mp (List.mem_filter.mp ht).1
      have hne : t ≠ out.r.1 := of_decide_eq_true (List.mem_filter.mp ht).2
      exact (out.hpar.2 ⟨t, ht_lt⟩ (fun h => hne (congrArg Fin.val h))).1
    rw [childrenFun, start_adjOf_eq hlt, length_childrenPairs out.r.2]
  have hch : Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) ≤
      Assn.block out.chOff (out.sepOff - out.chOff) := by
    have h1 := adj_le_block_contig (off := out.chOff) (k := out.D.k)
      (f := childrenFun out.par out.r.1 out.D.k)
    rw [hchO, hch_start] at h1
    rwa [show out.sepOff - out.chOff = out.D.k + 1 + (out.D.k - 1) by wr_omega]
  have hsep : Assn.adj out.sepOff out.sepVal out.D.k sf ≤
      Assn.block out.sepOff ((out.sepVal + start sf out.D.k) - out.sepOff) := by
    have h1 := adj_le_block_contig (off := out.sepOff) (k := out.D.k) (f := sf)
    rw [hsepO] at h1
    rwa [show (out.sepVal + start sf out.D.k) - out.sepOff = out.D.k + 1 + start sf out.D.k by wr_omega]
  have hoe_start : start (ownedEdgeIdsFun G out.dist out.high) out.D.k = G.m := by
    have hlt : ∀ e ∈ ownedEdgePairs G out.dist out.high, e.1 < out.D.k := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      have hj_lt : j < G.m := List.mem_range.mp hj
      have hge := hG _ (List.getElem_mem hj_lt)
      dsimp only; rw [List.getD_eq_getElem _ _ hj_lt]; dsimp only [rocEdgeOwner]; split_ifs
      · rw [out.hhigh _ hge.2]; exact (highestBag out.hD_G out.r _ hge.2).2
      · rw [out.hhigh _ hge.1]; exact (highestBag out.hD_G out.r _ hge.1).2
    rw [ownedEdgeIdsFun, start_adjOf_eq hlt, length_ownedEdgePairs]
  have hoe : Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high) ≤
      Assn.block out.oeOff ((out.oeVal + G.m) - out.oeOff) := by
    have h1 := adj_le_block_contig (off := out.oeOff) (k := out.D.k)
      (f := ownedEdgeIdsFun G out.dist out.high)
    rw [hoeO, hoe_start] at h1
    rwa [show (out.oeVal + G.m) - out.oeOff = out.D.k + 1 + G.m by wr_omega]
  unfold rocPrepTreeAssn rocPrepTreeBlocks
  have hreord :
      Assn.list hp (rocPrepHdr0 out) *
        Assn.list (hp + 5) (rocPrepHdr1 out) *
        Assn.list (hp + 12) (rocPrepHdr2 G xPtr X) *
        Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) *
        Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high) *
        Assn.adj out.sepOff out.sepVal out.D.k sf *
        Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
        Assn.list out.postPtr (postorderList out.D.k out.dist) *
        (Assn.block (hp + 16) (out.boPtr - (hp + 16)) *
         Assn.block (out.bvPtr + totalBagSize out.D) (out.postPtr - (out.bvPtr + totalBagSize out.D)) *
         Assn.block (out.postPtr + out.D.k) (out.chOff - (out.postPtr + out.D.k)) *
         Assn.block (out.sepVal + start sf out.D.k) (out.oeOff - (out.sepVal + start sf out.D.k)) *
         Assn.block (out.oeVal + G.m) (v - (out.oeVal + G.m))) =
      (Assn.list hp (rocPrepHdr0 out) *
        Assn.list (hp + 5) (rocPrepHdr1 out) *
        Assn.list (hp + 12) (rocPrepHdr2 G xPtr X)) *
        Assn.block (hp + 16) (out.boPtr - (hp + 16)) *
        Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) *
        Assn.block (out.bvPtr + totalBagSize out.D) (out.postPtr - (out.bvPtr + totalBagSize out.D)) *
        Assn.list out.postPtr (postorderList out.D.k out.dist) *
        Assn.block (out.postPtr + out.D.k) (out.chOff - (out.postPtr + out.D.k)) *
        Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
        Assn.adj out.sepOff out.sepVal out.D.k sf *
        Assn.block (out.sepVal + start sf out.D.k) (out.oeOff - (out.sepVal + start sf out.D.k)) *
        Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high) *
        Assn.block (out.oeVal + G.m) (v - (out.oeVal + G.m)) := by ac_rfl
  rw [hreord]
  have hle :
      (Assn.list hp (rocPrepHdr0 out) *
        Assn.list (hp + 5) (rocPrepHdr1 out) *
        Assn.list (hp + 12) (rocPrepHdr2 G xPtr X)) *
        Assn.block (hp + 16) (out.boPtr - (hp + 16)) *
        Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) *
        Assn.block (out.bvPtr + totalBagSize out.D) (out.postPtr - (out.bvPtr + totalBagSize out.D)) *
        Assn.list out.postPtr (postorderList out.D.k out.dist) *
        Assn.block (out.postPtr + out.D.k) (out.chOff - (out.postPtr + out.D.k)) *
        Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
        Assn.adj out.sepOff out.sepVal out.D.k sf *
        Assn.block (out.sepVal + start sf out.D.k) (out.oeOff - (out.sepVal + start sf out.D.k)) *
        Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high) *
        Assn.block (out.oeVal + G.m) (v - (out.oeVal + G.m)) ≤
      Assn.block hp ((hp + 16) - hp) *
        Assn.block (hp + 16) (out.boPtr - (hp + 16)) *
        Assn.block out.boPtr ((out.bvPtr + totalBagSize out.D) - out.boPtr) *
        Assn.block (out.bvPtr + totalBagSize out.D) (out.postPtr - (out.bvPtr + totalBagSize out.D)) *
        Assn.block out.postPtr ((out.postPtr + out.D.k) - out.postPtr) *
        Assn.block (out.postPtr + out.D.k) (out.chOff - (out.postPtr + out.D.k)) *
        Assn.block out.chOff (out.sepOff - out.chOff) *
        Assn.block out.sepOff ((out.sepVal + start sf out.D.k) - out.sepOff) *
        Assn.block (out.sepVal + start sf out.D.k) (out.oeOff - (out.sepVal + start sf out.D.k)) *
        Assn.block out.oeOff ((out.oeVal + G.m) - out.oeOff) *
        Assn.block (out.oeVal + G.m) (v - (out.oeVal + G.m)) := by
    exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le hhdr le_rfl) hbags) le_rfl) hpost) le_rfl) hch) hsep) le_rfl) hoe) le_rfl
  refine hle.trans (le_of_eq ?_)
  rw [block_merge (by wr_omega) hhp,
      block_merge (by wr_omega) (by wr_omega),
      block_merge (by wr_omega) hbv,
      block_merge (by wr_omega) (by wr_omega),
      block_merge (by wr_omega) hpo,
      block_merge (by wr_omega) (by wr_omega),
      block_merge (by wr_omega) (by wr_omega),
      block_merge (by wr_omega) hsepV,
      block_merge (by wr_omega) (by wr_omega),
      block_merge (by wr_omega) hv]

/-! ## Section 2: Explicit budgets -/

/-- Stage 1a budget (`rocPrepRunLean`). -/
def rocPrepRunLeanBud (C_lean : ℕ → ℕ) (C'_lean m a n mE : ℕ) : ℕ :=
  let L := C_lean m * (n + 1) + C'_lean * (mE + a * a + 1)
  2 * L + 80 * mE + 90 * (a * a) + 120 * a + 450

/-- Stage 1b budget (`rocPrepUnpackRoot`). -/
def rocPrepUnpackRootBud (n a dLen : ℕ) : ℕ :=
  400 * dLen + 60 * n + 60 * a + 1000

/-- Stage 1 combined budget (`rocPrepLeanUnpack`). -/
def rocPrepLeanUnpackBud (C_lean : ℕ → ℕ) (C'_lean m a n mE : ℕ) : ℕ :=
  let L := C_lean m * (n + 1) + C'_lean * (mE + a * a + 1)
  600 * L + 80 * n + 100 * mE + 120 * (a * a) + 200 * a + 1800

/-- Stage 2 cost (`rocRootTree`). -/
def rocRootTreeCost (n k teLen bTot : ℕ) : ℕ :=
  14 * n + 260 * k + 450 * teLen + 70 * bTot + 450

/-- Stage 3 budget (`rocPrepCsrs`). -/
def rocPrepCsrsBud (k a bTot mE : ℕ) : ℕ :=
  1000 * k + 80 * a + 100 * bTot + 400 * mE + 1500

/-- Combined linear-in-`n + mE + 1` time and space budget of `rocPrepTree`. -/
def rocPrepTreeBud (C_lean : ℕ → ℕ) (C'_lean m a n mE : ℕ) : ℕ :=
  let L := C_lean m * (n + 1) + C'_lean * (mE + a * a + 1)
  2600 * L + 140 * n + 550 * mE + 150 * (a * a) + 320 * a + 4500

/-! ## Section 3: Helper `rocClqEdgeWords` and Stage 1 (`rocPrepRunLean`, `rocPrepUnpackRoot`) -/

/-- Compute `a * (a - 1)` safely without Word-RAM subtraction underflow when `a = 0`. -/
wram_def rocClqEdgeWords (a) {
  if a == 0 {
    return 0
  } else {
    return a * (a - 1)
  }
}

def rocClqEdgeWordsSpec (w : ℕ) : Spec ℕ where
  pre := fun a args => ⌜args = [a] ∧ a * (a - 1) < 2 ^ w ∧ a < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun a args r => ⌜args = [a] ∧ r = a * (a - 1)⌝

theorem rocClqEdgeWords_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocClqEdgeWords) :
    Meets w p f ((rocClqEdgeWordsSpec w).withCost fun _ _ => 25) := by
  sep_enter a with ha2 ha hw1
  sep_step with ha0
  · subst ha0; sep_run
  · sep_words; sep_run

/-- Stage 1a: build `G + K_X` at `hp`, run `[Lean]` at `hp + gxLen`, write `(dPtr, dLen)` into
`hp, hp + 1`, and return `hp1`. -/
wram_def rocPrepRunLean (clqWdsP addClqP leanP : ℕ) (m, gPtr, xPtr, a, hp) {
  mE := mem[gPtr + 1]
  clq2 := clqWdsP(a)
  gxLen := 2 + mE + mE + clq2
  mGX := addClqP(gPtr, xPtr, a, hp)
  leanHp := hp + gxLen
  hp1 := leanP(m, hp, gxLen, leanHp)
  dPtr := mem[leanHp]
  dLen := mem[leanHp + 1]
  mem[hp] := dPtr
  mem[hp + 1] := dLen
  return hp1
}

/-- Named input for Stage 1a (`rocPrepRunLean`). -/
structure RocPrepStage1Input where
  G : Graph
  X : List ℕ
  m : ℕ
  gPtr : ℕ
  xPtr : ℕ
  hp : ℕ
  r : ℕ

/-- Specification of Stage 1a (`rocPrepRunLean`). -/
def rocPrepRunLeanSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ) : Spec RocPrepStage1Input where
  pre := fun inp args =>
    let bud := rocPrepRunLeanBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
    ⌜args = [inp.m, inp.gPtr, inp.xPtr, inp.X.length, inp.hp] ∧
      1 ≤ inp.m ∧ inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.hp + bud + inp.r < 2 ^ w ∧
      7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.free inp.hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp1 =>
    let bud := rocPrepRunLeanBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
    let L := C_lean inp.m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1)
    ⨆ (dPtr : ℕ) (D : TreeDecomp),
      ⌜args = [inp.m, inp.gPtr, inp.xPtr, inp.X.length, inp.hp] ∧
        D.IsLean (addCliqueList inp.G inp.X) inp.m ∧
        D.encode.length ≤ L ∧
        inp.hp + 2 ≤ dPtr ∧ dPtr + D.encode.length ≤ hp1 ∧ hp1 ≤ inp.hp + bud⌝ *
      Assn.list inp.gPtr inp.G.encode *
      Assn.list inp.xPtr inp.X *
      (inp.hp ↦ dPtr) * (inp.hp + 1 ↦ D.encode.length) *
      Assn.block (inp.hp + 2) (dPtr - (inp.hp + 2)) *
      Assn.list dPtr D.encode *
      Assn.block (dPtr + D.encode.length) (hp1 - (dPtr + D.encode.length)) *
      Assn.free hp1 inp.r

theorem rocPrepRunLean_meets {w : ℕ} {p : Program}
    {f clqWdsP addClqP leanP : ℕ} {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    (hp : p.procs[f]? = some (rocPrepRunLean clqWdsP addClqP leanP))
    (hclq : Meets w p clqWdsP ((rocClqEdgeWordsSpec w).withCost fun _ _ => 25))
    (hadd : Meets w p addClqP ((rocAddCliqueSpec w).withCost fun x _ => rocAddCliqueCost x.1.m x.2.1.length))
    (hlean : Meets w p leanP (leanSpec w C_lean C'_lean)) :
    Meets w p f (rocPrepRunLeanSpec w C_lean C'_lean) := by
  sep_enter inp with hm hG hXnd hXlt hgW hxW hhpW hw4
  have hg_enc : inp.G.encode = inp.G.n :: inp.G.m :: edgeCells inp.G.edges := by
    unfold Graph.encode encPairs edgeCells Graph.m; rfl
  have hgx_len : (addCliqueList inp.G inp.X).encode.length =
      2 + 2 * inp.G.m + inp.X.length * (inp.X.length - 1) :=
    addCliqueList_encode_length inp.G inp.X
  have hclq_le : inp.X.length * (inp.X.length - 1) ≤ inp.X.length * inp.X.length :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hgx_m_le : (addCliqueList inp.G inp.X).m ≤ inp.G.m + inp.X.length * inp.X.length := by
    have := length_rocCliquePairs_le inp.X
    simp only [addCliqueList, Graph.m, List.length_append] at *; wr_omega
  have hlean_le : leanBudget (C_lean inp.m) C'_lean (addCliqueList inp.G inp.X) ≤
      C_lean inp.m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1) := by
    unfold leanBudget
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by wr_omega)) _
  wr_set L := C_lean inp.m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1)
  wr_set bud := rocPrepRunLeanBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
  wr_set gxLen := (addCliqueList inp.G inp.X).encode.length
  wr_set leanBud := leanBudget (C_lean inp.m) C'_lean (addCliqueList inp.G inp.X)
  have hgx_ge2 : 2 ≤ gxLen := by wr_omega
  have hbud_ge : gxLen + leanBud ≤ bud := by
    unfold bud rocPrepRunLeanBud; dsimp only [gxLen, leanBud, L]; wr_omega
  have hg_split : Assn.list inp.gPtr inp.G.encode =
      (inp.gPtr ↦ inp.G.n) * (inp.gPtr + 1 ↦ inp.G.m) * Assn.list (inp.gPtr + 2) (edgeCells inp.G.edges) := by
    rw [hg_enc]; simp only [Assn.list_cons, mul_assoc]
  sep_apply hg_split
  sep_step -- mE := mem[gPtr + 1]
  sep_apply hg_split.symm
  sep_step from inp.X.length -- clq2 := clqWdsP(a)
  · sep_step -- gxLen
    have hfree1 : Assn.free inp.hp (bud + inp.r) =
        Assn.list inp.hp (List.replicate gxLen 0) *
        Assn.free (inp.hp + gxLen) (leanBud + (bud - gxLen - leanBud + inp.r)) := by
      rw [show bud + inp.r = gxLen + (leanBud + (bud - gxLen - leanBud + inp.r)) by wr_omega,
        Assn.free_add inp.hp gxLen _]
    sep_apply hfree1
    sep_step from (inp.G, inp.X, List.replicate gxLen 0) -- addClqP
    · sep_step -- leanHp := hp + gxLen
      have hgx_val : (addCliqueList inp.G inp.X).IsValid := addCliqueList_isValid hG hXlt
      sep_step from (inp.m, addCliqueList inp.G inp.X, bud - gxLen - leanBud + inp.r) -- leanP
      · have hgx_enc : (addCliqueList inp.G inp.X).encode =
            (addCliqueList inp.G inp.X).n :: (addCliqueList inp.G inp.X).m ::
              edgeCells (addCliqueList inp.G inp.X).edges := by
          unfold Graph.encode encPairs edgeCells Graph.m; rfl
        have hgx_split : Assn.list inp.hp (addCliqueList inp.G inp.X).encode =
            (inp.hp ↦ (addCliqueList inp.G inp.X).n) * (inp.hp + 1 ↦ (addCliqueList inp.G inp.X).m) *
            Assn.list (inp.hp + 2) (edgeCells (addCliqueList inp.G inp.X).edges) := by
          rw [hgx_enc]; simp only [Assn.list_cons, mul_assoc]
        sep_step -- dPtr := mem[leanHp]
        sep_step -- dLen := mem[leanHp + 1]
        sep_apply hgx_split
        sep_step -- mem[hp] := dPtr
        sep_step -- mem[hp + 1] := dLen
        sep_step -- return hp1
        have hmid_blk :
            Assn.list (inp.hp + 2) (edgeCells (addCliqueList inp.G inp.X).edges) *
            (inp.hp + gxLen ↦ outPtr) * (inp.hp + gxLen + 1 ↦ D.encode.length) *
            Assn.block (inp.hp + gxLen + 2) (outPtr - (inp.hp + gxLen + 2)) ≤
            Assn.block (inp.hp + 2) (outPtr - (inp.hp + 2)) := by
          have h1 : Assn.list (inp.hp + 2) (edgeCells (addCliqueList inp.G inp.X).edges) ≤
              Assn.block (inp.hp + 2) ((inp.hp + gxLen) - (inp.hp + 2)) :=
            list_le_block_sub (by
              have : (addCliqueList inp.G inp.X).encode.length =
                  2 + (edgeCells (addCliqueList inp.G inp.X).edges).length := by
                rw [hgx_enc]; simp; wr_omega
              dsimp only [gxLen]; wr_omega)
          have h2 : (inp.hp + gxLen ↦ outPtr) * (inp.hp + gxLen + 1 ↦ D.encode.length) ≤
              Assn.block (inp.hp + gxLen) ((inp.hp + gxLen + 2) - (inp.hp + gxLen)) := by
            have : (inp.hp + gxLen ↦ outPtr) * (inp.hp + gxLen + 1 ↦ D.encode.length) =
                Assn.list (inp.hp + gxLen) [outPtr, D.encode.length] := by
              simp only [Assn.list_cons, Assn.list_nil, mul_one]
            rw [this]; exact list_le_block_sub (by simp)
          have hre : Assn.list (inp.hp + 2) (edgeCells (addCliqueList inp.G inp.X).edges) *
              (inp.hp + gxLen ↦ outPtr) * (inp.hp + gxLen + 1 ↦ D.encode.length) *
              Assn.block (inp.hp + gxLen + 2) (outPtr - (inp.hp + gxLen + 2)) =
              Assn.list (inp.hp + 2) (edgeCells (addCliqueList inp.G inp.X).edges) *
              ((inp.hp + gxLen ↦ outPtr) * (inp.hp + gxLen + 1 ↦ D.encode.length)) *
              Assn.block (inp.hp + gxLen + 2) (outPtr - (inp.hp + gxLen + 2)) := by ac_rfl
          rw [hre]
          calc _ ≤ Assn.block (inp.hp + 2) ((inp.hp + gxLen) - (inp.hp + 2)) *
                Assn.block (inp.hp + gxLen) ((inp.hp + gxLen + 2) - (inp.hp + gxLen)) *
                Assn.block (inp.hp + gxLen + 2) (outPtr - (inp.hp + gxLen + 2)) :=
              Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 h2) le_rfl
            _ = _ := by
              rw [block_merge (by wr_omega) (by wr_omega), block_merge (by wr_omega) (by wr_omega)]
        have hfree_drop : Assn.free hp1 (bud - gxLen - leanBud + inp.r) ≤
            Assn.free hp1 inp.r * Assn.gc := by
          rw [Nat.add_comm (bud - gxLen - leanBud) inp.r, Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
        have hcred : 0 ≤ (bud : ℤ) - 6 - 25 - 12 - (rocAddCliqueCost inp.G.m inp.X.length : ℤ) -
            11 - (leanBud : ℤ) - 28 := by
          have h75 : 75 * inp.X.length * inp.X.length = 75 * (inp.X.length * inp.X.length) :=
            Nat.mul_assoc _ _ _
          have hlean_le_z : (leanBud : ℤ) ≤ (L : ℤ) := by exact_mod_cast hlean_le
          dsimp only [bud, L] at hlean_le_z ⊢
          unfold rocPrepRunLeanBud rocAddCliqueCost
          rw [h75]; push_cast at hlean_le_z ⊢; wr_omega
        have hleanHp : leanHp = inp.hp + gxLen := by
          have : gxLen_1 = gxLen := by dsimp only [gxLen]; wr_omega
          wr_omega
        rw [hleanHp]
        have hre : ∀ A B C D E F : Assn,
            A * (B * (C * (D * (E * F)))) = (B * C * D * E) * F * A :=
          fun _ _ _ _ _ _ => by ac_rfl
        rw [hre]
        calc
          _ ≤ Assn.block (inp.hp + 2) (outPtr - (inp.hp + 2)) *
              (Assn.free hp1 inp.r * Assn.gc) * Assn.gc :=
              Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hmid_blk hfree_drop)
                (Assn.credits_le_gc hcred)
          _ = _ := by
              rw [mul_assoc (Assn.block _ _), mul_assoc (Assn.free _ _), Assn.gc_mul_gc, ← mul_assoc]

private lemma pure_eq_one_of {φ : Prop} (h : φ) : (⌜φ⌝ : Assn) = 1 := by
  rw [show φ = True from propext (iff_true_intro h), Assn.pure_true]

/-- Helper initializing the 16-word header at `hdrPtr` in three contiguous chunks (`5 + 7 + 4`). -/
wram_def rocInitHdr16 (st5P st7P st4P : ℕ) (hdrPtr, k, root, bTot, boPtr, bvPtr, tePtr, n, mE, xPtr, a) {
  x := st5P(hdrPtr, k, root, bTot, boPtr, bvPtr)
  x := st7P(hdrPtr + 5, tePtr, 0, 0, 0, 0, 0, 0)
  x := st4P(hdrPtr + 12, n, mE, xPtr, a)
  return 0
}

def rocInitHdr16Spec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (hdrPtr, k, root, bTot, boPtr, bvPtr, tePtr, n, mE, xPtr, a) args =>
    ⌜args = [hdrPtr, k, root, bTot, boPtr, bvPtr, tePtr, n, mE, xPtr, a] ∧
      hdrPtr + 16 < 2 ^ w ∧
      k < 2 ^ w ∧ root < 2 ^ w ∧ bTot < 2 ^ w ∧ boPtr < 2 ^ w ∧ bvPtr < 2 ^ w ∧
      tePtr < 2 ^ w ∧ n < 2 ^ w ∧ mE < 2 ^ w ∧ xPtr < 2 ^ w ∧ a < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list hdrPtr (List.replicate 5 0) *
    Assn.list (hdrPtr + 5) (List.replicate 7 0) *
    Assn.list (hdrPtr + 12) (List.replicate 4 0) *
    $ (200 : ℤ)
  post := fun (hdrPtr, k, root, bTot, boPtr, bvPtr, tePtr, n, mE, xPtr, a) args v =>
    ⌜args = [hdrPtr, k, root, bTot, boPtr, bvPtr, tePtr, n, mE, xPtr, a] ∧ v = 0⌝ *
    Assn.list hdrPtr [k, root, bTot, boPtr, bvPtr] *
    Assn.list (hdrPtr + 5) [tePtr, 0, 0, 0, 0, 0, 0] *
    Assn.list (hdrPtr + 12) [n, mE, xPtr, a]

theorem rocInitHdr16_meets {w : ℕ} {p : Program} {f st5P st7P st4P : ℕ}
    (hp : p.procs[f]? = some (rocInitHdr16 st5P st7P st4P))
    (hst5 : Meets w p st5P ((rocStore5Spec w).withCost fun _ _ => 50))
    (hst7 : Meets w p st7P ((rocStore7Spec w).withCost fun _ _ => 65))
    (hst4 : Meets w p st4P ((rocStore4Spec w).withCost fun _ _ => 40)) :
    Meets w p f (rocInitHdr16Spec w) := by
  sep_enter ⟨hdrPtr, k, root, bTot, boPtr, bvPtr, tePtr, n, mE, xPtr, a⟩
    with hhdr hk hrt hb hbo hbv hte hn hm hx ha hw7
  sep_step from (hdrPtr, k, root, bTot, boPtr, bvPtr, List.replicate 5 0)
  · sep_step from (hdrPtr + 5, tePtr, 0, 0, 0, 0, 0, 0, List.replicate 7 0)
    · sep_step from (hdrPtr + 12, n, mE, xPtr, a, List.replicate 4 0)
      · sep_step

/-- Stage 1b-i: compute unpack buffer addresses and run `rocUnpackDedupTD`, returning `metaPtr`. -/
wram_def rocPrepUnpackOnly (unpackP : ℕ) (n, dPtr, dLen, hp1) {
  k := mem[dPtr]
  teLen := k - 1
  bvPtr := hp1 + k + 1
  tePtr := bvPtr + dLen
  seenPtr := tePtr + teLen + teLen
  metaPtr := seenPtr + n
  x := unpackP(n, dPtr, hp1, bvPtr, tePtr, seenPtr, metaPtr)
  return metaPtr
}

/-- Named input for `rocPrepUnpackOnlySpec`. -/
structure RocPrepUnpackOnlyInput where
  n : ℕ
  D : TreeDecomp
  dPtr : ℕ
  hp1 : ℕ
  r : ℕ

/-- Specification of Stage 1b-i (`rocPrepUnpackOnly`). -/
def rocPrepUnpackOnlySpec (w : ℕ) : Spec RocPrepUnpackOnlyInput where
  pre := fun inp args =>
    let D := inp.D
    let uSpace := (D.k + 1) + D.encode.length + 2 * (D.k - 1) + inp.n + 3
    let cost := rocUnpackDedupTDCost inp.n D.encode.length + 120
    ⌜args = [inp.n, inp.dPtr, D.encode.length, inp.hp1] ∧
      0 < D.k ∧ D.treeEdges.length + 1 = D.k ∧
      (∀ t < D.k, ∀ u ∈ D.bags.getD t [], u < inp.n) ∧
      inp.dPtr + D.encode.length < 2 ^ w ∧
      inp.hp1 + uSpace + inp.r < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list inp.dPtr D.encode *
    Assn.free inp.hp1 (uSpace + inp.r) *
    $ (cost : ℤ)
  post := fun inp args metaPtr =>
    let D := inp.D
    let bvPtr := inp.hp1 + (D.k + 1)
    let tePtr := bvPtr + D.encode.length
    let seenPtr := tePtr + 2 * (D.k - 1)
    let uSpace := (D.k + 1) + D.encode.length + 2 * (D.k - 1) + inp.n + 3
    ⨆ (D' : TreeDecomp) (seenEnd : List ℕ),
      ⌜args = [inp.n, inp.dPtr, D.encode.length, inp.hp1] ∧
        D' = dedupTD D ∧ metaPtr = seenPtr + inp.n ∧ seenEnd.length = inp.n⌝ *
      Assn.list inp.dPtr D.encode *
      Assn.adj inp.hp1 bvPtr D'.k (bagFun D') *
      Assn.list (bvPtr + totalBagSize D') ((List.replicate D.encode.length 0).drop (totalBagSize D')) *
      Assn.list tePtr (edgeCells D'.treeEdges) *
      Assn.list seenPtr seenEnd *
      Assn.list metaPtr [D'.k, totalBagSize D', D'.treeEdges.length] *
      Assn.free (inp.hp1 + uSpace) inp.r

theorem rocPrepUnpackOnly_meets {w : ℕ} {p : Program} {f unpackP : ℕ}
    (hp : p.procs[f]? = some (rocPrepUnpackOnly unpackP))
    (hunpack : Meets w p unpackP ((rocUnpackDedupTDSpec w).withCost fun x _ =>
      rocUnpackDedupTDCost x.1 x.2.1.encode.length)) :
    Meets w p f (rocPrepUnpackOnlySpec w) := by
  sep_enter inp with hk_pos hte_len hbags_lt hdW hhpW hw7
  wr_set D := inp.D
  have hk_le_dLen : D.k ≤ D.encode.length := treeDecomp_k_le_encode_length D
  have htb_le_dLen : totalBagSize D ≤ D.encode.length := totalBagSize_le_encode_length D
  have hd_split : Assn.list inp.dPtr D.encode =
      (inp.dPtr ↦ D.k) * Assn.list (inp.dPtr + 1) (D.bags.flatMap encList ++ encPairs D.treeEdges) := by
    change Assn.list inp.dPtr (D.k :: (D.bags.flatMap encList ++ encPairs D.treeEdges)) = _
    rw [Assn.list_cons]
  wr_set bvPtr := inp.hp1 + (D.k + 1)
  wr_set tePtr := bvPtr + D.encode.length
  wr_set seenPtr := tePtr + 2 * (D.k - 1)
  wr_set metaPtr := seenPtr + inp.n
  wr_set uSpace := (D.k + 1) + D.encode.length + 2 * (D.k - 1) + inp.n + 3
  have hfree2 : Assn.free inp.hp1 (uSpace + inp.r) =
      Assn.list inp.hp1 (List.replicate (D.k + 1) 0) *
      Assn.list bvPtr (List.replicate D.encode.length 0) *
      Assn.list tePtr (List.replicate (2 * (D.k - 1)) 0) *
      Assn.list seenPtr (List.replicate inp.n 0) *
      Assn.list metaPtr (List.replicate 3 0) *
      Assn.free (inp.hp1 + uSpace) inp.r := by
    have hsum : uSpace + inp.r =
        (D.k + 1) + (D.encode.length + (2 * (D.k - 1) + (inp.n + (3 + inp.r)))) := by
      dsimp only [uSpace]; wr_omega
    rw [hsum,
      Assn.free_add inp.hp1 (D.k + 1) _,
      Assn.free_add bvPtr D.encode.length _,
      Assn.free_add tePtr (2 * (D.k - 1)) _,
      Assn.free_add seenPtr inp.n _,
      Assn.free_add metaPtr 3 _]
    have hhp2 : metaPtr + 3 = inp.hp1 + uSpace := by
      dsimp only [uSpace, metaPtr, seenPtr, tePtr, bvPtr]; wr_omega
    rw [hhp2]; simp only [mul_assoc]
  sep_apply hd_split
  sep_step -- k
  sep_apply hd_split.symm
  sep_step -- teLen
  sep_step -- bvPtr
  sep_step -- tePtr
  sep_step -- seenPtr
  sep_step -- metaPtr
  have hbv_eq : bvPtr_1 = bvPtr := by dsimp only [bvPtr]; wr_omega
  have hte_eq : tePtr_1 = tePtr := by dsimp only [tePtr]; wr_omega
  have hseen_eq0 : seenPtr_1 = seenPtr := by dsimp only [seenPtr]; wr_omega
  subst hbv_eq hte_eq hseen_eq0
  sep_apply hfree2
  sep_step from (inp.n, D, List.replicate (D.k + 1) 0, List.replicate D.encode.length 0,
    List.replicate (2 * (D.k - 1)) 0, List.replicate inp.n 0, List.replicate 3 0) -- unpackP
  · sep_step -- return metaPtr

/-- Stage 1b-ii: read `n, mE, bTot`, locate root bag containing `X` via `findRootP`, and initialize
the 16-word header via `initHdrP`. -/
wram_def rocPrepRootHdr (findRootP initHdrP : ℕ)
    (gPtr, xPtr, a, k, boPtr, bvPtr, tePtr, metaPtr, hdrPtr) {
  n := mem[gPtr]
  mE := mem[gPtr + 1]
  bTot := mem[metaPtr + 1]
  root := findRootP(n, xPtr, a, k, boPtr, bvPtr, metaPtr - n)
  x := initHdrP(hdrPtr, k, root, bTot, boPtr, bvPtr, tePtr, n, mE, xPtr, a)
  return 0
}

/-- Named input for `rocPrepRootHdrSpec`. -/
structure RocPrepRootHdrInput where
  G : Graph
  X : List ℕ
  D' : TreeDecomp
  seenEnd : List ℕ
  gPtr : ℕ
  xPtr : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  metaPtr : ℕ
  hdrPtr : ℕ

/-- Specification of Stage 1b-ii (`rocPrepRootHdr`). -/
def rocPrepRootHdrSpec (w : ℕ) : Spec RocPrepRootHdrInput where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let cost := rocFindRootBagCost inp.G.n inp.X.length k bTot + 300
    ⌜args = [inp.gPtr, inp.xPtr, inp.X.length, k, inp.boPtr, inp.bvPtr, inp.tePtr, inp.metaPtr, inp.hdrPtr] ∧
      inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      (∀ t < k, ∀ u ∈ bagFun inp.D' t, u < inp.G.n) ∧
      inp.seenEnd.length = inp.G.n ∧ inp.G.n ≤ inp.metaPtr ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.boPtr + (k + 1) < 2 ^ w ∧
      inp.bvPtr + bTot < 2 ^ w ∧
      inp.tePtr < 2 ^ w ∧
      inp.metaPtr + 3 < 2 ^ w ∧
      inp.hdrPtr + 16 < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list (inp.metaPtr - inp.G.n) inp.seenEnd *
    Assn.list inp.metaPtr [k, bTot, inp.D'.treeEdges.length] *
    Assn.list inp.hdrPtr (List.replicate 5 0) *
    Assn.list (inp.hdrPtr + 5) (List.replicate 7 0) *
    Assn.list (inp.hdrPtr + 12) (List.replicate 4 0) *
    $ (cost : ℤ)
  post := fun inp args v =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    ⨆ (rt : ℕ) (markEnd : List ℕ),
      ⌜args = [inp.gPtr, inp.xPtr, inp.X.length, k, inp.boPtr, inp.bvPtr, inp.tePtr, inp.metaPtr, inp.hdrPtr] ∧
        v = 0 ∧ rt = findRootBagIdx inp.X k (bagFun inp.D') ∧ markEnd.length = inp.G.n⌝ *
      Assn.list inp.gPtr inp.G.encode *
      Assn.list inp.xPtr inp.X *
      Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
      Assn.list (inp.metaPtr - inp.G.n) markEnd *
      Assn.list inp.metaPtr [k, bTot, inp.D'.treeEdges.length] *
      Assn.list inp.hdrPtr [k, rt, bTot, inp.boPtr, inp.bvPtr] *
      Assn.list (inp.hdrPtr + 5) [inp.tePtr, 0, 0, 0, 0, 0, 0] *
      Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length]

theorem rocPrepRootHdr_meets {w : ℕ} {p : Program} {f findRootP initHdrP : ℕ}
    (hp : p.procs[f]? = some (rocPrepRootHdr findRootP initHdrP))
    (hroot : Meets w p findRootP ((rocFindRootBagSpec w).withCost fun x _ =>
      rocFindRootBagCost x.1 x.2.1.length x.2.2.1 (start x.2.2.2.1 x.2.2.1)))
    (hinit : Meets w p initHdrP (rocInitHdr16Spec w)) :
    Meets w p f (rocPrepRootHdrSpec w) := by
  sep_enter inp with hXnd hXlt hbags hseen hmn hgW hxW hboW hbvW hteW hmetaW hhdrW hw7
  wr_set k := inp.D'.k
  wr_set bTot := totalBagSize inp.D'
  have hg_split : Assn.list inp.gPtr inp.G.encode =
      (inp.gPtr ↦ inp.G.n) * (inp.gPtr + 1 ↦ inp.G.m) * Assn.list (inp.gPtr + 2) (edgeCells inp.G.edges) := by
    change Assn.list inp.gPtr (inp.G.n :: inp.G.m :: edgeCells inp.G.edges) = _
    simp only [Assn.list_cons, mul_assoc]
  have hmeta_split : Assn.list inp.metaPtr [k, bTot, inp.D'.treeEdges.length] =
      (inp.metaPtr ↦ k) * (inp.metaPtr + 1 ↦ bTot) * (inp.metaPtr + 2 ↦ inp.D'.treeEdges.length) := by
    simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc]
  sep_apply hg_split
  sep_step -- n
  sep_step -- mE
  sep_apply hg_split.symm
  sep_apply hmeta_split
  sep_step -- bTot
  sep_apply hmeta_split.symm
  have hbvW' : inp.bvPtr + start (bagFun inp.D') k < 2 ^ w := hbvW
  sep_step from (inp.G.n, inp.X, k, bagFun inp.D', inp.seenEnd) -- findRootP
  · obtain ⟨rt, hrt_def⟩ : ∃ x, x = findRootBagIdx inp.X k (bagFun inp.D') := ⟨_, rfl⟩
    rw [← hrt_def] at hroot_1
    have hrt_eq : root = rt := ‹_›
    subst root
    sep_step from (inp.hdrPtr, k, rt, bTot, inp.boPtr, inp.bvPtr, inp.tePtr,
      inp.G.n, inp.G.m, inp.xPtr, inp.X.length) -- initHdrP
    · sep_step -- return 0
      dsimp only [k, bTot, totalBagSize]; wr_omega

/-- Stage 1b: unpack and deduplicate `D` at `dPtr` via `unpackOnlyP`, locate root bag `r`
containing `X` and initialize the 16-word header via `rootHdrP`, and return `hp2`. -/
wram_def rocPrepUnpackRoot (unpackOnlyP rootHdrP : ℕ) (gPtr, xPtr, a, dPtr, dLen, hdrPtr, hp1) {
  n := mem[gPtr]
  k := mem[dPtr]
  bvPtr := hp1 + k + 1
  tePtr := bvPtr + dLen
  metaPtr := unpackOnlyP(n, dPtr, dLen, hp1)
  x := rootHdrP(gPtr, xPtr, a, k, hp1, bvPtr, tePtr, metaPtr, hdrPtr)
  return metaPtr + 3
}

/-- Named input for Stage 1b (`rocPrepUnpackRoot`). -/
structure RocPrepUnpackInput where
  G : Graph
  X : List ℕ
  m : ℕ
  D : TreeDecomp
  gPtr : ℕ
  xPtr : ℕ
  dPtr : ℕ
  hdrPtr : ℕ
  hp1 : ℕ
  r : ℕ

/-- Packaged output of Stage 1b (`rocPrepUnpackRoot`), keeping `D'` and `root` opaque to callers. -/
structure RocPrepUnpackOut (G : Graph) (X : List ℕ) (m : ℕ) (D : TreeDecomp) where
  D' : TreeDecomp
  root : ℕ
  hD' : D' = dedupTD D
  hk : D'.k = D.k
  hLean : D'.IsLean (addCliqueGraph G X.toFinset) m
  hD_G : D'.IsTreeDecomposition G
  hBnd : ∀ t < D'.k, (bagFun D' t).Nodup
  hroot_lt : root < D'.k
  hrX : X.toFinset ⊆ D'.bag root
  hte : D'.treeEdges.length + 1 = D'.k
  hk_le : D'.k ≤ D.encode.length
  hbTot_le : totalBagSize D' ≤ D.encode.length

/-- Specification of Stage 1b (`rocPrepUnpackRoot`). -/
def rocPrepUnpackRootSpec (w : ℕ) : Spec RocPrepUnpackInput where
  pre := fun inp args =>
    let bud := rocPrepUnpackRootBud inp.G.n inp.X.length inp.D.encode.length
    ⌜args = [inp.gPtr, inp.xPtr, inp.X.length, inp.dPtr, inp.D.encode.length, inp.hdrPtr, inp.hp1] ∧
      inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.D.IsLean (addCliqueList inp.G inp.X) inp.m ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.dPtr + inp.D.encode.length < 2 ^ w ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.hp1 + bud + inp.r < 2 ^ w ∧
      7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.list inp.dPtr inp.D.encode *
    Assn.list inp.hdrPtr (List.replicate 5 0) *
    Assn.list (inp.hdrPtr + 5) (List.replicate 7 0) *
    Assn.list (inp.hdrPtr + 12) (List.replicate 4 0) *
    Assn.free inp.hp1 (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp2 =>
    let bud := rocPrepUnpackRootBud inp.G.n inp.X.length inp.D.encode.length
    let bvPtr := inp.hp1 + (inp.D.k + 1)
    let tePtr := bvPtr + inp.D.encode.length
    ⨆ (u : RocPrepUnpackOut inp.G inp.X inp.m inp.D),
      ⌜args = [inp.gPtr, inp.xPtr, inp.X.length, inp.dPtr, inp.D.encode.length, inp.hdrPtr, inp.hp1] ∧
        bvPtr + totalBagSize u.D' ≤ tePtr ∧
        tePtr + 2 * u.D'.treeEdges.length ≤ hp2 ∧ hp2 ≤ inp.hp1 + bud⌝ *
      Assn.list inp.gPtr inp.G.encode *
      Assn.list inp.xPtr inp.X *
      Assn.list inp.dPtr inp.D.encode *
      Assn.list inp.hdrPtr [u.D'.k, u.root, totalBagSize u.D', inp.hp1, bvPtr] *
      Assn.list (inp.hdrPtr + 5) [tePtr, 0, 0, 0, 0, 0, 0] *
      Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
      Assn.adj inp.hp1 bvPtr u.D'.k (bagFun u.D') *
      Assn.block (bvPtr + totalBagSize u.D') (tePtr - (bvPtr + totalBagSize u.D')) *
      Assn.list tePtr (edgeCells u.D'.treeEdges) *
      Assn.block (tePtr + 2 * u.D'.treeEdges.length) (hp2 - (tePtr + 2 * u.D'.treeEdges.length)) *
      Assn.free hp2 inp.r

private lemma rocUnpack_finish (C C1 F G J A B E H I D0 D1 D2 F' H' J' : Assn)
    (hF : F ≤ F') (hHI : H * I ≤ H') (hJ : J ≤ J' * Assn.gc) (hC : C ≤ Assn.gc) :
    C * (C1 * (F * (G * (J * (A * (B * (E * (H * (I * (D0 * (D1 * D2))))))))))) ≤
    A * B * C1 * D0 * D1 * D2 * E * F' * G * H' * J' * Assn.gc := by
  have h1 : C * (C1 * (F * (G * (J * (A * (B * (E * (H * (I * (D0 * (D1 * D2))))))))))) =
      (A * B * C1 * D0 * D1 * D2 * E * G) * F * (H * I) * J * C := by ac_rfl
  have h2 : (A * B * C1 * D0 * D1 * D2 * E * G) * F' * H' * (J' * Assn.gc) * Assn.gc =
      A * B * C1 * D0 * D1 * D2 * E * F' * G * H' * J' * (Assn.gc * Assn.gc) := by ac_rfl
  rw [h1]
  refine (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le le_rfl hF) hHI) hJ) hC).trans (le_of_eq ?_)
  rw [h2, Assn.gc_mul_gc]

private lemma rocUnpackRoot_props {G : Graph} {X : List ℕ} {m : ℕ} {D D' : TreeDecomp}
    (hXnd : X.Nodup) (hXlt : ∀ v ∈ X, v < G.n)
    (hDlean : D.IsLean (addCliqueList G X) m) (hD'_def : D' = dedupTD D) :
    0 < D.k ∧ D.treeEdges.length + 1 = D.k ∧ D.k ≤ D.encode.length ∧ totalBagSize D ≤ D.encode.length ∧
    (∀ t < D.k, ∀ u ∈ D.bags.getD t [], u < G.n) ∧
    D'.k = D.k ∧ D'.treeEdges = D.treeEdges ∧ totalBagSize D' ≤ totalBagSize D ∧
    D'.IsLean (addCliqueGraph G X.toFinset) m ∧ D'.IsTreeDecomposition G ∧
    (∀ t < D'.k, (bagFun D' t).Nodup) ∧
    (∀ t < D'.k, ∀ u ∈ bagFun D' t, u < G.n) ∧
    (findRootBagIdx X D'.k (bagFun D') < D'.k ∧ X.toFinset ⊆ D'.bag (findRootBagIdx X D'.k (bagFun D'))) := by
  have hD_td : D.IsTreeDecomposition (addCliqueList G X) := hDlean.1
  have hk_pos : 0 < D.k := by
    have := hD_td.2.2.1.connected.nonempty; exact Fin.pos (Classical.arbitrary (Fin D.k))
  have hD'_lean_list : D'.IsLean (addCliqueList G X) m := hD'_def ▸ dedupTD_isLean hDlean
  have hD'_G : D'.IsTreeDecomposition G := isTreeDecomp_of_addCliqueList hD'_lean_list.1
  have hD'_Bnd : ∀ t < D'.k, (bagFun D' t).Nodup := hD'_def ▸ dedupTD_bags_nodup D
  exact ⟨hk_pos, treeEdges_length_add_one hD_td ⟨0, hk_pos⟩,
    treeDecomp_k_le_encode_length D, totalBagSize_le_encode_length D,
    fun t ht u hu => hD_td.2.2.2.2.1 ⟨t, ht⟩ u ((mem_bag_iff_mem_bagFun D t u).mpr hu),
    hD'_def ▸ dedupTD_k D, by rw [hD'_def]; rfl, hD'_def ▸ dedupTD_totalBagSize_le D,
    isLean_addCliqueGraph_of_addCliqueList hXlt hD'_lean_list, hD'_G, hD'_Bnd,
    fun t ht u hu => hD'_G.2.2.2.2.1 ⟨t, ht⟩ u ((mem_bag_iff_mem_bagFun D' t u).mpr hu),
    findRootBagIdx_spec hD'_lean_list.1 hXnd hXlt hD'_Bnd⟩

private lemma rocUnpackRoot_blk3 {seenPtr metaPtr hp2 n : ℕ} {markEnd : List ℕ} {a b c : ℕ}
    (hm : markEnd.length = n) (h1 : seenPtr + n = metaPtr) (h2 : metaPtr + 3 = hp2) :
    Assn.list seenPtr markEnd * Assn.list metaPtr [a, b, c] ≤ Assn.block seenPtr (hp2 - seenPtr) := by
  calc _ ≤ Assn.block seenPtr (metaPtr - seenPtr) * Assn.block metaPtr (hp2 - metaPtr) :=
      Assn.mul_le_mul_of_le (list_le_block_sub (by wr_omega)) (list_le_block_sub (by simp; wr_omega))
    _ = _ := block_merge (by wr_omega) (by wr_omega)

theorem rocPrepUnpackRoot_meets {w : ℕ} {p : Program}
    {f unpackOnlyP rootHdrP : ℕ}
    (hp : p.procs[f]? = some (rocPrepUnpackRoot unpackOnlyP rootHdrP))
    (hunpack : Meets w p unpackOnlyP (rocPrepUnpackOnlySpec w))
    (hrootHdr : Meets w p rootHdrP (rocPrepRootHdrSpec w)) :
    Meets w p f (rocPrepUnpackRootSpec w) := by
  sep_enter inp with hG hXnd hXlt hDlean hgW hxW hdW hhdrW hhpW hw7
  wr_set D := inp.D
  wr_set bud := rocPrepUnpackRootBud inp.G.n inp.X.length D.encode.length
  obtain ⟨hk_pos, hte_len, hk_le_dLen, htb_le_dLen, hD_bags_lt,
    hDk_eq, hDte_eq, hDbTot_le, hD_lean, hD_G, hD_Bnd, hD_bags_lt', hroot_spec⟩ :=
    rocUnpackRoot_props hXnd hXlt hDlean (D' := dedupTD D) rfl
  wr_set bvPtr := inp.hp1 + (D.k + 1)
  wr_set tePtr := bvPtr + D.encode.length
  wr_set seenPtr := tePtr + 2 * (D.k - 1)
  wr_set metaPtr := seenPtr + inp.G.n
  wr_set hp2 := metaPtr + 3
  wr_set uSpace := (D.k + 1) + D.encode.length + 2 * (D.k - 1) + inp.G.n + 3
  have huSpace_le : uSpace ≤ bud := by
    unfold bud rocPrepUnpackRootBud; dsimp only [uSpace]; wr_omega
  have hhp2_eq : inp.hp1 + uSpace = hp2 := by
    dsimp only [hp2, metaPtr, seenPtr, tePtr, bvPtr, uSpace]; wr_omega
  obtain ⟨remU, hremU⟩ : ∃ x, x = bud - uSpace + inp.r := ⟨_, rfl⟩
  have hpre_split :
      Assn.list inp.gPtr inp.G.encode * Assn.list inp.dPtr D.encode * Assn.free inp.hp1 (bud + inp.r) =
      (inp.gPtr ↦ inp.G.n) * Assn.list (inp.gPtr + 1) (inp.G.m :: edgeCells inp.G.edges) *
      ((inp.dPtr ↦ D.k) * Assn.list (inp.dPtr + 1) (D.bags.flatMap encList ++ encPairs D.treeEdges)) *
      Assn.free inp.hp1 (uSpace + remU) := by
    have hg : Assn.list inp.gPtr inp.G.encode =
        (inp.gPtr ↦ inp.G.n) * Assn.list (inp.gPtr + 1) (inp.G.m :: edgeCells inp.G.edges) := by
      change Assn.list inp.gPtr (inp.G.n :: inp.G.m :: edgeCells inp.G.edges) = _
      rw [Assn.list_cons]
    have hd : Assn.list inp.dPtr D.encode =
        (inp.dPtr ↦ D.k) * Assn.list (inp.dPtr + 1) (D.bags.flatMap encList ++ encPairs D.treeEdges) := by
      change Assn.list inp.dPtr (D.k :: (D.bags.flatMap encList ++ encPairs D.treeEdges)) = _
      rw [Assn.list_cons]
    have hf : Assn.free inp.hp1 (bud + inp.r) = Assn.free inp.hp1 (uSpace + remU) :=
      congrArg (Assn.free inp.hp1) (by wr_omega)
    rw [hg, hd, hf]
  have hgd_merge :
      (inp.gPtr ↦ inp.G.n) * Assn.list (inp.gPtr + 1) (inp.G.m :: edgeCells inp.G.edges) *
      (inp.dPtr ↦ D.k) * Assn.list (inp.dPtr + 1) (D.bags.flatMap encList ++ encPairs D.treeEdges) =
      Assn.list inp.gPtr inp.G.encode * Assn.list inp.dPtr D.encode := by
    have hg : Assn.list inp.gPtr inp.G.encode =
        (inp.gPtr ↦ inp.G.n) * Assn.list (inp.gPtr + 1) (inp.G.m :: edgeCells inp.G.edges) := by
      change Assn.list inp.gPtr (inp.G.n :: inp.G.m :: edgeCells inp.G.edges) = _
      rw [Assn.list_cons]
    have hd : Assn.list inp.dPtr D.encode =
        (inp.dPtr ↦ D.k) * Assn.list (inp.dPtr + 1) (D.bags.flatMap encList ++ encPairs D.treeEdges) := by
      change Assn.list inp.dPtr (D.k :: (D.bags.flatMap encList ++ encPairs D.treeEdges)) = _
      rw [Assn.list_cons]
    rw [hg, hd]; ac_rfl
  sep_apply hpre_split
  sep_step -- n
  sep_step -- k
  sep_apply hgd_merge
  sep_step -- bvPtr
  sep_step -- tePtr
  have hn_eq : n = inp.G.n := ‹_›
  have hbv_eq : bvPtr_1 = bvPtr := by dsimp only [bvPtr]; wr_omega
  have hte_eq : tePtr_1 = tePtr := by dsimp only [tePtr]; wr_omega
  subst hn_eq hbv_eq hte_eq
  sep_step from ⟨inp.G.n, D, inp.dPtr, inp.hp1, remU⟩ -- unpackOnlyP
  · have hD'_def : D' = dedupTD D := ‹_›
    subst D'
    have hmeta_eq : metaPtr_1 = metaPtr := ‹_›
    subst hmeta_eq
    have hmeta_sub : seenPtr = metaPtr - inp.G.n := by dsimp only [metaPtr]; wr_omega
    sep_apply (congrArg (fun x => Assn.list x seenEnd) hmeta_sub)
    sep_step from ⟨inp.G, inp.X, dedupTD D, seenEnd, inp.gPtr, inp.xPtr, inp.hp1, bvPtr, tePtr,
      metaPtr, inp.hdrPtr⟩ -- rootHdrP
    · have hrt_def : rt = findRootBagIdx inp.X (dedupTD D).k (bagFun (dedupTD D)) := ‹_›
      rw [← hrt_def] at hroot_spec
      have hblk2 : Assn.list (bvPtr + totalBagSize (dedupTD D))
          ((List.replicate D.encode.length 0).drop (totalBagSize (dedupTD D))) ≤
          Assn.block (bvPtr + totalBagSize (dedupTD D)) (tePtr - (bvPtr + totalBagSize (dedupTD D))) :=
        list_le_block_sub (by dsimp only [tePtr]; simp; wr_omega)
      have hblk3 : Assn.list (metaPtr - inp.G.n) markEnd *
          Assn.list metaPtr [(dedupTD D).k, totalBagSize (dedupTD D), (dedupTD D).treeEdges.length] ≤
          Assn.block (tePtr + 2 * (dedupTD D).treeEdges.length)
            (hp2 - (tePtr + 2 * (dedupTD D).treeEdges.length)) := by
        rw [← hmeta_sub, show tePtr + 2 * (dedupTD D).treeEdges.length = seenPtr by
          dsimp only [seenPtr]; rw [hDte_eq]; wr_omega]
        exact rocUnpackRoot_blk3 (by assumption : markEnd.length = inp.G.n) rfl rfl
      have hfree_drop : Assn.free (inp.hp1 + uSpace) remU ≤ Assn.free hp2 inp.r * Assn.gc := by
        rw [hhp2_eq, hremU, Nat.add_comm (bud - uSpace) inp.r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      refine SE.ret ((EvalsTo.reg _).add (EvalsTo.const (by wr_omega)) (by
        dsimp only [argRegs]
        change metaPtr + 3 < 2 ^ w
        dsimp only [metaPtr, seenPtr, tePtr, bvPtr, uSpace] at huSpace_le ⊢; wr_omega)) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocPrepUnpackRootSpec, Expr.size]
      rw [show [inp.gPtr, inp.xPtr, inp.X.length, inp.dPtr, D.encode.length, inp.hdrPtr,
        inp.hp1, inp.G.n, D.k, bvPtr, tePtr, metaPtr, 0].getD 11 0 = metaPtr from rfl]
      let u : RocPrepUnpackOut inp.G inp.X inp.m inp.D :=
        { D' := dedupTD D
          root := rt
          hD' := rfl
          hk := hDk_eq
          hLean := hD_lean
          hD_G := hD_G
          hBnd := hD_Bnd
          hroot_lt := hroot_spec.1
          hrX := hroot_spec.2
          hte := by rw [hDte_eq]; wr_omega
          hk_le := hDk_eq.symm ▸ hk_le_dLen
          hbTot_le := le_trans hDbTot_le htb_le_dLen }
      have hcred : 0 ≤ (bud : ℤ) - (rocUnpackDedupTDCost inp.G.n D.encode.length + 120 : ℤ) -
          (rocFindRootBagCost inp.G.n inp.X.length (dedupTD D).k (totalBagSize (dedupTD D)) + 300 : ℤ) - 100 := by
        unfold bud rocPrepUnpackRootBud rocUnpackDedupTDCost rocFindRootBagCost
        rw [hDk_eq]; push_cast; wr_omega
      rw [Assn.iSup_mul]
      refine Assn.le_iSup_of u ?_
      rw [pure_eq_one_of (⟨rfl, by dsimp only [u, tePtr]; wr_omega,
        by dsimp only [u, hp2, metaPtr, seenPtr]; rw [hDte_eq]; wr_omega, by wr_omega⟩ :
          [inp.gPtr, inp.xPtr, inp.X.length, inp.dPtr, D.encode.length, inp.hdrPtr, inp.hp1] =
          [inp.gPtr, inp.xPtr, inp.X.length, inp.dPtr, inp.D.encode.length, inp.hdrPtr, inp.hp1] ∧
          bvPtr + totalBagSize u.D' ≤ tePtr ∧
          tePtr + 2 * u.D'.treeEdges.length ≤ hp2 ∧ hp2 ≤ inp.hp1 + bud), one_mul]
      dsimp only [u]
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact rocUnpack_finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hblk2 hblk3 hfree_drop (Assn.credits_le_gc (by wr_omega))

/-! ## Section 4: Stage 2 — Tree rooting, parents, and highest bags (`rocRootTree`) -/

/-- Stage 2: root `D'` at `root`, compute `dist` via `doubleEdges` + `adjBuild` + `bfs`,
compute `parent` via `findParents`, and compute `highest` via `findHighest`.
Returns `h + setupSpace n k teLen`. -/
wram_def rocRootTree (dblP adjP bfsP fillP parP highP : ℕ)
    (n, k, root, tePtr, teLen, bagOff, bagVerts, h) {
  x := dblP(tePtr, teLen, h)
  h1 := adjP(h, k, teLen + teLen, h + 4 * teLen)
  h2 := bfsP(h + 4 * teLen, h + 4 * teLen + k + 1, k, root, h1)
  x := fillP(h2, k, root)
  x := parP(tePtr, teLen, h1, h2)
  x := fillP(h2 + k, n, k)
  x := highP(k, bagOff, bagVerts, h1, h2 + k)
  return h2 + k + n
}

/-- Specification of Stage 2 (`rocRootTree`), keeping contiguous `Assn.block` ownership on all
scratch buffers inside `[h, h + setupSpace n k teLen)`. -/
def rocRootTreeSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List (ℕ × ℕ) × (ℕ → List ℕ) × ℕ) where
  pre := fun (n, k, root, TE, bags, rem) args =>
    ⨆ (tePtr : ℕ) (bo : ℕ) (bv : ℕ) (h : ℕ),
      ⌜args = [n, k, root, tePtr, TE.length, bo, bv, h] ∧
        root < k ∧
        (∀ e ∈ TE, e.1 < k ∧ e.2 < k) ∧
        (∀ t < k, ∀ v ∈ bags t, v < n) ∧
        h + setupSpace n k TE.length + rem < 2 ^ w ∧
        4 < 2 ^ w⌝ *
      Assn.list tePtr (edgeCells TE) * Assn.adj bo bv k bags *
      Assn.free h (setupSpace n k TE.length + rem) *
      $ ((rocRootTreeCost n k TE.length (start bags k) + setupSpace n k TE.length) : ℤ)
  post := fun (n, k, root, TE, bags, rem) args r =>
    ⨆ (tePtr : ℕ) (bo : ℕ) (bv : ℕ) (h : ℕ) (dist : List ℕ) (par : List ℕ) (high : List ℕ),
      let distPtr := h + 4 * TE.length + k + 1 + 2 * TE.length
      let parPtr := distPtr + k + k
      let highPtr := parPtr + k
      ⌜args = [n, k, root, tePtr, TE.length, bo, bv, h] ∧
        BfsDist k (adjOf (doubleEdgeList TE)) root dist ∧
        par = computeParents TE dist (List.replicate k root) ∧
        high = computeHighest k bags dist (List.replicate n k) ∧
        r = h + setupSpace n k TE.length⌝ *
      Assn.list tePtr (edgeCells TE) * Assn.adj bo bv k bags *
      Assn.block h (distPtr - h) *
      Assn.list distPtr dist *
      Assn.block (distPtr + k) k *
      Assn.list parPtr par *
      Assn.list highPtr high *
      Assn.free (h + setupSpace n k TE.length) rem

private theorem adjBuild_meets_free {w : ℕ} {p : Program} {adjP : ℕ}
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length)) :
    Meets w p adjP
      ({ pre := fun (x : ℕ × List (ℕ × ℕ) × ℕ) args => ⨆ (ep : ℕ) (h : ℕ),
          ⌜args = [ep, x.1, x.2.1.length, h] ∧ (∀ e ∈ x.2.1, e.1 < x.1) ∧
            h + (x.1 + 1 + x.2.1.length) < 2 ^ w⌝ *
          Assn.list ep (edgeCells x.2.1) * Assn.free h (x.1 + 1 + x.2.1.length + x.2.2) *
          $ ((adjBuildCost x.1 x.2.1.length : ℤ) + ((x.1 + 1 + x.2.1.length + x.2.2 : ℕ) : ℤ)),
         post := fun (x : ℕ × List (ℕ × ℕ) × ℕ) args v => ⨆ (ep : ℕ) (h : ℕ),
          ⌜args = [ep, x.1, x.2.1.length, h] ∧ v = h + x.1 + 1 + x.2.1.length⌝ *
          Assn.list ep (edgeCells x.2.1) * Assn.adj h (h + x.1 + 1) x.1 (adjOf x.2.1) *
          Assn.free (h + (x.1 + 1 + x.2.1.length)) x.2.2 * $ (x.2.2 : ℤ) } :
        Spec (ℕ × List (ℕ × ℕ) × ℕ)) := by
  convert hadj using 1
  congr 1
  · funext x args
    simp only [adjBuildSpec, Assn.tank, Assn.iSup_mul]
    refine iSup_congr fun ep => iSup_congr fun h => ?_
    rw [Assn.credits_add]; simp only [Nat.cast_add, Nat.cast_one]; ac_rfl
  · funext x args v
    simp only [adjBuildSpec, Assn.tank]
    refine iSup_congr fun ep => iSup_congr fun h => ?_
    ac_rfl

private theorem bfs_meets_free {w : ℕ} {p : Program} {bfsP : ℕ}
    (hbfs : Meets w p bfsP ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1))) :
    Meets w p bfsP
      ({ pre := fun (x : ℕ × (ℕ → List ℕ) × ℕ × ℕ) args => ⨆ (o : ℕ) (b : ℕ) (h : ℕ),
          ⌜args = [o, b, x.1, x.2.2.1, h] ∧ x.2.2.1 < x.1 ∧
            (∀ u < x.1, ∀ v ∈ x.2.1 u, v < x.1) ∧ h + x.1 + x.1 < 2 ^ w⌝ *
          Assn.adj o b x.1 x.2.1 * Assn.free h (x.1 + x.1 + x.2.2.2) *
          $ ((bfsCost x.1 (start x.2.1 x.1) : ℤ) + ((x.1 + x.1 + x.2.2.2 : ℕ) : ℤ)),
         post := fun (x : ℕ × (ℕ → List ℕ) × ℕ × ℕ) args v => ⨆ (o : ℕ) (b : ℕ) (h : ℕ),
          ⌜args = [o, b, x.1, x.2.2.1, h] ∧ v = h + x.1 + x.1⌝ *
          Assn.adj o b x.1 x.2.1 * Assn.dists h x.1 x.2.1 x.2.2.1 *
          Assn.block (h + x.1) x.1 * Assn.free (h + (x.1 + x.1)) x.2.2.2 * $ (x.2.2.2 : ℤ) } :
        Spec (ℕ × (ℕ → List ℕ) × ℕ × ℕ)) := by
  convert hbfs using 1
  congr 1
  · funext x args
    simp only [bfsSpec, Assn.tank, Assn.iSup_mul]
    refine iSup_congr fun o => iSup_congr fun b => iSup_congr fun h => ?_
    rw [Assn.credits_add]; simp only [Nat.cast_add]; ac_rfl
  · funext x args v
    simp only [bfsSpec, Assn.tank]
    refine iSup_congr fun o => iSup_congr fun b => iSup_congr fun h => ?_
    ac_rfl

theorem rocRootTree_meets {w : ℕ} {p : Program}
    {f dblP adjP bfsP fillP parP highP : ℕ}
    (hp : p.procs[f]? = some (rocRootTree dblP adjP bfsP fillP parP highP))
    (hdbl : Meets w p dblP ((doubleEdgesSpec w).withCost fun x _ => 80 * x.1.length + 25))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (hbfs : Meets w p bfsP ((bfsSpec w).withCost fun x _ => bfsCost x.1 (start x.2.1 x.1)))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hpar : Meets w p parP ((findParentsSpec w).withCost fun x _ => 65 * x.2.1.length + 25))
    (hhigh : Meets w p highP ((findHighestSpec w).withCost fun x _ =>
      65 * start x.2.2.1 x.2.1 + 75 * x.2.1 + 20)) :
    Meets w p f (rocRootTreeSpec w) := by
  sep_enter ⟨n, k, root, TE, bags, rem⟩ with hroot hTE hbags hspace hw4
  have hdbl_lt : ∀ x ∈ doubleEdgeList TE, x.1 < k := by
    intro x hx
    simp only [doubleEdgeList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ⟨e, he, h1 | h2⟩
    · rw [h1]; exact (hTE e he).1
    · rw [h2]; exact (hTE e he).2
  have hadj_lt : ∀ u < k, ∀ v ∈ adjOf (doubleEdgeList TE) u, v < k := by
    intro u _ v hv
    simp only [adjOf, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
    rcases hv with ⟨e, ⟨he, _⟩, rfl⟩
    simp only [doubleEdgeList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ⟨e', he', h1 | h2⟩
    · rw [h1]; exact (hTE e' he').2
    · rw [h2]; exact (hTE e' he').1
  have hstart_dbl : start (adjOf (doubleEdgeList TE)) k = 2 * TE.length := by
    rw [start_adjOf_eq hdbl_lt, length_doubleEdgeList]
  have hadj' := adjBuild_meets_free hadj
  have hbfs' := bfs_meets_free hbfs
  clear hadj hbfs
  have hsp_split :
      Assn.free h (setupSpace n k TE.length + rem) =
      Assn.list h (List.replicate (4 * TE.length) 0) *
      Assn.free (h + 4 * TE.length) ((k + 1 + (doubleEdgeList TE).length) + (k + k)) *
      Assn.list (h + 4 * TE.length + (k + 1 + 2 * TE.length) + (k + k)) (List.replicate k 0) *
      Assn.list (h + 4 * TE.length + (k + 1 + 2 * TE.length) + (k + k) + k) (List.replicate n 0) *
      Assn.free (h + setupSpace n k TE.length) rem := by
    have h1 : setupSpace n k TE.length + rem =
        4 * TE.length + (((k + 1 + (doubleEdgeList TE).length) + (k + k)) + (k + (n + rem))) := by
      unfold setupSpace; rw [length_doubleEdgeList]; wr_omega
    rw [h1,
      Assn.free_add h (4 * TE.length) _,
      Assn.free_add' (h + 4 * TE.length) ((k + 1 + (doubleEdgeList TE).length) + (k + k)) _,
      Assn.free_add (h + 4 * TE.length + ((k + 1 + (doubleEdgeList TE).length) + (k + k))) k _,
      Assn.free_add (h + 4 * TE.length + ((k + 1 + (doubleEdgeList TE).length) + (k + k)) + k) n _]
    have hp1 : h + 4 * TE.length + (k + 1 + (doubleEdgeList TE).length + (k + k)) =
        h + 4 * TE.length + (k + 1 + 2 * TE.length) + (k + k) := by
      rw [length_doubleEdgeList]; wr_omega
    have hp2 : h + 4 * TE.length + (k + 1 + 2 * TE.length) + (k + k) + k + n =
        h + setupSpace n k TE.length := by
      unfold setupSpace; wr_omega
    rw [hp1, hp2]
    ac_rfl
  sep_apply hsp_split
  sep_step -- dblP
  sep_step from (k, doubleEdgeList TE, k + k) -- adjP
  · have hh1_2k : h1 + k + k < 2 ^ w := by
      unfold setupSpace at hspace; rw [length_doubleEdgeList] at hh1; wr_omega
    sep_step from (k, adjOf (doubleEdgeList TE), root, 0) -- bfsP
    sep_apply dists_unfold_roc (h + 4 * TE.length + k + 1 + (doubleEdgeList TE).length) k
      (adjOf (doubleEdgeList TE)) root
    have hD_len : D.length = k := (by assumption : BfsDist k (adjOf (doubleEdgeList TE)) root D).1
    sep_step -- fillP par
    sep_step from (k, TE, D, List.replicate k root) -- parP
    · sep_step -- fillP high
      · sep_step from (n, k, bags, D) -- highP
        · sep_step -- return h2 + k + n
          · unfold setupSpace at hspace; rw [length_doubleEdgeList] at hh1; wr_omega
          · unfold setupSpace at hspace; rw [length_doubleEdgeList] at hh1; wr_omega
          · have hblk : Assn.list h (edgeCells (doubleEdgeList TE)) *
                Assn.adj (h + 4 * TE.length) (h + 4 * TE.length + k + 1) k (adjOf (doubleEdgeList TE)) ≤
                Assn.block h ((h + 4 * TE.length + k + 1 + 2 * TE.length) - h) := by
              have h1 : Assn.list h (edgeCells (doubleEdgeList TE)) ≤
                  Assn.block h ((h + 4 * TE.length) - h) :=
                list_le_block_sub (by rw [length_edgeCells, length_doubleEdgeList]; wr_omega)
              have h2 : Assn.adj (h + 4 * TE.length) (h + 4 * TE.length + k + 1) k
                  (adjOf (doubleEdgeList TE)) ≤
                  Assn.block (h + 4 * TE.length)
                    ((h + 4 * TE.length + k + 1 + 2 * TE.length) - (h + 4 * TE.length)) := by
                have := adj_le_block_contig (off := h + 4 * TE.length) (k := k)
                  (f := adjOf (doubleEdgeList TE))
                rw [hstart_dbl] at this
                rw [show (h + 4 * TE.length + k + 1 + 2 * TE.length) - (h + 4 * TE.length) =
                    k + 1 + 2 * TE.length by wr_omega]
                exact this
              calc _ ≤ _ := Assn.mul_le_mul_of_le h1 h2
                _ = _ := block_merge (by wr_omega) (by wr_omega)
            simp only [length_doubleEdgeList, Assn.free_zero] at *
            rw [mul_one]
            have hcred : 0 ≤ (rocRootTreeCost n k TE.length (start bags k) + setupSpace n k TE.length : ℤ) -
                (80 * TE.length + 25) - (adjBuildCost k (2 * TE.length) + (k + 1 + 2 * TE.length + (k + k))) -
                (bfsCost k (2 * TE.length) + (k + k + 0)) + (k + k : ℤ) + (0 : ℤ) -
                (14 * k + 10) - (65 * TE.length + 25) - (14 * n + 10) -
                (65 * start bags k + 75 * k + 20) - 100 := by
              unfold rocRootTreeCost setupSpace adjBuildCost bfsCost; push_cast; wr_omega
            have hswap : ∀ A B : Assn, A * B = B * A := mul_comm
            rw [hswap]
            exact Assn.mul_le_mul_of_le hblk (Assn.credits_le_gc (by rw [hstart_dbl]; wr_omega))
          · unfold setupSpace; rw [length_doubleEdgeList] at hh1; wr_omega
        · unfold setupSpace at hspace; try rw [length_doubleEdgeList] at *; wr_omega
      · unfold setupSpace at hspace; try rw [length_doubleEdgeList] at *; wr_omega
  · unfold setupSpace at hspace; rw [length_doubleEdgeList]; wr_omega
  · unfold setupSpace at hspace; rw [length_doubleEdgeList]; wr_omega

/-! ## Section 5: Stage 3 — Postorder, children, separators, and owned-edge CSRs (`rocPrepCsrs`) -/

/-- Stage 3a: build postorder array and children CSR at `hp`, returning `sepOff`. -/
wram_def rocPrepPostCh (postP chP : ℕ) (k, root, distPtr, parPtr, hp) {
  recPtr := hp
  cntPtr := recPtr + k + k
  sortPtr := cntPtr + k
  postPtr := sortPtr + k + k
  x := postP(k, distPtr, recPtr, cntPtr, sortPtr, postPtr)
  chPairPtr := postPtr + k
  chOff := chPairPtr + (k - 1) + (k - 1)
  sepOff := chP(k, root, parPtr, chPairPtr, chOff)
  return sepOff
}

/-- Space used by `rocPrepPostCh` (exact). -/
def rocPrepPostChSpace (k : ℕ) : ℕ :=
  5 * k + k + 2 * (k - 1) + (k + 1) + (k - 1)

/-- Budget for `rocPrepPostCh`. -/
def rocPrepPostChBud (k : ℕ) : ℕ :=
  rocBuildPostorderCost k + rocBuildChildrenCost k + 10 * k + 100

/-- Input for `rocPrepPostChSpec`. -/
structure RocPrepPostChInput where
  k : ℕ
  root : ℕ
  dist : List ℕ
  par : List ℕ
  distPtr : ℕ
  parPtr : ℕ
  hp : ℕ
  r : ℕ

/-- Specification of Stage 3a (`rocPrepPostCh`). -/
def rocPrepPostChSpec (w : ℕ) : Spec RocPrepPostChInput where
  pre := fun inp args =>
    let sp := rocPrepPostChSpace inp.k
    let bud := rocPrepPostChBud inp.k
    ⌜args = [inp.k, inp.root, inp.distPtr, inp.parPtr, inp.hp] ∧
      inp.root < inp.k ∧
      inp.dist.length = inp.k ∧ (∀ t < inp.k, inp.dist.getD t 0 < inp.k) ∧
      inp.par.length = inp.k ∧ (∀ t < inp.k, inp.par.getD t 0 < inp.k) ∧
      inp.distPtr + inp.k < 2 ^ w ∧ inp.parPtr + inp.k < 2 ^ w ∧
      inp.hp + sp + inp.r < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.parPtr inp.par *
    Assn.free inp.hp (sp + inp.r) *
    $ (bud : ℤ)
  post := fun inp args sepOff =>
    let postPtr := inp.hp + 5 * inp.k
    let chOff := postPtr + inp.k + 2 * (inp.k - 1)
    ⌜args = [inp.k, inp.root, inp.distPtr, inp.parPtr, inp.hp] ∧
      sepOff = chOff + (inp.k + 1) + (inp.k - 1) ∧
      sepOff = inp.hp + rocPrepPostChSpace inp.k⌝ *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.parPtr inp.par *
    Assn.block inp.hp (postPtr - inp.hp) *
    Assn.list postPtr (postorderList inp.k inp.dist) *
    Assn.block (postPtr + inp.k) (chOff - (postPtr + inp.k)) *
    Assn.adj chOff (chOff + inp.k + 1) inp.k (childrenFun inp.par inp.root inp.k) *
    Assn.free sepOff inp.r

theorem rocPrepPostCh_meets {w : ℕ} {p : Program} {f postP chP : ℕ}
    (hp : p.procs[f]? = some (rocPrepPostCh postP chP))
    (hpost : Meets w p postP ((rocBuildPostorderSpec w).withCost fun x _ => rocBuildPostorderCost x.1))
    (hch : Meets w p chP ((rocBuildChildrenSpec w).withCost fun x _ => rocBuildChildrenCost x.1)) :
    Meets w p f (rocPrepPostChSpec w) := by
  sep_enter inp with hroot hdLen hdLt hpLen hpLt hdW hpW hhpW hw7
  have hch' : Meets w p chP
      ({ pre := fun (x : ℕ × ℕ × List ℕ × List ℕ × ℕ) args => ⨆ (parPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
          ⌜args = [x.1, x.2.1, parPtr, pairPtr, h] ∧
            x.2.1 < x.1 ∧ x.2.2.1.length = x.1 ∧
            (∀ t < x.1, x.2.2.1.getD t 0 < x.1) ∧
            x.2.2.2.1.length = 2 * (x.1 - 1) ∧
            parPtr + x.1 < 2 ^ w ∧ pairPtr + 2 * (x.1 - 1) < 2 ^ w ∧
            h + (x.1 + 1 + (x.1 - 1)) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
          Assn.list parPtr x.2.2.1 * Assn.list pairPtr x.2.2.2.1 *
          Assn.free h (x.1 + 1 + (x.1 - 1) + x.2.2.2.2) *
          $ ((rocBuildChildrenCost x.1 : ℤ) + ((x.1 + 1 + (x.1 - 1) + x.2.2.2.2 : ℕ) : ℤ)),
         post := fun (x : ℕ × ℕ × List ℕ × List ℕ × ℕ) args hEnd => ⨆ (parPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
          ⌜args = [x.1, x.2.1, parPtr, pairPtr, h] ∧ hEnd = h + (x.1 + 1) + (x.1 - 1)⌝ *
          Assn.list parPtr x.2.2.1 * Assn.list pairPtr (edgeCells (childrenPairs x.2.2.1 x.2.1 x.1)) *
          Assn.adj h (h + x.1 + 1) x.1 (childrenFun x.2.2.1 x.2.1 x.1) *
          Assn.free (h + (x.1 + 1 + (x.1 - 1))) x.2.2.2.2 * $ (x.2.2.2.2 : ℤ) } :
        Spec (ℕ × ℕ × List ℕ × List ℕ × ℕ)) := by
    convert hch using 1
    congr 1
    · funext x args
      simp only [rocBuildChildrenSpec, Assn.tank, Assn.iSup_mul]
      refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun c => ?_
      rw [Assn.credits_add]; simp only [Nat.cast_add, Nat.cast_one]; ac_rfl
    · funext x args v
      simp only [rocBuildChildrenSpec, Assn.tank]
      refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun c => ?_
      ac_rfl
  clear hch
  wr_set k := inp.k
  wr_set sp := rocPrepPostChSpace k
  wr_set bud := rocPrepPostChBud k
  wr_set postPtr := inp.hp + 5 * k
  wr_set chPairPtr := postPtr + k
  wr_set chOff := chPairPtr + 2 * (k - 1)
  wr_set sepOff := chOff + (k + 1) + (k - 1)
  have hk_pos : 0 < k := by wr_omega
  have hfree_split :
      Assn.free inp.hp (sp + inp.r) =
      Assn.list inp.hp (List.replicate (2 * k) 0) *
      Assn.list (inp.hp + 2 * k) (List.replicate k 0) *
      Assn.list (inp.hp + 3 * k) (List.replicate (2 * k) 0) *
      Assn.list postPtr (List.replicate k 0) *
      Assn.list chPairPtr (List.replicate (2 * (k - 1)) 0) *
      Assn.free chOff (k + 1 + (k - 1) + 0) *
      Assn.free sepOff inp.r := by
    have hsum : sp + inp.r =
        2 * k + (k + (2 * k + (k + (2 * (k - 1) + ((k + 1 + (k - 1)) + inp.r))))) := by
      unfold sp rocPrepPostChSpace; wr_omega
    have hp1 : inp.hp + 2 * k + k = inp.hp + 3 * k := by wr_omega
    have hp2 : inp.hp + 3 * k + 2 * k = postPtr := by dsimp only [postPtr]; wr_omega
    have hp3 : postPtr + k = chPairPtr := rfl
    have hp4 : chPairPtr + 2 * (k - 1) = chOff := rfl
    have hp5 : chOff + (k + 1 + (k - 1)) = sepOff := by dsimp only [sepOff]; wr_omega
    rw [hsum,
      Assn.free_add inp.hp (2 * k) _,
      Assn.free_add (inp.hp + 2 * k) k _, hp1,
      Assn.free_add (inp.hp + 3 * k) (2 * k) _, hp2,
      Assn.free_add postPtr k _, hp3,
      Assn.free_add chPairPtr (2 * (k - 1)) _, hp4,
      Assn.free_add' chOff (k + 1 + (k - 1)) _, hp5]
    simp only [Nat.add_zero]; ac_rfl
  sep_apply hfree_split
  have hhp_k : inp.hp + k < 2 ^ w := by unfold sp rocPrepPostChSpace at hhpW; wr_omega
  have hhp_2k : inp.hp + k + k < 2 ^ w := by unfold sp rocPrepPostChSpace at hhpW; wr_omega
  sep_step -- recPtr
  sep_step -- cntPtr
  have hcnt_k : cntPtr + k < 2 ^ w := by unfold sp rocPrepPostChSpace at hhpW; wr_omega
  have hcnt_2k : cntPtr + k + k < 2 ^ w := by unfold sp rocPrepPostChSpace at hhpW; wr_omega
  have hcnt_3k : cntPtr + k + k + k < 2 ^ w := by unfold sp rocPrepPostChSpace at hhpW; wr_omega
  sep_step -- sortPtr
  sep_step -- postPtr
  have hcnt_eq : cntPtr = inp.hp + 2 * k := by wr_omega
  have hpost_eq : postPtr_1 = postPtr := by dsimp only [postPtr]; wr_omega
  subst hcnt_eq hpost_eq
  sep_step from (k, inp.dist, List.replicate (2 * k) 0, List.replicate k 0,
    List.replicate (2 * k) 0, List.replicate k 0) -- postP
  · sep_step -- chPairPtr
    · have hpost_ch : postPtr + k + (k - 1) + (k - 1) < 2 ^ w := by
        unfold sp rocPrepPostChSpace at hhpW; dsimp only [postPtr]; wr_omega
      sep_step -- chOff
      have hchOff_eq : chOff_1 = chOff := by dsimp only [chOff, chPairPtr]; wr_omega
      subst hchOff_eq
      sep_step from (k, inp.root, inp.par, List.replicate (2 * (k - 1)) 0, 0) -- chP
      · sep_step -- return sepOff
        · have hblk1 : Assn.list inp.hp (postorderRecs k inp.dist).flatten *
              Assn.list (inp.hp + 2 * k) cntEnd *
              Assn.list (inp.hp + 3 * k) (countSortList k 0 (postorderRecs k inp.dist)).flatten ≤
              Assn.block inp.hp (postPtr - inp.hp) := by
            have h1 : (postorderRecs k inp.dist).flatten.length = 2 * k := by
              have := (uniform_postorderRecs k inp.dist).length_flatten
              simp [postorderRecs] at this ⊢; wr_omega
            have h2 : (countSortList k 0 (postorderRecs k inp.dist)).flatten.length = 2 * k := by
              have hU := uniform_postorderRecs k inp.dist
              have hB := postorderRecs_keys_lt hk_pos inp.dist
              have hplen : (postorderRecs k inp.dist).length = k := by simp [postorderRecs]
              have := (countSortList_uniform hU hB).length_flatten
              rw [countSortList_length hB, hplen] at this; wr_omega
            calc _ ≤ Assn.block inp.hp ((inp.hp + 2 * k) - inp.hp) *
                  Assn.block (inp.hp + 2 * k) ((inp.hp + 3 * k) - (inp.hp + 2 * k)) *
                  Assn.block (inp.hp + 3 * k) (postPtr - (inp.hp + 3 * k)) :=
                Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
                  (list_le_block_sub (by wr_omega)) (list_le_block_sub (by wr_omega)))
                  (list_le_block_sub (by dsimp only [postPtr]; wr_omega))
              _ = _ := by rw [block_merge (by wr_omega) (by wr_omega), block_merge (by wr_omega) (by dsimp only [postPtr]; wr_omega)]
          have hblk2 : Assn.list chPairPtr (edgeCells (childrenPairs inp.par inp.root k)) ≤
              Assn.block chPairPtr (chOff - chPairPtr) :=
            list_le_block_sub (by rw [length_edgeCells, length_childrenPairs hroot]; dsimp only [chOff]; wr_omega)
          have hcred : 0 ≤ (bud : ℤ) - (rocBuildPostorderCost k : ℤ) -
              (rocBuildChildrenCost k + (k + 1 + (k - 1) + 0) : ℤ) - 100 := by
            unfold bud rocPrepPostChBud; push_cast; wr_omega
          simp only [Assn.free_zero, mul_one] at *
          have h3k : inp.hp + 2 * k + k = inp.hp + 3 * k := by wr_omega
          have hcp : postPtr + k = chPairPtr := rfl
          rw [h3k, hcp]
          refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega))
            (le_trans (le_of_eq ?_) (Assn.mul_le_mul_of_le hblk1 hblk2))).trans (le_of_eq (mul_comm _ _))
          ac_rfl
        · unfold rocPrepPostChSpace; wr_omega
      · unfold sp rocPrepPostChSpace at hhpW; wr_omega
    · unfold sp rocPrepPostChSpace at hhpW; wr_omega
  · unfold sp rocPrepPostChSpace at hhpW; wr_omega

/-- Stage 3b-i: build separator CSR at `sepOff`, returning `oePairPtr`. -/
wram_def rocPrepSep (sepP : ℕ) (hdrPtr, highPtr, sepOff) {
  k := mem[hdrPtr]
  root := mem[hdrPtr + 1]
  bTot := mem[hdrPtr + 2]
  boPtr := mem[hdrPtr + 3]
  bvPtr := mem[hdrPtr + 4]
  xPtr := mem[hdrPtr + 14]
  a := mem[hdrPtr + 15]
  sepVal := sepOff + k + 1
  x := sepP(k, root, xPtr, a, boPtr, bvPtr, highPtr, sepOff, sepVal)
  return sepVal + a + bTot
}

/-- Input for `rocPrepSepSpec`. -/
structure RocPrepSepInput where
  G : Graph
  X : List ℕ
  D' : TreeDecomp
  root : ℕ
  high : List ℕ
  hdrPtr : ℕ
  highPtr : ℕ
  sepOff : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  xPtr : ℕ
  r : ℕ

def rocPrepSepSpace (k a bTot : ℕ) : ℕ := (k + 1) + (a + bTot)
def rocPrepSepBud (k a bTot : ℕ) : ℕ := rocBuildSepsCost k a bTot + 100

def rocPrepSepSpec (w : ℕ) : Spec RocPrepSepInput where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let sp := rocPrepSepSpace k inp.X.length bTot
    ⌜args = [inp.hdrPtr, inp.highPtr, inp.sepOff] ∧
      inp.root < k ∧ inp.high.length = inp.G.n ∧
      (∀ u < k, ∀ v ∈ bagFun inp.D' u, v < inp.G.n) ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.boPtr + (k + 1) < 2 ^ w ∧ inp.bvPtr + bTot < 2 ^ w ∧
      inp.highPtr + inp.G.n < 2 ^ w ∧
      inp.sepOff + sp + inp.r < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list inp.xPtr inp.X *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.highPtr inp.high *
    Assn.free inp.sepOff (sp + inp.r) *
    $ (rocPrepSepBud k inp.X.length bTot : ℤ)
  post := fun inp args oePairPtr =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let sf := sepFun inp.X inp.root inp.high (bagFun inp.D')
    ⌜args = [inp.hdrPtr, inp.highPtr, inp.sepOff] ∧
      oePairPtr = inp.sepOff + (k + 1) + (inp.X.length + bTot)⌝ *
    Assn.list inp.xPtr inp.X *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.highPtr inp.high *
    Assn.adj inp.sepOff (inp.sepOff + k + 1) k sf *
    Assn.block (inp.sepOff + k + 1 + start sf k) (oePairPtr - (inp.sepOff + k + 1 + start sf k)) *
    Assn.free oePairPtr inp.r

theorem rocPrepSep_meets {w : ℕ} {p : Program} {f sepP : ℕ}
    (hp : p.procs[f]? = some (rocPrepSep sepP))
    (hsep : Meets w p sepP ((rocBuildSepsSpec w).withCost fun x _ =>
      rocBuildSepsCost x.1 x.2.2.1.length (start x.2.2.2.1 x.1))) :
    Meets w p f (rocPrepSepSpec w) := by
  sep_enter inp with hroot hhLen hbagLt hxW hhdrW hboW hbvW hhW hsepW hw7
  wr_set k := inp.D'.k
  wr_set bTot := totalBagSize inp.D'
  wr_set a := inp.X.length
  wr_set sp := rocPrepSepSpace k a bTot
  wr_set sf := sepFun inp.X inp.root inp.high (bagFun inp.D')
  have hst_sf : start sf k ≤ a + bTot := start_sepFun_le inp.X inp.root inp.high (bagFun inp.D') k
  wr_set sepVal := inp.sepOff + (k + 1)
  wr_set oePairPtr := sepVal + (a + bTot)
  have hfree_split :
      Assn.free inp.sepOff (sp + inp.r) =
      Assn.list inp.sepOff (List.replicate (k + 1) 0) *
      Assn.list sepVal (List.replicate (a + bTot) 0) *
      Assn.free oePairPtr inp.r := by
    have hsum : sp + inp.r = (k + 1) + ((a + bTot) + inp.r) := by unfold sp rocPrepSepSpace; wr_omega
    rw [hsum, Assn.free_add inp.sepOff (k + 1) _, Assn.free_add sepVal (a + bTot) _, ← mul_assoc]
  sep_apply hfree_split
  sep_step -- k
  sep_step -- root
  sep_step -- bTot
  sep_step -- boPtr
  sep_step -- bvPtr
  sep_step -- xPtr
  sep_step -- a
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk_1 hroot_1 hbTot_1 hboPtr hbvPtr hxPtr ha_1
  subst k_1 root bTot_1 boPtr bvPtr xPtr a_1
  have hsepOff_k1 : inp.sepOff + k + 1 < 2 ^ w := by unfold sp rocPrepSepSpace at hsepW; wr_omega
  sep_step -- sepVal
  · have hsepVal_reg : sepVal_1 = sepVal := by dsimp only [sepVal]; wr_omega
    subst sepVal_1
    have hbvW' : inp.bvPtr + start (bagFun inp.D') k < 2 ^ w := hbvW
    have hsepVal_len : inp.sepOff + k + 1 + (List.replicate (a + bTot) 0).length < 2 ^ w := by
      simp only [List.length_replicate]; unfold sp rocPrepSepSpace at hsepW; wr_omega
    sep_step from (k, inp.root, inp.X, bagFun inp.D', inp.high,
      List.replicate (k + 1) 0, List.replicate (a + bTot) 0) -- sepP
    · sep_step -- return sepVal + a + bTot
      · unfold sp rocPrepSepSpace at hsepW; wr_omega
      · unfold sp rocPrepSepSpace at hsepW; wr_omega
      · have hblk : Assn.list (sepVal + start sf k) ((List.replicate (a + bTot) 0).drop (start sf k)) ≤
            Assn.block (sepVal + start sf k) (oePairPtr - (sepVal + start sf k)) :=
          list_le_block_sub (by dsimp only [oePairPtr]; simp; wr_omega)
        have hbTot_eq : start (bagFun inp.D') k = bTot := rfl
        have hcred : 0 ≤ (rocPrepSepBud k a bTot : ℤ) - (rocBuildSepsCost k a bTot : ℤ) - 100 := by
          unfold rocPrepSepBud; push_cast; wr_omega
        have hsv : inp.sepOff + k + 1 = sepVal := by dsimp only [sepVal]; wr_omega
        have hoe : sepVal + a + bTot = oePairPtr := by dsimp only [oePairPtr]; wr_omega
        rw [hsv, hoe, mul_comm]
        exact Assn.mul_le_mul_of_le hblk (Assn.credits_le_gc (by rw [hbTot_eq]; dsimp only [a] at hcred ⊢; wr_omega))
    · rw [hhLen]; exact hbagLt
    · rw [List.length_replicate]; exact le_rfl

/-- Stage 3b-ii: build owned-edge CSR at `oePairPtr`, write `hdr[5..11]` via `st7P`, and return `hp4`. -/
wram_def rocPrepOe (oeP st7P : ℕ)
    (gPtr, hdrPtr, distPtr, highPtr, postPtr, chOff, sepOff, oePairPtr) {
  k := mem[hdrPtr]
  mE := mem[hdrPtr + 13]
  oeOff := oePairPtr + mE + mE
  hp4 := oeP(gPtr, k, distPtr, highPtr, oePairPtr, oeOff)
  x := st7P(hdrPtr + 5, oeOff, oeOff + k + 1, sepOff, sepOff + k + 1, chOff, chOff + k + 1, postPtr)
  return hp4
}

/-- Input for `rocPrepOeSpec`. -/
structure RocPrepOeInput where
  G : Graph
  X : List ℕ
  D' : TreeDecomp
  root : ℕ
  dist : List ℕ
  high : List ℕ
  gPtr : ℕ
  hdrPtr : ℕ
  distPtr : ℕ
  highPtr : ℕ
  postPtr : ℕ
  chOff : ℕ
  sepOff : ℕ
  oePairPtr : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  xPtr : ℕ
  r : ℕ

def rocPrepOeSpace (k mE : ℕ) : ℕ := 2 * mE + (k + 1) + mE
def rocPrepOeBud (k mE : ℕ) : ℕ := rocBuildOwnedEdgesCost k mE + k + mE + 130

def rocPrepOeSpec (w : ℕ) : Spec RocPrepOeInput where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let sp := rocPrepOeSpace k inp.G.m
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.distPtr, inp.highPtr, inp.postPtr, inp.chOff, inp.sepOff, inp.oePairPtr] ∧
      inp.G.IsValid ∧ inp.dist.length = k ∧ inp.high.length = inp.G.n ∧
      (∀ v < inp.G.n, inp.high.getD v 0 < k) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.distPtr + k < 2 ^ w ∧ inp.highPtr + inp.G.n < 2 ^ w ∧
      inp.postPtr < 2 ^ w ∧ inp.chOff + k + 1 < 2 ^ w ∧ inp.sepOff + k + 1 < 2 ^ w ∧
      inp.oePairPtr + sp + inp.r < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 5) [inp.tePtr, 0, 0, 0, 0, 0, 0] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.highPtr inp.high *
    Assn.free inp.oePairPtr (sp + inp.r) *
    $ (rocPrepOeBud k inp.G.m : ℤ)
  post := fun inp args hp4 =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let oeOff := inp.oePairPtr + 2 * inp.G.m
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.distPtr, inp.highPtr, inp.postPtr, inp.chOff, inp.sepOff, inp.oePairPtr] ∧
      hp4 = oeOff + (k + 1) + inp.G.m⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 5) [oeOff, oeOff + k + 1, inp.sepOff, inp.sepOff + k + 1,
      inp.chOff, inp.chOff + k + 1, inp.postPtr] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.highPtr inp.high *
    Assn.block inp.oePairPtr (oeOff - inp.oePairPtr) *
    Assn.adj oeOff (oeOff + k + 1) k (ownedEdgeIdsFun inp.G inp.dist inp.high) *
    Assn.free hp4 inp.r

private theorem rocBuildOwnedEdges_meets_free {w : ℕ} {p : Program} {oeP : ℕ}
    (hoe : Meets w p oeP ((rocBuildOwnedEdgesSpec w).withCost fun x _ =>
      rocBuildOwnedEdgesCost x.2.1 x.1.m)) :
    Meets w p oeP
      ({ pre := fun (x : Graph × ℕ × List ℕ × List ℕ × List ℕ × ℕ) args =>
          ⨆ (gPtr : ℕ) (distPtr : ℕ) (highPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
          ⌜args = [gPtr, x.2.1, distPtr, highPtr, pairPtr, h] ∧
            x.1.IsValid ∧ x.2.2.1.length = x.2.1 ∧ x.2.2.2.1.length = x.1.n ∧
            (∀ v < x.1.n, x.2.2.2.1.getD v 0 < x.2.1) ∧
            x.2.2.2.2.1.length = 2 * x.1.m ∧
            gPtr + x.1.encode.length < 2 ^ w ∧ distPtr + x.2.1 < 2 ^ w ∧
            highPtr + x.1.n < 2 ^ w ∧ pairPtr + 2 * x.1.m < 2 ^ w ∧
            h + (x.2.1 + 1 + x.1.m) < 2 ^ w ∧ 4 < 2 ^ w⌝ *
          Assn.list gPtr x.1.encode * Assn.list distPtr x.2.2.1 *
          Assn.list highPtr x.2.2.2.1 * Assn.list pairPtr x.2.2.2.2.1 *
          Assn.free h (x.2.1 + 1 + x.1.m + x.2.2.2.2.2) *
          $ ((rocBuildOwnedEdgesCost x.2.1 x.1.m : ℤ) + ((x.2.1 + 1 + x.1.m + x.2.2.2.2.2 : ℕ) : ℤ)),
         post := fun (x : Graph × ℕ × List ℕ × List ℕ × List ℕ × ℕ) args hEnd =>
          ⨆ (gPtr : ℕ) (distPtr : ℕ) (highPtr : ℕ) (pairPtr : ℕ) (h : ℕ),
          ⌜args = [gPtr, x.2.1, distPtr, highPtr, pairPtr, h] ∧ hEnd = h + (x.2.1 + 1) + x.1.m⌝ *
          Assn.list gPtr x.1.encode * Assn.list distPtr x.2.2.1 *
          Assn.list highPtr x.2.2.2.1 * Assn.list pairPtr (edgeCells (ownedEdgePairs x.1 x.2.2.1 x.2.2.2.1)) *
          Assn.adj h (h + x.2.1 + 1) x.2.1 (ownedEdgeIdsFun x.1 x.2.2.1 x.2.2.2.1) *
          Assn.free (h + (x.2.1 + 1 + x.1.m)) x.2.2.2.2.2 * $ (x.2.2.2.2.2 : ℤ) } :
        Spec (Graph × ℕ × List ℕ × List ℕ × List ℕ × ℕ)) := by
  convert hoe using 1
  congr 1
  · funext x args
    simp only [rocBuildOwnedEdgesSpec, Assn.tank, Assn.iSup_mul]
    refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun c =>
      iSup_congr fun d => iSup_congr fun e => ?_
    rw [Assn.credits_add]; simp only [Nat.cast_add, Nat.cast_one]; ac_rfl
  · funext x args v
    simp only [rocBuildOwnedEdgesSpec, Assn.tank]
    refine iSup_congr fun a => iSup_congr fun b => iSup_congr fun c =>
      iSup_congr fun d => iSup_congr fun e => ?_
    ac_rfl

theorem rocPrepOe_meets {w : ℕ} {p : Program} {f oeP st7P : ℕ}
    (hp : p.procs[f]? = some (rocPrepOe oeP st7P))
    (hoe : Meets w p oeP ((rocBuildOwnedEdgesSpec w).withCost fun x _ =>
      rocBuildOwnedEdgesCost x.2.1 x.1.m))
    (hst7 : Meets w p st7P ((rocStore7Spec w).withCost fun _ _ => 65)) :
    Meets w p f (rocPrepOeSpec w) := by
  sep_enter inp with hG hdLen hhLen hhLt hgW hhdrW hdW hhW hpostW hchW hsepW hoeW hw7
  have hoe' := rocBuildOwnedEdges_meets_free hoe
  clear hoe
  wr_set k := inp.D'.k
  wr_set mE := inp.G.m
  wr_set sp := rocPrepOeSpace k mE
  wr_set oeOff := inp.oePairPtr + 2 * mE
  wr_set hp4 := oeOff + (k + 1) + mE
  have hfree_split :
      Assn.free inp.oePairPtr (sp + inp.r) =
      Assn.list inp.oePairPtr (List.replicate (2 * mE) 0) *
      Assn.free oeOff (k + 1 + mE + 0) *
      Assn.free hp4 inp.r := by
    have hsum : sp + inp.r = 2 * mE + ((k + 1 + mE) + inp.r) := by unfold sp rocPrepOeSpace; wr_omega
    have h4 : oeOff + (k + 1 + mE) = hp4 := by dsimp only [hp4]; wr_omega
    rw [hsum, Assn.free_add inp.oePairPtr (2 * mE) _, Assn.free_add' oeOff (k + 1 + mE) _, h4,
      ← mul_assoc]
    rfl
  sep_apply hfree_split
  sep_step -- k
  sep_step -- mE
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk_1 hmE_1
  subst k_1 mE_1
  have hoe2 : inp.oePairPtr + mE + mE < 2 ^ w := by unfold sp rocPrepOeSpace at hoeW; wr_omega
  sep_step -- oeOff
  · have hoeOff_reg : oeOff_1 = oeOff := by dsimp only [oeOff]; wr_omega
    subst oeOff_1
    sep_step from (inp.G, k, inp.dist, inp.high, List.replicate (2 * mE) 0, 0) -- oeP
    · sep_step from (inp.hdrPtr + 5, oeOff, oeOff + k + 1, inp.sepOff, inp.sepOff + k + 1,
        inp.chOff, inp.chOff + k + 1, inp.postPtr, [inp.tePtr, 0, 0, 0, 0, 0, 0]) -- st7P
      · sep_step -- return hp4
        have hblk : Assn.list inp.oePairPtr (edgeCells (ownedEdgePairs inp.G inp.dist inp.high)) ≤
            Assn.block inp.oePairPtr (oeOff - inp.oePairPtr) :=
          list_le_block_sub (by rw [length_edgeCells, length_ownedEdgePairs]; dsimp only [oeOff]; wr_omega)
        have hcred : 0 ≤ (rocPrepOeBud k mE : ℤ) - (rocBuildOwnedEdgesCost k mE + (k + 1 + mE + 0) : ℤ) - 120 := by
          unfold rocPrepOeBud; push_cast; wr_omega
        simp only [Assn.free_zero, mul_one] at *
        rw [mul_comm]
        exact Assn.mul_le_mul_of_le hblk (Assn.credits_le_gc (by dsimp only [mE] at hcred ⊢; wr_omega))
    · unfold sp rocPrepOeSpace at hoeW; wr_omega

/-- Stage 3b: build separator CSR and owned-edge CSR at `sepOff`, write `hdr[5..11]` via `rocPrepSep` + `rocPrepOe`,
and return `hp4`. -/
wram_def rocPrepSepOe (sepSubP oeSubP : ℕ)
    (gPtr, hdrPtr, distPtr, highPtr, postPtr, chOff, sepOff) {
  oePairPtr := sepSubP(hdrPtr, highPtr, sepOff)
  hp4 := oeSubP(gPtr, hdrPtr, distPtr, highPtr, postPtr, chOff, sepOff, oePairPtr)
  return hp4
}

/-- Space used by `rocPrepSepOe` (exact). -/
def rocPrepSepOeSpace (k a bTot mE : ℕ) : ℕ :=
  (k + 1) + (a + bTot) + 2 * mE + (k + 1) + mE

/-- Budget for `rocPrepSepOe`. -/
def rocPrepSepOeBud (k a bTot mE : ℕ) : ℕ :=
  rocBuildSepsCost k a bTot + rocBuildOwnedEdgesCost k mE + 2 * k + a + bTot + 3 * mE + 280

/-- Input for `rocPrepSepOeSpec`. -/
structure RocPrepSepOeInput where
  G : Graph
  X : List ℕ
  D' : TreeDecomp
  root : ℕ
  dist : List ℕ
  high : List ℕ
  gPtr : ℕ
  hdrPtr : ℕ
  distPtr : ℕ
  highPtr : ℕ
  postPtr : ℕ
  chOff : ℕ
  sepOff : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  xPtr : ℕ
  r : ℕ

/-- Specification of Stage 3b (`rocPrepSepOe`). -/
def rocPrepSepOeSpec (w : ℕ) : Spec RocPrepSepOeInput where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let sp := rocPrepSepOeSpace k inp.X.length bTot inp.G.m
    let bud := rocPrepSepOeBud k inp.X.length bTot inp.G.m
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.distPtr, inp.highPtr, inp.postPtr, inp.chOff, inp.sepOff] ∧
      inp.G.IsValid ∧ inp.root < k ∧
      inp.dist.length = k ∧ inp.high.length = inp.G.n ∧
      (∀ v < inp.G.n, inp.high.getD v 0 < k) ∧
      (∀ u < k, ∀ v ∈ bagFun inp.D' u, v < inp.G.n) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.boPtr + (k + 1) < 2 ^ w ∧ inp.bvPtr + bTot < 2 ^ w ∧
      inp.distPtr + k < 2 ^ w ∧ inp.highPtr + inp.G.n < 2 ^ w ∧
      inp.postPtr < 2 ^ w ∧ inp.chOff + k + 1 < 2 ^ w ∧
      inp.sepOff + sp + inp.r < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 5) [inp.tePtr, 0, 0, 0, 0, 0, 0] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.highPtr inp.high *
    Assn.free inp.sepOff (sp + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp4 =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let sf := sepFun inp.X inp.root inp.high (bagFun inp.D')
    let oeOff := inp.sepOff + (k + 1) + (inp.X.length + bTot) + 2 * inp.G.m
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.distPtr, inp.highPtr, inp.postPtr, inp.chOff, inp.sepOff] ∧
      hp4 = oeOff + (k + 1) + inp.G.m ∧
      hp4 = inp.sepOff + rocPrepSepOeSpace k inp.X.length bTot inp.G.m⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 5) [oeOff, oeOff + k + 1, inp.sepOff, inp.sepOff + k + 1,
      inp.chOff, inp.chOff + k + 1, inp.postPtr] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.highPtr inp.high *
    Assn.adj inp.sepOff (inp.sepOff + k + 1) k sf *
    Assn.block (inp.sepOff + k + 1 + start sf k) (oeOff - (inp.sepOff + k + 1 + start sf k)) *
    Assn.adj oeOff (oeOff + k + 1) k (ownedEdgeIdsFun inp.G inp.dist inp.high) *
    Assn.free hp4 inp.r

theorem rocPrepSepOe_meets {w : ℕ} {p : Program} {f sepSubP oeSubP : ℕ}
    (hp : p.procs[f]? = some (rocPrepSepOe sepSubP oeSubP))
    (hsep : Meets w p sepSubP (rocPrepSepSpec w))
    (hoe : Meets w p oeSubP (rocPrepOeSpec w)) :
    Meets w p f (rocPrepSepOeSpec w) := by
  sep_enter inp with hG hroot hdLen hhLen hhLt hbagLt
    hgW hxW hhdrW hboW hbvW hdW hhW hpostW hchW hsepW hw7
  wr_set k := inp.D'.k
  wr_set bTot := totalBagSize inp.D'
  wr_set a := inp.X.length
  wr_set mE := inp.G.m
  wr_set sp1 := rocPrepSepSpace k a bTot
  wr_set sp2 := rocPrepOeSpace k mE
  wr_set sf := sepFun inp.X inp.root inp.high (bagFun inp.D')
  have hst_sf : start sf k ≤ a + bTot := start_sepFun_le inp.X inp.root inp.high (bagFun inp.D') k
  have hfree_eq : Assn.free inp.sepOff (rocPrepSepOeSpace k a bTot mE + inp.r) =
      Assn.free inp.sepOff (sp1 + (sp2 + inp.r)) :=
    congrArg (Assn.free inp.sepOff) (by unfold rocPrepSepOeSpace sp1 rocPrepSepSpace sp2 rocPrepOeSpace; wr_omega)
  sep_apply hfree_eq
  sep_step from ⟨inp.G, inp.X, inp.D', inp.root, inp.high, inp.hdrPtr, inp.highPtr, inp.sepOff,
    inp.boPtr, inp.bvPtr, inp.xPtr, sp2 + inp.r⟩ -- sepSubP
  · wr_set oePairPtr := inp.sepOff + (k + 1) + (a + bTot)
    subst hoePairPtr
    sep_step from ⟨inp.G, inp.X, inp.D', inp.root, inp.dist, inp.high,
      inp.gPtr, inp.hdrPtr, inp.distPtr, inp.highPtr, inp.postPtr, inp.chOff, inp.sepOff, oePairPtr,
      inp.boPtr, inp.bvPtr, inp.tePtr, inp.xPtr, inp.r⟩ -- oeSubP
    · sep_step -- return hp4
      · have hcred : 0 ≤ (rocPrepSepOeBud k a bTot mE : ℤ) - (rocPrepSepBud k a bTot : ℤ) -
            (rocPrepOeBud k mE : ℤ) - 40 := by
          unfold rocPrepSepOeBud rocPrepSepBud rocPrepOeBud; push_cast; wr_omega
        have hblk :
            Assn.block (inp.sepOff + k + 1 + start sf k) (oePairPtr - (inp.sepOff + k + 1 + start sf k)) *
            Assn.block oePairPtr (oePairPtr + 2 * mE - oePairPtr) =
            Assn.block (inp.sepOff + k + 1 + start sf k) ((oePairPtr + 2 * mE) - (inp.sepOff + k + 1 + start sf k)) :=
          block_merge (by dsimp only [oePairPtr]; wr_omega) (by wr_omega)
        rw [mul_comm, hblk]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by dsimp only [k, a, bTot, mE] at hcred ⊢; wr_omega))
      · unfold rocPrepSepOeSpace; dsimp only [oePairPtr, k, a, bTot, mE] at *; wr_omega
    · unfold rocPrepSepOeSpace sp1 rocPrepSepSpace sp2 rocPrepOeSpace at *; dsimp only [oePairPtr]; wr_omega
  · unfold rocPrepSepOeSpace sp1 rocPrepSepSpace sp2 rocPrepOeSpace at *; wr_omega

/-- Stage 3: build postorder array, children CSR, separator CSR, and owned-edge CSR, writing
`hdr[5..11] = [oeOff, oeVal, sepOff, sepVal, chOff, chVal, postPtr]` via `rocPrepPostCh` + `rocPrepSepOe`. -/
wram_def rocPrepCsrs (postChP sepOeP : ℕ) (gPtr, hdrPtr, distPtr, parPtr, highPtr, hp) {
  k := mem[hdrPtr]
  root := mem[hdrPtr + 1]
  sepOff := postChP(k, root, distPtr, parPtr, hp)
  postPtr := hp + 5 * k
  chOff := postPtr + k + (k - 1) + (k - 1)
  hp4 := sepOeP(gPtr, hdrPtr, distPtr, highPtr, postPtr, chOff, sepOff)
  return hp4
}

/-- Named input for `rocPrepCsrsSpec`. -/
structure RocPrepStage3Input where
  G : Graph
  X : List ℕ
  D' : TreeDecomp
  root : ℕ
  dist : List ℕ
  par : List ℕ
  high : List ℕ
  gPtr : ℕ
  hdrPtr : ℕ
  distPtr : ℕ
  parPtr : ℕ
  highPtr : ℕ
  hp : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  xPtr : ℕ
  r : ℕ

/-- Specification of Stage 3 (`rocPrepCsrs`). -/
def rocPrepCsrsSpec (w : ℕ) : Spec RocPrepStage3Input where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let bud := rocPrepCsrsBud k inp.X.length bTot inp.G.m
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.distPtr, inp.parPtr, inp.highPtr, inp.hp] ∧
      inp.G.IsValid ∧ inp.root < k ∧
      inp.dist.length = k ∧ (∀ t < k, inp.dist.getD t 0 < k) ∧
      inp.par.length = k ∧ (∀ t < k, inp.par.getD t 0 < k) ∧
      inp.high.length = inp.G.n ∧ (∀ v < inp.G.n, inp.high.getD v 0 < k) ∧
      (∀ u < k, ∀ v ∈ bagFun inp.D' u, v < inp.G.n) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.boPtr + (k + 1) < 2 ^ w ∧
      inp.bvPtr + bTot < 2 ^ w ∧
      inp.distPtr + k < 2 ^ w ∧
      inp.parPtr + k < 2 ^ w ∧
      inp.highPtr + inp.G.n < 2 ^ w ∧
      inp.hp + bud + inp.r < 2 ^ w ∧
      7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 5) [inp.tePtr, 0, 0, 0, 0, 0, 0] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.parPtr inp.par *
    Assn.list inp.highPtr inp.high *
    Assn.free inp.hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp4 =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let bud := rocPrepCsrsBud k inp.X.length bTot inp.G.m
    let sf := sepFun inp.X inp.root inp.high (bagFun inp.D')
    let postPtr := inp.hp + 5 * k
    let chOff := postPtr + k + 2 * (k - 1)
    let sepOff := chOff + (k + 1) + (k - 1)
    let oeOff := sepOff + (k + 1) + (inp.X.length + bTot) + 2 * inp.G.m
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.distPtr, inp.parPtr, inp.highPtr, inp.hp] ∧
      oeOff + (k + 1) + inp.G.m = hp4 ∧
      hp4 ≤ inp.hp + bud⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
    Assn.list (inp.hdrPtr + 5) [oeOff, oeOff + k + 1, sepOff, sepOff + k + 1,
      chOff, chOff + k + 1, postPtr] *
    Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.distPtr inp.dist *
    Assn.list inp.parPtr inp.par *
    Assn.list inp.highPtr inp.high *
    Assn.block inp.hp (postPtr - inp.hp) *
    Assn.list postPtr (postorderList k inp.dist) *
    Assn.block (postPtr + k) (chOff - (postPtr + k)) *
    Assn.adj chOff (chOff + k + 1) k (childrenFun inp.par inp.root k) *
    Assn.adj sepOff (sepOff + k + 1) k sf *
    Assn.block (sepOff + k + 1 + start sf k) (oeOff - (sepOff + k + 1 + start sf k)) *
    Assn.adj oeOff (oeOff + k + 1) k (ownedEdgeIdsFun inp.G inp.dist inp.high) *
    Assn.free hp4 inp.r

theorem rocPrepCsrs_meets {w : ℕ} {p : Program}
    {f postChP sepOeP : ℕ}
    (hp : p.procs[f]? = some (rocPrepCsrs postChP sepOeP))
    (hpc : Meets w p postChP (rocPrepPostChSpec w))
    (hso : Meets w p sepOeP (rocPrepSepOeSpec w)) :
    Meets w p f (rocPrepCsrsSpec w) := by
  sep_enter inp with hG hroot hdLen hdLt hpLen hpLt hhLen hhLt hbagLt
    hgW hxW hhdrW hboW hbvW hdW hpW hhW hhpW hw7
  wr_set k := inp.D'.k
  wr_set bTot := totalBagSize inp.D'
  wr_set a := inp.X.length
  wr_set mE := inp.G.m
  wr_set bud := rocPrepCsrsBud k a bTot mE
  wr_set sp1 := rocPrepPostChSpace k
  wr_set sp2 := rocPrepSepOeSpace k a bTot mE
  have hsp_le : sp1 + sp2 ≤ bud := by
    unfold bud rocPrepCsrsBud sp1 rocPrepPostChSpace sp2 rocPrepSepOeSpace; wr_omega
  have hfree_eq : Assn.free inp.hp (bud + inp.r) =
      Assn.free inp.hp (sp1 + (sp2 + (bud - sp1 - sp2 + inp.r))) :=
    congrArg (Assn.free inp.hp) (by wr_omega)
  sep_apply hfree_eq
  sep_step -- k
  sep_step -- root
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk_1 hroot_1
  subst hk_1 hroot_1
  sep_step from ⟨k, inp.root, inp.dist, inp.par, inp.distPtr, inp.parPtr, inp.hp,
    sp2 + (bud - sp1 - sp2 + inp.r)⟩ -- postChP
  · sep_step -- postPtr
    sep_step -- chOff
    have hpost_eq : postPtr = inp.hp + 5 * k := by wr_omega
    have hch_eq : chOff = inp.hp + 5 * k + k + 2 * (k - 1) := by wr_omega
    have hsep_eq : sepOff = inp.hp + 5 * k + k + 2 * (k - 1) + (k + 1) + (k - 1) := ‹_›
    have hsep_sp1 : inp.hp + 5 * k + k + 2 * (k - 1) + (k + 1) + (k - 1) = inp.hp + sp1 := by
      unfold sp1 rocPrepPostChSpace; wr_omega
    subst hpost_eq hch_eq hsep_eq
    sep_step from ⟨inp.G, inp.X, inp.D', inp.root, inp.dist, inp.high,
      inp.gPtr, inp.hdrPtr, inp.distPtr, inp.highPtr,
      inp.hp + 5 * k, inp.hp + 5 * k + k + 2 * (k - 1),
      inp.hp + 5 * k + k + 2 * (k - 1) + (k + 1) + (k - 1),
      inp.boPtr, inp.bvPtr, inp.tePtr, inp.xPtr,
      bud - sp1 - sp2 + inp.r⟩ -- sepOeP
    · sep_step -- return hp4
      · have hfree_drop : Assn.free hp4 (bud - sp1 - sp2 + inp.r) ≤ Assn.free hp4 inp.r * Assn.gc := by
          rw [Nat.add_comm (bud - sp1 - sp2) inp.r, Assn.free_add']
          exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
        have hcred : 0 ≤ (bud : ℤ) - (rocPrepPostChBud k : ℤ) - (rocPrepSepOeBud k a bTot mE : ℤ) - 100 := by
          dsimp only [bud]
          unfold rocPrepCsrsBud rocPrepPostChBud rocPrepSepOeBud
            rocBuildPostorderCost rocBuildChildrenCost rocBuildSepsCost rocBuildOwnedEdgesCost
          push_cast; wr_omega
        have hhp4_eq : inp.hp + 5 * k + k + 2 * (k - 1) + (k + 1) + (k - 1) + (inp.D'.k + 1) +
            (inp.X.length + totalBagSize inp.D') + 2 * inp.G.m + (inp.D'.k + 1) + inp.G.m = hp4 := by
          unfold sp1 rocPrepPostChSpace sp2 rocPrepSepOeSpace at *; dsimp only [k, a, bTot, mE] at *; wr_omega
        have hswap : ∀ A B : Assn, A * B = B * A := mul_comm
        rw [hhp4_eq, hswap]
        refine (Assn.mul_le_mul_of_le hfree_drop (Assn.credits_le_gc ?_)).trans (le_of_eq ?_)
        · dsimp only [k, a, bTot, mE] at hcred ⊢; wr_omega
        · rw [mul_assoc, Assn.gc_mul_gc]
      · unfold bud rocPrepCsrsBud sp1 rocPrepPostChSpace sp2 rocPrepSepOeSpace at *
        dsimp only [k, a, bTot, mE] at *; wr_omega
    · unfold sp1 rocPrepPostChSpace sp2 rocPrepSepOeSpace at *; wr_omega

/-! ## Section 6: Combined Stage 1 (`rocPrepStage1`) and `rocPrepTree` procedure & module -/

/-- Stage 1 combined: allocate 16-word header at `hp`, run `stage1aP` at `hp + 16`, then run
`stage1bP` to unpack/dedup `D` and locate the root bag, returning `hp2`. -/
wram_def rocPrepStage1 (stage1aP stage1bP : ℕ) (m, gPtr, xPtr, a, hp) {
  hp1 := stage1aP(m, gPtr, xPtr, a, hp + 16)
  dPtr := mem[hp + 16]
  dLen := mem[hp + 17]
  hp2 := stage1bP(gPtr, xPtr, a, dPtr, dLen, hp, hp1)
  return hp2
}

/-- Packaged output of `rocPrepStage1`, keeping `D'` and `root` opaque and hiding intermediate `D`. -/
structure RocPrepStage1Out (G : Graph) (X : List ℕ) (m : ℕ) (L : ℕ) where
  D' : TreeDecomp
  root : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  hLean : D'.IsLean (addCliqueGraph G X.toFinset) m
  hD_G : D'.IsTreeDecomposition G
  hBnd : ∀ t < D'.k, (bagFun D' t).Nodup
  hroot_lt : root < D'.k
  hrX : X.toFinset ⊆ D'.bag root
  hte : D'.treeEdges.length + 1 = D'.k
  hk_le : D'.k ≤ L
  hbTot_le : totalBagSize D' ≤ L
  hbo_bv : boPtr + (D'.k + 1) = bvPtr
  hbv_te : bvPtr + totalBagSize D' ≤ tePtr

/-- Specification of `rocPrepStage1`. -/
def rocPrepStage1Spec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ) : Spec RocPrepStage1Input where
  pre := fun inp args =>
    let bud := rocPrepLeanUnpackBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
    ⌜args = [inp.m, inp.gPtr, inp.xPtr, inp.X.length, inp.hp] ∧
      1 ≤ inp.m ∧ inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.hp + bud + inp.r < 2 ^ w ∧
      7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    Assn.free inp.hp (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args hp2 =>
    let bud := rocPrepLeanUnpackBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
    let L := C_lean inp.m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1)
    ⨆ (u : RocPrepStage1Out inp.G inp.X inp.m L),
      ⌜args = [inp.m, inp.gPtr, inp.xPtr, inp.X.length, inp.hp] ∧
        inp.hp + 16 ≤ u.boPtr ∧
        u.tePtr + 2 * u.D'.treeEdges.length ≤ hp2 ∧ hp2 ≤ inp.hp + bud⌝ *
      Assn.list inp.gPtr inp.G.encode *
      Assn.list inp.xPtr inp.X *
      Assn.list inp.hp [u.D'.k, u.root, totalBagSize u.D', u.boPtr, u.bvPtr] *
      Assn.list (inp.hp + 5) [u.tePtr, 0, 0, 0, 0, 0, 0] *
      Assn.list (inp.hp + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] *
      Assn.block (inp.hp + 16) (u.boPtr - (inp.hp + 16)) *
      Assn.adj u.boPtr u.bvPtr u.D'.k (bagFun u.D') *
      Assn.block (u.bvPtr + totalBagSize u.D') (u.tePtr - (u.bvPtr + totalBagSize u.D')) *
      Assn.list u.tePtr (edgeCells u.D'.treeEdges) *
      Assn.block (u.tePtr + 2 * u.D'.treeEdges.length) (hp2 - (u.tePtr + 2 * u.D'.treeEdges.length)) *
      Assn.free hp2 inp.r

theorem rocPrepStage1_meets {w : ℕ} {p : Program}
    {f stage1aP stage1bP : ℕ} {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    (hp : p.procs[f]? = some (rocPrepStage1 stage1aP stage1bP))
    (hs1a : Meets w p stage1aP (rocPrepRunLeanSpec w C_lean C'_lean))
    (hs1b : Meets w p stage1bP (rocPrepUnpackRootSpec w)) :
    Meets w p f (rocPrepStage1Spec w C_lean C'_lean) := by
  sep_enter inp with hm hG hXnd hXlt hgW hxW hhpW hw7
  wr_set L := C_lean inp.m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1)
  wr_set bud := rocPrepLeanUnpackBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
  wr_set s1aBud := rocPrepRunLeanBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
  have hs1a_le : 16 + s1aBud ≤ bud := by
    unfold bud rocPrepLeanUnpackBud s1aBud rocPrepRunLeanBud; dsimp only [L]; wr_omega
  have hfree1 : Assn.free inp.hp (bud + inp.r) =
      Assn.list inp.hp (List.replicate 5 0) *
      Assn.list (inp.hp + 5) (List.replicate 7 0) *
      Assn.list (inp.hp + 12) (List.replicate 4 0) *
      Assn.free (inp.hp + 16) (s1aBud + (bud - 16 - s1aBud + inp.r)) := by
    rw [show bud + inp.r = 5 + (7 + (4 + (s1aBud + (bud - 16 - s1aBud + inp.r)))) by wr_omega,
      Assn.free_add inp.hp 5 _,
      Assn.free_add (inp.hp + 5) 7 _,
      show inp.hp + 5 + 7 = inp.hp + 12 by wr_omega,
      Assn.free_add (inp.hp + 12) 4 _,
      show inp.hp + 12 + 4 = inp.hp + 16 by wr_omega,
      ← mul_assoc, ← mul_assoc]
  sep_apply hfree1
  sep_step from ⟨inp.G, inp.X, inp.m, inp.gPtr, inp.xPtr, inp.hp + 16, bud - 16 - s1aBud + inp.r⟩ -- stage1aP
  · have hDlean : D.IsLean (addCliqueList inp.G inp.X) inp.m := ‹_›
    have hdLen_le : D.encode.length ≤ L := ‹_›
    wr_set s1bBud := rocPrepUnpackRootBud inp.G.n inp.X.length D.encode.length
    have hs1b_le : s1bBud ≤ bud - 16 - s1aBud := by
      unfold bud rocPrepLeanUnpackBud s1aBud rocPrepRunLeanBud s1bBud rocPrepUnpackRootBud
      dsimp only [L]; wr_omega
    sep_step -- dPtr
    sep_step -- dLen
    have hfree1b : Assn.free hp1 (bud - 16 - s1aBud + inp.r) =
        Assn.free hp1 (s1bBud + (bud - 16 - s1aBud - s1bBud + inp.r)) :=
      congrArg (Assn.free hp1) (by wr_omega)
    sep_apply hfree1b
    sep_step from ⟨inp.G, inp.X, inp.m, D, inp.gPtr, inp.xPtr, dPtr, inp.hp, hp1,
      bud - 16 - s1aBud - s1bBud + inp.r⟩ -- stage1bP
    · wr_set bvPtr := hp1 + (D.k + 1)
      wr_set tePtr := bvPtr + D.encode.length
      have hblk_lean :
          (inp.hp + 16 ↦ dPtr) * (inp.hp + 16 + 1 ↦ D.encode.length) *
          Assn.block (inp.hp + 16 + 2) (dPtr - (inp.hp + 16 + 2)) *
          Assn.list dPtr D.encode *
          Assn.block (dPtr + D.encode.length) (hp1 - (dPtr + D.encode.length)) ≤
          Assn.block (inp.hp + 16) (hp1 - (inp.hp + 16)) := by
        have h1 : (inp.hp + 16 ↦ dPtr) * (inp.hp + 16 + 1 ↦ D.encode.length) ≤
            Assn.block (inp.hp + 16) ((inp.hp + 16 + 2) - (inp.hp + 16)) := by
          have : (inp.hp + 16 ↦ dPtr) * (inp.hp + 16 + 1 ↦ D.encode.length) =
              Assn.list (inp.hp + 16) [dPtr, D.encode.length] := by
            simp only [Assn.list_cons, Assn.list_nil, mul_one]
          rw [this]; exact list_le_block_sub (by simp)
        have h2 : Assn.list dPtr D.encode ≤ Assn.block dPtr ((dPtr + D.encode.length) - dPtr) :=
          list_le_block_sub rfl
        calc _ ≤ Assn.block (inp.hp + 16) ((inp.hp + 16 + 2) - (inp.hp + 16)) *
              Assn.block (inp.hp + 16 + 2) (dPtr - (inp.hp + 16 + 2)) *
              Assn.block dPtr ((dPtr + D.encode.length) - dPtr) *
              Assn.block (dPtr + D.encode.length) (hp1 - (dPtr + D.encode.length)) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) h2) le_rfl
          _ = _ := by
            rw [block_merge (by wr_omega) (by wr_omega),
                block_merge (by wr_omega) (by wr_omega),
                block_merge (by wr_omega) (by wr_omega)]
      have hfree_drop : Assn.free hp2 (bud - 16 - s1aBud - s1bBud + inp.r) ≤ Assn.free hp2 inp.r * Assn.gc := by
        rw [Nat.add_comm (bud - 16 - s1aBud - s1bBud) inp.r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hblk_lean
      sep_apply hfree_drop
      sep_step -- return hp2
      let out : RocPrepStage1Out inp.G inp.X inp.m L :=
        { D' := u.D'
          root := u.root
          boPtr := hp1
          bvPtr := bvPtr
          tePtr := tePtr
          hLean := u.hLean
          hD_G := u.hD_G
          hBnd := u.hBnd
          hroot_lt := u.hroot_lt
          hrX := u.hrX
          hte := u.hte
          hk_le := by have := u.hk_le; wr_omega
          hbTot_le := by have := u.hbTot_le; wr_omega
          hbo_bv := by have := u.hk; dsimp only [bvPtr]; wr_omega
          hbv_te := ‹_› }
      have hcred_nat : s1aBud + s1bBud + 100 ≤ bud := by
        dsimp only [bud, s1aBud, s1bBud]
        unfold rocPrepLeanUnpackBud rocPrepRunLeanBud rocPrepUnpackRootBud
        dsimp only [L] at hdLen_le ⊢; wr_omega
      have hcred : 0 ≤ (bud : ℤ) - (s1aBud : ℤ) - (s1bBud : ℤ) - 100 := by wr_omega
      rw [Assn.iSup_mul]
      refine Assn.le_iSup_of out ?_
      rw [pure_eq_one_of (⟨rfl, by dsimp only [out]; wr_omega, by dsimp only [out]; wr_omega, by wr_omega⟩ :
          [inp.m, inp.gPtr, inp.xPtr, inp.X.length, inp.hp] =
          [inp.m, inp.gPtr, inp.xPtr, inp.X.length, inp.hp] ∧
          inp.hp + 16 ≤ out.boPtr ∧
          out.tePtr + 2 * out.D'.treeEdges.length ≤ hp2 ∧ hp2 ≤ inp.hp + bud), one_mul]
      dsimp only [out]
      refine (Assn.mul_le_mul_of_le
        (Assn.credits_le_gc (by dsimp only [s1aBud, s1bBud] at hcred; wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      ac_rfl

/-- Stage 2 header wrapper: read `k, root, boPtr, bvPtr, tePtr, n` from `hdrPtr` and run
`rocRootTree` (`stage2P`) at `hp2`, returning `hp3`. -/
wram_def rocPrepStage2Hdr (stage2P : ℕ) (hdrPtr, hp2) {
  k := mem[hdrPtr]
  root := mem[hdrPtr + 1]
  boPtr := mem[hdrPtr + 3]
  bvPtr := mem[hdrPtr + 4]
  tePtr := mem[hdrPtr + 5]
  n := mem[hdrPtr + 12]
  teLen := k - 1
  hp3 := stage2P(n, k, root, tePtr, teLen, boPtr, bvPtr, hp2)
  return hp3
}

/-- Named input for `rocPrepStage2HdrSpec`. -/
structure RocPrepStage2HdrInput where
  G : Graph
  X : List ℕ
  D' : TreeDecomp
  root : ℕ
  hD_G : D'.IsTreeDecomposition G
  hroot_lt : root < D'.k
  hte : D'.treeEdges.length + 1 = D'.k
  xPtr : ℕ
  hdrPtr : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  hp2 : ℕ
  r : ℕ

/-- Bundled 3-chunk initial 16-word header (after Stage 1, before Stage 3 overwrites words 5..11). -/
def rocPrepInitHdr (hdrPtr k root bTot boPtr bvPtr tePtr n mE xPtr a : ℕ) : Assn :=
  Assn.list hdrPtr [k, root, bTot, boPtr, bvPtr] *
  Assn.list (hdrPtr + 5) [tePtr, 0, 0, 0, 0, 0, 0] *
  Assn.list (hdrPtr + 12) [n, mE, xPtr, a]

/-- Bundled 5 Stage-2 output arrays (`block`, `dist`, `block`, `par`, `high`), kept opaque across
`stage2HdrP` → `stage3WrapP` so `rocPrepStage23_meets` manipulates 1 atom instead of 5. -/
def rocStage2Arrays (hp2 k teLen : ℕ) (dist par high : List ℕ) : Assn :=
  let distPtr := hp2 + 4 * teLen + k + 1 + 2 * teLen
  let parPtr := distPtr + k + k
  let highPtr := parPtr + k
  Assn.block hp2 (distPtr - hp2) *
  Assn.list distPtr dist *
  Assn.block (distPtr + k) k *
  Assn.list parPtr par *
  Assn.list highPtr high

/-- Specification of `rocPrepStage2Hdr`. -/
def rocPrepStage2HdrSpec (w : ℕ) : Spec RocPrepStage2HdrInput where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let teLen := inp.D'.treeEdges.length
    let sp := setupSpace inp.G.n k teLen
    let cost := rocRootTreeCost inp.G.n k teLen bTot + sp + 80
    ⌜args = [inp.hdrPtr, inp.hp2] ∧
      inp.hdrPtr + 16 < 2 ^ w ∧
      inp.hp2 + sp + inp.r < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    rocPrepInitHdr inp.hdrPtr k inp.root bTot inp.boPtr inp.bvPtr inp.tePtr
      inp.G.n inp.G.m inp.xPtr inp.X.length *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.tePtr (edgeCells inp.D'.treeEdges) *
    Assn.free inp.hp2 (sp + inp.r) *
    $ (cost : ℤ)
  post := fun inp args hp3 =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let teLen := inp.D'.treeEdges.length
    ⨆ (dist : List ℕ) (par : List ℕ) (high : List ℕ),
      ⌜args = [inp.hdrPtr, inp.hp2] ∧
        BfsDist k (adjOf (doubleEdgeList inp.D'.treeEdges)) inp.root dist ∧
        par = computeParents inp.D'.treeEdges dist (List.replicate k inp.root) ∧
        high = computeHighest k (bagFun inp.D') dist (List.replicate inp.G.n k) ∧
        hp3 = inp.hp2 + setupSpace inp.G.n k teLen⌝ *
      rocPrepInitHdr inp.hdrPtr k inp.root bTot inp.boPtr inp.bvPtr inp.tePtr
        inp.G.n inp.G.m inp.xPtr inp.X.length *
      Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
      Assn.list inp.tePtr (edgeCells inp.D'.treeEdges) *
      rocStage2Arrays inp.hp2 k teLen dist par high *
      Assn.free hp3 inp.r

theorem rocPrepStage2Hdr_meets {w : ℕ} {p : Program} {f stage2P : ℕ}
    (hp : p.procs[f]? = some (rocPrepStage2Hdr stage2P))
    (hs2 : Meets w p stage2P (rocRootTreeSpec w)) :
    Meets w p f (rocPrepStage2HdrSpec w) := by
  sep_enter inp with hhdrW hhp2W hw7
  wr_set k := inp.D'.k
  wr_set bTot := totalBagSize inp.D'
  wr_set teLen := inp.D'.treeEdges.length
  have hte_eq_k : teLen = k - 1 := by have := inp.hte; wr_omega
  have hte_lt : ∀ e ∈ inp.D'.treeEdges, e.1 < k ∧ e.2 < k := fun e he =>
    ⟨(inp.hD_G.1 e he).1, (inp.hD_G.1 e he).2.1⟩
  have hbags_lt : ∀ t < k, ∀ u ∈ bagFun inp.D' t, u < inp.G.n := fun t ht u hu =>
    inp.hD_G.2.2.2.2.1 ⟨t, ht⟩ u ((mem_bag_iff_mem_bagFun inp.D' t u).mpr hu)
  have hhdr_un : rocPrepInitHdr inp.hdrPtr k inp.root bTot inp.boPtr inp.bvPtr inp.tePtr
      inp.G.n inp.G.m inp.xPtr inp.X.length =
      Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
      Assn.list (inp.hdrPtr + 5) [inp.tePtr, 0, 0, 0, 0, 0, 0] *
      Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] := rfl
  sep_apply hhdr_un
  sep_step -- k
  sep_step -- root
  sep_step -- boPtr
  sep_step -- bvPtr
  sep_step -- tePtr
  sep_step -- n
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk_1 hroot hboPtr hbvPtr htePtr hn
  subst k_1 root boPtr bvPtr tePtr n
  sep_step -- teLen := k - 1
  sep_step from (inp.G.n, k, inp.root, inp.D'.treeEdges, bagFun inp.D', inp.r) -- stage2P
  · sep_apply hhdr_un.symm
    have harr_fold :
        Assn.block inp.hp2 ((inp.hp2 + 4 * teLen + k + 1 + 2 * teLen) - inp.hp2) *
        Assn.list (inp.hp2 + 4 * teLen + k + 1 + 2 * teLen) dist *
        Assn.block (inp.hp2 + 4 * teLen + k + 1 + 2 * teLen + k) k *
        Assn.list (inp.hp2 + 4 * teLen + k + 1 + 2 * teLen + k + k) par *
        Assn.list (inp.hp2 + 4 * teLen + k + 1 + 2 * teLen + k + k + k) high =
        rocStage2Arrays inp.hp2 k teLen dist par high := rfl
    sep_apply harr_fold
    sep_step -- return hp3
    dsimp only [k, bTot, teLen, totalBagSize]; wr_omega
  · exact inp.hroot_lt

/-- Stage 3 wrapper: read `k, n`, compute `highPtr, parPtr, distPtr` backwards from `hp3`, run
`rocPrepCsrs` (`stage3P`), collapse `[hp2, postPtr)` into a single `Assn.block`, and return `hp4`. -/
wram_def rocPrepStage3Wrap (stage3P : ℕ) (gPtr, hdrPtr, hp3) {
  k := mem[hdrPtr]
  n := mem[hdrPtr + 12]
  highPtr := hp3 - n
  parPtr := highPtr - k
  distPtr := parPtr - k - k
  hp4 := stage3P(gPtr, hdrPtr, distPtr, parPtr, highPtr, hp3)
  return hp4
}

/-- Named input for `rocPrepStage3WrapSpec`. -/
structure RocPrepStage3WrapInput where
  G : Graph
  X : List ℕ
  m : ℕ
  D' : TreeDecomp
  root : ℕ
  hLean : D'.IsLean (addCliqueGraph G X.toFinset) m
  hD_G : D'.IsTreeDecomposition G
  hBnd : ∀ t < D'.k, (bagFun D' t).Nodup
  hroot_lt : root < D'.k
  hrX : X.toFinset ⊆ D'.bag root
  hte : D'.treeEdges.length + 1 = D'.k
  dist : List ℕ
  par : List ℕ
  high : List ℕ
  hbfsD : BfsDist D'.k (adjOf (doubleEdgeList D'.treeEdges)) root dist
  hpar_def : par = computeParents D'.treeEdges dist (List.replicate D'.k root)
  hhigh_def : high = computeHighest D'.k (bagFun D') dist (List.replicate G.n D'.k)
  gPtr : ℕ
  xPtr : ℕ
  hdrPtr : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  hp2 : ℕ
  r : ℕ

/-- Bundled 12-atom core heap payload of Stage 3 (`rocPrepStage3Wrap` and `rocPrepStage23`),
kept opaque across `stage3WrapP` calls so `sep_step` manipulates 3–4 atoms instead of 15. -/
def rocPrepStage3Body {G : Graph} {X : List ℕ} {m : ℕ}
    (gPtr xPtr hdrPtr : ℕ) (out : RocPrepTreeOut G X m) : Assn :=
  Assn.list gPtr G.encode *
  Assn.list xPtr X *
  Assn.list hdrPtr (rocPrepHdr0 out) *
  Assn.list (hdrPtr + 5) (rocPrepHdr1 out) *
  Assn.list (hdrPtr + 12) (rocPrepHdr2 G xPtr X) *
  Assn.adj out.boPtr out.bvPtr out.D.k (bagFun out.D) *
  Assn.list out.postPtr (postorderList out.D.k out.dist) *
  Assn.block (out.postPtr + out.D.k) (out.chOff - (out.postPtr + out.D.k)) *
  Assn.adj out.chOff out.chVal out.D.k (childrenFun out.par out.r.1 out.D.k) *
  Assn.adj out.sepOff out.sepVal out.D.k (sepFun X out.r.1 out.high (bagFun out.D)) *
  Assn.block (out.sepVal + start (sepFun X out.r.1 out.high (bagFun out.D)) out.D.k)
    (out.oeOff - (out.sepVal + start (sepFun X out.r.1 out.high (bagFun out.D)) out.D.k)) *
  Assn.adj out.oeOff out.oeVal out.D.k (ownedEdgeIdsFun G out.dist out.high)

/-- Specification of `rocPrepStage3Wrap`. -/
def rocPrepStage3WrapSpec (w : ℕ) : Spec RocPrepStage3WrapInput where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let teLen := inp.D'.treeEdges.length
    let hp3 := inp.hp2 + setupSpace inp.G.n k teLen
    let s3Bud := rocPrepCsrsBud k inp.X.length bTot inp.G.m
    ⌜args = [inp.gPtr, inp.hdrPtr, hp3] ∧
      inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.hdrPtr + 16 ≤ inp.boPtr ∧
      inp.boPtr + (k + 1) = inp.bvPtr ∧
      inp.bvPtr + bTot ≤ inp.tePtr ∧
      inp.tePtr + 2 * teLen ≤ inp.hp2 ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      hp3 + s3Bud + inp.r < 2 ^ w ∧ 7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    rocPrepInitHdr inp.hdrPtr k inp.root bTot inp.boPtr inp.bvPtr inp.tePtr
      inp.G.n inp.G.m inp.xPtr inp.X.length *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    rocStage2Arrays inp.hp2 k teLen inp.dist inp.par inp.high *
    Assn.free hp3 (s3Bud + inp.r) *
    $ ((s3Bud + 80 : ℕ) : ℤ)
  post := fun inp args v =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let hp3 := inp.hp2 + setupSpace inp.G.n k inp.D'.treeEdges.length
    let s3Bud := rocPrepCsrsBud k inp.X.length bTot inp.G.m
    ⨆ (out : RocPrepTreeOut inp.G inp.X inp.m),
    ⌜args = [inp.gPtr, inp.hdrPtr, hp3] ∧
      out.D = inp.D' ∧ out.boPtr = inp.boPtr ∧ out.bvPtr = inp.bvPtr ∧
      inp.hp2 ≤ out.postPtr ∧ out.oeVal + inp.G.m = v ∧ v ≤ hp3 + s3Bud⌝ *
    rocPrepStage3Body inp.gPtr inp.xPtr inp.hdrPtr out *
    Assn.block inp.hp2 (out.postPtr - inp.hp2) *
    Assn.free v inp.r

private lemma rocStage2_tree_props {G : Graph} {X : List ℕ} {m : ℕ} {D' : TreeDecomp} {root : ℕ}
    (hLean : D'.IsLean (addCliqueGraph G X.toFinset) m)
    (hD_G : D'.IsTreeDecomposition G)
    (hroot_lt : root < D'.k)
    {dist par high : List ℕ}
    (hbfsD : BfsDist D'.k (adjOf (doubleEdgeList D'.treeEdges)) root dist)
    (hpar_def : par = computeParents D'.treeEdges dist (List.replicate D'.k root))
    (hhigh_def : high = computeHighest D'.k (bagFun D') dist (List.replicate G.n D'.k)) :
    let rFin : Fin D'.k := ⟨root, hroot_lt⟩
    dist.length = D'.k ∧
    (∀ t : Fin D'.k, dist.getD t.1 0 = D'.tree.dist rFin t) ∧
    (∀ t < D'.k, dist.getD t 0 < D'.k) ∧
    IsParentArray D' rFin par ∧
    par.length = D'.k ∧
    (∀ t < D'.k, par.getD t 0 < D'.k) ∧
    high.length = G.n ∧
    (∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD_G rFin v hv).1) ∧
    (∀ v (hv : v < G.n), high.getD v 0 = (highestBag hLean.1 rFin v hv).1) ∧
    (∀ v < G.n, high.getD v 0 < D'.k) := by
  let rFin : Fin D'.k := ⟨root, hroot_lt⟩
  have hbfs_res := bfsDist_eq_tree_dist hD_G.1 hD_G.2.2.1 rFin hbfsD
  have hdist_len : dist.length = D'.k := hbfs_res.1
  have hdist_eq : ∀ t : Fin D'.k, dist.getD t.1 0 = D'.tree.dist rFin t := fun t => (hbfs_res.2 t).1
  have hdist_lt : ∀ t < D'.k, dist.getD t 0 < D'.k := fun t ht => by
    rw [hdist_eq ⟨t, ht⟩]; exact (hbfs_res.2 ⟨t, ht⟩).2
  have hpar_ok : IsParentArray D' rFin par := by
    rw [hpar_def]
    exact computeParents_isParent hD_G.1 hD_G.2.2.1 rFin hdist_eq (List.length_replicate)
  have hpar_lt : ∀ t < D'.k, par.getD t 0 < D'.k := by
    intro t ht
    by_cases htr : t = root
    · rw [htr, hpar_def]
      have h0 : dist.getD root 0 = 0 := by rw [hdist_eq rFin]; exact SimpleGraph.dist_self
      have hr0 : (List.replicate D'.k root).getD root 0 = root := by
        rw [List.getD_eq_getElem _ _ (by simp; exact hroot_lt)]; simp
      have hte_dist_ne : ∀ e ∈ D'.treeEdges, dist.getD e.1 0 ≠ dist.getD e.2 0 := by
        intro e he
        have hlt := hD_G.1 e he
        have hadj : D'.tree.Adj ⟨e.1, hlt.1⟩ ⟨e.2, hlt.2.1⟩ :=
          ⟨fun h => hlt.2.2 (congrArg Fin.val h), e, he, Or.inl ⟨rfl, rfl⟩⟩
        rw [hdist_eq ⟨e.1, hlt.1⟩, hdist_eq ⟨e.2, hlt.2.1⟩]
        rcases hD_G.2.2.1.dist_eq_dist_add_one_of_adj rFin hadj with h1 | h2 <;> wr_omega
      rw [computeParents_getD_root h0 hte_dist_ne hr0 (by simp; exact hroot_lt)]; exact hroot_lt
    · exact (hpar_ok.2 ⟨t, ht⟩ (fun h => htr (congrArg Fin.val h))).1
  have hhigh_res : high.length = G.n ∧
      ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hD_G rFin v hv).1 := by
    rw [hhigh_def]; exact computeHighest_eq_highestBag hD_G rFin hdist_eq
  have hhigh_lean : ∀ v (hv : v < G.n), high.getD v 0 = (highestBag hLean.1 rFin v hv).1 := by
    intro v hv
    rw [hhigh_res.2 v hv]
    exact congrArg Fin.val (highestBag_eq_of_bag_eq hD_G hLean.1 rFin hv hv)
  have hhigh_lt : ∀ v < G.n, high.getD v 0 < D'.k := fun v hv => by
    rw [hhigh_res.2 v hv]; exact (highestBag hD_G rFin v hv).2
  exact ⟨hdist_len, hdist_eq, hdist_lt, hpar_ok, hpar_ok.1, hpar_lt,
    hhigh_res.1, hhigh_res.2, hhigh_lean, hhigh_lt⟩

private lemma rocStage23_mid_blk {hp2 distPtr parPtr highPtr hp3 postPtr k n : ℕ}
    {dist par high : List ℕ}
    (hd : dist.length = k) (hp : par.length = k) (hh : high.length = n)
    (h1 : hp2 ≤ distPtr) (h2 : distPtr + k + k = parPtr)
    (h3 : parPtr + k = highPtr) (h4 : highPtr + n = hp3) (h5 : hp3 ≤ postPtr) :
    Assn.block hp2 (distPtr - hp2) *
    Assn.list distPtr dist *
    Assn.block (distPtr + k) k *
    Assn.list parPtr par *
    Assn.list highPtr high *
    Assn.block hp3 (postPtr - hp3) ≤
    Assn.block hp2 (postPtr - hp2) := by
  have hd_b : Assn.list distPtr dist ≤ Assn.block distPtr ((distPtr + k) - distPtr) :=
    list_le_block_sub (by wr_omega)
  have hk_b : Assn.block (distPtr + k) k = Assn.block (distPtr + k) (parPtr - (distPtr + k)) := by
    congr 1; wr_omega
  have hp_b : Assn.list parPtr par ≤ Assn.block parPtr (highPtr - parPtr) :=
    list_le_block_sub (by wr_omega)
  have hh_b : Assn.list highPtr high ≤ Assn.block highPtr (hp3 - highPtr) :=
    list_le_block_sub (by wr_omega)
  calc _ ≤ Assn.block hp2 (distPtr - hp2) *
        Assn.block distPtr ((distPtr + k) - distPtr) *
        Assn.block (distPtr + k) (parPtr - (distPtr + k)) *
        Assn.block parPtr (highPtr - parPtr) *
        Assn.block highPtr (hp3 - highPtr) *
        Assn.block hp3 (postPtr - hp3) := by
        rw [hk_b]
        exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hd_b) le_rfl) hp_b) hh_b) le_rfl
    _ = _ := by
        rw [block_merge (by wr_omega) (by wr_omega),
            block_merge (by wr_omega) (by wr_omega),
            block_merge (by wr_omega) (by wr_omega),
            block_merge (by wr_omega) (by wr_omega),
            block_merge (by wr_omega) (by wr_omega)]

theorem rocPrepStage3Wrap_meets {w : ℕ} {p : Program} {f stage3P : ℕ}
    (hp : p.procs[f]? = some (rocPrepStage3Wrap stage3P))
    (hs3 : Meets w p stage3P (rocPrepCsrsSpec w)) :
    Meets w p f (rocPrepStage3WrapSpec w) := by
  sep_enter inp with hG hXnd hXlt hhdr_bo hbo_bv hbv_te hte_hp2 hgW hxW hhp3W hw7
  wr_set k := inp.D'.k
  wr_set bTot := totalBagSize inp.D'
  wr_set teLen := inp.D'.treeEdges.length
  wr_set s2Sp := setupSpace inp.G.n k teLen
  wr_set hp3 := inp.hp2 + s2Sp
  wr_set s3Bud := rocPrepCsrsBud k inp.X.length bTot inp.G.m
  obtain ⟨hdist_len, hdist_eq, hdist_lt, hpar_ok, hpar_len, hpar_lt,
    hhigh_len, hhigh_G, hhigh_lean, hhigh_lt⟩ :=
    rocStage2_tree_props inp.hLean inp.hD_G inp.hroot_lt inp.hbfsD inp.hpar_def inp.hhigh_def
  have hbags_lt : ∀ t < k, ∀ u ∈ bagFun inp.D' t, u < inp.G.n := fun t ht u hu =>
    inp.hD_G.2.2.2.2.1 ⟨t, ht⟩ u ((mem_bag_iff_mem_bagFun inp.D' t u).mpr hu)
  let rFin : Fin inp.D'.k := ⟨inp.root, inp.hroot_lt⟩
  have hhdr_un : rocPrepInitHdr inp.hdrPtr k inp.root bTot inp.boPtr inp.bvPtr inp.tePtr
      inp.G.n inp.G.m inp.xPtr inp.X.length =
      Assn.list inp.hdrPtr [k, inp.root, bTot, inp.boPtr, inp.bvPtr] *
      Assn.list (inp.hdrPtr + 5) [inp.tePtr, 0, 0, 0, 0, 0, 0] *
      Assn.list (inp.hdrPtr + 12) [inp.G.n, inp.G.m, inp.xPtr, inp.X.length] := rfl
  sep_apply hhdr_un
  sep_step -- k
  sep_step -- n
  simp only [List.getElem_cons_zero] at hk_1 hn
  subst k_1 n
  sep_step -- highPtr
  sep_step -- parPtr
  sep_step -- distPtr
  wr_set parPtr := highPtr - k
  have hhighP : inp.hp2 + 4 * teLen + k + 1 + 2 * teLen + k + k + k = highPtr := by
    have h1 : highPtr = hp3 - inp.G.n := ‹_›
    dsimp only [hp3, s2Sp] at h1; unfold setupSpace at h1; wr_omega
  have hparP : inp.hp2 + 4 * teLen + k + 1 + 2 * teLen + k + k = parPtr := by
    dsimp only [parPtr]; wr_omega
  have hdistP : inp.hp2 + 4 * teLen + k + 1 + 2 * teLen = distPtr := by
    have h2 : distPtr = highPtr - k - k - k := ‹_›
    wr_omega
  have hs2_re :
      rocStage2Arrays inp.hp2 k teLen inp.dist inp.par inp.high =
      Assn.block inp.hp2 (distPtr - inp.hp2) *
      Assn.list distPtr inp.dist *
      Assn.block (distPtr + k) k *
      Assn.list parPtr inp.par *
      Assn.list highPtr inp.high := by
    unfold rocStage2Arrays; dsimp only; rw [hhighP, hparP, hdistP]
  sep_apply hs2_re
  sep_step from ⟨inp.G, inp.X, inp.D', inp.root, inp.dist, inp.par, inp.high,
    inp.gPtr, inp.hdrPtr, distPtr, parPtr, highPtr, hp3,
    inp.boPtr, inp.bvPtr, inp.tePtr, inp.xPtr, inp.r⟩ -- stage3P
  · wr_set postPtr := hp3 + 5 * k
    wr_set chOff := postPtr + k + 2 * (k - 1)
    wr_set sepOff := chOff + (k + 1) + (k - 1)
    wr_set oeOff := sepOff + (k + 1) + (inp.X.length + bTot) + 2 * inp.G.m
    let out : RocPrepTreeOut inp.G inp.X inp.m :=
      { D := inp.D'
        hLean := inp.hLean
        hD_G := inp.hD_G
        hBnd := inp.hBnd
        r := rFin
        hrX := inp.hrX
        dist := inp.dist
        par := inp.par
        high := inp.high
        hdistLen := hdist_len
        hparLen := hpar_len
        hhighLen := hhigh_len
        hdist := hdist_eq
        hpar := hpar_ok
        hhigh := hhigh_G
        hhigh_lean := hhigh_lean
        boPtr := inp.boPtr
        bvPtr := inp.bvPtr
        oeOff := oeOff
        oeVal := oeOff + k + 1
        sepOff := sepOff
        sepVal := sepOff + k + 1
        chOff := chOff
        chVal := chOff + k + 1
        postPtr := postPtr
        hlayout := ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
          by have := start_sepFun_le inp.X inp.root inp.high (bagFun inp.D') inp.D'.k
             have hb_eq : start (bagFun inp.D') inp.D'.k = totalBagSize inp.D' := rfl
             dsimp only [oeOff, sepOff, chOff, postPtr, rFin, k, bTot] at this ⊢; wr_omega, by wr_omega⟩ }
    have hmid_blk := rocStage23_mid_blk (hp2 := inp.hp2) (distPtr := distPtr)
      (parPtr := parPtr) (highPtr := highPtr) (hp3 := hp3) (postPtr := postPtr)
      hdist_len hpar_len hhigh_len
      (by wr_omega) (by wr_omega) (by wr_omega) (by dsimp only [hp3, s2Sp]; unfold setupSpace; wr_omega) (by wr_omega)
    sep_apply hmid_blk
    refine SE.ret (EvalsTo.reg _) rfl rfl ?_
    dsimp only [argRegs, Outcome.value, rocPrepStage3WrapSpec, Expr.size]
    rw [show [inp.gPtr, inp.hdrPtr, hp3, k, inp.G.n, highPtr, parPtr, distPtr, hp4].getD 8 0 = hp4 from rfl]
    rw [Assn.iSup_mul]
    refine Assn.le_iSup_of out ?_
    unfold rocPrepStage3Body rocPrepHdr0 rocPrepHdr1 rocPrepHdr2
    have hle_s3 : oeOff + (inp.D'.k + 1) + inp.G.m ≤
        hp3 + rocPrepCsrsBud inp.D'.k inp.X.length (totalBagSize inp.D') inp.G.m := ‹_›
    rw [pure_eq_one_of (⟨rfl, rfl, rfl, rfl, by dsimp only [out]; wr_omega,
        by dsimp only [out, k] at hhp4 ⊢; wr_omega, by dsimp only [k, bTot, s3Bud] at hhp4 hle_s3 ⊢; wr_omega⟩ :
        [inp.gPtr, inp.hdrPtr, hp3] = [inp.gPtr, inp.hdrPtr, hp3] ∧
        out.D = inp.D' ∧ out.boPtr = inp.boPtr ∧ out.bvPtr = inp.bvPtr ∧
        inp.hp2 ≤ out.postPtr ∧ out.oeVal + inp.G.m = hp4 ∧ hp4 ≤ hp3 + s3Bud), one_mul]
    dsimp only [out, k, rFin]
    rw [show oeOff + (inp.D'.k + 1) + inp.G.m = hp4 from hhp4.symm]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by dsimp only [k, bTot, s3Bud]; wr_omega)) le_rfl).trans (le_of_eq ?_)
    simp only [List.prod_cons, List.prod_nil, mul_one]
    ac_rfl
  · exact inp.hroot_lt

/-- Stages 2 and 3 combined: run `rocPrepStage2Hdr` (`stage2HdrP`) at `hp2`, then
run `rocPrepStage3Wrap` (`stage3WrapP`) at `hp3`, returning `hp4`. -/
wram_def rocPrepStage23 (stage2HdrP stage3WrapP : ℕ) (gPtr, hdrPtr, hp2) {
  hp3 := stage2HdrP(hdrPtr, hp2)
  hp4 := stage3WrapP(gPtr, hdrPtr, hp3)
  return hp4
}

/-- Budget for Stages 2 and 3 combined (`rocPrepStage23`). -/
def rocPrepStage23Bud (n mE a k bTot : ℕ) : ℕ :=
  rocRootTreeCost n k (k - 1) bTot + setupSpace n k (k - 1) + rocPrepCsrsBud k a bTot mE + 250

/-- Named input for `rocPrepStage23Spec`. -/
structure RocPrepStage23Input where
  G : Graph
  X : List ℕ
  m : ℕ
  D' : TreeDecomp
  root : ℕ
  hLean : D'.IsLean (addCliqueGraph G X.toFinset) m
  hD_G : D'.IsTreeDecomposition G
  hBnd : ∀ t < D'.k, (bagFun D' t).Nodup
  hroot_lt : root < D'.k
  hrX : X.toFinset ⊆ D'.bag root
  hte : D'.treeEdges.length + 1 = D'.k
  gPtr : ℕ
  xPtr : ℕ
  hdrPtr : ℕ
  boPtr : ℕ
  bvPtr : ℕ
  tePtr : ℕ
  hp2 : ℕ
  r : ℕ

/-- Specification of Stages 2 and 3 combined (`rocPrepStage23`). -/
def rocPrepStage23Spec (w : ℕ) : Spec RocPrepStage23Input where
  pre := fun inp args =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let bud := rocPrepStage23Bud inp.G.n inp.G.m inp.X.length k bTot
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.hp2] ∧
      inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
      inp.hdrPtr + 16 ≤ inp.boPtr ∧
      inp.boPtr + (k + 1) = inp.bvPtr ∧
      inp.bvPtr + bTot ≤ inp.tePtr ∧
      inp.tePtr + 2 * inp.D'.treeEdges.length ≤ inp.hp2 ∧
      inp.gPtr + inp.G.encode.length < 2 ^ w ∧
      inp.xPtr + inp.X.length < 2 ^ w ∧
      inp.hp2 + bud + inp.r < 2 ^ w ∧
      7 < 2 ^ w⌝ *
    Assn.list inp.gPtr inp.G.encode *
    Assn.list inp.xPtr inp.X *
    rocPrepInitHdr inp.hdrPtr k inp.root bTot inp.boPtr inp.bvPtr inp.tePtr
      inp.G.n inp.G.m inp.xPtr inp.X.length *
    Assn.adj inp.boPtr inp.bvPtr k (bagFun inp.D') *
    Assn.list inp.tePtr (edgeCells inp.D'.treeEdges) *
    Assn.free inp.hp2 (bud + inp.r) *
    $ (bud : ℤ)
  post := fun inp args v =>
    let k := inp.D'.k
    let bTot := totalBagSize inp.D'
    let bud := rocPrepStage23Bud inp.G.n inp.G.m inp.X.length k bTot
    ⨆ (out : RocPrepTreeOut inp.G inp.X inp.m),
    ⌜args = [inp.gPtr, inp.hdrPtr, inp.hp2] ∧
      out.D = inp.D' ∧ out.boPtr = inp.boPtr ∧ out.bvPtr = inp.bvPtr ∧
      inp.hp2 ≤ out.postPtr ∧ out.oeVal + inp.G.m = v ∧ v ≤ inp.hp2 + bud⌝ *
    Assn.list inp.tePtr (edgeCells inp.D'.treeEdges) *
    rocPrepStage3Body inp.gPtr inp.xPtr inp.hdrPtr out *
    Assn.block inp.hp2 (out.postPtr - inp.hp2) *
    Assn.free v inp.r

theorem rocPrepStage23_meets {w : ℕ} {p : Program}
    {f stage2HdrP stage3WrapP : ℕ}
    (hp : p.procs[f]? = some (rocPrepStage23 stage2HdrP stage3WrapP))
    (hs2 : Meets w p stage2HdrP (rocPrepStage2HdrSpec w))
    (hs3 : Meets w p stage3WrapP (rocPrepStage3WrapSpec w)) :
    Meets w p f (rocPrepStage23Spec w) := by
  sep_enter inp with hG hXnd hXlt hhdr_bo hbo_bv hbv_te hte_hp2 hgW hxW hhp2W hw7
  wr_set k := inp.D'.k
  wr_set bTot := totalBagSize inp.D'
  wr_set teLen := inp.D'.treeEdges.length
  wr_set s2Sp := setupSpace inp.G.n k teLen
  wr_set s2Cost := rocRootTreeCost inp.G.n k teLen bTot
  wr_set s3Bud := rocPrepCsrsBud k inp.X.length bTot inp.G.m
  wr_set bud := rocPrepStage23Bud inp.G.n inp.G.m inp.X.length k bTot
  have hte_eq_k : teLen = k - 1 := by have := inp.hte; wr_omega
  have hbud_eq : bud = s2Cost + s2Sp + s3Bud + 250 := by
    unfold bud rocPrepStage23Bud s2Cost s2Sp s3Bud; rw [hte_eq_k]
  obtain ⟨rem3, hrem3⟩ : ∃ x, x = bud - s2Sp - s3Bud + inp.r := ⟨_, rfl⟩
  have hfree2 : Assn.free inp.hp2 (bud + inp.r) =
      Assn.free inp.hp2 (s2Sp + (s3Bud + rem3)) :=
    congrArg (Assn.free inp.hp2) (by wr_omega)
  sep_apply hfree2
  sep_step from ⟨inp.G, inp.X, inp.D', inp.root, inp.hD_G, inp.hroot_lt, inp.hte,
    inp.xPtr, inp.hdrPtr, inp.boPtr, inp.bvPtr, inp.tePtr, inp.hp2,
    s3Bud + rem3⟩ -- stage2HdrP
  · sep_step from ⟨inp.G, inp.X, inp.m, inp.D', inp.root, inp.hLean, inp.hD_G, inp.hBnd, inp.hroot_lt,
      inp.hrX, inp.hte, dist, par, high, ‹_›, ‹_›, ‹_›,
      inp.gPtr, inp.xPtr, inp.hdrPtr, inp.boPtr, inp.bvPtr, inp.tePtr, inp.hp2, rem3⟩ -- stage3WrapP
    · have hfree_drop : Assn.free hp4 rem3 ≤ Assn.free hp4 inp.r * Assn.gc := by
        rw [hrem3, Nat.add_comm (bud - s2Sp - s3Bud) inp.r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hfree_drop
      refine SE.ret (EvalsTo.reg _) rfl rfl ?_
      dsimp only [argRegs, Outcome.value, rocPrepStage23Spec, Expr.size]
      rw [show [inp.gPtr, inp.hdrPtr, inp.hp2, hp3, hp4].getD 4 0 = hp4 from rfl]
      rw [Assn.iSup_mul]
      refine Assn.le_iSup_of out ?_
      have hcred : 0 ≤ (bud : ℤ) - (s2Cost + s2Sp + 80 : ℤ) - (s3Bud + 80 : ℤ) - 60 := by wr_omega
      have hle_hp4 : hp4 ≤ inp.hp2 + bud := by
        have h9 : out.oeVal + inp.G.m ≤
            inp.hp2 + setupSpace inp.G.n inp.D'.k inp.D'.treeEdges.length +
              rocPrepCsrsBud inp.D'.k inp.X.length (totalBagSize inp.D') inp.G.m := ‹_›
        dsimp only [k, bTot, teLen, s2Sp, s3Bud] at hbud_eq ⊢
        wr_omega
      rw [pure_eq_one_of (⟨rfl, ‹_›, ‹_›, ‹_›, ‹_›, hhp4.symm, hle_hp4⟩ :
          [inp.gPtr, inp.hdrPtr, inp.hp2] = [inp.gPtr, inp.hdrPtr, inp.hp2] ∧
          out.D = inp.D' ∧ out.boPtr = inp.boPtr ∧ out.bvPtr = inp.bvPtr ∧
          inp.hp2 ≤ out.postPtr ∧ out.oeVal + inp.G.m = hp4 ∧ hp4 ≤ inp.hp2 + bud), one_mul]
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by dsimp only [k, bTot, teLen, s2Cost, s2Sp, s3Bud] at hcred ⊢; wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      ac_rfl
    · dsimp only [k, bTot, teLen, s2Sp, s3Bud] at hrem3 hbud_eq ⊢; wr_omega
  · dsimp only [k, bTot, teLen, s2Sp, s3Bud] at hrem3 hbud_eq ⊢; wr_omega

/-- Full tree-decomposition preparation for the rows-or-clique step of Lemma 14.1:
runs `rocPrepStage1` (`stage1P`) and `rocPrepStage23` (`stage23P`), returning `hp4`. -/
wram_def rocPrepTree (stage1P stage23P : ℕ) (m, gPtr, xPtr, a, hp) {
  hp2 := stage1P(m, gPtr, xPtr, a, hp)
  hp4 := stage23P(gPtr, hp, hp2)
  return hp4
}

/-- Named input for `rocPrepTreeSpec`. -/
structure RocPrepTreeInput where
  G : Graph
  X : List ℕ
  m : ℕ
  r : ℕ

/-- Specification of `rocPrepTree`. -/
def rocPrepTreeSpec (w : ℕ) (C_lean : ℕ → ℕ) (C'_lean : ℕ) : Spec RocPrepTreeInput where
  pre := fun inp args =>
    let bud := rocPrepTreeBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (hp : ℕ),
      ⌜args = [inp.m, gPtr, xPtr, inp.X.length, hp] ∧
        1 ≤ inp.m ∧ inp.G.IsValid ∧ inp.X.Nodup ∧ (∀ v ∈ inp.X, v < inp.G.n) ∧
        gPtr + inp.G.encode.length < 2 ^ w ∧
        xPtr + inp.X.length < 2 ^ w ∧
        hp + bud + inp.r < 2 ^ w ∧
        7 < 2 ^ w⌝ *
      Assn.list gPtr inp.G.encode *
      Assn.list xPtr inp.X *
      Assn.free hp (bud + inp.r) *
      $ (bud : ℤ)
  post := fun inp args v =>
    let bud := rocPrepTreeBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
    let L := C_lean inp.m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1)
    ⨆ (gPtr : ℕ) (xPtr : ℕ) (hp : ℕ) (out : RocPrepTreeOut inp.G inp.X inp.m),
      ⌜args = [inp.m, gPtr, xPtr, inp.X.length, hp] ∧
        out.D.k ≤ L ∧ totalBagSize out.D ≤ L ∧
        hp + 16 ≤ out.boPtr ∧ out.oeVal + inp.G.m ≤ v ∧ v ≤ hp + bud⌝ *
      Assn.list gPtr inp.G.encode *
      Assn.list xPtr inp.X *
      rocPrepTreeAssn hp v xPtr out *
      Assn.free v inp.r

theorem rocPrepTree_meets {w : ℕ} {p : Program}
    {f stage1P stage23P : ℕ}
    {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    (hp : p.procs[f]? = some (rocPrepTree stage1P stage23P))
    (hs1 : Meets w p stage1P (rocPrepStage1Spec w C_lean C'_lean))
    (hs23 : Meets w p stage23P (rocPrepStage23Spec w)) :
    Meets w p f (rocPrepTreeSpec w C_lean C'_lean) := by
  sep_enter inp with hm hG hXnd hXlt hgW hxW hhpW hw7
  wr_set L := C_lean inp.m * (inp.G.n + 1) + C'_lean * (inp.G.m + inp.X.length * inp.X.length + 1)
  wr_set bud := rocPrepTreeBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
  wr_set s1Bud := rocPrepLeanUnpackBud C_lean C'_lean inp.m inp.X.length inp.G.n inp.G.m
  have hs1_le : s1Bud ≤ bud := by
    unfold bud rocPrepTreeBud s1Bud rocPrepLeanUnpackBud; dsimp only [L]; wr_omega
  have hfree1 : Assn.free hp_1 (bud + inp.r) = Assn.free hp_1 (s1Bud + (bud - s1Bud + inp.r)) :=
    congrArg (Assn.free hp_1) (by wr_omega)
  sep_apply hfree1
  sep_step from ⟨inp.G, inp.X, inp.m, gPtr, xPtr, hp_1, bud - s1Bud + inp.r⟩ -- stage1P
  · wr_set s23Bud := rocPrepStage23Bud inp.G.n inp.G.m inp.X.length u.D'.k (totalBagSize u.D')
    have hs23_le : s1Bud + s23Bud + 100 ≤ bud := by
      have hkL := u.hk_le
      have hbL := u.hbTot_le
      unfold bud rocPrepTreeBud s1Bud rocPrepLeanUnpackBud s23Bud rocPrepStage23Bud
        rocRootTreeCost setupSpace rocPrepCsrsBud
      dsimp only [L] at hkL hbL ⊢; wr_omega
    have hfree2 : Assn.free hp2 (bud - s1Bud + inp.r) =
        Assn.free hp2 (s23Bud + (bud - s1Bud - s23Bud + inp.r)) :=
      congrArg (Assn.free hp2) (by wr_omega)
    have hhdr_pack :
        Assn.list hp_1 [u.D'.k, u.root, totalBagSize u.D', u.boPtr, u.bvPtr] *
        Assn.list (hp_1 + 5) [u.tePtr, 0, 0, 0, 0, 0, 0] *
        Assn.list (hp_1 + 12) [inp.G.n, inp.G.m, xPtr, inp.X.length] =
        rocPrepInitHdr hp_1 u.D'.k u.root (totalBagSize u.D') u.boPtr u.bvPtr u.tePtr
          inp.G.n inp.G.m xPtr inp.X.length := rfl
    sep_apply hhdr_pack
    sep_apply hfree2
    sep_step from ⟨inp.G, inp.X, inp.m, u.D', u.root, u.hLean, u.hD_G, u.hBnd, u.hroot_lt,
      u.hrX, u.hte, gPtr, xPtr, hp_1, u.boPtr, u.bvPtr, u.tePtr, hp2,
      bud - s1Bud - s23Bud + inp.r⟩ -- stage23P
    · have hD_eq : out.D = u.D' := ‹_›
      have hbo_eq : out.boPtr = u.boPtr := ‹_›
      have hbv_eq : out.bvPtr = u.bvPtr := ‹_›
      have hhp2_post : hp2 ≤ out.postPtr := ‹_›
      have hoe_hp4 : out.oeVal + inp.G.m = hp4 := hhp4.symm
      have hmid_blk :
          Assn.block (u.bvPtr + totalBagSize u.D') (u.tePtr - (u.bvPtr + totalBagSize u.D')) *
          Assn.list u.tePtr (edgeCells u.D'.treeEdges) *
          Assn.block (u.tePtr + 2 * u.D'.treeEdges.length) (hp2 - (u.tePtr + 2 * u.D'.treeEdges.length)) *
          Assn.block hp2 (out.postPtr - hp2) ≤
          Assn.block (out.bvPtr + totalBagSize out.D) (out.postPtr - (out.bvPtr + totalBagSize out.D)) := by
        have hte_blk : Assn.list u.tePtr (edgeCells u.D'.treeEdges) ≤
            Assn.block u.tePtr ((u.tePtr + 2 * u.D'.treeEdges.length) - u.tePtr) :=
          list_le_block_sub (by rw [length_edgeCells]; wr_omega)
        have hbv_te := u.hbv_te
        rw [hD_eq, hbv_eq]
        calc _ ≤ Assn.block (u.bvPtr + totalBagSize u.D') (u.tePtr - (u.bvPtr + totalBagSize u.D')) *
              Assn.block u.tePtr ((u.tePtr + 2 * u.D'.treeEdges.length) - u.tePtr) *
              Assn.block (u.tePtr + 2 * u.D'.treeEdges.length) (hp2 - (u.tePtr + 2 * u.D'.treeEdges.length)) *
              Assn.block hp2 (out.postPtr - hp2) :=
            Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hte_blk) le_rfl) le_rfl
          _ = _ := by
            rw [block_merge (by wr_omega) (by wr_omega),
                block_merge (by wr_omega) (by wr_omega),
                block_merge (by wr_omega) (by wr_omega)]
      have hfree_drop : Assn.free hp4 (bud - s1Bud - s23Bud + inp.r) ≤ Assn.free hp4 inp.r * Assn.gc := by
        rw [Nat.add_comm (bud - s1Bud - s23Bud) inp.r, Assn.free_add']
        exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_free _ _)
      sep_apply hmid_blk
      sep_apply hfree_drop
      sep_step -- return hp4
      have htrail0 : Assn.block (out.oeVal + inp.G.m) (hp4 - (out.oeVal + inp.G.m)) = 1 := by
        rw [show hp4 - (out.oeVal + inp.G.m) = 0 by wr_omega, Assn.block_zero]
      have hcred : 0 ≤ (bud : ℤ) - (s1Bud : ℤ) - (s23Bud : ℤ) - 100 := by wr_omega
      simp only [Assn.iSup_mul]
      refine Assn.le_iSup_of gPtr (Assn.le_iSup_of xPtr (Assn.le_iSup_of hp_1 (Assn.le_iSup_of out ?_)))
      unfold rocPrepStage3Body rocPrepTreeAssn rocPrepTreeBlocks
      rw [pure_eq_one_of (⟨rfl, by have := u.hk_le; rw [hD_eq]; wr_omega,
        by have := u.hbTot_le; rw [hD_eq]; wr_omega,
        by rw [hbo_eq]; wr_omega, by wr_omega, by wr_omega⟩ :
          [inp.m, gPtr, xPtr, inp.X.length, hp_1] = [inp.m, gPtr, xPtr, inp.X.length, hp_1] ∧
          out.D.k ≤ L ∧ totalBagSize out.D ≤ L ∧
          hp_1 + 16 ≤ out.boPtr ∧ out.oeVal + inp.G.m ≤ hp4 ∧ hp4 ≤ hp_1 + bud), one_mul]
      rw [htrail0, mul_one, hbo_eq]
      refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) le_rfl).trans (le_of_eq ?_)
      simp only [List.prod_cons, List.prod_nil, mul_one]
      ac_rfl
    · have := u.hbv_te; have := u.hbo_bv; wr_omega
    · have := u.hbv_te; have := u.hbo_bv; wr_omega

/-- Deterministic `Module String` bundling the tree-decomposition preparation procedures
(to be linked alongside `leanMod`, `rocPrepMod`, `bagOwnersSub1Mod`, `adjMod`, `bfsMod`,
`countSortRecMod`, and `arrayMod`). -/
def rocPrepTreeTopMod (leanEntry : String) : Module String := ⟨[
  ("rocStore4", fun _ => rocStore4),
  ("rocStore5", fun _ => rocStore5),
  ("rocStore7", fun _ => rocStore7),
  ("rocInitHdr16", fun idx => rocInitHdr16
    (idx "rocStore5") (idx "rocStore7") (idx "rocStore4")),
  ("rocClqEdgeWords", fun _ => rocClqEdgeWords),
  ("rocPrepRunLean", fun idx => rocPrepRunLean
    (idx "rocClqEdgeWords") (idx "rocAddClique") (idx leanEntry)),
  ("rocPrepUnpackOnly", fun idx => rocPrepUnpackOnly (idx "rocUnpackDedupTD")),
  ("rocPrepRootHdr", fun idx => rocPrepRootHdr
    (idx "rocFindRootBag") (idx "rocInitHdr16")),
  ("rocPrepUnpackRoot", fun idx => rocPrepUnpackRoot
    (idx "rocPrepUnpackOnly") (idx "rocPrepRootHdr")),
  ("rocPrepStage1", fun idx => rocPrepStage1
    (idx "rocPrepRunLean") (idx "rocPrepUnpackRoot")),
  ("rocRootTree", fun idx => rocRootTree
    (idx "doubleEdges") (idx "adjBuild") (idx "bfs")
    (idx "fill") (idx "findParents") (idx "findHighest")),
  ("rocPrepPostCh", fun idx => rocPrepPostCh
    (idx "rocBuildPostorder") (idx "rocBuildChildren")),
  ("rocPrepSep", fun idx => rocPrepSep (idx "rocBuildSeps")),
  ("rocPrepOe", fun idx => rocPrepOe (idx "rocBuildOwnedEdges") (idx "rocStore7")),
  ("rocPrepSepOe", fun idx => rocPrepSepOe (idx "rocPrepSep") (idx "rocPrepOe")),
  ("rocPrepCsrs", fun idx => rocPrepCsrs
    (idx "rocPrepPostCh") (idx "rocPrepSepOe")),
  ("rocPrepStage2Hdr", fun idx => rocPrepStage2Hdr (idx "rocRootTree")),
  ("rocPrepStage3Wrap", fun idx => rocPrepStage3Wrap (idx "rocPrepCsrs")),
  ("rocPrepStage23", fun idx => rocPrepStage23
    (idx "rocPrepStage2Hdr") (idx "rocPrepStage3Wrap")),
  ("rocPrepTree", fun idx => rocPrepTree
    (idx "rocPrepStage1") (idx "rocPrepStage23"))
]⟩

theorem rocPrepTreeTopMod_noRand (leanEntry : String) : (rocPrepTreeTopMod leanEntry).NoRand := by
  unfold rocPrepTreeTopMod; wram_no_rand

end MinorDecomp
