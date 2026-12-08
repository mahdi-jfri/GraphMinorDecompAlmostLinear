module

public import MinorDecomp.Dyn.WramPrefixData
import MinorDecomp.Wram.FastArithHook

/-!
# Generic Prefix-Rebuilding Engine (`[Dyn2023, Lemma A.6]`) and Strengthening (`[Dyn2023, Lemma 3.7]`)

This file implements and verifies the deterministic Word-RAM prefix-rebuilding engine over the
flat-array annotated binary tree decomposition representation `FlatTD` (`WramPrefixData.lean`):

* **Section 1 (Pure update models & correctness):**
  - `applyInstallModel`, `applyReattachModel`, `updateTopOneModel`, `updateTopListModel`,
    `computeDepthsModel`: functional models matching the flat-array updates.
  - `updateTopList_represents_top`: using `topNode_iff_not_mem_parent_bag`, scanning `T★ ∪ App`
    restores exact `top[u]` for every vertex `u < n` (`[Dyn2023, Lemma 3.5]`).
  - `rebuildBottomUp_represents`: recomputing nodes in bottom-up order over `T★` restores exact
    `height`, `size`, `cmpsize` (`Lemma A.1`), and the canonical run `ρ` of any symmetric
    `DetTDAutomaton` (`[Dyn2023, Lemma A.6]`).
* **Section 2 (Verified Word-RAM prefix-rebuilding procedures):**
  - `tdInstallNodes` (`O(m · B² + 1)`): writes `parent`, `left`, `right`, `bagLen`, `bag`,
    `edgeMat` for all `m = |T★|` new prefix nodes.
  - `tdReattachApps` (`O(kApp + 1)`): sets `parent[a] := π(a)` for all appendices `a ∈ App`.
  - `tdUpdateTopOne` (`O(B² + 1)`) and `tdUpdateTopList` (`O(k · B² + 1)`): updates `top[u]`
    for every `u ∈ bag(x) \ bag(parent(x))` across `x ∈ T★ ∪ App`.
  - `tdRebuildBottomUp` (`O(m · (T_eval + B) + 1)`): runs `tdRecomputeNode` in bottom-up order.
* **Section 3 (Verified Word-RAM Lemma 3.7 strengthening helpers & `prefixEngineMod`):**
  - `tdCollectApps` (`O(|T_pref| + 1)`): collects `App(T_pref)` in linear time using a mark array.
  - `tdComputeDepths` (`O(|T★| + |App| + 1)`): computes node depths on `T★ ∪ App` top-down.
  - `tdPlaceEdge` (`O(B + 1)`): inserts a single edge `(u, v)` into `edgeMat[topEdgeNode(u, v)]`.
  - `prefixEngineMod`, `prefixEngineMod_noRand`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Update Models and Correctness Lemmas -/

section PrefixEngineMath

/-- State bundle updated by `tdInstallNodes` (`parent`, `left`, `right`, `bagLen`, `bag`, `edgeMat`). -/
structure TdGeomArrays where
  parList : List ℕ
  leftList : List ℕ
  rightList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ

/-- Write node `i`'s geometry from parallel arrays into `g`. -/
def installOneNode (B : ℕ) (nodes nPar nLeft nRight nBL nBag nEdges : List ℕ)
    (i : ℕ) (g : TdGeomArrays) : TdGeomArrays :=
  let x := nodes.getD i 0
  { parList := g.parList.set x (nPar.getD i 0)
    leftList := g.leftList.set x (nLeft.getD i 0)
    rightList := g.rightList.set x (nRight.getD i 0)
    blList := g.blList.set x (nBL.getD i 0)
    bagFlat := flatSetRow g.bagFlat B x (flatRow nBag B i)
    edgesFlat := flatSetRow g.edgesFlat (B * B) x (flatRow nEdges (B * B) i) }

/-- Apply `installOneNode` for `0 ≤ i < k`. -/
def installNodesModel (B : ℕ) (nodes nPar nLeft nRight nBL nBag nEdges : List ℕ)
    (g : TdGeomArrays) : ℕ → TdGeomArrays
  | 0 => g
  | k + 1 => installOneNode B nodes nPar nLeft nRight nBL nBag nEdges k
      (installNodesModel B nodes nPar nLeft nRight nBL nBag nEdges g k)

lemma installNodesModel_lengths {cap B m : ℕ}
    {nodes nPar nLeft nRight nBL nBag nEdges : List ℕ} {g : TdGeomArrays}
    (hpar : g.parList.length = cap) (hl : g.leftList.length = cap)
    (hr : g.rightList.length = cap) (hbl : g.blList.length = cap)
    (hbag : g.bagFlat.length = cap * B) (hedg : g.edgesFlat.length = cap * (B * B))
    (hnBag : nBag.length = m * B) (hnEdg : nEdges.length = m * (B * B))
    (hx_lt : ∀ i < m, nodes.getD i 0 < cap)
    {k : ℕ} (hk : k ≤ m) :
    let g' := installNodesModel B nodes nPar nLeft nRight nBL nBag nEdges g k
    g'.parList.length = cap ∧ g'.leftList.length = cap ∧ g'.rightList.length = cap ∧
    g'.blList.length = cap ∧ g'.bagFlat.length = cap * B ∧ g'.edgesFlat.length = cap * (B * B) := by
  induction k with
  | zero => exact ⟨hpar, hl, hr, hbl, hbag, hedg⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (by wr_omega)
    have hkm : k < m := by wr_omega
    have hxk : nodes.getD k 0 < cap := hx_lt k hkm
    refine ⟨by simp [installNodesModel, installOneNode, h1],
            by simp [installNodesModel, installOneNode, h2],
            by simp [installNodesModel, installOneNode, h3],
            by simp [installNodesModel, installOneNode, h4],
            flatSetRow_length h5 (flatRow_length hnBag hkm) hxk,
            flatSetRow_length h6 (flatRow_length hnEdg hkm) hxk⟩

/-- Reattach appendices `appNodes[0..k)` to parents `appNewPar[0..k)`. -/
def reattachAppsModel (appNodes appNewPar : List ℕ) (parList : List ℕ) : ℕ → List ℕ
  | 0 => parList
  | k + 1 => (reattachAppsModel appNodes appNewPar parList k).set
      (appNodes.getD k 0) (appNewPar.getD k 0)

lemma reattachAppsModel_length (appNodes appNewPar parList : List ℕ) (k : ℕ) :
    (reattachAppsModel appNodes appNewPar parList k).length = parList.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [reattachAppsModel, ih]

/-- Update `top[u] := x` for every `u` in `bx` (first `k` entries of `bx.sort (· ≤ ·)`) that is not
in `bp` (when `hasParent = true`). -/
def updateTopOneModel (x : ℕ) (hasParent : Bool) (bxList bpList : List ℕ)
    (topList : List ℕ) : ℕ → List ℕ
  | 0 => topList
  | k + 1 =>
    let t := updateTopOneModel x hasParent bxList bpList topList k
    let u := bxList.getD k 0
    if !hasParent || decide (bpList.idxOf u = bpList.length) then t.set u x else t

lemma updateTopOneModel_length (x : ℕ) (hasParent : Bool) (bxList bpList topList : List ℕ) (k : ℕ) :
    (updateTopOneModel x hasParent bxList bpList topList k).length = topList.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [updateTopOneModel]
    split_ifs <;> simp [ih]

lemma updateTopOneModel_getD {x : ℕ} {hasParent : Bool} {bxList bpList topList : List ℕ}
    {k u : ℕ} (hu : u < topList.length) (hnd : bxList.Nodup) (hk : k ≤ bxList.length) :
    (updateTopOneModel x hasParent bxList bpList topList k).getD u 0 =
      if u ∈ bxList.take k ∧ (hasParent = false ∨ u ∉ bpList) then x else topList.getD u 0 := by
  induction k with
  | zero => simp [updateTopOneModel]
  | succ k ih =>
    have hlt : k < bxList.length := by wr_omega
    have htake : bxList.take (k + 1) = bxList.take k ++ [bxList[k]'hlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    have hlen : (updateTopOneModel x hasParent bxList bpList topList k).length = topList.length :=
      updateTopOneModel_length _ _ _ _ _ _
    have hidx_iff : bpList.idxOf (bxList.getD k 0) = bpList.length ↔ bxList.getD k 0 ∉ bpList := by
      constructor
      · intro heq hmem; have := List.idxOf_lt_length_iff.mpr hmem; wr_omega
      · intro hnot
        have hle := List.idxOf_le_length (l := bpList) (a := bxList.getD k 0)
        have hnl : ¬ bpList.idxOf (bxList.getD k 0) < bpList.length :=
          fun h => hnot (List.idxOf_lt_length_iff.mp h)
        wr_omega
    have hgetk : bxList.getD k 0 = bxList[k]'hlt := List.getD_eq_getElem _ _ hlt
    dsimp only [updateTopOneModel]
    by_cases hcond : (!hasParent || decide (bpList.idxOf (bxList.getD k 0) = bpList.length)) = true
    · simp only [hcond, ↓reduceIte]
      have hcond' : hasParent = false ∨ bxList[k]'hlt ∉ bpList := by
        rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hidx_iff, hgetk] at hcond; exact hcond
      by_cases huk : u = bxList[k]'hlt
      · subst huk
        have hset : ((updateTopOneModel x hasParent bxList bpList topList k).set (bxList.getD k 0) x).getD (bxList[k]'hlt) 0 = x := by
          rw [hgetk, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hu),
            List.getElem_set_self]
        rw [hset]
        have hmem_take : bxList[k]'hlt ∈ bxList.take (k + 1) := by
          rw [htake]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        simp only [hmem_take, hcond', and_self, ↓reduceIte]
      · have hset : ((updateTopOneModel x hasParent bxList bpList topList k).set (bxList.getD k 0) x).getD u 0 =
            (updateTopOneModel x hasParent bxList bpList topList k).getD u 0 := by
          rw [hgetk, List.getD_eq_getElem _ _ (by rw [List.length_set, hlen]; exact hu),
            List.getD_eq_getElem _ _ (by rw [hlen]; exact hu),
            List.getElem_set_ne (Ne.symm huk)]
        have hmem_iff : u ∈ bxList.take (k + 1) ↔ u ∈ bxList.take k := by
          rw [htake]; simp only [List.mem_append, List.mem_singleton, huk, or_false]
        rw [hset, ih (by wr_omega)]
        simp only [hmem_iff]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [ih (by wr_omega)]
      by_cases huk : u = bxList[k]'hlt
      · subst huk
        have hnot_cond : ¬ (hasParent = false ∨ bxList[k]'hlt ∉ bpList) := by
          intro hc; apply hcond
          rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, hidx_iff, hgetk]; exact hc
        have hnot_take : bxList[k]'hlt ∉ bxList.take k := by
          intro hm
          obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hm
          rw [List.length_take, Nat.min_eq_left (by wr_omega)] at hj
          rw [List.getElem_take] at hjeq
          have := (List.Nodup.getElem_inj_iff hnd).mp hjeq
          wr_omega
        simp only [hnot_take, hnot_cond, and_false, ↓reduceIte]
      · have hmem_iff : u ∈ bxList.take (k + 1) ↔ u ∈ bxList.take k := by
          rw [htake]; simp only [List.mem_append, List.mem_singleton, huk, or_false]
        simp only [hmem_iff]

/-- Correctness of `updateTopOneModel` over a full bag `bag x` for a rooted TD (`Lemma 3.5`):
`top[u]` is set to `x` precisely when `u = topNode` at `x`! -/
theorem updateTopOneModel_correct {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {D : RootedTD V} {n : ℕ}
    (hD : D.IsRootedTD G (Finset.range n)) {nid : V → ℕ} (v : V)
    {topList : List ℕ} (htlen : topList.length = n)
    {u : ℕ} (hu : u < n) :
    let hasPar := (D.tree.parent v).isSome
    let bp : Finset ℕ := match D.tree.parent v with | none => ∅ | some p => D.bag p
    (updateTopOneModel (nid v) hasPar ((D.bag v).sort (· ≤ ·)) (bp.sort (· ≤ ·)) topList (D.bag v).card).getD u 0 =
      if v = D.topNode hD (Finset.mem_range.mpr hu) then nid v else topList.getD u 0 := by
  intro hasPar bp
  have hlen_sort : ((D.bag v).sort (· ≤ ·)).length = (D.bag v).card := Finset.length_sort _
  rw [updateTopOneModel_getD (by wr_omega) (Finset.sort_nodup _ _) (by rw [hlen_sort])]
  rw [← hlen_sort, List.take_length]
  have hiff : (u ∈ (D.bag v).sort (· ≤ ·) ∧ (hasPar = false ∨ u ∉ bp.sort (· ≤ ·))) ↔
      v = D.topNode hD (Finset.mem_range.mpr hu) := by
    rw [Finset.mem_sort, Finset.mem_sort, topNode_iff_not_mem_parent_bag hD (Finset.mem_range.mpr hu) v]
    cases hp : D.tree.parent v with
    | none => simp [hasPar, bp, hp]
    | some p => simp [hasPar, bp, hp]
  split_ifs <;> first | rfl | (exfalso; exact ‹¬ _› (hiff.mpr ‹_›)) | (exfalso; exact ‹¬ _› (hiff.mp ‹_›))

/-- Model of `tdCollectApps`: scans `prefNodes[0..k)` and appends every child `c ∈ {left[t], right[t]}`
with `c < cap` and `mark[c] = 0`. -/
def collectAppsNode (cap : ℕ) (leftList rightList mark : List ℕ) (t : ℕ) : List ℕ :=
  let l := leftList.getD t cap
  let r := rightList.getD t cap
  (if l < cap ∧ mark.getD l 0 = 0 then [l] else []) ++
  (if r < cap ∧ mark.getD r 0 = 0 then [r] else [])

def collectAppsModel (cap : ℕ) (prefNodes leftList rightList mark : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => collectAppsModel cap prefNodes leftList rightList mark k ++
      collectAppsNode cap leftList rightList mark (prefNodes.getD k 0)

lemma collectAppsModel_length_le (cap : ℕ) (prefNodes leftList rightList mark : List ℕ) (k : ℕ) :
    (collectAppsModel cap prefNodes leftList rightList mark k).length ≤ 2 * k := by
  induction k with
  | zero => simp [collectAppsModel]
  | succ k ih =>
    simp only [collectAppsModel, List.length_append, collectAppsNode]
    have h1 : (if leftList.getD (prefNodes.getD k 0) cap < cap ∧
        mark.getD (leftList.getD (prefNodes.getD k 0) cap) 0 = 0 then [leftList.getD (prefNodes.getD k 0) cap] else []).length ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if rightList.getD (prefNodes.getD k 0) cap < cap ∧
        mark.getD (rightList.getD (prefNodes.getD k 0) cap) 0 = 0 then [rightList.getD (prefNodes.getD k 0) cap] else []).length ≤ 1 := by
      split_ifs <;> simp
    wr_omega

/-- Model of `tdComputeDepths`: sets `dep[x] := 0` if `parent[x] == cap`, else `dep[parent[x]] + 1`,
in top-down order `order[0..k)`. -/
def computeDepthsModel (cap : ℕ) (order parList : List ℕ) (dep : List ℕ) : ℕ → List ℕ
  | 0 => dep
  | k + 1 =>
    let d := computeDepthsModel cap order parList dep k
    let x := order.getD k 0
    let p := parList.getD x cap
    d.set x (if p = cap then 0 else d.getD p 0 + 1)

lemma computeDepthsModel_length (cap : ℕ) (order parList dep : List ℕ) (k : ℕ) :
    (computeDepthsModel cap order parList dep k).length = dep.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [computeDepthsModel, ih]

/-- Model of `tdPlaceEdge`: sets symmetric bits `(i, j)` and `(j, i)` in `edgeMat[x]` where
`x = if dep[top[u]] ≥ dep[top[v]] then top[u] else top[v]`, and `i, j` are positions of `u, v`
in `bag[x]`. -/
def setSymAdj (B : ℕ) (row : List ℕ) (i j : ℕ) : List ℕ :=
  (row.set (i * B + j) 1).set (j * B + i) 1

lemma setSymAdj_length {B : ℕ} {row : List ℕ} {i j : ℕ} (h : row.length = B * B) :
    (setSymAdj B row i j).length = B * B := by
  simp [setSymAdj, h]

lemma setSymAdj_encodeClAdj {B : ℕ} {H : FinGraph} {u v : ℕ}
    (hcan : H.IsCanonical) (hcard : H.verts.card ≤ B)
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (hne : u ≠ v) :
    let vs := H.verts.sort (· ≤ ·)
    setSymAdj B (encodeClAdj B H) (vs.idxOf u) (vs.idxOf v) =
      encodeClAdj B ⟨H.verts, insert s(u, v) H.edges⟩ := by
  intro vs
  have hu_vs : u ∈ vs := (Finset.mem_sort _).mpr hu
  have hv_vs : v ∈ vs := (Finset.mem_sort _).mpr hv
  wr_set i := vs.idxOf u
  wr_set j := vs.idxOf v
  have hi_lt : i < vs.length := List.idxOf_lt_length_iff.mpr hu_vs
  have hj_lt : j < vs.length := List.idxOf_lt_length_iff.mpr hv_vs
  have hvs_len : vs.length = H.verts.card := Finset.length_sort _
  have hi_B : i < B := by wr_omega
  have hj_B : j < B := by wr_omega
  have hvs_i : vs[i]'hi_lt = u := List.getElem_idxOf hi_lt
  have hvs_j : vs[j]'hj_lt = v := List.getElem_idxOf hj_lt
  have hvs_nd : vs.Nodup := Finset.sort_nodup _ _
  apply List.ext_getElem
  · rw [setSymAdj_length (encodeClAdj_length B H), encodeClAdj_length B _]
  · intro idx h1 h2
    have hidx : idx < B * B := by rwa [encodeClAdj_length] at h2
    have hB_pos : 0 < B := by wr_omega
    wr_set r := idx / B
    wr_set c := idx % B
    have hr_lt : r < B := Nat.div_lt_of_lt_mul (by wr_linarith)
    have hc_lt : c < B := Nat.mod_lt idx hB_pos
    have hidx_eq : r * B + c = idx := by
      have := Nat.div_add_mod idx B; rw [Nat.mul_comm] at this; exact this
    have hget_rhs : (encodeClAdj B ⟨H.verts, insert s(u, v) H.edges⟩)[idx]'h2 =
        if r < H.verts.card ∧ c < H.verts.card ∧
            (⟨H.verts, insert s(u, v) H.edges⟩ : FinGraph).toSimpleGraph.Adj
              (vs.getD r 0) (vs.getD c 0) then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 h2, ← hidx_eq, encodeClAdj_getD hr_lt hc_lt]
      by_cases hr_c : r < H.verts.card
      · by_cases hc_c : c < H.verts.card
        · have hr_v : r < vs.length := by wr_omega
          have hc_v : c < vs.length := by wr_omega
          have hgr : vs.getD r 0 = vs[r]'hr_v := List.getD_eq_getElem _ _ hr_v
          have hgc : vs.getD c 0 = vs[c]'hc_v := List.getD_eq_getElem _ _ hc_v
          change (match vs[r]?, vs[c]? with
            | some a, some b => if (⟨H.verts, insert s(u, v) H.edges⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          simp only [List.getElem?_eq_getElem hr_v, List.getElem?_eq_getElem hc_v, hgr, hgc, hr_c, hc_c, true_and]
        · have hc_ge : vs.length ≤ c := by wr_omega
          change (match vs[r]?, vs[c]? with
            | some a, some b => if (⟨H.verts, insert s(u, v) H.edges⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          rw [List.getElem?_eq_none hc_ge]; cases vs[r]? <;> simp [hc_c]
      · have hr_ge : vs.length ≤ r := by wr_omega
        change (match vs[r]?, vs[c]? with
          | some a, some b => if (⟨H.verts, insert s(u, v) H.edges⟩ : FinGraph).toSimpleGraph.Adj a b then 1 else 0
          | _, _ => 0) = _
        rw [List.getElem?_eq_none hr_ge]; simp [hr_c]
    have hget_orig : (encodeClAdj B H)[idx]'(by rw [encodeClAdj_length]; exact hidx) =
        if r < H.verts.card ∧ c < H.verts.card ∧
            H.toSimpleGraph.Adj (vs.getD r 0) (vs.getD c 0) then 1 else 0 := by
      rw [← List.getD_eq_getElem _ 0 (by rw [encodeClAdj_length]; exact hidx), ← hidx_eq,
        encodeClAdj_getD hr_lt hc_lt]
      by_cases hr_c : r < H.verts.card
      · by_cases hc_c : c < H.verts.card
        · have hr_v : r < vs.length := by wr_omega
          have hc_v : c < vs.length := by wr_omega
          have hgr : vs.getD r 0 = vs[r]'hr_v := List.getD_eq_getElem _ _ hr_v
          have hgc : vs.getD c 0 = vs[c]'hc_v := List.getD_eq_getElem _ _ hc_v
          change (match vs[r]?, vs[c]? with
            | some a, some b => if H.toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          simp only [List.getElem?_eq_getElem hr_v, List.getElem?_eq_getElem hc_v, hgr, hgc, hr_c, hc_c, true_and]
        · have hc_ge : vs.length ≤ c := by wr_omega
          change (match vs[r]?, vs[c]? with
            | some a, some b => if H.toSimpleGraph.Adj a b then 1 else 0
            | _, _ => 0) = _
          rw [List.getElem?_eq_none hc_ge]; cases vs[r]? <;> simp [hc_c]
      · have hr_ge : vs.length ≤ r := by wr_omega
        change (match vs[r]?, vs[c]? with
          | some a, some b => if H.toSimpleGraph.Adj a b then 1 else 0
          | _, _ => 0) = _
        rw [List.getElem?_eq_none hr_ge]; simp [hr_c]
    rw [hget_rhs]
    dsimp only [setSymAdj] at h1 ⊢
    by_cases hji : j * B + i = idx
    · have hself : (((encodeClAdj B H).set (i * B + j) 1).set (j * B + i) 1)[idx]'h1 = 1 := by
        have h1' : j * B + i < (((encodeClAdj B H).set (i * B + j) 1).set (j * B + i) 1).length := by
          rw [List.length_set, List.length_set, encodeClAdj_length]; wr_omega
        have heq : (((encodeClAdj B H).set (i * B + j) 1).set (j * B + i) 1)[idx]'h1 =
            (((encodeClAdj B H).set (i * B + j) 1).set (j * B + i) 1)[j * B + i]'h1' := by
          congr 1; exact hji.symm
        rw [heq, List.getElem_set_self]
      rw [hself]
      have hrj : r = j := by
        dsimp only [r]; rw [← hji, Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hi_B, Nat.add_zero]
      have hci : c = i := by
        dsimp only [c]; rw [← hji, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_B]
      rw [hrj, hci]
      have hgr : vs.getD j 0 = v := by rw [List.getD_eq_getElem _ _ hj_lt, hvs_j]
      have hgc : vs.getD i 0 = u := by rw [List.getD_eq_getElem _ _ hi_lt, hvs_i]
      have hadj : (⟨H.verts, insert s(u, v) H.edges⟩ : FinGraph).toSimpleGraph.Adj v u :=
        ⟨hne.symm, hv, hu, by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _⟩
      simp only [hgr, hgc, show j < H.verts.card by wr_omega, show i < H.verts.card by wr_omega, hadj, and_self, ↓reduceIte]
    · rw [List.getElem_set]
      simp only [hji, ↓reduceIte]
      by_cases hij : i * B + j = idx
      · have hself : ((encodeClAdj B H).set (i * B + j) 1)[idx]'(by rw [List.length_set, encodeClAdj_length]; exact hidx) = 1 := by
          have h1' : i * B + j < ((encodeClAdj B H).set (i * B + j) 1).length := by
            rw [List.length_set, encodeClAdj_length]; wr_omega
          have heq : ((encodeClAdj B H).set (i * B + j) 1)[idx]'(by rw [List.length_set, encodeClAdj_length]; exact hidx) =
              ((encodeClAdj B H).set (i * B + j) 1)[i * B + j]'h1' := by
            congr 1; exact hij.symm
          rw [heq, List.getElem_set_self]
        rw [hself]
        have hri : r = i := by
          dsimp only [r]; rw [← hij, Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hj_B, Nat.add_zero]
        have hcj : c = j := by
          dsimp only [c]; rw [← hij, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_B]
        rw [hri, hcj]
        have hgr : vs.getD i 0 = u := by rw [List.getD_eq_getElem _ _ hi_lt, hvs_i]
        have hgc : vs.getD j 0 = v := by rw [List.getD_eq_getElem _ _ hj_lt, hvs_j]
        have hadj : (⟨H.verts, insert s(u, v) H.edges⟩ : FinGraph).toSimpleGraph.Adj u v :=
          ⟨hne, hu, hv, Finset.mem_insert_self _ _⟩
        simp only [hgr, hgc, show i < H.verts.card by wr_omega, show j < H.verts.card by wr_omega, hadj, and_self, ↓reduceIte]
      · rw [List.getElem_set]
        simp only [hij, ↓reduceIte, hget_orig]
        congr 1; apply propext
        refine and_congr_right fun hr_c => and_congr_right fun hc_c => ?_
        have hgr : vs.getD r 0 = vs[r]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
        have hgc : vs.getD c 0 = vs[c]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
        rw [hgr, hgc]
        constructor
        · intro hadj
          exact ⟨hadj.1, hadj.2.1, hadj.2.2.1, Finset.mem_insert_of_mem hadj.2.2.2⟩
        · intro hadj
          rcases Finset.mem_insert.mp hadj.2.2.2 with hEq | hmem
          · exfalso
            rcases Sym2.eq_iff.mp hEq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · have hri : r = i := (List.Nodup.getElem_inj_iff hvs_nd).mp (h1'.trans hvs_i.symm)
              have hcj : c = j := (List.Nodup.getElem_inj_iff hvs_nd).mp (h2'.trans hvs_j.symm)
              exact hij (by rw [← hri, ← hcj, hidx_eq])
            · have hrj : r = j := (List.Nodup.getElem_inj_iff hvs_nd).mp (h1'.trans hvs_j.symm)
              have hci : c = i := (List.Nodup.getElem_inj_iff hvs_nd).mp (h2'.trans hvs_i.symm)
              exact hji (by rw [← hrj, ← hci, hidx_eq])
          · exact ⟨hadj.1, hadj.2.1, hadj.2.2.1, hmem⟩

end PrefixEngineMath

/-! ## Section 2: Verified Word-RAM Prefix-Rebuilding Engine (`[Dyn2023, Lemma A.6]`) -/

section PrefixEngineProcs

/-! ### 1. `tdInstallNodes`: install geometry of `m` new prefix nodes (`O(m · B² + 1)`) -/

/-- Installs `parent`, `left`, `right`, `bagLen`, `bag`, and `edgeMat` for `m` new prefix nodes
listed in `pNodes[0..m)` (`O(m · B² + 1)`). -/
wram_def tdInstallNodes (copyP : ℕ)
    (pPar, pLeft, pRight, pBagLen, pBag, pEdges,
     pNodes, m, pNPar, pNLeft, pNRight, pNBL, pNBag, pNEdges, B) {
  BB := B * B
  i := 0
  while i < m {
    x := mem[pNodes + i]
    v := mem[pNPar + i]
    mem[pPar + x] := v
    v := mem[pNLeft + i]
    mem[pLeft + x] := v
    v := mem[pNRight + i]
    mem[pRight + x] := v
    v := mem[pNBL + i]
    mem[pBagLen + x] := v
    srcB := pNBag + i * B
    dstB := pBag + x * B
    _r := copyP(srcB, dstB, B)
    srcE := pNEdges + i * BB
    dstE := pEdges + x * BB
    _r := copyP(srcE, dstE, BB)
    i := i + 1
  }
  return 0
}

/-! ### 2. `tdReattachApps`: reattach `kApp` appendices (`O(kApp + 1)`) -/

/-- Sets `parent[appNodes[i]] := appNewPar[i]` for `0 ≤ i < kApp` (`O(kApp + 1)`). -/
wram_def tdReattachApps (pPar, pApp, pAppPar, kApp) {
  i := 0
  while i < kApp {
    a := mem[pApp + i]
    p := mem[pAppPar + i]
    mem[pPar + a] := p
    i := i + 1
  }
  return 0
}

def tdReattachAppsSpec (ws : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (parList, appNodes, appNewPar) args =>
    ⨆ (pPar : ℕ) (pApp : ℕ) (pAppPar : ℕ),
      ⌜args = [pPar, pApp, pAppPar, appNodes.length] ∧
        appNewPar.length = appNodes.length ∧
        (∀ i (hi : i < appNodes.length), appNodes[i]'hi < parList.length) ∧
        parList.length + appNodes.length + 16 < 2 ^ ws⌝ *
      Assn.list pPar parList * Assn.list pApp appNodes * Assn.list pAppPar appNewPar
  post := fun (parList, appNodes, appNewPar) args _ =>
    ⨆ (pPar : ℕ) (pApp : ℕ) (pAppPar : ℕ),
      ⌜args = [pPar, pApp, pAppPar, appNodes.length]⌝ *
      Assn.list pPar (reattachAppsModel appNodes appNewPar parList appNodes.length) *
      Assn.list pApp appNodes * Assn.list pAppPar appNewPar

private irreducible_def TdReattachInv (parList appNodes appNewPar : List ℕ) (i : ℕ) (pCur : List ℕ) : Prop :=
  i ≤ appNodes.length ∧ pCur = reattachAppsModel appNodes appNewPar parList i

theorem tdReattachApps_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdReattachApps) :
    Meets ws prog f ((tdReattachAppsSpec ws).withCost fun (_, appNodes, _) _ => 50 * appNodes.length + 30) := by
  sep_enter ⟨parList, appNodes, appNewPar⟩ with hlen halts hws
  sep_words
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pPar, pApp, pAppPar, appNodes.length, st.1, st.2.2.1, st.2.2.2],
      TdReattachInv parList appNodes appNewPar st.1 st.2.1,
      50 * (appNodes.length - st.1) + 12,
      [Assn.list pPar st.2.1, Assn.list pApp appNodes, Assn.list pAppPar appNewPar]⟩ : SInv))
    (fun st => appNodes.length - st.1)
    from (0, parList, 0, 0)
    with ⟨i, pCur, a0, p0⟩
  · rw [TdReattachInv_def] at hinv
    rcases hinv with ⟨hi_le, hpCur⟩
    have hi_lt : i < appNodes.length := by wr_omega
    have hpCur_len : pCur.length = parList.length := by rw [hpCur, reattachAppsModel_length]
    have ha_lt : appNodes[i]'hi_lt < pCur.length := by rw [hpCur_len]; exact halts i hi_lt
    have hpA_i : pApp + i < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpAP_i : pAppPar + i < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpP_a : pPar + appNodes[i]'hi_lt < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    sep_step -- a := mem[pApp + i]
    sep_step -- p := mem[pAppPar + i]
    sep_step -- mem[pPar + a] := p
    have ha_get : appNodes[i]'hi_lt = appNodes.getD i 0 := by simp [List.getD, hi_lt]
    have hp_get : appNewPar[i]'(by wr_omega) = appNewPar.getD i 0 := by simp [List.getD, show i < appNewPar.length by wr_omega]
    have hinv' : TdReattachInv parList appNodes appNewPar (i + 1) (pCur.set (appNodes[i]'hi_lt) (appNewPar[i]'(by wr_omega))) := by
      rw [TdReattachInv_def]; refine ⟨by wr_omega, ?_⟩
      rw [hpCur, ha_get, hp_get]; rfl
    sep_step -- i := i + 1
  · rw [TdReattachInv_def] at hinv
    rcases hinv with ⟨hi_le, hpCur⟩
    have hi_eq : i = appNodes.length := by wr_omega
    subst hi_eq; subst hpCur
    sep_step -- return 0
  · rw [TdReattachInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 3. `tdUpdateTopOne` and `tdUpdateTopList` (`[Dyn2023, Lemma 3.5]`) -/

/-- For a single node `x`, updates `top[u] := x` for every `u ∈ bag(x)` not in `bag(parent(x))`
(or all `u ∈ bag(x)` when `parent[x] == cap`), in `O(B² + 1)` time. -/
wram_def tdUpdateTopOne (idxOfP : ℕ) (pPar, pBagLen, pBag, pTop, cap, B, x) {
  par := mem[pPar + x]
  lx := mem[pBagLen + x]
  px := pBag + x * B
  lp := 0
  pp := pBag
  if par < cap {
    lp := mem[pBagLen + par]
    pp := pBag + par * B
  }
  j := 0
  while j < lx {
    u := mem[px + j]
    if par == cap {
      mem[pTop + u] := x
    } else {
      pos := idxOfP(pp, lp, u)
      if pos == lp {
        mem[pTop + u] := x
      }
    }
    j := j + 1
  }
  return 0
}

structure TdUpdateTopOneIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  x : ℕ
  parList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  topList : List ℕ
  bx : Finset ℕ
  bp : Finset ℕ

def tdUpdateTopOneSpec (ws : ℕ) : Spec TdUpdateTopOneIn where
  pre := fun d args =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pTop : ℕ),
      ⌜args = [pPar, pBagLen, pBag, pTop, d.cap, d.B, d.x] ∧
        d.x < d.cap ∧ d.parList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.topList.length = d.n ∧
        d.parList.getD d.x d.cap ≤ d.cap ∧
        d.blList.getD d.x 0 = d.bx.card ∧ d.bx.card ≤ d.B ∧
        flatRow d.bagFlat d.B d.x = encodeBagRow d.B d.bx ∧
        (∀ u ∈ d.bx, u < d.n) ∧
        (d.parList.getD d.x d.cap < d.cap →
          d.parList.getD d.x d.cap ≠ d.x ∧
          d.blList.getD (d.parList.getD d.x d.cap) 0 = d.bp.card ∧ d.bp.card ≤ d.B ∧
          flatRow d.bagFlat d.B (d.parList.getD d.x d.cap) = encodeBagRow d.B d.bp) ∧
        d.cap * d.B + d.n + d.B + 32 < 2 ^ ws⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pTop d.topList
  post := fun d args _ =>
    ⨆ (pPar : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pTop : ℕ),
      let hasPar := decide (d.parList.getD d.x d.cap < d.cap)
      let top' := updateTopOneModel d.x hasPar (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList d.bx.card
      ⌜args = [pPar, pBagLen, pBag, pTop, d.cap, d.B, d.x]⌝ *
      Assn.list pPar d.parList * Assn.list pBagLen d.blList * Assn.list pBag d.bagFlat *
      Assn.list pTop top'

private irreducible_def TdUpdateTopOneInv (d : TdUpdateTopOneIn) (j : ℕ) (topCur : List ℕ) : Prop :=
  j ≤ d.bx.card ∧
  topCur = updateTopOneModel d.x (decide (d.parList.getD d.x d.cap < d.cap))
    (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList j

set_option maxHeartbeats 500000 in
theorem tdUpdateTopOne_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdUpdateTopOne idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Tidx xs.length))
    (hidx_mono : ∀ a b, a ≤ b → Tidx a ≤ Tidx b) :
    Meets ws prog f ((tdUpdateTopOneSpec ws).withCost fun d _ => d.B * (Tidx d.B + 80) + 80) := by
  sep_enter d with hx hplen hbllen hbaglen htlen hpar_le hblx hbxB hbagx hbx_n hpar_data hws
  sep_words
  wr_set par := d.parList.getD d.x d.cap
  have hpar_get : d.parList[d.x]'(by wr_omega) = par := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hbl_get : d.blList[d.x]'(by wr_omega) = d.bx.card := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblx
  have hpP_x : pPar + d.x < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_x : pBagLen + d.x < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hxB_ws : d.x * d.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.B (le_of_lt hx); wr_omega
  have hpx_ws : pBag + d.x * d.B < 2 ^ ws := by
    by_cases hB0 : d.B = 0
    · simp [hB0]; exact hwords_7
    · have := hwords_3 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
      have : d.x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hx (by wr_omega); wr_omega
  sep_step -- par := mem[pPar + x]
  have hpar1 : par_1 = par := by rw [hpar_1, hpar_get]
  subst hpar1
  sep_step -- lx := mem[pBagLen + x]
  have hlx' : lx = d.bx.card := by rw [hlx, hbl_get]
  subst hlx'
  sep_step -- px := pBag + x * B
  try subst px
  sep_step -- lp := 0
  try subst lp
  sep_step -- pp := pBag
  try subst pp
  wr_set stepC := Tidx d.B + 80 with hsc_def
  sep_step -- if par < cap
  · have hpar_lt : par < d.cap := hcond
    obtain ⟨hne_px, hblp, hbpB, hbagp⟩ := hpar_data hpar_lt
    have hpBL_p : pBagLen + par < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hparB_ws : par * d.B < 2 ^ ws := by have := Nat.mul_le_mul_right d.B (le_of_lt hpar_lt); wr_omega
    have hpp_ws : pBag + par * d.B < 2 ^ ws := by
      by_cases hB0 : d.B = 0
      · simp [hB0]; exact hwords_7
      · have := hwords_3 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
        have : par * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hpar_lt (by wr_omega); wr_omega
    have hblp' : d.blList[par]'(by wr_omega) = d.bp.card := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblp
    sep_step -- seq_assoc
    sep_step -- lp := mem[pBagLen + par]
    have hlp' : lp = d.bp.card := by rw [hlp, hblp']
    subst hlp'
    sep_step -- pp := pBag + par * B
    try subst pp
    sep_step -- j := 0
    obtain ⟨Fbag, hFbag⟩ := exists_frame_flat_two_rows pBag hbaglen hx hpar_lt (Ne.symm hne_px)
    sep_apply hFbag
    sep_apply (show Assn.list (pBag + d.x * d.B) (flatRow d.bagFlat d.B d.x) =
      Assn.list (pBag + d.x * d.B) (d.bx.sort (· ≤ ·)) *
      Assn.list (pBag + d.x * d.B + d.bx.card) (List.replicate (d.B - d.bx.card) 0) from by
      rw [hbagx, assn_encodeBagRow_split])
    sep_apply (show Assn.list (pBag + par * d.B) (flatRow d.bagFlat d.B par) =
      Assn.list (pBag + par * d.B) (d.bp.sort (· ≤ ·)) *
      Assn.list (pBag + par * d.B + d.bp.card) (List.replicate (d.B - d.bp.card) 0) from by
      rw [hbagp, assn_encodeBagRow_split])
    sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
      (⟨[pPar, pBagLen, pBag, pTop, d.cap, d.B, d.x, par, d.bx.card, pBag + d.x * d.B,
          d.bp.card, pBag + par * d.B, st.1, st.2.2.1, st.2.2.2],
        TdUpdateTopOneInv d st.1 st.2.1,
        (d.bx.card - st.1) * stepC + 12,
        [Assn.list pPar d.parList, Assn.list pBagLen d.blList, flatFrameAtom Fbag,
         Assn.list (pBag + d.x * d.B) (d.bx.sort (· ≤ ·)),
         Assn.list (pBag + d.x * d.B + d.bx.card) (List.replicate (d.B - d.bx.card) 0),
         Assn.list (pBag + par * d.B) (d.bp.sort (· ≤ ·)),
         Assn.list (pBag + par * d.B + d.bp.card) (List.replicate (d.B - d.bp.card) 0),
         Assn.list pTop st.2.1]⟩ : SInv))
      (fun st => d.bx.card - st.1)
      from (0, d.topList, 0, 0)
      with ⟨j, topCur, u0, pos0⟩
    · rw [TdUpdateTopOneInv_def] at hinv
      rcases hinv with ⟨hj_le, htopCur⟩
      have hj_lt : j < d.bx.card := by wr_omega
      have hj_sort : j < (d.bx.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hj_lt
      have htop_len : topCur.length = d.n := by rw [htopCur, updateTopOneModel_length, htlen]
      wr_set u := (d.bx.sort (· ≤ ·))[j]'hj_sort
      have hu_mem : u ∈ d.bx := (Finset.mem_sort _).mp (List.getElem_mem hj_sort)
      have hu_n : u < d.n := hbx_n u hu_mem
      have hu_get : (d.bx.sort (· ≤ ·)).getD j 0 = u := List.getD_eq_getElem _ _ hj_sort
      have hpx_j : pBag + d.x * d.B + j < 2 ^ ws := by
        have := hwords_3 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
        have : (d.x + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B hx
        have : d.x * d.B + d.B = (d.x + 1) * d.B := by ring
        wr_omega
      have hpTop_u : pTop + u < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hj1_ws : j + 1 < 2 ^ ws := by wr_omega
      have hbp_len_ws : (d.bp.sort (· ≤ ·)).length + 2 < 2 ^ ws := by rw [Finset.length_sort]; wr_omega
      have hTidx_le : (Tidx (d.bp.sort (· ≤ ·)).length : ℤ) ≤ Tidx d.B :=
        Nat.cast_le.mpr (hidx_mono _ _ (by rw [Finset.length_sort]; exact hbpB))
      have hstep_split : ((d.bx.card : ℤ) - (j : ℤ)) * (stepC : ℤ) =
          ((d.bx.card : ℤ) - ((j + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
        push_cast; ring
      sep_step -- u := mem[px + j]
      have hu1 : u_1 = u := hu_1
      subst hu1
      sep_step -- if par == cap (true branch discharged automatically by par < cap)
      sep_step -- seq_assoc
      sep_step from (d.bp.sort (· ≤ ·), u)
      try subst pos
      sep_step -- if pos == lp
      · have heq_len : (d.bp.sort (· ≤ ·)).idxOf u = (d.bp.sort (· ≤ ·)).length := by
          rw [Finset.length_sort]; exact hcond_3
        sep_step -- mem[pTop + u] := x
        have hinv' : TdUpdateTopOneInv d (j + 1) (topCur.set u d.x) := by
          rw [TdUpdateTopOneInv_def]; refine ⟨by wr_omega, ?_⟩
          rw [htopCur]
          change (updateTopOneModel d.x (decide (d.parList.getD d.x d.cap < d.cap))
              (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList j).set u d.x =
            if !decide (d.parList.getD d.x d.cap < d.cap) ||
                decide ((d.bp.sort (· ≤ ·)).idxOf ((d.bx.sort (· ≤ ·)).getD j 0) = (d.bp.sort (· ≤ ·)).length)
            then (updateTopOneModel d.x (decide (d.parList.getD d.x d.cap < d.cap))
              (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList j).set ((d.bx.sort (· ≤ ·)).getD j 0) d.x
            else _
          simp only [hu_get, heq_len, decide_true, Bool.or_true, ↓reduceIte]
        sep_step -- j := j + 1
      · have hne_len : (d.bp.sort (· ≤ ·)).idxOf u ≠ (d.bp.sort (· ≤ ·)).length := by
          rw [Finset.length_sort]; exact hcond_3
        sep_step -- skip
        have hinv' : TdUpdateTopOneInv d (j + 1) topCur := by
          rw [TdUpdateTopOneInv_def]; refine ⟨by wr_omega, ?_⟩
          rw [htopCur]
          change updateTopOneModel d.x (decide (d.parList.getD d.x d.cap < d.cap))
              (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList j =
            if !decide (d.parList.getD d.x d.cap < d.cap) ||
                decide ((d.bp.sort (· ≤ ·)).idxOf ((d.bx.sort (· ≤ ·)).getD j 0) = (d.bp.sort (· ≤ ·)).length)
            then (updateTopOneModel d.x (decide (d.parList.getD d.x d.cap < d.cap))
              (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList j).set ((d.bx.sort (· ≤ ·)).getD j 0) d.x
            else _
          have hdec_p : decide (d.parList.getD d.x d.cap < d.cap) = true := decide_eq_true hpar_lt
          have hdec_i : decide ((d.bp.sort (· ≤ ·)).idxOf u = (d.bp.sort (· ≤ ·)).length) = false :=
            decide_eq_false hne_len
          simp only [hu_get, hdec_p, hdec_i, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        sep_step -- j := j + 1
    · rw [TdUpdateTopOneInv_def] at hinv
      rcases hinv with ⟨hj_le, htopCur⟩
      have hj_eq : j = d.bx.card := by wr_omega
      subst hj_eq; subst htopCur
      sep_apply (show Assn.list (pBag + d.x * d.B) (d.bx.sort (· ≤ ·)) *
          Assn.list (pBag + d.x * d.B + d.bx.card) (List.replicate (d.B - d.bx.card) 0) =
        Assn.list (pBag + d.x * d.B) (flatRow d.bagFlat d.B d.x) from by rw [hbagx, assn_encodeBagRow_split])
      sep_apply (show Assn.list (pBag + par * d.B) (d.bp.sort (· ≤ ·)) *
          Assn.list (pBag + par * d.B + d.bp.card) (List.replicate (d.B - d.bp.card) 0) =
        Assn.list (pBag + par * d.B) (flatRow d.bagFlat d.B par) from by rw [hbagp, assn_encodeBagRow_split])
      sep_apply hFbag.symm
      sep_step -- return 0
    · simp only [CharP.cast_eq_zero, sub_zero]
      have hmul : (d.bx.card : ℤ) * (stepC : ℤ) ≤ (d.B : ℤ) * (stepC : ℤ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbxB) (Nat.cast_nonneg _)
      push_cast; wr_linarith
    · rw [TdUpdateTopOneInv_def]; exact ⟨Nat.zero_le _, rfl⟩
  · have hpar_eq : par = d.cap := by wr_omega
    sep_step -- skip
    sep_step -- j := 0
    sep_apply (assn_flat_split_row pBag hbaglen hx)
    sep_apply (show Assn.list (pBag + d.x * d.B) (flatRow d.bagFlat d.B d.x) =
      Assn.list (pBag + d.x * d.B) (d.bx.sort (· ≤ ·)) *
      Assn.list (pBag + d.x * d.B + d.bx.card) (List.replicate (d.B - d.bx.card) 0) from by
      rw [hbagx, assn_encodeBagRow_split])
    sep_while (fun st : ℕ × List ℕ × ℕ × ℕ =>
      (⟨[pPar, pBagLen, pBag, pTop, d.cap, d.B, d.x, par, d.bx.card, pBag + d.x * d.B,
          0, pBag, st.1, st.2.2.1, st.2.2.2],
        TdUpdateTopOneInv d st.1 st.2.1,
        (d.bx.card - st.1) * stepC + 12,
        [Assn.list pPar d.parList, Assn.list pBagLen d.blList,
         Assn.list pBag (d.bagFlat.take (d.x * d.B)),
         Assn.list (pBag + d.x * d.B) (d.bx.sort (· ≤ ·)),
         Assn.list (pBag + d.x * d.B + d.bx.card) (List.replicate (d.B - d.bx.card) 0),
         Assn.list (pBag + (d.x + 1) * d.B) (d.bagFlat.drop ((d.x + 1) * d.B)),
         Assn.list pTop st.2.1]⟩ : SInv))
      (fun st => d.bx.card - st.1)
      from (0, d.topList, 0, 0)
      with ⟨j, topCur, u0, pos0⟩
    · rw [TdUpdateTopOneInv_def] at hinv
      rcases hinv with ⟨hj_le, htopCur⟩
      have hj_lt : j < d.bx.card := by wr_omega
      have hj_sort : j < (d.bx.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact hj_lt
      have htop_len : topCur.length = d.n := by rw [htopCur, updateTopOneModel_length, htlen]
      wr_set u := (d.bx.sort (· ≤ ·))[j]'hj_sort
      have hu_mem : u ∈ d.bx := (Finset.mem_sort _).mp (List.getElem_mem hj_sort)
      have hu_n : u < d.n := hbx_n u hu_mem
      have hu_get : (d.bx.sort (· ≤ ·)).getD j 0 = u := List.getD_eq_getElem _ _ hj_sort
      have hpx_j : pBag + d.x * d.B + j < 2 ^ ws := by
        have := hwords_3 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) (by wr_omega)))
        have : (d.x + 1) * d.B ≤ d.cap * d.B := Nat.mul_le_mul_right d.B hx
        have : d.x * d.B + d.B = (d.x + 1) * d.B := by ring
        wr_omega
      have hpTop_u : pTop + u < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hj1_ws : j + 1 < 2 ^ ws := by wr_omega
      have hstep_split : ((d.bx.card - j : ℕ) : ℤ) * (stepC : ℤ) =
          ((d.bx.card - (j + 1) : ℕ) : ℤ) * (stepC : ℤ) + (stepC : ℤ) := by
        have : (d.bx.card - j : ℕ) = (d.bx.card - (j + 1) : ℕ) + 1 := by wr_omega
        rw [this]; push_cast; ring
      sep_step -- u := mem[px + j]
      have hu1 : u_1 = u := hu_1
      subst hu1
      sep_step -- if par == cap (false branch discharged automatically by par = cap)
      sep_step -- mem[pTop + u] := x
      have hpar_nlt : ¬ d.parList.getD d.x d.cap < d.cap := by wr_omega
      have hinv' : TdUpdateTopOneInv d (j + 1) (topCur.set u d.x) := by
        rw [TdUpdateTopOneInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [htopCur]
        change (updateTopOneModel d.x (decide (d.parList.getD d.x d.cap < d.cap))
            (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList j).set u d.x =
          if !decide (d.parList.getD d.x d.cap < d.cap) ||
              decide ((d.bp.sort (· ≤ ·)).idxOf ((d.bx.sort (· ≤ ·)).getD j 0) = (d.bp.sort (· ≤ ·)).length)
          then (updateTopOneModel d.x (decide (d.parList.getD d.x d.cap < d.cap))
            (d.bx.sort (· ≤ ·)) (d.bp.sort (· ≤ ·)) d.topList j).set ((d.bx.sort (· ≤ ·)).getD j 0) d.x
          else _
        have hdec : decide (d.parList.getD d.x d.cap < d.cap) = false := decide_eq_false hpar_nlt
        simp only [hdec, Bool.not_false, Bool.true_or, hu_get, ↓reduceIte]
      sep_step -- j := j + 1
    · rw [TdUpdateTopOneInv_def] at hinv
      rcases hinv with ⟨hj_le, htopCur⟩
      have hj_eq : j = d.bx.card := by wr_omega
      subst hj_eq; subst htopCur
      sep_apply (show Assn.list (pBag + d.x * d.B) (d.bx.sort (· ≤ ·)) *
          Assn.list (pBag + d.x * d.B + d.bx.card) (List.replicate (d.B - d.bx.card) 0) =
        Assn.list (pBag + d.x * d.B) (flatRow d.bagFlat d.B d.x) from by rw [hbagx, assn_encodeBagRow_split])
      sep_apply (assn_flat_split_row pBag hbaglen hx).symm
      sep_step -- return 0
    · simp only [CharP.cast_eq_zero, sub_zero]
      have hmul : (d.bx.card : ℤ) * (stepC : ℤ) ≤ (d.B : ℤ) * (stepC : ℤ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbxB) (Nat.cast_nonneg _)
      push_cast; wr_linarith
    · rw [TdUpdateTopOneInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 4. `tdSetMarks` and `tdScanApps`: linear-time `App(T_pref)` collection (`[Dyn2023, Lemma 3.7]`) -/

/-- Sets `mark[nodes[i]] := val` for `0 ≤ i < k` (`O(k + 1)`). -/
wram_def tdSetMarks (pNodes, k, pMark, val) {
  i := 0
  while i < k {
    x := mem[pNodes + i]
    mem[pMark + x] := val
    i := i + 1
  }
  return 0
}

def setMarksModel (nodes mark : List ℕ) (val : ℕ) : ℕ → List ℕ
  | 0 => mark
  | k + 1 => (setMarksModel nodes mark val k).set (nodes.getD k 0) val

lemma setMarksModel_length (nodes mark : List ℕ) (val k : ℕ) :
    (setMarksModel nodes mark val k).length = mark.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [setMarksModel, ih]

def tdSetMarksSpec (ws : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (nodes, mark, val) args =>
    ⨆ (pNodes : ℕ) (pMark : ℕ),
      ⌜args = [pNodes, nodes.length, pMark, val] ∧
        (∀ i (hi : i < nodes.length), nodes[i]'hi < mark.length) ∧
        mark.length + nodes.length + val + 16 < 2 ^ ws⌝ *
      Assn.list pNodes nodes * Assn.list pMark mark
  post := fun (nodes, mark, val) args _ =>
    ⨆ (pNodes : ℕ) (pMark : ℕ),
      ⌜args = [pNodes, nodes.length, pMark, val]⌝ *
      Assn.list pNodes nodes * Assn.list pMark (setMarksModel nodes mark val nodes.length)

private irreducible_def TdSetMarksInv (nodes mark : List ℕ) (val i : ℕ) (mCur : List ℕ) : Prop :=
  i ≤ nodes.length ∧ mCur = setMarksModel nodes mark val i

theorem tdSetMarks_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdSetMarks) :
    Meets ws prog f ((tdSetMarksSpec ws).withCost fun (nodes, _, _) _ => 40 * nodes.length + 30) := by
  sep_enter ⟨nodes, mark, val⟩ with hlt hws
  sep_words
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ =>
    (⟨[pNodes, nodes.length, pMark, val, st.1, st.2.2],
      TdSetMarksInv nodes mark val st.1 st.2.1,
      40 * (nodes.length - st.1) + 12,
      [Assn.list pNodes nodes, Assn.list pMark st.2.1]⟩ : SInv))
    (fun st => nodes.length - st.1)
    from (0, mark, 0)
    with ⟨i, mCur, x0⟩
  · rw [TdSetMarksInv_def] at hinv
    rcases hinv with ⟨hi_le, hmCur⟩
    have hi_lt : i < nodes.length := by wr_omega
    have hmLen : mCur.length = mark.length := by rw [hmCur, setMarksModel_length]
    have hx_lt : nodes[i]'hi_lt < mCur.length := by rw [hmLen]; exact hlt i hi_lt
    have hpN_i : pNodes + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpM_x : pMark + nodes[i]'hi_lt < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    sep_step -- x := mem[pNodes + i]
    sep_step -- mem[pMark + x] := val
    have hx_get : nodes[i]'hi_lt = nodes.getD i 0 := by simp [List.getD, hi_lt]
    have hinv' : TdSetMarksInv nodes mark val (i + 1) (mCur.set (nodes[i]'hi_lt) val) := by
      rw [TdSetMarksInv_def]; refine ⟨by wr_omega, ?_⟩; rw [hmCur, hx_get]; rfl
    sep_step -- i := i + 1
  · rw [TdSetMarksInv_def] at hinv
    rcases hinv with ⟨hi_le, hmCur⟩
    have hi_eq : i = nodes.length := by wr_omega
    subst hi_eq; subst hmCur
    sep_step -- return 0
  · rw [TdSetMarksInv_def]; exact ⟨Nat.zero_le _, rfl⟩

private lemma block_pop_one_pe (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · cases l with
      | nil => simp at hl
      | cons a t =>
        cases t with
        | nil => simp only [hl, Assn.pure_true, one_mul]; exact le_iSup (fun v : ℕ => Assn.list p [v]) a
        | cons _ _ => simp at hl
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

/-- Scans `prefNodes[0..kPref)` and appends every child `c ∈ {left[t], right[t]}` with
`c < cap ∧ mark[c] == 0` into `pApp`, returning the number of appendices collected (`O(kPref + 1)`). -/
wram_def tdScanApps (pPref, kPref, pLeft, pRight, pMark, cap, pApp) {
  out := 0
  i := 0
  while i < kPref {
    t := mem[pPref + i]
    l := mem[pLeft + t]
    if l < cap {
      ml := mem[pMark + l]
      if ml == 0 {
        mem[pApp + out] := l
        out := out + 1
      }
    }
    r := mem[pRight + t]
    if r < cap {
      mr := mem[pMark + r]
      if mr == 0 {
        mem[pApp + out] := r
        out := out + 1
      }
    }
    i := i + 1
  }
  return out
}

def tdScanAppsSpec (ws : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (cap, prefNodes, leftList, rightList, mark, capApp) args =>
    ⨆ (pPref : ℕ) (pLeft : ℕ) (pRight : ℕ) (pMark : ℕ) (pApp : ℕ),
      ⌜args = [pPref, prefNodes.length, pLeft, pRight, pMark, cap, pApp] ∧
        leftList.length = cap ∧ rightList.length = cap ∧ mark.length = cap ∧
        (∀ i (hi : i < prefNodes.length), prefNodes[i]'hi < cap) ∧
        2 * prefNodes.length ≤ capApp ∧
        cap + capApp + 32 < 2 ^ ws⌝ *
      Assn.list pPref prefNodes * Assn.list pLeft leftList * Assn.list pRight rightList *
      Assn.list pMark mark * Assn.block pApp capApp
  post := fun (cap, prefNodes, leftList, rightList, mark, capApp) args outLen =>
    ⨆ (pPref : ℕ) (pLeft : ℕ) (pRight : ℕ) (pMark : ℕ) (pApp : ℕ),
      let res := collectAppsModel cap prefNodes leftList rightList mark prefNodes.length
      ⌜args = [pPref, prefNodes.length, pLeft, pRight, pMark, cap, pApp] ∧ outLen = res.length⌝ *
      Assn.list pPref prefNodes * Assn.list pLeft leftList * Assn.list pRight rightList *
      Assn.list pMark mark * Assn.list pApp res * Assn.block (pApp + res.length) (capApp - res.length)

private irreducible_def TdScanAppsInv (cap : ℕ) (prefNodes leftList rightList mark : List ℕ)
    (i : ℕ) (acc : List ℕ) : Prop :=
  i ≤ prefNodes.length ∧ acc = collectAppsModel cap prefNodes leftList rightList mark i

theorem tdScanApps_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdScanApps) :
    Meets ws prog f ((tdScanAppsSpec ws).withCost fun (_, prefNodes, _, _, _, _) _ =>
      120 * prefNodes.length + 40) := by
  sep_enter ⟨cap, prefNodes, leftList, rightList, mark, capApp⟩ with hllen hrlen hmlen hplt hcapApp hws
  sep_apply (show Assn.block pApp capApp =
    ⨆ initA : List ℕ, ⌜initA.length = capApp⌝ * Assn.list pApp initA from rfl)
  sep_words
  have hcapApp_end : capApp > 0 → pApp + capApp ≤ 2 ^ ws := fun hpos => by
    have := hwords_5 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_apply (Assn.list_le_block (a := pApp) h)
  sep_apply (show Assn.block pApp capApp =
    Assn.list pApp ([] : List ℕ) * Assn.block (pApp + ([] : List ℕ).length) (capApp - ([] : List ℕ).length) from by simp)
  sep_step -- out := 0
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pPref, prefNodes.length, pLeft, pRight, pMark, cap, pApp,
        st.2.1.length, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2],
      TdScanAppsInv cap prefNodes leftList rightList mark st.1 st.2.1,
      120 * (prefNodes.length - st.1) + 12,
      [Assn.list pPref prefNodes, Assn.list pLeft leftList, Assn.list pRight rightList,
       Assn.list pMark mark, Assn.list pApp st.2.1,
       Assn.block (pApp + st.2.1.length) (capApp - st.2.1.length)]⟩ : SInv))
    (fun st => prefNodes.length - st.1)
    from (0, [], 0, 0, 0, 0, 0)
    with ⟨i, acc, t0, l0, ml0, r0, mr0⟩
  · rw [TdScanAppsInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_lt : i < prefNodes.length := by wr_omega
    have hacc_le : acc.length ≤ 2 * i := by
      rw [hacc_eq]; exact collectAppsModel_length_le _ _ _ _ _ _
    wr_set t := prefNodes[i]'hi_lt
    have ht_cap : t < cap := hplt i hi_lt
    have ht_get : prefNodes.getD i 0 = t := List.getD_eq_getElem _ _ hi_lt
    wr_set l := leftList[t]'(by wr_omega)
    wr_set r := rightList[t]'(by wr_omega)
    have hl_get : leftList.getD t cap = l := List.getD_eq_getElem _ _ (by wr_omega)
    have hr_get : rightList.getD t cap = r := List.getD_eq_getElem _ _ (by wr_omega)
    have hpP_i : pPref + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpL_t : pLeft + t < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpR_t : pRight + t < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    sep_step -- t := mem[pPref + i]
    sep_step -- l := mem[pLeft + t]
    have hl1 : l_1 = l := hl_1
    subst hl1
    sep_step -- if l < cap
    · have hl_cap : l < cap := hcond_1
      have hpM_l : pMark + l < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hml_get : mark.getD l 0 = mark[l]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
      sep_step -- seq_assoc
      sep_step -- ml := mem[pMark + l]
      try subst ml
      sep_step -- if ml == 0
      · have hpA_o : pApp + acc.length < 2 ^ ws := by have := hcapApp_end (by wr_omega); wr_omega
        have ho1_ws : acc.length + 1 < 2 ^ ws := by wr_omega
        sep_step -- seq_assoc
        sep_apply (block_pop_one_pe (pApp + acc.length) (capApp - acc.length) (by wr_omega))
        sep_step -- mem[pApp + out] := l
        sep_apply (show Assn.list pApp acc * Assn.list (pApp + acc.length) [l] =
          Assn.list pApp (acc ++ [l]) from (Assn.list_append _ _ _).symm)
        sep_apply (show Assn.block (pApp + acc.length + 1) (capApp - acc.length - 1) =
          Assn.block (pApp + (acc ++ [l]).length) (capApp - (acc ++ [l]).length) from by
          simp [Nat.add_assoc, Nat.sub_sub])
        sep_step -- out := out + 1
        wr_set acc1 := acc ++ [l]
        have hacc1_len : acc.length + 1 = acc1.length := by simp [acc1]
        have hacc1_eq : acc1 = acc ++ (if leftList.getD t cap < cap ∧ mark.getD (leftList.getD t cap) 0 = 0 then [leftList.getD t cap] else []) := by
          simp only [acc1, hl_get, hl_cap, hml_get, hcond_2, and_self, ↓reduceIte]
        sep_step -- r := mem[pRight + t]
        have hr1 : r_1 = r := hr_1
        subst hr1
        sep_step -- if r < cap
        · have hr_cap : r < cap := hcond_3
          have hpM_r : pMark + r < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
          have hmr_get : mark.getD r 0 = mark[r]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
          sep_step -- seq_assoc
          sep_step -- mr := mem[pMark + r]
          try subst mr
          sep_step -- if mr == 0
          · have hpA_o2 : pApp + acc1.length < 2 ^ ws := by
              have := hcapApp_end (by wr_omega); simp [acc1] at *; wr_omega
            have ho2_ws : acc1.length + 1 < 2 ^ ws := by simp [acc1]; wr_omega
            sep_step -- seq_assoc
            sep_apply (block_pop_one_pe (pApp + acc1.length) (capApp - acc1.length) (by simp [acc1]; wr_omega))
            sep_step -- mem[pApp + out] := r
            sep_apply (show Assn.list pApp acc1 * Assn.list (pApp + acc1.length) [r] =
              Assn.list pApp (acc1 ++ [r]) from (Assn.list_append _ _ _).symm)
            sep_apply (show Assn.block (pApp + acc1.length + 1) (capApp - acc1.length - 1) =
              Assn.block (pApp + (acc1 ++ [r]).length) (capApp - (acc1 ++ [r]).length) from by
              simp [Nat.add_assoc, Nat.sub_sub])
            sep_step -- out := out + 1
            have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) (acc1 ++ [r]) := by
              rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
              simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq, ← List.append_assoc, ← hacc1_eq,
                hr_get, hr_cap, hmr_get, hcond_4, and_self, ↓reduceIte]
            sep_step -- i := i + 1
          · sep_step -- skip
            have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) acc1 := by
              rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
              simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq, ← List.append_assoc, ← hacc1_eq,
                hr_get, hr_cap, hmr_get, hcond_4, and_false, ↓reduceIte, List.append_nil]
            sep_step -- i := i + 1
        · sep_step -- skip
          have hr_nlt : ¬ r < cap := by wr_omega
          have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) acc1 := by
            rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
            simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq, ← List.append_assoc, ← hacc1_eq,
              hr_get, hr_nlt, false_and, ↓reduceIte, List.append_nil]
          sep_step -- i := i + 1
      · sep_step -- skip
        sep_step -- r := mem[pRight + t]
        have hr1 : r_1 = r := hr_1
        subst hr1
        sep_step -- if r < cap
        · have hr_cap : r < cap := hcond_3
          have hpM_r : pMark + r < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
          have hmr_get : mark.getD r 0 = mark[r]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
          sep_step -- seq_assoc
          sep_step -- mr := mem[pMark + r]
          try subst mr
          sep_step -- if mr == 0
          · have hpA_o2 : pApp + acc.length < 2 ^ ws := by have := hcapApp_end (by wr_omega); wr_omega
            have ho2_ws : acc.length + 1 < 2 ^ ws := by wr_omega
            sep_step -- seq_assoc
            sep_apply (block_pop_one_pe (pApp + acc.length) (capApp - acc.length) (by wr_omega))
            sep_step -- mem[pApp + out] := r
            sep_apply (show Assn.list pApp acc * Assn.list (pApp + acc.length) [r] =
              Assn.list pApp (acc ++ [r]) from (Assn.list_append _ _ _).symm)
            sep_apply (show Assn.block (pApp + acc.length + 1) (capApp - acc.length - 1) =
              Assn.block (pApp + (acc ++ [r]).length) (capApp - (acc ++ [r]).length) from by
              simp [Nat.add_assoc, Nat.sub_sub])
            sep_step -- out := out + 1
            have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) (acc ++ [r]) := by
              rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
              simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq,
                hl_get, hl_cap, hml_get, hcond_2, and_false, ↓reduceIte, List.nil_append,
                hr_get, hr_cap, hmr_get, hcond_4, and_self]
            sep_step -- i := i + 1
          · sep_step -- skip
            have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) acc := by
              rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
              simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq,
                hl_get, hl_cap, hml_get, hcond_2, and_false, ↓reduceIte, List.nil_append,
                hr_get, hr_cap, hmr_get, hcond_4, List.append_nil]
            sep_step -- i := i + 1
        · sep_step -- skip
          have hr_nlt : ¬ r < cap := by wr_omega
          have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) acc := by
            rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
            simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq,
              hl_get, hl_cap, hml_get, hcond_2, and_false, ↓reduceIte, List.nil_append,
              hr_get, hr_nlt, false_and, List.append_nil]
          sep_step -- i := i + 1
    · sep_step -- skip
      have hl_nlt : ¬ l < cap := by wr_omega
      sep_step -- r := mem[pRight + t]
      have hr1 : r_1 = r := hr_1
      subst hr1
      sep_step -- if r < cap
      · have hr_cap : r < cap := hcond_2
        have hpM_r : pMark + r < 2 ^ ws := by have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
        have hmr_get : mark.getD r 0 = mark[r]'(by wr_omega) := List.getD_eq_getElem _ _ (by wr_omega)
        sep_step -- seq_assoc
        sep_step -- mr := mem[pMark + r]
        try subst mr
        sep_step -- if mr == 0
        · have hpA_o2 : pApp + acc.length < 2 ^ ws := by have := hcapApp_end (by wr_omega); wr_omega
          have ho2_ws : acc.length + 1 < 2 ^ ws := by wr_omega
          sep_step -- seq_assoc
          sep_apply (block_pop_one_pe (pApp + acc.length) (capApp - acc.length) (by wr_omega))
          sep_step -- mem[pApp + out] := r
          sep_apply (show Assn.list pApp acc * Assn.list (pApp + acc.length) [r] =
            Assn.list pApp (acc ++ [r]) from (Assn.list_append _ _ _).symm)
          sep_apply (show Assn.block (pApp + acc.length + 1) (capApp - acc.length - 1) =
            Assn.block (pApp + (acc ++ [r]).length) (capApp - (acc ++ [r]).length) from by
            simp [Nat.add_assoc, Nat.sub_sub])
          sep_step -- out := out + 1
          have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) (acc ++ [r]) := by
            rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
            simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq,
              hl_get, hl_nlt, false_and, ↓reduceIte, List.nil_append,
              hr_get, hr_cap, hmr_get, hcond_3, and_self]
          sep_step -- i := i + 1
        · sep_step -- skip
          have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) acc := by
            rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
            simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq,
              hl_get, hl_nlt, false_and, ↓reduceIte, List.nil_append,
              hr_get, hr_cap, hmr_get, hcond_3, and_false, List.append_nil]
          sep_step -- i := i + 1
      · sep_step -- skip
        have hr_nlt : ¬ r < cap := by wr_omega
        have hinv' : TdScanAppsInv cap prefNodes leftList rightList mark (i + 1) acc := by
          rw [TdScanAppsInv_def]; refine ⟨by wr_omega, ?_⟩
          simp only [collectAppsModel, collectAppsNode, ht_get, ← hacc_eq,
            hl_get, hl_nlt, false_and, ↓reduceIte, List.nil_append,
            hr_get, hr_nlt, List.append_nil]
        sep_step -- i := i + 1
  · rw [TdScanAppsInv_def] at hinv
    rcases hinv with ⟨hi_le, hacc_eq⟩
    have hi_eq : i = prefNodes.length := by wr_omega
    subst hi_eq; subst hacc_eq
    sep_step -- return out
  · rw [TdScanAppsInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-! ### 5. `tdComputeDepths` and `tdPlaceEdge` (`[Dyn2023, Lemma 3.7]`) -/

/-- Computes `dep[x]` top-down along `order[0..k)`: `0` if `parent[x] == cap`, else `dep[parent[x]] + 1`
(`O(k + 1)`). -/
wram_def tdComputeDepths (pOrder, k, pPar, pDep, cap) {
  i := 0
  while i < k {
    x := mem[pOrder + i]
    p := mem[pPar + x]
    if p == cap {
      mem[pDep + x] := 0
    } else {
      dp := mem[pDep + p]
      mem[pDep + x] := dp + 1
    }
    i := i + 1
  }
  return 0
}

def tdComputeDepthsSpec (ws : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cap, order, parList, dep) args =>
    ⨆ (pOrder : ℕ) (pPar : ℕ) (pDep : ℕ),
      ⌜args = [pOrder, order.length, pPar, pDep, cap] ∧
        parList.length = cap ∧ dep.length = cap ∧
        (∀ i (hi : i < order.length), order[i]'hi < cap ∧
          parList.getD (order[i]'hi) cap ≤ cap) ∧
        (∀ i (hi : i < order.length),
          let dcur := computeDepthsModel cap order parList dep i
          let p := parList.getD (order[i]'hi) cap
          p < cap → dcur.getD p 0 + 1 < 2 ^ ws) ∧
        cap + order.length + 32 < 2 ^ ws⌝ *
      Assn.list pOrder order * Assn.list pPar parList * Assn.list pDep dep
  post := fun (cap, order, parList, dep) args _ =>
    ⨆ (pOrder : ℕ) (pPar : ℕ) (pDep : ℕ),
      ⌜args = [pOrder, order.length, pPar, pDep, cap]⌝ *
      Assn.list pOrder order * Assn.list pPar parList *
      Assn.list pDep (computeDepthsModel cap order parList dep order.length)

private irreducible_def TdComputeDepthsInv (cap : ℕ) (order parList dep : List ℕ)
    (i : ℕ) (dCur : List ℕ) : Prop :=
  i ≤ order.length ∧ dCur = computeDepthsModel cap order parList dep i

theorem tdComputeDepths_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some tdComputeDepths) :
    Meets ws prog f ((tdComputeDepthsSpec ws).withCost fun (_, order, _, _) _ => 70 * order.length + 30) := by
  sep_enter ⟨cap, order, parList, dep⟩ with hplen hdlen hord hdp_ws hws
  sep_words
  sep_step -- i := 0
  sep_while (fun st : ℕ × List ℕ × ℕ × ℕ × ℕ =>
    (⟨[pOrder, order.length, pPar, pDep, cap, st.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      TdComputeDepthsInv cap order parList dep st.1 st.2.1,
      70 * (order.length - st.1) + 12,
      [Assn.list pOrder order, Assn.list pPar parList, Assn.list pDep st.2.1]⟩ : SInv))
    (fun st => order.length - st.1)
    from (0, dep, 0, 0, 0)
    with ⟨i, dCur, x0, p0, dp0⟩
  · rw [TdComputeDepthsInv_def] at hinv
    rcases hinv with ⟨hi_le, hdCur⟩
    have hi_lt : i < order.length := by wr_omega
    have hdLen : dCur.length = cap := by rw [hdCur, computeDepthsModel_length, hdlen]
    obtain ⟨hx_cap, hp_le⟩ := hord i hi_lt
    wr_set x := order[i]'hi_lt
    have hx_get : order.getD i 0 = x := List.getD_eq_getElem _ _ hi_lt
    wr_set p := parList[x]'(by wr_omega)
    have hp_get : parList.getD x cap = p := List.getD_eq_getElem _ _ (by wr_omega)
    have hpO_i : pOrder + i < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpP_x : pPar + x < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hpD_x : pDep + x < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    have hi1_ws : i + 1 < 2 ^ ws := by wr_omega
    sep_step -- x := mem[pOrder + i]
    sep_step -- p := mem[pPar + x]
    have hp1 : p_1 = p := hp_1
    subst hp1
    sep_step -- if p == cap
    · sep_step -- mem[pDep + x] := 0
      have hinv' : TdComputeDepthsInv cap order parList dep (i + 1) (dCur.set x 0) := by
        rw [TdComputeDepthsInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [hdCur]; dsimp only [computeDepthsModel]; simp only [hx_get, hp_get, hcond_1, ↓reduceIte]
      sep_step -- i := i + 1
    · have hp_lt : p < cap := by rw [← hp_get]; wr_omega
      have hpD_p : pDep + p < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
      have hdp_get : dCur[p]'(by wr_omega) = dCur.getD p 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
      have hdp1_ws : dCur[p]'(by wr_omega) + 1 < 2 ^ ws := by
        have hp_eq : parList.getD (order[i]'hi_lt) cap = p := hp_get
        rw [hdp_get, hdCur, ← hp_eq]
        exact hdp_ws i hi_lt (by rw [hp_eq]; exact hp_lt)
      sep_step -- seq_assoc
      sep_step -- dp := mem[pDep + p]
      try subst dp
      sep_step -- mem[pDep + x] := dp + 1
      have hinv' : TdComputeDepthsInv cap order parList dep (i + 1) (dCur.set x (dCur[p]'(by wr_omega) + 1)) := by
        rw [TdComputeDepthsInv_def]; refine ⟨by wr_omega, ?_⟩
        rw [hdp_get, hdCur]; dsimp only [computeDepthsModel]; simp only [hx_get, hp_get, hcond_1, ↓reduceIte]
      sep_step -- i := i + 1
  · rw [TdComputeDepthsInv_def] at hinv
    rcases hinv with ⟨hi_le, hdCur⟩
    have hi_eq : i = order.length := by wr_omega
    subst hi_eq; subst hdCur
    sep_step -- return 0
  · rw [TdComputeDepthsInv_def]; exact ⟨Nat.zero_le _, rfl⟩

/-- Places a single undirected edge `(u, v)` into `edgeMat[x]` where `x = topEdgeNode(u, v)`
(`if dep[top[u]] >= dep[top[v]] then top[u] else top[v]`), in `O(B + 1)` time. -/
wram_def tdPlaceEdge (idxOfP : ℕ) (pTop, pDep, pBagLen, pBag, pEdges, B, u, v) {
  tu := mem[pTop + u]
  tv := mem[pTop + v]
  du := mem[pDep + tu]
  dv := mem[pDep + tv]
  x := tu
  if du < dv {
    x := tv
  }
  lx := mem[pBagLen + x]
  px := pBag + x * B
  i := idxOfP(px, lx, u)
  j := idxOfP(px, lx, v)
  pe := pEdges + x * (B * B)
  mem[pe + i * B + j] := 1
  mem[pe + j * B + i] := 1
  return x
}

structure TdPlaceEdgeIn where
  cap : ℕ
  n : ℕ
  B : ℕ
  u : ℕ
  v : ℕ
  topList : List ℕ
  depList : List ℕ
  blList : List ℕ
  bagFlat : List ℕ
  edgesFlat : List ℕ
  H : FinGraph

def tdPlaceEdgeNode (d : TdPlaceEdgeIn) : ℕ :=
  let tu := d.topList.getD d.u 0
  let tv := d.topList.getD d.v 0
  if d.depList.getD tv 0 ≤ d.depList.getD tu 0 then tu else tv

def tdPlaceEdgeSpec (ws : ℕ) : Spec TdPlaceEdgeIn where
  pre := fun d args =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let x := tdPlaceEdgeNode d
      let tu := d.topList.getD d.u 0
      let tv := d.topList.getD d.v 0
      ⌜args = [pTop, pDep, pBagLen, pBag, pEdges, d.B, d.u, d.v] ∧
        d.u < d.n ∧ d.v < d.n ∧ d.u ≠ d.v ∧
        d.topList.length = d.n ∧ d.depList.length = d.cap ∧ d.blList.length = d.cap ∧
        d.bagFlat.length = d.cap * d.B ∧ d.edgesFlat.length = d.cap * (d.B * d.B) ∧
        tu < d.cap ∧ tv < d.cap ∧
        d.H.IsCanonical ∧ d.H.verts.card ≤ d.B ∧ d.u ∈ d.H.verts ∧ d.v ∈ d.H.verts ∧
        d.blList.getD x 0 = d.H.verts.card ∧
        flatRow d.bagFlat d.B x = encodeBagRow d.B d.H.verts ∧
        flatRow d.edgesFlat (d.B * d.B) x = encodeClAdj d.B d.H ∧
        d.cap * (d.B * d.B) + d.n + 32 < 2 ^ ws⌝ *
      Assn.list pTop d.topList * Assn.list pDep d.depList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat * Assn.list pEdges d.edgesFlat
  post := fun d args xOut =>
    ⨆ (pTop : ℕ) (pDep : ℕ) (pBagLen : ℕ) (pBag : ℕ) (pEdges : ℕ),
      let x := tdPlaceEdgeNode d
      let H' : FinGraph := ⟨d.H.verts, insert s(d.u, d.v) d.H.edges⟩
      ⌜args = [pTop, pDep, pBagLen, pBag, pEdges, d.B, d.u, d.v] ∧ xOut = x⌝ *
      Assn.list pTop d.topList * Assn.list pDep d.depList * Assn.list pBagLen d.blList *
      Assn.list pBag d.bagFlat *
      Assn.list pEdges (flatSetRow d.edgesFlat (d.B * d.B) x (encodeClAdj d.B H'))

set_option maxHeartbeats 500000 in
theorem tdPlaceEdge_meets {ws : ℕ} {prog : Program} {f idxOfP : ℕ}
    {Tidx : ℕ → ℕ}
    (hp : prog.procs[f]? = some (tdPlaceEdge idxOfP))
    (hidx : Meets ws prog idxOfP ((clIdxOfSpec ws).withCost fun (xs, _) _ => Tidx xs.length))
    (hidx_mono : ∀ a b, a ≤ b → Tidx a ≤ Tidx b) :
    Meets ws prog f ((tdPlaceEdgeSpec ws).withCost fun d _ => 2 * Tidx d.B + 120) := by
  sep_enter d with hu hv huv htlen hdlen hbllen hbaglen hedgelen htu_cap htv_cap
    hHcan hHcard huH hvH hblx hbagx hedgex hws
  sep_words
  wr_set tu := d.topList.getD d.u 0
  wr_set tv := d.topList.getD d.v 0
  wr_set x := tdPlaceEdgeNode d
  have htu_get : d.topList[d.u]'(by wr_omega) = tu := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have htv_get : d.topList[d.v]'(by wr_omega) = tv := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hdu_get : d.depList[tu]'(by wr_omega) = d.depList.getD tu 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hdv_get : d.depList[tv]'(by wr_omega) = d.depList.getD tv 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
  have hx_cap : x < d.cap := by dsimp only [x, tdPlaceEdgeNode]; split_ifs <;> assumption
  have hB_pos : 0 < d.B := by
    have : 0 < d.H.verts.card := Finset.card_pos.mpr ⟨d.u, huH⟩; wr_omega
  have hB_le_BB : d.B ≤ d.B * d.B := Nat.le_mul_self d.B
  have hcapB_le : d.cap * d.B ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_left d.cap hB_le_BB
  have hpT_u : pTop + d.u < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpT_v : pTop + d.v < 2 ^ ws := by have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_u : pDep + tu < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpD_v : pDep + tv < 2 ^ ws := by have := hwords_2 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hpBL_x : pBagLen + x < 2 ^ ws := by have := hwords_3 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  have hxB_ws : x * d.B < 2 ^ ws := by have := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos; wr_omega
  have hBB_ws : d.B * d.B < 2 ^ ws := by
    have : 1 * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ (by wr_omega); wr_omega
  have hxBB_ws : x * (d.B * d.B) < 2 ^ ws := by
    have := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hpx_ws : pBag + x * d.B < 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by rw [hbaglen]; exact Nat.mul_pos (by wr_omega) hB_pos))
    have : x * d.B < d.cap * d.B := Nat.mul_lt_mul_of_pos_right hx_cap hB_pos; wr_omega
  have hpe_ws : pEdges + x * (d.B * d.B) < 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : x * (d.B * d.B) < d.cap * (d.B * d.B) := Nat.mul_lt_mul_of_pos_right hx_cap (Nat.mul_pos hB_pos hB_pos); wr_omega
  have hbl_x' : d.blList[x]'(by wr_omega) = d.H.verts.card := by
    rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hblx
  wr_set vs := d.H.verts.sort (· ≤ ·)
  wr_set i := vs.idxOf d.u
  wr_set j := vs.idxOf d.v
  have hi_lt : i < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr huH)
  have hj_lt : j < vs.length := List.idxOf_lt_length_iff.mpr ((Finset.mem_sort _).mpr hvH)
  have hvs_len : vs.length = d.H.verts.card := Finset.length_sort _
  have hvs_ws : vs.length + 2 < 2 ^ ws := by
    have : d.B * d.B ≤ d.cap * (d.B * d.B) := Nat.le_mul_of_pos_left _ (by wr_omega); wr_omega
  have hi_B : i < d.B := by wr_omega
  have hj_B : j < d.B := by wr_omega
  have hiB_lt : i * d.B + j < d.B * d.B := by
    have : (i + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hi_B
    have : i * d.B + d.B = (i + 1) * d.B := by ring
    wr_omega
  have hjB_lt : j * d.B + i < d.B * d.B := by
    have : (j + 1) * d.B ≤ d.B * d.B := Nat.mul_le_mul_right d.B hj_B
    have : j * d.B + d.B = (j + 1) * d.B := by ring
    wr_omega
  have hpe_end : pEdges + x * (d.B * d.B) + d.B * d.B ≤ 2 ^ ws := by
    have := hwords_5 (List.ne_nil_of_length_pos (by rw [hedgelen]; exact Nat.mul_pos (by wr_omega) (Nat.mul_pos hB_pos hB_pos)))
    have : (x + 1) * (d.B * d.B) ≤ d.cap * (d.B * d.B) := Nat.mul_le_mul_right _ hx_cap
    have : x * (d.B * d.B) + d.B * d.B = (x + 1) * (d.B * d.B) := by ring
    wr_omega
  have hTidx_le : (Tidx vs.length : ℤ) ≤ Tidx d.B :=
    Nat.cast_le.mpr (hidx_mono _ _ (by wr_omega))
  have hset_eq : setSymAdj d.B (encodeClAdj d.B d.H) i j =
      encodeClAdj d.B ⟨d.H.verts, insert s(d.u, d.v) d.H.edges⟩ :=
    setSymAdj_encodeClAdj hHcan hHcard huH hvH huv
  sep_step -- tu := mem[pTop + u]
  have htu1 : tu_1 = tu := by rw [htu_1, htu_get]
  subst htu1
  sep_step -- tv := mem[pTop + v]
  have htv1 : tv_1 = tv := by rw [htv_1, htv_get]
  subst htv1
  sep_step -- du := mem[pDep + tu]
  have hdu' : du = d.depList.getD tu 0 := by rw [hdu, hdu_get]
  subst hdu'
  sep_step -- dv := mem[pDep + tv]
  have hdv' : dv = d.depList.getD tv 0 := by rw [hdv, hdv_get]
  subst hdv'
  sep_step -- x := tu
  try subst x_1
  sep_step -- if du < dv
  · have hx_eq : x = tv := by
      dsimp only [x, tdPlaceEdgeNode]
      change (if d.depList.getD tv 0 ≤ d.depList.getD tu 0 then tu else tv) = tv
      simp only [show ¬ d.depList.getD tv 0 ≤ d.depList.getD tu 0 by wr_omega, ↓reduceIte]
    have hpBL_tv : pBagLen + tv < 2 ^ ws := by rw [← hx_eq]; exact hpBL_x
    have htvB_ws : tv * d.B < 2 ^ ws := by rw [← hx_eq]; exact hxB_ws
    have htvBB_ws : tv * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hxBB_ws
    have hpx_tv_ws : pBag + tv * d.B < 2 ^ ws := by rw [← hx_eq]; exact hpx_ws
    have hpe_tv_ws : pEdges + tv * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hpe_ws
    sep_step -- x := tv
    sep_step -- lx := mem[pBagLen + x]
    have hlx' : lx = d.H.verts.card := by
      rw [hlx, ← List.getD_eq_getElem _ 0 (by wr_omega), ← hx_eq]; exact hblx
    subst hlx'
    sep_step -- px := pBag + x * B
    have hpx' : px = pBag + x * d.B := by rw [hpx, hx_eq]
    subst hpx'
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap)
    sep_apply (show Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) =
      Assn.list (pBag + x * d.B) vs *
      Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) from by
      rw [hbagx, assn_encodeBagRow_split])
    sep_step from (vs, d.u)
    have hi1 : i_1 = i := hi_1
    subst hi1
    sep_step from (vs, d.v)
    have hj1 : j_1 = j := hj_1
    subst hj1
    sep_apply (show Assn.list (pBag + x * d.B) vs *
        Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) =
      Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) from by rw [hbagx, assn_encodeBagRow_split])
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap).symm
    sep_step -- pe := pEdges + x * (B * B)
    have hpe' : pe = pEdges + x * (d.B * d.B) := by rw [hpe, hx_eq]
    subst hpe'
    sep_apply (assn_flat_split_row pEdges hedgelen hx_cap)
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) x) =
      Assn.list (pEdges + x * (d.B * d.B)) (encodeClAdj d.B d.H) from congrArg _ hedgex)
    have hlen_adj : (encodeClAdj d.B d.H).length = d.B * d.B := encodeClAdj_length d.B d.H
    have hiB_len : i * d.B + j < (encodeClAdj d.B d.H).length := by wr_omega
    have hjB_len : j * d.B + i < ((encodeClAdj d.B d.H).set (i * d.B + j) 1).length := by rw [List.length_set]; wr_omega
    have hiB_ws : i * d.B < 2 ^ ws := by wr_omega
    have hjB_ws : j * d.B < 2 ^ ws := by wr_omega
    have hpe1_ws : pEdges + x * (d.B * d.B) + i * d.B < 2 ^ ws := by wr_omega
    have hpe2_ws : pEdges + x * (d.B * d.B) + i * d.B + j < 2 ^ ws := by wr_omega
    have hpe3_ws : pEdges + x * (d.B * d.B) + j * d.B < 2 ^ ws := by wr_omega
    have hpe4_ws : pEdges + x * (d.B * d.B) + j * d.B + i < 2 ^ ws := by wr_omega
    sep_step -- mem[pe + i * B + j] := 1
    sep_step -- mem[pe + j * B + i] := 1
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B))
        (((encodeClAdj d.B d.H).set (i * d.B + j) 1).set (j * d.B + i) 1) =
      Assn.list (pEdges + x * (d.B * d.B))
        (encodeClAdj d.B ⟨d.H.verts, insert s(d.u, d.v) d.H.edges⟩) from by
      change Assn.list _ (setSymAdj d.B (encodeClAdj d.B d.H) i j) = _; rw [hset_eq])
    sep_apply (assn_flat_set_row pEdges hedgelen (encodeClAdj_length d.B _) hx_cap).symm
    sep_step -- return x
  · have hx_eq : x = tu := by
      dsimp only [x, tdPlaceEdgeNode]
      change (if d.depList.getD tv 0 ≤ d.depList.getD tu 0 then tu else tv) = tu
      simp only [show d.depList.getD tv 0 ≤ d.depList.getD tu 0 by wr_omega, ↓reduceIte]
    have hpBL_tu : pBagLen + tu < 2 ^ ws := by rw [← hx_eq]; exact hpBL_x
    have htuB_ws : tu * d.B < 2 ^ ws := by rw [← hx_eq]; exact hxB_ws
    have htuBB_ws : tu * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hxBB_ws
    have hpx_tu_ws : pBag + tu * d.B < 2 ^ ws := by rw [← hx_eq]; exact hpx_ws
    have hpe_tu_ws : pEdges + tu * (d.B * d.B) < 2 ^ ws := by rw [← hx_eq]; exact hpe_ws
    sep_step -- skip
    sep_step -- lx := mem[pBagLen + x]
    have hlx' : lx = d.H.verts.card := by
      rw [hlx, ← List.getD_eq_getElem _ 0 (by wr_omega), ← hx_eq]; exact hblx
    subst hlx'
    sep_step -- px := pBag + x * B
    have hpx' : px = pBag + x * d.B := by rw [hpx, hx_eq]
    subst hpx'
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap)
    sep_apply (show Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) =
      Assn.list (pBag + x * d.B) vs *
      Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) from by
      rw [hbagx, assn_encodeBagRow_split])
    sep_step from (vs, d.u)
    have hi1 : i_1 = i := hi_1
    subst hi1
    sep_step from (vs, d.v)
    have hj1 : j_1 = j := hj_1
    subst hj1
    sep_apply (show Assn.list (pBag + x * d.B) vs *
        Assn.list (pBag + x * d.B + d.H.verts.card) (List.replicate (d.B - d.H.verts.card) 0) =
      Assn.list (pBag + x * d.B) (flatRow d.bagFlat d.B x) from by rw [hbagx, assn_encodeBagRow_split])
    sep_apply (assn_flat_split_row pBag hbaglen hx_cap).symm
    sep_step -- pe := pEdges + x * (B * B)
    have hpe' : pe = pEdges + x * (d.B * d.B) := by rw [hpe, hx_eq]
    subst hpe'
    sep_apply (assn_flat_split_row pEdges hedgelen hx_cap)
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B)) (flatRow d.edgesFlat (d.B * d.B) x) =
      Assn.list (pEdges + x * (d.B * d.B)) (encodeClAdj d.B d.H) from congrArg _ hedgex)
    have hlen_adj : (encodeClAdj d.B d.H).length = d.B * d.B := encodeClAdj_length d.B d.H
    have hiB_len : i * d.B + j < (encodeClAdj d.B d.H).length := by wr_omega
    have hjB_len : j * d.B + i < ((encodeClAdj d.B d.H).set (i * d.B + j) 1).length := by rw [List.length_set]; wr_omega
    have hiB_ws : i * d.B < 2 ^ ws := by wr_omega
    have hjB_ws : j * d.B < 2 ^ ws := by wr_omega
    have hpe1_ws : pEdges + x * (d.B * d.B) + i * d.B < 2 ^ ws := by wr_omega
    have hpe2_ws : pEdges + x * (d.B * d.B) + i * d.B + j < 2 ^ ws := by wr_omega
    have hpe3_ws : pEdges + x * (d.B * d.B) + j * d.B < 2 ^ ws := by wr_omega
    have hpe4_ws : pEdges + x * (d.B * d.B) + j * d.B + i < 2 ^ ws := by wr_omega
    sep_step -- mem[pe + i * B + j] := 1
    sep_step -- mem[pe + j * B + i] := 1
    sep_apply (show Assn.list (pEdges + x * (d.B * d.B))
        (((encodeClAdj d.B d.H).set (i * d.B + j) 1).set (j * d.B + i) 1) =
      Assn.list (pEdges + x * (d.B * d.B))
        (encodeClAdj d.B ⟨d.H.verts, insert s(d.u, d.v) d.H.edges⟩) from by
      change Assn.list _ (setSymAdj d.B (encodeClAdj d.B d.H) i j) = _; rw [hset_eq])
    sep_apply (assn_flat_set_row pEdges hedgelen (encodeClAdj_length d.B _) hx_cap).symm
    sep_step -- return x

/-! ### 6. Composed Deterministic Prefix-Rebuilding Engine Module `prefixEngineMod` -/

/-- Prefix-rebuilding engine module (`[Dyn2023, Lemma 3.5, Lemma 3.7, Lemma A.6]`). -/
def prefixEngineMod : Module String :=
  ⟨[
    ("tdInstallNodes", fun i => tdInstallNodes (i "copy")),
    ("tdReattachApps", fun _ => tdReattachApps),
    ("tdUpdateTopOne", fun i => tdUpdateTopOne (i "clIdxOf")),
    ("tdSetMarks", fun _ => tdSetMarks),
    ("tdScanApps", fun _ => tdScanApps),
    ("tdComputeDepths", fun _ => tdComputeDepths),
    ("tdPlaceEdge", fun i => tdPlaceEdge (i "clIdxOf"))
  ]⟩

theorem prefixEngineMod_noRand : prefixEngineMod.NoRand := by
  wram_no_rand

end PrefixEngineProcs

end MinorDecomp.Dyn
