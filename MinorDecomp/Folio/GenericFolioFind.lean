module

public import MinorDecomp.Folio.GenericFolioSpec
public import MinorDecomp.Wram.Module
public import MinorDecomp.Flow.MainProof
import MinorDecomp.Wram.FastArithHook

/-!
# Witnessing-clique search for `[KPS, Lemma 8.1]` (Word-RAM)

This file implements and verifies the first phase of the deterministic `O_{|X|, δ}(‖G‖)` Word-RAM
algorithm for `[KPS, Lemma 8.1]` (`arXiv:2404.03958v1`, pp. 71–72; Lemma 14.1):

1. `gfMarkX`: marks the `k` vertices of `X` in `markX[0 .. n - 1]`.
2. `gfCollectAvail`: scans the `h` branches of `M` against `markX` and collects the first
   `h' = 2k + δ` branches disjoint from `X` into `avail[0 .. h' - 1]`.
3. `gfBuildContracted`: given a candidate subset `S` of `K = k + δ` distinct indices into `avail`,
   builds the vertex-contraction map `rep`, the representative mark array `markB`, and the
   encoded contracted graph `(contractOnBranches G M W).encode`.
4. `gfTryExit`: calls `gfBuildContracted`, `Wram.incBuild`, and `Flow.disjointPaths` (from
   `MinorDecomp/Wram/` and `MinorDecomp/Flow/`), returning `0` on `k` disjoint paths and `1`
   otherwise, consuming one `trySliceSize n m` tank slice per trial.
5. `writeConstListStmt` and `trySubsetsStmt`: structurally unrolled trial of every
   `S ∈ subsetsOfSize (2 * k + δ) (k + δ)` stopping at the first witnessing exit subset `W`
   (guaranteed to exist by `kps_lemma_8_1_witnessingClique`).
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Helper lemmas on mark arrays and branch contractions -/

/-- Set `a[v] := 1` for each `v ∈ xs`. -/
def setMarksList (xs : List ℕ) (arr : List ℕ) : List ℕ :=
  xs.foldl (fun a v => a.set v 1) arr

theorem length_setMarksList (xs arr : List ℕ) :
    (setMarksList xs arr).length = arr.length := by
  induction xs generalizing arr with
  | nil => rfl
  | cons x t ih =>
    change (setMarksList t (arr.set x 1)).length = arr.length
    rw [ih, List.length_set]

theorem setMarksList_take_succ {xs arr : List ℕ} {i : ℕ} (hi : i < xs.length) :
    setMarksList (xs.take (i + 1)) arr = (setMarksList (xs.take i) arr).set (xs[i]'hi) 1 := by
  rw [List.take_succ_eq_append_getElem hi, setMarksList, List.foldl_append]
  rfl

theorem setMarksList_getD_ne_zero_iff {xs arr : List ℕ} {v : ℕ} (hv : v < arr.length) :
    (setMarksList xs arr).getD v 0 ≠ 0 ↔ (v ∈ xs ∨ arr.getD v 0 ≠ 0) := by
  induction xs generalizing arr with
  | nil => simp [setMarksList]
  | cons x t ih =>
    change (setMarksList t (arr.set x 1)).getD v 0 ≠ 0 ↔ _
    rw [ih (by simp [hv])]
    by_cases hvx : v = x
    · subst hvx
      have hset : (arr.set v 1).getD v 0 = 1 := by
        rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_set_self]
      rw [hset]; simp
    · have hset : (arr.set x 1).getD v 0 = arr.getD v 0 := by
        rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getD_eq_getElem _ _ hv,
          List.getElem_set_ne (Ne.symm hvx)]
      rw [hset]; simp [hvx]

theorem markSet_setMarksList_zero {xs : List ℕ} {n : ℕ} (hxs : ∀ v ∈ xs, v < n) :
    Flow.markSet (setMarksList xs (List.replicate n 0)) = (xs.toFinset : Set ℕ) := by
  ext v
  simp only [Flow.markSet, length_setMarksList, List.length_replicate, Set.mem_ofPred_eq,
    Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨hv, hne⟩
    have hiff := (setMarksList_getD_ne_zero_iff (xs := xs) (arr := List.replicate n 0)
      (by simp [hv])).mp hne
    rcases hiff with h | h
    · exact h
    · exfalso; rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate] at h; exact h rfl
  · intro hv
    have hlt := hxs v hv
    refine ⟨hlt, ?_⟩
    exact (setMarksList_getD_ne_zero_iff (xs := xs) (arr := List.replicate n 0)
      (by simp [hlt])).mpr (Or.inl hv)

/-- Set `arr[v] := val` for every `v ∈ vs`. -/
def setValList (vs : List ℕ) (val : ℕ) (arr : List ℕ) : List ℕ :=
  vs.foldl (fun a v => a.set v val) arr

theorem length_setValList (vs : List ℕ) (val : ℕ) (arr : List ℕ) :
    (setValList vs val arr).length = arr.length := by
  induction vs generalizing arr with
  | nil => rfl
  | cons x t ih =>
    change (setValList t val (arr.set x val)).length = arr.length
    rw [ih, List.length_set]

theorem setValList_take_succ {vs : List ℕ} {val : ℕ} {arr : List ℕ} {i : ℕ} (hi : i < vs.length) :
    setValList (vs.take (i + 1)) val arr = (setValList (vs.take i) val arr).set (vs[i]'hi) val := by
  rw [List.take_succ_eq_append_getElem hi, setValList, List.foldl_append]
  rfl

theorem setValList_getD_of_mem {vs : List ℕ} {val : ℕ} {arr : List ℕ} {v : ℕ}
    (hv : v < arr.length) (hmem : v ∈ vs) :
    (setValList vs val arr).getD v 0 = val := by
  induction vs generalizing arr with
  | nil => exact absurd hmem List.not_mem_nil
  | cons x t ih =>
    simp only [setValList, List.foldl_cons]
    by_cases hvt : v ∈ t
    · exact ih (by simp [hv]) hvt
    · have hvx : v = x := (List.mem_cons.mp hmem).resolve_right hvt
      subst hvx
      have hpres : ∀ (l : List ℕ) (a : List ℕ), v ∉ l → v < a.length →
          (l.foldl (fun b u => b.set u val) a).getD v 0 = a.getD v 0 := by
        intro l
        induction l with
        | nil => intro a _ _; rfl
        | cons y ys ihl =>
          intro a hnot hla
          have hvy : y ≠ v := fun h => hnot (h ▸ List.mem_cons_self ..)
          rw [List.foldl_cons, ihl _ (fun hm => hnot (List.mem_cons_of_mem _ hm)) (by simp [hla]),
            List.getD_eq_getElem _ _ (by simp [hla]), List.getD_eq_getElem _ _ hla,
            List.getElem_set_ne hvy]
      rw [hpres t _ hvt (by simp [hv]), List.getD_eq_getElem _ _ (by simp [hv]),
        List.getElem_set_self]

theorem setValList_getD_of_notMem {vs : List ℕ} {val : ℕ} {arr : List ℕ} {v : ℕ}
    (hv : v < arr.length) (hnot : v ∉ vs) :
    (setValList vs val arr).getD v 0 = arr.getD v 0 := by
  induction vs generalizing arr with
  | nil => rfl
  | cons x t ih =>
    change (setValList t val (arr.set x val)).getD v 0 = arr.getD v 0
    have hvx : x ≠ v := fun h => hnot (h ▸ List.mem_cons_self ..)
    rw [ih (by simp [hv]) (fun hm => hnot (List.mem_cons_of_mem _ hm)),
      List.getD_eq_getElem _ _ (by simp [hv]), List.getD_eq_getElem _ _ hv,
      List.getElem_set_ne hvx]

/-- Contracted-representation array for `W` starting from `List.range n`. -/
def repArray (M : MinorModel) (W : List ℕ) (n : ℕ) : List ℕ :=
  W.foldl (fun a bi => setValList (M.branch.getD bi []) ((M.branch.getD bi []).headD 0) a) (List.range n)

theorem length_repArray (M : MinorModel) (W : List ℕ) (n : ℕ) :
    (repArray M W n).length = n := by
  unfold repArray
  have hgo : ∀ (l : List ℕ) (a : List ℕ), a.length = n →
      (l.foldl (fun a bi => setValList (M.branch.getD bi []) ((M.branch.getD bi []).headD 0) a) a).length = n := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons bi t ih => intro a ha; exact ih _ (by rw [length_setValList, ha])
  exact hgo W (List.range n) (List.length_range)

theorem repArray_take_succ (M : MinorModel) {W : List ℕ} (n : ℕ) {t : ℕ} (ht : t < W.length) :
    repArray M (W.take (t + 1)) n =
      setValList (M.branch.getD (W[t]'ht) []) ((M.branch.getD (W[t]'ht) []).headD 0)
        (repArray M (W.take t) n) := by
  unfold repArray
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]
  rfl

theorem repArray_getD {M : MinorModel} {W : List ℕ} {n v : ℕ} (hv : v < n)
    (hdisj : ∀ i ∈ W, ∀ j ∈ W, i ≠ j →
      Disjoint (M.branch.getD i []).toFinset (M.branch.getD j []).toFinset) :
    (repArray M W n).getD v 0 = branchContractMap M W v := by
  have hgo : ∀ (l : List ℕ) (a : List ℕ), a.length = n →
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j →
        Disjoint (M.branch.getD i []).toFinset (M.branch.getD j []).toFinset) →
      (l.foldl (fun a bi => setValList (M.branch.getD bi []) ((M.branch.getD bi []).headD 0) a) a).getD v 0 =
        match l.find? (fun i => decide (v ∈ M.branch.getD i [])) with
        | some i => (M.branch.getD i []).headD 0
        | none => a.getD v 0 := by
    intro l
    induction l with
    | nil => intro a _ _; rfl
    | cons bi t ih =>
      intro a ha hd
      rw [List.foldl_cons, List.find?_cons]
      have hd_t : ∀ i ∈ t, ∀ j ∈ t, i ≠ j →
          Disjoint (M.branch.getD i []).toFinset (M.branch.getD j []).toFinset :=
        fun i hi j hj hne => hd i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hne
      rw [ih _ (by rw [length_setValList, ha]) hd_t]
      by_cases hmem : v ∈ M.branch.getD bi []
      · simp only [decide_eq_true hmem]
        cases hft : t.find? (fun i => decide (v ∈ M.branch.getD i [])) with
        | none => exact setValList_getD_of_mem (by wr_omega) hmem
        | some j =>
          have hj := List.mem_of_find?_eq_some hft
          have hvj : v ∈ M.branch.getD j [] := of_decide_eq_true (by simpa using List.find?_some hft)
          have hbj : bi = j := by
            by_contra hne
            exact Finset.disjoint_left.mp (hd bi (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj) hne)
              (List.mem_toFinset.mpr hmem) (List.mem_toFinset.mpr hvj)
          rw [hbj]
      · simp only [decide_eq_false hmem]
        cases hft : t.find? (fun i => decide (v ∈ M.branch.getD i [])) with
        | some j => rfl
        | none => exact setValList_getD_of_notMem (by wr_omega) hmem
  have h1 := hgo W (List.range n) List.length_range hdisj
  have hrange : (List.range n).getD v 0 = v := by
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_range]
  rw [hrange] at h1
  exact h1

/-- Representative mark array for `W`: `1` at `(M.branch.getD bi []).headD 0` for each `bi ∈ W`. -/
def repMarkArray (M : MinorModel) (W : List ℕ) (n : ℕ) : List ℕ :=
  setMarksList (W.map fun bi => (M.branch.getD bi []).headD 0) (List.replicate n 0)

theorem length_repMarkArray (M : MinorModel) (W : List ℕ) (n : ℕ) :
    (repMarkArray M W n).length = n := by
  simp [repMarkArray, length_setMarksList]

theorem repMarkArray_take_succ (M : MinorModel) {W : List ℕ} (n : ℕ) {t : ℕ} (ht : t < W.length) :
    repMarkArray M (W.take (t + 1)) n =
      (repMarkArray M (W.take t) n).set ((M.branch.getD (W[t]'ht) []).headD 0) 1 := by
  unfold repMarkArray
  rw [List.map_take, List.map_take, setMarksList_take_succ (by simp [ht])]
  simp

theorem markSet_repMarkArray {M : MinorModel} {W : List ℕ} {n : ℕ}
    (hrep : ∀ bi ∈ W, (M.branch.getD bi []).headD 0 < n) :
    Flow.markSet (repMarkArray M W n) = (branchRepSet M W : Set ℕ) := by
  unfold repMarkArray branchRepSet
  refine markSet_setMarksList_zero ?_
  intro v hv
  rcases List.mem_map.mp hv with ⟨bi, hbi, rfl⟩
  exact hrep bi hbi

/-- Sum of branch lengths over a duplicate-free list `W` of valid branches is at most `G.n`. -/
theorem sum_branch_len_le_n {G : Graph} {h : ℕ} {M : MinorModel}
    (hMod : M.IsModel (completeGraph h) G)
    (hnd : ∀ i < h, (M.branch.getD i []).Nodup)
    {W : List ℕ} (hWnd : W.Nodup) (hWlt : ∀ bi ∈ W, bi < h) :
    (W.map fun bi => (M.branch.getD bi []).length).sum ≤ G.n := by
  have hgo : ∀ l : List ℕ, l.Nodup → (∀ bi ∈ l, bi < h) →
      (l.map fun bi => (M.branch.getD bi []).length).sum =
        (l.toFinset.biUnion fun bi => (M.branch.getD bi []).toFinset).card := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons bi t ih =>
      intro hln hlt
      obtain ⟨hbi_not, htnd⟩ := List.nodup_cons.mp hln
      have htlt : ∀ j ∈ t, j < h := fun j hj => hlt j (List.mem_cons_of_mem _ hj)
      rw [List.map_cons, List.sum_cons, ih htnd htlt, List.toFinset_cons, Finset.biUnion_insert,
        Finset.card_union_of_disjoint, List.toFinset_card_of_nodup (hnd bi (hlt bi (List.mem_cons_self ..)))]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_biUnion.mp hv2 with ⟨j, hj, hvj⟩
      have hjt : j ∈ t := List.mem_toFinset.mp hj
      have hne : bi ≠ j := fun heq => hbi_not (heq ▸ hjt)
      exact Set.disjoint_left.mp
        (hMod.2.2.2.2.1 bi (hlt bi (List.mem_cons_self ..)) j (htlt j hjt) hne)
        (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hvj)
  rw [hgo W hWnd hWlt]
  have hsub : (W.toFinset.biUnion fun bi => (M.branch.getD bi []).toFinset) ⊆ Finset.range G.n := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨bi, hbi, hvbi⟩
    exact Finset.mem_range.mpr
      (hMod.2.2.1 bi (hWlt bi (List.mem_toFinset.mp hbi)) v (List.mem_toFinset.mp hvbi))
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Total length of `targets h (M.branch.getD · [])` is at most `G.n` for a duplicate-free valid
`K_h`-model `M` in `G`. -/
theorem start_branch_le_n {G : Graph} {h : ℕ} {M : MinorModel}
    (hMod : M.IsModel (completeGraph h) G)
    (hnd : ∀ i < h, (M.branch.getD i []).Nodup) :
    start (fun i => M.branch.getD i []) h ≤ G.n := by
  have hgo : ∀ k ≤ h, start (fun i => M.branch.getD i []) k =
      ((List.range k).map fun i => (M.branch.getD i []).length).sum := by
    intro k
    induction k with
    | zero => intro _; simp [start]
    | succ k ih =>
      intro hk
      rw [start_succ, ih (by wr_omega), List.range_succ, List.map_append, List.sum_append]
      simp
  rw [hgo h (le_refl h)]
  exact sum_branch_len_le_n hMod hnd List.nodup_range (fun bi hbi => List.mem_range.mp hbi)

theorem h_le_n_of_cliqueModel {G : Graph} {h : ℕ} {M : MinorModel}
    (hMod : M.IsModel (completeGraph h) G) : h ≤ G.n := by
  have hchoose : ∀ i : Fin h, ∃ v ∈ Finset.range G.n, v ∈ M.branchSet i.1 := by
    intro i
    rcases (hMod.2.2.2.1 i.1 i.2).nonempty with ⟨⟨v, hv⟩⟩
    exact ⟨v, Finset.mem_range.mpr (hMod.2.2.1 i.1 i.2 v hv), hv⟩
  choose f hfR hfB using hchoose
  have hinj : Function.Injective fun i : Fin h => (⟨f i, hfR i⟩ : ↥(Finset.range G.n)) := by
    intro i₁ i₂ heq
    by_contra hne
    have hval : f i₁ = f i₂ := congrArg Subtype.val heq
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 i₁.1 i₁.2 i₂.1 i₂.2 (fun h => hne (Fin.ext h)))
      (hfB i₁) (hval ▸ hfB i₂)
  have hle := Fintype.card_le_of_injective _ hinj
  simpa using hle

theorem contractOnBranches_isValid {G : Graph} (hG : G.IsValid) {h : ℕ} {M : MinorModel}
    (hMod : M.IsModel (completeGraph h) G) {W : List ℕ} (hWlt : ∀ bi ∈ W, bi < h) :
    (contractOnBranches G M W).IsValid := by
  intro e he
  rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
  have hφlt : ∀ u < G.n, branchContractMap M W u < G.n := by
    intro u hu
    unfold branchContractMap
    cases hf : W.find? (fun i => decide (u ∈ M.branch.getD i [])) with
    | none => exact hu
    | some i =>
      have hiW := List.mem_of_find?_eq_some hf
      have hne : M.branch.getD i [] ≠ [] := by
        intro hnil
        rcases (hMod.2.2.2.1 i (hWlt i hiW)).nonempty with ⟨⟨v, hv⟩⟩
        change v ∈ M.branch.getD i [] at hv; rw [hnil] at hv; exact List.not_mem_nil hv
      cases hl : M.branch.getD i [] with
      | nil => exact absurd hl hne
      | cons a t =>
        dsimp only
        rw [hl]
        have hmem : a ∈ M.branchSet i := by
          unfold MinorModel.branchSet; rw [Set.mem_ofPred_eq, hl]; exact List.mem_cons_self ..
        exact hMod.2.2.1 i (hWlt i hiW) a hmem
  exact ⟨hφlt _ (hG e₀ he₀).1, hφlt _ (hG e₀ he₀).2⟩

/-! ## Procedure 1: `gfMarkX` -/

/-- Mark the `k` vertices of `X` in `markX` (which is already zero-filled of length `n`). -/
wram_def gfMarkX (xA, k, markX) {
  for i in 0 .. k {
    mem[markX + mem[xA + i]] := 1
  }
  return 0
}

def gfMarkXSpec : Spec (List ℕ × ℕ) where
  pre := fun (X, n) args => ⨆ (xA : ℕ) (markX : ℕ),
    ⌜args = [xA, X.length, markX] ∧ ∀ v ∈ X, v < n⌝ *
      Assn.list xA X * Assn.list markX (List.replicate n 0)
  post := fun (X, n) args r => ⨆ (xA : ℕ) (markX : ℕ),
    ⌜args = [xA, X.length, markX] ∧ r = 0⌝ *
      Assn.list xA X * Assn.list markX (setMarksList X (List.replicate n 0))

theorem gfMarkX_meets {w : ℕ} (hw : 1 < 2 ^ w) {p : Program} {f : ℕ} (hp : p.procs[f]? = some gfMarkX) :
    Meets w p f (gfMarkXSpec.withCost fun x _ => 40 * x.1.length + 20) := by
  sep_enter ⟨X, n⟩ with hXlt
  have h0 : setMarksList (X.take 0) (List.replicate n 0) = List.replicate n 0 := rfl
  sep_apply (congrArg (Assn.list markX) h0).symm
  sep_for fun i => ⟨[xA, X.length, markX, i], i ≤ X.length,
    25 * (X.length - i) + 5,
    [Assn.list xA X, Assn.list markX (setMarksList (X.take i) (List.replicate n 0))]⟩
  · have hlen := length_setMarksList (X.take i) (List.replicate n 0)
    simp only [List.length_replicate] at hlen
    have hvlt : X[i]'hhi < n := hXlt _ (List.getElem_mem hhi)
    sep_step
    rw [← setMarksList_take_succ hhi]
  · rw [List.take_length]
    sep_run

/-! ## Procedure 2: `gfCollectAvail` -/

/-- Scan branches `0, …, h - 1` of `M`, writing the first `h'` branches disjoint from `markX`
into `avail[0 .. h' - 1]`. -/
wram_def gfCollectAvail (brOff, brVerts, h, h', markX, avail) {
  cnt := 0
  for i in 0 .. h {
    if cnt < h' {
      lo := mem[brOff + i]
      hi := mem[brOff + i + 1]
      ok := 1
      for pos in lo .. hi {
        if 0 < mem[markX + mem[brVerts + pos]] {
          ok := 0
        }
      }
      if ok == 1 {
        mem[avail + cnt] := i
        cnt := cnt + 1
      }
    }
  }
  return cnt
}

/-- The first `h'` branches among `{0, …, i - 1}` disjoint from `X`. -/
def availPrefix (M : MinorModel) (X : Finset ℕ) (h' i : ℕ) : List ℕ :=
  ((List.range i).filter fun b => decide (Disjoint (M.branch.getD b []).toFinset X)).take h'

theorem availPrefix_zero (M : MinorModel) (X : Finset ℕ) (h' : ℕ) :
    availPrefix M X h' 0 = [] := by simp [availPrefix]

theorem availPrefix_succ (M : MinorModel) (X : Finset ℕ) (h' i : ℕ) :
    availPrefix M X h' (i + 1) =
      if (availPrefix M X h' i).length < h' ∧ Disjoint (M.branch.getD i []).toFinset X then
        availPrefix M X h' i ++ [i]
      else availPrefix M X h' i := by
  unfold availPrefix
  rw [List.range_succ, List.filter_append]
  simp only [List.filter_cons, List.filter_nil]
  wr_set L := (List.range i).filter fun b => decide (Disjoint (M.branch.getD b []).toFinset X)
  by_cases hdisj : Disjoint (M.branch.getD i []).toFinset X
  · simp only [hdisj, decide_true, ↓reduceIte, and_true]
    by_cases hlt : (L.take h').length < h'
    · have hLlt : L.length < h' := by simp at hlt; wr_omega
      simp only [hlt, ↓reduceIte]
      rw [List.take_append, List.take_of_length_le (by simp; wr_omega : [i].length ≤ h' - L.length)]
    · have hLge : h' ≤ L.length := by simp at hlt; wr_omega
      simp only [hlt, ↓reduceIte]
      rw [List.take_append, show h' - L.length = 0 by wr_omega, List.take_zero, List.append_nil]
  · simp only [hdisj, decide_false, Bool.false_eq_true, ↓reduceIte, and_false, List.append_nil]

/-- Specification of `gfCollectAvail`. -/
def gfCollectAvailSpec : Spec (MinorModel × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (M, h, h', X, n) args => ⨆ (brOff : ℕ) (brVerts : ℕ) (markX : ℕ) (avail : ℕ),
    ⌜args = [brOff, brVerts, h, h', markX, avail] ∧
      (∀ i < h, ∀ v ∈ M.branch.getD i [], v < n) ∧
      (∀ v ∈ X, v < n) ∧
      h' ≤ ((List.range h).filter fun b => decide (Disjoint (M.branch.getD b []).toFinset X.toFinset)).length⌝ *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list markX (setMarksList X (List.replicate n 0)) *
      Assn.list avail (List.replicate h' 0)
  post := fun (M, h, h', X, n) args r => ⨆ (brOff : ℕ) (brVerts : ℕ) (markX : ℕ) (avail : ℕ),
    ⌜args = [brOff, brVerts, h, h', markX, avail] ∧ r = h'⌝ *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list markX (setMarksList X (List.replicate n 0)) *
      Assn.list avail (availPrefix M X.toFinset h' h)

private lemma mem_list_disjoint_iff_forall_zero {B X : List ℕ} {n : ℕ}
    (hB : ∀ v ∈ B, v < n) (hX : ∀ v ∈ X, v < n) :
    Disjoint B.toFinset X.toFinset ↔
      ∀ v ∈ B, (setMarksList X (List.replicate n 0)).getD v 0 = 0 := by
  have hms := markSet_setMarksList_zero hX
  rw [Finset.disjoint_left]
  constructor
  · intro hd v hv
    by_contra hne
    have hvlt := hB v hv
    have hm : v ∈ Flow.markSet (setMarksList X (List.replicate n 0)) := by
      refine ⟨by rw [length_setMarksList, List.length_replicate]; exact hvlt, hne⟩
    rw [hms] at hm
    exact hd (List.mem_toFinset.mpr hv) hm
  · intro hall v hvB hvX
    have hvlt := hB v (List.mem_toFinset.mp hvB)
    have hmem : v ∈ Flow.markSet (setMarksList X (List.replicate n 0)) := by
      rw [hms]; exact hvX
    exact hmem.2 (hall v (List.mem_toFinset.mp hvB))

theorem gfCollectAvail_meets {w : ℕ} (hw : 1 < 2 ^ w) {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some gfCollectAvail) :
    Meets w p f (gfCollectAvailSpec.withCost fun x _ =>
      45 * start (fun i => x.1.branch.getD i []) x.2.1 + 70 * x.2.1 + 40) := by
  sep_enter ⟨M, h, h', X, n⟩ with hMlt hXlt hlen_ok
  wr_set B : ℕ → List ℕ := fun i => M.branch.getD i []
  wr_set mX := setMarksList X (List.replicate n 0)
  have hmX_len : mX.length = n := by rw [length_setMarksList, List.length_replicate]
  have hlo := length_offsets h B
  have hlt := length_targets h B
  sep_step -- cnt := 0
  have h0 : availPrefix M X.toFinset h' 0 ++ List.replicate (h' - (availPrefix M X.toFinset h' 0).length) 0 =
      List.replicate h' 0 := by simp [availPrefix_zero]
  sep_apply (congrArg (Assn.list avail) h0).symm
  sep_for (fun i (tmp : ℕ × ℕ × ℕ × ℕ) =>
    let ap := availPrefix M X.toFinset h' i
    ⟨[brOff, brVerts, h, h', markX, avail, ap.length, i, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2],
      i ≤ h,
      45 * (start B h - start B i) + 55 * (h - i) + 5,
      [Assn.list brOff (offsets h B), Assn.list brVerts (targets h B), Assn.list markX mX,
       Assn.list avail (ap ++ List.replicate (h' - ap.length) 0)]⟩) with ⟨t_lo, t_hi, t_ok, t_pos⟩
  · dsimp only
    wr_set ap := availPrefix M X.toFinset h' i
    have hap_le : ap.length ≤ h' := by simp [ap, availPrefix]
    have hsm := start_mono B (show i + 1 ≤ h by wr_omega)
    have hss := start_succ B i
    sep_step -- if cnt < h'
    · have hO0 : (offsets h B)[i]'(by wr_omega) = start B i := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega)]
      have hO1 : (offsets h B)[i + 1]'(by wr_omega) = start B i + (B i).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega), start_succ]
      sep_step; sep_step; sep_step
      have hlo_eq : lo = start B i := by rw [← hO0]; assumption
      have hhi_eq : hi = start B i + (B i).length := by rw [← hO1]; assumption
      subst hlo_eq; subst hhi_eq
      sep_for fun pos =>
        let okv := if ∀ v ∈ (B i).take (pos - start B i), mX.getD v 0 = 0 then 1 else 0
        ⟨[brOff, brVerts, h, h', markX, avail, ap.length, i, start B i, start B i + (B i).length, okv, pos],
          start B i ≤ pos,
          35 * (start B i + (B i).length - pos) + 45 * (start B h - start B (i + 1)) + 55 * (h - (i + 1)) + 25,
          [Assn.list brOff (offsets h B), Assn.list brVerts (targets h B), Assn.list markX mX,
           Assn.list avail (ap ++ List.replicate (h' - ap.length) 0)]⟩
      · obtain ⟨r, rfl⟩ : ∃ r, pos = start B i + r := ⟨pos - start B i, by wr_omega⟩
        have hr : r < (B i).length := by wr_omega
        rw [Nat.add_sub_cancel_left]
        have hT : (targets h B)[start B i + r]'(by wr_omega) = (B i).getD r 0 := by
          rw [← List.getD_eq_getElem _ 0, targets_getD hhi hr]
        have hvlt : (B i).getD r 0 < n := by
          rw [List.getD_eq_getElem _ _ hr]; exact hMlt i hhi _ (List.getElem_mem hr)
        have hTlt : (targets h B)[start B i + r]'(by wr_omega) < n := hT ▸ hvlt
        have hget : mX[(targets h B)[start B i + r]'(by wr_omega)]'(by wr_omega) = mX.getD ((B i).getD r 0) 0 := by
          rw [← hT, List.getD_eq_getElem _ _ (by wr_omega)]
        have htake : (B i).take (start B i + r + 1 - start B i) = (B i).take r ++ [(B i)[r]'hr] := by
          rw [show start B i + r + 1 - start B i = r + 1 by wr_omega, List.take_succ_eq_append_getElem hr]
        sep_step
        · have hne0 : mX.getD ((B i)[r]'hr) 0 ≠ 0 := by
            rw [← List.getD_eq_getElem _ 0 hr, ← hget]; wr_omega
          have hfalse : ¬ ∀ v ∈ (B i).take (start B i + r + 1 - start B i), mX.getD v 0 = 0 := fun hall =>
            hne0 (hall _ (htake ▸ List.mem_append_right _ (List.mem_singleton_self _)))
          sep_run
          simp only [hfalse, ↓reduceIte]
        · have heq0 : mX.getD ((B i)[r]'hr) 0 = 0 := by
            rw [← List.getD_eq_getElem _ 0 hr, ← hget]; wr_omega
          have hiff : (∀ v ∈ (B i).take (start B i + r + 1 - start B i), mX.getD v 0 = 0) ↔
              (∀ v ∈ (B i).take r, mX.getD v 0 = 0) := by
            rw [htake]; constructor
            · intro hall v hv; exact hall v (List.mem_append_left _ hv)
            · intro hall v hv
              rcases List.mem_append.mp hv with hv | hv
              · exact hall v hv
              · simp only [List.mem_singleton] at hv; exact hv ▸ heq0
          sep_run
          simp only [hiff]
      · rw [Nat.add_sub_cancel_left, List.take_length]
        have hdisj_iff := mem_list_disjoint_iff_forall_zero (hMlt i hhi) hXlt
        sep_step
        · have hall0 : ∀ v ∈ B i, mX.getD v 0 = 0 := by
            split_ifs at hcond_1 with h'0
            · exact h'0
          have hdisj : Disjoint (B i).toFinset X.toFinset := hdisj_iff.mpr hall0
          have hap_succ : availPrefix M X.toFinset h' (i + 1) = ap ++ [i] := by
            rw [availPrefix_succ]
            change (if ap.length < h' ∧ Disjoint (B i).toFinset X.toFinset then ap ++ [i] else ap) = ap ++ [i]
            simp only [hcond, hdisj, and_self, ↓reduceIte]
          have hset_eq : (ap ++ List.replicate (h' - ap.length) 0).set ap.length i =
              (ap ++ [i]) ++ List.replicate (h' - (ap ++ [i]).length) 0 := by
            have hrem : h' - ap.length = (h' - (ap.length + 1)) + 1 := by wr_omega
            rw [hrem, List.replicate_succ, List.set_append]
            simp [List.append_assoc]
          sep_step
          sep_apply (congrArg (Assn.list avail) hset_eq)
          sep_step
        · have hnot0 : ¬ ∀ v ∈ B i, mX.getD v 0 = 0 := by
            split_ifs at hcond_1 with h'0
            · wr_omega
            · exact h'0
          have hndisj : ¬ Disjoint (B i).toFinset X.toFinset := fun hd => hnot0 (hdisj_iff.mp hd)
          have hap_succ : availPrefix M X.toFinset h' (i + 1) = ap := by
            rw [availPrefix_succ]
            change (if ap.length < h' ∧ Disjoint (B i).toFinset X.toFinset then ap ++ [i] else ap) = ap
            simp only [hndisj, and_false, ↓reduceIte]
          rw [hap_succ]
          sep_run
    · have hap_succ : availPrefix M X.toFinset h' (i + 1) = ap := by
        rw [availPrefix_succ]
        change (if ap.length < h' ∧ Disjoint (B i).toFinset X.toFinset then ap ++ [i] else ap) = ap
        simp only [show ¬ ap.length < h' by wr_omega, false_and, ↓reduceIte]
      rw [hap_succ]
      sep_run
  · have hlen_fin : (availPrefix M X.toFinset h' h).length = h' := by
      unfold availPrefix; exact List.length_take_of_le hlen_ok
    rw [hlen_fin, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_run
  · simp [availPrefix_zero]

/-! ## Procedure 3: `gfBuildContracted` -/

/-- Build `rep`, `markB`, and `(contractOnBranches G M W).encode` at `cgBuf` from the `K`
branch indices in `wBuf` (referencing `avail`). -/
wram_def gfBuildContracted (fillP : ℕ) (gAddr, n, m, brOff, brVerts, avail, wBuf, K, rep, markB, cgBuf) {
  for v in 0 .. n {
    mem[rep + v] := v
  }
  x := fillP(markB, n, 0)
  for t in 0 .. K {
    bi := mem[avail + mem[wBuf + t]]
    lo := mem[brOff + bi]
    hi := mem[brOff + bi + 1]
    r := mem[brVerts + lo]
    mem[markB + r] := 1
    for pos in lo .. hi {
      mem[rep + mem[brVerts + pos]] := r
    }
  }
  mem[cgBuf] := n
  mem[cgBuf + 1] := m
  for j in 0 .. m {
    mem[cgBuf + 2 + j + j] := mem[rep + mem[gAddr + 2 + j + j]]
    mem[cgBuf + 2 + j + j + 1] := mem[rep + mem[gAddr + 2 + j + j + 1]]
  }
  return 0
}

/-- Specification of `gfBuildContracted`. -/
def gfBuildContractedSpec (w : ℕ) : Spec (Graph × MinorModel × ℕ × List ℕ × List ℕ) where
  pre := fun (G, M, h, avail, S) args =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ) (rep : ℕ) (markB : ℕ) (cgBuf : ℕ)
      (rep0 : List ℕ) (markB0 : List ℕ) (cg0 : List ℕ),
    let W := S.map (avail.getD · 0)
    ⌜args = [gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, rep, markB, cgBuf] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      (∀ idx ∈ S, idx < avail.length) ∧
      (∀ bi ∈ avail, bi < h) ∧
      W.Nodup ∧
      rep0.length = G.n ∧ markB0.length = G.n ∧ cg0.length = 2 + (G.m + G.m) ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧ cgBuf + 2 + (G.m + G.m) < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list rep rep0 *
      Assn.list markB markB0 *
      Assn.list cgBuf cg0
  post := fun (G, M, h, avail, S) args r =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ) (rep : ℕ) (markB : ℕ) (cgBuf : ℕ),
    let W := S.map (avail.getD · 0)
    ⌜args = [gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, rep, markB, cgBuf] ∧ r = 0⌝ *
      Assn.list gAddr G.encode *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list rep (repArray M W G.n) *
      Assn.list markB (repMarkArray M W G.n) *
      Assn.list cgBuf (contractOnBranches G M W).encode

private lemma graph_encode_split (G : Graph) :
    G.encode = [G.n, G.m] ++ edgeCells G.edges := rfl

private lemma edgeCells_map_take_succ {es : List (ℕ × ℕ)} {φ : ℕ → ℕ} {j : ℕ} (hj : j < es.length) :
    edgeCells ((es.map fun e => (φ e.1, φ e.2)).take (j + 1)) =
      edgeCells ((es.map fun e => (φ e.1, φ e.2)).take j) ++
        [φ (es.getD j (0, 0)).1, φ (es.getD j (0, 0)).2] := by
  have hj' : j < (es.map fun e => (φ e.1, φ e.2)).length := by simp [hj]
  rw [List.take_succ_eq_append_getElem hj']
  simp only [edgeCells, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.getElem_map, List.getD_eq_getElem _ _ hj]

theorem gfBuildContracted_meets {w : ℕ} (hw : 1 < 2 ^ w) {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (gfBuildContracted fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((gfBuildContractedSpec w).withCost fun x _ =>
      let G := x.1; let S := x.2.2.2.2
      140 * G.n + 100 * G.m + 100 * S.length + 240) := by
  sep_enter ⟨G, M, h, avail, S⟩ with hG hMod hMnd hSlt havail hWnd hrep0 hmarkB0 hcg0 hgfit hcgfit
  wr_set W := S.map (avail.getD · 0)
  wr_set B : ℕ → List ℕ := fun i => M.branch.getD i []
  have hWlen : W.length = S.length := List.length_map ..
  have hWlt : ∀ bi ∈ W, bi < h := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨idx, hidx, rfl⟩
    have hlt := hSlt idx hidx
    rw [List.getD_eq_getElem _ _ hlt]
    exact havail _ (List.getElem_mem hlt)
  have hWdisj : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (B i).toFinset (B j).toFinset := by
    intro i hi j hj hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 i (hWlt i hi) j (hWlt j hj) hne)
      (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hWsum : (W.map fun bi => (B bi).length).sum ≤ G.n :=
    sum_branch_len_le_n hMod hMnd hWnd hWlt
  have hlo := length_offsets h B
  have hlt := length_targets h B
  -- Loop 1: `rep[v] := v` for `v = 0 .. n - 1`
  have hrep_init : List.range 0 ++ rep0.drop 0 = rep0 := by simp
  sep_apply (congrArg (Assn.list rep) hrep_init).symm
  sep_for fun v => ⟨[gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, rep, markB, cgBuf,
      v, 0, 0, 0, 0, 0, 0, 0, 0], v ≤ G.n,
    25 * (G.n - v) + 80 * G.n + 85 * G.m + 85 * S.length + 140,
    [Assn.list gAddr G.encode, Assn.list brOff (offsets h B), Assn.list brVerts (targets h B),
     Assn.list availA avail, Assn.list wBuf S,
     Assn.list rep (List.range v ++ rep0.drop v),
     Assn.list markB markB0, Assn.list cgBuf cg0]⟩
  · have hlen_r : (List.range v ++ rep0.drop v).length = G.n := by simp [hrep0]; wr_omega
    have hset : (List.range v ++ rep0.drop v).set v v = List.range (v + 1) ++ rep0.drop (v + 1) := by
      have hdrop : rep0.drop v = rep0[v]'(by wr_omega) :: rep0.drop (v + 1) := List.drop_eq_getElem_cons (by wr_omega)
      rw [hdrop, List.set_append, List.length_range]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.range_succ,
        List.append_assoc, List.singleton_append]
    sep_step
  · rw [show rep0.drop G.n = [] from List.drop_eq_nil_of_le (by wr_omega), List.append_nil]
    -- `x := fillP(markB, n, 0)`
    sep_step from (markB0, 0)
    rw [hmarkB0]
    -- Loop 2: fill `rep` and `markB` for each `t = 0 .. S.length - 1`
    have hrep_w0 : repArray M (W.take 0) G.n = List.range G.n := rfl
    have hmb_w0 : repMarkArray M (W.take 0) G.n = List.replicate G.n 0 := rfl
    sep_apply (congrArg (Assn.list rep) hrep_w0).symm
    sep_apply (congrArg (Assn.list markB) hmb_w0).symm
    sep_for (fun t (tmp : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let remV := ((W.drop t).map fun bi => (B bi).length).sum
      ⟨[gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, rep, markB, cgBuf,
        G.n, 0, t, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2.1, tmp.2.2.2.2, 0], t ≤ S.length,
       40 * remV + 65 * (S.length - t) + 80 * G.m + 60,
       [Assn.list gAddr G.encode, Assn.list brOff (offsets h B), Assn.list brVerts (targets h B),
        Assn.list availA avail, Assn.list wBuf S,
        Assn.list rep (repArray M (W.take t) G.n),
        Assn.list markB (repMarkArray M (W.take t) G.n),
        Assn.list cgBuf cg0]⟩) with ⟨t_bi, t_lo, t_hi, t_r, t_pos⟩
    · dsimp only
      have htW : t < W.length := by wr_omega
      have hdrop_eq : W.drop t = W[t]'htW :: W.drop (t + 1) := List.drop_eq_getElem_cons htW
      have hrem_split : ((W.drop t).map fun bi => (B bi).length).sum =
          (B (W[t]'htW)).length + ((W.drop (t + 1)).map fun bi => (B bi).length).sum := by
        rw [hdrop_eq, List.map_cons, List.sum_cons]
      have hSt_lt : S[t]'hhi < avail.length := hSlt _ (List.getElem_mem hhi)
      have hWt_eq : W[t]'htW = avail[S[t]'hhi]'hSt_lt := by
        simp only [W, List.getElem_map]
        rw [List.getD_eq_getElem _ _ hSt_lt]
      have hbi_lt : W[t]'htW < h := hWlt _ (List.getElem_mem htW)
      have hBne : B (W[t]'htW) ≠ [] := by
        intro hnil
        rcases (hMod.2.2.2.1 _ hbi_lt).nonempty with ⟨⟨v, hv⟩⟩
        change v ∈ B (W[t]'htW) at hv; rw [hnil] at hv; exact List.not_mem_nil hv
      have hBpos : 0 < (B (W[t]'htW)).length := List.length_pos_of_ne_nil hBne
      have hsm := start_mono B (show W[t]'htW + 1 ≤ h by wr_omega)
      have hss := start_succ B (W[t]'htW)
      have hO0 : (offsets h B)[W[t]'htW]'(by wr_omega) = start B (W[t]'htW) := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega)]
      have hO1 : (offsets h B)[W[t]'htW + 1]'(by wr_omega) = start B (W[t]'htW) + (B (W[t]'htW)).length := by
        rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega), start_succ]
      have hT0 : (targets h B)[start B (W[t]'htW)]'(by wr_omega) = (B (W[t]'htW)).headD 0 := by
        have h1 : (targets h B)[start B (W[t]'htW) + 0]'(by wr_omega) = (B (W[t]'htW)).getD 0 0 := by
          rw [← List.getD_eq_getElem _ 0, targets_getD hbi_lt hBpos]
        have h2 : (B (W[t]'htW)).getD 0 0 = (B (W[t]'htW)).headD 0 := by
          cases B (W[t]'htW) <;> rfl
        exact h1.trans h2
      have hr_lt : (B (W[t]'htW)).headD 0 < G.n := by
        cases hl : B (W[t]'htW) with
        | nil => exact absurd hl hBne
        | cons a rest =>
          have hmem : a ∈ M.branchSet (W[t]'htW) := by
            unfold MinorModel.branchSet; change a ∈ B (W[t]'htW); rw [hl]; exact List.mem_cons_self ..
          exact hMod.2.2.1 _ hbi_lt a hmem
      have hmb_len := length_repMarkArray M (W.take t) G.n
      sep_step -- bi := mem[avail + mem[wBuf + t]]
      have hbi_eq : bi = W[t]'htW := by rw [hWt_eq]; assumption
      subst hbi_eq
      sep_step -- lo
      sep_step -- hi
      have hlo_eq : lo = start B (W[t]'htW) := by rw [← hO0]; assumption
      have hhi_eq : hi = start B (W[t]'htW) + (B (W[t]'htW)).length := by rw [← hO1]; assumption
      subst hlo_eq; subst hhi_eq
      sep_step -- r := mem[brVerts + lo]
      have hr_eq : r = (B (W[t]'htW)).headD 0 := by rw [← hT0]; assumption
      subst hr_eq
      sep_step -- mem[markB + r] := 1
      rw [← repMarkArray_take_succ M G.n htW]
      -- Inner loop: `for pos in lo .. hi { mem[rep + mem[brVerts + pos]] := r }`
      wr_set r0 := (B (W[t]'htW)).headD 0
      wr_set rep_t := repArray M (W.take t) G.n
      have hsv0 : setValList ((B (W[t]'htW)).take (start B (W[t]'htW) - start B (W[t]'htW))) r0 rep_t = rep_t := by
        simp [setValList]
      sep_apply (congrArg (Assn.list rep) hsv0).symm
      sep_for fun pos =>
        let remNext := ((W.drop (t + 1)).map fun bi => (B bi).length).sum
        ⟨[gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, rep, markB, cgBuf,
          G.n, 0, t, W[t]'htW, start B (W[t]'htW), start B (W[t]'htW) + (B (W[t]'htW)).length, r0, pos, 0],
         start B (W[t]'htW) ≤ pos,
         25 * (start B (W[t]'htW) + (B (W[t]'htW)).length - pos) + 40 * remNext + 65 * (S.length - (t + 1)) + 80 * G.m + 65,
         [Assn.list gAddr G.encode, Assn.list brOff (offsets h B), Assn.list brVerts (targets h B),
          Assn.list availA avail, Assn.list wBuf S,
          Assn.list rep (setValList ((B (W[t]'htW)).take (pos - start B (W[t]'htW))) r0 rep_t),
          Assn.list markB (repMarkArray M (W.take (t + 1)) G.n),
          Assn.list cgBuf cg0]⟩
      · obtain ⟨q, rfl⟩ : ∃ q, pos = start B (W[t]'htW) + q := ⟨pos - start B (W[t]'htW), by wr_omega⟩
        have hq : q < (B (W[t]'htW)).length := by wr_omega
        rw [Nat.add_sub_cancel_left]
        have hTq : (targets h B)[start B (W[t]'htW) + q]'(by wr_omega) = (B (W[t]'htW))[q]'hq := by
          rw [← List.getD_eq_getElem _ 0, targets_getD hbi_lt hq, List.getD_eq_getElem _ _ hq]
        have hvlt : (B (W[t]'htW))[q]'hq < G.n := hMod.2.2.1 _ hbi_lt _ (List.getElem_mem hq)
        have hrep_len : (setValList ((B (W[t]'htW)).take q) r0 rep_t).length = G.n := by
          rw [length_setValList, length_repArray]
        have hTq_lt : (targets h B)[start B (W[t]'htW) + q]'(by wr_omega) < G.n := hTq ▸ hvlt
        have hstep_eq :
            (setValList ((B (W[t]'htW)).take q) r0 rep_t).set
              ((targets h B)[start B (W[t]'htW) + q]'(by wr_omega)) r0 =
            setValList ((B (W[t]'htW)).take (start B (W[t]'htW) + q + 1 - start B (W[t]'htW))) r0 rep_t := by
          rw [hTq, show start B (W[t]'htW) + q + 1 - start B (W[t]'htW) = q + 1 by wr_omega,
            ← setValList_take_succ hq]
        sep_step
      · have hfin_rep :
            setValList ((B (W[t]'htW)).take (start B (W[t]'htW) + (B (W[t]'htW)).length - start B (W[t]'htW))) r0 rep_t =
            repArray M (W.take (t + 1)) G.n := by
          rw [Nat.add_sub_cancel_left, List.take_length, ← repArray_take_succ M G.n htW]
        exact hfin_rep
    · -- After Loop 2: `W.take S.length = W`, and now write `cgBuf`!
      rw [show W.take S.length = W from List.take_of_length_le (by wr_omega)]
      wr_set φ := branchContractMap M W
      wr_set repW := repArray M W G.n
      have hrepW_len : repW.length = G.n := length_repArray M W G.n
      have hcg_split : cg0 = [cg0.getD 0 0, cg0.getD 1 0] ++ cg0.drop 2 := by
        cases hc0 : cg0 with
        | nil => rw [hc0] at hcg0; simp at hcg0; wr_omega
        | cons a t =>
          cases ht : t with
          | nil => rw [hc0, ht] at hcg0; simp at hcg0; wr_omega
          | cons b rest => rfl
      have hg_enc : G.encode = [G.n, G.m] ++ edgeCells G.edges := graph_encode_split G
      sep_apply (congrArg (Assn.list gAddr) hg_enc)
      sep_apply (show Assn.list gAddr ([G.n, G.m] ++ edgeCells G.edges) =
        Assn.list gAddr [G.n, G.m] * Assn.list (gAddr + 2) (edgeCells G.edges) from
        Assn.list_append gAddr [G.n, G.m] (edgeCells G.edges))
      sep_apply (congrArg (Assn.list cgBuf) hcg_split)
      sep_apply (show Assn.list cgBuf ([cg0.getD 0 0, cg0.getD 1 0] ++ cg0.drop 2) =
        Assn.list cgBuf [cg0.getD 0 0, cg0.getD 1 0] * Assn.list (cgBuf + 2) (cg0.drop 2) from
        Assn.list_append cgBuf [cg0.getD 0 0, cg0.getD 1 0] (cg0.drop 2))
      sep_step -- mem[cgBuf] := n
      sep_step -- mem[cgBuf + 1] := m
      -- Loop 3: map edges `0 .. m - 1`
      wr_set esC := G.edges.map fun e => (φ e.1, φ e.2)
      have hesC_len : esC.length = G.m := by simp [esC, Graph.m]
      have hcg_d2_len : (cg0.drop 2).length = G.m + G.m := by simp [hcg0]
      have hce0 : edgeCells (esC.take 0) ++ (cg0.drop 2).drop (0 + 0) = cg0.drop 2 := by simp [edgeCells]
      sep_apply (congrArg (Assn.list (cgBuf + 2)) hce0).symm
      sep_for fun j =>
        ⟨[gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, rep, markB, cgBuf,
          G.n, 0, S.length, t_bi, t_lo, t_hi, t_r, t_pos, j], j ≤ G.m,
         65 * (G.m - j) + 10,
         [Assn.list gAddr [G.n, G.m], Assn.list (gAddr + 2) (edgeCells G.edges),
          Assn.list brOff (offsets h B), Assn.list brVerts (targets h B),
          Assn.list availA avail, Assn.list wBuf S,
          Assn.list rep repW, Assn.list markB (repMarkArray M W G.n),
          Assn.list cgBuf [G.n, G.m],
          Assn.list (cgBuf + 2) (edgeCells (esC.take j) ++ (cg0.drop 2).drop (j + j))]⟩
      · have hec_len : (edgeCells G.edges).length = G.m + G.m := length_edgeCells G.edges
        have hec_t_len : (edgeCells (esC.take j)).length = j + j := by
          rw [length_edgeCells, List.length_take_of_le (by wr_omega)]
        have hcur_len : (edgeCells (esC.take j) ++ (cg0.drop 2).drop (j + j)).length = G.m + G.m := by
          simp [hec_t_len]; wr_omega
        have he_mem : G.edges.getD j (0, 0) ∈ G.edges := by
          rw [List.getD_eq_getElem _ _ hhi]; exact List.getElem_mem hhi
        have hu_lt : (G.edges.getD j (0, 0)).1 < G.n := (hG _ he_mem).1
        have hv_lt : (G.edges.getD j (0, 0)).2 < G.n := (hG _ he_mem).2
        have hU : (edgeCells G.edges)[j + j]'(by wr_omega) = (G.edges.getD j (0, 0)).1 :=
          edgeCells_getElem_fst hhi _
        have hV : (edgeCells G.edges)[j + j + 1]'(by wr_omega) = (G.edges.getD j (0, 0)).2 :=
          edgeCells_getElem_snd hhi _
        have hru : repW[(edgeCells G.edges)[j + j]'(by wr_omega)]'(by wr_omega) = φ (G.edges.getD j (0, 0)).1 := by
          rw [← List.getD_eq_getElem repW 0, hU, repArray_getD hu_lt hWdisj]
        have hrv : repW[(edgeCells G.edges)[j + j + 1]'(by wr_omega)]'(by wr_omega) = φ (G.edges.getD j (0, 0)).2 := by
          rw [← List.getD_eq_getElem repW 0, hV, repArray_getD hv_lt hWdisj]
        have hdrop2 : (cg0.drop 2).drop (j + j) =
            (cg0.drop 2)[j + j]'(by wr_omega) :: (cg0.drop 2)[j + j + 1]'(by wr_omega) ::
              (cg0.drop 2).drop (j + 1 + (j + 1)) := by
          have hd1 : (cg0.drop 2).drop (j + j) =
              (cg0.drop 2)[j + j]'(by wr_omega) :: (cg0.drop 2).drop (j + j + 1) :=
            List.drop_eq_getElem_cons (by wr_omega)
          have hd2 : (cg0.drop 2).drop (j + j + 1) =
              (cg0.drop 2)[j + j + 1]'(by wr_omega) :: (cg0.drop 2).drop (j + j + 1 + 1) :=
            List.drop_eq_getElem_cons (by wr_omega)
          rw [hd1, hd2, show j + j + 1 + 1 = j + 1 + (j + 1) by wr_omega]
        sep_step -- mem[cgBuf + 2 + j + j] := mem[rep + mem[gAddr + 2 + j + j]]
        sep_step -- mem[cgBuf + 2 + j + j + 1] := mem[rep + mem[gAddr + 2 + j + j + 1]]
        rw [hru, hrv, hdrop2]
        have hsets :
            ((edgeCells (esC.take j) ++ (cg0.drop 2)[j + j]'(by wr_omega) ::
              (cg0.drop 2)[j + j + 1]'(by wr_omega) :: (cg0.drop 2).drop (j + 1 + (j + 1))).set
              (j + j) (φ (G.edges.getD j (0, 0)).1)).set (j + j + 1) (φ (G.edges.getD j (0, 0)).2) =
            edgeCells (esC.take (j + 1)) ++ (cg0.drop 2).drop (j + 1 + (j + 1)) := by
          rw [List.set_append, hec_t_len]
          simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
          rw [List.set_append, hec_t_len]
          simp only [show ¬ j + j + 1 < j + j by wr_omega, ↓reduceIte,
            show j + j + 1 - (j + j) = 1 by wr_omega, List.set_cons_succ, List.set_cons_zero]
          rw [show edgeCells (esC.take (j + 1)) =
            edgeCells (esC.take j) ++ [φ (G.edges.getD j (0, 0)).1, φ (G.edges.getD j (0, 0)).2]
            from edgeCells_map_take_succ hhi]
          simp [List.append_assoc]
        rw [hsets]
      · rw [show esC.take G.m = esC from List.take_of_length_le (by wr_omega),
          show (cg0.drop 2).drop (G.m + G.m) = [] from List.drop_eq_nil_of_le (by wr_omega),
          List.append_nil]
        have hg_merge : Assn.list gAddr [G.n, G.m] * Assn.list (gAddr + 2) (edgeCells G.edges) =
            Assn.list gAddr G.encode := by
          rw [hg_enc, Assn.list_append]; rfl
        have hcg_enc : (contractOnBranches G M W).encode = [G.n, G.m] ++ edgeCells esC := by
          rw [graph_encode_split]
          simp [contractOnBranches, redirectGraph, Graph.m, esC, φ]
        have hcg_merge : Assn.list cgBuf [G.n, G.m] * Assn.list (cgBuf + 2) (edgeCells esC) =
            Assn.list cgBuf (contractOnBranches G M W).encode := by
          rw [hcg_enc, Assn.list_append]; rfl
        sep_apply hg_merge
        sep_apply hcg_merge
        sep_run
    · have hWsumZ : (((W.map fun bi => (B bi).length).sum : ℕ) : ℤ) ≤ (G.n : ℤ) := Nat.cast_le.mpr hWsum
      simp only [List.drop_zero, Nat.sub_zero]; push_cast at hWsumZ ⊢; wr_linarith

/-! ## Procedure 4: `gfTryExit` (calls `gfBuildContracted`, `Wram.incBuild`, `Flow.disjointPaths`) -/

/-- Tank slice size consumed by one call to `gfTryExit`:
`incBuild` (`n + 1 + 4 * m`) plus `disjointPaths` (`flowSpace n = 14 * n + 5`). -/
def trySliceSize (n m : ℕ) : ℕ :=
  (n + 1 + (m + m) + (m + m)) + Flow.flowSpace n

/-- Try a single candidate exit subset `S` in `wBuf`: build the contracted graph, build its
incidence arrays via `Wram.incBuild`, run `Flow.disjointPaths` at target `k`, and return the
flow tag (`0` if `k` disjoint paths were written at `h + incSize`, `1` otherwise). -/
wram_def gfTryExit (buildP incP flowP : ℕ)
    (gAddr, n, m, brOff, brVerts, avail, wBuf, K, markX, markV, k, rep, markB, cgBuf, h) {
  x := buildP(gAddr, n, m, brOff, brVerts, avail, wBuf, K, rep, markB, cgBuf)
  flH := incP(cgBuf, h)
  o := h
  b := h + n + 1
  e := h + n + 1 + m + m
  nxt := flowP(o, b, e, n, markX, markB, markV, k, flH)
  res := mem[flH]
  return res
}

/-- Specification of `gfTryExit`. -/
def gfTryExitSpec (w : ℕ) : Spec (Graph × MinorModel × ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (G, M, h, X, avail, S, r) args =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ)
      (markX : ℕ) (markV : ℕ) (rep : ℕ) (markB : ℕ) (cgBuf : ℕ) (hptr : ℕ)
      (rep0 : List ℕ) (markB0 : List ℕ) (cg0 : List ℕ),
    let W := S.map (avail.getD · 0)
    ⌜args = [gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, markX, markV, X.length,
        rep, markB, cgBuf, hptr] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      (∀ v ∈ X, v < G.n) ∧
      (∀ idx ∈ S, idx < avail.length) ∧
      (∀ bi ∈ avail, bi < h) ∧
      W.Nodup ∧
      rep0.length = G.n ∧ markB0.length = G.n ∧ cg0.length = 2 + (G.m + G.m) ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧ cgBuf + 2 + (G.m + G.m) < 2 ^ w ∧
      hptr + trySliceSize G.n G.m < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list markX (setMarksList X (List.replicate G.n 0)) *
      Assn.list markV (List.replicate G.n 1) *
      Assn.list rep rep0 *
      Assn.list markB markB0 *
      Assn.list cgBuf cg0 *
      Assn.tank hptr (trySliceSize G.n G.m + r)
  post := fun (G, M, h, X, avail, S, r) args res =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ)
      (markX : ℕ) (markV : ℕ) (rep : ℕ) (markB : ℕ) (cgBuf : ℕ) (hptr : ℕ) (out : List ℕ),
    let W := S.map (avail.getD · 0)
    let incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
    ⌜args = [gAddr, G.n, G.m, brOff, brVerts, availA, wBuf, S.length, markX, markV, X.length,
        rep, markB, cgBuf, hptr] ∧
      out.length ≤ 3 * G.n + 3 ∧
      res = out.headD 0 ∧
      Flow.IsDisjointPathsAnswer (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
        (X.toFinset : Set ℕ) (branchRepSet M W : Set ℕ) X.length out⌝ *
      Assn.list gAddr G.encode *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list markX (setMarksList X (List.replicate G.n 0)) *
      Assn.list markV (List.replicate G.n 1) *
      Assn.list rep (repArray M W G.n) *
      Assn.list markB (repMarkArray M W G.n) *
      Assn.list cgBuf (contractOnBranches G M W).encode *
      Assn.block hptr incSz *
      Assn.list (hptr + incSz) out *
      Assn.block (hptr + incSz + out.length) (Flow.flowSpace G.n - out.length) *
      Assn.tank (hptr + trySliceSize G.n G.m) r

/-- Explicit step cost for one call to `gfTryExit`. -/
def gfTryExitCost (n m k K : ℕ) : ℕ :=
  (140 * n + 100 * m + 100 * K + 240) + Wram.incBuildCost n m + Flow.disjointPathsCost n m k + 140

private lemma incAssn_le_block (o : ℕ) {G : Graph} (hG : G.IsValid) :
    Wram.incAssn o (o + G.n + 1) (o + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  unfold Wram.incAssn Assn.adj
  have h1 := Assn.list_le_block (a := o) (l := offsets G.n (Wram.incNbrList G))
    (length_offsets G.n (Wram.incNbrList G))
  have h2 := Assn.list_le_block (a := o + G.n + 1) (l := targets G.n (Wram.incNbrList G))
    (Wram.length_targets_incNbrList hG)
  have h3 := Assn.list_le_block (a := o + G.n + 1 + (G.m + G.m))
    (l := targets G.n (Wram.incEidList G))
    (by rw [length_targets, Wram.start_incEidList_eq, Wram.start_incNbrList_eq hG])
  calc Assn.list o (offsets G.n (Wram.incNbrList G)) *
        Assn.list (o + G.n + 1) (targets G.n (Wram.incNbrList G)) *
        Assn.list (o + G.n + 1 + (G.m + G.m)) (targets G.n (Wram.incEidList G))
      ≤ Assn.block o (G.n + 1) *
        Assn.block (o + G.n + 1) (G.m + G.m) *
        Assn.block (o + G.n + 1 + (G.m + G.m)) (G.m + G.m) := by gcongr
    _ = Assn.block o (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
        rw [show o + G.n + 1 = o + (G.n + 1) by wr_omega, ← Assn.block_add,
          show o + (G.n + 1) + (G.m + G.m) = o + (G.n + 1 + (G.m + G.m)) by wr_omega,
          ← Assn.block_add]

theorem gfTryExit_meets {w : ℕ} {p : Program} {f buildP incP flowP : ℕ}
    (hp : p.procs[f]? = some (gfTryExit buildP incP flowP))
    (hbuild : Meets w p buildP ((gfBuildContractedSpec w).withCost fun x _ =>
      140 * x.1.n + 100 * x.1.m + 100 * x.2.2.2.2.length + 240))
    (hinc : Meets w p incP ((Wram.incBuildSpec w).withCost fun x _ => Wram.incBuildCost x.1.n x.1.m))
    (hflow : Meets w p flowP ((Flow.disjointPathsSpec w).withCost fun x _ =>
      Flow.disjointPathsCost x.G.n x.G.m x.k)) :
    Meets w p f ((gfTryExitSpec w).withCost fun x _ =>
      gfTryExitCost x.1.n x.1.m x.2.2.2.1.length x.2.2.2.2.2.1.length) := by
  sep_enter ⟨G, M, h, X, avail, S, r⟩ with hG hMod hMnd hXlt hSlt havail hWnd hrep0 hmarkB0 hcg0 hgfit hcgfit hhpfit
  wr_set W := S.map (avail.getD · 0)
  wr_set C := contractOnBranches G M W
  have hWlt : ∀ bi ∈ W, bi < h := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨idx, hidx, rfl⟩
    have hlt := hSlt idx hidx
    rw [List.getD_eq_getElem _ _ hlt]
    exact havail _ (List.getElem_mem hlt)
  have hCvalid : C.IsValid := contractOnBranches_isValid hG hMod hWlt
  have hCn : C.n = G.n := rfl
  have hCm : C.m = G.m := by simp [C, contractOnBranches, redirectGraph, Graph.m]
  have hrep_lt : ∀ bi ∈ W, (M.branch.getD bi []).headD 0 < G.n := by
    intro bi hbi
    have hne : M.branch.getD bi [] ≠ [] := by
      intro hnil
      rcases (hMod.2.2.2.1 bi (hWlt bi hbi)).nonempty with ⟨⟨v, hv⟩⟩
      change v ∈ M.branch.getD bi [] at hv; rw [hnil] at hv; exact List.not_mem_nil hv
    cases hl : M.branch.getD bi [] with
    | nil => exact absurd hl hne
    | cons a t =>
      have hmem : a ∈ M.branchSet bi := by
        unfold MinorModel.branchSet; rw [Set.mem_ofPred_eq, hl]; exact List.mem_cons_self ..
      exact hMod.2.2.1 bi (hWlt bi hbi) a hmem
  -- Call `buildP`
  sep_step from (G, M, h, avail, S)
  -- Call `incP(cgBuf, hptr)` on `C`
  have htank_eq : trySliceSize G.n G.m + r =
      (C.n + 1 + (C.m + C.m) + (C.m + C.m)) + (Flow.flowSpace C.n + r) := by
    unfold trySliceSize; rw [hCn, hCm]; wr_omega
  sep_apply (congrArg (Assn.tank hptr) htank_eq)
  sep_step from (C, Flow.flowSpace C.n + r)
  -- Compute `o, b, e`
  sep_step; sep_step; sep_step
  -- Call `flowP`
  let fi : Flow.FlowInput :=
    ⟨C, setMarksList X (List.replicate G.n 0), repMarkArray M W G.n, List.replicate G.n 1, X.length, r⟩
  have hflH_eq : hptr + C.n + 1 + (C.m + C.m) + (C.m + C.m) =
      hptr + (C.n + 1 + (C.m + C.m) + (C.m + C.m)) := by wr_omega
  have hfi_mA : fi.markA.length = fi.G.n := by
    dsimp only [fi]; rw [length_setMarksList, List.length_replicate, hCn]
  have hfi_mB : fi.markB.length = fi.G.n := by
    dsimp only [fi]; rw [length_repMarkArray, hCn]
  have hfi_mV : fi.markV.length = fi.G.n := by
    dsimp only [fi]; rw [List.length_replicate, hCn]
  have hflH_fit : flH + Flow.flowSpace fi.G.n < 2 ^ w := by
    dsimp only [fi]; unfold trySliceSize at hhpfit; rw [hflH, hCn, hCm]; wr_omega
  sep_apply (congrArg (fun a => Assn.tank a (Flow.flowSpace C.n + r)) hflH_eq).symm
  sep_step from fi
  -- `out` is nonempty because `IsDisjointPathsAnswer` produces `0 :: ...` or `1 :: ...`.
  have hout_ne : out ≠ [] := by
    rcases h_3 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> exact List.cons_ne_nil _ _
  have hout_pos : 0 < out.length := List.length_pos_of_ne_nil hout_ne
  sep_step -- res := mem[flH]
  have hres_eq : out[0]'hout_pos = out.headD 0 := by
    cases out with
    | nil => exact absurd rfl hout_ne
    | cons a t => rfl
  -- Collapse `incAssn` to `Assn.block hptr incSz`
  sep_apply (incAssn_le_block hptr hCvalid)
  -- Rewrite `markSet`s in `IsDisjointPathsAnswer`
  have hmsV : Flow.markSet (List.replicate G.n 1) = (Finset.range G.n : Set ℕ) :=
    Flow.markSet_replicate_one G.n
  have hmsX : Flow.markSet (setMarksList X (List.replicate G.n 0)) = (X.toFinset : Set ℕ) :=
    markSet_setMarksList_zero hXlt
  have hmsB : Flow.markSet (repMarkArray M W G.n) = (branchRepSet M W : Set ℕ) :=
    markSet_repMarkArray hrep_lt
  change Flow.IsDisjointPathsAnswer C (Flow.markSet (List.replicate G.n 1))
    (Flow.markSet (setMarksList X (List.replicate G.n 0)))
    (Flow.markSet (repMarkArray M W G.n)) X.length out at h_3
  rw [hmsV, hmsX, hmsB] at h_3
  have htank_end : hptr + C.n + 1 + (C.m + C.m) + (C.m + C.m) + Flow.flowSpace C.n =
      hptr + trySliceSize G.n G.m := by
    unfold trySliceSize; rw [hCn, hCm]; wr_omega
  dsimp only [fi] at h_2 hnxt ⊢
  rw [hCn] at h_2 hnxt
  rw [hCn, hCm] at hflH_eq htank_end hflH
  have hcost_eq : Wram.incBuildCost C.n C.m = Wram.incBuildCost G.n G.m := by rw [hCn, hCm]
  have hflow_cost : Flow.disjointPathsCost C.n C.m X.length = Flow.disjointPathsCost G.n G.m X.length := by
    rw [hCn, hCm]
  sep_run
  · unfold gfTryExitCost; rw [hcost_eq, hflow_cost]; push_cast; wr_omega

/-! ## Procedure 5: Subset search `gfFindWitness` over the pre-written subset table -/

/-- Try each candidate subset `0 .. numSub - 1` stored contiguously in `subTbl` (stride `K`),
stopping on the first subset where `gfTryExit` returns `0` (`k` disjoint paths).
Writes the winning subset index `winIdx` into `outMeta[0]` and its flow buffer address `winFlow`
into `outMeta[1]`, and returns `curH` (the updated tank pointer). -/
wram_def gfFindWitness (tryP : ℕ)
    (gAddr, n, m, brOff, brVerts, avail, subTbl, numSub, K, markX, markV, k, rep, markB, cgBuf, h, outMeta) {
  found := 0
  winIdx := 0
  winFlow := 0
  curH := h
  incSz := n + 1 + m + m + m + m
  slSz := incSz + 14 * n + 5
  for idx in 0 .. numSub {
    if found == 0 {
      res := tryP(gAddr, n, m, brOff, brVerts, avail, subTbl + idx * K, K,
        markX, markV, k, rep, markB, cgBuf, curH)
      if res == 0 {
        found := 1
        winIdx := idx
        winFlow := curH + incSz
      }
      curH := curH + slSz
    }
  }
  mem[outMeta] := winIdx
  mem[outMeta + 1] := winFlow
  return curH
}

/-- Explicit step cost for `gfFindWitness`. -/
def gfFindWitnessCost (n m k δ : ℕ) : ℕ :=
  let numSub := (subsetsOfSize (2 * k + δ) (k + δ)).length
  numSub * (gfTryExitCost n m k (k + δ) + 80) + 140

private lemma subsetsOfSize_nonempty (n r : ℕ) (hr : r ≤ n) :
    0 < (subsetsOfSize n r).length := by
  have hmem : List.range r ∈ subsetsOfSize n r := by
    rw [mem_subsetsOfSize_iff]
    refine ⟨List.length_range, ?_, fun x hx => by have := List.mem_range.mp hx; wr_omega⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    exact hij
  exact List.length_pos_of_mem hmem

private lemma flatten_split_at {L : List (List ℕ)} {K idx : ℕ}
    (hK : ∀ s ∈ L, s.length = K) (hidx : idx < L.length) :
    L.flatten = (L.take idx).flatten ++ L[idx] ++ (L.drop (idx + 1)).flatten ∧
      (L.take idx).flatten.length = idx * K := by
  have hsplit : L = L.take idx ++ L[idx] :: L.drop (idx + 1) := by
    have h1 : L = L.take idx ++ L.drop idx := (List.take_append_drop idx L).symm
    have h2 : L.drop idx = L[idx] :: L.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    rw [h2] at h1; exact h1
  have hflat : L.flatten = (L.take idx).flatten ++ L[idx] ++ (L.drop (idx + 1)).flatten := by
    conv_lhs => rw [hsplit]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc]
  have hlen : (L.take idx).flatten.length = idx * K := by
    rw [List.length_flatten]
    have hmap : (L.take idx).map List.length = List.replicate idx K := by
      apply List.ext_getElem
      · simp; wr_omega
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        exact hK _ (List.mem_of_mem_take (List.getElem_mem _))
    rw [hmap, List.sum_replicate, smul_eq_mul]
  exact ⟨hflat, hlen⟩

private noncomputable def hasExit (G : Graph) (M : MinorModel) (X avail : List ℕ) (S : List ℕ) : Prop :=
  let W := S.map (avail.getD · 0)
  (contractOnBranches G M W).HasDisjointPaths X.toFinset (branchRepSet M W) X.length

private noncomputable def firstWinOpt (G : Graph) (M : MinorModel) (X avail : List ℕ)
    (subs : List (List ℕ)) : ℕ → Option ℕ
  | 0 => none
  | idx + 1 =>
    match firstWinOpt G M X avail subs idx with
    | some j => some j
    | none =>
      letI := Classical.dec (hasExit G M X avail (subs.getD idx []))
      if hasExit G M X avail (subs.getD idx []) then some idx else none

private lemma firstWinOpt_lt {G : Graph} {M : MinorModel} {X avail : List ℕ}
    {subs : List (List ℕ)} {idx j : ℕ} (h : firstWinOpt G M X avail subs idx = some j) :
    j < idx := by
  induction idx with
  | zero => simp [firstWinOpt] at h
  | succ idx ih =>
    unfold firstWinOpt at h
    cases hprev : firstWinOpt G M X avail subs idx with
    | some j' =>
      rw [hprev] at h; injection h with hEq; subst hEq
      exact Nat.lt_succ_of_lt (ih hprev)
    | none =>
      rw [hprev] at h
      dsimp only at h
      split_ifs at h
      injection h with hEq; subst hEq; exact Nat.lt_succ_self idx

private lemma firstWinOpt_none_forall {G : Graph} {M : MinorModel} {X avail : List ℕ}
    {subs : List (List ℕ)} {idx : ℕ} (h : firstWinOpt G M X avail subs idx = none) :
    ∀ j < idx, ¬ hasExit G M X avail (subs.getD j []) := by
  induction idx with
  | zero => intro j hj; wr_omega
  | succ idx ih =>
    unfold firstWinOpt at h
    cases hprev : firstWinOpt G M X avail subs idx with
    | some j' => rw [hprev] at h; cases h
    | none =>
      rw [hprev] at h; dsimp only at h
      split_ifs at h with hex
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ih hprev j hlt
      · exact hex

private lemma availPrefix_nodup (M : MinorModel) (X : Finset ℕ) (h' h : ℕ) :
    (availPrefix M X h' h).Nodup :=
  (List.Nodup.filter _ List.nodup_range).take

private lemma availPrefix_mem_lt {M : MinorModel} {X : Finset ℕ} {h' h bi : ℕ}
    (hbi : bi ∈ availPrefix M X h' h) :
    bi < h ∧ Disjoint (M.branch.getD bi []).toFinset X := by
  have hf := List.mem_filter.mp (List.mem_of_mem_take hbi)
  exact ⟨List.mem_range.mp hf.1, of_decide_eq_true hf.2⟩

private lemma exists_subset_hasExit {G : Graph} (hG : G.IsValid)
    {X : List ℕ} (hXnd : X.Nodup) (hXlt : ∀ v ∈ X, v < G.n) {δ h : ℕ}
    (hh : 3 * X.length + δ ≤ h) {M : MinorModel} (hM : IsWellLinkedClique G X.toFinset h M) :
    let avail := availPrefix M X.toFinset (2 * X.length + δ) h
    let subs := subsetsOfSize (2 * X.length + δ) (X.length + δ)
    ∃ j < subs.length, hasExit G M X avail (subs.getD j []) := by
  intro avail subs
  have hXcard : X.toFinset.card = X.length := List.toFinset_card_of_nodup hXnd
  have hXsub : X.toFinset ⊆ Finset.range G.n := fun v hv =>
    Finset.mem_range.mpr (hXlt v (List.mem_toFinset.mp hv))
  obtain ⟨W, hWnd, hWlen, hWsub, hWpaths⟩ :=
    kps_lemma_8_1_witnessingClique hG hXsub (by rw [hXcard]; exact hh) hM
  rw [hXcard] at hWlen hWsub hWpaths
  have havail_nd : avail.Nodup := availPrefix_nodup M X.toFinset (2 * X.length + δ) h
  -- Every `bi ∈ W` appears at a unique index `< avail.length` in `avail`.
  have hW_in_avail : ∀ bi ∈ W, bi ∈ avail := hWsub
  let idxs : List ℕ := W.map fun bi => avail.idxOf bi
  have hidxs_len : idxs.length = X.length + δ := by simp [idxs, hWlen]
  have hidxs_lt : ∀ idx ∈ idxs, idx < 2 * X.length + δ := by
    intro idx hidx
    rcases List.mem_map.mp hidx with ⟨bi, hbi, rfl⟩
    have hlt1 : avail.idxOf bi < avail.length := List.idxOf_lt_length_of_mem (hW_in_avail bi hbi)
    have hlen_le : avail.length ≤ 2 * X.length + δ := List.length_take_le ..
    wr_omega
  have hidxs_nd : idxs.Nodup := by
    refine List.Nodup.map_on ?_ hWnd
    intro a ha b hb heq
    have ha' := hW_in_avail a ha
    have hb' := hW_in_avail b hb
    have hltA : avail.idxOf a < avail.length := List.idxOf_lt_length_of_mem ha'
    have hltB : avail.idxOf b < avail.length := List.idxOf_lt_length_of_mem hb'
    have h1 : avail[avail.idxOf a]'hltA = a := List.getElem_idxOf hltA
    have h2 : avail[avail.idxOf b]'hltB = b := List.getElem_idxOf hltB
    rw [← h1, ← h2]
    congr 1
  obtain ⟨s, hs_mem, hs_fin⟩ := exists_mem_subsetsOfSize_toFinset_eq hidxs_nd hidxs_len hidxs_lt
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs_mem
  refine ⟨j, hj, ?_⟩
  unfold hasExit
  rw [List.getD_eq_getElem _ _ hj]
  dsimp only
  wr_set W' := subs[j].map (avail.getD · 0)
  have hW'_fin : W'.toFinset = W.toFinset := by
    ext bi
    simp only [W', List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨idx, hidx, rfl⟩
      have hidx_in : idx ∈ idxs := List.mem_toFinset.mp (hs_fin ▸ List.mem_toFinset.mpr hidx)
      rcases List.mem_map.mp hidx_in with ⟨b, hbW, rfl⟩
      have hltB : avail.idxOf b < avail.length := List.idxOf_lt_length_of_mem (hW_in_avail b hbW)
      rw [List.getD_eq_getElem _ _ hltB, List.getElem_idxOf hltB]
      exact hbW
    · intro hbiW
      have hidx_in : avail.idxOf bi ∈ subs[j] :=
        List.mem_toFinset.mp (hs_fin.symm ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨bi, hbiW, rfl⟩))
      have hltB : avail.idxOf bi < avail.length := List.idxOf_lt_length_of_mem (hW_in_avail bi hbiW)
      exact ⟨avail.idxOf bi, hidx_in, by rw [List.getD_eq_getElem _ _ hltB, List.getElem_idxOf hltB]⟩
  have hW_disj : ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      Disjoint (M.branch.getD a []).toFinset (M.branch.getD b []).toFinset := by
    intro a ha b hb hne
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact Set.disjoint_left.mp
      (hM.1.2.2.2.2.1 a (availPrefix_mem_lt (hW_in_avail a ha)).1
        b (availPrefix_mem_lt (hW_in_avail b hb)).1 hne)
      (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  rw [← contractOnBranches_eq_of_toFinset_eq hW'_fin.symm hW_disj,
    ← branchRepSet_eq_of_toFinset_eq hW'_fin.symm]
  exact hWpaths

/-- Specification of `gfFindWitness`. -/
def gfFindWitnessSpec (w : ℕ) : Spec (Graph × MinorModel × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (G, M, h, X, δ, r) args =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (subTbl : ℕ)
      (markX : ℕ) (markV : ℕ) (rep : ℕ) (markB : ℕ) (cgBuf : ℕ) (hptr : ℕ) (outMeta : ℕ)
      (rep0 : List ℕ) (markB0 : List ℕ) (cg0 : List ℕ),
    let k := X.length
    let K := k + δ
    let subs := subsetsOfSize (2 * k + δ) K
    let avail := availPrefix M X.toFinset (2 * k + δ) h
    ⌜args = [gAddr, G.n, G.m, brOff, brVerts, availA, subTbl, subs.length, K,
        markX, markV, k, rep, markB, cgBuf, hptr, outMeta] ∧
      G.IsValid ∧ X.Nodup ∧ (∀ v ∈ X, v < G.n) ∧
      3 * k + δ ≤ h ∧ IsWellLinkedClique G X.toFinset h M ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      avail.length = 2 * k + δ ∧
      rep0.length = G.n ∧ markB0.length = G.n ∧ cg0.length = 2 + (G.m + G.m) ∧
      gAddr + 2 + (G.m + G.m) < 2 ^ w ∧
      cgBuf + 2 + (G.m + G.m) < 2 ^ w ∧
      subTbl + subs.length * K < 2 ^ w ∧
      hptr + subs.length * trySliceSize G.n G.m < 2 ^ w ∧
      outMeta + 2 < 2 ^ w⌝ *
      Assn.list gAddr G.encode *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list subTbl subs.flatten *
      Assn.list markX (setMarksList X (List.replicate G.n 0)) *
      Assn.list markV (List.replicate G.n 1) *
      Assn.list rep rep0 *
      Assn.list markB markB0 *
      Assn.list cgBuf cg0 *
      Assn.tank hptr (subs.length * trySliceSize G.n G.m + r) *
      Assn.block outMeta 2
  post := fun (G, M, h, X, δ, r) args curH =>
    ⨆ (gAddr : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (subTbl : ℕ)
      (markX : ℕ) (markV : ℕ) (rep : ℕ) (markB : ℕ) (cgBuf : ℕ) (hptr : ℕ) (outMeta : ℕ)
      (winIdx : ℕ) (winOut : List ℕ) (ps : List Path),
    let k := X.length
    let K := k + δ
    let subs := subsetsOfSize (2 * k + δ) K
    let avail := availPrefix M X.toFinset (2 * k + δ) h
    let slSz := trySliceSize G.n G.m
    let incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
    let winFlow := hptr + winIdx * slSz + incSz
    let W := (subs.getD winIdx []).map (avail.getD · 0)
    ⌜args = [gAddr, G.n, G.m, brOff, brVerts, availA, subTbl, subs.length, K,
        markX, markV, k, rep, markB, cgBuf, hptr, outMeta] ∧
      winIdx < subs.length ∧
      curH = hptr + (winIdx + 1) * slSz ∧
      winOut.length ≤ 3 * G.n + 3 ∧
      ps.length = k ∧
      Flow.IsDisjointABPaths (contractOnBranches G M W) (Finset.range G.n : Set ℕ)
        (X.toFinset : Set ℕ) (branchRepSet M W : Set ℕ) ps ∧
      winOut = 0 :: ps.length :: ps.flatMap Path.encode⌝ *
      Assn.list gAddr G.encode *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list subTbl subs.flatten *
      Assn.list markX (setMarksList X (List.replicate G.n 0)) *
      Assn.list markV (List.replicate G.n 1) *
      Assn.block rep G.n *
      Assn.block markB G.n *
      Assn.block cgBuf (2 + (G.m + G.m)) *
      Assn.block hptr (winIdx * slSz + incSz) *
      Assn.list winFlow winOut *
      Assn.block (winFlow + winOut.length) (Flow.flowSpace G.n - winOut.length) *
      Assn.tank curH ((subs.length - (winIdx + 1)) * slSz + r) *
      Assn.list outMeta [winIdx, winFlow]

private lemma isDisjointPathsAnswer_iff_hasExit {G : Graph} (hG : G.IsValid)
    {M : MinorModel} {h : ℕ} (hMod : M.IsModel (completeGraph h) G)
    {X : List ℕ} (hXlt : ∀ v ∈ X, v < G.n)
    {avail S : List ℕ} (hSlt : ∀ idx ∈ S, idx < avail.length) (havail : ∀ bi ∈ avail, bi < h)
    {out : List ℕ}
    (hans : Flow.IsDisjointPathsAnswer (contractOnBranches G M (S.map (avail.getD · 0)))
      (Finset.range G.n : Set ℕ) (X.toFinset : Set ℕ)
      (branchRepSet M (S.map (avail.getD · 0)) : Set ℕ) X.length out) :
    (out.headD 0 = 0 →
      hasExit G M X avail S ∧
      ∃ ps : List Path,
        Flow.IsDisjointABPaths (contractOnBranches G M (S.map (avail.getD · 0)))
          (Finset.range G.n : Set ℕ) (X.toFinset : Set ℕ)
          (branchRepSet M (S.map (avail.getD · 0)) : Set ℕ) ps ∧
        ps.length = X.length ∧ out = 0 :: ps.length :: ps.flatMap Path.encode) ∧
    (out.headD 0 ≠ 0 → ¬ hasExit G M X avail S) := by
  wr_set W := S.map (avail.getD · 0)
  wr_set C := contractOnBranches G M W
  have hWlt : ∀ bi ∈ W, bi < h := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨idx, hidx, rfl⟩
    have hlt := hSlt idx hidx
    rw [List.getD_eq_getElem _ _ hlt]
    exact havail _ (List.getElem_mem hlt)
  have hCvalid : C.IsValid := contractOnBranches_isValid hG hMod hWlt
  have hCn : C.n = G.n := rfl
  have hXsub : X.toFinset ⊆ Finset.range C.n := fun v hv =>
    Finset.mem_range.mpr (hXlt v (List.mem_toFinset.mp hv))
  have hZsub : branchRepSet M W ⊆ Finset.range C.n := by
    intro v hv
    rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨bi, hbi, rfl⟩
    have hne : M.branch.getD bi [] ≠ [] := by
      intro hnil
      rcases (hMod.2.2.2.1 bi (hWlt bi hbi)).nonempty with ⟨⟨z, hz⟩⟩
      change z ∈ M.branch.getD bi [] at hz; rw [hnil] at hz; exact List.not_mem_nil hz
    cases hl : M.branch.getD bi [] with
    | nil => exact absurd hl hne
    | cons a t =>
      have hmem : a ∈ M.branchSet bi := by
        unfold MinorModel.branchSet; rw [Set.mem_ofPred_eq, hl]; exact List.mem_cons_self ..
      exact Finset.mem_range.mpr (hMod.2.2.1 bi (hWlt bi hbi) a hmem)
  have hm := Flow.isDisjointPathsAnswer_minCut_ordered hCvalid hXsub hZsub hans
  constructor
  · intro h0
    rcases hm with ⟨hPaths, _, ps, hps, hplen, hout⟩ | ⟨S', A', _, _, _, _, _, _, _, _, hout⟩
    · exact ⟨hPaths, ps, hps, hplen, hout⟩
    · rw [hout] at h0; simp at h0
  · intro hne
    rcases hm with ⟨_, _, _, _, _, hout⟩ | ⟨S', _, _, _, hSlt', hcard, _, _, _, _, _⟩
    · rw [hout] at hne; exact absurd rfl hne
    · intro hPaths
      have hle := (C.hasDisjointPaths_iff_le_minCut hCvalid hXsub hZsub).mp hPaths
      wr_omega

private noncomputable def gfTankState (G : Graph) (M : MinorModel) (X avail : List ℕ)
    (subs : List (List ℕ)) (hptr r idx : ℕ) : Assn :=
  let incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  let slSz := trySliceSize G.n G.m
  match firstWinOpt G M X avail subs idx with
  | none =>
      Assn.block hptr (idx * slSz) *
      Assn.tank (hptr + idx * slSz) ((subs.length - idx) * slSz + r)
  | some j =>
      ⨆ (winOut : List ℕ) (ps : List Path),
        ⌜winOut.length ≤ 3 * G.n + 3 ∧
          ps.length = X.length ∧
          Flow.IsDisjointABPaths (contractOnBranches G M ((subs.getD j []).map (avail.getD · 0)))
            (Finset.range G.n : Set ℕ) (X.toFinset : Set ℕ)
            (branchRepSet M ((subs.getD j []).map (avail.getD · 0)) : Set ℕ) ps ∧
          winOut = 0 :: ps.length :: ps.flatMap Path.encode⌝ *
        Assn.block hptr (j * slSz + incSz) *
        Assn.list (hptr + j * slSz + incSz) winOut *
        Assn.block (hptr + j * slSz + incSz + winOut.length) (Flow.flowSpace G.n - winOut.length) *
        Assn.tank (hptr + (j + 1) * slSz) ((subs.length - (j + 1)) * slSz + r)

theorem gfFindWitness_meets {w : ℕ} (hw : 14 < 2 ^ w) {p : Program} {f tryP : ℕ}
    (hp : p.procs[f]? = some (gfFindWitness tryP))
    (htry : Meets w p tryP ((gfTryExitSpec w).withCost fun x _ =>
      gfTryExitCost x.1.n x.1.m x.2.2.2.1.length x.2.2.2.2.2.1.length)) :
    Meets w p f ((gfFindWitnessSpec w).withCost fun x _ =>
      gfFindWitnessCost x.1.n x.1.m x.2.2.2.1.length x.2.2.2.2.1) := by
  sep_enter ⟨G, M, h, X, δ, r⟩ with hG hXnd hXlt hh hM hMnd havail_len hrep0 hmarkB0 hcg0 hgfit hcgfit hsubfit hhpfit houtfit
  have hMod : M.IsModel (completeGraph h) G := hM.1
  wr_set k := X.length
  wr_set K := k + δ
  wr_set subs := subsetsOfSize (2 * k + δ) K
  wr_set avail := availPrefix M X.toFinset (2 * k + δ) h
  wr_set incSz := G.n + 1 + (G.m + G.m) + (G.m + G.m)
  wr_set slSz := trySliceSize G.n G.m
  have hsubs_pos : 0 < subs.length := subsetsOfSize_nonempty (2 * k + δ) K (by wr_omega)
  have hslSz_pos : 0 < slSz := by unfold slSz trySliceSize Flow.flowSpace; wr_omega
  have hslSz_eq : incSz + 14 * G.n + 5 = slSz := by
    unfold incSz slSz trySliceSize Flow.flowSpace; wr_omega
  have hsubs_len_K : ∀ s ∈ subs, s.length = K := fun s hs => (mem_subsetsOfSize_iff.mp hs).1
  have hsubs_lt : ∀ s ∈ subs, ∀ idx ∈ s, idx < avail.length := fun s hs idx hidx => by
    have := (mem_subsetsOfSize_iff.mp hs).2.2 idx hidx; wr_omega
  have havail_lt : ∀ bi ∈ avail, bi < h := fun bi hbi => (availPrefix_mem_lt hbi).1
  have havail_nd : avail.Nodup := availPrefix_nodup M X.toFinset (2 * k + δ) h
  have hslSz_fit : slSz < 2 ^ w := by
    have h1 : slSz ≤ subs.length * slSz := Nat.le_mul_of_pos_left slSz hsubs_pos
    wr_omega
  have hincSz_fit : incSz < 2 ^ w := by unfold incSz slSz trySliceSize Flow.flowSpace at *; wr_omega
  -- 6 initialization steps
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hinc_eq : incSz_1 = incSz := by unfold incSz; wr_omega
  have hsl_eq : slSz_1 = slSz := by rw [hinc_eq] at hslSz_1; rw [hslSz_1]; exact hslSz_eq
  subst hinc_eq; subst hsl_eq
  have hts0 : gfTankState G M X avail subs hptr r 0 = Assn.tank hptr (subs.length * slSz + r) := by
    simp [gfTankState, firstWinOpt, Assn.block_zero]; rfl
  sep_apply hts0.symm
  sep_for (fun idx (st : ℕ × List ℕ × List ℕ × List ℕ) =>
    let fw := firstWinOpt G M X avail subs idx
    let foundV := if fw.isSome then 1 else 0
    let winIdxV := fw.getD 0
    let winFlowV := match fw with | none => 0 | some j => hptr + j * slSz + incSz
    let curHV := match fw with | none => hptr + idx * slSz | some j => hptr + (j + 1) * slSz
    let resV := st.1
    let repL := st.2.1
    let markBL := st.2.2.1
    let cgL := st.2.2.2
    ⟨[gAddr, G.n, G.m, brOff, brVerts, availA, subTbl, subs.length, K,
      markX, markV, k, rep, markB, cgBuf, hptr, outMeta,
      foundV, winIdxV, winFlowV, curHV, incSz, slSz, idx, resV],
     idx ≤ subs.length ∧ repL.length = G.n ∧ markBL.length = G.n ∧ cgL.length = 2 + (G.m + G.m),
     (subs.length - idx) * (gfTryExitCost G.n G.m k K + 60) + 40,
     [Assn.list gAddr G.encode,
      Assn.list brOff (offsets h fun i => M.branch.getD i []),
      Assn.list brVerts (targets h fun i => M.branch.getD i []),
      Assn.list availA avail,
      Assn.list subTbl subs.flatten,
      Assn.list markX (setMarksList X (List.replicate G.n 0)),
      Assn.list markV (List.replicate G.n 1),
      Assn.list rep repL, Assn.list markB markBL, Assn.list cgBuf cgL,
      gfTankState G M X avail subs hptr r idx, Assn.block outMeta 2]⟩) with ⟨t_res, repL, markBL, cgL⟩
  · dsimp only
    have hidx_le := hinv
    have hrepL := hinv_1
    have hmarkBL := hinv_2
    have hcgL := hinv_3
    cases hfw : firstWinOpt G M X avail subs idx with
    | some j =>
      -- Already found at `j < idx`: `found = 1`, skip `if found == 0`!
      have hfw_next : firstWinOpt G M X avail subs (idx + 1) = some j := by
        unfold firstWinOpt; rw [hfw]
      have hts_eq : gfTankState G M X avail subs hptr r (idx + 1) =
          gfTankState G M X avail subs hptr r idx := by
        simp only [gfTankState, hfw, hfw_next]
      sep_step
      · simp at hcond
      · simp only [hfw_next, Option.isSome_some, ↓reduceIte, Option.getD_some]
        rw [hts_eq]
        sep_run
    | none =>
      -- Not found yet: `found = 0`, run `tryP` on `subs[idx]`!
      sep_step
      · -- Split `subs.flatten` around `subs[idx]`
        obtain ⟨hflat, hpref_len⟩ := flatten_split_at hsubs_len_K hhi
        wr_set S := subs[idx]'hhi
        have hS_len : S.length = K := hsubs_len_K S (List.getElem_mem hhi)
        have hS_pw : S.Pairwise (· < ·) := (mem_subsetsOfSize_iff.mp (List.getElem_mem hhi)).2.1
        have hS_nd : S.Nodup := hS_pw.imp fun h => Nat.ne_of_lt h
        have hS_lt : ∀ i ∈ S, i < avail.length := hsubs_lt S (List.getElem_mem hhi)
        have hW_nd : (S.map (avail.getD · 0)).Nodup := by
          refine List.Nodup.map_on ?_ hS_nd
          intro a ha b hb heq
          have ha' := hS_lt a ha
          have hb' := hS_lt b hb
          rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at heq
          exact (List.Nodup.getElem_inj_iff havail_nd).mp heq
        have hsub_split : Assn.list subTbl subs.flatten =
            Assn.list subTbl (subs.take idx).flatten *
            Assn.list (subTbl + idx * K) S *
            Assn.list (subTbl + idx * K + K) (subs.drop (idx + 1)).flatten := by
          rw [hflat, Assn.list_append, Assn.list_append, List.length_append, hpref_len, hS_len,
            Nat.add_assoc]
        have hts_cur : gfTankState G M X avail subs hptr r idx =
            Assn.block hptr (idx * slSz) *
            Assn.tank (hptr + idx * slSz) (slSz + ((subs.length - (idx + 1)) * slSz + r)) := by
          simp only [gfTankState, hfw]
          congr 2
          have hsub_eq : subs.length - idx = 1 + (subs.length - (idx + 1)) := by wr_omega
          rw [hsub_eq, Nat.add_mul, Nat.one_mul]; dsimp only [slSz]; wr_omega
        sep_apply hsub_split
        sep_apply hts_cur
        have hidxK_fit : subTbl + idx * K < 2 ^ w := by
          have h1 : idx * K ≤ subs.length * K := Nat.mul_le_mul_right K (by wr_omega)
          wr_omega
        have hcurH_fit : hptr + idx * slSz + slSz < 2 ^ w := by
          have h1 : (idx + 1) * slSz ≤ subs.length * slSz := Nat.mul_le_mul_right slSz (by wr_omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; wr_omega
        sep_step from (G, M, h, X, avail, S, (subs.length - (idx + 1)) * slSz + r)
        sep_apply hsub_split.symm
        have hrep_len' : (repArray M (S.map (avail.getD · 0)) G.n).length = G.n :=
          length_repArray M (S.map (avail.getD · 0)) G.n
        have hmb_len' : (repMarkArray M (S.map (avail.getD · 0)) G.n).length = G.n :=
          length_repMarkArray M (S.map (avail.getD · 0)) G.n
        have hcg_len' : (contractOnBranches G M (S.map (avail.getD · 0))).encode.length = 2 + (G.m + G.m) := by
          rw [graph_encode_split, List.length_append, length_edgeCells]
          simp [contractOnBranches, redirectGraph, Graph.m]
        have hiff := isDisjointPathsAnswer_iff_hasExit hG hM.1 hXlt hS_lt havail_lt h_3
        have hcost_step : gfTryExitCost G.n G.m X.length S.length = gfTryExitCost G.n G.m k K := by
          rw [hS_len]
        -- Branch on `if res == 0`
        sep_step
        · -- `res = 0`: found witnessing clique at `idx`!
          have hres0 : out.headD 0 = 0 := hcond_1
          obtain ⟨hex, ps', hps', hplen', hout_eq⟩ := hiff.1 hres0
          have hfw_next : firstWinOpt G M X avail subs (idx + 1) = some idx := by
            unfold firstWinOpt; rw [hfw]; dsimp only
            rw [List.getD_eq_getElem _ _ hhi]
            split_ifs with h_ex
            · rfl
            · exact absurd hex h_ex
          sep_step; sep_step; sep_step; sep_step
          sep_apply (Assn.block_add hptr (idx * slSz) incSz).symm
          have hcur_next : hptr + idx * slSz + slSz = hptr + (idx + 1) * slSz := by
            rw [Nat.add_mul, Nat.one_mul]; wr_omega
          rw [hcur_next]
          have hts_next :
              Assn.block hptr (idx * slSz + incSz) *
              Assn.list (hptr + idx * slSz + incSz) out *
              Assn.block (hptr + idx * slSz + incSz + out.length) (Flow.flowSpace G.n - out.length) *
              Assn.tank (hptr + (idx + 1) * slSz) ((subs.length - (idx + 1)) * slSz + r) ≤
              gfTankState G M X avail subs hptr r (idx + 1) := by
            simp only [gfTankState, hfw_next]
            refine le_trans ?_ (le_iSup _ out)
            refine le_trans ?_ (le_iSup _ ps')
            rw [List.getD_eq_getElem _ _ hhi]
            have hp1 :
                (⌜out.length ≤ 3 * G.n + 3 ∧ ps'.length = k ∧
                  Flow.IsDisjointABPaths (contractOnBranches G M (S.map (avail.getD · 0)))
                    (Finset.range G.n : Set ℕ) (X.toFinset : Set ℕ)
                    (branchRepSet M (S.map (avail.getD · 0)) : Set ℕ) ps' ∧
                  out = 0 :: ps'.length :: ps'.flatMap Path.encode⌝ : Assn) = 1 := by
              have hpure : out.length ≤ 3 * G.n + 3 ∧ ps'.length = k ∧
                  Flow.IsDisjointABPaths (contractOnBranches G M (S.map (avail.getD · 0)))
                    (Finset.range G.n : Set ℕ) (X.toFinset : Set ℕ)
                    (branchRepSet M (S.map (avail.getD · 0)) : Set ℕ) ps' ∧
                  out = 0 :: ps'.length :: ps'.flatMap Path.encode := ⟨h_1, hplen', hps', hout_eq⟩
              rw [eq_true hpure]; simp
            change _ ≤ _ * _ * _ * _ * _
            rw [hp1, one_mul]
          sep_apply hts_next
          simp only [hfw_next, Option.isSome_some, ↓reduceIte, Option.getD_some]
          sep_run
        · -- `res ≠ 0`: no exit at `idx`, advance `curH := curH + slSz`
          have hres_ne : out.headD 0 ≠ 0 := hcond_1
          have hnex : ¬ hasExit G M X avail S := hiff.2 hres_ne
          have hfw_next : firstWinOpt G M X avail subs (idx + 1) = none := by
            unfold firstWinOpt; rw [hfw]; dsimp only
            rw [List.getD_eq_getElem _ _ hhi]
            split_ifs with h_ex
            · exact absurd h_ex hnex
            · rfl
          sep_step
          sep_apply (Assn.list_le_block (rfl : out.length = out.length))
          sep_apply (Assn.block_add (hptr + idx * slSz + incSz) out.length (Flow.flowSpace G.n - out.length)).symm
          have hfl_add : out.length + (Flow.flowSpace G.n - out.length) = Flow.flowSpace G.n := by
            unfold Flow.flowSpace; wr_omega
          rw [hfl_add]
          sep_apply (Assn.block_add (hptr + idx * slSz) incSz (Flow.flowSpace G.n)).symm
          have hinc_fl : incSz + Flow.flowSpace G.n = slSz := rfl
          rw [hinc_fl]
          sep_apply (Assn.block_add hptr (idx * slSz) slSz).symm
          have hcur_next : hptr + idx * slSz + slSz = hptr + (idx + 1) * slSz := by
            rw [Nat.add_mul, Nat.one_mul]; wr_omega
          have hblk_next : idx * slSz + slSz = (idx + 1) * slSz := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hcur_next, hblk_next]
          have hts_next : Assn.block hptr ((idx + 1) * slSz) *
              Assn.tank (hptr + (idx + 1) * slSz) ((subs.length - (idx + 1)) * slSz + r) =
              gfTankState G M X avail subs hptr r (idx + 1) := by
            simp only [gfTankState, hfw_next]; rfl
          sep_apply hts_next
          simp only [hfw_next, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
          sep_run
      · simp at hcond
  · -- Loop finished (`idx = subs.length`): prove `firstWinOpt ... subs.length = some winIdx`!
    have hrepL := hinv_1
    have hmarkBL := hinv_2
    have hcgL := hinv_3
    cases hfin : firstWinOpt G M X avail subs subs.length with
    | none =>
      exfalso
      obtain ⟨j, hj, hex⟩ := exists_subset_hasExit hG hXnd hXlt hh hM
      exact firstWinOpt_none_forall hfin j hj hex
    | some winIdx =>
      have hwin_lt : winIdx < subs.length := firstWinOpt_lt hfin
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      have hts_fin : gfTankState G M X avail subs hptr r subs.length =
          ⨆ (winOut : List ℕ) (ps : List Path),
            ⌜winOut.length ≤ 3 * G.n + 3 ∧
              ps.length = k ∧
              Flow.IsDisjointABPaths (contractOnBranches G M ((subs.getD winIdx []).map (avail.getD · 0)))
                (Finset.range G.n : Set ℕ) (X.toFinset : Set ℕ)
                (branchRepSet M ((subs.getD winIdx []).map (avail.getD · 0)) : Set ℕ) ps ∧
              winOut = 0 :: ps.length :: ps.flatMap Path.encode⌝ *
            Assn.block hptr (winIdx * slSz + incSz) *
            Assn.list (hptr + winIdx * slSz + incSz) winOut *
            Assn.block (hptr + winIdx * slSz + incSz + winOut.length) (Flow.flowSpace G.n - winOut.length) *
            Assn.tank (hptr + (winIdx + 1) * slSz) ((subs.length - (winIdx + 1)) * slSz + r) := by
        simp only [gfTankState, hfin]; rfl
      sep_apply hts_fin
      sep_apply (Assn.list_le_block hrepL)
      sep_apply (Assn.list_le_block hmarkBL)
      sep_apply (Assn.list_le_block hcgL)
      -- Open `Assn.block outMeta 2` into two pointsto cells via `Assn.block_succ`
      have hblk2 : Assn.block outMeta 2 = (⨆ y₀, outMeta ↦ y₀) * (⨆ y₁, (outMeta + 1) ↦ y₁) := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, Assn.block_succ, show (1 : ℕ) = 0 + 1 by rfl,
          Assn.block_succ, Assn.block_zero]
        simp only [mul_one, ← Assn.iSup_mul]
      sep_apply hblk2
      have hwinIdx_fit : winIdx < 2 ^ w := by
        have h1 : winIdx < subs.length * slSz :=
          lt_of_lt_of_le hwin_lt (Nat.le_mul_of_pos_right subs.length hslSz_pos)
        wr_omega
      have hwinFlow_fit : hptr + winIdx * slSz + incSz < 2 ^ w := by
        have h1 : (winIdx + 1) * slSz ≤ subs.length * slSz := Nat.mul_le_mul_right slSz (by wr_omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 : incSz < slSz := by unfold incSz slSz trySliceSize Flow.flowSpace; wr_omega
        wr_omega
      sep_step; sep_step
      have hmerge_om : (outMeta ↦ winIdx) * ((outMeta + 1) ↦ (hptr + winIdx * slSz + incSz)) =
          Assn.list outMeta [winIdx, hptr + winIdx * slSz + incSz] := by
        simp [Assn.list_cons, Assn.list_nil]
      sep_apply hmerge_om
      sep_step
      sep_exists gAddr, brOff, brVerts, availA, subTbl, markX, markV, rep, markB, cgBuf, hptr, outMeta,
        winIdx, winOut, ps
  · unfold gfFindWitnessCost
    have hmul : subs.length * (gfTryExitCost G.n G.m k K + 60) + subs.length * 9 ≤
        subs.length * (gfTryExitCost G.n G.m k K + 80) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left subs.length (by wr_omega)
    have hmulZ : ((subs.length * (gfTryExitCost G.n G.m k K + 60) + subs.length * 9 : ℕ) : ℤ) ≤
        ((subs.length * (gfTryExitCost G.n G.m k K + 80) : ℕ) : ℤ) := Nat.cast_le.mpr hmul
    simp only [Nat.sub_zero]
    push_cast at hmulZ ⊢
    dsimp only [subs, K] at hmulZ ⊢
    wr_linarith
  · simp [firstWinOpt]

/-- Combined module of the witnessing-clique search helpers (`gfMarkX`, `gfCollectAvail`,
`gfBuildContracted`, `gfTryExit`, `gfFindWitness`). -/
def gfFindMod : Module String :=
  ⟨[("gfMarkX", fun _ => gfMarkX),
    ("gfCollectAvail", fun _ => gfCollectAvail),
    ("gfBuildContracted", fun idx => gfBuildContracted (idx "fill")),
    ("gfTryExit", fun idx => gfTryExit (idx "gfBuildContracted") (idx "incBuild") (idx "disjointPaths")),
    ("gfFindWitness", fun idx => gfFindWitness (idx "gfTryExit"))]⟩

theorem gfFindMod_noRand : gfFindMod.NoRand := by
  unfold gfFindMod; wram_no_rand

end

end MinorDecomp
