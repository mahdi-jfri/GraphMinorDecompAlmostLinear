module

public import MinorDecomp.Folio.RocPostorderPass
public import MinorDecomp.Folio.RocEarlyClique
public import MinorDecomp.Folio.RocRowPrep
public import MinorDecomp.Wram.Incidence
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MinorDecomp.Wram.FastArithHook

/-!
# Mathematical foundations and low-level helpers for rows-or-clique root tracing
(`RocRootTraceMath`)

This file provides the pure mathematical theorems, almost-linear budgets, and low-level Word-RAM
helpers used by `RocRootTrace.lean` to trace every root folio row of **the rows-or-clique step of
Lemma 14.1** ("Rows or a clique", Section 14) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026):

1. **Size and request bounds (`Section 2`):**
   - `graph_isSimple_m_le_sq`: every simple graph satisfies `G.m ≤ G.n * G.n`.
   - `rocMaxReqLen`, `rocLiftReq_encode_length_le`: computable upper bound on `req.encode.length`
     for every valid `LiftReq` on `< m` names and detail `≤ d'`.
   - `rocMaxWitEntryLen`, `roc_rowWitness_encode_length_le`: linear-in-`G.n` upper bound on the encoded
     length of a valid `(ConcreteRow × RowWitness)` entry on `(G, X)`.
2. **Tree-trace soundness (`Section 4`):**
   - `rocLiftReq_hasModel_child`: transfers child realization `HasModel H_c` (produced by
     `IsBagLiftStep`) to `HasModel J_c` using `RocBagRecValid` and `rocSubVertList_idxOf_bag`.
   - `rocTrace_isBranchSpanning_of_closed`: strong induction on subtree size showing that any
     closed visited set `vis` containing root `r` with `IsBagLiftStep` at every `w ∈ vis` yields
     `IsBranchSpanning G (Finset.range G.n) (Finset.range G.m) X hXnd req_r b m₀ accV accE accJ`.
   - `isBranchTree_to_isTree`, `rocRowWitness_of_branchSpanning_bfs`: converts the accumulated
     `(brId, roots, jArr)` arrays and `rocRunBranchBfs` output `(Qs, Ts)` directly into a valid
     `RowWitness` on `(G, X)` for `R`.
3. **Budgets and `AlmostLinear` closure (`Section 5`):**
   - `rocCLiftMax`, `rocOneRowLiftBud`, `rocRootTraceBud`, `rocPassModelBud`.
   - `rocTrace_sum_liftBud_le`: bounds the sum of `liftBagStep` budgets across all `k` bags by
     `rocOneRowLiftBud`.
   - `almostLinear_rocPassModelBud`: `AlmostLinear` closure of `rocPassModelBud`.
4. **Low-level Word-RAM helpers (`Section 6`):**
   - `rocSkipLiftReq`: skips an encoded `LiftReq` in linear time.
   - `rocApplyLiftCtx`: scans `BagLiftOut.ctxV` / skips `ctxE` / scans `ctxJ`, updating
     `(brId, roots, jArr)` in place and preserving the 4-clause array invariant.
   - `rocPushLiftChildren`: pushes all child tasks `(chVal[chOff[u] + cIdx], reqPtr)` onto
     `(stkBag, stkReq)` and splits `BagLiftOut.encode` into header/index blocks plus the active
     child `Assn.list` assertions.
   - `rocBuildRootReq`: constructs the encoded root `LiftReq` (`R.encode ++ encList (range b) ++
     encList (range m₀)`).
   - `rocEmitOrigWitness`: emits `W.encode = encLists Qs ++ encLists Ts ++ encList (jArr.take m₀)`
     at `dst` from `rocRunBranchBfs` buffers and `jArr`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Size and encoding-length bounds -/

/-- Every simple graph has at most `G.n * G.n` edges (in fact `≤ G.n * (G.n - 1) / 2`). -/
theorem graph_isSimple_m_le_sq {G : Graph} (hS : G.IsSimple) : G.m ≤ G.n * G.n := by
  have hnd : G.edges.Nodup :=
    List.Nodup.of_map (fun e : ℕ × ℕ => (s(e.1, e.2) : Sym2 ℕ)) hS.2.2
  have hsub : G.edges.toFinset ⊆ Finset.range G.n ×ˢ Finset.range G.n := by
    intro e he
    have hm := hS.1 e (List.mem_toFinset.mp he)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm.1, Finset.mem_range.mpr hm.2⟩
  calc G.m = G.edges.length := rfl
    _ = G.edges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range G.n ×ˢ Finset.range G.n).card := Finset.card_le_card hsub
    _ = G.n * G.n := by simp [Finset.card_product]

/-- Valid `ConcreteRow` on `a` names with detail `≤ d'` has at most `a + d'` vertices. -/
theorem concreteRow_n_le_of_detail {R : ConcreteRow} {a d' : ℕ}
    (hR : R.IsValid a) (hdet : R.detail ≤ d') : R.graph.n ≤ a + d' := by
  have hlab_len : R.labels.length = R.graph.n := hR.2.1
  let emptyIdx := (List.range R.graph.n).filter fun u => (R.labels.getD u []).isEmpty
  let nonEmptyIdx := (List.range R.graph.n).filter fun u => !(R.labels.getD u []).isEmpty
  have hpart : emptyIdx.length + nonEmptyIdx.length = R.graph.n := by
    have hgo : ∀ (p : ℕ → Bool) (L : List ℕ),
        (L.filter p).length + (L.filter fun x => !(p x)).length = L.length := by
      intro p L
      induction L with
      | nil => simp
      | cons a as ih =>
        cases hpa : p a <;> simp [hpa] <;> wr_omega
    simpa [emptyIdx, nonEmptyIdx] using
      hgo (fun u => (R.labels.getD u []).isEmpty) (List.range R.graph.n)
  have hempty : emptyIdx.length = R.detail := by
    simp only [ConcreteRow.detail, emptyIdx]
  -- Each nonempty vertex `u` owns its first label `head_u < a`, pairwise distinct across `u`
  have hnonempty_le : nonEmptyIdx.length ≤ a := by
    have hnd_ne : nonEmptyIdx.Nodup := List.nodup_range.filter _
    let pick : ℕ → ℕ := fun u => (R.labels.getD u []).getD 0 0
    have hmem_head : ∀ u ∈ nonEmptyIdx, pick u ∈ R.labels.getD u [] ∧ u < R.graph.n := by
      intro u hu
      have hf := List.mem_filter.mp hu
      have hu_lt : u < R.graph.n := List.mem_range.mp hf.1
      have hne : (R.labels.getD u []) ≠ [] := by
        simpa [List.isEmpty_eq_false_iff] using hf.2
      have hpos : 0 < (R.labels.getD u []).length := List.length_pos_of_ne_nil hne
      refine ⟨?_, hu_lt⟩
      dsimp only [pick]
      rw [List.getD_eq_getElem _ _ hpos]
      exact List.getElem_mem hpos
    have hmap_nd : (nonEmptyIdx.map pick).Nodup := by
      refine hnd_ne.map_on fun u hu v hv hEq => ?_
      by_contra huv
      obtain ⟨hpu, hu_lt⟩ := hmem_head u hu
      obtain ⟨hpv, hv_lt⟩ := hmem_head v hv
      have hdisj := hR.2.2.2 u hu_lt v hv_lt huv
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hpu) (List.mem_toFinset.mpr (hEq ▸ hpv))
    have hsub : (nonEmptyIdx.map pick).toFinset ⊆ Finset.range a := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨hpu, hu_lt⟩ := hmem_head u hu
      exact Finset.mem_range.mpr ((hR.2.2.1 u hu_lt).2 _ hpu)
    calc nonEmptyIdx.length = (nonEmptyIdx.map pick).length := (List.length_map _).symm
      _ = (nonEmptyIdx.map pick).toFinset.card := (List.toFinset_card_of_nodup hmap_nd).symm
      _ ≤ (Finset.range a).card := Finset.card_le_card hsub
      _ = a := Finset.card_range a
  wr_omega

/-- Total number of label entries across all vertices of a valid `ConcreteRow` on `a` names
is at most `a`. -/
theorem concreteRow_labels_flatten_le {R : ConcreteRow} {a : ℕ} (hR : R.IsValid a) :
    R.labels.flatten.length ≤ a := by
  have hnd_flat : R.labels.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
      have hu' : u < R.graph.n := by have := hR.2.1; wr_omega
      have := (hR.2.2.1 u hu').1
      rwa [List.getD_eq_getElem _ _ hu] at this
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < R.graph.n := by have := hR.2.1; wr_omega
      have hj' : j < R.graph.n := by have := hR.2.1; wr_omega
      have hdisj := hR.2.2.2 i hi' j hj' (by wr_omega)
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hdisj
      exact List.disjoint_left.mpr fun x hxi hxj =>
        Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hxi) (List.mem_toFinset.mpr hxj)
  have hsub : R.labels.flatten.toFinset ⊆ Finset.range a := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hx)
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
    have hu' : u < R.graph.n := by have := hR.2.1; wr_omega
    have hlt := (hR.2.2.1 u hu').2 x (by rwa [List.getD_eq_getElem _ _ hu])
    exact Finset.mem_range.mpr hlt
  calc R.labels.flatten.length
      = R.labels.flatten.toFinset.card := (List.toFinset_card_of_nodup hnd_flat).symm
    _ ≤ (Finset.range a).card := Finset.card_le_card hsub
    _ = a := Finset.card_range a

/-- Length of `encLists Ls`: `1 + Ls.length + Ls.flatten.length`. -/
theorem encLists_length_eq (Ls : List (List ℕ)) :
    (encLists Ls).length = 1 + Ls.length + Ls.flatten.length := by
  unfold encLists
  simp only [List.length_cons, List.length_flatMap]
  suffices (Ls.map fun l => (encList l).length).sum = Ls.length + Ls.flatten.length by wr_omega
  induction Ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
      List.length_append, encList] at ih ⊢
    wr_omega

/-- Computable upper bound on `req.encode.length` for any valid `LiftReq` on `≤ a` names,
detail `≤ d'`. -/
def rocMaxReqLen (a d' : ℕ) : ℕ :=
  3 * (a + d') * (a + d') + 2 * (a + d') + a + 6

theorem roc_concreteRow_encode_length_le {R : ConcreteRow} {a d' : ℕ}
    (hR : R.IsValid a) (hdet : R.detail ≤ d') :
    R.encode.length ≤ 2 * (a + d') * (a + d') + (a + d') + a + 3 := by
  have hn : R.graph.n ≤ a + d' := concreteRow_n_le_of_detail hR hdet
  have hm : R.graph.m ≤ (a + d') * (a + d') :=
    le_trans (graph_isSimple_m_le_sq hR.1) (Nat.mul_le_mul hn hn)
  have hfl : R.labels.flatten.length ≤ a := concreteRow_labels_flatten_le hR
  unfold ConcreteRow.encode
  rw [List.length_append, graph_encode_length, encLists_length_eq, hR.2.1]
  have h2 : 2 * (a + d') * (a + d') = 2 * ((a + d') * (a + d')) := by ring
  wr_omega

theorem rocLiftReq_encode_length_le {req : LiftReq} {a d' numBr numJn : ℕ}
    (hreq : req.IsValid a d' numBr numJn) :
    req.encode.length ≤ rocMaxReqLen a d' := by
  have hn : req.row.graph.n ≤ a + d' := concreteRow_n_le_of_detail hreq.1 hreq.2.1
  have hm : req.row.graph.m ≤ (a + d') * (a + d') :=
    le_trans (graph_isSimple_m_le_sq hreq.1.1) (Nat.mul_le_mul hn hn)
  have hrow := roc_concreteRow_encode_length_le hreq.1 hreq.2.1
  unfold LiftReq.encode encList rocMaxReqLen
  simp only [List.length_append, List.length_cons, hreq.2.2.1, hreq.2.2.2.1]
  have h2 : 2 * (a + d') * (a + d') = 2 * ((a + d') * (a + d')) := by ring
  have h3 : 3 * (a + d') * (a + d') = 3 * ((a + d') * (a + d')) := by ring
  wr_omega

theorem rocMaxReqLen_mono {a₁ a₂ d₁ d₂ : ℕ} (ha : a₁ ≤ a₂) (hd : d₁ ≤ d₂) :
    rocMaxReqLen a₁ d₁ ≤ rocMaxReqLen a₂ d₂ := by
  unfold rocMaxReqLen
  have hsq : (a₁ + d₁) * (a₁ + d₁) ≤ (a₂ + d₂) * (a₂ + d₂) :=
    Nat.mul_le_mul (by wr_omega) (by wr_omega)
  have h3 : 3 * (a₁ + d₁) * (a₁ + d₁) ≤ 3 * (a₂ + d₂) * (a₂ + d₂) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hsq
  wr_omega

/-- Linear-in-`n` upper bound on the encoded length `R.encode.length + W.encode.length` of a valid
`(ConcreteRow, RowWitness)` pair on a graph of `n` vertices, `a` names, and detail `≤ d`. -/
def rocMaxWitEntryLen (n a d : ℕ) : ℕ :=
  2 * n + 4 * (a + d) * (a + d) + 4 * (a + d) + a + 10

theorem rocRowWitness_encode_length_le {G : Graph} {X : List ℕ} {R : ConcreteRow} {W : RowWitness}
    {d : ℕ} (hR : R.IsValid X.length) (hdet : R.detail ≤ d) (hW : W.IsValid G X R)
    (hBT_len : ∀ u < R.graph.n, (W.branchTrees.getD u []).length ≤ (W.branches.getD u []).length) :
    R.encode.length + W.encode.length ≤ rocMaxWitEntryLen G.n X.length d := by
  have hn : R.graph.n ≤ X.length + d := concreteRow_n_le_of_detail hR hdet
  have hm : R.graph.m ≤ (X.length + d) * (X.length + d) :=
    le_trans (graph_isSimple_m_le_sq hR.1) (Nat.mul_le_mul hn hn)
  have hrow := roc_concreteRow_encode_length_le hR hdet
  -- Branches are pairwise disjoint nodup lists of vertices `< G.n`
  have hbr_flat : W.branches.flatten.length ≤ G.n := by
    have hnd_flat : W.branches.flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
        have hu' : u < R.graph.n := by rw [← hW.1]; exact hu
        have h1 := (hW.2.2.2.1 u hu').1
        rwa [List.getD_eq_getElem _ _ hu] at h1
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have hi' : i < R.graph.n := by rw [← hW.1]; exact hi
        have hj' : j < R.graph.n := by rw [← hW.1]; exact hj
        have hdisj := hW.2.2.2.2.1 i hi' j hj' (by wr_omega)
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hdisj
        exact List.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hx2)
    have hsub : W.branches.flatten.toFinset ⊆ Finset.range G.n := by
      intro v hv
      obtain ⟨l, hl, hvl⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hl
      have hu' : u < R.graph.n := by rw [← hW.1]; exact hu
      have h1 := (hW.2.2.2.1 u hu').2.1 v (by rw [List.getD_eq_getElem _ _ hu]; exact List.mem_toFinset.mpr hvl)
      exact Finset.mem_range.mpr h1
    calc W.branches.flatten.length
        = W.branches.flatten.toFinset.card := (List.toFinset_card_of_nodup hnd_flat).symm
      _ ≤ (Finset.range G.n).card := Finset.card_le_card hsub
      _ = G.n := Finset.card_range G.n
  -- Each branch tree has `|T_u| ≤ |B_u|` (in fact `|T_u| + 1 = |B_u|`)
  have htr_flat : W.branchTrees.flatten.length ≤ G.n := by
    have hle : W.branchTrees.flatten.length ≤ W.branches.flatten.length := by
      have hsum_eq : ∀ Ls : List (List ℕ), Ls.flatten.length =
          ((List.range Ls.length).map fun i => (Ls.getD i []).length).sum := by
        intro Ls
        induction Ls with
        | nil => simp
        | cons l ls ih =>
          simp only [List.flatten_cons, List.length_append, List.length_cons, ih]
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          have h0 : ((l :: ls).getD 0 []).length = l.length := rfl
          have htail : (List.map ((fun i => ((l :: ls).getD i []).length) ∘ Nat.succ)
              (List.range ls.length)) =
              (List.range ls.length).map fun i => (ls.getD i []).length := by
            apply List.map_congr_left; intro i _; rfl
          rw [h0, htail]
      rw [hsum_eq W.branchTrees, hsum_eq W.branches, hW.2.1, hW.1]
      suffices ∀ k ≤ R.graph.n,
          ((List.range k).map fun i => (W.branchTrees.getD i []).length).sum ≤
          ((List.range k).map fun i => (W.branches.getD i []).length).sum from this R.graph.n le_rfl
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hstep := hBT_len k (by wr_omega)
        have hih := ih (by wr_omega)
        wr_omega
    wr_omega
  unfold RowWitness.encode encList
  rw [List.length_append, List.length_append, encLists_length_eq, encLists_length_eq,
    List.length_cons, hW.1, hW.2.1, hW.2.2.1]
  unfold rocMaxWitEntryLen
  have h2 : 2 * (X.length + d) * (X.length + d) = 2 * ((X.length + d) * (X.length + d)) := by ring
  have h4 : 4 * (X.length + d) * (X.length + d) = 4 * ((X.length + d) * (X.length + d)) := by ring
  wr_omega

/-! ## Section 2: Tree-trace soundness (`IsBranchSpanning` and `RowWitness.IsValid`) -/

private def rtRowCast {X Y : Finset ℕ} (h : X = Y) (R : Row X) : Row Y where
  n := R.n
  graph := R.graph
  label := R.label
  label_subset := fun v => h ▸ R.label_subset v
  label_disjoint := R.label_disjoint

private lemma rtRowCast_hasModel_iff {G : Graph} {X Y : Finset ℕ} (h : X = Y) (R : Row X) :
    (rtRowCast h R).HasModel G ↔ R.HasModel G := by subst h; rfl

private lemma concreteRow_toRow_map_hasModel {G : Graph} {S : List ℕ} {f g : ℕ → ℕ}
    (hSnd : S.Nodup) (hf : Set.InjOn f S.toFinset) (hg : (S.map g).Nodup)
    (hfg : ∀ v ∈ S, f v = g v) {R : ConcreteRow} (hR : R.IsValid S.length) :
    ((R.toRow S hSnd hR).map f hf).HasModel G ↔
      (R.toRow (S.map g) hg (by simpa using hR)).HasModel G := by
  have hEq : S.toFinset.image f = (S.map g).toFinset := by
    ext x; simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨v, hv, hx⟩ => ⟨v, hv, by rw [← hfg v hv, hx]⟩,
           fun ⟨v, hv, hx⟩ => ⟨v, hv, by rw [hfg v hv, hx]⟩⟩
  let R1 := rtRowCast hEq ((R.toRow S hSnd hR).map f hf)
  let R2 := R.toRow (S.map g) hg (by simpa using hR)
  have hiso : RowIso R1 R2 :=
    { toGraphIso := SimpleGraph.Iso.refl
      map_label := fun x => by
        ext y
        change y ∈ R2.label x ↔ y ∈ ((R.toRow S hSnd hR).label x).image f
        simp only [R2, ConcreteRow.toRow, Finset.mem_image, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨idx, hidx, rfl⟩
          have hidx_lt : idx < S.length := (hR.2.2.1 x.1 x.2).2 idx hidx
          refine ⟨S[idx]'hidx_lt, ⟨idx, hidx, by rw [List.getD_eq_getElem _ _ hidx_lt]⟩, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map]
          exact hfg _ (List.getElem_mem hidx_lt)
        · rintro ⟨v, ⟨idx, hidx, rfl⟩, rfl⟩
          have hidx_lt : idx < S.length := (hR.2.2.1 x.1 x.2).2 idx hidx
          refine ⟨idx, hidx, ?_⟩
          rw [List.getD_eq_getElem _ _ (by simp [hidx_lt]), List.getElem_map,
            List.getD_eq_getElem _ _ hidx_lt]
          exact (hfg _ (List.getElem_mem hidx_lt)).symm }
  exact (rtRowCast_hasModel_iff hEq _).symm.trans hiso.hasModel_iff

/-- Transfer a child request realization from the bounded child graph `H_c` (produced by
`IsBagLiftStep` at parent `u`) to the child's assembled bag graph `J_c`. -/
theorem rocLiftReq_hasModel_child {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0)
    {u : ℕ} (hu : u < out.D.k)
    {i : ℕ} (hi : i < (childrenFun out.par out.r.1 out.D.k u).length)
    {req : LiftReq} {numBr numJn : ℕ}
    (hreq : req.IsValid ((rocModelBagView hG hXnd out hinv hfl0 u hu).chSeps.getD i []).length
      (rowsOrCliqueD' d h) numBr numJn)
    (hmodH : ∃ (hnd : ((rocModelBagView hG hXnd out hinv hfl0 u hu).chSeps.getD i []).Nodup)
        (hR : req.row.IsValid ((rocModelBagView hG hXnd out hinv hfl0 u hu).chSeps.getD i []).length),
        ((req.row.toRow ((rocModelBagView hG hXnd out hinv hfl0 u hu).chSeps.getD i []) hnd hR).map
          (fun v => ((rocModelBagView hG hXnd out hinv hfl0 u hu).chSeps.getD i []).idxOf v)
          (injOn_idxOf_toFinset hnd)).HasModel
          ((rocModelBagView hG hXnd out hinv hfl0 u hu).chGraphs.getD i ⟨0, []⟩)) :
    let C := childrenFun out.par out.r.1 out.D.k u
    let c := C.getD i 0
    have hc : c < out.D.k :=
      (mem_childrenFun_iff (par := out.par) (root := out.r.1) (k := out.D.k) (u := u).mp
        (by dsimp only [c, C]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).1
    let Vc := rocModelBagView hG hXnd out hinv hfl0 c hc
    req.IsValid Vc.S.length (rowsOrCliqueD' d h) numBr numJn ∧
    ∃ hR : req.row.IsValid Vc.S.length,
      (req.row.toRow (Vc.S.map fun v => Vc.B.idxOf v) Vc.hS_ren_nd
        (by simpa using hR)).HasModel Vc.J := by
  intro C c hc Vc
  have hc_mem : c ∈ C := by
    dsimp only [c, C]; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hc_ne_r : c ≠ out.r.1 := (mem_childrenFun_iff.mp hc_mem).2.1
  have hsc_eq : (rocModelBagView hG hXnd out hinv hfl0 u hu).chSeps.getD i [] = Vc.S := by
    change ((C.map (sepFun X out.r.1 out.high (bagFun out.D))).getD i []) =
      sepFun X out.r.1 out.high (bagFun out.D) c
    have hiC : i < C.length := hi
    rw [List.getD_eq_getElem _ _ (by simp [hiC]), List.getElem_map,
      ← List.getD_eq_getElem _ 0 hiC]
  have hrec_u := rocModelRec_of_postInv out hinv hfl0 hu
  have hH_eq : (rocModelBagView hG hXnd out hinv hfl0 u hu).chGraphs.getD i ⟨0, []⟩ =
      (st.recs c).H := (hrec_u.2.2.2.1 i hi).1
  rw [hsc_eq] at hreq hmodH
  rw [hH_eq] at hmodH
  refine ⟨hreq, ?_⟩
  obtain ⟨hnd, hR, hmod⟩ := hmodH
  refine ⟨hR, ?_⟩
  have hrec_c := rocModelRec_of_postInv out hinv hfl0 hc
  have hval_c := hrec_c.2.2.1
  let d' := rowsOrCliqueD' d h
  have hfol_J := hval_c.2.2.2.2.2.2.2.2.1 hc
  have hfol_H_fn := (hval_c.2.2.2.2.2.2.2.2.2.2.1 hc_ne_r).2.2.2.2.2.2
  have hsub_bag : ∀ v ∈ Vc.S, v ∈ Vc.B := Vc.hS_sub
  have hsub_idx : ∀ v ∈ Vc.S,
      (rocSubVertList out.hLean.1.2.2.1 out.r ⟨c, hc⟩).idxOf v = Vc.B.idxOf v := fun v hv =>
    rocSubVertList_idxOf_bag out.hLean.1.2.2.1 out.r ⟨c, hc⟩ (hsub_bag v hv)
  have hinj_sub : Set.InjOn
      (fun v => (rocSubVertList out.hLean.1.2.2.1 out.r ⟨c, hc⟩).idxOf v) Vc.S.toFinset := by
    intro a ha b hb hEq
    have haS := List.mem_toFinset.mp ha
    have hbS := List.mem_toFinset.mp hb
    have haB := hsub_bag a haS
    have hbB := hsub_bag b hbS
    dsimp only at hEq
    rw [hsub_idx a haS, hsub_idx b hbS] at hEq
    have h1 := getD_idxOf_of_mem haB
    have h2 := getD_idxOf_of_mem hbB
    rw [← h1, ← h2, hEq]
  have hfol_H := hfol_H_fn hc hnd hinj_sub
  let R0 := req.row.toRow Vc.S hnd hR
  have hR0_det : R0.detail ≤ d' := by
    rw [ConcreteRow.toRow_detail]; exact hreq.2.1
  have hmod_sub : (R0.map (fun v => (rocSubVertList out.hLean.1.2.2.1 out.r ⟨c, hc⟩).idxOf v)
      hinj_sub).HasModel (rocSubGraph G out.hLean.1.2.2.1 out.r out.dist out.high ⟨c, hc⟩) :=
    (folioVia_eq_iff.mp hfol_H R0 hR0_det).mp hmod
  have hmod_ren : (req.row.toRow (Vc.S.map fun v => Vc.B.idxOf v) Vc.hS_ren_nd
      (by simpa using hR)).HasModel
      (rocSubGraph G out.hLean.1.2.2.1 out.r out.dist out.high ⟨c, hc⟩) :=
    (concreteRow_toRow_map_hasModel hnd hinj_sub Vc.hS_ren_nd hsub_idx hR).mp hmod_sub
  have hR2_det : (req.row.toRow (Vc.S.map fun v => Vc.B.idxOf v) Vc.hS_ren_nd
      (by simpa using hR)).detail ≤ d' := by
    rw [ConcreteRow.toRow_detail]; exact hreq.2.1
  exact (folio_eq_iff.mp hfol_J _ hR2_det).mpr hmod_ren

/-- A visited bag set `vis : Finset (Fin out.D.k)` is *trace-closed* for `(reqOf, outOf)` if:
1. `out.r ∈ vis`,
2. every `w ∈ vis` satisfies `IsBagLiftStep`,
3. every child task emitted by `w ∈ vis` lands in `vis` with matching `reqOf`, and
4. every non-root `w ∈ vis` was spawned by a child task of its parent `par w ∈ vis`. -/
def IsClosedTrace {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur numBr numJn : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0)
    (vis : Finset (Fin out.D.k)) (reqOf : Fin out.D.k → LiftReq) (outOf : Fin out.D.k → BagLiftOut) : Prop :=
  out.r ∈ vis ∧
  (∀ w ∈ vis,
    IsBagLiftStep (rocModelBagView hG hXnd out hinv hfl0 w.1 w.2) (reqOf w) numBr numJn (outOf w)) ∧
  (∀ w ∈ vis, ∀ p ∈ (outOf w).childTasks,
    let C := childrenFun out.par out.r.1 out.D.k w.1
    ∃ hc : C.getD p.1 0 < out.D.k,
      (⟨C.getD p.1 0, hc⟩ : Fin out.D.k) ∈ vis ∧ reqOf ⟨C.getD p.1 0, hc⟩ = p.2) ∧
  (∀ w ∈ vis, w ≠ out.r →
    ∃ (hp_lt : out.par.getD w.1 0 < out.D.k),
      let pw : Fin out.D.k := ⟨out.par.getD w.1 0, hp_lt⟩
      let C := childrenFun out.par out.r.1 out.D.k pw.1
      pw ∈ vis ∧ ∃ cIdx < C.length, C.getD cIdx 0 = w.1 ∧ (cIdx, reqOf w) ∈ (outOf pw).childTasks)

/-- Ancestor closure along the unique tree path inside a closed trace: if `w ∈ vis` lies in
`rocSubNodes u` with `w ≠ u`, then the unique child `c` of `u` on `treePath u w` belongs to `vis`
and is spawned by `(outOf u).childTasks`. -/
private lemma closedTrace_child_of_descendant {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur numBr numJn : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0)
    {vis : Finset (Fin out.D.k)} {reqOf : Fin out.D.k → LiftReq} {outOf : Fin out.D.k → BagLiftOut}
    (hcl : IsClosedTrace hG hXnd out hinv hfl0 (numBr := numBr) (numJn := numJn) vis reqOf outOf)
    {u w : Fin out.D.k} (hw_vis : w ∈ vis)
    (hw_sub : w ∈ rocSubNodes out.hLean.1.2.2.1 out.r u) (hw_ne : w ≠ u) :
    let C := childrenFun out.par out.r.1 out.D.k u.1
    ∃ (cIdx : ℕ) (_ : cIdx < C.length) (hc : C.getD cIdx 0 < out.D.k),
      (cIdx, reqOf ⟨C.getD cIdx 0, hc⟩) ∈ (outOf u).childTasks ∧
      (⟨C.getD cIdx 0, hc⟩ : Fin out.D.k) ∈ vis ∧
      w ∈ rocSubNodes out.hLean.1.2.2.1 out.r ⟨C.getD cIdx 0, hc⟩ := by
  classical
  have hT := out.hLean.1.2.2.1
  -- Strong induction on `D.tree.dist out.r w`
  suffices ∀ n, ∀ w : Fin out.D.k, out.D.tree.dist out.r w = n →
      w ∈ vis → w ∈ rocSubNodes hT out.r u → w ≠ u →
      let C := childrenFun out.par out.r.1 out.D.k u.1
      ∃ (cIdx : ℕ) (_ : cIdx < C.length) (hc : C.getD cIdx 0 < out.D.k),
        (cIdx, reqOf ⟨C.getD cIdx 0, hc⟩) ∈ (outOf u).childTasks ∧
        (⟨C.getD cIdx 0, hc⟩ : Fin out.D.k) ∈ vis ∧
        w ∈ rocSubNodes hT out.r ⟨C.getD cIdx 0, hc⟩ from
    this _ w rfl hw_vis hw_sub hw_ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hdist hwV hwS hwNe
    have hpart := rocSubNodes_child_partition hT out.r out.hpar u
    rcases hpart.2.2 w hwS with rfl | ⟨c, hc_mem, hc_lt, hwc⟩
    · exact absurd rfl hwNe
    · obtain ⟨cIdx, hcIdx, hc_eq⟩ := List.mem_iff_getElem.mp hc_mem
      have hget : (childrenFun out.par out.r.1 out.D.k u.1).getD cIdx 0 = c := by
        rw [List.getD_eq_getElem _ _ hcIdx, hc_eq]
      by_cases hwc_eq : w = ⟨c, hc_lt⟩
      · subst hwc_eq
        have hw_ne_r : (⟨c, hc_lt⟩ : Fin out.D.k) ≠ out.r := fun hEq =>
          (mem_childrenFun_iff.mp hc_mem).2.1 (congrArg Fin.val hEq)
        obtain ⟨hp_lt, hp_vis, cIdx', hcIdx', hget', htask'⟩ := hcl.2.2.2 ⟨c, hc_lt⟩ hwV hw_ne_r
        have hpar_eq : out.par.getD c 0 = u.1 := (mem_childrenFun_iff.mp hc_mem).2.2
        have hpw_eq : (⟨out.par.getD c 0, hp_lt⟩ : Fin out.D.k) = u := Fin.ext hpar_eq
        rw [hpw_eq] at htask'
        have hcIdx'_eq : cIdx' < (childrenFun out.par out.r.1 out.D.k u.1).length := by
          dsimp only at hcIdx'; rwa [hpar_eq] at hcIdx'
        have hget'_u : (childrenFun out.par out.r.1 out.D.k u.1).getD cIdx' 0 = c := by
          dsimp only at hget'; rwa [hpar_eq] at hget'
        have hndC := childrenFun_nodup out.par out.r.1 out.D.k u.1
        have hcIdx_eq : cIdx' = cIdx := by
          have h1 : (childrenFun out.par out.r.1 out.D.k u.1)[cIdx']'hcIdx'_eq =
              (childrenFun out.par out.r.1 out.D.k u.1)[cIdx]'hcIdx := by
            rw [← List.getD_eq_getElem _ 0 hcIdx'_eq, ← List.getD_eq_getElem _ 0 hcIdx, hget'_u, hget]
          exact (List.Nodup.getElem_inj_iff hndC).mp h1
        subst hcIdx_eq
        have hc_lt' : (childrenFun out.par out.r.1 out.D.k u.1).getD cIdx' 0 < out.D.k := by
          rw [hget]; exact hc_lt
        have hfin_c : (⟨(childrenFun out.par out.r.1 out.D.k u.1).getD cIdx' 0, hc_lt'⟩ : Fin out.D.k) =
            ⟨c, hc_lt⟩ := Fin.ext hget
        refine ⟨cIdx', hcIdx, hc_lt', ?_, ?_, ?_⟩
        · rw [hfin_c]; exact htask'
        · rw [hfin_c]; exact hwV
        · rw [hfin_c]; exact hwc
      · -- `w ≠ c`, so `w ≠ r`; step up to parent `pw` which still lies in `rocSubNodes c ⊆ rocSubNodes u`
        have hw_ne_r : w ≠ out.r := by
          intro hEq; subst hEq
          have hne_r := (mem_childrenFun_iff.mp hc_mem).2.1
          have hsub_r : out.r ∈ rocSubNodes hT out.r ⟨c, hc_lt⟩ := hwc
          simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hsub_r
          have hle := dist_le_of_mem_treePath hT hsub_r
          simp only [SimpleGraph.dist_self] at hle
          have h0 : out.D.tree.dist out.r ⟨c, hc_lt⟩ = 0 := by wr_omega
          have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
            (fun hnr => hnr (hT.connected _ _))
          exact hne_r (congrArg Fin.val heq.symm)
        obtain ⟨hp_lt, hp_vis, _, _, _, _⟩ := hcl.2.2.2 w hwV hw_ne_r
        let pw : Fin out.D.k := ⟨out.par.getD w.1 0, hp_lt⟩
        obtain ⟨_, hadj_p, hdist_p⟩ := out.hpar.2 w hw_ne_r
        have hadj_pw : out.D.tree.Adj pw w := hadj_p
        have hdist_pw : out.D.tree.dist out.r pw < n := by
          have : (⟨out.par.getD w.1 0, ‹_›⟩ : Fin out.D.k) = pw := rfl
          rw [this] at hdist_p; wr_omega
        -- `pw` lies on `treePath r w`, and since `w ≠ c`, `c` lies on `treePath r pw`
        have hpath_eq : treePath hT out.r w = (treePath hT out.r pw).concat hadj_pw := by
          have hcat_p : ((treePath hT out.r pw).concat hadj_pw).IsPath := by
            rw [SimpleGraph.Walk.isPath_concat]
            refine ⟨treePath_isPath hT out.r pw, fun hw_in => ?_⟩
            have := dist_le_of_mem_treePath hT hw_in
            wr_omega
          exact (treePath_unique hT hcat_p).symm
        have hpw_in_c : pw ∈ rocSubNodes hT out.r ⟨c, hc_lt⟩ := by
          simp only [rocSubNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hwc ⊢
          rw [hpath_eq, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hwc
          exact hwc.resolve_right (fun h => hwc_eq h.symm)
        have hpw_in_u : pw ∈ rocSubNodes hT out.r u := (hpart.1 c hc_mem).2.2 hpw_in_c
        have hpw_ne_u : pw ≠ u := fun hEq => (hpart.1 c hc_mem).2.1 (hEq ▸ hpw_in_c)
        obtain ⟨cIdx', hcIdx', hc', htask', hc_vis', hpw_sub'⟩ :=
          ih (out.D.tree.dist out.r pw) hdist_pw pw rfl hp_vis hpw_in_u hpw_ne_u
        -- Since `pw ∈ rocSubNodes c` and `pw ∈ rocSubNodes c'`, we must have `c' = c`
        have hc'_mem : (childrenFun out.par out.r.1 out.D.k u.1).getD cIdx' 0 ∈
            childrenFun out.par out.r.1 out.D.k u.1 := by
          rw [List.getD_eq_getElem _ _ hcIdx']; exact List.getElem_mem hcIdx'
        have hc_eq' : (childrenFun out.par out.r.1 out.D.k u.1).getD cIdx' 0 = c := by
          by_contra hne
          have hdisj := hpart.2.1 _ hc'_mem _ hc_mem hne hc' hc_lt
          exact Finset.disjoint_left.mp hdisj hpw_sub' hpw_in_c
        have hfin_c' : (⟨(childrenFun out.par out.r.1 out.D.k u.1).getD cIdx' 0, hc'⟩ : Fin out.D.k) =
            ⟨c, hc_lt⟩ := Fin.ext hc_eq'
        refine ⟨cIdx', hcIdx', hc', htask', hc_vis', ?_⟩
        rw [hfin_c']; exact hwc

/-- Main tree-trace soundness theorem: for any closed trace `(vis, reqOf, outOf)` on `out`,
the union of all `(outOf w).ctxV` / `(outOf w).ctxJ` across `w ∈ vis` satisfies
`IsBranchSpanning` at the root `(Finset.range G.n, Finset.range G.m, X, reqOf out.r)`. -/
theorem rocTrace_isBranchSpanning_of_closed {eBound C_tg : ℕ × ℕ → ℕ}
    {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d baseCur maxCur numBr numJn : ℕ}
    (hG : G.IsValid) (hXnd : X.Nodup)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d baseCur maxCur out.D.k st)
    (hfl0 : st.flag = 0)
    {vis : Finset (Fin out.D.k)} {reqOf : Fin out.D.k → LiftReq} {outOf : Fin out.D.k → BagLiftOut}
    (hcl : IsClosedTrace hG hXnd out hinv hfl0 (numBr := numBr) (numJn := numJn) vis reqOf outOf) :
    ∃ (allV allE allJ : List (ℕ × ℕ)),
      IsBranchSpanning G (Finset.range G.n) (Finset.range G.m) X hXnd
        (reqOf out.r) numBr numJn allV allE allJ ∧
      (∀ p, p ∈ allV ↔ ∃ w ∈ vis, p ∈ (outOf w).ctxV) ∧
      (∀ p, p ∈ allJ ↔ ∃ w ∈ vis, p ∈ (outOf w).ctxJ) := by
  classical
  have hT := out.hLean.1.2.2.1
  -- Strong induction on `(rocSubNodes hT out.r u).card`
  have hind : ∀ n, ∀ u : Fin out.D.k, (rocSubNodes hT out.r u).card = n → u ∈ vis →
      ∃ (vL eL jL : List (ℕ × ℕ)),
        IsBranchSpanning G (rocSubV hT out.r u) (rocSubE G hT out.r out.dist out.high u)
          (rocModelBagView hG hXnd out hinv hfl0 u.1 u.2).S
          (rocModelBagView hG hXnd out hinv hfl0 u.1 u.2).hS_nd
          (reqOf u) numBr numJn vL eL jL ∧
        (∀ p, p ∈ vL ↔ ∃ w ∈ vis, w ∈ rocSubNodes hT out.r u ∧ p ∈ (outOf w).ctxV) ∧
        (∀ p, p ∈ jL ↔ ∃ w ∈ vis, w ∈ rocSubNodes hT out.r u ∧ p ∈ (outOf w).ctxJ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hcard hu_vis
      let Vu := rocModelBagView hG hXnd out hinv hfl0 u.1 u.2
      let C := childrenFun out.par out.r.1 out.D.k u.1
      have hC_lt : ∀ i < C.length, C.getD i 0 < out.D.k := fun i hi =>
        (mem_childrenFun_iff.mp (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).1
      have hpart := rocSubNodes_child_partition hT out.r out.hpar u
      have hsub_inter := rocSubV_child_inter (X := X) out.hD_G out.r out.hpar out.hhigh u
      have hsub_part := rocSubVE_partition out.hD_G out.r out.hpar (dist := out.dist) (high := out.high) u
      have hstep := hcl.2.1 u hu_vis
      have hVu_chLen : Vu.chSeps.length = C.length := by
        change (C.map (sepFun X out.r.1 out.high (bagFun out.D))).length = C.length
        simp
      have hVu_B : Vu.B.toFinset = out.D.bag u.1 := by
        ext v
        change v ∈ (bagFun out.D u.1).toFinset ↔ v ∈ out.D.bag u.1
        rw [List.mem_toFinset]
        exact (mem_bag_iff_mem_bagFun out.D u.1 v).symm
      have hVu_OE : Vu.ownedE.toFinset = (ownedEdgeIdsFun G out.dist out.high u.1).toFinset := rfl
      -- For each child index `i < C.length`, obtain IH when `c_i ∈ vis`, else empty lists
      have hch_ex : ∀ i : ℕ, ∃ (vC eC jC : List (ℕ × ℕ)),
          ∀ (hi : i < C.length),
            let c : Fin out.D.k := ⟨C.getD i 0, hC_lt i hi⟩
            (c ∈ vis →
              IsBranchSpanning G (rocSubV hT out.r c) (rocSubE G hT out.r out.dist out.high c)
                (Vu.chSeps.getD i []) (by
                  have hsc := (Vu.hchSeps (Vu.chSeps.getD i []) (by
                    rw [List.getD_eq_getElem _ _ (by wr_omega)]
                    exact List.getElem_mem _)).1
                  exact hsc)
                (reqOf c) numBr numJn vC eC jC ∧
              (∀ p, p ∈ vC ↔ ∃ w ∈ vis, w ∈ rocSubNodes hT out.r c ∧ p ∈ (outOf w).ctxV) ∧
              (∀ p, p ∈ jC ↔ ∃ w ∈ vis, w ∈ rocSubNodes hT out.r c ∧ p ∈ (outOf w).ctxJ)) := by
        intro i
        by_cases hi : i < C.length
        · let c : Fin out.D.k := ⟨C.getD i 0, hC_lt i hi⟩
          by_cases hc_vis : c ∈ vis
          · have hc_mem : C.getD i 0 ∈ C := by
              rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
            have hssub : rocSubNodes hT out.r c ⊂ rocSubNodes hT out.r u := by
              rw [Finset.ssubset_iff_of_subset (hpart.1 _ hc_mem).2.2]
              exact ⟨u, mem_rocSubNodes_self hT out.r u, (hpart.1 _ hc_mem).2.1⟩
            have hlt_card : (rocSubNodes hT out.r c).card < n := hcard ▸ Finset.card_lt_card hssub
            obtain ⟨vC, eC, jC, hspC, hvC, hjC⟩ := ih _ hlt_card c rfl hc_vis
            refine ⟨vC, eC, jC, fun _ _ => ⟨?_, hvC, hjC⟩⟩
            have hsc_eq : Vu.chSeps.getD i [] = (rocModelBagView hG hXnd out hinv hfl0 c.1 c.2).S := by
              change (C.map (sepFun X out.r.1 out.high (bagFun out.D))).getD i [] =
                sepFun X out.r.1 out.high (bagFun out.D) (C.getD i 0)
              rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
            have hcongr : ∀ {S₁ S₂ : List ℕ} (hS : S₁ = S₂) {h₁ : S₁.Nodup} {h₂ : S₂.Nodup},
                IsBranchSpanning G (rocSubV hT out.r c) (rocSubE G hT out.r out.dist out.high c)
                  S₁ h₁ (reqOf c) numBr numJn vC eC jC →
                IsBranchSpanning G (rocSubV hT out.r c) (rocSubE G hT out.r out.dist out.high c)
                  S₂ h₂ (reqOf c) numBr numJn vC eC jC := by
              intro S₁ S₂ hS _ _ h; subst hS; exact h
            exact hcongr hsc_eq.symm hspC
          · exact ⟨[], [], [], fun _ h => absurd h hc_vis⟩
        · exact ⟨[], [], [], fun h => absurd h hi⟩
      choose vChild eChild jChild hch_spec using hch_ex
      let subV : ℕ → Finset ℕ := fun i =>
        if hi : i < C.length then rocSubV hT out.r ⟨C.getD i 0, hC_lt i hi⟩ else ∅
      let subE : ℕ → Finset ℕ := fun i =>
        if hi : i < C.length then rocSubE G hT out.r out.dist out.high ⟨C.getD i 0, hC_lt i hi⟩ else ∅
      have hglued := hstep.2.2.2.2.2.2.2.2 subV subE vChild eChild jChild
        (fun i hi => by
          have hiC : i < C.length := by rw [← hVu_chLen]; exact hi
          have hc_mem : C.getD i 0 ∈ C := by
            rw [List.getD_eq_getElem _ _ hiC]; exact List.getElem_mem hiC
          have hbas := rocSubGraphOrig_basic hG out.hD_G out.r out.hdist out.hhigh ⟨C.getD i 0, hC_lt i hiC⟩
          have hint := hsub_inter.1 (C.getD i 0) hc_mem (hC_lt i hiC)
          have hsc_eq : Vu.chSeps.getD i [] = sepFun X out.r.1 out.high (bagFun out.D) (C.getD i 0) := by
            change (C.map (sepFun X out.r.1 out.high (bagFun out.D))).getD i [] = _
            rw [List.getD_eq_getElem _ _ (by simp [hiC]), List.getElem_map, List.getD_eq_getElem _ _ hiC]
          simp only [subV, subE, hiC, ↓reduceDIte]
          change rocSubV hT out.r ⟨C.getD i 0, hC_lt i hiC⟩ ⊆ Finset.range G.n ∧
            rocSubE G hT out.r out.dist out.high ⟨C.getD i 0, hC_lt i hiC⟩ ⊆ Finset.range G.m ∧
            (Vu.chSeps.getD i []).toFinset ⊆ rocSubV hT out.r ⟨C.getD i 0, hC_lt i hiC⟩ ∧
            rocSubV hT out.r ⟨C.getD i 0, hC_lt i hiC⟩ ∩ Vu.B.toFinset = (Vu.chSeps.getD i []).toFinset ∧
            Disjoint (rocSubE G hT out.r out.dist out.high ⟨C.getD i 0, hC_lt i hiC⟩) Vu.ownedE.toFinset
          rw [hsc_eq, hVu_B, hVu_OE]
          exact ⟨hbas.1, hbas.2.1, hint.1, hint.2, hsub_part.1 i hiC⟩)
        (fun i hi j hj hij => by
          have hiC : i < C.length := by rw [← hVu_chLen]; exact hi
          have hjC : j < C.length := by rw [← hVu_chLen]; exact hj
          have hci_mem : C.getD i 0 ∈ C := by
            rw [List.getD_eq_getElem _ _ hiC]; exact List.getElem_mem hiC
          have hcj_mem : C.getD j 0 ∈ C := by
            rw [List.getD_eq_getElem _ _ hjC]; exact List.getElem_mem hjC
          have hne_c : C.getD i 0 ≠ C.getD j 0 := by
            rw [List.getD_eq_getElem _ _ hiC, List.getD_eq_getElem _ _ hjC]
            intro hEq
            exact hij ((List.Nodup.getElem_inj_iff (childrenFun_nodup out.par out.r.1 out.D.k u.1)).mp hEq)
          simp only [subV, subE, hiC, hjC, ↓reduceDIte]
          change rocSubV hT out.r ⟨C.getD i 0, hC_lt i hiC⟩ ∩ rocSubV hT out.r ⟨C.getD j 0, hC_lt j hjC⟩ ⊆ Vu.B.toFinset ∧
            Disjoint (rocSubE G hT out.r out.dist out.high ⟨C.getD i 0, hC_lt i hiC⟩)
              (rocSubE G hT out.r out.dist out.high ⟨C.getD j 0, hC_lt j hjC⟩)
          rw [hVu_B]
          exact ⟨hsub_inter.2 _ hci_mem _ hcj_mem hne_c (hC_lt i hiC) (hC_lt j hjC),
            hsub_part.2.1 i hiC j hjC hij⟩)
        (fun p hp hnd => by
          have hp_lt : p.1 < C.length := by rw [← hVu_chLen]; exact (hstep.2.1 p hp).1
          obtain ⟨hc_lt', hc_vis', hreq_eq'⟩ := hcl.2.2.1 u hu_vis p hp
          simp only [subV, subE, hp_lt, ↓reduceDIte]
          have hspec := (hch_spec p.1 hp_lt hc_vis').1
          have hreq_eq : reqOf ⟨C.getD p.1 0, hC_lt p.1 hp_lt⟩ = p.2 := by
            simpa [C] using hreq_eq'
          rw [hreq_eq] at hspec
          exact hspec)
      have hallV_eq : Vu.B.toFinset ∪ (Finset.range Vu.chSeps.length).biUnion subV = rocSubV hT out.r u := by
        rw [hVu_B, hVu_chLen]; exact hsub_part.2.2.1.symm
      have hallE_eq : Vu.ownedE.toFinset ∪ (Finset.range Vu.chSeps.length).biUnion subE =
          rocSubE G hT out.r out.dist out.high u := by
        rw [hVu_OE, hVu_chLen]; exact hsub_part.2.2.2.symm
      rw [hallV_eq, hallE_eq] at hglued
      refine ⟨(outOf u).ctxV ++ (outOf u).childTasks.flatMap fun p => vChild p.1,
        (outOf u).ctxE ++ (outOf u).childTasks.flatMap fun p => eChild p.1,
        (outOf u).ctxJ ++ (outOf u).childTasks.flatMap fun p => jChild p.1,
        hglued, ?_, ?_⟩
      · intro q
        simp only [List.mem_append, List.mem_flatMap]
        constructor
        · rintro (hq | ⟨p, hp, hqp⟩)
          · exact ⟨u, hu_vis, mem_rocSubNodes_self hT out.r u, hq⟩
          · have hp_lt : p.1 < C.length := by rw [← hVu_chLen]; exact (hstep.2.1 p hp).1
            obtain ⟨_, hc_vis', _⟩ := hcl.2.2.1 u hu_vis p hp
            obtain ⟨w, hwV, hwS, hqw⟩ := (hch_spec p.1 hp_lt hc_vis').2.1 q |>.mp hqp
            have hc_mem : C.getD p.1 0 ∈ C := by
              rw [List.getD_eq_getElem _ _ hp_lt]; exact List.getElem_mem hp_lt
            exact ⟨w, hwV, (hpart.1 _ hc_mem).2.2 hwS, hqw⟩
        · rintro ⟨w, hwV, hwS, hqw⟩
          by_cases hwu : w = u
          · subst hwu; exact Or.inl hqw
          · obtain ⟨cIdx, hcIdx, hc_lt, htask, hc_vis, hw_sub_c⟩ :=
              closedTrace_child_of_descendant hG hXnd out hinv hfl0 hcl hwV hwS hwu
            refine Or.inr ⟨(cIdx, reqOf ⟨C.getD cIdx 0, hc_lt⟩), htask, ?_⟩
            exact (hch_spec cIdx hcIdx hc_vis).2.1 q |>.mpr ⟨w, hwV, hw_sub_c, hqw⟩
      · intro q
        simp only [List.mem_append, List.mem_flatMap]
        constructor
        · rintro (hq | ⟨p, hp, hqp⟩)
          · exact ⟨u, hu_vis, mem_rocSubNodes_self hT out.r u, hq⟩
          · have hp_lt : p.1 < C.length := by rw [← hVu_chLen]; exact (hstep.2.1 p hp).1
            obtain ⟨_, hc_vis', _⟩ := hcl.2.2.1 u hu_vis p hp
            obtain ⟨w, hwV, hwS, hqw⟩ := (hch_spec p.1 hp_lt hc_vis').2.2 q |>.mp hqp
            have hc_mem : C.getD p.1 0 ∈ C := by
              rw [List.getD_eq_getElem _ _ hp_lt]; exact List.getElem_mem hp_lt
            exact ⟨w, hwV, (hpart.1 _ hc_mem).2.2 hwS, hqw⟩
        · rintro ⟨w, hwV, hwS, hqw⟩
          by_cases hwu : w = u
          · subst hwu; exact Or.inl hqw
          · obtain ⟨cIdx, hcIdx, hc_lt, htask, hc_vis, hw_sub_c⟩ :=
              closedTrace_child_of_descendant hG hXnd out hinv hfl0 hcl hwV hwS hwu
            refine Or.inr ⟨(cIdx, reqOf ⟨C.getD cIdx 0, hc_lt⟩), htask, ?_⟩
            exact (hch_spec cIdx hcIdx hc_vis).2.2 q |>.mpr ⟨w, hwV, hw_sub_c, hqw⟩
  obtain ⟨allV, allE, allJ, hsp_r, hallV, hallJ⟩ := hind _ out.r rfl hcl.1
  have hroot_orig := rocSubGraphOrig_root hG out.hD_G out.r out.hdist out.hhigh
  rw [hroot_orig.1, hroot_orig.2.1] at hsp_r
  have hS_r : (rocModelBagView hG hXnd out hinv hfl0 out.r.1 out.r.2).S = X :=
    sepFun_root X out.r.1 out.high (bagFun out.D)
  have hsp_r' : IsBranchSpanning G (Finset.range G.n) (Finset.range G.m) X hXnd
      (reqOf out.r) numBr numJn allV allE allJ := by
    have hcongr : ∀ {S₁ S₂ : List ℕ} (hS : S₁ = S₂) {h₁ : S₁.Nodup} {h₂ : S₂.Nodup},
        IsBranchSpanning G (Finset.range G.n) (Finset.range G.m) S₁ h₁ (reqOf out.r) numBr numJn allV allE allJ →
        IsBranchSpanning G (Finset.range G.n) (Finset.range G.m) S₂ h₂ (reqOf out.r) numBr numJn allV allE allJ := by
      intro S₁ S₂ hS _ _ h; subst hS; exact h
    exact hcongr hS_r hsp_r
  refine ⟨allV, allE, allJ, hsp_r', ?_, ?_⟩
  · intro p
    rw [hallV p]
    simp only [rocSubNodes_root, Finset.mem_univ, true_and]
  · intro p
    rw [hallJ p]
    simp only [rocSubNodes_root, Finset.mem_univ, true_and]

/-- Convert `IsBranchTree G V T` into `((branchTreeGraph G T).induce V).IsTree`. -/
theorem isBranchTree_to_isTree {G : Graph} {V : Finset ℕ} {T : List ℕ}
    (hBT : IsBranchTree G V T) :
    ((branchTreeGraph G T).induce (V : Set ℕ)).IsTree := by
  classical
  have hconn : ((branchTreeGraph G T).induce (V : Set ℕ)).Connected := by
    exact hBT.2.2.2.2.2.mono (fun _ _ h => by
      obtain ⟨hne, eid, heid, helt, hj⟩ := h
      exact ⟨hne, eid, heid, helt, (List.getD_eq_getElem _ (0, 0) helt).symm ▸ hj⟩)
  have hcard_e : (((branchTreeGraph G T).induce (V : Set ℕ)).edgeFinset).card ≤ T.length := by
    let fEdge : ℕ → Sym2 ↥(V : Set ℕ) := fun e =>
      if h : e ∈ T then
        s(⟨(G.edge ⟨e, (hBT.2.2.2.2.1 e h).1⟩).1, (hBT.2.2.2.2.1 e h).2.1⟩,
          ⟨(G.edge ⟨e, (hBT.2.2.2.2.1 e h).1⟩).2, (hBT.2.2.2.2.1 e h).2.2.1⟩)
      else
        let x0 := Classical.choice hconn.nonempty
        s(x0, x0)
    have hsub : ((branchTreeGraph G T).induce (V : Set ℕ)).edgeFinset ⊆ T.toFinset.image fEdge := by
      intro s hs
      induction s using Sym2.ind with
      | _ a b =>
        have hadj : (branchTreeGraph G T).Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp hs
        obtain ⟨_, eid, heid, helt, hj⟩ := hadj
        rw [List.getD_eq_getElem _ (0, 0) helt] at hj
        refine Finset.mem_image.mpr ⟨eid, List.mem_toFinset.mpr heid, ?_⟩
        simp only [fEdge, heid, ↓reduceDIte]
        rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
        · rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    calc _ ≤ (T.toFinset.image fEdge).card := Finset.card_le_card hsub
      _ ≤ T.toFinset.card := Finset.card_image_le
      _ = T.length := List.toFinset_card_of_nodup hBT.2.2.1
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_e' : Nat.card ↥((branchTreeGraph G T).induce (V : Set ℕ)).edgeSet =
      ((branchTreeGraph G T).induce (V : Set ℕ)).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; rfl
  have hVcard' : Nat.card ↥(V : Set ℕ) = V.card := by
    rw [Nat.card_eq_fintype_card]; simp
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  have hlenT : T.length + 1 = V.card := hBT.2.2.2.1
  wr_omega

/-- Array invariant maintained by `rocApplyLiftCtx` during the top-down DFS trace for root row `R`
(`b = R.graph.n`, `m₀ = R.graph.m`). -/
def RocTraceArrInv (n b m₀ : ℕ) (accV accJ : List (ℕ × ℕ)) (brId roots jArr : List ℕ) : Prop :=
  brId.length = n ∧ b ≤ roots.length ∧ m₀ ≤ jArr.length ∧
  (∀ v < n, brId.getD v 0 = 0 ↔ ∀ g, (g, v) ∉ accV) ∧
  (∀ v < n, brId.getD v 0 ≠ 0 → (brId.getD v 0 - 1, v) ∈ accV) ∧
  (∀ g < b, (∃ v, (g, v) ∈ accV) → (g, roots.getD g 0) ∈ accV) ∧
  (∀ j < m₀, (∃ eid, (j, eid) ∈ accJ) → (j, jArr.getD j 0) ∈ accJ)

/-- Clean non-dependent version: given `IsBranchSpanning` for the
root request `⟨R, List.range R.graph.n, List.range R.graph.m⟩` and `RocTraceArrInv`, produces
`Bs : List (Finset ℕ)` satisfying all preconditions of `rocRunBranchBfsSpec` plus the properties
needed to prove `RowWitness.IsValid G X R` after BFS. -/
theorem rocTrace_to_bfs_and_witness {G : Graph} {X : List ℕ} {hXnd : X.Nodup}
    {R : ConcreteRow} {allV allE allJ : List (ℕ × ℕ)} {brId roots jArr : List ℕ}
    (hsp : IsBranchSpanning G (Finset.range G.n) (Finset.range G.m) X hXnd
      ⟨R, List.range R.graph.n, List.range R.graph.m⟩ R.graph.n R.graph.m allV allE allJ)
    (harr : RocTraceArrInv G.n R.graph.n R.graph.m allV allJ brId roots jArr) :
    ∃ Bs : List (Finset ℕ),
      Bs.length = R.graph.n ∧
      (∀ u (hu : u < Bs.length),
        Bs[u]'hu ⊆ Finset.range G.n ∧
        G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
        (roots.take R.graph.n).getD u 0 ∈ Bs[u]'hu ∧
        (∀ v < G.n, brId.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu) ∧
        Bs[u]'hu ∩ X.toFinset = ((R.labels.getD u []).map fun i => X.getD i 0).toFinset) ∧
      (∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv)) ∧
      (∀ j : Fin R.graph.m,
        ∃ hlt : jArr.getD j.1 0 < G.m,
          ∃ a ∈ Bs.getD (R.graph.edge j).1 ∅,
          ∃ b ∈ Bs.getD (R.graph.edge j).2 ∅,
            Joins (G.edge ⟨jArr.getD j.1 0, hlt⟩) a b) := by
  obtain ⟨hR, vSet, eSet, jEdge, hvSub, hvLab, hvDisj, heProp, heConn, hjProp,
    hvAllBnd, hvIff, _, _, hjIn, hjOut⟩ := hsp
  let Bs : List (Finset ℕ) := (List.finRange R.graph.n).map vSet
  have hBs_len : Bs.length = R.graph.n := by simp [Bs]
  have hBs_get : ∀ u (hu : u < Bs.length), Bs[u]'hu = vSet ⟨u, hBs_len ▸ hu⟩ := fun u hu => by
    simp [Bs]
  have hgetB : ∀ x : Fin R.graph.n, (List.range R.graph.n).getD x.1 R.graph.n = x.1 := fun x => by
    rw [List.getD_eq_getElem _ _ (by simp [x.2]), List.getElem_range]
  have hgetJ : ∀ j : Fin R.graph.m, (List.range R.graph.m).getD j.1 R.graph.m = j.1 := fun j => by
    rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_range]
  have hvMem_allV : ∀ (x : Fin R.graph.n) (v : ℕ), (x.1, v) ∈ allV ↔ v ∈ vSet x := by
    intro x v
    rw [hvIff x.1 x.2 v]
    constructor
    · rintro ⟨y, hy, hv⟩
      rw [hgetB y] at hy
      have : y = x := Fin.ext hy
      rwa [← this]
    · intro hv; exact ⟨x, hgetB x, hv⟩
  refine ⟨Bs, hBs_len, ?_, ?_, ?_⟩
  · intro u hu
    have hu' : u < R.graph.n := hBs_len ▸ hu
    let uF : Fin R.graph.n := ⟨u, hu'⟩
    rw [hBs_get u hu]
    have hconn_G : G.IsConnectedSet (vSet uF : Set ℕ) := by
      refine (heConn uF).mono fun a b hab => ?_
      obtain ⟨hne, eid, _, helt, hj⟩ := hab
      refine ⟨hne, G.edges[eid]'helt, List.getElem_mem helt, ?_⟩
      rwa [List.getD_eq_getElem _ _ helt] at hj
    have hnonempty : (vSet uF).Nonempty := by
      obtain ⟨⟨v0, hv0⟩⟩ := hconn_G.nonempty
      exact ⟨v0, hv0⟩
    have hroot_mem : (roots.take R.graph.n).getD u 0 ∈ vSet uF := by
      obtain ⟨v0, hv0⟩ := hnonempty
      have hm := harr.2.2.2.2.2.1 u hu' ⟨v0, (hvMem_allV uF v0).mpr hv0⟩
      have hrt : (roots.take R.graph.n).getD u 0 = roots.getD u 0 := by
        have hrl : R.graph.n ≤ roots.length := harr.2.1
        rw [List.getD_eq_getElem _ _ (by simp [hrl, hu']), List.getElem_take,
          List.getD_eq_getElem _ _ (by wr_omega)]
      rw [hrt]
      exact (hvMem_allV uF _).mp hm
    refine ⟨hvSub uF, hconn_G, hroot_mem, ?_, hvLab uF⟩
    intro v hv_lt
    constructor
    · intro hbr
      have hnz : brId.getD v 0 ≠ 0 := by wr_omega
      have hm := harr.2.2.2.2.1 v hv_lt hnz
      rw [hbr, Nat.add_sub_cancel] at hm
      exact (hvMem_allV uF v).mp hm
    · intro hv_mem
      have hmemV : (u, v) ∈ allV := (hvMem_allV uF v).mpr hv_mem
      have hnz : brId.getD v 0 ≠ 0 := by
        intro h0
        exact ((harr.2.2.2.1 v hv_lt).mp h0) u hmemV
      have hm := harr.2.2.2.2.1 v hv_lt hnz
      have hg_lt : brId.getD v 0 - 1 < R.graph.n := hvAllBnd _ hm
      have hv_other : v ∈ vSet ⟨brId.getD v 0 - 1, hg_lt⟩ := (hvMem_allV ⟨brId.getD v 0 - 1, hg_lt⟩ v).mp hm
      have hEq : (⟨brId.getD v 0 - 1, hg_lt⟩ : Fin R.graph.n) = uF := by
        by_contra hne
        exact Finset.disjoint_left.mp (hvDisj _ _ hne) hv_other hv_mem
      have : brId.getD v 0 - 1 = u := congrArg Fin.val hEq
      wr_omega
  · intro u hu v hv huv
    rw [hBs_get u hu, hBs_get v hv]
    exact hvDisj _ _ (fun hEq => huv (congrArg Fin.val hEq))
  · intro j
    have hmemJ : (j.1, jEdge j) ∈ allJ := by
      have := hjIn j (by rw [hgetJ j]; exact j.2); rwa [hgetJ j] at this
    have harrJ := harr.2.2.2.2.2.2 j.1 j.2 ⟨jEdge j, hmemJ⟩
    obtain ⟨_, e', he', _, hlt, a, ha, b, hb, hjo⟩ := hjOut _ harrJ
    rw [hgetJ e'] at he'
    have he_eq : e' = j := Fin.ext he'
    subst e'
    have he1_lt : (R.graph.edge j).1 < R.graph.n := (hR.1.1 _ (List.getElem_mem j.2)).1
    have he2_lt : (R.graph.edge j).2 < R.graph.n := (hR.1.1 _ (List.getElem_mem j.2)).2
    refine ⟨hlt, a, ?_, b, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by wr_omega), hBs_get _ (by wr_omega)]; exact ha
    · rw [List.getD_eq_getElem _ _ (by wr_omega), hBs_get _ (by wr_omega)]; exact hb
    · rwa [List.getD_eq_getElem _ _ hlt] at hjo

/-- Combine `rocTrace_to_bfs_and_witness` with the output `(Qs, Ts)` of `rocRunBranchBfs` to
construct a valid `RowWitness` for `R` on `(G, X)`. -/
theorem rocRowWitness_of_bfs_direct {G : Graph} {X : List ℕ} {R : ConcreteRow}
    {Bs : List (Finset ℕ)} {Qs Ts : List (List ℕ)} {jArr : List ℕ}
    (hR : R.IsValid X.length)
    (hBs_len : Bs.length = R.graph.n)
    (hBs_sub : ∀ u (hu : u < Bs.length), Bs[u]'hu ⊆ Finset.range G.n)
    (hBs_lab : ∀ u (hu : u < Bs.length),
      Bs[u]'hu ∩ X.toFinset = ((R.labels.getD u []).map fun i => X.getD i 0).toFinset)
    (hBs_disj : ∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv))
    (hQs_len : Qs.length = R.graph.n)
    (hTs_len : Ts.length = R.graph.n)
    (hj_len : R.graph.m ≤ jArr.length)
    (hQT : ∀ u (hu : u < Bs.length),
      (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
      IsBranchTree G (Bs[u]'hu) (Ts.getD u []))
    (hJoin : ∀ j : Fin R.graph.m,
      ∃ hlt : jArr.getD j.1 0 < G.m,
        ∃ a ∈ Bs.getD (R.graph.edge j).1 ∅,
        ∃ b ∈ Bs.getD (R.graph.edge j).2 ∅,
          Joins (G.edge ⟨jArr.getD j.1 0, hlt⟩) a b) :
    ({ branches := Qs, branchTrees := Ts, joinEdges := jArr.take R.graph.m } : RowWitness).IsValid G X R := by
  refine ⟨hQs_len, hTs_len, by simp [hj_len], ?_, ?_, ?_⟩
  · intro u hu
    have huB : u < Bs.length := by wr_omega
    obtain ⟨hQnd, hQfin, hBT⟩ := hQT u huB
    refine ⟨hQnd, ?_, ?_, hBT.2.2.1, ?_, ?_⟩
    · intro v hv; rw [hQfin] at hv; exact Finset.mem_range.mp (hBs_sub u huB hv)
    · rw [hQfin]; exact hBs_lab u huB
    · intro eid heid
      obtain ⟨hlt, ha, hb, _⟩ := hBT.2.2.2.2.1 eid heid
      rw [hQfin, List.getD_eq_getElem _ _ hlt]; exact ⟨hlt, ha, hb⟩
    · rw [hQfin]; exact isBranchTree_to_isTree hBT
  · intro u hu v hv huv
    have huB : u < Bs.length := by wr_omega
    have hvB : v < Bs.length := by wr_omega
    rw [(hQT u huB).2.1, (hQT v hvB).2.1]
    exact hBs_disj u huB v hvB huv
  · intro j
    obtain ⟨hlt, a, ha, b, hb, hjo⟩ := hJoin j
    have htake_j : (jArr.take R.graph.m).getD j.1 0 = jArr.getD j.1 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hj_len, j.2]), List.getElem_take,
        List.getD_eq_getElem _ _ (by wr_omega)]
    have he1_lt : (R.graph.edge j).1 < Bs.length := by
      have h1 : (R.graph.edge j).1 < R.graph.n := (hR.1.1 _ (List.getElem_mem j.2)).1; wr_omega
    have he2_lt : (R.graph.edge j).2 < Bs.length := by
      have h2 : (R.graph.edge j).2 < R.graph.n := (hR.1.1 _ (List.getElem_mem j.2)).2; wr_omega
    rw [List.getD_eq_getElem _ _ he1_lt] at ha
    rw [List.getD_eq_getElem _ _ he2_lt] at hb
    refine ⟨by rw [htake_j]; exact hlt, a, by rw [(hQT _ he1_lt).2.1]; exact ha,
      b, by rw [(hQT _ he2_lt).2.1]; exact hb, ?_⟩
    convert hjo using 2; exact Fin.ext htake_j

/-! ## Section 3: Root-trace budgets, bag-sum bound, and `AlmostLinear` closure -/

/-- Uniform computable upper bound on `C_lift (|S_u|, d', eMax)` across all `|S_u| < m`. -/
def rocCLiftMax (C_lift : ℕ × ℕ × ℕ → ℕ) (m d' eMax : ℕ) : ℕ :=
  ((List.range m).map fun s => C_lift (s, d', eMax)).sum

theorem le_rocCLiftMax (C_lift : ℕ × ℕ × ℕ → ℕ) {s m d' eMax : ℕ} (hs : s < m) :
    C_lift (s, d', eMax) ≤ rocCLiftMax C_lift m d' eMax :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩)

/-- Per-bag `liftBagStep` heap/time budget bound for bag `u` during one root row trace. -/
def rocBagLiftBud (C_lift : ℕ × ℕ × ℕ → ℕ) (eBound : ℕ × ℕ → ℕ)
    {G : Graph} {X : List ℕ} {h d : ℕ}
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length)) (st : RocPostLoopState) (u : ℕ) : ℕ :=
  let m := rowsOrCliqueM h X.length
  let d' := rowsOrCliqueD' d h
  let eMax := rocEMaxOf eBound m d'
  rocCLiftMax C_lift m d' eMax *
    (rocBagJBound out eMax u + (st.recs u).tbl.length +
      (childrenFun out.par out.r.1 out.D.k u).length + rocMaxReqLen m d' + 1)

/-- Closed-form upper bound on the sum of `rocBagLiftBud` over all `k` bags (plus per-bag
DFS scan overhead) for a single kept root row. -/
noncomputable def rocOneRowLiftBud (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  let h := p.1; let a := p.2.1; let d := p.2.2
  let m := rowsOrCliqueM h a
  let d' := rowsOrCliqueD' d h
  let eMax := rocEMaxOf eBound m d'
  let cLift := rocCLiftMax C_lift m d' eMax
  let L := C_lean m * (N + 1) + C'_lean * (N + a * a + 1)
  let loopBud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag p N
  let sumInner := L + N + L * (eMax + eMax * eMax + rocMaxReqLen m d' + 3) + loopBud
  140 * (cLift * sumInner + L) + 400 * L + rocMaxReqLen m d' + 500

/-- Total budget (heap words and step credits) for `rocTraceRootTable` after `rocPostorderCore`. -/
noncomputable def rocRootTraceBud (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  let h := p.1; let a := p.2.1; let d := p.2.2
  let m := rowsOrCliqueM h a
  let L := C_lean m * (N + 1) + C'_lean * (N + a * a + 1)
  let loopBud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag p N
  let rowCnt := rocRowCountBound a d
  let oneRow := rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift p N +
    300 * rocMaxWitEntryLen N a d + 800 * N + 800 * (a + d) + 2000
  600 * N + 60 * L + 200 * loopBud + rowCnt * oneRow + 4 * (a + d) * (a + d) + 12 * (a + d) + 2000

/-- Total budget (heap words and step credits) for the full model-mode postorder pass `rocPassModel`. -/
noncomputable def rocPassModelBud (C_lean : ℕ → ℕ) (C'_lean : ℕ)
    (eBound C_tg : ℕ × ℕ → ℕ) (T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ)
    (T_m : ℕ × ℕ → ℕ) (T_t : ℕ → ℕ) (T_e T_q : ℕ × ℕ → ℕ)
    (C_lift : ℕ × ℕ × ℕ → ℕ) (p : ℕ × ℕ × ℕ) (N : ℕ) : ℕ :=
  rocPostCoreBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q p N +
  rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift p N + 600

/-- Sum of `childrenFun` lengths across all `k` bags is at most `k`. -/
theorem sum_childrenFun_length_le {G : Graph} {X : List ℕ} {m : ℕ}
    (out : RocPrepTreeOut G X m) :
    ((List.range out.D.k).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum ≤
      out.D.k := by
  let flat := (List.range out.D.k).flatMap fun u => childrenFun out.par out.r.1 out.D.k u
  have hlen_eq : flat.length =
      ((List.range out.D.k).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum := by
    simp [flat, List.length_flatMap]
  have hnd : flat.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => childrenFun_nodup out.par out.r.1 out.D.k u, ?_⟩
    exact List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne c hc₁ hc₂ => by
      have h1 := (mem_childrenFun_iff.mp hc₁).2.2
      have h2 := (mem_childrenFun_iff.mp hc₂).2.2
      exact hne (h1.symm.trans h2)
  have hsub : flat.toFinset ⊆ Finset.range out.D.k := by
    intro c hc
    obtain ⟨u, _, hcu⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hc)
    exact Finset.mem_range.mpr (mem_childrenFun_iff.mp hcu).1
  calc _ = flat.length := hlen_eq.symm
    _ = flat.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range out.D.k).card := Finset.card_le_card hsub
    _ = out.D.k := Finset.card_range out.D.k

/-- Sum of per-bag `liftBagStep` budgets across all `u < out.D.k` is bounded by `cLift * sumInner`. -/
theorem rocTrace_sum_liftBud_le {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {C_lift : ℕ × ℕ × ℕ → ℕ}
    {G : Graph} {X : List ℕ} {h d hp2 : ℕ}
    (_hG : G.IsValid)
    (out : RocPrepTreeOut G X (rowsOrCliqueM h X.length))
    {st : RocPostLoopState}
    (hk_le : out.D.k ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
      C'_lean * (G.size + X.length * X.length + 1))
    (hb_le : totalBagSize out.D ≤ C_lean (rowsOrCliqueM h X.length) * (G.size + 1) +
      C'_lean * (G.size + X.length * X.length + 1))
    (hinv : RocPostLoopInv eBound C_tg T_bag out 1 h d
      (hp2 + G.n + out.D.k + out.D.k + 3)
      (hp2 + rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size) out.D.k st)
    (hfl0 : st.flag = 0) :
    let m := rowsOrCliqueM h X.length
    let d' := rowsOrCliqueD' d h
    let eMax := rocEMaxOf eBound m d'
    let cLift := rocCLiftMax C_lift m d' eMax
    let L := C_lean m * (G.size + 1) + C'_lean * (G.size + X.length * X.length + 1)
    let loopBud := rocPostLoopBud C_lean C'_lean eBound C_tg T_bag (h, X.length, d) G.size
    (Finset.univ.sum fun u : Fin out.D.k => rocBagLiftBud C_lift eBound (d := d) out st u.1) ≤
      cLift * (L + G.size + L * (eMax + eMax * eMax + rocMaxReqLen m d' + 3) + loopBud) := by
  intro m d' eMax cLift L loopBud
  have hsum_range : ∀ (f : ℕ → ℕ) (n : ℕ), (Finset.range n).sum f = ((List.range n).map f).sum := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ih]
  rw [Fin.sum_univ_eq_sum_range, hsum_range]
  -- Pull `cLift` out of the sum
  have hpull : ((List.range out.D.k).map fun u => rocBagLiftBud C_lift eBound (d := d) out st u).sum =
      cLift * ((List.range out.D.k).map fun u =>
        rocBagJBound out eMax u + (st.recs u).tbl.length +
          (childrenFun out.par out.r.1 out.D.k u).length + rocMaxReqLen m d' + 1).sum := by
    have hmul_sum : ∀ (c : ℕ) (L0 : List ℕ) (f : ℕ → ℕ),
        (L0.map fun u => c * f u).sum = c * (L0.map f).sum := by
      intro c L0 f
      induction L0 with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    exact hmul_sum cLift (List.range out.D.k) _
  rw [hpull]
  apply Nat.mul_le_mul_left cLift
  -- Split the inner sum into 4 pieces
  have hsplit : ∀ (f₁ f₂ : ℕ → ℕ) (L0 : List ℕ),
      (L0.map fun u => f₁ u + f₂ u).sum = (L0.map f₁).sum + (L0.map f₂).sum := by
    intro f₁ f₂ L0
    induction L0 with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; wr_omega
  rw [hsplit, hsplit, hsplit, hsplit]
  -- Piece 1: `∑ rocBagJBound` directly from `totalBagSize`, `G.m`, and `sum_childrenFun_length_le`
  have hJ_sum : ((List.range out.D.k).map fun u => rocBagJBound out eMax u).sum ≤
      totalBagSize out.D + G.m + out.D.k * (eMax + eMax * eMax) := by
    have hsplitJ : ((List.range out.D.k).map fun u => rocBagJBound out eMax u).sum =
        ((List.range out.D.k).map fun u => (bagFun out.D u).length).sum +
        ((List.range out.D.k).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum +
        ((List.range out.D.k).map fun u =>
          (childrenFun out.par out.r.1 out.D.k u).length * (eMax + eMax * eMax)).sum := by
      unfold rocBagJBound; rw [hsplit, hsplit]
    have hbags : ((List.range out.D.k).map fun u => (bagFun out.D u).length).sum = totalBagSize out.D := by
      rw [totalBagSize_eq_sum]
      change ((List.range out.D.bags.length).map fun u => (out.D.bags.getD u []).length).sum =
        (out.D.bags.map List.length).sum
      suffices ∀ L0 : List (List ℕ),
          ((List.range L0.length).map fun u => (L0.getD u []).length).sum = (L0.map List.length).sum from
        this out.D.bags
      intro L0; induction L0 with
      | nil => simp
      | cons l ls ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        have htail : (List.map ((fun u => ((l :: ls).getD u []).length) ∘ Nat.succ) (List.range ls.length)) =
            (List.range ls.length).map fun u => (ls.getD u []).length :=
          List.map_congr_left fun _ _ => rfl
        rw [htail, ih]; rfl
    have hedges : ((List.range out.D.k).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum ≤ G.m := by
      let flatE := (List.range out.D.k).flatMap fun u => ownedEdgeIdsFun G out.dist out.high u
      have hlenE : flatE.length =
          ((List.range out.D.k).map fun u => (ownedEdgeIdsFun G out.dist out.high u).length).sum := by
        simp [flatE, List.length_flatMap]
      have hndE : flatE.Nodup := by
        rw [List.nodup_flatMap]
        refine ⟨fun u _ => ownedEdgeIdsFun_nodup G out.dist out.high u, ?_⟩
        exact List.nodup_range.imp_of_mem fun {u₁ u₂} _ _ hne e he₁ he₂ => by
          have h1 := (mem_ownedEdgeIdsFun_iff.mp he₁).2
          have h2 := (mem_ownedEdgeIdsFun_iff.mp he₂).2
          exact hne (h1.symm.trans h2)
      have hsubE : flatE.toFinset ⊆ Finset.range G.m := by
        intro e he
        obtain ⟨u, _, heu⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
        exact Finset.mem_range.mpr (mem_ownedEdgeIdsFun_iff.mp heu).1
      calc _ = flatE.length := hlenE.symm
        _ = flatE.toFinset.card := (List.toFinset_card_of_nodup hndE).symm
        _ ≤ (Finset.range G.m).card := Finset.card_le_card hsubE
        _ = G.m := Finset.card_range G.m
    have hch_mul : ((List.range out.D.k).map fun u =>
          (childrenFun out.par out.r.1 out.D.k u).length * (eMax + eMax * eMax)).sum =
        ((List.range out.D.k).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum *
          (eMax + eMax * eMax) := by
      have hrm : ∀ (L0 : List ℕ) (f : ℕ → ℕ) (c : ℕ),
          (L0.map fun u => f u * c).sum = (L0.map f).sum * c := by
        intro L0 f c; induction L0 with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
      exact hrm (List.range out.D.k) _ _
    have hch_le := Nat.mul_le_mul_right (eMax + eMax * eMax) (sum_childrenFun_length_le out)
    rw [hsplitJ, hbags, hch_mul]; wr_omega
  -- Piece 2: `∑ (st.recs u).tbl.length ≤ loopBud`
  have htbl_sum : ((List.range out.D.k).map fun u => (st.recs u).tbl.length).sum ≤ loopBud := by
    have h1 := rocModel_sum_tbl_length_le out hinv hfl0
    have h2 : st.curHp ≤ hp2 + loopBud := by
      have := hinv.2.2.2.1; dsimp only [loopBud]; wr_omega
    wr_omega
  -- Piece 3: `∑ (childrenFun u).length ≤ out.D.k`
  have hch_sum := sum_childrenFun_length_le out
  -- Piece 4: constant terms
  have hconst_r : ((List.range out.D.k).map fun _ => rocMaxReqLen m d').sum =
      out.D.k * rocMaxReqLen m d' := by simp
  have hconst_1 : ((List.range out.D.k).map fun _ => (1 : ℕ)).sum = out.D.k := by simp
  rw [hconst_r, hconst_1]
  have hGm_le : G.m ≤ G.size := by unfold Graph.size; wr_omega
  have hk_L : out.D.k ≤ L := hk_le
  have hb_L : totalBagSize out.D ≤ L := hb_le
  have hmul_L : out.D.k * (eMax + eMax * eMax + rocMaxReqLen m d' + 3) ≤
      L * (eMax + eMax * eMax + rocMaxReqLen m d' + 3) :=
    Nat.mul_le_mul_right _ hk_L
  have hdist_k : out.D.k * (eMax + eMax * eMax + rocMaxReqLen m d' + 3) =
      out.D.k * (eMax + eMax * eMax) + out.D.k * rocMaxReqLen m d' + 3 * out.D.k := by ring
  change ((List.range out.D.k).map fun u => rocBagJBound out eMax u).sum +
      ((List.range out.D.k).map fun u => (st.recs u).tbl.length).sum +
      ((List.range out.D.k).map fun u => (childrenFun out.par out.r.1 out.D.k u).length).sum +
      out.D.k * rocMaxReqLen m d' + out.D.k ≤ _
  wr_omega

-- Polymorphic `Computable` helpers for `AlmostLinear` closure of `rocPassModelBud`
private lemma rt_comp_add {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x + g x) :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma rt_comp_mul {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun x => f x * g x) :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma rt_comp_range_sum {α : Type} [Primcodable α] {g : α × ℕ → ℕ}
    (hg : Computable g) :
    Computable (fun p : α × ℕ => ((List.range p.2).map fun s => g (p.1, s)).sum) := by
  have hstep : Computable (fun x : (α × ℕ) × (ℕ × ℕ) => x.2.2 + g (x.1.1, x.2.1)) :=
    rt_comp_add (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
  have hrec := Computable.nat_rec (f := fun p : α × ℕ => p.2) (g := fun _ : α × ℕ => 0)
    (h := fun (p : α × ℕ) (r : ℕ × ℕ) => r.2 + g (p.1, r.1))
    Computable.snd (Computable.const 0) hstep
  have heq : (fun p : α × ℕ => ((List.range p.2).map fun s => g (p.1, s)).sum) =
      fun p => Nat.rec (motive := fun _ => ℕ) 0 (fun s acc => acc + g (p.1, s)) p.2 := by
    funext ⟨a, n⟩
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
  rwa [heq]

private lemma rt_comp_pair2 {f : ℕ → ℕ → ℕ} {g h : ℕ × ℕ × ℕ → ℕ}
    (hf : Computable (fun p : ℕ × ℕ => f p.1 p.2)) (hg : Computable g) (hh : Computable h) :
    Computable (fun x : ℕ × ℕ × ℕ => f (g x) (h x)) :=
  hf.comp (Computable.pair hg hh)

private lemma rt_comp_pair_fst_snd1 {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun x : ℕ × ℕ × ℕ => f (x.1, x.2.1)) :=
  hf.comp (Computable.pair Computable.fst (Computable.fst.comp Computable.snd))

private lemma rt_comp_pair_snd2_fst {f : ℕ × ℕ → ℕ} (hf : Computable f) :
    Computable (fun x : ℕ × ℕ × ℕ => f (x.2.2, x.1)) :=
  hf.comp (Computable.pair (Computable.snd.comp Computable.snd) Computable.fst)

private lemma rt_comp_m : Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueM x.1 x.2.1) :=
  rt_comp_pair_fst_snd1 computable_rowsOrCliqueM

private lemma rt_comp_d' : Computable (fun x : ℕ × ℕ × ℕ => rowsOrCliqueD' x.2.2 x.1) :=
  rt_comp_pair_snd2_fst computable_rowsOrCliqueD'

private lemma rt_comp_eMax {eBound : ℕ × ℕ → ℕ} (heB : Computable eBound) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1)) :=
  rt_comp_pair2 (computable_rocEMaxOf heB) rt_comp_m rt_comp_d'

private lemma rt_comp_triple3 {f : ℕ → ℕ → ℕ → ℕ} {g₁ g₂ g₃ : ℕ × ℕ × ℕ → ℕ}
    (hf : Computable (fun p : (ℕ × ℕ) × ℕ => f p.1.1 p.1.2 p.2))
    (hg₁ : Computable g₁) (hg₂ : Computable g₂) (hg₃ : Computable g₃) :
    Computable (fun x : ℕ × ℕ × ℕ => f (g₁ x) (g₂ x) (g₃ x)) :=
  hf.comp (Computable.pair (Computable.pair hg₁ hg₂) hg₃)

private lemma rt_comp_cLiftMax {C_lift : ℕ × ℕ × ℕ → ℕ} {eBound : ℕ × ℕ → ℕ}
    (hCl : Computable C_lift) (heB : Computable eBound) :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocCLiftMax C_lift (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1)
        (rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1))) := by
  let g : (ℕ × ℕ) × ℕ → ℕ := fun p => C_lift (p.2, p.1.1, p.1.2)
  have hg : Computable g :=
    hCl.comp (Computable.pair Computable.snd
      (Computable.pair (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst)))
  have hsum : Computable (fun q : (ℕ × ℕ) × ℕ => ((List.range q.2).map fun s => g (q.1, s)).sum) :=
    rt_comp_range_sum hg
  exact rt_comp_triple3 (f := fun d' eMax m => rocCLiftMax C_lift m d' eMax) hsum
    rt_comp_d' (rt_comp_eMax heB) rt_comp_m

private lemma rt_comp_maxReqLen :
    Computable (fun x : ℕ × ℕ × ℕ =>
      rocMaxReqLen (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1)) := by
  have hmd : Computable (fun x : ℕ × ℕ × ℕ =>
      rowsOrCliqueM x.1 x.2.1 + rowsOrCliqueD' x.2.2 x.1) := rt_comp_add rt_comp_m rt_comp_d'
  have hsq : Computable (fun x : ℕ × ℕ × ℕ =>
      3 * (rowsOrCliqueM x.1 x.2.1 + rowsOrCliqueD' x.2.2 x.1) *
        (rowsOrCliqueM x.1 x.2.1 + rowsOrCliqueD' x.2.2 x.1)) :=
    rt_comp_mul (rt_comp_mul (Computable.const 3) hmd) hmd
  have h2 : Computable (fun x : ℕ × ℕ × ℕ =>
      2 * (rowsOrCliqueM x.1 x.2.1 + rowsOrCliqueD' x.2.2 x.1)) :=
    rt_comp_mul (Computable.const 2) hmd
  exact rt_comp_add (rt_comp_add (rt_comp_add hsq h2) rt_comp_m) (Computable.const 6)

private lemma rt_comp_rowCnt :
    Computable (fun x : ℕ × ℕ × ℕ => rocRowCountBound x.2.1 x.2.2) :=
  computable_rocRowCountBound.comp Computable.snd

/-- `AlmostLinear` closure of `rocRootTraceBud`. -/
theorem almostLinear_rocRootTraceBud {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hCl : Computable C_lean) (heB : Computable eBound) (hCtg : Computable C_tg)
    (hT : AlmostLinear T_bag) (hClift : Computable C_lift) :
    AlmostLinear (rocRootTraceBud C_lean C'_lean eBound C_tg T_bag C_lift) := by
  have ha : Computable (fun x : ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
  have hd : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have had : Computable (fun x : ℕ × ℕ × ℕ => x.2.1 + x.2.2) := rt_comp_add ha hd
  have had2 : Computable (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.2.2) * (x.2.1 + x.2.2)) :=
    rt_comp_mul had had
  have ha2 : Computable (fun x : ℕ × ℕ × ℕ => x.2.1 * x.2.1) := rt_comp_mul ha ha
  have hCL : Computable (fun x : ℕ × ℕ × ℕ => C_lean (rowsOrCliqueM x.1 x.2.1)) :=
    hCl.comp rt_comp_m
  have hL_al : AlmostLinear (fun (x : ℕ × ℕ × ℕ) (N : ℕ) =>
      C_lean (rowsOrCliqueM x.1 x.2.1) * (N + 1) + C'_lean * (N + x.2.1 * x.2.1 + 1)) := by
    have h1 := AlmostLinear.mul_left hCL (AlmostLinear.linear_nat 1 1)
    have h2 := AlmostLinear.const_mul C'_lean
      (AlmostLinear.add (AlmostLinear.linear_nat 1 1) (AlmostLinear.of_computable_const ha2))
    refine AlmostLinear.of_le (fun x N => ?_) (AlmostLinear.add h1 h2)
    have h1N : 1 * N = N := Nat.one_mul N
    have h2N : N + x.2.1 * x.2.1 + 1 = N + 1 + x.2.1 * x.2.1 := by wr_omega
    rw [h1N, h2N]
  have hloop_al := almostLinear_rocPostLoopBud (C'_lean := C'_lean) hCl heB hCtg hT
  have heM := rt_comp_eMax heB
  have hMfac : Computable (fun x : ℕ × ℕ × ℕ =>
      let m := rowsOrCliqueM x.1 x.2.1
      let d' := rowsOrCliqueD' x.2.2 x.1
      let eMax := rocEMaxOf eBound m d'
      eMax + eMax * eMax + rocMaxReqLen m d' + 3) :=
    rt_comp_add (rt_comp_add (rt_comp_add heM (rt_comp_mul heM heM)) rt_comp_maxReqLen) (Computable.const 3)
  have hsumInner_al : AlmostLinear (fun (x : ℕ × ℕ × ℕ) (N : ℕ) =>
      let m := rowsOrCliqueM x.1 x.2.1
      let d' := rowsOrCliqueD' x.2.2 x.1
      let eMax := rocEMaxOf eBound m d'
      let L := C_lean m * (N + 1) + C'_lean * (N + x.2.1 * x.2.1 + 1)
      L + N + L * (eMax + eMax * eMax + rocMaxReqLen m d' + 3) +
        rocPostLoopBud C_lean C'_lean eBound C_tg T_bag x N) := by
    have hLM : AlmostLinear (fun (x : ℕ × ℕ × ℕ) (N : ℕ) =>
        (let m := rowsOrCliqueM x.1 x.2.1
         let d' := rowsOrCliqueD' x.2.2 x.1
         let eMax := rocEMaxOf eBound m d'
         eMax + eMax * eMax + rocMaxReqLen m d' + 3) *
        (C_lean (rowsOrCliqueM x.1 x.2.1) * (N + 1) + C'_lean * (N + x.2.1 * x.2.1 + 1))) :=
      AlmostLinear.mul_left hMfac hL_al
    refine AlmostLinear.of_le (fun x N => ?_)
      (AlmostLinear.add (AlmostLinear.add (AlmostLinear.add hL_al (AlmostLinear.linear_nat 1 0)) hLM) hloop_al)
    dsimp only
    have hmc :
        (C_lean (rowsOrCliqueM x.1 x.2.1) * (N + 1) + C'_lean * (N + x.2.1 * x.2.1 + 1)) *
          (rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) +
            rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) *
              rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) +
            rocMaxReqLen (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) + 3) =
        (rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) +
            rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) *
              rocEMaxOf eBound (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) +
            rocMaxReqLen (rowsOrCliqueM x.1 x.2.1) (rowsOrCliqueD' x.2.2 x.1) + 3) *
          (C_lean (rowsOrCliqueM x.1 x.2.1) * (N + 1) + C'_lean * (N + x.2.1 * x.2.1 + 1)) :=
      Nat.mul_comm _ _
    wr_omega
  have hcLift := rt_comp_cLiftMax hClift heB
  have honeLift_al : AlmostLinear (rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift) := by
    have h1 := AlmostLinear.const_mul 140
      (AlmostLinear.add (AlmostLinear.mul_left hcLift hsumInner_al) hL_al)
    have h2 := AlmostLinear.const_mul 400 hL_al
    have h3 := AlmostLinear.of_computable_const (rt_comp_add rt_comp_maxReqLen (Computable.const 500))
    refine AlmostLinear.of_le (fun x N => ?_) (AlmostLinear.add (AlmostLinear.add h1 h2) h3)
    unfold rocOneRowLiftBud; dsimp only; wr_omega
  have hwit_al : AlmostLinear (fun (x : ℕ × ℕ × ℕ) (N : ℕ) => rocMaxWitEntryLen N x.2.1 x.2.2) := by
    have hc : Computable (fun x : ℕ × ℕ × ℕ =>
        4 * (x.2.1 + x.2.2) * (x.2.1 + x.2.2) + 4 * (x.2.1 + x.2.2) + x.2.1 + 10) :=
      rt_comp_add (rt_comp_add (rt_comp_add
        (rt_comp_mul (rt_comp_mul (Computable.const 4) had) had)
        (rt_comp_mul (Computable.const 4) had)) ha) (Computable.const 10)
    refine AlmostLinear.of_le (fun x N => ?_)
      (AlmostLinear.add (AlmostLinear.linear_nat 2 0) (AlmostLinear.of_computable_const hc))
    unfold rocMaxWitEntryLen; wr_omega
  have honeRow_al : AlmostLinear (fun (x : ℕ × ℕ × ℕ) (N : ℕ) =>
      rocOneRowLiftBud C_lean C'_lean eBound C_tg T_bag C_lift x N +
        300 * rocMaxWitEntryLen N x.2.1 x.2.2 + 800 * N + 800 * (x.2.1 + x.2.2) + 2000) := by
    have h1 := AlmostLinear.add honeLift_al (AlmostLinear.const_mul 300 hwit_al)
    have h2 := AlmostLinear.add (AlmostLinear.linear_nat 800 2000)
      (AlmostLinear.of_computable_const (rt_comp_mul (Computable.const 800) had))
    refine AlmostLinear.of_le (fun x N => ?_) (AlmostLinear.add h1 h2)
    wr_omega
  have hrcRow := AlmostLinear.mul_left rt_comp_rowCnt honeRow_al
  have htail := AlmostLinear.of_computable_const
    (rt_comp_add (rt_comp_add
      (rt_comp_mul (Computable.const 4) had2)
      (rt_comp_mul (Computable.const 12) had)) (Computable.const 2000))
  have hhead := AlmostLinear.add
    (AlmostLinear.add (AlmostLinear.linear_nat 600 0) (AlmostLinear.const_mul 60 hL_al))
    (AlmostLinear.const_mul 200 hloop_al)
  refine AlmostLinear.of_le (fun x N => ?_)
    (AlmostLinear.add (AlmostLinear.add hhead hrcRow) htail)
  unfold rocRootTraceBud; dsimp only
  have : 4 * (x.2.1 + x.2.2) * (x.2.1 + x.2.2) = 4 * ((x.2.1 + x.2.2) * (x.2.1 + x.2.2)) := by ring
  wr_omega

/-- `AlmostLinear` closure of `rocPassModelBud`. -/
theorem almostLinear_rocPassModelBud {C_lean : ℕ → ℕ} {C'_lean : ℕ}
    {eBound C_tg : ℕ × ℕ → ℕ} {T_bag : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ → ℕ}
    {T_m : ℕ × ℕ → ℕ} {T_t : ℕ → ℕ} {T_e T_q : ℕ × ℕ → ℕ}
    {C_lift : ℕ × ℕ × ℕ → ℕ}
    (hCl : Computable C_lean) (heB : Computable eBound) (hCtg : Computable C_tg)
    (hT : AlmostLinear T_bag)
    (hTm : Computable T_m) (hTt : Computable T_t) (hTe : Computable T_e) (hTq : Computable T_q)
    (hClift : Computable C_lift) :
    AlmostLinear (rocPassModelBud C_lean C'_lean eBound C_tg T_bag T_m T_t T_e T_q C_lift) := by
  have h1 := almostLinear_rocPostCoreBud (C'_lean := C'_lean) hCl heB hCtg hT hTm hTt hTe hTq
  have h2 := almostLinear_rocRootTraceBud (C'_lean := C'_lean) hCl heB hCtg hT hClift
  refine AlmostLinear.of_le (fun x N => ?_)
    (AlmostLinear.add (AlmostLinear.add h1 h2) (AlmostLinear.linear_nat 0 600))
  unfold rocPassModelBud; wr_omega

/-! ## Section 4: Low-level Word-RAM helpers for root tracing -/

/-- Advance `ptr` past an encoded `LiftReq` (`Graph.encode ++ encLists labels ++ encList brIds ++
encList jnIds`), returning `ptr + req.encode.length`. -/
wram_def rocSkipLiftReq (skipListsP : ℕ) (ptr) {
  m0 := mem[ptr + 1]
  p1 := ptr + 2 + m0 + m0
  p2 := skipListsP(p1)
  bLen := mem[p2]
  p3 := p2 + 1 + bLen
  jLen := mem[p3]
  p4 := p3 + 1 + jLen
  return p4
}

def rocSkipLiftReqSpec (w : ℕ) : Spec LiftReq where
  pre := fun req args => ⨆ ptr : ℕ,
    ⌜args = [ptr] ∧ ptr + req.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ptr req.encode *
    $ ((30 * req.row.labels.length + 80 : ℕ) : ℤ)
  post := fun req args v => ⨆ ptr : ℕ,
    ⌜args = [ptr] ∧ v = ptr + req.encode.length⌝ *
    Assn.list ptr req.encode

private lemma edgeCells_length (ps : List (ℕ × ℕ)) : (edgeCells ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [edgeCells]
  | cons p tl ih =>
    change (p.1 :: p.2 :: edgeCells tl).length = 2 * (tl.length + 1)
    simp only [List.length_cons, ih]; wr_omega

theorem rocSkipLiftReq_meets {w : ℕ} {p : Program} {f skipListsP : ℕ}
    (hp : p.procs[f]? = some (rocSkipLiftReq skipListsP))
    (hskip : Meets w p skipListsP (rocSkipEncListsSpec w)) :
    Meets w p f (rocSkipLiftReqSpec w) := by
  sep_enter req with hptrW hw1
  have hG_len : req.row.graph.encode.length = 2 + 2 * req.row.graph.m := graph_encode_length _
  have hG_eq : req.row.graph.encode =
      [req.row.graph.n, req.row.graph.m] ++ edgeCells req.row.graph.edges := rfl
  have hec_len : (edgeCells req.row.graph.edges).length = 2 * req.row.graph.m :=
    edgeCells_length _
  have hreq_eq : Assn.list ptr req.encode =
      (ptr ↦ req.row.graph.n) * ((ptr + 1) ↦ req.row.graph.m) *
      Assn.list (ptr + 2) (edgeCells req.row.graph.edges) *
      Assn.list (ptr + 2 + 2 * req.row.graph.m) (encLists req.row.labels) *
      ((ptr + 2 + 2 * req.row.graph.m + (encLists req.row.labels).length) ↦ req.brIds.length) *
      Assn.list (ptr + 2 + 2 * req.row.graph.m + (encLists req.row.labels).length + 1) req.brIds *
      ((ptr + 2 + 2 * req.row.graph.m + (encLists req.row.labels).length + 1 + req.brIds.length) ↦ req.jnIds.length) *
      Assn.list (ptr + 2 + 2 * req.row.graph.m + (encLists req.row.labels).length + 1 + req.brIds.length + 1) req.jnIds := by
    unfold LiftReq.encode ConcreteRow.encode encList
    rw [Assn.list_append, Assn.list_append, Assn.list_append, hG_len]
    rw [hG_eq, Assn.list_append, Assn.list_cons, Assn.list_cons, Assn.list_nil, mul_one]
    rw [Assn.list_cons, Assn.list_cons]
    simp only [List.length_cons, List.length_nil, List.length_append, hec_len]
    rw [show ptr + (0 + 1 + 1) = ptr + 2 by wr_omega,
      show ptr + (2 + 2 * req.row.graph.m) = ptr + 2 + 2 * req.row.graph.m by wr_omega,
      show ptr + (0 + 1 + 1 + 2 * req.row.graph.m + (encLists req.row.labels).length) =
        ptr + 2 + 2 * req.row.graph.m + (encLists req.row.labels).length by wr_omega,
      show ptr + (0 + 1 + 1 + 2 * req.row.graph.m + (encLists req.row.labels).length + (req.brIds.length + 1)) =
        ptr + 2 + 2 * req.row.graph.m + (encLists req.row.labels).length + 1 + req.brIds.length by wr_omega]
    ac_rfl
  have hlen_tot : req.encode.length =
      2 + 2 * req.row.graph.m + (encLists req.row.labels).length +
      1 + req.brIds.length + 1 + req.jnIds.length := by
    unfold LiftReq.encode ConcreteRow.encode encList
    simp only [List.length_append, List.length_cons, hG_len]; wr_omega
  sep_apply hreq_eq
  sep_step -- m0 := mem[ptr + 1]
  sep_step -- p1 := ptr + 2 + m0 + m0
  have hp1_eq : p1 = ptr + 2 + 2 * req.row.graph.m := by wr_omega
  subst hp1_eq
  sep_step from req.row.labels -- p2 := skipListsP(p1)
  · sep_step -- bLen := mem[p2]
    sep_step -- p3 := p2 + 1 + bLen
    sep_step -- jLen := mem[p3]
    sep_step -- p4 := p3 + 1 + jLen
    sep_apply hreq_eq.symm
    sep_run

/-- Scan `out.ctxV` (updating `brId[v] := g + 1` and `roots[g] := v`), skip `out.ctxE`, and
scan `out.ctxJ` (updating `jArr[j] := eid`), returning the pointer to `out.childTasks.length`. -/
wram_def rocApplyLiftCtx (outPtr, brIdA, rootsA, jArrA) {
  cntV := mem[outPtr]
  p := outPtr + 1
  for i in 0 .. cntV {
    g := mem[p]
    v := mem[p + 1]
    mem[brIdA + v] := g + 1
    mem[rootsA + g] := v
    p := p + 2
  }
  cntE := mem[p]
  p := p + 1 + cntE + cntE
  cntJ := mem[p]
  p := p + 1
  for j in 0 .. cntJ {
    jid := mem[p]
    eid := mem[p + 1]
    mem[jArrA + jid] := eid
    p := p + 2
  }
  return p
}

/-- Named input for `rocApplyLiftCtxSpec`. -/
structure RocApplyLiftCtxInput where
  out : BagLiftOut
  n : ℕ
  b : ℕ
  m₀ : ℕ
  accV : List (ℕ × ℕ)
  accJ : List (ℕ × ℕ)
  brId : List ℕ
  roots : List ℕ
  jArr : List ℕ
  outPtr : ℕ
  brIdA : ℕ
  rootsA : ℕ
  jArrA : ℕ

/-- Cost of `rocApplyLiftCtx`. -/
def rocApplyLiftCtxCost (out : BagLiftOut) : ℕ :=
  45 * out.ctxV.length + 45 * out.ctxJ.length + 100

/-- Specification of `rocApplyLiftCtx`. -/
def rocApplyLiftCtxSpec (w : ℕ) : Spec RocApplyLiftCtxInput where
  pre := fun inp args =>
    ⌜args = [inp.outPtr, inp.brIdA, inp.rootsA, inp.jArrA] ∧
      RocTraceArrInv inp.n inp.b inp.m₀ inp.accV inp.accJ inp.brId inp.roots inp.jArr ∧
      (∀ p ∈ inp.out.ctxV, p.1 < inp.b ∧ p.2 < inp.n) ∧
      (∀ p ∈ inp.out.ctxJ, p.1 < inp.m₀) ∧
      inp.outPtr + inp.out.encode.length < 2 ^ w ∧
      inp.brIdA + inp.n < 2 ^ w ∧
      inp.rootsA + inp.roots.length < 2 ^ w ∧
      inp.jArrA + inp.jArr.length < 2 ^ w ∧
      inp.b + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.outPtr inp.out.encode *
    Assn.list inp.brIdA inp.brId *
    Assn.list inp.rootsA inp.roots *
    Assn.list inp.jArrA inp.jArr *
    $ (rocApplyLiftCtxCost inp.out : ℤ)
  post := fun inp args v => ⨆ (brId' : List ℕ) (roots' : List ℕ) (jArr' : List ℕ),
    let chTasksOff := (rocEncPairs inp.out.ctxV).length +
      (rocEncPairs inp.out.ctxE).length + (rocEncPairs inp.out.ctxJ).length
    ⌜args = [inp.outPtr, inp.brIdA, inp.rootsA, inp.jArrA] ∧
      v = inp.outPtr + chTasksOff ∧
      roots'.length = inp.roots.length ∧ jArr'.length = inp.jArr.length ∧
      RocTraceArrInv inp.n inp.b inp.m₀ (inp.out.ctxV ++ inp.accV) (inp.out.ctxJ ++ inp.accJ)
        brId' roots' jArr'⌝ *
    Assn.list inp.outPtr inp.out.encode *
    Assn.list inp.brIdA brId' *
    Assn.list inp.rootsA roots' *
    Assn.list inp.jArrA jArr'

private lemma edgeCells_getElem (ps : List (ℕ × ℕ)) {i : ℕ} (hi : i < ps.length) :
    (edgeCells ps)[2 * i]'(by rw [edgeCells_length]; wr_omega) = (ps[i]'hi).1 ∧
    (edgeCells ps)[2 * i + 1]'(by rw [edgeCells_length]; wr_omega) = (ps[i]'hi).2 := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p tl ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      have hi' : i < tl.length := by simpa using hi
      have h := ih hi'
      simpa [edgeCells, Nat.mul_succ] using h

private lemma rocEncPairs_length (ps : List (ℕ × ℕ)) :
    (rocEncPairs ps).length = 1 + 2 * ps.length := by
  unfold rocEncPairs; simp [edgeCells_length]; wr_omega

private lemma rocTraceArrInv_stepV {n b m₀ : ℕ} {accV accJ : List (ℕ × ℕ)} {brId roots jArr : List ℕ}
    (hinv : RocTraceArrInv n b m₀ accV accJ brId roots jArr)
    {g v : ℕ} (hg : g < b) (hv : v < n) :
    RocTraceArrInv n b m₀ ((g, v) :: accV) accJ (brId.set v (g + 1)) (roots.set g v) jArr := by
  obtain ⟨hbl, hrl, hjl, h0, hnz, hrt, hja⟩ := hinv
  have hbl_s : (brId.set v (g + 1)).length = n := by simp [hbl]
  have hrl_s : (roots.set g v).length = roots.length := by simp
  refine ⟨hbl_s, by wr_omega, hjl, ?_, ?_, ?_, hja⟩
  · intro u hu
    by_cases huv : u = v
    · subst huv
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_self (by wr_omega)]
      constructor
      · intro h; wr_omega
      · intro hall; exact absurd List.mem_cons_self (hall g)
    · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (Ne.symm huv) (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega), h0 u hu]
      constructor
      · intro hall g' hg'
        rcases List.mem_cons.mp hg' with hEq | hm
        · exact huv (congrArg Prod.snd hEq)
        · exact hall g' hm
      · intro hall g' hm; exact hall g' (List.mem_cons_of_mem _ hm)
  · intro u hu hne
    by_cases huv : u = v
    · subst huv
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_self (by wr_omega),
        Nat.add_sub_cancel]
      exact List.mem_cons_self
    · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (Ne.symm huv) (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)] at hne ⊢
      exact List.mem_cons_of_mem _ (hnz u hu hne)
  · intro g' hg' hex
    by_cases hgg : g' = g
    · subst hgg
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_self (by wr_omega)]
      exact List.mem_cons_self
    · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (Ne.symm hgg) (by wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
      obtain ⟨v', hv'⟩ := hex
      rcases List.mem_cons.mp hv' with hEq | hm
      · exact absurd (congrArg Prod.fst hEq) hgg
      · exact List.mem_cons_of_mem _ (hrt g' hg' ⟨v', hm⟩)

private lemma rocTraceArrInv_stepJ {n b m₀ : ℕ} {accV accJ : List (ℕ × ℕ)} {brId roots jArr : List ℕ}
    (hinv : RocTraceArrInv n b m₀ accV accJ brId roots jArr)
    {jid eid : ℕ} (hj : jid < m₀) :
    RocTraceArrInv n b m₀ accV ((jid, eid) :: accJ) brId roots (jArr.set jid eid) := by
  obtain ⟨hbl, hrl, hjl, h0, hnz, hrt, hja⟩ := hinv
  have hjl_s : (jArr.set jid eid).length = jArr.length := by simp
  refine ⟨hbl, hrl, by wr_omega, h0, hnz, hrt, ?_⟩
  intro j hj_lt hex
  by_cases hjj : j = jid
  · subst hjj
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_self (by wr_omega)]
    exact List.mem_cons_self
  · rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_ne (Ne.symm hjj) (by wr_omega),
      ← List.getD_eq_getElem _ _ (by wr_omega)]
    obtain ⟨e', he'⟩ := hex
    rcases List.mem_cons.mp he' with hEq | hm
    · exact absurd (congrArg Prod.fst hEq) hjj
    · exact List.mem_cons_of_mem _ (hja j hj_lt ⟨e', hm⟩)

private lemma rocTraceArrInv_perm {n b m₀ : ℕ} {accV₁ accV₂ accJ₁ accJ₂ : List (ℕ × ℕ)}
    {brId roots jArr : List ℕ}
    (hV : ∀ p, p ∈ accV₁ ↔ p ∈ accV₂) (hJ : ∀ p, p ∈ accJ₁ ↔ p ∈ accJ₂)
    (hinv : RocTraceArrInv n b m₀ accV₁ accJ₁ brId roots jArr) :
    RocTraceArrInv n b m₀ accV₂ accJ₂ brId roots jArr := by
  obtain ⟨hbl, hrl, hjl, h0, hnz, hrt, hja⟩ := hinv
  refine ⟨hbl, hrl, hjl,
    fun v hv => (h0 v hv).trans ⟨fun h g hm => h g ((hV _).mpr hm), fun h g hm => h g ((hV _).mp hm)⟩,
    fun v hv hne => (hV _).mp (hnz v hv hne),
    fun g hg ⟨v, hv⟩ => (hV _).mp (hrt g hg ⟨v, (hV _).mpr hv⟩),
    fun j hj ⟨e, he⟩ => (hJ _).mp (hja j hj ⟨e, (hJ _).mpr he⟩)⟩

theorem rocApplyLiftCtx_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocApplyLiftCtx) :
    Meets w p f (rocApplyLiftCtxSpec w) := by
  sep_enter inp with harr hctxV hctxJ houtW hbrW hrtW hjaW hbW hw1
  let cV := inp.out.ctxV
  let cE := inp.out.ctxE
  let cJ := inp.out.ctxJ
  let pV := inp.outPtr + 1
  let pE := pV + 2 * cV.length
  let pJ := pE + 1 + 2 * cE.length
  let pEnd := pJ + 1 + 2 * cJ.length
  have hout_len : inp.out.encode.length =
      (1 + 2 * cV.length) + (1 + 2 * cE.length) + (1 + 2 * cJ.length) +
      1 + (inp.out.childTasks.flatMap fun q => q.1 :: q.2.encode).length := by
    unfold BagLiftOut.encode
    simp only [List.length_append, List.length_cons, List.length_nil, rocEncPairs_length]
    dsimp only [cV, cE, cJ]
  have hout_sp : Assn.list inp.outPtr inp.out.encode =
      (inp.outPtr ↦ cV.length) *
      Assn.list pV (edgeCells cV) *
      (pE ↦ cE.length) *
      Assn.list (pE + 1) (edgeCells cE) *
      (pJ ↦ cJ.length) *
      Assn.list (pJ + 1) (edgeCells cJ) *
      Assn.list pEnd (inp.out.childTasks.length ::
        inp.out.childTasks.flatMap fun q => q.1 :: q.2.encode) := by
    unfold BagLiftOut.encode rocEncPairs
    rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append,
      Assn.list_cons inp.outPtr, Assn.list_cons, Assn.list_cons]
    simp only [List.length_cons, edgeCells_length, List.length_append, List.length_nil]
    rw [show inp.outPtr + (2 * inp.out.ctxV.length + 1) = pE by dsimp only [pE, pV, cV]; wr_omega,
      show inp.outPtr + (2 * inp.out.ctxV.length + 1 + (2 * inp.out.ctxE.length + 1)) = pJ by
        dsimp only [pJ, pE, pV, cV, cE]; wr_omega,
      show inp.outPtr + (2 * inp.out.ctxV.length + 1 + (2 * inp.out.ctxE.length + 1) +
          (2 * inp.out.ctxJ.length + 1)) = pEnd by
        dsimp only [pEnd, pJ, pE, pV, cV, cE, cJ]; wr_omega,
      show inp.outPtr + (2 * inp.out.ctxV.length + 1 + (2 * inp.out.ctxE.length + 1) +
          (2 * inp.out.ctxJ.length + 1) + (0 + 1)) = pEnd + 1 by
        dsimp only [pEnd, pJ, pE, pV, cV, cE, cJ]; wr_omega,
      Assn.list_cons pEnd inp.out.childTasks.length, Assn.list_nil, mul_one,
      Assn.list_cons pEnd inp.out.childTasks.length]
    dsimp only [pV, cV, cE, cJ]; ac_rfl
  have hecV_len : (edgeCells cV).length = 2 * cV.length := edgeCells_length cV
  have hecJ_len : (edgeCells cJ).length = 2 * cJ.length := edgeCells_length cJ
  sep_apply hout_sp
  sep_step -- cntV := mem[outPtr]
  sep_step -- p := outPtr + 1
  -- Loop 1 over `ctxV`
  sep_for (fun i (st : (ℕ × ℕ) × (List ℕ × List ℕ)) =>
    ⟨[inp.outPtr, inp.brIdA, inp.rootsA, inp.jArrA, cV.length, pV + 2 * i, i, st.1.1, st.1.2, 0, 0, 0, 0, 0],
     i ≤ cV.length ∧ st.2.2.length = inp.roots.length ∧
       RocTraceArrInv inp.n inp.b inp.m₀ ((cV.take i).reverse ++ inp.accV) inp.accJ st.2.1 st.2.2 inp.jArr,
     (35 * (cV.length - i) + 45 * cJ.length + 65 : ℤ),
     [(inp.outPtr ↦ cV.length), Assn.list pV (edgeCells cV),
      (pE ↦ cE.length), Assn.list (pE + 1) (edgeCells cE),
      (pJ ↦ cJ.length), Assn.list (pJ + 1) (edgeCells cJ),
      Assn.list pEnd (inp.out.childTasks.length ::
        inp.out.childTasks.flatMap fun q => q.1 :: q.2.encode),
      Assn.list inp.brIdA st.2.1, Assn.list inp.rootsA st.2.2, Assn.list inp.jArrA inp.jArr]⟩) with st
  · -- Body of Loop 1
    have hgi : (cV[i]'hhi).1 < inp.b ∧ (cV[i]'hhi).2 < inp.n := hctxV _ (List.getElem_mem hhi)
    have he12 := edgeCells_getElem cV hhi
    sep_step -- g := mem[p]
    sep_step -- v := mem[p + 1]
    have hg_eq : g = (cV[i]'hhi).1 := by rw [hg]; exact he12.1
    have hv_eq : v = (cV[i]'hhi).2 := by rw [hv]; exact he12.2
    subst hg_eq hv_eq
    have hbr_len : st.2.1.length = inp.n := hinv_2.1
    have hrt_len : inp.b ≤ st.2.2.length := hinv_2.2.1
    sep_step -- mem[brIdA + v] := g + 1
    sep_step -- mem[rootsA + g] := v
    sep_step -- p := p + 2
    have htake_s : (cV.take (i + 1)).reverse ++ inp.accV =
        (cV[i]'hhi) :: ((cV.take i).reverse ++ inp.accV) := by
      rw [List.take_succ_eq_append_getElem hhi, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.cons_append]
    have hinv_next := rocTraceArrInv_stepV hinv_2 hgi.1 hgi.2
    rw [← htake_s] at hinv_next
    exact hinv_next
  · -- After Loop 1: skip `ctxE`, then Loop 2 over `ctxJ`
    have htakeV : cV.take cV.length = cV := List.take_length
    have hinvV : RocTraceArrInv inp.n inp.b inp.m₀ (cV ++ inp.accV) inp.accJ st.2.1 st.2.2 inp.jArr := by
      refine rocTraceArrInv_perm (fun q => ?_) (fun _ => Iff.rfl) hinv_2
      rw [htakeV]; simp [List.mem_reverse]
    sep_step -- cntE := mem[p]
    sep_step -- p := p + 1 + cntE + cntE
    have hp_J : p_2 = pJ := by dsimp only [pJ, pE, pV]; wr_omega
    subst hp_J
    sep_step -- cntJ := mem[p]
    sep_step -- p := p + 1
    sep_for (fun j (st2 : (ℕ × ℕ) × List ℕ) =>
      ⟨[inp.outPtr, inp.brIdA, inp.rootsA, inp.jArrA, cV.length, pJ + 1 + 2 * j,
        cV.length, st.1.1, st.1.2, cE.length, cJ.length, j, st2.1.1, st2.1.2],
       j ≤ cJ.length ∧ st2.2.length = inp.jArr.length ∧
         RocTraceArrInv inp.n inp.b inp.m₀ (cV ++ inp.accV)
           ((cJ.take j).reverse ++ inp.accJ) st.2.1 st.2.2 st2.2,
       (35 * (cJ.length - j) + 25 : ℤ),
       [(inp.outPtr ↦ cV.length), Assn.list pV (edgeCells cV),
        (pE ↦ cE.length), Assn.list (pE + 1) (edgeCells cE),
        (pJ ↦ cJ.length), Assn.list (pJ + 1) (edgeCells cJ),
        Assn.list pEnd (inp.out.childTasks.length ::
          inp.out.childTasks.flatMap fun q => q.1 :: q.2.encode),
        Assn.list inp.brIdA st.2.1, Assn.list inp.rootsA st.2.2, Assn.list inp.jArrA st2.2]⟩) with st2
    · -- Body of Loop 2
      have hhiJ : j < cJ.length := by wr_omega
      have hji : (cJ[j]'hhiJ).1 < inp.m₀ := hctxJ _ (List.getElem_mem hhiJ)
      have he12 := edgeCells_getElem cJ hhiJ
      sep_step -- jid := mem[p]
      sep_step -- eid := mem[p + 1]
      have hjid_eq : jid = (cJ[j]'hhiJ).1 := by rw [hjid]; exact he12.1
      have heid_eq : eid = (cJ[j]'hhiJ).2 := by rw [heid]; exact he12.2
      subst hjid_eq heid_eq
      have hja_len : inp.m₀ ≤ st2.2.length := hinv_3_2.2.2.1
      sep_step -- mem[jArrA + jid] := eid
      sep_step -- p := p + 2
      have htake_s : (cJ.take (j + 1)).reverse ++ inp.accJ =
          (cJ[j]'hhiJ) :: ((cJ.take j).reverse ++ inp.accJ) := by
        rw [List.take_succ_eq_append_getElem hhiJ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.cons_append]
      have hinv_next := rocTraceArrInv_stepJ (eid := (cJ[j]'hhiJ).2) hinv_3_2 hji
      rw [← htake_s] at hinv_next
      exact hinv_next
    · -- Exit after Loop 2
      have htakeJ : cJ.take cJ.length = cJ := List.take_length
      have hinv_fin : RocTraceArrInv inp.n inp.b inp.m₀ (cV ++ inp.accV) (cJ ++ inp.accJ)
          st.2.1 st.2.2 st2.2 := by
        refine rocTraceArrInv_perm (fun _ => Iff.rfl) (fun q => ?_) hinv_3_2
        rw [htakeJ]; simp [List.mem_reverse]
      sep_apply hout_sp.symm
      sep_run
      simp only [rocEncPairs_length]; dsimp only [pJ, pE, pV, cV, cE, cJ]; wr_omega
  all_goals
    unfold rocApplyLiftCtxCost
    dsimp only [cV, cE, cJ] at *
    wr_omega

/-- Compute the start address of each child request inside `out.childTasks` encoded at `chTasksPtr`. -/
def rocChildTaskPtrs (p : ℕ) : List (ℕ × LiftReq) → List (ℕ × LiftReq × ℕ)
  | [] => []
  | (cIdx, req) :: rest => (cIdx, req, p + 1) :: rocChildTaskPtrs (p + 1 + req.encode.length) rest

theorem rocChildTaskPtrs_length (p : ℕ) (ts : List (ℕ × LiftReq)) :
    (rocChildTaskPtrs p ts).length = ts.length := by
  induction ts generalizing p with
  | nil => rfl
  | cons q tl ih => simp [rocChildTaskPtrs, ih]

/-- Pure separation-logic factorization of `Assn.list p (ts.flatMap fun q => q.1 :: q.2.encode)`
into child-index cell blocks plus the product of `Assn.list reqPtr req.encode` for each pushed child. -/
theorem rocChildTasks_split_assn (p : ℕ) (ts : List (ℕ × LiftReq)) :
    ∃ hdrBlk : Assn,
      Assn.list p (ts.flatMap fun q => q.1 :: q.2.encode) =
        hdrBlk * ((rocChildTaskPtrs p ts).map fun t => Assn.list t.2.2 t.2.1.encode).prod ∧
      hdrBlk * ((rocChildTaskPtrs p ts).map fun t => Assn.list t.2.2 t.2.1.encode).prod ≤
        Assn.block p (ts.flatMap fun q => q.1 :: q.2.encode).length := by
  induction ts generalizing p with
  | nil =>
    refine ⟨1, by simp [rocChildTaskPtrs], by simp [rocChildTaskPtrs]⟩
  | cons q tl ih =>
    obtain ⟨hdrTl, heqTl, hleTl⟩ := ih (p + 1 + q.2.encode.length)
    have hsplit : Assn.list p (((q :: tl).flatMap fun x => x.1 :: x.2.encode)) =
        (p ↦ q.1) * Assn.list (p + 1) q.2.encode *
        Assn.list (p + 1 + q.2.encode.length) (tl.flatMap fun x => x.1 :: x.2.encode) := by
      simp only [List.flatMap_cons, List.cons_append]
      rw [Assn.list_cons, Assn.list_append]; ac_rfl
    refine ⟨(p ↦ q.1) * hdrTl, ?_, ?_⟩
    · rw [hsplit, heqTl]
      simp only [rocChildTaskPtrs, List.map_cons, List.prod_cons]
      ac_rfl
    · rw [show (p ↦ q.1) * hdrTl * ((rocChildTaskPtrs p (q :: tl)).map fun t => Assn.list t.2.2 t.2.1.encode).prod =
          Assn.list p (((q :: tl).flatMap fun x => x.1 :: x.2.encode)) by
        rw [hsplit, heqTl]; simp only [rocChildTaskPtrs, List.map_cons, List.prod_cons]; ac_rfl]
      exact Assn.list_le_block rfl

/-- Push all child tasks from `chTasksPtr` onto `(stkBag, stkReq)` starting at `sp`,
translating each local child index `cIdx` to its global bag ID `chVal[chOff[u] + cIdx]`
and advancing through `childTasks` using `rocSkipLiftReq`. Returns the new stack pointer `sp'`. -/
wram_def rocPushLiftChildren (skipReqP : ℕ)
    (chOff, chVal, u, chTasksPtr, stkBag, stkReq, sp) {
  cBase := mem[chOff + u]
  tCnt := mem[chTasksPtr]
  p := chTasksPtr + 1
  for i in 0 .. tCnt {
    cIdx := mem[p]
    cBag := mem[chVal + cBase + cIdx]
    reqP := p + 1
    mem[stkBag + sp] := cBag
    mem[stkReq + sp] := reqP
    p := skipReqP(reqP)
    sp := sp + 1
  }
  return sp
}

/-- Named input for `rocPushLiftChildrenSpec`. -/
structure RocPushChildrenInput where
  k : ℕ
  u : ℕ
  chFun : ℕ → List ℕ
  tasks : List (ℕ × LiftReq)
  stkBag : List ℕ
  stkReq : List ℕ
  sp : ℕ
  chOff : ℕ
  chVal : ℕ
  chTasksPtr : ℕ
  stkBagA : ℕ
  stkReqA : ℕ

/-- Cost of `rocPushLiftChildren`. -/
def rocPushChildrenCost (tasks : List (ℕ × LiftReq)) : ℕ :=
  (tasks.map fun t => 30 * t.2.row.labels.length).sum + 140 * tasks.length + 100

/-- Specification of `rocPushLiftChildren`. -/
def rocPushLiftChildrenSpec (w : ℕ) : Spec RocPushChildrenInput where
  pre := fun inp args =>
    let flat := inp.tasks.flatMap fun q => q.1 :: q.2.encode
    ⌜args = [inp.chOff, inp.chVal, inp.u, inp.chTasksPtr, inp.stkBagA, inp.stkReqA, inp.sp] ∧
      inp.u < inp.k ∧
      (∀ t ∈ inp.tasks, t.1 < (inp.chFun inp.u).length) ∧
      inp.sp + inp.tasks.length ≤ inp.stkBag.length ∧
      inp.stkReq.length = inp.stkBag.length ∧
      inp.chOff + inp.k + 1 < 2 ^ w ∧
      inp.chVal + start inp.chFun inp.k < 2 ^ w ∧
      inp.chTasksPtr + 1 + flat.length < 2 ^ w ∧
      inp.stkBagA + inp.stkBag.length < 2 ^ w ∧
      inp.stkReqA + inp.stkReq.length < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.adj inp.chOff inp.chVal inp.k inp.chFun *
    Assn.list inp.chTasksPtr (inp.tasks.length :: flat) *
    Assn.list inp.stkBagA inp.stkBag *
    Assn.list inp.stkReqA inp.stkReq *
    $ (rocPushChildrenCost inp.tasks : ℤ)
  post := fun inp args v =>
    let flat := inp.tasks.flatMap fun q => q.1 :: q.2.encode
    let pushed := rocChildTaskPtrs (inp.chTasksPtr + 1) inp.tasks
    let newBags := pushed.map fun t => (inp.chFun inp.u).getD t.1 0
    let newReqs := pushed.map fun t => t.2.2
    ⌜args = [inp.chOff, inp.chVal, inp.u, inp.chTasksPtr, inp.stkBagA, inp.stkReqA, inp.sp] ∧
      v = inp.sp + inp.tasks.length⌝ *
    Assn.adj inp.chOff inp.chVal inp.k inp.chFun *
    Assn.list inp.chTasksPtr (inp.tasks.length :: flat) *
    Assn.list inp.stkBagA (inp.stkBag.take inp.sp ++ newBags ++ inp.stkBag.drop (inp.sp + inp.tasks.length)) *
    Assn.list inp.stkReqA (inp.stkReq.take inp.sp ++ newReqs ++ inp.stkReq.drop (inp.sp + inp.tasks.length))

private lemma rocChildTaskPtrs_take_succ (p : ℕ) (ts : List (ℕ × LiftReq)) {i : ℕ} (hi : i < ts.length) :
    let offI := ((ts.take i).flatMap fun q => q.1 :: q.2.encode).length
    rocChildTaskPtrs p (ts.take (i + 1)) =
      rocChildTaskPtrs p (ts.take i) ++ [( (ts[i]'hi).1, (ts[i]'hi).2, p + offI + 1 )] := by
  induction ts generalizing p i with
  | nil => simp at hi
  | cons q tl ih =>
    cases i with
    | zero => simp [rocChildTaskPtrs]
    | succ i =>
      have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
      have h := ih (p + 1 + q.2.encode.length) hi'
      simp only [List.take_succ_cons, rocChildTaskPtrs, List.cons_append, List.getElem_cons_succ,
        List.flatMap_cons, List.length_append, List.length_cons] at h ⊢
      rw [h]
      have haddr : p + 1 + q.2.encode.length +
          (List.flatMap (fun q => q.1 :: q.2.encode) (List.take i tl)).length + 1 =
          p + (q.2.encode.length + (List.flatMap (fun q => q.1 :: q.2.encode) (List.take i tl)).length + 1) + 1 := by
        wr_omega
      rw [haddr]

private lemma rt_list_set_append_mid {α : Type} (l1 l2 : List α) (a b : α) {n : ℕ}
    (h : l1.length = n) : (l1 ++ a :: l2).set n b = l1 ++ b :: l2 := by
  subst h
  induction l1 with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem rocPushLiftChildren_meets {w : ℕ} {p : Program} {f skipReqP : ℕ}
    (hp : p.procs[f]? = some (rocPushLiftChildren skipReqP))
    (hskip : Meets w p skipReqP (rocSkipLiftReqSpec w)) :
    Meets w p f (rocPushLiftChildrenSpec w) := by
  sep_enter inp with hu hts hsp_le hstk_eq hchOffW hchValW hchTW hsbW hsrW hw1
  let flat := inp.tasks.flatMap fun q => q.1 :: q.2.encode
  have hoff_len : (offsets inp.k inp.chFun).length = inp.k + 1 := length_offsets inp.k inp.chFun
  have hcons : Assn.list inp.chTasksPtr (inp.tasks.length :: flat) =
      (inp.chTasksPtr ↦ inp.tasks.length) * Assn.list (inp.chTasksPtr + 1) flat :=
    Assn.list_cons _ _ _
  have hadj_un : Assn.adj inp.chOff inp.chVal inp.k inp.chFun =
      Assn.list inp.chOff (offsets inp.k inp.chFun) *
      Assn.list inp.chVal (targets inp.k inp.chFun) := rfl
  sep_apply hadj_un
  sep_apply hcons
  sep_step -- cBase := mem[chOff + u]
  have hcBase_eq : cBase = start inp.chFun inp.u := by
    rw [hcBase]; simp [offsets]
  subst hcBase_eq
  sep_step -- tCnt := mem[chTasksPtr]
  subst tCnt
  sep_step -- p := chTasksPtr + 1
  subst p_1
  sep_apply (show Assn.list (inp.chTasksPtr + 1) flat =
      Assn.list (inp.chTasksPtr + 1) [] *
      Assn.list (inp.chTasksPtr + 1 + 0) (inp.tasks.flatMap fun q => q.1 :: q.2.encode) by
    simp [flat])
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    let pref := inp.tasks.take i
    let suf := inp.tasks.drop i
    let offI := (pref.flatMap fun q => q.1 :: q.2.encode).length
    let pushedI := rocChildTaskPtrs (inp.chTasksPtr + 1) pref
    let remCost : ℕ := (suf.map fun t => 30 * t.2.row.labels.length).sum + 130 * suf.length
    ⟨[inp.chOff, inp.chVal, inp.u, inp.chTasksPtr, inp.stkBagA, inp.stkReqA, inp.sp + i,
      start inp.chFun inp.u, inp.tasks.length, inp.chTasksPtr + 1 + offI, i, st.1, st.2.1, st.2.2],
     i ≤ inp.tasks.length,
     ((remCost : ℤ) + 25),
     [Assn.list inp.chOff (offsets inp.k inp.chFun),
      Assn.list inp.chVal (targets inp.k inp.chFun),
      (inp.chTasksPtr ↦ inp.tasks.length),
      Assn.list (inp.chTasksPtr + 1) (pref.flatMap fun q => q.1 :: q.2.encode),
      Assn.list (inp.chTasksPtr + 1 + offI) (suf.flatMap fun q => q.1 :: q.2.encode),
      Assn.list inp.stkBagA
        (inp.stkBag.take inp.sp ++ (pushedI.map fun t => (inp.chFun inp.u).getD t.1 0) ++
          inp.stkBag.drop (inp.sp + i)),
      Assn.list inp.stkReqA
        (inp.stkReq.take inp.sp ++ (pushedI.map fun t => t.2.2) ++
          inp.stkReq.drop (inp.sp + i))]⟩) with st
  · -- Body
    have hsuf_cons : inp.tasks.drop i = (inp.tasks[i]'hhi) :: inp.tasks.drop (i + 1) :=
      List.drop_eq_getElem_cons hhi
    let curT := inp.tasks[i]'hhi
    let offI := ((inp.tasks.take i).flatMap fun q => q.1 :: q.2.encode).length
    have hsuf_sp : Assn.list (inp.chTasksPtr + 1 + offI)
        ((inp.tasks.drop i).flatMap fun q => q.1 :: q.2.encode) =
        ((inp.chTasksPtr + 1 + offI) ↦ curT.1) *
        Assn.list (inp.chTasksPtr + 1 + offI + 1) curT.2.encode *
        Assn.list (inp.chTasksPtr + 1 + offI + 1 + curT.2.encode.length)
          ((inp.tasks.drop (i + 1)).flatMap fun q => q.1 :: q.2.encode) := by
      rw [hsuf_cons, List.flatMap_cons, List.cons_append, Assn.list_cons, Assn.list_append]
      ac_rfl
    have hcIdx_lt : curT.1 < (inp.chFun inp.u).length := hts curT (List.getElem_mem hhi)
    have htar_idx : start inp.chFun inp.u + curT.1 < (targets inp.k inp.chFun).length := by
      rw [length_targets]
      have h1 : start inp.chFun (inp.u + 1) = start inp.chFun inp.u + (inp.chFun inp.u).length :=
        start_succ inp.chFun inp.u
      have h2 : start inp.chFun (inp.u + 1) ≤ start inp.chFun inp.k := start_mono inp.chFun (by wr_omega)
      wr_omega
    have hreq_end_lt : inp.chTasksPtr + 1 +
        ((inp.tasks.take i).flatMap fun q => q.1 :: q.2.encode).length + 1 + curT.2.encode.length < 2 ^ w := by
      have h1 : inp.tasks = inp.tasks.take i ++ (curT :: inp.tasks.drop (i + 1)) := by
        rw [← hsuf_cons, List.take_append_drop]
      have h2 := congrArg (fun L => (L.flatMap fun q => q.1 :: q.2.encode).length) h1
      simp only [List.flatMap_append, List.flatMap_cons, List.length_append, List.length_cons] at h2
      wr_omega
    sep_apply hsuf_sp
    sep_step -- cIdx := mem[p]
    sep_step -- cBag := mem[chVal + cBase + cIdx]
    have hcBag_eq : cBag = (inp.chFun inp.u).getD curT.1 0 := by
      rw [hcBag, ← List.getD_eq_getElem _ 0, targets_getD hu hcIdx_lt, List.getD_eq_getElem _ _ hcIdx_lt]
    subst hcBag_eq
    sep_step -- reqP := p + 1
    subst reqP
    have hsb_len : (inp.stkBag.take inp.sp ++
        ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take i)).map fun t =>
          (inp.chFun inp.u).getD t.1 0) ++
        inp.stkBag.drop (inp.sp + i)).length = inp.stkBag.length := by
      simp [rocChildTaskPtrs_length]; wr_omega
    have hsr_len : (inp.stkReq.take inp.sp ++
        ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take i)).map fun t => t.2.2) ++
        inp.stkReq.drop (inp.sp + i)).length = inp.stkReq.length := by
      simp [rocChildTaskPtrs_length]; wr_omega
    sep_step -- mem[stkBag + sp] := cBag
    sep_step -- mem[stkReq + sp] := reqP
    have hrem_eq : ((inp.tasks.drop i).map fun t => 30 * t.2.row.labels.length).sum =
        30 * curT.2.row.labels.length +
        ((inp.tasks.drop (i + 1)).map fun t => 30 * t.2.row.labels.length).sum := by
      rw [hsuf_cons, List.map_cons, List.sum_cons]
    sep_step from curT.2 -- p := skipReqP(reqP)
    · -- Merge `curT` into `pref` and advance `pushedI`, then step `sp := sp + 1`
      have hpref_merge :
          Assn.list (inp.chTasksPtr + 1) ((inp.tasks.take i).flatMap fun q => q.1 :: q.2.encode) *
          ((inp.chTasksPtr + 1 + offI) ↦ curT.1) *
          Assn.list (inp.chTasksPtr + 1 + offI + 1) curT.2.encode =
          Assn.list (inp.chTasksPtr + 1) ((inp.tasks.take (i + 1)).flatMap fun q => q.1 :: q.2.encode) := by
        rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
          Assn.list_append, Assn.list_cons]
        dsimp only [offI, curT]; ac_rfl
      have hoff_succ : ((inp.tasks.take (i + 1)).flatMap fun q => q.1 :: q.2.encode).length =
          offI + 1 + curT.2.encode.length := by
        rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
          List.length_append, List.length_cons]; dsimp only [offI, curT]; wr_omega
      have hpush_succ := rocChildTaskPtrs_take_succ (inp.chTasksPtr + 1) inp.tasks hhi
      have hsb_set :
          (inp.stkBag.take inp.sp ++
            ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take i)).map fun t =>
              (inp.chFun inp.u).getD t.1 0) ++
            inp.stkBag.drop (inp.sp + i)).set (inp.sp + i) ((inp.chFun inp.u).getD curT.1 0) =
          inp.stkBag.take inp.sp ++
            ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take (i + 1))).map fun t =>
              (inp.chFun inp.u).getD t.1 0) ++
            inp.stkBag.drop (inp.sp + (i + 1)) := by
        have hplen : (inp.stkBag.take inp.sp ++
            ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take i)).map fun t =>
              (inp.chFun inp.u).getD t.1 0)).length = inp.sp + i := by
          simp [rocChildTaskPtrs_length]; wr_omega
        rw [List.drop_eq_getElem_cons (by wr_omega : inp.sp + i < inp.stkBag.length),
          rt_list_set_append_mid _ _ _ _ hplen, hpush_succ, List.map_append, List.map_singleton]
        dsimp only [curT]; simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc]
      have hsr_set :
          (inp.stkReq.take inp.sp ++
            ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take i)).map fun t => t.2.2) ++
            inp.stkReq.drop (inp.sp + i)).set (inp.sp + i) (inp.chTasksPtr + 1 + offI + 1) =
          inp.stkReq.take inp.sp ++
            ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take (i + 1))).map fun t => t.2.2) ++
            inp.stkReq.drop (inp.sp + (i + 1)) := by
        have hplen : (inp.stkReq.take inp.sp ++
            ((rocChildTaskPtrs (inp.chTasksPtr + 1) (inp.tasks.take i)).map fun t => t.2.2)).length =
            inp.sp + i := by
          simp [rocChildTaskPtrs_length]; wr_omega
        rw [List.drop_eq_getElem_cons (by wr_omega : inp.sp + i < inp.stkReq.length),
          rt_list_set_append_mid _ _ _ _ hplen, hpush_succ, List.map_append, List.map_singleton]
        dsimp only [offI]; simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_assoc]
      sep_apply hpref_merge
      sep_step -- sp := sp + 1
  · -- Exit
    have htake : inp.tasks.take inp.tasks.length = inp.tasks := List.take_length
    have hdrop : inp.tasks.drop inp.tasks.length = [] := List.drop_length
    sep_apply (show Assn.list (inp.chTasksPtr + 1) ((inp.tasks.take inp.tasks.length).flatMap fun q => q.1 :: q.2.encode) *
        Assn.list (inp.chTasksPtr + 1 + ((inp.tasks.take inp.tasks.length).flatMap fun q => q.1 :: q.2.encode).length)
          ((inp.tasks.drop inp.tasks.length).flatMap fun q => q.1 :: q.2.encode) =
        Assn.list (inp.chTasksPtr + 1) flat by
      rw [htake, hdrop]; simp [flat])
    sep_apply hcons.symm
    sep_apply hadj_un.symm
    sep_run
  all_goals
    try unfold rocPushChildrenCost
    try simp [rocChildTaskPtrs]
    try (rw [mul_comm]; exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega)))

/-- Build the encoded root `LiftReq` (`R.encode ++ encList (range b) ++ encList (range m0)`) at
`dst`, returning `dst + req.encode.length`. -/
wram_def rocBuildRootReq (copyP : ℕ) (rowPtr, rowLen, b, m0, dst) {
  ign := copyP(rowPtr, dst, rowLen)
  p := dst + rowLen
  mem[p] := b
  p := p + 1
  for i in 0 .. b {
    mem[p + i] := i
  }
  p := p + b
  mem[p] := m0
  p := p + 1
  for j in 0 .. m0 {
    mem[p + j] := j
  }
  return p + m0
}

def rocBuildRootReqCost (rowLen b m0 : ℕ) : ℕ :=
  17 * rowLen + 25 * b + 25 * m0 + 130

private lemma range_replicate_set (i n : ℕ) (hi : i < n) :
    (List.range i ++ List.replicate (n - i) 0).set i i =
      List.range (i + 1) ++ List.replicate (n - (i + 1)) 0 := by
  have h1 : n - i = (n - (i + 1)) + 1 := by wr_omega
  rw [h1, List.replicate_succ, List.set_append]
  simp [List.range_succ, List.append_assoc]

def rocBuildRootReqSpec (w : ℕ) : Spec (ConcreteRow × ℕ × ℕ) where
  pre := fun (R, rowPtr, dst) args =>
    let req : LiftReq := ⟨R, List.range R.graph.n, List.range R.graph.m⟩
    ⌜args = [rowPtr, R.encode.length, R.graph.n, R.graph.m, dst] ∧
      rowPtr + R.encode.length < 2 ^ w ∧
      dst + req.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list rowPtr R.encode *
    Assn.free dst req.encode.length *
    $ (rocBuildRootReqCost R.encode.length R.graph.n R.graph.m : ℤ)
  post := fun (R, rowPtr, dst) args v =>
    let req : LiftReq := ⟨R, List.range R.graph.n, List.range R.graph.m⟩
    ⌜args = [rowPtr, R.encode.length, R.graph.n, R.graph.m, dst] ∧
      v = dst + req.encode.length⌝ *
    Assn.list rowPtr R.encode *
    Assn.list dst req.encode

theorem rocBuildRootReq_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (rocBuildRootReq copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (rocBuildRootReqSpec w) := by
  sep_enter ⟨R, rowPtr, dst⟩ with hrowW hdstW hw1
  let req : LiftReq := ⟨R, List.range R.graph.n, List.range R.graph.m⟩
  have hlen : req.encode.length = R.encode.length + 1 + R.graph.n + 1 + R.graph.m := by
    unfold req LiftReq.encode encList; simp; wr_omega
  have hlen' : ({ row := R, brIds := List.range R.graph.n, jnIds := List.range R.graph.m } : LiftReq).encode.length =
      R.encode.length + 1 + R.graph.n + 1 + R.graph.m := hlen
  have hfree_sp : Assn.free dst req.encode.length =
      Assn.list dst (List.replicate R.encode.length 0) *
      ((dst + R.encode.length) ↦ 0) *
      Assn.list (dst + R.encode.length + 1) (List.replicate R.graph.n 0) *
      ((dst + R.encode.length + 1 + R.graph.n) ↦ 0) *
      Assn.list (dst + R.encode.length + 1 + R.graph.n + 1) (List.replicate R.graph.m 0) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [hlen, show R.encode.length + 1 + R.graph.n + 1 + R.graph.m =
        R.encode.length + (1 + (R.graph.n + (1 + R.graph.m))) by wr_omega,
      Assn.free_add' dst R.encode.length _,
      Assn.free_add' (dst + R.encode.length) 1 _,
      Assn.free_add' (dst + R.encode.length + 1) R.graph.n _,
      Assn.free_add' (dst + R.encode.length + 1 + R.graph.n) 1 _, hf1, hf1]
    change Assn.list dst (List.replicate R.encode.length 0) *
      ((dst + R.encode.length ↦ 0) *
        (Assn.list (dst + R.encode.length + 1) (List.replicate R.graph.n 0) *
          ((dst + R.encode.length + 1 + R.graph.n ↦ 0) *
            Assn.list (dst + R.encode.length + 1 + R.graph.n + 1) (List.replicate R.graph.m 0)))) = _
    ac_rfl
  sep_apply hfree_sp
  sep_step from (R.encode, List.replicate R.encode.length 0) -- ign := copyP(...)
  · sep_step -- p := dst + rowLen
    sep_step -- mem[p] := b
    sep_step -- p := p + 1
    sep_for (fun i =>
      ⟨[rowPtr, R.encode.length, R.graph.n, R.graph.m, dst, 0, dst + R.encode.length + 1, i, 0],
       i ≤ R.graph.n,
       (15 * (R.graph.n - i) + 25 * R.graph.m + 45 : ℤ),
       [Assn.list rowPtr R.encode, Assn.list dst R.encode,
        ((dst + R.encode.length) ↦ R.graph.n),
        Assn.list (dst + R.encode.length + 1) (List.range i ++ List.replicate (R.graph.n - i) 0),
        ((dst + R.encode.length + 1 + R.graph.n) ↦ 0),
        Assn.list (dst + R.encode.length + 1 + R.graph.n + 1) (List.replicate R.graph.m 0)]⟩)
    · sep_run
      exact range_replicate_set i R.graph.n hhi
    · sep_step -- p := p + b
      sep_step -- mem[p] := m0
      sep_step -- p := p + 1
      sep_for (fun j =>
        ⟨[rowPtr, R.encode.length, R.graph.n, R.graph.m, dst, 0,
          dst + R.encode.length + 1 + R.graph.n + 1, R.graph.n, j],
         j ≤ R.graph.m,
         (15 * (R.graph.m - j) + 15 : ℤ),
         [Assn.list rowPtr R.encode, Assn.list dst R.encode,
          ((dst + R.encode.length) ↦ R.graph.n),
          Assn.list (dst + R.encode.length + 1) (List.range R.graph.n),
          ((dst + R.encode.length + 1 + R.graph.n) ↦ R.graph.m),
          Assn.list (dst + R.encode.length + 1 + R.graph.n + 1)
            (List.range j ++ List.replicate (R.graph.m - j) 0)]⟩)
      · sep_run
        exact range_replicate_set j R.graph.m hhi
      · have hmerge :
            Assn.list dst R.encode *
            ((dst + R.encode.length) ↦ R.graph.n) *
            Assn.list (dst + R.encode.length + 1) (List.range R.graph.n) *
            ((dst + R.encode.length + 1 + R.graph.n) ↦ R.graph.m) *
            Assn.list (dst + R.encode.length + 1 + R.graph.n + 1) (List.range R.graph.m) =
            Assn.list dst req.encode := by
          unfold req LiftReq.encode encList
          rw [Assn.list_append, Assn.list_append, Assn.list_cons, Assn.list_cons]
          simp only [List.length_range, List.length_append, List.length_cons]
          rw [show dst + (R.encode.length + (R.graph.n + 1)) = dst + R.encode.length + 1 + R.graph.n by wr_omega]
          ac_rfl
        have htail0 : List.range R.graph.m ++ List.replicate (R.graph.m - R.graph.m) 0 =
            List.range R.graph.m := by simp
        sep_apply (show Assn.list (dst + R.encode.length + 1 + R.graph.n + 1)
            (List.range R.graph.m ++ List.replicate (R.graph.m - R.graph.m) 0) =
            Assn.list (dst + R.encode.length + 1 + R.graph.n + 1) (List.range R.graph.m) by rw [htail0])
        sep_apply hmerge
        sep_run
    all_goals
      try simp
      try unfold rocBuildRootReqCost
      wr_omega

/-- Emit `encLists Ls` at `dst` from a flat buffer `Ls.flatten ++ tail` and lengths array
`Ls.map List.length`, returning `dst + (encLists Ls).length`. -/
wram_def rocEmitEncLists (copyP : ℕ) (b, buf, lens, dst) {
  mem[dst] := b
  cur := dst + 1
  off := 0
  for i in 0 .. b {
    ln := mem[lens + i]
    mem[cur] := ln
    ign := copyP(buf + off, cur + 1, ln)
    cur := cur + 1 + ln
    off := off + ln
  }
  return cur
}

structure RocEmitEncListsInput where
  Ls : List (List ℕ)
  tail : List ℕ
  buf : ℕ
  lens : ℕ
  dst : ℕ

def rocEmitEncListsCost (Ls : List (List ℕ)) : ℕ :=
  25 * Ls.flatten.length + 60 * Ls.length + 80

def rocEmitEncListsSpec (w : ℕ) : Spec RocEmitEncListsInput where
  pre := fun inp args =>
    ⌜args = [inp.Ls.length, inp.buf, inp.lens, inp.dst] ∧
      inp.buf + inp.Ls.flatten.length + inp.tail.length < 2 ^ w ∧
      inp.lens + inp.Ls.length < 2 ^ w ∧
      inp.dst + (encLists inp.Ls).length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.buf (inp.Ls.flatten ++ inp.tail) *
    Assn.list inp.lens (inp.Ls.map List.length) *
    Assn.free inp.dst (encLists inp.Ls).length *
    $ (rocEmitEncListsCost inp.Ls : ℤ)
  post := fun inp args v =>
    ⌜args = [inp.Ls.length, inp.buf, inp.lens, inp.dst] ∧
      v = inp.dst + (encLists inp.Ls).length⌝ *
    Assn.list inp.buf (inp.Ls.flatten ++ inp.tail) *
    Assn.list inp.lens (inp.Ls.map List.length) *
    Assn.list inp.dst (encLists inp.Ls)

theorem rocEmitEncLists_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (rocEmitEncLists copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (rocEmitEncListsSpec w) := by
  sep_enter inp with hbufW hlensW hdstW hw1
  let flatLen := (inp.Ls.flatMap encList).length
  have helLen : (encLists inp.Ls).length = 1 + flatLen := by
    simp [encLists, flatLen]; wr_omega
  have hfree_sp : Assn.free inp.dst (encLists inp.Ls).length =
      (inp.dst ↦ 0) * Assn.free (inp.dst + 1) flatLen := by
    have hf1 : Assn.free inp.dst 1 = (inp.dst ↦ 0) := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    rw [helLen, Assn.free_add' inp.dst 1 flatLen, hf1]
  sep_apply hfree_sp
  sep_step -- mem[dst] := b
  sep_step -- cur := dst + 1
  subst cur
  sep_step -- off := 0
  sep_apply (show Assn.list inp.buf (inp.Ls.flatten ++ inp.tail) =
      Assn.list inp.buf [] * Assn.list (inp.buf + 0) (inp.Ls.flatten ++ inp.tail) by simp)
  sep_apply (show Assn.free (inp.dst + 1) flatLen =
      Assn.list (inp.dst + 1) [] * Assn.free (inp.dst + 1 + 0) (inp.Ls.flatMap encList).length by
    simp [flatLen])
  sep_for (fun i (st : ℕ × ℕ) =>
    let ePre := (inp.Ls.take i).flatMap encList
    let eSuf := (inp.Ls.drop i).flatMap encList
    let fPre := (inp.Ls.take i).flatten
    let fSuf := (inp.Ls.drop i).flatten
    ⟨[inp.Ls.length, inp.buf, inp.lens, inp.dst,
      inp.dst + 1 + ePre.length, fPre.length, i, st.1, st.2],
     i ≤ inp.Ls.length,
     (25 * fSuf.length + 45 * (inp.Ls.length - i) + 25 : ℤ),
     [Assn.list inp.buf fPre,
      Assn.list (inp.buf + fPre.length) (fSuf ++ inp.tail),
      Assn.list inp.lens (inp.Ls.map List.length),
      (inp.dst ↦ inp.Ls.length),
      Assn.list (inp.dst + 1) ePre,
      Assn.free (inp.dst + 1 + ePre.length) eSuf.length]⟩) with st
  · -- Body
    let curL := inp.Ls[i]'hhi
    have hdropL : inp.Ls.drop i = curL :: inp.Ls.drop (i + 1) := List.drop_eq_getElem_cons hhi
    let ePre := (inp.Ls.take i).flatMap encList
    let fPre := (inp.Ls.take i).flatten
    have heSuf_len : ((inp.Ls.drop i).flatMap encList).length =
        1 + curL.length + ((inp.Ls.drop (i + 1)).flatMap encList).length := by
      rw [hdropL, List.flatMap_cons, List.length_append]; simp only [encList, List.length_cons]; wr_omega
    have hf_buf : Assn.list (inp.buf + fPre.length) ((inp.Ls.drop i).flatten ++ inp.tail) =
        Assn.list (inp.buf + fPre.length) curL *
        Assn.list (inp.buf + fPre.length + curL.length) ((inp.Ls.drop (i + 1)).flatten ++ inp.tail) := by
      rw [hdropL, List.flatten_cons, List.append_assoc, Assn.list_append]
    have hf_free : Assn.free (inp.dst + 1 + ePre.length) ((inp.Ls.drop i).flatMap encList).length =
        ((inp.dst + 1 + ePre.length) ↦ 0) *
        Assn.list (inp.dst + 1 + ePre.length + 1) (List.replicate curL.length 0) *
        Assn.free (inp.dst + 1 + ePre.length + 1 + curL.length)
          ((inp.Ls.drop (i + 1)).flatMap encList).length := by
      have hf1 : Assn.free (inp.dst + 1 + ePre.length) 1 = ((inp.dst + 1 + ePre.length) ↦ 0) := by
        rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
      rw [heSuf_len, show 1 + curL.length + ((inp.Ls.drop (i + 1)).flatMap encList).length =
          1 + (curL.length + ((inp.Ls.drop (i + 1)).flatMap encList).length) by wr_omega,
        Assn.free_add' (inp.dst + 1 + ePre.length) 1 _,
        Assn.free_add' (inp.dst + 1 + ePre.length + 1) curL.length _, hf1]
      change ((inp.dst + 1 + ePre.length) ↦ 0) *
        (Assn.list (inp.dst + 1 + ePre.length + 1) (List.replicate curL.length 0) *
          Assn.free (inp.dst + 1 + ePre.length + 1 + curL.length)
            ((inp.Ls.drop (i + 1)).flatMap encList).length) = _
      ac_rfl
    have heTot : ePre.length + 1 + curL.length + ((inp.Ls.drop (i + 1)).flatMap encList).length = flatLen := by
      have h1 : inp.Ls = inp.Ls.take i ++ (curL :: inp.Ls.drop (i + 1)) := by
        rw [← hdropL, List.take_append_drop]
      have h2 := congrArg (fun L => (L.flatMap encList).length) h1
      simp only [List.flatMap_append, List.flatMap_cons, List.length_append, encList, List.length_cons] at h2
      dsimp only [ePre, flatLen] at *; wr_omega
    have hfTot : fPre.length + curL.length + (inp.Ls.drop (i + 1)).flatten.length = inp.Ls.flatten.length := by
      have h1 : inp.Ls = inp.Ls.take i ++ (curL :: inp.Ls.drop (i + 1)) := by
        rw [← hdropL, List.take_append_drop]
      have h2 := congrArg (fun L => L.flatten.length) h1
      simp only [List.flatten_append, List.flatten_cons, List.length_append] at h2
      dsimp only [fPre] at *; wr_omega
    sep_apply hf_buf
    sep_apply hf_free
    sep_step -- ln := mem[lens + i]
    have hcur_len : (inp.Ls.map List.length)[i]'(by simp [hhi]) = curL.length := List.getElem_map _
    have hln_eq : ln = curL.length := by rw [hln, hcur_len]
    subst hln_eq
    sep_step -- mem[cur] := ln
    sep_step from (curL, List.replicate curL.length 0) -- ign := copyP(...)
    · have hePre_m : Assn.list (inp.dst + 1) ePre *
          ((inp.dst + 1 + ePre.length) ↦ curL.length) *
          Assn.list (inp.dst + 1 + ePre.length + 1) curL =
          Assn.list (inp.dst + 1) ((inp.Ls.take (i + 1)).flatMap encList) := by
        rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
          Assn.list_append, encList, Assn.list_cons]; ac_rfl
      have hfPre_m : Assn.list inp.buf fPre * Assn.list (inp.buf + fPre.length) curL =
          Assn.list inp.buf (inp.Ls.take (i + 1)).flatten := by
        rw [List.take_succ_eq_append_getElem hhi, List.flatten_append, List.flatten_singleton,
          Assn.list_append]
      have hePre_len : ((inp.Ls.take (i + 1)).flatMap encList).length = ePre.length + 1 + curL.length := by
        rw [List.take_succ_eq_append_getElem hhi, List.flatMap_append, List.flatMap_singleton,
          List.length_append]
        have he1 : (encList curL).length = curL.length + 1 := by simp [encList]
        rw [he1]; dsimp only [ePre]; wr_omega
      have hfPre_len : (inp.Ls.take (i + 1)).flatten.length = fPre.length + curL.length := by
        rw [List.take_succ_eq_append_getElem hhi, List.flatten_append, List.flatten_singleton,
          List.length_append]
      have hfSuf_len : (inp.Ls.drop i).flatten.length = curL.length + (inp.Ls.drop (i + 1)).flatten.length := by
        rw [hdropL, List.flatten_cons, List.length_append]
      have hcur_lt : inp.dst + 1 + ((inp.Ls.take i).flatMap encList).length + 1 + curL.length < 2 ^ w := by
        dsimp only [ePre, flatLen] at heTot helLen; wr_omega
      have hoff_lt : (inp.Ls.take i).flatten.length + curL.length < 2 ^ w := by
        dsimp only [fPre] at hfTot; wr_omega
      sep_apply hePre_m
      sep_apply hfPre_m
      sep_step -- cur := cur + 1 + ln
      subst cur
      sep_step -- off := off + ln
      all_goals
        try rw [hePre_len]
        try rw [hfPre_len]
        try dsimp only [ePre, fPre]
        try wr_omega
    all_goals
      dsimp only [ePre, fPre, flatLen] at heTot hfTot helLen ⊢
      wr_omega
  · -- Exit
    have htake : inp.Ls.take inp.Ls.length = inp.Ls := List.take_length
    have hdrop : inp.Ls.drop inp.Ls.length = [] := List.drop_length
    have hbuf_rest : Assn.list inp.buf (inp.Ls.take inp.Ls.length).flatten *
        Assn.list (inp.buf + (inp.Ls.take inp.Ls.length).flatten.length)
          ((inp.Ls.drop inp.Ls.length).flatten ++ inp.tail) =
        Assn.list inp.buf (inp.Ls.flatten ++ inp.tail) := by
      rw [htake, hdrop, List.flatten_nil, List.nil_append, ← Assn.list_append]
    have hdst_enc : (inp.dst ↦ inp.Ls.length) *
        Assn.list (inp.dst + 1) ((inp.Ls.take inp.Ls.length).flatMap encList) *
        Assn.free (inp.dst + 1 + ((inp.Ls.take inp.Ls.length).flatMap encList).length)
          ((inp.Ls.drop inp.Ls.length).flatMap encList).length =
        Assn.list inp.dst (encLists inp.Ls) := by
      rw [htake, hdrop, List.flatMap_nil, List.length_nil, Assn.free_zero, mul_one,
        ← Assn.list_cons]; rfl
    sep_apply hbuf_rest
    sep_apply hdst_enc
    sep_run
    rw [htake, helLen]; dsimp only [flatLen]; wr_omega
  all_goals
    try unfold rocEmitEncListsCost
    try simp
    try (rw [mul_comm]; exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by wr_omega)))

/-- Emit `W.encode = encLists Qs ++ encLists Ts ++ encList (jArr.take m0)` directly at `dst`
from `rocRunBranchBfs` flat buffers `(vBuf, teBuf, qLens, tLens)` and `jArr`, returning
`dst + W.encode.length`. -/
wram_def rocEmitOrigWitness (emitEncP copyP : ℕ) (b, m0, vBuf, teBuf, qLens, tLens, jArr, dst) {
  p1 := emitEncP(b, vBuf, qLens, dst)
  p2 := emitEncP(b, teBuf, tLens, p1)
  mem[p2] := m0
  ign := copyP(jArr, p2 + 1, m0)
  return p2 + 1 + m0
}

/-- Named input for `rocEmitOrigWitnessSpec`. -/
structure RocEmitOrigWitInput where
  Qs : List (List ℕ)
  Ts : List (List ℕ)
  vTail : List ℕ
  teTail : List ℕ
  jArr : List ℕ
  m0 : ℕ
  vBuf : ℕ
  teBuf : ℕ
  qLens : ℕ
  tLens : ℕ
  jArrA : ℕ
  dst : ℕ

def rocEmitOrigWitnessCost (Qs Ts : List (List ℕ)) (m0 : ℕ) : ℕ :=
  25 * Qs.flatten.length + 60 * Qs.length + 25 * Ts.flatten.length + 60 * Ts.length + 25 * m0 + 260

def rocEmitOrigWitnessSpec (w : ℕ) : Spec RocEmitOrigWitInput where
  pre := fun inp args =>
    let W : RowWitness := ⟨inp.Qs, inp.Ts, inp.jArr.take inp.m0⟩
    ⌜args = [inp.Qs.length, inp.m0, inp.vBuf, inp.teBuf, inp.qLens, inp.tLens, inp.jArrA, inp.dst] ∧
      inp.Ts.length = inp.Qs.length ∧
      inp.m0 ≤ inp.jArr.length ∧
      inp.vBuf + inp.Qs.flatten.length + inp.vTail.length < 2 ^ w ∧
      inp.teBuf + inp.Ts.flatten.length + inp.teTail.length < 2 ^ w ∧
      inp.qLens + inp.Qs.length < 2 ^ w ∧
      inp.tLens + inp.Ts.length < 2 ^ w ∧
      inp.jArrA + inp.jArr.length < 2 ^ w ∧
      inp.dst + W.encode.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.vBuf (inp.Qs.flatten ++ inp.vTail) *
    Assn.list inp.teBuf (inp.Ts.flatten ++ inp.teTail) *
    Assn.list inp.qLens (inp.Qs.map List.length) *
    Assn.list inp.tLens (inp.Ts.map List.length) *
    Assn.list inp.jArrA inp.jArr *
    Assn.free inp.dst W.encode.length *
    $ (rocEmitOrigWitnessCost inp.Qs inp.Ts inp.m0 : ℤ)
  post := fun inp args v =>
    let W : RowWitness := ⟨inp.Qs, inp.Ts, inp.jArr.take inp.m0⟩
    ⌜args = [inp.Qs.length, inp.m0, inp.vBuf, inp.teBuf, inp.qLens, inp.tLens, inp.jArrA, inp.dst] ∧
      v = inp.dst + W.encode.length⌝ *
    Assn.list inp.vBuf (inp.Qs.flatten ++ inp.vTail) *
    Assn.list inp.teBuf (inp.Ts.flatten ++ inp.teTail) *
    Assn.list inp.qLens (inp.Qs.map List.length) *
    Assn.list inp.tLens (inp.Ts.map List.length) *
    Assn.list inp.jArrA inp.jArr *
    Assn.list inp.dst W.encode

theorem rocEmitOrigWitness_meets {w : ℕ} {p : Program} {f emitEncP copyP : ℕ}
    (hp : p.procs[f]? = some (rocEmitOrigWitness emitEncP copyP))
    (hemit : Meets w p emitEncP (rocEmitEncListsSpec w))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f (rocEmitOrigWitnessSpec w) := by
  sep_enter inp with hTlen hm0_le hvW hteW hqW htW hjW hdstW hw1
  let W : RowWitness := ⟨inp.Qs, inp.Ts, inp.jArr.take inp.m0⟩
  have hW_len : ({ branches := inp.Qs, branchTrees := inp.Ts, joinEdges := inp.jArr.take inp.m0 } : RowWitness).encode.length =
      (encLists inp.Qs).length + (encLists inp.Ts).length + 1 + inp.m0 := by
    unfold RowWitness.encode encList
    simp only [List.length_append, List.length_cons, List.length_take, Nat.min_eq_left hm0_le]
    wr_omega
  have hfree_sp : Assn.free inp.dst W.encode.length =
      Assn.free inp.dst (encLists inp.Qs).length *
      Assn.free (inp.dst + (encLists inp.Qs).length) (encLists inp.Ts).length *
      ((inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length) ↦ 0) *
      Assn.list (inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length + 1)
        (List.replicate inp.m0 0) := by
    have hf1 : ∀ x, Assn.free x 1 = (x ↦ 0) := fun x => by
      rw [show (1 : ℕ) = 0 + 1 from rfl, Assn.free_succ, Assn.free_zero, mul_one]
    dsimp only [W]
    rw [hW_len,
      show (encLists inp.Qs).length + (encLists inp.Ts).length + 1 + inp.m0 =
        (encLists inp.Qs).length + ((encLists inp.Ts).length + (1 + inp.m0)) by wr_omega,
      Assn.free_add' inp.dst (encLists inp.Qs).length _,
      Assn.free_add' (inp.dst + (encLists inp.Qs).length) (encLists inp.Ts).length _,
      Assn.free_add' (inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length) 1 inp.m0, hf1]
    change Assn.free inp.dst (encLists inp.Qs).length *
      (Assn.free (inp.dst + (encLists inp.Qs).length) (encLists inp.Ts).length *
        (((inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length) ↦ 0) *
          Assn.list (inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length + 1)
            (List.replicate inp.m0 0))) = _
    ac_rfl
  have hj_sp : Assn.list inp.jArrA inp.jArr =
      Assn.list inp.jArrA (inp.jArr.take inp.m0) *
      Assn.list (inp.jArrA + inp.m0) (inp.jArr.drop inp.m0) := by
    conv_lhs => rw [← List.take_append_drop inp.m0 inp.jArr]
    rw [Assn.list_append, List.length_take, Nat.min_eq_left hm0_le]
  sep_apply hfree_sp
  sep_step from (⟨inp.Qs, inp.vTail, inp.vBuf, inp.qLens, inp.dst⟩ : RocEmitEncListsInput)
  · subst p1
    sep_step from (⟨inp.Ts, inp.teTail, inp.teBuf, inp.tLens, inp.dst + (encLists inp.Qs).length⟩ : RocEmitEncListsInput)
    · subst p2
      sep_apply hj_sp
      sep_step -- mem[p2] := m0
      sep_step from (inp.jArr.take inp.m0, List.replicate inp.m0 0)
      · sep_apply hj_sp.symm
        have hW_merge : Assn.list inp.dst (encLists inp.Qs) *
            Assn.list (inp.dst + (encLists inp.Qs).length) (encLists inp.Ts) *
            ((inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length) ↦ inp.m0) *
            Assn.list (inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length + 1)
              (inp.jArr.take inp.m0) =
            Assn.list inp.dst W.encode := by
          unfold W RowWitness.encode encList
          rw [Assn.list_append, Assn.list_append, Assn.list_cons,
            List.length_append, List.length_take, Nat.min_eq_left hm0_le]
          rw [show inp.dst + ((encLists inp.Qs).length + (encLists inp.Ts).length) =
              inp.dst + (encLists inp.Qs).length + (encLists inp.Ts).length by wr_omega]
          ac_rfl
        sep_apply hW_merge
        sep_run
        unfold rocEmitOrigWitnessCost rocEmitEncListsCost
        wr_omega

/-- Deterministic `Module String` bundling the low-level root-trace helpers. -/
def rocRootTraceHelpersMod : Module String := ⟨[
  ("rocSkipLiftReq", fun idx => rocSkipLiftReq (idx "rocSkipEncLists")),
  ("rocApplyLiftCtx", fun _ => rocApplyLiftCtx),
  ("rocPushLiftChildren", fun idx => rocPushLiftChildren (idx "rocSkipLiftReq")),
  ("rocBuildRootReq", fun idx => rocBuildRootReq (idx "copy")),
  ("rocEmitEncLists", fun idx => rocEmitEncLists (idx "copy")),
  ("rocEmitOrigWitness", fun idx => rocEmitOrigWitness (idx "rocEmitEncLists") (idx "copy"))
]⟩

theorem rocRootTraceHelpersMod_noRand : rocRootTraceHelpersMod.NoRand := by
  unfold rocRootTraceHelpersMod; wram_no_rand

end MinorDecomp

