module

public import MinorDecomp.Folio.GenericFolioFind
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 2 of `[KPS, Lemma 8.1]`: branch spanning forest, clique assembly, and row encoding

This file builds the deterministic linear-time Word-RAM routines that turn the witnessing subset `W`
and `|X|` disjoint paths `ps` from `GenericFolioFind` into an explicit flat-array
`SinglyNamedClique` (`CliqueData`) with spanning branch trees and joining edges in `G`, and proves
the pure correctness lemma `isEncodedRowTreeModel_of_cliqueData` connecting `CliqueData` to
`IsEncodedRowTreeModel`.

Main components:
1. `CliqueData G X k δ`: concrete flat-array representation of a `SinglyNamedClique G X δ`,
   with pure row-emission functions `emitRowVerts`, `emitRowTrees`, `emitRowJEdges`, and
   `isEncodedRowTreeModel_of_cliqueData`.
2. `gfBranchBfsOne` and `gfBranchForest`: BFS spanning trees for all `K = k + δ` branches of `W`
   over `Wram.incAssn oG bG eG G` in `O(G.n + G.m + K)` total time (`gfBranchForest_meets`).
3. `gfFillJoinMat` and `gfAssembleClique`: parse `ps` from `winFlow`, concatenate path prefixes
   with branch spanning trees (via `isBranchTree_of_path_append_branch`), append unmatched branches,
   and populate the `K × K` joining-edge matrix `joinMat` via `completeGraphEdgeIdx`
   (`gfAssembleClique_meets`), all in `O_{k, δ}(G.n + 1)` time.
-/

namespace MinorDecomp

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Flat-array `CliqueData` and pure row-encoding soundness -/

/-- Concrete flat-array witness of a `SinglyNamedClique G X δ` (for `k = X.card`), indexed by
slots `0 .. k + δ - 1` where slots `0 .. k - 1` carry `names[0 .. k - 1]` and slots
`k .. k + δ - 1` are disjoint from `X`. -/
structure CliqueData (G : Graph) (X : Finset ℕ) (k δ : ℕ) where
  names : List ℕ
  names_len : names.length = k
  names_nd : names.Nodup
  names_sub : ∀ x ∈ names, x ∈ X
  cV : ℕ → List ℕ
  cT : ℕ → List ℕ
  joinMat : List ℕ
  joinMat_len : joinMat.length = (k + δ) * (k + δ)
  cV_nd : ∀ c < k + δ, (cV c).Nodup
  cV_tree : ∀ c < k + δ, IsBranchTree G (cV c).toFinset (cT c)
  cV_disj : ∀ a < k + δ, ∀ b < k + δ, a ≠ b → Disjoint (cV a).toFinset (cV b).toFinset
  cV_named : ∀ r < k, (cV r).toFinset ∩ X = {names.getD r 0}
  cV_unnamed : ∀ j < δ, (cV (k + j)).toFinset ∩ X = ∅
  joinMat_spec : ∀ a < k + δ, ∀ b < k + δ, a ≠ b →
    ∃ hm : joinMat.getD (a * (k + δ) + b) 0 < G.m,
      ∃ u ∈ (cV a).toFinset, ∃ v ∈ (cV b).toFinset,
        Joins (G.edge ⟨joinMat.getD (a * (k + δ) + b) 0, hm⟩) u v

/-- Pure vertex-list emission for one canonical `RowSpec`. -/
def emitRowVerts {k δ : ℕ} (cV : ℕ → List ℕ) (spec : RowSpec k δ) : List (List ℕ) :=
  spec.constituents.map fun cs => cs.flatMap cV

/-- Pure spanning-tree emission for one canonical `RowSpec`. -/
def emitRowTrees {k δ : ℕ} (cT : ℕ → List ℕ) (joinMat : List ℕ) (spec : RowSpec k δ) : List (List ℕ) :=
  spec.constituents.map fun cs =>
    cs.flatMap cT ++ cs.tail.map fun cj => joinMat.getD (cs.headD 0 * (k + δ) + cj) 0

/-- Pure joining-edge emission for one canonical `RowSpec`. -/
def emitRowJEdges {k δ : ℕ} (joinMat : List ℕ) (spec : RowSpec k δ) : List ℕ :=
  spec.rEdges.map fun e =>
    joinMat.getD ((spec.constituents.getD e.1 []).headD 0 * (k + δ) +
      (spec.constituents.getD e.2 []).headD 0) 0

/-- Pure encoded word list for one canonical `RowSpec`. -/
def emitRowWords {k δ : ℕ} (cV cT : ℕ → List ℕ) (joinMat : List ℕ) (spec : RowSpec k δ) : List ℕ :=
  encLists (emitRowVerts cV spec) ++
  encLists (emitRowTrees cT joinMat spec) ++
  encList (emitRowJEdges joinMat spec)

private lemma nodup_flatMap_disj {α β : Type*} [DecidableEq β] {f : α → List β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint (f a).toFinset (f b).toFinset) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..),
      ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne),
      fun x hx y hy hxy => ?_⟩
    subst hxy
    rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
    have hne : a ≠ b := fun heq => hl.1 (heq ▸ hb)
    exact Finset.disjoint_left.mp (hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hne)
      (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hxb)

private lemma isBranchTree_union_constituents {G : Graph} {X : Finset ℕ} {k δ : ℕ}
    (C : CliqueData G X k δ) {c0 : ℕ} (hc0 : c0 < k + δ) :
    ∀ (rest : List ℕ), (c0 :: rest).Nodup → (∀ c ∈ rest, c < k + δ) →
      IsBranchTree G ((c0 :: rest).flatMap C.cV).toFinset
        ((c0 :: rest).flatMap C.cT ++ rest.map fun cj => C.joinMat.getD (c0 * (k + δ) + cj) 0) := by
  intro rest
  induction rest with
  | nil =>
    intro _ _
    simpa using C.cV_tree c0 hc0
  | cons c1 tail ih =>
    intro hnd hlt
    have hnd_cons := List.nodup_cons.mp hnd
    have hnd_tail := List.nodup_cons.mp hnd_cons.2
    have hnd' : (c0 :: tail).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hnd_cons.1 (List.mem_cons_of_mem _ h), hnd_tail.2⟩
    have hc1 : c1 < k + δ := hlt c1 (List.mem_cons_self ..)
    have htail : ∀ c ∈ tail, c < k + δ := fun c hc => hlt c (List.mem_cons_of_mem _ hc)
    have hT1 := ih hnd' htail
    have hT2 := C.cV_tree c1 hc1
    have hc01 : c0 ≠ c1 := fun h => hnd_cons.1 (h ▸ List.mem_cons_self ..)
    obtain ⟨hm, u, hu, v, hv, hjoin⟩ := C.joinMat_spec c0 hc0 c1 hc1 hc01
    have hdisj : Disjoint ((c0 :: tail).flatMap C.cV).toFinset (C.cV c1).toFinset := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases List.mem_flatMap.mp (List.mem_toFinset.mp hz1) with ⟨a, ha, hza⟩
      have ha_ne : a ≠ c1 := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hc01
        · exact fun heq => hnd_tail.1 (heq ▸ ha)
      have ha_lt : a < k + δ := by
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hc0
        · exact htail a ha
      exact Finset.disjoint_left.mp (C.cV_disj a ha_lt c1 hc1 ha_ne)
        (List.mem_toFinset.mpr hza) hz2
    have hu_in : u ∈ ((c0 :: tail).flatMap C.cV).toFinset := by
      rw [List.mem_toFinset, List.mem_flatMap]
      exact ⟨c0, List.mem_cons_self .., List.mem_toFinset.mp hu⟩
    have hmerged := hT1.union_of_edge hT2 hdisj hu_in hv (j := ⟨_, hm⟩) hjoin
    have hset_eq : ((c0 :: tail).flatMap C.cV).toFinset ∪ (C.cV c1).toFinset =
        ((c0 :: c1 :: tail).flatMap C.cV).toFinset := by
      ext z
      simp only [Finset.mem_union, List.mem_toFinset, List.flatMap_cons, List.mem_append]
      tauto
    wr_set e1 := C.joinMat.getD (c0 * (k + δ) + c1) 0
    wr_set L1 := (c0 :: tail).flatMap C.cT ++ tail.map fun cj => C.joinMat.getD (c0 * (k + δ) + cj) 0
    wr_set L2 := C.cT c1
    wr_set esA := e1 :: (L1 ++ L2)
    wr_set esB := (c0 :: c1 :: tail).flatMap C.cT ++ (c1 :: tail).map fun cj => C.joinMat.getD (c0 * (k + δ) + cj) 0
    have hperm : esA.Perm esB := by
      simp only [esA, esB, L1, L2, List.flatMap_cons, List.map_cons]
      wr_set tE := tail.map fun cj => C.joinMat.getD (c0 * (k + δ) + cj) 0
      have hp1 : (e1 :: (C.cT c0 ++ tail.flatMap C.cT ++ tE ++ C.cT c1)).Perm
          ((C.cT c0 ++ tail.flatMap C.cT ++ tE ++ C.cT c1) ++ [e1]) :=
        (List.perm_append_singleton e1 _).symm
      have hp2 : ((C.cT c0 ++ tail.flatMap C.cT ++ tE ++ C.cT c1) ++ [e1]).Perm
          (C.cT c0 ++ (tail.flatMap C.cT ++ (C.cT c1 ++ (e1 :: tE)))) := by
        have hcomm : (tE ++ (C.cT c1 ++ [e1])).Perm ((C.cT c1 ++ [e1]) ++ tE) := List.perm_append_comm
        have hstep := List.Perm.append_left (C.cT c0 ++ tail.flatMap C.cT) hcomm
        simpa only [List.append_assoc, List.singleton_append] using hstep
      have hp3 : (C.cT c0 ++ (tail.flatMap C.cT ++ (C.cT c1 ++ (e1 :: tE)))).Perm
          (C.cT c0 ++ (C.cT c1 ++ (tail.flatMap C.cT ++ (e1 :: tE)))) := by
        refine List.Perm.append_left (C.cT c0) ?_
        have hcomm : (tail.flatMap C.cT ++ C.cT c1).Perm (C.cT c1 ++ tail.flatMap C.cT) := List.perm_append_comm
        simpa only [List.append_assoc] using hcomm.append_right (e1 :: tE)
      simpa only [List.append_assoc] using hp1.trans (hp2.trans hp3)
    rw [hset_eq] at hmerged
    rcases hmerged with ⟨hne, hsub, hndA, hlenA, hedgeA, hconnA⟩
    refine ⟨hne, hsub, hperm.nodup_iff.mp hndA, by rw [← hperm.length_eq]; exact hlenA,
      fun j hj => hedgeA j (hperm.mem_iff.mpr hj), ?_⟩
    have hgraph_eq : edgeListAdj G esB = edgeListAdj G esA := by
      ext u v
      simp only [edgeListAdj, hperm.mem_iff]
    rw [hgraph_eq]
    exact hconnA

/-- Pure soundness: for any `CliqueData G X k δ`, the flat word list `emitRowWords C.cV C.cT C.joinMat spec`
is a valid `IsEncodedRowTreeModel G spec`! -/
theorem isEncodedRowTreeModel_of_cliqueData {G : Graph} {X : Finset ℕ} {k δ : ℕ}
    (C : CliqueData G X k δ) (spec : RowSpec k δ) :
    let namesFn : Fin k → ℕ := fun i => C.names.getD i.1 0
    have hbij : ∀ i, namesFn i ∈ X := fun i => by
      dsimp only [namesFn]
      rw [List.getD_eq_getElem _ _ (by rw [C.names_len]; exact i.2)]
      exact C.names_sub _ (List.getElem_mem _)
    have hinj : Function.Injective namesFn := fun i j heq => by
      dsimp only [namesFn] at heq
      rw [List.getD_eq_getElem _ _ (by rw [C.names_len]; exact i.2),
        List.getD_eq_getElem _ _ (by rw [C.names_len]; exact j.2)] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff C.names_nd).mp heq)
    IsEncodedRowTreeModel G spec namesFn hbij hinj (emitRowWords C.cV C.cT C.joinMat spec) := by
  intro namesFn hbij hinj
  let brVerts := emitRowVerts C.cV spec
  let brTrees := emitRowTrees C.cT C.joinMat spec
  let jEdges := emitRowJEdges C.joinMat spec
  have hcs_mem : ∀ u : Fin spec.rN, spec.constituents.getD u.1 [] ∈ spec.constituents := fun u => by
    have hlt : u.1 < spec.constituents.length := by rw [spec.constituents_len]; exact u.2
    rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
  have hbrV_get : ∀ u : Fin spec.rN, brVerts.getD u.1 [] = (spec.constituents.getD u.1 []).flatMap C.cV := fun u => by
    have hlt : u.1 < spec.constituents.length := by rw [spec.constituents_len]; exact u.2
    rw [List.getD_eq_getElem _ _ (by simp [brVerts, emitRowVerts, hlt]),
      List.getD_eq_getElem _ _ hlt]
    simp [brVerts, emitRowVerts]
  have hbrT_get : ∀ u : Fin spec.rN, brTrees.getD u.1 [] =
      (spec.constituents.getD u.1 []).flatMap C.cT ++
        (spec.constituents.getD u.1 []).tail.map fun cj =>
          C.joinMat.getD ((spec.constituents.getD u.1 []).headD 0 * (k + δ) + cj) 0 := fun u => by
    have hlt : u.1 < spec.constituents.length := by rw [spec.constituents_len]; exact u.2
    rw [List.getD_eq_getElem _ _ (by simp [brTrees, emitRowTrees, hlt]),
      List.getD_eq_getElem _ _ hlt]
    simp [brTrees, emitRowTrees]
  have hbr_tree : ∀ u : Fin spec.rN, IsBranchTree G (brVerts.getD u.1 []).toFinset (brTrees.getD u.1 []) := by
    intro u
    rw [hbrV_get u, hbrT_get u]
    have hmem := hcs_mem u
    have hne := spec.constituents_ne _ hmem
    have hnd := spec.constituents_nd _ hmem
    have hlt := spec.constituents_lt _ hmem
    cases hcs : spec.constituents.getD u.1 [] with
    | nil => exact absurd hcs hne
    | cons c0 rest =>
      rw [hcs] at hnd hlt
      simpa using isBranchTree_union_constituents C (hlt c0 (List.mem_cons_self ..)) rest hnd
        (fun c hc => hlt c (List.mem_cons_of_mem _ hc))
  have hbr_disj : ∀ u v : Fin spec.rN, u ≠ v →
      Disjoint (brVerts.getD u.1 []).toFinset (brVerts.getD v.1 []).toFinset := by
    intro u v huv
    rw [hbrV_get u, hbrV_get v, Finset.disjoint_left]
    intro x hxu hxv
    rcases List.mem_flatMap.mp (List.mem_toFinset.mp hxu) with ⟨cu, hcu, hxcu⟩
    rcases List.mem_flatMap.mp (List.mem_toFinset.mp hxv) with ⟨cv, hcv, hxcv⟩
    have hne : cu ≠ cv := fun heq => spec.constituents_disj u v huv hcu (heq ▸ hcv)
    exact Finset.disjoint_left.mp
      (C.cV_disj cu (spec.constituents_lt _ (hcs_mem u) cu hcu)
        cv (spec.constituents_lt _ (hcs_mem v) cv hcv) hne)
      (List.mem_toFinset.mpr hxcu) (List.mem_toFinset.mpr hxcv)
  have hbr_inter : ∀ u : Fin (spec.toRow namesFn hbij hinj).n,
      (brVerts.getD u.1 []).toFinset ∩ X = (spec.toRow namesFn hbij hinj).label u := by
    intro u
    rw [hbrV_get u]
    ext x
    simp only [Finset.mem_inter, List.mem_toFinset, List.mem_flatMap, RowSpec.toRow, List.mem_filterMap]
    constructor
    · rintro ⟨⟨c, hc, hxc⟩, hxX⟩
      have hclt := spec.constituents_lt _ (hcs_mem u) c hc
      by_cases hck : c < k
      · have hx_in : x ∈ (C.cV c).toFinset ∩ X := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxc, hxX⟩
        rw [C.cV_named c hck, Finset.mem_singleton] at hx_in
        exact ⟨c, hc, by simp [hck, namesFn, hx_in]⟩
      · have hj : c - k < δ := by wr_omega
        have heq_c : k + (c - k) = c := by wr_omega
        have hx_in : x ∈ (C.cV (k + (c - k))).toFinset ∩ X :=
          Finset.mem_inter.mpr ⟨by rw [heq_c]; exact List.mem_toFinset.mpr hxc, hxX⟩
        rw [C.cV_unnamed (c - k) hj] at hx_in
        exact absurd hx_in (Finset.notMem_empty _)
    · rintro ⟨c, hc, hopt⟩
      by_cases hck : c < k
      · simp only [hck, ↓reduceDIte, Option.some.injEq] at hopt
        have hmem : namesFn ⟨c, hck⟩ ∈ (C.cV c).toFinset ∩ X := by
          rw [C.cV_named c hck]; simp [namesFn]
        rw [hopt] at hmem
        exact ⟨⟨c, hc, List.mem_toFinset.mp (Finset.mem_inter.mp hmem).1⟩, (Finset.mem_inter.mp hmem).2⟩
      · simp [hck] at hopt
  have hjoin_pair : ∀ u v : Fin spec.rN, u ≠ v →
      ∃ hm : C.joinMat.getD ((spec.constituents.getD u.1 []).headD 0 * (k + δ) +
          (spec.constituents.getD v.1 []).headD 0) 0 < G.m,
        ∃ a ∈ (brVerts.getD u.1 []).toFinset, ∃ b ∈ (brVerts.getD v.1 []).toFinset,
          Joins (G.edge ⟨C.joinMat.getD ((spec.constituents.getD u.1 []).headD 0 * (k + δ) +
            (spec.constituents.getD v.1 []).headD 0) 0, hm⟩) a b := by
    intro u v huv
    have hmemU := hcs_mem u
    have hmemV := hcs_mem v
    have hheadU : (spec.constituents.getD u.1 []).headD 0 ∈ spec.constituents.getD u.1 [] := by
      cases hc : spec.constituents.getD u.1 [] with
      | nil => exact absurd hc (spec.constituents_ne _ hmemU)
      | cons a t => simp
    have hheadV : (spec.constituents.getD v.1 []).headD 0 ∈ spec.constituents.getD v.1 [] := by
      cases hc : spec.constituents.getD v.1 [] with
      | nil => exact absurd hc (spec.constituents_ne _ hmemV)
      | cons a t => simp
    have hne : (spec.constituents.getD u.1 []).headD 0 ≠ (spec.constituents.getD v.1 []).headD 0 :=
      fun heq => spec.constituents_disj u v huv hheadU (heq ▸ hheadV)
    obtain ⟨hm, a, ha, b, hb, hjoin⟩ :=
      C.joinMat_spec _ (spec.constituents_lt _ hmemU _ hheadU) _ (spec.constituents_lt _ hmemV _ hheadV) hne
    refine ⟨hm, a, ?_, b, ?_, hjoin⟩
    · rw [hbrV_get u, List.mem_toFinset, List.mem_flatMap]
      exact ⟨_, hheadU, List.mem_toFinset.mp ha⟩
    · rw [hbrV_get v, List.mem_toFinset, List.mem_flatMap]
      exact ⟨_, hheadV, List.mem_toFinset.mp hb⟩
  let M : RowTreeModel G (spec.toRow namesFn hbij hinj) :=
    { branch := fun u => (brVerts.getD u.1 []).toFinset
      treeEdges := fun u => brTrees.getD u.1 []
      branch_tree := fun u => hbr_tree u
      branch_disjoint := fun u v huv => hbr_disj u v huv
      branch_inter_names := hbr_inter
      joinEdge := fun u v huv => ⟨_, (hjoin_pair u v huv.ne).1⟩
      joinEdge_spec := fun u v huv => (hjoin_pair u v huv.ne).2 }
  have htrees_ofFn : List.ofFn M.treeEdges = brTrees := by
    apply List.ext_getElem
    · simp [brTrees, emitRowTrees, spec.constituents_len, RowSpec.toRow]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, M]
      rw [List.getD_eq_getElem _ _ hi2]
  refine ⟨M, brVerts, jEdges, by simp [brVerts, emitRowVerts, spec.constituents_len], ?_,
    by simp [jEdges, emitRowJEdges], ?_, ?_⟩
  · intro u
    refine ⟨?_, rfl⟩
    rw [hbrV_get u]
    have hmem := hcs_mem u
    exact nodup_flatMap_disj (spec.constituents_nd _ hmem)
      (fun c hc => C.cV_nd c (spec.constituents_lt _ hmem c hc))
      (fun a ha b hb hne => C.cV_disj a (spec.constituents_lt _ hmem a ha)
        b (spec.constituents_lt _ hmem b hb) hne)
  · intro idx
    have hlt_e := spec.rEdges_lt _ (List.getElem_mem idx.2)
    have hget_j : jEdges.getD idx.1 0 =
        C.joinMat.getD ((spec.constituents.getD spec.rEdges[idx].1 []).headD 0 * (k + δ) +
          (spec.constituents.getD spec.rEdges[idx].2 []).headD 0) 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [jEdges, emitRowJEdges])]
      simp [jEdges, emitRowJEdges]
    rw [hget_j]
    exact hjoin_pair ⟨spec.rEdges[idx].1, Nat.lt_trans hlt_e.1 hlt_e.2⟩
      ⟨spec.rEdges[idx].2, hlt_e.2⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; wr_omega)
  · rw [htrees_ofFn]; rfl

/-! ## Section 2: Branch spanning forest via BFS (`gfBranchBfsOne`, `gfBranchForest`) -/

/-- Run BFS inside branch `t` (vertices `v` with `brId[v] == t`) starting from `r0`, appending the
discovered vertices into `vBuf[vPos ..]` (which also serves as the BFS queue!) and tree edges
into `teBuf[tePos ..]`. Writes updated `(tl, tePos)` into `outMeta[0..1]` and returns `0`. -/
wram_def gfBranchBfsOne (oG, bG, eG, brId, vis, vBuf, teBuf, t, r0, vPos, tePos, outMeta) {
  mem[vis + r0] := 1
  mem[vBuf + vPos] := r0
  hd := vPos
  tl := vPos + 1
  while hd < tl {
    u := mem[vBuf + hd]
    hd := hd + 1
    lo := mem[oG + u]
    hi := mem[oG + u + 1]
    for j in lo .. hi {
      v := mem[bG + j]
      if mem[brId + v] == t {
        if mem[vis + v] == 0 {
          mem[vis + v] := 1
          mem[vBuf + tl] := v
          tl := tl + 1
          mem[teBuf + tePos] := mem[eG + j]
          tePos := tePos + 1
        }
      }
    }
    v := 0
  }
  mem[outMeta] := tl
  mem[outMeta + 1] := tePos
  return 0
}

/-- Invariant of the BFS inside a single branch `B ⊆ Finset.range G.n` with label `t`:
`Q` is the list of discovered vertices (`r0` first, nodup, subset of `B`), `T` is the list of
discovered tree edges (`IsBranchTree G Q.toFinset T`), `vis` marks exactly `Q` among `B` (and
leaves outside `B` unchanged), and every `u ∈ Q.take hd` has all its `B`-neighbors in `Q`. -/
def BranchBfsInv (G : Graph) (B : Finset ℕ) (vis0 vis Q T : List ℕ) (hd : ℕ) : Prop :=
  vis.length = G.n ∧
  Q.Nodup ∧
  (∀ v ∈ Q, v ∈ B) ∧
  hd ≤ Q.length ∧
  IsBranchTree G Q.toFinset T ∧
  (∀ v < G.n, v ∈ Q → vis.getD v 0 = 1) ∧
  (∀ v < G.n, v ∈ B → v ∉ Q → vis.getD v 0 = 0) ∧
  (∀ v < G.n, v ∉ B → vis.getD v 0 = vis0.getD v 0) ∧
  (∀ r < hd, ∀ w ∈ Wram.incNbrList G (Q.getD r 0), w ∈ B → w ∈ Q)

private lemma branchBfsInv_complete {G : Graph} {B : Finset ℕ}
    (hBconn : G.IsConnectedSet (B : Set ℕ))
    {vis0 vis Q T : List ℕ} (hinv : BranchBfsInv G B vis0 vis Q T Q.length) :
    Q.toFinset = B := by
  apply Finset.Subset.antisymm
  · intro v hv; exact hinv.2.2.1 v (List.mem_toFinset.mp hv)
  · intro v hv
    obtain ⟨r0, hr0⟩ := hinv.2.2.2.2.1.1
    have hr0Q : r0 ∈ Q := List.mem_toFinset.mp hr0
    have hr0B : r0 ∈ B := hinv.2.2.1 r0 hr0Q
    obtain ⟨walk⟩ := hBconn.preconnected ⟨r0, hr0B⟩ ⟨v, hv⟩
    have hgo : ∀ {a b : ↥(B : Set ℕ)} (w : (G.adj.induce (B : Set ℕ)).Walk a b),
        a.1 ∈ Q → b.1 ∈ Q := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons a₁ a₂ _ hadj _ ih =>
        intro ha₁
        obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem ha₁
        have hmem_nbr : a₂.1 ∈ Wram.incNbrList G a₁.1 := (Wram.adj_iff_mem_incNbrList.mp hadj).2
        rw [← heq, ← List.getD_eq_getElem _ 0 hidx] at hmem_nbr
        exact ih (hinv.2.2.2.2.2.2.2.2 idx hidx a₂.1 hmem_nbr a₂.2)
    exact List.mem_toFinset.mpr (hgo walk hr0Q)

private lemma sum_deg_sub {G : Graph} {Q : List ℕ} {B : Finset ℕ}
    (hnd : Q.Nodup) (hsub : ∀ v ∈ Q, v ∈ B) :
    (Q.map fun u => (Wram.incNbrList G u).length).sum ≤
      ∑ u ∈ B, (Wram.incNbrList G u).length := by
  have h1 : (Q.map fun u => (Wram.incNbrList G u).length).sum =
      ∑ u ∈ Q.toFinset, (Wram.incNbrList G u).length := by
    rw [← List.sum_toFinset _ hnd]
  rw [h1]
  exact Finset.sum_le_sum_of_subset fun v hv => hsub v (List.mem_toFinset.mp hv)

/-- Specification of `gfBranchBfsOne`. -/
def gfBranchBfsOneSpec (w : ℕ) :
    Spec (Graph × Finset ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (G, B, t, r0, brId, vis0, vBuf0, teBuf0, vPos, tePos, om0) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (eG : ℕ) (brIdA : ℕ) (visA : ℕ) (vBufA : ℕ) (teBufA : ℕ) (outMeta : ℕ),
    ⌜args = [oG, bG, eG, brIdA, visA, vBufA, teBufA, t, r0, vPos, tePos, outMeta] ∧
      G.IsValid ∧ B ⊆ Finset.range G.n ∧ G.IsConnectedSet (B : Set ℕ) ∧
      r0 ∈ B ∧ brId.length = G.n ∧ vis0.length = G.n ∧
      (∀ v < G.n, brId.getD v 0 = t ↔ v ∈ B) ∧
      (∀ v ∈ B, vis0.getD v 0 = 0) ∧
      vPos + B.card ≤ vBuf0.length ∧ tePos + B.card ≤ teBuf0.length ∧
      vPos + B.card < 2 ^ w ∧ tePos + B.card < 2 ^ w ∧
      om0.length = 2 ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Wram.incAssn oG bG eG G *
      Assn.list brIdA brId *
      Assn.list visA vis0 *
      Assn.list vBufA vBuf0 *
      Assn.list teBufA teBuf0 *
      Assn.list outMeta om0
  post := fun (G, B, t, r0, brId, vis0, vBuf0, teBuf0, vPos, tePos, _) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (eG : ℕ) (brIdA : ℕ) (visA : ℕ) (vBufA : ℕ) (teBufA : ℕ) (outMeta : ℕ)
      (vis1 : List ℕ) (Q : List ℕ) (T : List ℕ),
    ⌜args = [oG, bG, eG, brIdA, visA, vBufA, teBufA, t, r0, vPos, tePos, outMeta] ∧ r = 0 ∧
      vis1.length = G.n ∧
      Q.Nodup ∧ Q.toFinset = B ∧ Q.length = B.card ∧
      IsBranchTree G B T ∧ T.length + 1 = B.card ∧
      (∀ v < G.n, v ∈ B → vis1.getD v 0 = 1) ∧
      (∀ v < G.n, v ∉ B → vis1.getD v 0 = vis0.getD v 0)⌝ *
      Wram.incAssn oG bG eG G *
      Assn.list brIdA brId *
      Assn.list visA vis1 *
      Assn.list vBufA (vBuf0.take vPos ++ Q ++ vBuf0.drop (vPos + Q.length)) *
      Assn.list teBufA (teBuf0.take tePos ++ T ++ teBuf0.drop (tePos + T.length)) *
      Assn.list outMeta [vPos + Q.length, tePos + T.length]

/-- Step cost of `gfBranchBfsOne`: `O(∑_{u ∈ B} (deg(u) + 1) + 1)`. -/
def gfBranchBfsOneCost (G : Graph) (B : Finset ℕ) : ℕ :=
  65 * (∑ u ∈ B, (Wram.incNbrList G u).length) + 80 * B.card + 80

private lemma list_splice_set {L0 A : List ℕ} {pos x : ℕ}
    (hfit : pos + A.length + 1 ≤ L0.length) :
    (L0.take pos ++ A ++ L0.drop (pos + A.length)).set (pos + A.length) x =
      L0.take pos ++ (A ++ [x]) ++ L0.drop (pos + (A ++ [x]).length) := by
  have h1 : (L0.take pos ++ A).length = pos + A.length := by
    rw [List.length_append, List.length_take_of_le (by wr_omega)]
  have hdrop : L0.drop (pos + A.length) =
      L0[pos + A.length]'(by wr_omega) :: L0.drop (pos + A.length + 1) :=
    List.drop_eq_getElem_cons (by wr_omega)
  rw [hdrop, List.set_append, h1]
  simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.length_append,
    List.length_singleton, List.append_assoc, List.singleton_append]
  rfl

private lemma list_splice_length {L0 A : List ℕ} {pos : ℕ} (hfit : pos + A.length ≤ L0.length) :
    (L0.take pos ++ A ++ L0.drop (pos + A.length)).length = L0.length := by
  simp only [List.length_append, List.length_take_of_le (by wr_omega : pos ≤ L0.length),
    List.length_drop]
  wr_omega

private lemma list_splice_getElem {L0 A : List ℕ} {pos idx : ℕ}
    (hfit : pos + A.length ≤ L0.length) (hidx : idx < A.length) :
    (L0.take pos ++ A ++ L0.drop (pos + A.length))[pos + idx]'(by rw [list_splice_length hfit]; wr_omega) =
      A[idx]'hidx := by
  have htake : (L0.take pos).length = pos := List.length_take_of_le (by wr_omega)
  have h1 : (L0.take pos ++ A).length = pos + A.length := by rw [List.length_append, htake]
  rw [List.getElem_append_left (by wr_omega : pos + idx < (L0.take pos ++ A).length),
    List.getElem_append_right (by wr_omega : (L0.take pos).length ≤ pos + idx)]
  simp only [htake, Nat.add_sub_cancel_left]

theorem gfBranchBfsOne_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some gfBranchBfsOne) :
    Meets w p f ((gfBranchBfsOneSpec w).withCost fun x _ => gfBranchBfsOneCost x.1 x.2.1) := by
  sep_enter ⟨G, B, t, r0, brId, vis0, vBuf0, teBuf0, vPos, tePos, om0⟩
    with hG hBsub hBconn hr0B hbrId_len Hvis0_len hbrId_iff Hvis0_B hvBuf_fit hteBuf_fit hv_w hte_w hom0 hout_fit hw1
  have hr0_lt : r0 < G.n := Finset.mem_range.mp (hBsub hr0B)
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨r0, hr0B⟩
  have hloG := length_offsets G.n (Wram.incNbrList G)
  have hltG_s : (targets G.n (Wram.incNbrList G)).length = start (Wram.incNbrList G) G.n :=
    length_targets G.n (Wram.incNbrList G)
  have hleG : (targets G.n (Wram.incEidList G)).length = start (Wram.incNbrList G) G.n := by
    rw [length_targets, Wram.start_incEidList_eq]
  -- Unfold `Wram.incAssn` into three `Assn.list`s
  have hinc_eq : Wram.incAssn oG bG eG G =
      Assn.list oG (offsets G.n (Wram.incNbrList G)) *
      Assn.list bG (targets G.n (Wram.incNbrList G)) *
      Assn.list eG (targets G.n (Wram.incEidList G)) := rfl
  sep_apply hinc_eq
  -- Initial writes: `vis[r0] := 1`, `vBuf[vPos] := r0`, `hd := vPos`, `tl := vPos + 1`
  sep_step -- mem[vis + r0] := 1
  have hv_init_set : vBuf0.set vPos r0 = vBuf0.take vPos ++ [r0] ++ vBuf0.drop (vPos + 1) := by
    have h0 : vBuf0 = vBuf0.take vPos ++ [] ++ vBuf0.drop (vPos + 0) := by simp
    conv_lhs => rw [h0]
    simpa using list_splice_set (L0 := vBuf0) (A := []) (pos := vPos) (x := r0) (by simp; wr_omega)
  have hte_init : teBuf0 = teBuf0.take tePos ++ [] ++ teBuf0.drop (tePos + ([] : List ℕ).length) := by simp
  sep_step -- mem[vBuf + vPos] := r0
  sep_apply (congrArg (Assn.list vBufA) hv_init_set)
  sep_apply (congrArg (Assn.list teBufA) hte_init)
  sep_step -- hd := vPos
  sep_step -- tl := vPos + 1
  -- Initial BFS invariant at `(vis0.set r0 1, [r0], [], 0)`
  have hbfs0 : BranchBfsInv G B vis0 (vis0.set r0 1) [r0] [] 0 := by
    refine ⟨by simp [Hvis0_len], List.nodup_singleton r0, fun v hv => (List.mem_singleton.mp hv) ▸ hr0B,
      by simp, by simpa using isBranchTree_singleton hr0_lt, ?_, ?_, ?_, fun r hr => by wr_omega⟩
    · intro v hv hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      rw [List.getD_eq_getElem _ _ (by simp [Hvis0_len, hv]), List.getElem_set_self]
    · intro v hv hvB hnot
      have hne : v ≠ r0 := fun h => hnot (by simp [h])
      rw [List.getD_eq_getElem _ _ (by simp [Hvis0_len, hv]), List.getElem_set_ne hne.symm,
        ← List.getD_eq_getElem _ 0 (by wr_omega)]
      exact Hvis0_B v hvB
    · intro v hv hvNB
      have hne : v ≠ r0 := fun h => hvNB (h ▸ hr0B)
      rw [List.getD_eq_getElem _ _ (by simp [Hvis0_len, hv]), List.getElem_set_ne hne.symm,
        ← List.getD_eq_getElem _ 0 (by wr_omega)]
  -- `while hd < tl` with measure `B.card - hd`
  let remDeg : List ℕ → ℕ → ℕ := fun Q hd =>
    (∑ u ∈ B, (Wram.incNbrList G u).length) - ((Q.take hd).map fun u => (Wram.incNbrList G u).length).sum
  let outerInv : List ℕ → List ℕ → List ℕ → ℕ → Prop := fun vis Q T hd =>
    BranchBfsInv G B vis0 vis Q T hd ∧ Q.length ≤ B.card ∧ T.length + 1 = Q.length
  sep_while
    (fun (st : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let vis := st.1; let Q := st.2.1; let T := st.2.2.1; let hd := st.2.2.2.1
      let u0 := st.2.2.2.2.1; let lo0 := st.2.2.2.2.2.1; let hi0 := st.2.2.2.2.2.2.1
      let j0 := st.2.2.2.2.2.2.2.1; let v0 := st.2.2.2.2.2.2.2.2
      ⟨[oG, bG, eG, brIdA, visA, vBufA, teBufA, t, r0, vPos, tePos + T.length, outMeta,
        vPos + hd, vPos + Q.length, u0, lo0, hi0, j0, v0],
       outerInv vis Q T hd,
       65 * remDeg Q hd + 80 * (B.card - hd) + 35,
       [Assn.list oG (offsets G.n (Wram.incNbrList G)),
        Assn.list bG (targets G.n (Wram.incNbrList G)),
        Assn.list eG (targets G.n (Wram.incEidList G)),
        Assn.list brIdA brId,
        Assn.list visA vis,
        Assn.list vBufA (vBuf0.take vPos ++ Q ++ vBuf0.drop (vPos + Q.length)),
        Assn.list teBufA (teBuf0.take tePos ++ T ++ teBuf0.drop (tePos + T.length)),
        Assn.list outMeta om0]⟩)
    (fun st => B.card - st.2.2.2.1)
    from (vis0.set r0 1, [r0], [], 0, 0, 0, 0, 0, 0)
    with ⟨vis, Q, T, hd, t_u, t_lo, t_hi, t_j, t_v⟩
  · -- Loop body: `vPos + hd < vPos + Q.length`, i.e., `hd < Q.length`
    rcases hinv with ⟨hbfs, hQle, hTlen⟩
    have hhd_lt : hd < Q.length := by wr_omega
    wr_set u := Q[hd]'hhd_lt
    have huB : u ∈ B := hbfs.2.2.1 u (List.getElem_mem hhd_lt)
    have hu_lt : u < G.n := Finset.mem_range.mp (hBsub huB)
    have htake_succ : Q.take (hd + 1) = Q.take hd ++ [u] := List.take_succ_eq_append_getElem hhd_lt
    have hsum_step : ((Q.take (hd + 1)).map fun x => (Wram.incNbrList G x).length).sum =
        ((Q.take hd).map fun x => (Wram.incNbrList G x).length).sum + (Wram.incNbrList G u).length := by
      rw [htake_succ, List.map_append, List.sum_append]; simp
    have hsum_le : ((Q.take (hd + 1)).map fun x => (Wram.incNbrList G x).length).sum ≤
        ∑ x ∈ B, (Wram.incNbrList G x).length :=
      sum_deg_sub (hbfs.2.1.take) (fun x hx => hbfs.2.2.1 x (List.mem_of_mem_take hx))
    have hrem_split : remDeg Q hd = remDeg Q (hd + 1) + (Wram.incNbrList G u).length := by
      unfold remDeg; wr_omega
    have hvBuf_len := list_splice_length (L0 := vBuf0) (A := Q) (pos := vPos) (by wr_omega)
    have hu_get : (vBuf0.take vPos ++ Q ++ vBuf0.drop (vPos + Q.length))[vPos + hd]'(by wr_omega) = u :=
      list_splice_getElem (by wr_omega) hhd_lt
    have hO0 : (offsets G.n (Wram.incNbrList G))[u]'(by wr_omega) = start (Wram.incNbrList G) u := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega)]
    have hO1 : (offsets G.n (Wram.incNbrList G))[u + 1]'(by wr_omega) =
        start (Wram.incNbrList G) u + (Wram.incNbrList G u).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD _ (by wr_omega), start_succ]
    have hsm := start_mono (Wram.incNbrList G) (show u + 1 ≤ G.n by wr_omega)
    have hss := start_succ (Wram.incNbrList G) u
    sep_step -- u := mem[vBuf + hd]
    have hu_eq : u_1 = u := by rwa [← hu_get]
    subst hu_eq
    sep_step -- hd := hd + 1
    sep_step -- lo := mem[oG + u]
    sep_step -- hi := mem[oG + u + 1]
    have hlo_eq : lo = start (Wram.incNbrList G) u := by rwa [← hO0]
    have hhi_eq : hi = start (Wram.incNbrList G) u + (Wram.incNbrList G u).length := by rwa [← hO1]
    subst hlo_eq; subst hhi_eq
    wr_set lo0 := start (Wram.incNbrList G) u
    wr_set degU := (Wram.incNbrList G u).length
    -- Inner `for j in lo .. hi` loop over neighbors of `u`!
    let innerInv : ℕ → List ℕ → List ℕ → List ℕ → Prop := fun j visC QC TC =>
      lo0 ≤ j ∧ BranchBfsInv G B vis0 visC QC TC hd ∧
      QC.take (hd + 1) = Q.take (hd + 1) ∧
      QC.length ≤ B.card ∧ TC.length + 1 = QC.length ∧
      (∀ r < j - lo0, ∀ (hr : r < degU),
        (Wram.incNbrList G u)[r]'hr ∈ B → (Wram.incNbrList G u)[r]'hr ∈ QC)
    sep_for (fun j (ist : List ℕ × List ℕ × List ℕ × ℕ) =>
      let visC := ist.1; let QC := ist.2.1; let TC := ist.2.2.1; let vC := ist.2.2.2
      ⟨[oG, bG, eG, brIdA, visA, vBufA, teBufA, t, r0, vPos, tePos + TC.length, outMeta,
        vPos + (hd + 1), vPos + QC.length, u, lo0, lo0 + degU, j, vC],
       innerInv j visC QC TC,
       50 * (lo0 + degU - j) + 65 * remDeg Q (hd + 1) + 80 * (B.card - (hd + 1)) + 45,
       [Assn.list oG (offsets G.n (Wram.incNbrList G)),
        Assn.list bG (targets G.n (Wram.incNbrList G)),
        Assn.list eG (targets G.n (Wram.incEidList G)),
        Assn.list brIdA brId,
        Assn.list visA visC,
        Assn.list vBufA (vBuf0.take vPos ++ QC ++ vBuf0.drop (vPos + QC.length)),
        Assn.list teBufA (teBuf0.take tePos ++ TC ++ teBuf0.drop (tePos + TC.length)),
        Assn.list outMeta om0]⟩) with ⟨visC, QC, TC, t_vC⟩
    · dsimp only
      rcases hinv with ⟨hj_lo, hbfsC, hQC_take, hQC_le, hTC_len, hseen⟩
      obtain ⟨r, rfl⟩ : ∃ r, j = lo0 + r := ⟨j - lo0, by wr_omega⟩
      have hr : r < degU := by wr_omega
      have hT_v : (targets G.n (Wram.incNbrList G))[lo0 + r]'(by wr_omega) = (Wram.incNbrList G u)[r]'hr := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hu_lt hr, List.getD_eq_getElem _ _ hr]
      have hdeg_eq : (Wram.incEidList G u).length = degU := by
        simp [degU, Wram.incNbrList, Wram.incEidList]
      have hT_e : (targets G.n (Wram.incEidList G))[lo0 + r]'(by wr_omega) =
          (Wram.incEidList G u)[r]'(by wr_omega) := by
        rw [← List.getD_eq_getElem _ 0, show lo0 = start (Wram.incEidList G) u by
          simp [lo0, Wram.start_incEidList_eq], targets_getD hu_lt (by wr_omega),
          List.getD_eq_getElem _ _ (by wr_omega)]
      wr_set wv := (Wram.incNbrList G u)[r]'hr
      wr_set ej := (Wram.incEidList G u)[r]'(by wr_omega)
      have hwv_lt : wv < G.n := Wram.incNbrList_lt hG (List.getElem_mem hr)
      have hpair_mem : (wv, ej) ∈ Wram.incidences G u := by
        have h1 : (Wram.incidences G u)[r]'(by simp [degU, Wram.incNbrList] at hr; exact hr) = (wv, ej) := by
          ext <;> simp [wv, ej, Wram.incNbrList, Wram.incEidList]
        rw [← h1]; exact List.getElem_mem _
      obtain ⟨hej_lt, hjoin_ue⟩ := Wram.mem_incidences_iff.mp hpair_mem
      have hjoin_edge : Joins (G.edge ⟨ej, hej_lt⟩) u wv := by
        rw [List.getD_eq_getElem _ _ hej_lt] at hjoin_ue; exact hjoin_ue
      have hvisC_len := hbfsC.1
      sep_step -- v := mem[bG + j]
      have hv_eq : v = wv := by rwa [← hT_v]
      subst hv_eq
      sep_step -- if mem[brId + v] == t
      · -- `wv ∈ B`!
        have hwvB : wv ∈ B := (hbrId_iff wv hwv_lt).mp (by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_1)
        sep_step -- if mem[vis + v] == 0
        · -- `wv` is unvisited (`visC[wv] = 0`), so `wv ∉ QC`!
          have hwv_notQ : wv ∉ QC := by
            intro hm
            have h1 := hbfsC.2.2.2.2.2.1 wv hwv_lt hm
            rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1; wr_omega
          have hQC_lt_B : QC.length < B.card := by
            have hsub : insert wv QC.toFinset ⊆ B :=
              Finset.insert_subset hwvB (fun z hz => hbfsC.2.2.1 z (List.mem_toFinset.mp hz))
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hwv_notQ]), List.toFinset_card_of_nodup hbfsC.2.1] at hcard
            wr_omega
          have hvBuf_lenC := list_splice_length (L0 := vBuf0) (A := QC) (pos := vPos) (by wr_omega)
          have hteBuf_lenC := list_splice_length (L0 := teBuf0) (A := TC) (pos := tePos) (by wr_omega)
          have hset_v := list_splice_set (L0 := vBuf0) (A := QC) (pos := vPos) (x := wv) (by wr_omega)
          have hset_te := list_splice_set (L0 := teBuf0) (A := TC) (pos := tePos) (x := ej) (by wr_omega)
          -- `IsBranchTree` grows by adding `wv` and edge `ej`!
          have hu_in_QC : u ∈ QC.toFinset := by
            have h1 : u ∈ (Q.take (hd + 1)).toFinset := by
              rw [htake_succ]; simp
            rw [← hQC_take] at h1
            exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h1))
          have hT_next : IsBranchTree G (QC ++ [wv]).toFinset (TC ++ [ej]) := by
            have hdisj : Disjoint QC.toFinset ({wv} : Finset ℕ) := by
              simp [hwv_notQ]
            have hm := hbfsC.2.2.2.2.1.union_of_edge (isBranchTree_singleton hwv_lt) hdisj
              hu_in_QC (Finset.mem_singleton_self wv) (j := ⟨ej, hej_lt⟩) hjoin_edge
            have hset_eq : QC.toFinset ∪ {wv} = (QC ++ [wv]).toFinset := by ext z; simp
            have hperm : (ej :: (TC ++ [])).Perm (TC ++ [ej]) := by
              rw [List.append_nil]; exact (List.perm_append_singleton ej TC).symm
            rw [hset_eq] at hm
            rcases hm with ⟨hne, hsub, hndE, hlenE, hedgesE, hconnE⟩
            refine ⟨hne, hsub, hperm.nodup_iff.mp hndE, by rw [← hperm.length_eq]; exact hlenE,
              fun e he => hedgesE e (hperm.mem_iff.mpr he), ?_⟩
            have hgeq : edgeListAdj G (TC ++ [ej]) = edgeListAdj G (ej :: (TC ++ [])) := by
              ext a b; simp only [edgeListAdj, hperm.mem_iff]
            rw [hgeq]; exact hconnE
          have hbfs_next : BranchBfsInv G B vis0 (visC.set wv 1) (QC ++ [wv]) (TC ++ [ej]) hd := by
            refine ⟨by simp [hvisC_len], List.nodup_append.mpr ⟨hbfsC.2.1, List.nodup_singleton wv,
                fun a ha b hb heq => hwv_notQ (by simp at hb; exact hb ▸ heq ▸ ha)⟩,
              fun z hz => by
                rcases List.mem_append.mp hz with hz | hz
                · exact hbfsC.2.2.1 z hz
                · simp at hz; exact hz ▸ hwvB,
              by simp; have := hbfsC.2.2.2.1; wr_omega, hT_next, ?_, ?_, ?_, ?_⟩
            · intro z hz hmem
              rcases List.mem_append.mp hmem with hm | hm
              · by_cases hzw : z = wv
                · subst hzw; rw [List.getD_eq_getElem _ _ (by simp [hvisC_len, hz]), List.getElem_set_self]
                · rw [List.getD_eq_getElem _ _ (by simp [hvisC_len, hz]), List.getElem_set_ne (Ne.symm hzw),
                    ← List.getD_eq_getElem _ 0 (by wr_omega)]
                  exact hbfsC.2.2.2.2.2.1 z hz hm
              · simp at hm; subst hm
                rw [List.getD_eq_getElem _ _ (by simp [hvisC_len, hz]), List.getElem_set_self]
            · intro z hz hzB hznot
              simp only [List.mem_append, List.mem_singleton, not_or] at hznot
              rw [List.getD_eq_getElem _ _ (by simp [hvisC_len, hz]), List.getElem_set_ne (Ne.symm hznot.2),
                ← List.getD_eq_getElem _ 0 (by wr_omega)]
              exact hbfsC.2.2.2.2.2.2.1 z hz hzB hznot.1
            · intro z hz hzNB
              have hne : z ≠ wv := fun h => hzNB (h ▸ hwvB)
              rw [List.getD_eq_getElem _ _ (by simp [hvisC_len, hz]), List.getElem_set_ne (Ne.symm hne),
                ← List.getD_eq_getElem _ 0 (by wr_omega)]
              exact hbfsC.2.2.2.2.2.2.2.1 z hz hzNB
            · intro i hi w' hw' hw'B
              have hi_lt : i < QC.length := by have := hbfsC.2.2.2.1; wr_omega
              rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_append_left hi_lt,
                ← List.getD_eq_getElem _ 0 hi_lt] at hw'
              exact List.mem_append_left _ (hbfsC.2.2.2.2.2.2.2.2 i hi w' hw' hw'B)
          have htake_next : (QC ++ [wv]).take (hd + 1) = Q.take (hd + 1) := by
            have hle_qc : hd + 1 ≤ QC.length := by
              have h1 := congrArg List.length hQC_take
              simp only [List.length_take] at h1; wr_omega
            rw [List.take_append_of_le_length hle_qc, hQC_take]
          sep_step -- mem[vis + wv] := 1
          sep_step -- mem[vBuf + tl] := wv
          sep_apply (congrArg (Assn.list vBufA) hset_v)
          sep_step -- tl := tl + 1
          sep_step -- mem[teBuf + tePos] := mem[eG + j]
          rw [hT_e]
          sep_apply (congrArg (Assn.list teBufA) hset_te)
          sep_step -- tePos := tePos + 1
          exact ⟨by wr_omega, hbfs_next, htake_next, by simp; wr_omega, by simp; wr_omega, fun r' hr' hdeg' hw'B => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show r' < r + 1 by wr_omega) with hlt | rfl
            · exact List.mem_append_left _ (hseen r' (by wr_omega) hdeg' hw'B)
            · exact List.mem_append_right _ (List.mem_singleton_self _)⟩
        · -- `visC[wv] ≠ 0`, so `wv ∈ QC` already!
          have hwv_inQ : wv ∈ QC := by
            by_contra hnot
            have h0 := hbfsC.2.2.2.2.2.2.1 wv hwv_lt hwvB hnot
            rw [List.getD_eq_getElem _ _ (by wr_omega)] at h0; wr_omega
          sep_run
          · exact ⟨by wr_omega, hbfsC, hQC_take, hQC_le, hTC_len, fun r' hr' hdeg' hw'B => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp (show r' < r + 1 by wr_omega) with hlt | rfl
              · exact hseen r' (by wr_omega) hdeg' hw'B
              · exact hwv_inQ⟩
      · -- `brId[wv] ≠ t`, so `wv ∉ B`!
        have hwvNB : wv ∉ B := fun hB => by
          have := (hbrId_iff wv hwv_lt).mpr hB
          rw [List.getD_eq_getElem _ _ (by wr_omega)] at this; exact hcond_1 this
        sep_run
        · exact ⟨by wr_omega, hbfsC, hQC_take, hQC_le, hTC_len, fun r' hr' hdeg' hw'B => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp (show r' < r + 1 by wr_omega) with hlt | rfl
            · exact hseen r' (by wr_omega) hdeg' hw'B
            · exact absurd hw'B hwvNB⟩
    · -- After inner `for j in lo .. hi`: all `B`-neighbors of `u` are in `QC`, so `BranchBfsInv` holds at `hd + 1`!
      rcases hinv with ⟨_, hbfsC, hQC_take, hQC_le, hTC_len, hseen⟩
      have hhd1_le : hd + 1 ≤ QC.length := by
        have h1 := congrArg List.length hQC_take
        simp only [List.length_take] at h1; wr_omega
      have hQC_hd : QC.getD hd 0 = u := by
        have h1 : (QC.take (hd + 1))[hd]'(by rw [List.length_take_of_le hhd1_le]; wr_omega) =
            (Q.take (hd + 1))[hd]'(by rw [List.length_take_of_le (by wr_omega)]; wr_omega) := by
          simp only [hQC_take]
        rw [List.getElem_take, List.getElem_take] at h1
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact h1
      have hbfs_next : BranchBfsInv G B vis0 visC QC TC (hd + 1) := by
        refine ⟨hbfsC.1, hbfsC.2.1, hbfsC.2.2.1, hhd1_le, hbfsC.2.2.2.2.1,
          hbfsC.2.2.2.2.2.1, hbfsC.2.2.2.2.2.2.1, hbfsC.2.2.2.2.2.2.2.1, fun i hi w' hw' hw'B => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hbfsC.2.2.2.2.2.2.2.2 i hlt w' hw' hw'B
        · rw [hQC_hd] at hw'
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hw'
          exact hseen r (by wr_omega) hr hw'B
      have hrem_eq : remDeg QC (hd + 1) = remDeg Q (hd + 1) := by
        unfold remDeg; rw [hQC_take]
      sep_step -- v := 0
      · rw [hrem_eq]; push_cast; wr_omega
      · exact ⟨hbfs_next, hQC_le, hTC_len⟩
    · exact ⟨le_refl _, hbfs, rfl, hQle, hTlen, fun _ hr => by wr_omega⟩
  · -- Loop exit: `vPos + hd ≥ vPos + Q.length`, so `hd = Q.length` and `Q.toFinset = B`!
    rcases hinv with ⟨hbfs, _, hTlen⟩
    have hhd_eq : hd = Q.length := by have := hbfs.2.2.2.1; wr_omega
    subst hhd_eq
    have hQB : Q.toFinset = B := branchBfsInv_complete hBconn hbfs
    have hQcard : Q.length = B.card := by rw [← List.toFinset_card_of_nodup hbfs.2.1, hQB]
    have hTcard : T.length + 1 = B.card := by wr_omega
    have hTtree : IsBranchTree G B T := hQB ▸ hbfs.2.2.2.2.1
    have hom_eq : om0 = [om0.getD 0 0, om0.getD 1 0] := by
      cases hc : om0 with
      | nil => rw [hc] at hom0; simp at hom0
      | cons a rest =>
        cases hr : rest with
        | nil => rw [hc, hr] at hom0; simp at hom0
        | cons b tl =>
          cases htl : tl with
          | nil => rfl
          | cons c u => rw [hc, hr, htl] at hom0; simp at hom0
    sep_apply (congrArg (Assn.list outMeta) hom_eq)
    sep_step; sep_step
    sep_apply hinc_eq.symm
    sep_run
    · exact hbfs.1
    · exact hbfs.2.1
    · exact fun v hv hvB => hbfs.2.2.2.2.2.1 v hv (List.mem_toFinset.mp (hQB.symm ▸ hvB))
    · exact hbfs.2.2.2.2.2.2.2.1
  · unfold gfBranchBfsOneCost remDeg; simp; wr_omega
  · exact ⟨hbfs0, hBpos, rfl⟩

/-- Populate `brId[0 .. n - 1]`: `brId[v] = t` for `v ∈ B_{W[t]}` (`t < K`), and `K` otherwise. -/
wram_def gfBuildBrId (fillP : ℕ) (n, brOff, brVerts, avail, wBuf, K, brId) {
  x := fillP(brId, n, K)
  for t in 0 .. K {
    bi := mem[avail + mem[wBuf + t]]
    lo := mem[brOff + bi]
    hi := mem[brOff + bi + 1]
    for pos in lo .. hi {
      mem[brId + mem[brVerts + pos]] := t
    }
  }
  return 0
}

/-- Build `brId` (`brId[v] = t` for `v ∈ B_{W[t]}`, `K` otherwise) and run `gfBranchBfsOne` for
each `t = 0 .. K - 1`, populating `(vOff, vBuf)` and `(teOff, teBuf)`. -/
wram_def gfBranchForest (fillP brIdP bfsP : ℕ)
    (oG, bG, eG, n, brOff, brVerts, avail, wBuf, K, brId, vis, vOff, vBuf, teOff, teBuf, outMeta) {
  x := brIdP(n, brOff, brVerts, avail, wBuf, K, brId)
  x := fillP(vis, n, 0)
  vPos := 0
  tePos := 0
  for t in 0 .. K {
    mem[vOff + t] := vPos
    mem[teOff + t] := tePos
    bi := mem[avail + mem[wBuf + t]]
    r0 := mem[brVerts + mem[brOff + bi]]
    x := bfsP(oG, bG, eG, brId, vis, vBuf, teBuf, t, r0, vPos, tePos, outMeta)
    vPos := mem[outMeta]
    tePos := mem[outMeta + 1]
  }
  mem[vOff + K] := vPos
  mem[teOff + K] := tePos
  return 0
}

/-- Pure branch-ID array: `brId[v] = t` for `v ∈ B_{W[t]}` (`t < W.length`), `K` otherwise. -/
def brIdArray (M : MinorModel) (W : List ℕ) (K n : ℕ) : List ℕ :=
  (List.range W.length).foldl (fun acc t => setValList (M.branch.getD (W.getD t 0) []) t acc)
    (List.replicate n K)

theorem length_brIdArray (M : MinorModel) (W : List ℕ) (K n : ℕ) :
    (brIdArray M W K n).length = n := by
  unfold brIdArray
  have hgo : ∀ (l acc : List ℕ), acc.length = n →
      (l.foldl (fun a t => setValList (M.branch.getD (W.getD t 0) []) t a) acc).length = n := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons t ts ih =>
      intro acc h; simp only [List.foldl_cons]
      exact ih _ (by rw [length_setValList]; exact h)
  exact hgo _ _ (List.length_replicate)

private lemma brIdArray_getD_eq {M : MinorModel} {W : List ℕ} {K n : ℕ}
    (hdisj : ∀ i < W.length, ∀ j < W.length, i ≠ j →
      Disjoint (M.branch.getD (W.getD i 0) []).toFinset (M.branch.getD (W.getD j 0) []).toFinset)
    {v : ℕ} (hv : v < n) :
    ∀ (m : ℕ), m ≤ W.length →
      let arr := (List.range m).foldl (fun acc t => setValList (M.branch.getD (W.getD t 0) []) t acc)
        (List.replicate n K)
      (∀ t < m, v ∈ M.branch.getD (W.getD t 0) [] → arr.getD v 0 = t) ∧
      ((∀ t < m, v ∉ M.branch.getD (W.getD t 0) []) → arr.getD v 0 = K) := by
  intro m
  induction m with
  | zero =>
    intro _; simp only [List.range_zero, List.foldl_nil]
    refine ⟨fun t ht => by wr_omega, fun _ => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hv]), List.getElem_replicate]
  | succ m ih =>
    intro hm
    have ih' := ih (by wr_omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    wr_set prev := (List.range m).foldl (fun acc t => setValList (M.branch.getD (W.getD t 0) []) t acc)
      (List.replicate n K)
    have hprev_len : prev.length = n := by
      have hgo : ∀ (l acc : List ℕ), acc.length = n →
          (l.foldl (fun a t => setValList (M.branch.getD (W.getD t 0) []) t a) acc).length = n := by
        intro l; induction l with
        | nil => intro a h; exact h
        | cons _ _ ihl => intro a h; exact ihl _ (by rw [length_setValList]; exact h)
      exact hgo _ _ List.length_replicate
    constructor
    · intro t ht hvt
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · have hnotm : v ∉ M.branch.getD (W.getD m 0) [] := fun hvm =>
          Finset.disjoint_left.mp (hdisj t (by wr_omega) m (by wr_omega) (by wr_omega))
            (List.mem_toFinset.mpr hvt) (List.mem_toFinset.mpr hvm)
        rw [setValList_getD_of_notMem (by wr_omega) hnotm]
        exact ih'.1 t hlt hvt
      · exact setValList_getD_of_mem (hprev_len ▸ hv) hvt
    · intro hnone
      rw [setValList_getD_of_notMem (by wr_omega) (hnone m (Nat.lt_succ_self m))]
      exact ih'.2 fun t ht => hnone t (Nat.lt_succ_of_lt ht)

theorem brIdArray_getD_iff {M : MinorModel} {W : List ℕ} {K n : ℕ}
    (hWlen : W.length = K)
    (hdisj : ∀ i < W.length, ∀ j < W.length, i ≠ j →
      Disjoint (M.branch.getD (W.getD i 0) []).toFinset (M.branch.getD (W.getD j 0) []).toFinset)
    {t : ℕ} (ht : t < K) {v : ℕ} (hv : v < n) :
    (brIdArray M W K n).getD v 0 = t ↔ v ∈ (M.branch.getD (W.getD t 0) []).toFinset := by
  have h := brIdArray_getD_eq (K := K) hdisj hv W.length (le_refl _)
  change (∀ i < W.length, v ∈ M.branch.getD (W.getD i 0) [] → (brIdArray M W K n).getD v 0 = i) ∧
    ((∀ i < W.length, v ∉ M.branch.getD (W.getD i 0) []) → (brIdArray M W K n).getD v 0 = K) at h
  constructor
  · intro heq
    by_contra hnot
    by_cases hex : ∃ i < W.length, v ∈ M.branch.getD (W.getD i 0) []
    · rcases hex with ⟨i, hi, hvi⟩
      have h1 := h.1 i hi hvi
      rw [heq] at h1; subst h1
      exact hnot (List.mem_toFinset.mpr hvi)
    · push Not at hex
      have h1 := h.2 hex
      wr_omega
  · intro hmem
    exact h.1 t (by wr_omega) (List.mem_toFinset.mp hmem)

/-- Specification of `gfBranchForest`. -/
def gfBranchForestSpec (w : ℕ) : Spec (Graph × MinorModel × ℕ × List ℕ × List ℕ) where
  pre := fun (G, M, h, avail, S) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (eG : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ)
      (brIdA : ℕ) (visA : ℕ) (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (outMeta : ℕ)
      (brId0 : List ℕ) (vis0 : List ℕ) (vOff0 : List ℕ) (vBuf0 : List ℕ)
      (teOff0 : List ℕ) (teBuf0 : List ℕ) (om0 : List ℕ),
    let W := S.map (avail.getD · 0)
    ⌜args = [oG, bG, eG, G.n, brOff, brVerts, availA, wBuf, S.length,
        brIdA, visA, vOffA, vBufA, teOffA, teBufA, outMeta] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      (∀ idx ∈ S, idx < avail.length) ∧ (∀ bi ∈ avail, bi < h) ∧ W.Nodup ∧
      brId0.length = G.n ∧ vis0.length = G.n ∧
      vOff0.length = S.length + 1 ∧ vBuf0.length = G.n ∧
      teOff0.length = S.length + 1 ∧ teBuf0.length = G.n ∧ om0.length = 2 ∧
      G.n < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Wram.incAssn oG bG eG G *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list brIdA brId0 * Assn.list visA vis0 *
      Assn.list vOffA vOff0 * Assn.list vBufA vBuf0 *
      Assn.list teOffA teOff0 * Assn.list teBufA teBuf0 *
      Assn.list outMeta om0
  post := fun (G, M, h, avail, S) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (eG : ℕ) (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ)
      (brIdA : ℕ) (visA : ℕ) (vOffA : ℕ) (vBufA : ℕ) (teOffA : ℕ) (teBufA : ℕ) (outMeta : ℕ)
      (vis1 : List ℕ) (vLists : ℕ → List ℕ) (teLists : ℕ → List ℕ)
      (vTail : List ℕ) (teTail : List ℕ) (om1 : List ℕ),
    let W := S.map (avail.getD · 0)
    ⌜args = [oG, bG, eG, G.n, brOff, brVerts, availA, wBuf, S.length,
        brIdA, visA, vOffA, vBufA, teOffA, teBufA, outMeta] ∧ r = 0 ∧
      vis1.length = G.n ∧ om1.length = 2 ∧
      (∀ t < S.length, (vLists t).Nodup ∧
        (vLists t).toFinset = (M.branch.getD (W.getD t 0) []).toFinset ∧
        IsBranchTree G (M.branch.getD (W.getD t 0) []).toFinset (teLists t)) ∧
      start vLists S.length + vTail.length = G.n ∧
      start teLists S.length + teTail.length = G.n⌝ *
      Wram.incAssn oG bG eG G *
      Assn.list brOff (offsets h fun i => M.branch.getD i []) *
      Assn.list brVerts (targets h fun i => M.branch.getD i []) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list brIdA (brIdArray M W S.length G.n) *
      Assn.list visA vis1 *
      Assn.list vOffA (offsets S.length vLists) *
      Assn.list vBufA (targets S.length vLists ++ vTail) *
      Assn.list teOffA (offsets S.length teLists) *
      Assn.list teBufA (targets S.length teLists ++ teTail) *
      Assn.list outMeta om1

/-- Explicit linear step cost for `gfBranchForest`: `O(G.n + G.m + K + 1)`. -/
def gfBranchForestCost (n m K : ℕ) : ℕ :=
  260 * n + 140 * m + 300 * K + 300

private def bfSumCard (M : MinorModel) (W : List ℕ) (t : ℕ) : ℕ :=
  ((List.range t).map fun i => (M.branch.getD (W.getD i 0) []).toFinset.card).sum

private def bfSumDeg (G : Graph) (M : MinorModel) (W : List ℕ) (t : ℕ) : ℕ :=
  ((List.range t).map fun i =>
    ∑ u ∈ (M.branch.getD (W.getD i 0) []).toFinset, (Wram.incNbrList G u).length).sum

def listOffsets (ls : List (List ℕ)) : List ℕ :=
  (List.range ls.length).map fun i => (ls.take i).flatten.length

private def bfForestInv (G : Graph) (M : MinorModel) (W vOff0 vBuf0 teOff0 teBuf0 : List ℕ) (K t : ℕ)
    (visC vOffArr vBufArr teOffArr teBufArr omC : List ℕ) (vPos tePos : ℕ) : Prop :=
  ∃ vLs teLs : List (List ℕ),
    vOffArr = listOffsets vLs ++ vOff0.drop t ∧
    vBufArr = vLs.flatten ++ vBuf0.drop vLs.flatten.length ∧
    teOffArr = listOffsets teLs ++ teOff0.drop t ∧
    teBufArr = teLs.flatten ++ teBuf0.drop teLs.flatten.length ∧
    vPos = vLs.flatten.length ∧ tePos = teLs.flatten.length ∧
    t ≤ K ∧ visC.length = G.n ∧ vLs.length = t ∧ teLs.length = t ∧ omC.length = 2 ∧
    (∀ i < t, (vLs.getD i []).Nodup ∧ (vLs.getD i []).toFinset = (M.branch.getD (W.getD i 0) []).toFinset ∧
      IsBranchTree G (M.branch.getD (W.getD i 0) []).toFinset (teLs.getD i [])) ∧
    vLs.flatten.length = bfSumCard M W t ∧ teLs.flatten.length ≤ bfSumCard M W t ∧
    (∀ i, t ≤ i → i < K → ∀ v ∈ (M.branch.getD (W.getD i 0) []).toFinset, visC.getD v 0 = 0)

lemma length_listOffsets (ls : List (List ℕ)) : (listOffsets ls).length = ls.length := by
  simp [listOffsets]

lemma listOffsets_append_singleton (ls : List (List ℕ)) (a : List ℕ) :
    listOffsets (ls ++ [a]) = listOffsets ls ++ [ls.flatten.length] := by
  unfold listOffsets
  rw [List.length_append, List.length_singleton, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil, List.take_append_of_le_length (le_refl ls.length),
    List.take_length]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_le : i ≤ ls.length := Nat.le_of_lt (List.mem_range.mp hi)
  rw [List.take_append_of_le_length hi_le]

lemma start_getD_eq_flatten_len (ls : List (List ℕ)) :
    ∀ k ≤ ls.length, start (fun i => ls.getD i []) k = (ls.take k).flatten.length := by
  intro k
  induction k with
  | zero => intro _; simp [start]
  | succ k ih =>
    intro hk
    rw [start_succ, ih (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega),
      List.flatten_append, List.length_append, List.flatten_singleton,
      List.getD_eq_getElem _ _ (by wr_omega)]

lemma targets_getD_eq_flatten (ls : List (List ℕ)) :
    ∀ k ≤ ls.length, targets k (fun i => ls.getD i []) = (ls.take k).flatten := by
  intro k
  induction k with
  | zero => intro _; simp [targets]
  | succ k ih =>
    intro hk
    have h1 : targets (k + 1) (fun i => ls.getD i []) =
        targets k (fun i => ls.getD i []) ++ ls.getD k [] := by
      simp [targets, List.range_succ, List.flatMap_append]
    rw [h1, ih (by wr_omega), List.take_succ_eq_append_getElem (by wr_omega),
      List.flatten_append, List.flatten_singleton, List.getD_eq_getElem _ _ (by wr_omega)]

lemma offsets_getD_eq_listOffsets (ls : List (List ℕ)) :
    offsets ls.length (fun i => ls.getD i []) = listOffsets ls ++ [ls.flatten.length] := by
  unfold offsets listOffsets
  rw [List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro i hi
    exact start_getD_eq_flatten_len ls i (Nat.le_of_lt (List.mem_range.mp hi))
  · congr 1
    rw [start_getD_eq_flatten_len ls ls.length (le_refl _), List.take_length]

private lemma bfSumCard_mono (M : MinorModel) (W : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    bfSumCard M W a ≤ bfSumCard M W b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    unfold bfSumCard at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    wr_omega

private lemma bfSumDeg_mono (G : Graph) (M : MinorModel) (W : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    bfSumDeg G M W a ≤ bfSumDeg G M W b := by
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    unfold bfSumDeg at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append]
    wr_omega

/-- Specification of `gfBuildBrId`. -/
def gfBuildBrIdSpec (w : ℕ) :
    Spec (Graph × MinorModel × ℕ × List ℕ × List ℕ) where
  pre := fun (G, M, h, avail, S) args =>
    ⨆ (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ) (brIdA : ℕ) (brId0 : List ℕ),
    ⌜args = [G.n, brOff, brVerts, availA, wBuf, S.length, brIdA] ∧
      G.IsValid ∧ M.IsModel (completeGraph h) G ∧
      (∀ i < h, (M.branch.getD i []).Nodup) ∧
      (∀ x ∈ S, x < avail.length) ∧
      (∀ bi ∈ avail, bi < h) ∧
      (S.map (avail.getD · 0)).Nodup ∧
      brId0.length = G.n ∧ G.n < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list brOff (offsets h (fun i => M.branch.getD i [])) *
      Assn.list brVerts (targets h (fun i => M.branch.getD i [])) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list brIdA brId0
  post := fun (G, M, h, avail, S) args r =>
    ⨆ (brOff : ℕ) (brVerts : ℕ) (availA : ℕ) (wBuf : ℕ) (brIdA : ℕ),
    ⌜args = [G.n, brOff, brVerts, availA, wBuf, S.length, brIdA] ∧ r = 0⌝ *
      Assn.list brOff (offsets h (fun i => M.branch.getD i [])) *
      Assn.list brVerts (targets h (fun i => M.branch.getD i [])) *
      Assn.list availA avail *
      Assn.list wBuf S *
      Assn.list brIdA (brIdArray M (S.map (avail.getD · 0)) S.length G.n)

/-- Explicit linear step cost for `gfBuildBrId`. -/
def gfBuildBrIdCost (n K : ℕ) : ℕ :=
  60 * n + 65 * K + 60

theorem gfBuildBrId_meets {w : ℕ} {p : Program} {f fillP : ℕ}
    (hp : p.procs[f]? = some (gfBuildBrId fillP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((gfBuildBrIdSpec w).withCost fun x _ =>
      gfBuildBrIdCost x.1.n x.2.2.2.2.length) := by
  sep_enter ⟨G, M, h, avail, S⟩
    with hG hMod hMnd hSlt havail hWnd hbrId0 hn_w hw1
  wr_set W := S.map (avail.getD · 0)
  wr_set B : ℕ → List ℕ := fun i => M.branch.getD i []
  have hWlen : W.length = S.length := List.length_map ..
  have hWlt : ∀ bi ∈ W, bi < h := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨idx, hidx, rfl⟩
    have hlt := hSlt idx hidx
    rw [List.getD_eq_getElem _ _ hlt]; exact havail _ (List.getElem_mem hlt)
  have hWsum : (W.map fun bi => (B bi).length).sum ≤ G.n :=
    sum_branch_len_le_n hMod hMnd hWnd hWlt
  have hlo := length_offsets h B
  have hlt := length_targets h B
  sep_step from (brId0, S.length)
  rw [hbrId0]
  let brIdPref : ℕ → List ℕ := fun t =>
    (List.range t).foldl (fun acc i => setValList (B (W.getD i 0)) i acc) (List.replicate G.n S.length)
  have hbrIdPref_len : ∀ t, (brIdPref t).length = G.n := by
    intro t; induction t with
    | zero => simp [brIdPref]
    | succ t ih =>
      dsimp only [brIdPref] at ih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, length_setValList, ih]
  have hbrId0_eq : brIdPref 0 = List.replicate G.n S.length := rfl
  sep_apply (congrArg (Assn.list brIdA) hbrId0_eq).symm
  sep_for (fun t (tmp : ℕ × ℕ × ℕ × ℕ) =>
    let remV := ((W.drop t).map fun bi => (B bi).length).sum
    ⟨[G.n, brOff, brVerts, availA, wBuf, S.length, brIdA, 0, t, tmp.1, tmp.2.1, tmp.2.2.1, tmp.2.2.2],
     t ≤ S.length,
     35 * remV + 50 * (S.length - t) + 15,
     [Assn.list brOff (offsets h B), Assn.list brVerts (targets h B),
      Assn.list availA avail, Assn.list wBuf S,
      Assn.list brIdA (brIdPref t)]⟩) with ⟨t_bi, t_lo, t_hi, t_pos⟩
  · dsimp only
    have htW : t < W.length := by wr_omega
    have hdrop_eq : W.drop t = W[t]'htW :: W.drop (t + 1) := List.drop_eq_getElem_cons htW
    have hrem_split : ((W.drop t).map fun bi => (B bi).length).sum =
        (B (W[t]'htW)).length + ((W.drop (t + 1)).map fun bi => (B bi).length).sum := by
      rw [hdrop_eq, List.map_cons, List.sum_cons]
    have hSt_lt : S[t]'hhi < avail.length := hSlt _ (List.getElem_mem hhi)
    have hWt_eq : W[t]'htW = avail[S[t]'hhi]'hSt_lt := by
      simp only [W, List.getElem_map]; rw [List.getD_eq_getElem _ _ hSt_lt]
    have hbi_lt : W[t]'htW < h := hWlt _ (List.getElem_mem htW)
    have hsm := start_mono B (show W[t]'htW + 1 ≤ h by wr_omega)
    have hss := start_succ B (W[t]'htW)
    have hO0 : (offsets h B)[W[t]'htW]'(by wr_omega) = start B (W[t]'htW) := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega)]
    have hO1 : (offsets h B)[W[t]'htW + 1]'(by wr_omega) = start B (W[t]'htW) + (B (W[t]'htW)).length := by
      rw [← List.getD_eq_getElem _ 0, offsets_getD B (by wr_omega), start_succ]
    sep_step -- bi
    have hbi_eq : bi = W[t]'htW := by rwa [hWt_eq]
    subst hbi_eq
    sep_step; sep_step -- lo, hi
    have hlo_eq : lo = start B (W[t]'htW) := by rwa [← hO0]
    have hhi_eq : hi = start B (W[t]'htW) + (B (W[t]'htW)).length := by rwa [← hO1]
    subst hlo_eq; subst hhi_eq
    have hsv0 : setValList ((B (W[t]'htW)).take (start B (W[t]'htW) - start B (W[t]'htW))) t (brIdPref t) =
        brIdPref t := by simp [setValList]
    sep_apply (congrArg (Assn.list brIdA) hsv0).symm
    sep_for fun pos =>
      let remNext := ((W.drop (t + 1)).map fun bi => (B bi).length).sum
      ⟨[G.n, brOff, brVerts, availA, wBuf, S.length, brIdA, 0, t,
        W[t]'htW, start B (W[t]'htW), start B (W[t]'htW) + (B (W[t]'htW)).length, pos],
       start B (W[t]'htW) ≤ pos,
       25 * (start B (W[t]'htW) + (B (W[t]'htW)).length - pos) +
         35 * remNext + 50 * (S.length - (t + 1)) + 20,
       [Assn.list brOff (offsets h B), Assn.list brVerts (targets h B),
        Assn.list availA avail, Assn.list wBuf S,
        Assn.list brIdA (setValList ((B (W[t]'htW)).take (pos - start B (W[t]'htW))) t (brIdPref t))]⟩
    · obtain ⟨q, rfl⟩ : ∃ q, pos = start B (W[t]'htW) + q := ⟨pos - start B (W[t]'htW), by wr_omega⟩
      have hq : q < (B (W[t]'htW)).length := by wr_omega
      rw [Nat.add_sub_cancel_left]
      have hTq : (targets h B)[start B (W[t]'htW) + q]'(by wr_omega) = (B (W[t]'htW))[q]'hq := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hbi_lt hq, List.getD_eq_getElem _ _ hq]
      have hvlt : (B (W[t]'htW))[q]'hq < G.n := hMod.2.2.1 _ hbi_lt _ (List.getElem_mem hq)
      have hlen_cur : (setValList ((B (W[t]'htW)).take q) t (brIdPref t)).length = G.n := by
        rw [length_setValList, hbrIdPref_len]
      have hTq_lt : (targets h B)[start B (W[t]'htW) + q]'(by wr_omega) < G.n := hTq ▸ hvlt
      have hstep :
          (setValList ((B (W[t]'htW)).take q) t (brIdPref t)).set
            ((targets h B)[start B (W[t]'htW) + q]'(by wr_omega)) t =
          setValList ((B (W[t]'htW)).take (start B (W[t]'htW) + q + 1 - start B (W[t]'htW))) t (brIdPref t) := by
        rw [hTq, show start B (W[t]'htW) + q + 1 - start B (W[t]'htW) = q + 1 by wr_omega,
          ← setValList_take_succ hq]
      sep_step
    · have hfin : setValList ((B (W[t]'htW)).take (start B (W[t]'htW) + (B (W[t]'htW)).length - start B (W[t]'htW)))
          t (brIdPref t) = brIdPref (t + 1) := by
        rw [Nat.add_sub_cancel_left, List.take_length]
        simp only [brIdPref, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.getD_eq_getElem _ _ htW]
      exact hfin
  · have hbrId_eq : brIdPref S.length = brIdArray M W S.length G.n := by
      dsimp only [brIdPref]; unfold brIdArray; rw [hWlen]
    sep_apply (congrArg (Assn.list brIdA) hbrId_eq)
    sep_run
  · have hWsumZ : (((W.map fun bi => (B bi).length).sum : ℕ) : ℤ) ≤ (G.n : ℤ) := Nat.cast_le.mpr hWsum
    unfold gfBuildBrIdCost
    simp only [List.drop_zero, Nat.sub_zero]
    push_cast at hWsumZ ⊢; wr_linarith

set_option maxHeartbeats 600000 in
theorem gfBranchForest_meets {w : ℕ} {p : Program} {f fillP brIdP bfsP : ℕ}
    (hp : p.procs[f]? = some (gfBranchForest fillP brIdP bfsP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hbrId : Meets w p brIdP ((gfBuildBrIdSpec w).withCost fun x _ =>
      gfBuildBrIdCost x.1.n x.2.2.2.2.length))
    (hbfs : Meets w p bfsP ((gfBranchBfsOneSpec w).withCost fun x _ => gfBranchBfsOneCost x.1 x.2.1)) :
    Meets w p f ((gfBranchForestSpec w).withCost fun x _ =>
      gfBranchForestCost x.1.n x.1.m x.2.2.2.2.length) := by
  sep_enter ⟨G, M, h, avail, S⟩
    with hG hMod hMnd hSlt havail hWnd hbrId0 Hvis0 hvOff0 hvBuf0 hteOff0 hteBuf0 hom0 hn_w hout_fit hw1
  wr_set W := S.map (avail.getD · 0)
  wr_set B : ℕ → List ℕ := fun i => M.branch.getD i []
  have hWlen : W.length = S.length := List.length_map ..
  have hWlt : ∀ bi ∈ W, bi < h := by
    intro bi hbi
    rcases List.mem_map.mp hbi with ⟨idx, hidx, rfl⟩
    have hlt := hSlt idx hidx
    rw [List.getD_eq_getElem _ _ hlt]; exact havail _ (List.getElem_mem hlt)
  have hWdisj_idx : ∀ i < W.length, ∀ j < W.length, i ≠ j →
      Disjoint (B (W.getD i 0)).toFinset (B (W.getD j 0)).toFinset := by
    intro i hi j hj hne
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, Finset.disjoint_left]
    intro v h1 h2
    have hWne : W[i]'hi ≠ W[j]'hj := fun heq => hne ((List.Nodup.getElem_inj_iff hWnd).mp heq)
    exact Set.disjoint_left.mp (hMod.2.2.2.2.1 _ (hWlt _ (List.getElem_mem hi))
      _ (hWlt _ (List.getElem_mem hj)) hWne) (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hWsum : (W.map fun bi => (B bi).length).sum ≤ G.n :=
    sum_branch_len_le_n hMod hMnd hWnd hWlt
  have hlo := length_offsets h B
  have hlt := length_targets h B
  -- `brIdP(...); fill(vis, n, 0); vPos := 0; tePos := 0`
  sep_step from (G, M, h, avail, S)
  sep_step from (vis0, 0)
  rw [Hvis0]
  sep_step -- vPos := 0
  sep_step -- tePos := 0
  -- Total degree and vertex sums across all branches `0 .. S.length - 1`
  have hsumCard_le : bfSumCard M W S.length ≤ G.n := by
    have heq : bfSumCard M W S.length = (W.map fun bi => (B bi).length).sum := by
      have hgo : ∀ m ≤ W.length,
          ((List.range m).map fun i => (B (W.getD i 0)).toFinset.card).sum =
            ((W.take m).map fun bi => (B bi).length).sum := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm =>
          intro hm
          have hm' : m < W.length := by wr_omega
          rw [List.range_succ, List.map_append, List.sum_append, ihm (by wr_omega),
            List.take_succ_eq_append_getElem hm', List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [List.getD_eq_getElem W 0 hm',
            List.toFinset_card_of_nodup (hMnd _ (hWlt _ (List.getElem_mem hm')))]
      have h0 := hgo W.length (le_refl _)
      rw [List.take_length, hWlen] at h0
      exact h0
    wr_omega
  have hsumDeg_le : bfSumDeg G M W S.length ≤ 2 * G.m := by
    have hunion_sub : ((List.range S.length).toFinset.biUnion fun i => (B (W.getD i 0)).toFinset) ⊆
        Finset.range G.n := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, hi, hvi⟩
      have hi' : i < W.length := by have := List.mem_range.mp (List.mem_toFinset.mp hi); wr_omega
      rw [List.getD_eq_getElem W 0 hi'] at hvi
      exact Finset.mem_range.mpr (hMod.2.2.1 _ (hWlt _ (List.getElem_mem hi')) v (List.mem_toFinset.mp hvi))
    have hdisj_bi : Set.PairwiseDisjoint ((List.range S.length).toFinset : Set ℕ)
        fun i => (B (W.getD i 0)).toFinset := by
      intro i hi j hj hne
      have hi' : i < W.length := by have := List.mem_range.mp (List.mem_toFinset.mp hi); wr_omega
      have hj' : j < W.length := by have := List.mem_range.mp (List.mem_toFinset.mp hj); wr_omega
      exact hWdisj_idx i hi' j hj' hne
    have hsum_eq : bfSumDeg G M W S.length =
        ∑ u ∈ (List.range S.length).toFinset.biUnion (fun i => (B (W.getD i 0)).toFinset),
          (Wram.incNbrList G u).length := by
      rw [Finset.sum_biUnion hdisj_bi]
      unfold bfSumDeg
      rw [← List.sum_toFinset _ List.nodup_range]
    rw [hsum_eq]
    calc ∑ u ∈ (List.range S.length).toFinset.biUnion (fun i => (B (W.getD i 0)).toFinset),
            (Wram.incNbrList G u).length
        ≤ ∑ u ∈ Finset.range G.n, (Wram.incNbrList G u).length :=
          Finset.sum_le_sum_of_subset hunion_sub
      _ = start (Wram.incNbrList G) G.n := by
          unfold start; rw [← List.sum_toFinset _ List.nodup_range]; simp [List.toFinset_range]
      _ = G.m + G.m := Wram.start_incNbrList_eq hG
      _ = 2 * G.m := by wr_omega
  have hbrIdF_len : (brIdArray M W S.length G.n).length = G.n :=
    length_brIdArray M W S.length G.n
  have hbrIdF_iff : ∀ t < S.length, ∀ v < G.n,
      (brIdArray M W S.length G.n).getD v 0 = t ↔ v ∈ (B (W.getD t 0)).toFinset :=
    fun t ht v hv => brIdArray_getD_iff hWlen hWdisj_idx ht hv
  generalize hbrIdF_eq : brIdArray M W S.length G.n = brIdF at hbrIdF_len hbrIdF_iff ⊢
  sep_for (fun t (st : List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let visC := st.1; let vOffArr := st.2.1; let vBufArr := st.2.2.1
    let teOffArr := st.2.2.2.1; let teBufArr := st.2.2.2.2.1; let omC := st.2.2.2.2.2.1
    let vPosC := st.2.2.2.2.2.2.1; let tePosC := st.2.2.2.2.2.2.2.1
    let bi0 := st.2.2.2.2.2.2.2.2.1; let r00 := st.2.2.2.2.2.2.2.2.2.1; let x0 := st.2.2.2.2.2.2.2.2.2.2
    ⟨[oG, bG, eG, G.n, brOff, brVerts, availA, wBuf, S.length,
      brIdA, visA, vOffA, vBufA, teOffA, teBufA, outMeta,
      x0, vPosC, tePosC, t, bi0, r00],
     bfForestInv G M W vOff0 vBuf0 teOff0 teBuf0 S.length t visC vOffArr vBufArr teOffArr teBufArr omC vPosC tePosC,
     65 * (bfSumDeg G M W S.length - bfSumDeg G M W t) +
       80 * (bfSumCard M W S.length - bfSumCard M W t) +
       150 * (S.length - t) + 30,
     [Wram.incAssn oG bG eG G,
      Assn.list brOff (offsets h B), Assn.list brVerts (targets h B),
      Assn.list availA avail, Assn.list wBuf S,
      Assn.list brIdA brIdF,
      Assn.list visA visC,
      Assn.list vOffA vOffArr,
      Assn.list vBufA vBufArr,
      Assn.list teOffA teOffArr,
      Assn.list teBufA teBufArr,
      Assn.list outMeta omC]⟩) with ⟨visC, vOffArr, vBufArr, teOffArr, teBufArr, omC, vPosC, tePosC, t_bi2, t_r0, t_x⟩
  · dsimp only
    rcases hinv with ⟨vLs, teLs, hvOffArr_eq, hvBufArr_eq, hteOffArr_eq, hteBufArr_eq,
      hvPos_eq, htePos_eq, _, HvisC_len, hvLs_len, hteLs_len, homC_len, hdone, hsv_eq, hste_le, Hvis_rem⟩
    have htW : t < W.length := by wr_omega
    have hSt_lt : S[t]'hhi < avail.length := hSlt _ (List.getElem_mem hhi)
    have hWt_eq : W[t]'htW = avail[S[t]'hhi]'hSt_lt := by
      simp only [W, List.getElem_map]; rw [List.getD_eq_getElem _ _ hSt_lt]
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
    have hT0 : (targets h B)[start B (W[t]'htW)]'(by wr_omega) = (B (W[t]'htW)).headD 0 := by
      have h1 : (targets h B)[start B (W[t]'htW) + 0]'(by wr_omega) = (B (W[t]'htW)).getD 0 0 := by
        rw [← List.getD_eq_getElem _ 0, targets_getD hbi_lt hBpos]
      exact h1.trans (by cases B (W[t]'htW) <;> rfl)
    wr_set Bt := (B (W[t]'htW)).toFinset
    wr_set r0 := (B (W[t]'htW)).headD 0
    have hr0_mem : r0 ∈ Bt := by
      cases hl : B (W[t]'htW) with
      | nil => exact absurd hl hBne
      | cons a rest => simp [r0, Bt, hl]
    have hBt_sub : Bt ⊆ Finset.range G.n := fun v hv =>
      Finset.mem_range.mpr (hMod.2.2.1 _ hbi_lt v (List.mem_toFinset.mp hv))
    have hBt_conn : G.IsConnectedSet (Bt : Set ℕ) := by
      have hset : (Bt : Set ℕ) = M.branchSet (W[t]'htW) := by ext v; simp [Bt, B, MinorModel.branchSet]
      rw [hset]; exact hMod.2.2.2.1 _ hbi_lt
    have hsumCard_succ : bfSumCard M W (t + 1) = bfSumCard M W t + Bt.card := by
      unfold bfSumCard; rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [List.getD_eq_getElem W 0 htW]
    have hsumCard_mono : bfSumCard M W (t + 1) ≤ bfSumCard M W S.length :=
      bfSumCard_mono M W (by wr_omega)
    have hsumDeg_succ : bfSumDeg G M W (t + 1) = bfSumDeg G M W t + ∑ u ∈ Bt, (Wram.incNbrList G u).length := by
      unfold bfSumDeg; rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [List.getD_eq_getElem W 0 htW]
    have hsumDeg_mono : bfSumDeg G M W (t + 1) ≤ bfSumDeg G M W S.length :=
      bfSumDeg_mono G M W (by wr_omega)
    have hvOff_len : vOffArr.length = S.length + 1 := by
      rw [hvOffArr_eq, List.length_append, length_listOffsets, List.length_drop, hvLs_len, hvOff0]; wr_omega
    have hteOff_len : teOffArr.length = S.length + 1 := by
      rw [hteOffArr_eq, List.length_append, length_listOffsets, List.length_drop, hteLs_len, hteOff0]; wr_omega
    sep_step -- mem[vOff + t] := vPos
    sep_step -- mem[teOff + t] := tePos
    sep_step -- bi
    have hbi_eq : bi = W[t]'htW := by rwa [hWt_eq]
    subst hbi_eq
    sep_step -- r0
    have hr0_eq : r0_1 = r0 := by
      have h1 : (targets h B)[(offsets h B)[W[t]'htW]'(by wr_omega)]'(by rw [hO0]; wr_omega) = r0 := by
        rw [← List.getD_eq_getElem (targets h B) 0, hO0, List.getD_eq_getElem _ _ (by wr_omega)]; exact hT0
      rwa [← h1]
    subst hr0_eq
    have hbrId_t : ∀ v < G.n, brIdF.getD v 0 = t ↔ v ∈ Bt := fun v hv => by
      have h1 := hbrIdF_iff t hhi v hv
      rwa [List.getD_eq_getElem W 0 htW] at h1
    have HvisC_Bt : ∀ v ∈ Bt, visC.getD v 0 = 0 := fun v hv => by
      have h1 := Hvis_rem t (le_refl t) hhi v
      rw [List.getD_eq_getElem W 0 htW] at h1
      exact h1 hv
    have hvBufC_len : vBufArr.length = G.n := by
      rw [hvBufArr_eq, List.length_append, List.length_drop, hvBuf0]; wr_omega
    have hteBufC_len : teBufArr.length = G.n := by
      rw [hteBufArr_eq, List.length_append, List.length_drop, hteBuf0]; wr_omega
    have hv_fit_t : vPosC + Bt.card ≤ vBufArr.length := by wr_omega
    have hte_fit_t : tePosC + Bt.card ≤ teBufArr.length := by wr_omega
    have hv_w_t : vPosC + Bt.card < 2 ^ w := by wr_omega
    have hte_w_t : tePosC + Bt.card < 2 ^ w := by wr_omega
    sep_step from (G, Bt, t, r0, brIdF, visC, vBufArr, teBufArr, vPosC, tePosC, omC)
    have h_vis1_len : vis1.length = G.n := by assumption
    have h_Q_nd : Q.Nodup := by assumption
    have h_Q_fin : Q.toFinset = Bt := by assumption
    have h_Q_len : Q.length = Bt.card := by assumption
    have h_T_tree : IsBranchTree G Bt T := by assumption
    have h_T_len : T.length + 1 = Bt.card := by assumption
    have h_vis1_out : ∀ v < G.n, v ∉ Bt → vis1.getD v 0 = visC.getD v 0 := by assumption
    sep_step -- vPos := mem[outMeta]
    sep_step -- tePos := mem[outMeta + 1]
    · unfold gfBranchBfsOneCost
      rw [hsumDeg_succ] at hsumDeg_mono
      rw [hsumCard_succ] at hsumCard_mono
      rw [hsumDeg_succ, hsumCard_succ]
      push_cast; wr_omega
    · have hvOff_next :
          vOffArr.set t vPosC = listOffsets (vLs ++ [Q]) ++ vOff0.drop (t + 1) := by
        have hdrop : vOff0.drop t = vOff0[t]'(by wr_omega) :: vOff0.drop (t + 1) :=
          List.drop_eq_getElem_cons (by wr_omega)
        rw [hvOffArr_eq, hdrop, List.set_append, length_listOffsets, hvLs_len, hvPos_eq,
          listOffsets_append_singleton]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
          List.singleton_append]
      have hteOff_next :
          teOffArr.set t tePosC = listOffsets (teLs ++ [T]) ++ teOff0.drop (t + 1) := by
        have hdrop : teOff0.drop t = teOff0[t]'(by wr_omega) :: teOff0.drop (t + 1) :=
          List.drop_eq_getElem_cons (by wr_omega)
        rw [hteOffArr_eq, hdrop, List.set_append, length_listOffsets, hteLs_len, htePos_eq,
          listOffsets_append_singleton]
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero, List.append_assoc,
          List.singleton_append]
      have hvBuf_next :
          vBufArr.take vPosC ++ Q ++ vBufArr.drop (vPosC + Q.length) =
            (vLs ++ [Q]).flatten ++ vBuf0.drop (vLs ++ [Q]).flatten.length := by
        rw [hvBufArr_eq, hvPos_eq, List.take_append_of_le_length (le_refl _), List.take_length,
          List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
          Nat.add_sub_cancel_left, List.drop_drop,
          List.flatten_append, List.flatten_singleton, List.length_append, Nat.add_comm]
      have hteBuf_next :
          teBufArr.take tePosC ++ T ++ teBufArr.drop (tePosC + T.length) =
            (teLs ++ [T]).flatten ++ teBuf0.drop (teLs ++ [T]).flatten.length := by
        rw [hteBufArr_eq, htePos_eq, List.take_append_of_le_length (le_refl _), List.take_length,
          List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
          Nat.add_sub_cancel_left, List.drop_drop,
          List.flatten_append, List.flatten_singleton, List.length_append, Nat.add_comm]
      have hdone_next : ∀ i < t + 1, ((vLs ++ [Q]).getD i []).Nodup ∧
          ((vLs ++ [Q]).getD i []).toFinset = (B (W.getD i 0)).toFinset ∧
          IsBranchTree G (B (W.getD i 0)).toFinset ((teLs ++ [T]).getD i []) := by
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · rw [List.getD_eq_getElem (vLs ++ [Q]) [] (by simp [hvLs_len]; wr_omega),
            List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem vLs [] (by wr_omega),
            List.getD_eq_getElem (teLs ++ [T]) [] (by simp [hteLs_len]; wr_omega),
            List.getElem_append_left (by wr_omega), ← List.getD_eq_getElem teLs [] (by wr_omega)]
          exact hdone i hlt
        · subst heq
          rw [List.getD_eq_getElem (vLs ++ [Q]) [] (by simp [hvLs_len]),
            List.getElem_append_right (by wr_omega)]
          simp only [hvLs_len, Nat.sub_self, List.getElem_singleton]
          rw [List.getD_eq_getElem (teLs ++ [T]) [] (by simp [hteLs_len]),
            List.getElem_append_right (by wr_omega)]
          simp only [hteLs_len, Nat.sub_self, List.getElem_singleton, List.getD_eq_getElem W 0 htW]
          exact ⟨h_Q_nd, h_Q_fin, h_T_tree⟩
      have Hvis_rem_next : ∀ i, t + 1 ≤ i → i < S.length → ∀ v ∈ (B (W.getD i 0)).toFinset,
          vis1.getD v 0 = 0 := by
        intro i hi1 hi2 v hv
        have hv_lt : v < G.n := by
          have hiW : i < W.length := by wr_omega
          rw [List.getD_eq_getElem W 0 hiW] at hv
          exact hMod.2.2.1 _ (hWlt _ (List.getElem_mem hiW)) v (List.mem_toFinset.mp hv)
        have hvNB : v ∉ Bt := fun hvB =>
          Finset.disjoint_left.mp (hWdisj_idx t htW i (by wr_omega) (by wr_omega))
            (by rw [List.getD_eq_getElem W 0 htW]; exact hvB) hv
        rw [h_vis1_out v hv_lt hvNB]
        exact Hvis_rem i (by wr_omega) hi2 v hv
      have hv_step_eq : vPos = vPosC + Q.length := by assumption
      refine ⟨vLs ++ [Q], teLs ++ [T], hvOff_next, hvBuf_next, hteOff_next, hteBuf_next,
        by rw [hv_step_eq, List.flatten_append, List.flatten_singleton, List.length_append, hvPos_eq],
        by simp [List.flatten_append, htePos_eq],
        by wr_omega, h_vis1_len, by simp [hvLs_len], by simp [hteLs_len], rfl, hdone_next,
        by rw [List.flatten_append, List.flatten_singleton, List.length_append, hsv_eq, h_Q_len, hsumCard_succ],
        by rw [List.flatten_append, List.flatten_singleton, List.length_append, hsumCard_succ]; wr_omega,
        Hvis_rem_next⟩
  · rcases hinv with ⟨vLs, teLs, hvOffArr_eq, hvBufArr_eq, hteOffArr_eq, hteBufArr_eq,
      hvPos_eq, htePos_eq, _, HvisC_len, hvLs_len, hteLs_len, homC_len, hdone, hsv_eq, hste_le, _⟩
    have hvOff_len : vOffArr.length = S.length + 1 := by
      rw [hvOffArr_eq, List.length_append, length_listOffsets, List.length_drop, hvLs_len, hvOff0]; wr_omega
    have hteOff_len : teOffArr.length = S.length + 1 := by
      rw [hteOffArr_eq, List.length_append, length_listOffsets, List.length_drop, hteLs_len, hteOff0]; wr_omega
    sep_step; sep_step
    obtain ⟨vL, hvL⟩ : ∃ f : ℕ → List ℕ, f = fun i => vLs.getD i [] := ⟨_, rfl⟩
    obtain ⟨teL, hteL⟩ : ∃ f : ℕ → List ℕ, f = fun i => teLs.getD i [] := ⟨_, rfl⟩
    have hvOff_fin :
        vOffArr.set S.length vPosC = offsets S.length vL := by
      have hdrop : vOff0.drop S.length = [vOff0[S.length]'(by wr_omega)] := by
        rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_nil_of_le (by wr_omega)]
      rw [hvOffArr_eq, hdrop, List.set_append, length_listOffsets, hvLs_len, hvPos_eq]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
      rw [hvL, ← hvLs_len, offsets_getD_eq_listOffsets vLs]
    have hteOff_fin :
        teOffArr.set S.length tePosC = offsets S.length teL := by
      have hdrop : teOff0.drop S.length = [teOff0[S.length]'(by wr_omega)] := by
        rw [List.drop_eq_getElem_cons (by wr_omega), List.drop_eq_nil_of_le (by wr_omega)]
      rw [hteOffArr_eq, hdrop, List.set_append, length_listOffsets, hteLs_len, htePos_eq]
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, List.set_cons_zero]
      rw [hteL, ← hteLs_len, offsets_getD_eq_listOffsets teLs]
    have hvBuf_fin : vBufArr = targets S.length vL ++ vBuf0.drop vLs.flatten.length := by
      rw [hvBufArr_eq, hvL, ← hvLs_len, targets_getD_eq_flatten vLs vLs.length (le_refl _), List.take_length]
    have hteBuf_fin : teBufArr = targets S.length teL ++ teBuf0.drop teLs.flatten.length := by
      rw [hteBufArr_eq, hteL, ← hteLs_len, targets_getD_eq_flatten teLs teLs.length (le_refl _), List.take_length]
    have hsv_fin : start vL S.length = vLs.flatten.length := by
      rw [hvL, ← hvLs_len, start_getD_eq_flatten_len vLs vLs.length (le_refl _), List.take_length]
    have hste_fin : start teL S.length = teLs.flatten.length := by
      rw [hteL, ← hteLs_len, start_getD_eq_flatten_len teLs teLs.length (le_refl _), List.take_length]
    have hdone_fin : ∀ t < S.length, (vL t).Nodup ∧
        (vL t).toFinset = (B (W.getD t 0)).toFinset ∧
        IsBranchTree G (B (W.getD t 0)).toFinset (teL t) := by
      rw [hvL, hteL]; exact hdone
    sep_apply (congrArg (Assn.list vOffA) hvOff_fin)
    sep_apply (congrArg (Assn.list teOffA) hteOff_fin)
    sep_apply (congrArg (Assn.list vBufA) hvBuf_fin)
    sep_apply (congrArg (Assn.list teBufA) hteBuf_fin)
    sep_apply (congrArg (Assn.list brIdA) hbrIdF_eq.symm)
    sep_step
  · unfold gfBranchForestCost gfBuildBrIdCost
    have h0d : bfSumDeg G M W 0 = 0 := by simp [bfSumDeg]
    have h0c : bfSumCard M W 0 = 0 := by simp [bfSumCard]
    simp only [h0d, h0c, Nat.cast_zero, sub_zero]
    push_cast; wr_omega
  · exact ⟨[], [], by simp [listOffsets], by simp, by simp [listOffsets], by simp, rfl, rfl,
      Nat.zero_le _, List.length_replicate, rfl, rfl, hom0, fun _ hi => by wr_omega,
      by simp [bfSumCard], by simp [bfSumCard],
      fun i _ hi2 v hv => by
        have hv_lt : v < G.n := by
          have hiW : i < W.length := by wr_omega
          rw [List.getD_eq_getElem W 0 hiW] at hv
          exact hMod.2.2.1 _ (hWlt _ (List.getElem_mem hiW)) v (List.mem_toFinset.mp hv)
        rw [List.getD_eq_getElem _ _ (by simp [hv_lt]), List.getElem_replicate]⟩


end

end MinorDecomp
