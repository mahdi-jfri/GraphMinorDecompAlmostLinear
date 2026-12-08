module

public import MinorDecomp.Folio.RocPrep
public import MinorDecomp.Folio.RocRowPrep
public import MinorDecomp.Folio.RowsOrCliqueApex
public import MinorDecomp.Grid.ApexGridSpec
public import MinorDecomp.Wram.Induced
import MinorDecomp.Wram.FastArithHook

/-!
# Minor-model mapping and deduplication helpers for per-bag apex peeling (`RocBagPrep`)

Supports the `Y`-peeling loop of **the rows-or-clique step of Lemma 14.1** (Section 14):
1. Pure bounds & model-transfer lemmas:
   - `two_le_apexGridOrder`: `2 ≤ apexGridOrder h p` for all `h, p`.
   - `rocMappedModel`: maps a `MinorModel` of `H` in `J` whose branches lie in `U ⊆ V(J)` into a
     branch-deduplicated `MinorModel` of `H` in `inducedSubgraph J U` (`rocMappedModel_isModel`,
     `rocMappedModel_branch_nodup`, `rocMappedModel_total_le`).
2. Small deterministic Word-RAM helpers:
   - `rocBuildNewEid`: inverts `origE` into `newEid[origE[k]] = k`.
   - `rocMapDedupBranch`: maps one branch through `nid` and deduplicates it into `brVerts` using
     a stamp array `seen`.
   - `rocUnpackMapModel`: unpacks `M.encode`, maps and deduplicates every branch into
     `brOff`/`brVerts`, and maps `M.edge` through `newEid` into `clEdges`, producing
     `minorModelAssn brOff brVerts clEdges k (rocMappedModel J U M)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure apex-grid order bound and mapped minor model -/

/-- `apexGridOrder h p` is always at least `2` (in fact at least `7`), so `q = apexGridOrder h p`
satisfies the `2 ≤ q` precondition of the apex-or-folio step of Lemma 14.1 directly. -/
theorem two_le_apexGridOrder (h p : ℕ) : 2 ≤ apexGridOrder h p := by
  unfold apexGridOrder ktw18Margin
  dsimp only
  wr_omega

/-- Edge-selection predicate for `inducedSubgraph J U`. -/
def rocIndEdgePred (U : Finset ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 ∈ U ∧ e.2 ∈ U)

/-- Original edge indices kept by `inducedSubgraph J U`. -/
def rocIndOrigE (J : Graph) (U : Finset ℕ) : List ℕ :=
  Wram.subOrigE J (rocIndEdgePred U)

/-- Map a `MinorModel` `M` in `J` (whose branches lie in `U`) to a branch-deduplicated
`MinorModel` in `inducedSubgraph J U`. -/
def rocMappedModel (J : Graph) (U : Finset ℕ) (M : MinorModel) : MinorModel where
  branch := M.branch.map fun br => rocDedupFirst (br.map (inducedNewId U))
  edge := M.edge.map fun j => (rocIndOrigE J U).idxOf j

private lemma rocDedupFirst_prefix_len_le (l : List ℕ) (j : ℕ) :
    (rocDedupFirst (l.take j)).length ≤ (rocDedupFirst l).length := by
  have h1 : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  conv_rhs => rw [h1, rocDedupFirst, rocDedupFirstAux_append]
  simp only [List.length_append, rocDedupFirst]
  wr_omega

theorem rocMappedModel_branch_nodup (J : Graph) (U : Finset ℕ) (M : MinorModel) (y : ℕ) :
    ((rocMappedModel J U M).branch.getD y []).Nodup := by
  unfold rocMappedModel
  by_cases hy : y < M.branch.length
  · rw [List.getD_eq_getElem _ _ (by simp [hy]), List.getElem_map]
    exact rocDedupFirst_nodup _
  · rw [List.getD_eq_default _ _ (by simp; wr_omega)]
    exact List.nodup_nil

theorem rocMappedModel_branchSet {J : Graph} {U : Finset ℕ} {M : MinorModel}
    {x : ℕ} (hx : x < M.branch.length) :
    (rocMappedModel J U M).branchSet x = inducedNewId U '' M.branchSet x := by
  ext w
  change w ∈ (rocMappedModel J U M).branch.getD x [] ↔ _
  have hget : (rocMappedModel J U M).branch.getD x [] =
      rocDedupFirst ((M.branch.getD x []).map (inducedNewId U)) := by
    unfold rocMappedModel
    rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_map,
      List.getD_eq_getElem _ _ hx]
  rw [hget, mem_rocDedupFirst, List.mem_map]
  rfl

theorem rocMappedModel_isModel {H J : Graph} {U : Finset ℕ} {M : MinorModel}
    (hH : H.IsValid) (hJ : J.IsValid) (hM : M.IsModel H J)
    (hU : ∀ x < H.n, ∀ v ∈ M.branchSet x, v ∈ U) :
    (rocMappedModel J U M).IsModel H (inducedSubgraph J U) := by
  have hbr_len : M.branch.length = H.n := hM.1
  have hed_len : M.edge.length = H.m := hM.2.1
  have hsub : ∀ x < H.n, ∀ v ∈ M.branchSet x, v < J.n := hM.2.2.1
  have hconn : ∀ x < H.n, J.IsConnectedSet (M.branchSet x) := hM.2.2.2.1
  have hdisj : ∀ x < H.n, ∀ y < H.n, x ≠ y → Disjoint (M.branchSet x) (M.branchSet y) :=
    hM.2.2.2.2.1
  have hjoin : ∀ j : Fin H.m, _ := hM.2.2.2.2.2
  refine ⟨by simp [rocMappedModel, hbr_len], by simp [rocMappedModel, hed_len], ?_, ?_, ?_, ?_⟩
  · intro x hx w hw
    rw [rocMappedModel_branchSet (by wr_omega)] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact inducedNewId_lt (hsub x hx v hv) (hU x hx v hv)
  · intro x hx
    rw [rocMappedModel_branchSet (by wr_omega)]
    have hc := hconn x hx
    obtain ⟨⟨v₀, hv₀⟩⟩ := hc.nonempty
    refine { nonempty := ⟨⟨inducedNewId U v₀, v₀, hv₀, rfl⟩⟩, preconnected := ?_ }
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    obtain ⟨w⟩ := hc.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    let emb : (J.adj.induce (M.branchSet x)) →g
        ((inducedSubgraph J U).adj.induce (inducedNewId U '' M.branchSet x)) :=
      ⟨fun z => ⟨inducedNewId U z.1, z.1, z.2, rfl⟩,
       fun {s t} hst => (inducedSubgraph_adj_newId_iff hJ
         (hsub x hx s.1 s.2) (hsub x hx t.1 t.2) (hU x hx s.1 s.2) (hU x hx t.1 t.2)).mpr hst⟩
    exact ⟨w.map emb⟩
  · intro x hx y hy hxy
    rw [rocMappedModel_branchSet (by wr_omega), rocMappedModel_branchSet (by wr_omega), Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have hab : a = b := by
      have h1 := inducedOrigV_getD_newId (G := J) (hsub x hx a ha) (hU x hx a ha)
      have h2 := inducedOrigV_getD_newId (G := J) (hsub y hy b hb) (hU y hy b hb)
      rw [← h1, ← h2, hba]
    exact Set.disjoint_left.mp (hdisj x hx y hy hxy) ha (hab ▸ hb)
  · intro j
    obtain ⟨hm, a, ha, b, hb, hj⟩ := hjoin j
    have hlt := hH _ (List.getElem_mem j.2)
    wr_set eIdx := M.edge.getD j.1 0
    have he_mem_J : J.edges.getD eIdx (0, 0) = J.edges[eIdx]'hm :=
      List.getD_eq_getElem J.edges (0, 0) hm
    have he_pred : rocIndEdgePred U (J.edges.getD eIdx (0, 0)) = true := by
      rw [he_mem_J]
      have haU : a ∈ U := hU _ hlt.1 a ha
      have hbU : b ∈ U := hU _ hlt.2 b hb
      unfold rocIndEdgePred
      rw [decide_eq_true_eq]
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ haU, h2 ▸ hbU⟩
      · exact ⟨h1 ▸ hbU, h2 ▸ haU⟩
    have he_in_origE : eIdx ∈ rocIndOrigE J U :=
      Wram.mem_subOrigE_iff.mpr ⟨hm, he_pred⟩
    wr_set k := (rocIndOrigE J U).idxOf eIdx
    have hk_lt : k < (rocIndOrigE J U).length := List.idxOf_lt_length_of_mem he_in_origE
    have hk_m : k < (inducedSubgraph J U).m := by
      have hm_eq : (inducedSubgraph J U).m = (rocIndOrigE J U).length :=
        Wram.subGraph_m J _ _
      wr_omega
    have hk_orig : (rocIndOrigE J U)[k]'hk_lt = eIdx := List.getElem_idxOf hk_lt
    have hme_get : (rocMappedModel J U M).edge.getD j.1 0 = k := by
      unfold rocMappedModel
      have hj_len : j.1 < M.edge.length := by wr_omega
      rw [List.getD_eq_getElem _ _ (by simp [hj_len]), List.getElem_map,
        ← List.getD_eq_getElem M.edge 0 hj_len]
    have hlt1 : (H.edge j).1 < M.branch.length := by
      change (H.edges[j.1]'j.2).1 < M.branch.length; wr_omega
    have hlt2 : (H.edge j).2 < M.branch.length := by
      change (H.edges[j.1]'j.2).2 < M.branch.length; wr_omega
    refine ⟨hme_get.symm ▸ hk_m, inducedNewId U a,
      by rw [rocMappedModel_branchSet hlt1]; exact ⟨a, ha, rfl⟩,
      inducedNewId U b,
      by rw [rocMappedModel_branchSet hlt2]; exact ⟨b, hb, rfl⟩, ?_⟩
    have he_eq : (inducedSubgraph J U).edge ⟨(rocMappedModel J U M).edge.getD j.1 0, hme_get.symm ▸ hk_m⟩ =
        (inducedNewId U (J.edges[eIdx]'hm).1, inducedNewId U (J.edges[eIdx]'hm).2) := by
      have hsub_e : (inducedSubgraph J U).edges[k]'hk_m =
          (inducedNewId U (J.edges[eIdx]'hm).1, inducedNewId U (J.edges[eIdx]'hm).2) := by
        simp only [inducedSubgraph, Wram.subGraph, Wram.subEdges, List.getElem_map]
        have hidx : ∀ h, (Wram.subOrigE J (fun e => decide (e.1 ∈ U ∧ e.2 ∈ U)))[k]'h = eIdx :=
          fun _ => hk_orig
        rw [hidx, he_mem_J]
        rfl
      have hfin : (⟨(rocMappedModel J U M).edge.getD j.1 0, hme_get.symm ▸ hk_m⟩ : Fin (inducedSubgraph J U).m) =
          ⟨k, hk_m⟩ := Fin.ext hme_get
      change (inducedSubgraph J U).edge _ = _
      rw [hfin]
      exact hsub_e
    rw [he_eq]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg (inducedNewId U) h1, congrArg (inducedNewId U) h2⟩
    · exact Or.inr ⟨congrArg (inducedNewId U) h1, congrArg (inducedNewId U) h2⟩

/-- Total vertex count across all deduplicated mapped branches is at most `(inducedSubgraph J U).n`. -/
theorem rocMappedModel_targets_length_le {H J : Graph} {U : Finset ℕ} {M : MinorModel}
    (hH : H.IsValid) (hJ : J.IsValid) (hM : M.IsModel H J)
    (hU : ∀ x < H.n, ∀ v ∈ M.branchSet x, v ∈ U) :
    (targets H.n fun i => (rocMappedModel J U M).branch.getD i []).length ≤ (inducedSubgraph J U).n := by
  classical
  have hM' := rocMappedModel_isModel hH hJ hM hU
  let f := fun i => (rocMappedModel J U M).branch.getD i []
  have hnd : (targets H.n f).Nodup := by
    have haux : ∀ k ≤ H.n, (targets k f).Nodup ∧
        ∀ v ∈ targets k f, ∃ i < k, v ∈ f i := by
      intro k hk
      induction k with
      | zero => simp [targets]
      | succ k ih =>
        obtain ⟨hnd_k, hmem_k⟩ := ih (by wr_omega)
        rw [targets_succ, List.nodup_append]
        refine ⟨⟨hnd_k, rocMappedModel_branch_nodup J U M k, ?_⟩, ?_⟩
        · intro x hx y hy hEq
          subst hEq
          obtain ⟨i, hi, hxi⟩ := hmem_k x hx
          exact Set.disjoint_left.mp (hM'.2.2.2.2.1 i (by wr_omega) k (by wr_omega) (by wr_omega)) hxi hy
        · intro v hv
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨i, hi, hvi⟩ := hmem_k v hv
            exact ⟨i, by wr_omega, hvi⟩
          · exact ⟨k, Nat.lt_succ_self k, hv⟩
    exact (haux H.n le_rfl).1
  have hsub : (targets H.n f).toFinset ⊆ Finset.range (inducedSubgraph J U).n := by
    intro v hv
    rw [List.mem_toFinset] at hv
    have hmem : ∀ k ≤ H.n, v ∈ targets k f → ∃ i < k, v ∈ f i := by
      intro k hk
      induction k with
      | zero => simp [targets]
      | succ k ih =>
        rw [targets_succ, List.mem_append]
        rintro (h | h)
        · obtain ⟨i, hi, hvi⟩ := ih (by wr_omega) h; exact ⟨i, by wr_omega, hvi⟩
        · exact ⟨k, Nat.lt_succ_self k, h⟩
    obtain ⟨i, hi, hvi⟩ := hmem H.n le_rfl hv
    exact Finset.mem_range.mpr (hM'.2.2.1 i hi v hvi)
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at hcard
  exact hcard

/-! ## Section 2: Edge inverse map (`rocBuildNewEid`) -/

/-- Invert `origE[0..mOff-1]` into `dst[origE[k]] := k`. -/
wram_def rocBuildNewEid (oePtr, mOff, dst) {
  for k in 0 .. mOff {
    e := mem[oePtr + k]
    mem[dst + e] := k
  }
  return 0
}

/-- Specification of `rocBuildNewEid`. -/
def rocBuildNewEidSpec (w : ℕ) : Spec (List ℕ × ℕ) where
  pre := fun (origE, m) args => ⨆ (oePtr : ℕ) (dst : ℕ),
    ⌜args = [oePtr, origE.length, dst] ∧
      origE.Nodup ∧ (∀ e ∈ origE, e < m) ∧
      oePtr + origE.length < 2 ^ w ∧
      dst + m < 2 ^ w ∧
      1 < 2 ^ w⌝ *
    Assn.list oePtr origE *
    Assn.list dst (List.replicate m 0)
  post := fun (origE, m) args r => ⨆ (oePtr : ℕ) (dst : ℕ) (newEid : List ℕ),
    ⌜args = [oePtr, origE.length, dst] ∧ r = 0 ∧
      newEid.length = m ∧
      (∀ e ∈ origE, newEid.getD e 0 = origE.idxOf e)⌝ *
    Assn.list oePtr origE *
    Assn.list dst newEid

theorem rocBuildNewEid_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocBuildNewEid) :
    Meets w p f ((rocBuildNewEidSpec w).withCost fun x _ => 30 * x.1.length + 20) := by
  sep_enter ⟨origE, m⟩ with hnd hlt hoeW hdstW hw1
  sep_for (fun k (st : List ℕ × ℕ) =>
    ⟨[oePtr, origE.length, dst, k, st.2],
     k ≤ origE.length ∧ st.1.length = m ∧
       (∀ j < k, ∀ (hj : j < origE.length), st.1.getD (origE[j]'hj) 0 = j),
     20 * (origE.length - k) + 6,
     [Assn.list oePtr origE, Assn.list dst st.1]⟩) with ⟨tbl, ev⟩
  · have he_lt : origE[k]'hhi < m := hlt _ (List.getElem_mem hhi)
    sep_step -- e := mem[oePtr + k]
    sep_step -- mem[dst + e] := k
    intro j hj hj_len
    by_cases hjk : j = k
    · subst hjk
      rw [List.getD_eq_getElem _ _ (by simp [hinv_1, he_lt]), List.getElem_set_self]
    · have hne : origE[j]'hj_len ≠ origE[k]'hhi := fun hEq =>
        hjk ((List.Nodup.getElem_inj_iff hnd).mp hEq)
      have hj_lt_m : origE[j]'hj_len < m := hlt _ (List.getElem_mem hj_len)
      rw [List.getD_eq_getElem _ _ (by simp [hinv_1, hj_lt_m]), List.getElem_set_ne hne.symm,
        ← List.getD_eq_getElem tbl 0 (by wr_omega)]
      exact hinv_2 j (by wr_omega) hj_len
  · sep_step -- return 0
    intro e he
    have hidx_lt : origE.idxOf e < origE.length := List.idxOf_lt_length_of_mem he
    have hget := hinv_2 (origE.idxOf e) hidx_lt hidx_lt
    rwa [List.getElem_idxOf hidx_lt] at hget

/-! ## Section 3: Mapped branch deduplication (`rocMapDedupBranch`) -/

/-- Map one branch list at `src[0..blen-1]` through `nidPtr` and deduplicate it into `dst + pos`
using stamp `stamp` in `seenPtr`, returning the updated write cursor `pos`. -/
wram_def rocMapDedupBranch (src, blen, nidPtr, stamp, seenPtr, dst, pos) {
  for j in 0 .. blen {
    v := mem[src + j]
    u := mem[nidPtr + v]
    s := mem[seenPtr + u]
    if s == stamp {
      skip
    } else {
      mem[seenPtr + u] := stamp
      mem[dst + pos] := u
      pos := pos + 1
    }
  }
  return pos
}

/-- Named input for `rocMapDedupBranchSpec`. -/
structure RocMapDedupInput where
  br : List ℕ
  nid : List ℕ
  stamp : ℕ
  seen0 : List ℕ
  ys : List ℕ
  pos0 : ℕ

/-- Specification of `rocMapDedupBranch`. -/
def rocMapDedupBranchSpec (w : ℕ) : Spec RocMapDedupInput where
  pre := fun inp args => ⨆ (src : ℕ) (nidPtr : ℕ) (seenPtr : ℕ) (dst : ℕ),
    let mapped := inp.br.map fun v => inp.nid.getD v 0
    ⌜args = [src, inp.br.length, nidPtr, inp.stamp, seenPtr, dst, inp.pos0] ∧
      (∀ v ∈ inp.br, v < inp.nid.length) ∧
      (∀ u ∈ mapped, u < inp.seen0.length) ∧
      (∀ u < inp.seen0.length, inp.seen0.getD u 0 ≠ inp.stamp) ∧
      (rocDedupFirst mapped).length ≤ inp.ys.length ∧
      src + inp.br.length < 2 ^ w ∧
      nidPtr + inp.nid.length < 2 ^ w ∧
      seenPtr + inp.seen0.length < 2 ^ w ∧
      dst + inp.pos0 + inp.ys.length < 2 ^ w ∧
      inp.stamp < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list src inp.br *
    Assn.list nidPtr inp.nid *
    Assn.list seenPtr inp.seen0 *
    Assn.list (dst + inp.pos0) inp.ys
  post := fun inp args r => ⨆ (src : ℕ) (nidPtr : ℕ) (seenPtr : ℕ) (dst : ℕ),
    let mapped := inp.br.map fun v => inp.nid.getD v 0
    let ded := rocDedupFirst mapped
    ⌜args = [src, inp.br.length, nidPtr, inp.stamp, seenPtr, dst, inp.pos0] ∧
      r = inp.pos0 + ded.length⌝ *
    Assn.list src inp.br *
    Assn.list nidPtr inp.nid *
    Assn.list seenPtr (stampSeen inp.stamp inp.seen0 mapped) *
    Assn.list (dst + inp.pos0) (ded ++ inp.ys.drop ded.length)

private lemma stampSeen_step (t : ℕ) (seen0 : List ℕ) (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    stampSeen t seen0 (l.take (j + 1)) = (stampSeen t seen0 (l.take j)).set (l[j]'hj) t := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, stampSeen_append]
  simp [stampSeen]

private lemma stampSeen_set_self_of_mem (t : ℕ) (seen0 : List ℕ) (l : List ℕ) {u : ℕ}
    (hu : u < seen0.length) (hmem : u ∈ l) :
    (stampSeen t seen0 l).set u t = stampSeen t seen0 l := by
  apply List.ext_getElem (by simp [length_stampSeen])
  intro k hk1 hk2
  by_cases hku : k = u
  · subst hku
    rw [List.getElem_set_self, stampSeen_getElem t seen0 l k hu]
    simp [hmem]
  · rw [List.getElem_set_ne (Ne.symm hku)]

private lemma rocDedupFirst_take_succ_mem {l : List ℕ} {j : ℕ} (hj : j < l.length)
    (hmem : l[j]'hj ∈ l.take j) :
    rocDedupFirst (l.take (j + 1)) = rocDedupFirst (l.take j) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    rocDedupFirst, rocDedupFirstAux_append, rocDedupFirst]
  simp [rocDedupFirstAux, hmem]

private lemma rocDedupFirst_take_succ_notMem {l : List ℕ} {j : ℕ} (hj : j < l.length)
    (hnot : l[j]'hj ∉ l.take j) :
    rocDedupFirst (l.take (j + 1)) = rocDedupFirst (l.take j) ++ [l[j]'hj] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    rocDedupFirst, rocDedupFirstAux_append, rocDedupFirst]
  simp [rocDedupFirstAux, hnot]

theorem rocMapDedupBranch_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocMapDedupBranch) :
    Meets w p f ((rocMapDedupBranchSpec w).withCost fun inp _ => 75 * inp.br.length + 30) := by
  sep_enter ⟨br, nid, stamp, seen0, ys, pos0⟩
    with hbr_lt hmap_lt hseen0 hys_le hsrcW hnidW hseenW hdstW hstW hw1
  wr_set mapped := br.map fun v => nid.getD v 0
  have hmap_len : mapped.length = br.length := List.length_map ..
  sep_for (fun j (st : ℕ × ℕ × ℕ) =>
    let pref := rocDedupFirst (mapped.take j)
    ⟨[src, br.length, nidPtr, stamp, seenPtr, dst, pos0 + pref.length, j, st.1, st.2.1, st.2.2],
     j ≤ br.length,
     65 * (br.length - j) + 10,
     [Assn.list src br,
      Assn.list nidPtr nid,
      Assn.list seenPtr (stampSeen stamp seen0 (mapped.take j)),
      Assn.list (dst + pos0) (pref ++ ys.drop pref.length)]⟩) with ⟨vv, uv, sv⟩
  · wr_set pref := rocDedupFirst (mapped.take j)
    have hj_m : j < mapped.length := by wr_omega
    have hv_lt : br[j]'hhi < nid.length := hbr_lt _ (List.getElem_mem hhi)
    have hu_eq : nid[br[j]'hhi]'hv_lt = mapped[j]'hj_m := by
      dsimp only [mapped]; rw [List.getElem_map, List.getD_eq_getElem _ _ hv_lt]
    have hu_lt : mapped[j]'hj_m < seen0.length := hmap_lt _ (List.getElem_mem hj_m)
    have hseen_len : (stampSeen stamp seen0 (mapped.take j)).length = seen0.length :=
      length_stampSeen ..
    have hpref_le_ys : pref.length ≤ ys.length :=
      (rocDedupFirst_prefix_len_le mapped j).trans hys_le
    sep_step -- v := mem[src + j]
    sep_step -- u := mem[nidPtr + v]
    rw [hu_eq] at hu
    rw [hu] at *
    sep_step -- s := mem[seenPtr + u]
    have hs_val : (stampSeen stamp seen0 (mapped.take j))[mapped[j]'hj_m]'(by wr_omega) =
        if mapped[j]'hj_m ∈ mapped.take j then stamp else seen0[mapped[j]'hj_m]'hu_lt :=
      stampSeen_getElem stamp seen0 (mapped.take j) (mapped[j]'hj_m) hu_lt
    sep_step -- if s == stamp
    · -- Already seen (`s == stamp`)
      have hmem : mapped[j]'hj_m ∈ mapped.take j := by
        by_contra hnot
        have hs0 : seen0[mapped[j]'hj_m]'hu_lt ≠ stamp := by
          have := hseen0 (mapped[j]'hj_m) hu_lt
          rwa [List.getD_eq_getElem _ _ hu_lt] at this
        have : s = seen0[mapped[j]'hj_m]'hu_lt := by rw [hs, hs_val]; simp [hnot]
        wr_omega
      have hded_eq : rocDedupFirst (mapped.take (j + 1)) = pref :=
        rocDedupFirst_take_succ_mem hj_m hmem
      have hst_eq : stampSeen stamp seen0 (mapped.take (j + 1)) =
          stampSeen stamp seen0 (mapped.take j) := by
        rw [stampSeen_step stamp seen0 mapped j hj_m]
        exact stampSeen_set_self_of_mem stamp seen0 (mapped.take j) hu_lt hmem
      sep_apply (congrArg (Assn.list seenPtr) hst_eq.symm)
      sep_apply (congrArg (fun l => Assn.list (dst + pos0) (l ++ ys.drop l.length)) hded_eq.symm)
      sep_step -- skip
    · -- First occurrence (`s ≠ stamp`)
      have hnot : mapped[j]'hj_m ∉ mapped.take j := by
        intro hmem
        have : s = stamp := by rw [hs, hs_val]; simp [hmem]
        wr_omega
      have hded_eq : rocDedupFirst (mapped.take (j + 1)) = pref ++ [mapped[j]'hj_m] :=
        rocDedupFirst_take_succ_notMem hj_m hnot
      have hpref_lt_ys : pref.length < ys.length := by
        have hle := rocDedupFirst_prefix_len_le mapped (j + 1)
        rw [hded_eq, List.length_append, List.length_singleton] at hle
        wr_omega
      have hst_eq : (stampSeen stamp seen0 (mapped.take j)).set (mapped[j]'hj_m) stamp =
          stampSeen stamp seen0 (mapped.take (j + 1)) :=
        (stampSeen_step stamp seen0 mapped j hj_m).symm
      have hdst_idx : (pos0 + pref.length) - pos0 = pref.length := by wr_omega
      have hbuf_len : (pref ++ ys.drop pref.length).length = ys.length := by
        simp; wr_omega
      have hset_buf : (pref ++ ys.drop pref.length).set pref.length (mapped[j]'hj_m) =
          (pref ++ [mapped[j]'hj_m]) ++ ys.drop (pref.length + 1) := by
        rw [List.set_append_right _ _ le_rfl, Nat.sub_self]
        cases hdrop : ys.drop pref.length with
        | nil =>
          have := congrArg List.length hdrop
          simp at this; wr_omega
        | cons y rest =>
          simp only [List.set_cons_zero, List.append_assoc, List.cons_append, List.nil_append]
          have hdrop1 : ys.drop (pref.length + 1) = rest := by
            rw [List.drop_eq_getElem_cons hpref_lt_ys] at hdrop
            exact (List.cons.inj hdrop).2
          rw [hdrop1]
      sep_step -- mem[seenPtr + u] := stamp
      sep_step -- mem[dst + pos] := u
      have hset' : (pref ++ ys.drop pref.length).set pref.length (mapped[j]'hj_m) =
          rocDedupFirst (mapped.take (j + 1)) ++ ys.drop (rocDedupFirst (mapped.take (j + 1))).length := by
        rw [hded_eq, List.length_append, List.length_singleton]; exact hset_buf
      sep_apply (congrArg (Assn.list seenPtr) hst_eq)
      sep_apply (congrArg (Assn.list (dst + pos0)) hset')
      sep_step -- pos := pos + 1
      all_goals (try rw [hded_eq]; simp only [List.length_append, List.length_singleton]; wr_omega)
  · rw [List.take_of_length_le (by wr_omega)]
    sep_step -- return pos

/-! ## Section 4: Full minor-model unpack & mapping (`rocUnpackMapModel`) -/

/-- Unpack `M.encode` at `mPtr`, map and deduplicate all `k` branches into `brOff`/`brVerts`,
and map `M.edge` through `newEidPtr` into `clEdges`. -/
wram_def rocUnpackMapModel (mapDedupP mapCopyP : ℕ)
    (mPtr, nidPtr, newEidPtr, seenPtr, brOff, brVerts, clEdges) {
  k := mem[mPtr]
  cur := mPtr + 1
  pos := 0
  mem[brOff] := 0
  for i in 0 .. k {
    blen := mem[cur]
    pos := mapDedupP(cur + 1, blen, nidPtr, i + 1, seenPtr, brVerts, pos)
    mem[brOff + i + 1] := pos
    cur := cur + 1 + blen
  }
  eLen := mem[cur]
  ign := mapCopyP(cur + 1, clEdges, eLen, newEidPtr)
  return 0
}

/-- Named input for `rocUnpackMapModelSpec`. -/
structure RocUnpackMapModelInput where
  J : Graph
  U : Finset ℕ
  M : MinorModel
  nid : List ℕ
  newEid : List ℕ
  mPtr : ℕ
  nidPtr : ℕ
  newEidPtr : ℕ
  seenPtr : ℕ
  brOff : ℕ
  brVerts : ℕ
  clEdges : ℕ

private def encListsPrefix (ls : List (List ℕ)) (i : ℕ) : List ℕ :=
  ((ls.take i).map encList).flatten

private def encListsSuffix (ls : List (List ℕ)) (i : ℕ) : List ℕ :=
  ((ls.drop i).map encList).flatten

private lemma encLists_eq_prefix_append_suffix (ls : List (List ℕ)) (i : ℕ) :
    encLists ls = ls.length :: (encListsPrefix ls i ++ encListsSuffix ls i) := by
  unfold encLists encListsPrefix encListsSuffix
  rw [List.flatMap_def, ← List.flatten_append, ← List.map_append, List.take_append_drop]

private lemma encListsPrefix_zero (ls : List (List ℕ)) : encListsPrefix ls 0 = [] := by
  simp [encListsPrefix]

private lemma encListsSuffix_end (ls : List (List ℕ)) : encListsSuffix ls ls.length = [] := by
  simp [encListsSuffix]

private lemma encLists_step (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    encListsPrefix ls (i + 1) = encListsPrefix ls i ++ ((ls[i]'hi).length :: ls[i]'hi) ∧
    encListsSuffix ls i = ((ls[i]'hi).length :: ls[i]'hi) ++ encListsSuffix ls (i + 1) := by
  constructor
  · unfold encListsPrefix
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
      List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    rfl
  · unfold encListsSuffix
    rw [List.drop_eq_getElem_cons hi, List.map_cons, List.flatten_cons]
    rfl

private lemma encListsPrefix_length_le (ls : List (List ℕ)) (i : ℕ) :
    (encListsPrefix ls i).length + (encListsSuffix ls i).length + 1 = (encLists ls).length := by
  have h := congrArg List.length (encLists_eq_prefix_append_suffix ls i)
  simp only [List.length_cons, List.length_append] at h
  wr_omega

private def stampSeenBranches (J : Graph) (U : Finset ℕ) (M : MinorModel) (nOff : ℕ) :
    ℕ → List ℕ
  | 0 => List.replicate nOff 0
  | i + 1 =>
    let br := M.branch.getD i []
    stampSeen (i + 1) (stampSeenBranches J U M nOff i) (br.map (inducedNewId U))

private lemma stampSeenBranches_length (J : Graph) (U : Finset ℕ) (M : MinorModel) (nOff i : ℕ) :
    (stampSeenBranches J U M nOff i).length = nOff := by
  induction i with
  | zero => simp [stampSeenBranches]
  | succ i ih =>
    simp only [stampSeenBranches, length_stampSeen]
    exact ih

private lemma stampSeenBranches_le (J : Graph) (U : Finset ℕ) (M : MinorModel) (nOff i u : ℕ)
    (hu : u < nOff) :
    (stampSeenBranches J U M nOff i).getD u 0 ≤ i := by
  induction i with
  | zero =>
    simp only [stampSeenBranches]
    rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_replicate]
  | succ i ih =>
    simp only [stampSeenBranches]
    have hlen : (stampSeenBranches J U M nOff i).length = nOff := stampSeenBranches_length ..
    rw [List.getD_eq_getElem _ _ (by rw [length_stampSeen, hlen]; exact hu)]
    have hget := stampSeen_getElem (i + 1) (stampSeenBranches J U M nOff i)
      ((M.branch.getD i []).map (inducedNewId U)) u (by wr_omega)
    rw [hget]
    split_ifs
    · wr_omega
    · rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; wr_omega

/-- Specification of `rocUnpackMapModel`. -/
def rocUnpackMapModelSpec (w : ℕ) : Spec RocUnpackMapModelInput where
  pre := fun inp args =>
    let G' := inducedSubgraph inp.J inp.U
    let M' := rocMappedModel inp.J inp.U inp.M
    let k := inp.M.branch.length
    let eLen := inp.M.edge.length
    let totLen := (targets k fun i => M'.branch.getD i []).length
    let cost := 90 * inp.M.encode.length + 100 * k + 120
    ⌜args = [inp.mPtr, inp.nidPtr, inp.newEidPtr, inp.seenPtr, inp.brOff, inp.brVerts, inp.clEdges] ∧
      inp.nid.length = inp.J.n ∧
      (∀ v < inp.J.n, v ∈ inp.U → inp.nid.getD v 0 = inducedNewId inp.U v) ∧
      inp.newEid.length = inp.J.m ∧
      (∀ e ∈ rocIndOrigE inp.J inp.U, inp.newEid.getD e 0 = (rocIndOrigE inp.J inp.U).idxOf e) ∧
      (∀ br ∈ inp.M.branch, ∀ v ∈ br, v < inp.J.n ∧ v ∈ inp.U) ∧
      (∀ e ∈ inp.M.edge, e ∈ rocIndOrigE inp.J inp.U) ∧
      totLen ≤ G'.n + 1 ∧
      inp.mPtr + inp.M.encode.length < 2 ^ w ∧
      inp.nidPtr + inp.J.n < 2 ^ w ∧
      inp.newEidPtr + inp.J.m < 2 ^ w ∧
      inp.seenPtr + G'.n < 2 ^ w ∧
      inp.brOff + (k + 1) < 2 ^ w ∧
      inp.brVerts + (G'.n + 1) < 2 ^ w ∧
      inp.clEdges + eLen < 2 ^ w ∧
      k + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list inp.mPtr inp.M.encode *
    Assn.list inp.nidPtr inp.nid *
    Assn.list inp.newEidPtr inp.newEid *
    Assn.list inp.seenPtr (List.replicate G'.n 0) *
    Assn.free inp.brOff (k + 1) *
    Assn.free inp.brVerts (G'.n + 1) *
    Assn.free inp.clEdges eLen *
    $ (cost : ℤ)
  post := fun inp args r =>
    let G' := inducedSubgraph inp.J inp.U
    let M' := rocMappedModel inp.J inp.U inp.M
    let k := inp.M.branch.length
    let totLen := (targets k fun i => M'.branch.getD i []).length
    ⌜args = [inp.mPtr, inp.nidPtr, inp.newEidPtr, inp.seenPtr, inp.brOff, inp.brVerts, inp.clEdges] ∧
      r = 0⌝ *
    Assn.list inp.mPtr inp.M.encode *
    Assn.list inp.nidPtr inp.nid *
    Assn.list inp.newEidPtr inp.newEid *
    Assn.block inp.seenPtr G'.n *
    minorModelAssn inp.brOff inp.brVerts inp.clEdges k M' *
    Assn.free (inp.brVerts + totLen) (G'.n + 1 - totLen)

theorem rocUnpackMapModel_meets {w : ℕ} {p : Program} {f mapDedupP mapCopyP : ℕ}
    (hproc : p.procs[f]? = some (rocUnpackMapModel mapDedupP mapCopyP))
    (hdedup : Meets w p mapDedupP ((rocMapDedupBranchSpec w).withCost fun inp _ => 75 * inp.br.length + 30))
    (hmap : Meets w p mapCopyP ((rocMapCopySpec w).withCost fun x _ => 30 * x.1.length + 15)) :
    Meets w p f (rocUnpackMapModelSpec w) := by
  sep_enter ⟨J, U, M, nid, newEid, mPtr, nidPtr, newEidPtr, seenPtr, brOff, brVerts, clEdges⟩
    with hnid_len hnid_get hne_len hne_get hbr_in hed_in htot_le hmW hnidW hneW hseenW hboW hbvW hceW hkW hw1
  wr_set G' := inducedSubgraph J U
  wr_set M' := rocMappedModel J U M
  wr_set k := M.branch.length
  wr_set eLen := M.edge.length
  wr_set f' := fun i => M'.branch.getD i []
  have hM_enc : M.encode = encLists M.branch ++ (eLen :: M.edge) := rfl
  have hM_enc_len : M.encode.length = (encLists M.branch).length + (1 + eLen) := by
    simp [hM_enc, eLen, List.length_append, List.length_cons]; wr_omega
  have hM_split : Assn.list mPtr M.encode =
      (mPtr ↦ k) *
      Assn.list (mPtr + 1) (encListsSuffix M.branch 0) *
      Assn.list (mPtr + (encLists M.branch).length) (eLen :: M.edge) := by
    rw [hM_enc, Assn.list_append]
    have h1 := encLists_eq_prefix_append_suffix M.branch 0
    rw [encListsPrefix_zero, List.nil_append] at h1
    conv_lhs => rw [h1, Assn.list_cons]
    rfl
  sep_apply hM_split
  sep_apply (show Assn.free brOff (k + 1) = Assn.list brOff (List.replicate (k + 1) 0) from rfl)
  sep_apply (show Assn.free brVerts (G'.n + 1) = Assn.list brVerts (List.replicate (G'.n + 1) 0) from rfl)
  sep_apply (show Assn.free clEdges eLen = Assn.list clEdges (List.replicate eLen 0) from rfl)
  sep_step -- k := mem[mPtr]
  sep_step -- cur := mPtr + 1
  sep_step -- pos := 0
  sep_step -- mem[brOff] := 0
  have hbo0 : (List.replicate (k + 1) 0).set 0 0 =
      offsets 0 f' ++ List.replicate k 0 := by
    simp [offsets, start, List.replicate_succ]
  sep_apply (congrArg (Assn.list brOff) hbo0)
  have hbv0 : Assn.list brVerts (List.replicate (G'.n + 1) 0) =
      Assn.list brVerts (targets 0 f' ++ List.replicate (G'.n + 1 - (targets 0 f').length) 0) := by
    simp [targets]
  sep_apply hbv0
  sep_apply (show Assn.list (mPtr + 1) (encListsSuffix M.branch 0) =
      Assn.list (mPtr + 1) (encListsPrefix M.branch 0) *
      Assn.list (mPtr + 1 + (encListsPrefix M.branch 0).length) (encListsSuffix M.branch 0) by
    simp [encListsPrefix_zero])
  sep_for (fun i (st : ℕ) =>
    let prefLen := (encListsPrefix M.branch i).length
    let pos := (targets i f').length
    ⟨[mPtr, nidPtr, newEidPtr, seenPtr, brOff, brVerts, clEdges, k,
      mPtr + 1 + prefLen, pos, i, st, 0, 0],
     i ≤ k,
     (85 * (encListsSuffix M.branch i).length + 80 * (k - i) + 30 * eLen + 70 : ℤ),
     [(mPtr ↦ k),
      Assn.list (mPtr + (encLists M.branch).length) (eLen :: M.edge),
      Assn.list newEidPtr newEid,
      Assn.list clEdges (List.replicate eLen 0),
      Assn.list nidPtr nid,
      Assn.list (mPtr + 1) (encListsPrefix M.branch i),
      Assn.list (mPtr + 1 + prefLen) (encListsSuffix M.branch i),
      Assn.list seenPtr (stampSeenBranches J U M G'.n i),
      Assn.list brOff (offsets i f' ++ List.replicate (k - i) 0),
      Assn.list brVerts (targets i f' ++ List.replicate (G'.n + 1 - pos) 0)]⟩) with blenv
  · wr_set prefLen := (encListsPrefix M.branch i).length
    wr_set pos := (targets i f').length
    wr_set br := M.branch[i]'hhi
    have hstep_enc := encLists_step M.branch hhi
    have hbr_get : M.branch.getD i [] = br := List.getD_eq_getElem _ _ hhi
    have hbr_map : br.map (fun v => nid.getD v 0) = br.map (inducedNewId U) := by
      apply List.map_congr_left
      intro v hv
      obtain ⟨hv_lt, hv_U⟩ := hbr_in br (List.getElem_mem hhi) v hv
      exact hnid_get v hv_lt hv_U
    have hf'_i : f' i = rocDedupFirst (br.map (inducedNewId U)) := by
      dsimp only [f', M', rocMappedModel]
      rw [List.getD_eq_getElem _ _ (by simp; exact hhi), List.getElem_map]
    have hpos_step : pos + (f' i).length ≤ (targets k f').length := by
      have h1 : (targets (i + 1) f').length = pos + (f' i).length := by
        rw [targets_succ, List.length_append]
      rw [← h1]
      have hmono : ∀ a b, a ≤ b → (targets a f').length ≤ (targets b f').length := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => rw [targets_succ, List.length_append]; wr_omega
      exact hmono (i + 1) k (by wr_omega)
    have hlen_suf : (encListsSuffix M.branch i).length =
        1 + br.length + (encListsSuffix M.branch (i + 1)).length := by
      rw [hstep_enc.2, List.length_append, List.length_cons]; dsimp only [br]; wr_omega
    have hlen_pre_suf := encListsPrefix_length_le M.branch i
    have hsuf_split : Assn.list (mPtr + 1 + prefLen) (encListsSuffix M.branch i) =
        ((mPtr + 1 + prefLen) ↦ br.length) *
        Assn.list (mPtr + 1 + prefLen + 1) br *
        Assn.list (mPtr + 1 + prefLen + 1 + br.length) (encListsSuffix M.branch (i + 1)) := by
      rw [hstep_enc.2, List.cons_append, Assn.list_cons, Assn.list_append, mul_assoc]
    have hbv_split : Assn.list brVerts (targets i f' ++ List.replicate (G'.n + 1 - pos) 0) =
        Assn.list brVerts (targets i f') *
        Assn.list (brVerts + pos) (List.replicate (G'.n + 1 - pos) 0) := by
      rw [Assn.list_append]
    sep_apply hsuf_split
    sep_apply hbv_split
    sep_step -- blen := mem[cur]
    have hbr_nid : ∀ v ∈ br, v < nid.length := fun v hv => by
      rw [hnid_len]; exact (hbr_in br (List.getElem_mem hhi) v hv).1
    have hbr_seen : ∀ u ∈ br.map (fun v => nid.getD v 0), u < (stampSeenBranches J U M G'.n i).length := by
      rw [hbr_map, stampSeenBranches_length]
      intro u hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      obtain ⟨hv_lt, hv_U⟩ := hbr_in br (List.getElem_mem hhi) v hv
      exact inducedNewId_lt hv_lt hv_U
    have hseen_ne : ∀ u < (stampSeenBranches J U M G'.n i).length,
        (stampSeenBranches J U M G'.n i).getD u 0 ≠ i + 1 := by
      rw [stampSeenBranches_length]
      intro u hu
      have := stampSeenBranches_le J U M G'.n i u hu
      wr_omega
    have hys_ok : (rocDedupFirst (br.map fun v => nid.getD v 0)).length ≤
        (List.replicate (G'.n + 1 - pos) 0).length := by
      rw [hbr_map, List.length_replicate, ← hf'_i]; wr_omega
    have hseen_len : (stampSeenBranches J U M G'.n i).length = G'.n :=
      stampSeenBranches_length J U M G'.n i
    sep_step from (⟨br, nid, i + 1, stampSeenBranches J U M G'.n i,
      List.replicate (G'.n + 1 - pos) 0, pos⟩ : RocMapDedupInput) -- pos := mapDedupP(...)
    have hpos_eq : pos + (rocDedupFirst (br.map fun v => nid.getD v 0)).length = (targets (i + 1) f').length := by
      rw [hbr_map, ← hf'_i, targets_succ, List.length_append]
    have hpos_1' : pos_1 = (targets (i + 1) f').length := hpos_1.trans hpos_eq
    rw [hpos_1'] at *
    have hseen_next : stampSeen (i + 1) (stampSeenBranches J U M G'.n i) (br.map fun v => nid.getD v 0) =
        stampSeenBranches J U M G'.n (i + 1) := by
      rw [hbr_map]; dsimp only [stampSeenBranches]; rw [hbr_get]
    sep_apply (congrArg (Assn.list seenPtr) hseen_next)
    have hbv_rejoin : Assn.list brVerts (targets i f') *
        Assn.list (brVerts + pos) (rocDedupFirst (br.map fun v => nid.getD v 0) ++
          (List.replicate (G'.n + 1 - pos) 0).drop (rocDedupFirst (br.map fun v => nid.getD v 0)).length) =
        Assn.list brVerts (targets (i + 1) f' ++ List.replicate (G'.n + 1 - (targets (i + 1) f').length) 0) := by
      rw [← Assn.list_append, hbr_map, ← hf'_i, ← List.append_assoc, ← targets_succ]
      congr 1; congr 1
      rw [List.drop_replicate, targets_succ, List.length_append]
      congr 1; wr_omega
    sep_apply hbv_rejoin
    have hbo_len : (offsets i f' ++ List.replicate (k - i) 0).length = k + 1 := by
      rw [List.length_append, length_offsets, List.length_replicate]; wr_omega
    sep_step -- mem[brOff + i + 1] := pos
    have hbo_next : (offsets i f' ++ List.replicate (k - i) 0).set (i + 1) (targets (i + 1) f').length =
        offsets (i + 1) f' ++ List.replicate (k - (i + 1)) 0 := by
      have hlen_off : (offsets i f').length = i + 1 := length_offsets i f'
      have hoff_succ : offsets (i + 1) f' = offsets i f' ++ [start f' (i + 1)] := by
        simp [offsets, List.range_succ]
      rw [List.set_append_right _ _ (by wr_omega), show i + 1 - (offsets i f').length = 0 by wr_omega,
        show k - i = (k - (i + 1)) + 1 by wr_omega, List.replicate_succ, List.set_cons_zero,
        hoff_succ, List.append_assoc, List.singleton_append]
      congr 2
      rw [length_targets]
    sep_apply (congrArg (Assn.list brOff) hbo_next)
    have hpre_rejoin : Assn.list (mPtr + 1) (encListsPrefix M.branch i) *
        ((mPtr + 1 + prefLen) ↦ br.length) *
        Assn.list (mPtr + 1 + prefLen + 1) br =
        Assn.list (mPtr + 1) (encListsPrefix M.branch (i + 1)) := by
      rw [hstep_enc.1, Assn.list_append, Assn.list_cons, mul_assoc]
    sep_apply hpre_rejoin
    have hcur_eq : mPtr + 1 + prefLen + 1 + br.length = mPtr + 1 + (encListsPrefix M.branch (i + 1)).length := by
      rw [hstep_enc.1, List.length_append, List.length_cons]; dsimp only [br]; wr_omega
    sep_apply (congrArg (fun a => Assn.list a (encListsSuffix M.branch (i + 1))) hcur_eq)
    sep_step -- cur := cur + 1 + blen
  · -- Post-loop: read `eLen`, map `M.edge` via `mapCopyP`
    have hpre_full : (encListsPrefix M.branch k).length + 1 = (encLists M.branch).length := by
      have h := encListsPrefix_length_le M.branch k
      rw [encListsSuffix_end, List.length_nil] at h; wr_omega
    have hcur_end : mPtr + 1 + (encListsPrefix M.branch k).length = mPtr + (encLists M.branch).length := by
      wr_omega
    rw [hcur_end] at *
    sep_apply (show Assn.list (mPtr + (encLists M.branch).length) (eLen :: M.edge) =
        ((mPtr + (encLists M.branch).length) ↦ eLen) *
        Assn.list (mPtr + (encLists M.branch).length + 1) M.edge by rw [Assn.list_cons])
    sep_step -- eLen := mem[cur]
    have hed_lt : ∀ e ∈ M.edge, e < newEid.length := fun e he => by
      rw [hne_len]; exact (Wram.mem_subOrigE_iff.mp (hed_in e he)).1
    sep_step from (M.edge, List.replicate eLen 0, newEid) -- mapCopyP
    have hcl_eq : M.edge.map (fun v => newEid.getD v 0) = M'.edge := by
      unfold M' rocMappedModel
      apply List.map_congr_left
      intro e he
      exact hne_get e (hed_in e he)
    sep_apply (congrArg (Assn.list clEdges) hcl_eq)
    -- Reassemble `Assn.list mPtr M.encode`
    have hm_rejoin : (mPtr ↦ k) *
        Assn.list (mPtr + 1) (encListsPrefix M.branch k) *
        Assn.list (mPtr + (encLists M.branch).length) (encListsSuffix M.branch k) *
        ((mPtr + (encLists M.branch).length) ↦ eLen) *
        Assn.list (mPtr + (encLists M.branch).length + 1) M.edge =
        Assn.list mPtr M.encode := by
      rw [encListsSuffix_end, Assn.list_nil, mul_one, hM_enc, Assn.list_append]
      have h1 := encLists_eq_prefix_append_suffix M.branch k
      rw [encListsSuffix_end, List.append_nil] at h1
      rw [h1, Assn.list_cons, Assn.list_cons, mul_assoc]
    sep_apply hm_rejoin
    sep_apply (Assn.list_le_block (stampSeenBranches_length J U M G'.n k))
    have hbo_done : offsets k f' ++ List.replicate (k - k) 0 = offsets k f' := by simp
    sep_apply (congrArg (Assn.list brOff) hbo_done)
    have hbv_done : Assn.list brVerts (targets k f' ++ List.replicate (G'.n + 1 - (targets k f').length) 0) =
        Assn.list brVerts (targets k f') *
        Assn.free (brVerts + (targets k f').length) (G'.n + 1 - (targets k f').length) := by
      rw [Assn.list_append]; rfl
    sep_apply hbv_done
    have hmm_fold : Assn.list brOff (offsets k f') *
        Assn.list brVerts (targets k f') *
        Assn.list clEdges M'.edge =
        minorModelAssn brOff brVerts clEdges k M' := rfl
    sep_apply hmm_fold
    sep_step -- return 0
  · have hlen0 := encListsPrefix_length_le M.branch 0
    rw [encListsPrefix_zero, List.length_nil] at hlen0
    wr_omega

/-! ## Section 5: Linkable module `rocBagPrepMod` -/

/-- Linkable Word-RAM module exporting `rocBuildNewEid`, `rocMapDedupBranch`, and `rocUnpackMapModel`. -/
def rocBagPrepMod : Module String :=
  ⟨[("rocBuildNewEid", fun _ => rocBuildNewEid),
    ("rocMapDedupBranch", fun _ => rocMapDedupBranch),
    ("rocUnpackMapModel", fun idx => rocUnpackMapModel (idx "rocMapDedupBranch") (idx "rocMapCopy"))]⟩

theorem rocBagPrepMod_noRand : rocBagPrepMod.NoRand := by
  unfold rocBagPrepMod; wram_no_rand

end MinorDecomp
