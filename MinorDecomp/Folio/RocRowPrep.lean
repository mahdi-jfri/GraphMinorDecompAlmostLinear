module

public import MinorDecomp.Folio.RocRowFormula
public import MinorDecomp.Folio.GenericFolioBuild
public import MinorDecomp.Wram.Induced
public import MinorDecomp.Wram.Incidence
public import MinorDecomp.Mso.Contract
import MinorDecomp.Wram.FastArithHook
set_option fastArith false

/-!
# Labelled induced tree-decomposition setup and BFS witness extraction for the rows-or-clique step
of Lemma 14.1

This file provides the verified linear-time Word-RAM building blocks used by `RocRowQuery` when
querying all canonical rows on a bounded-width induced subgraph `(J[U], S, D_U)` returned by
the apex-or-folio step of Lemma 14.1 (`FolioApexContract`):

1. **Pure renumbering and size bounds:**
   - `renumberInducedTD U D`: maps every vertex in every bag of `D` through `inducedNewId U`,
     preserving tree-decomposition validity (`renumberInducedTD_isTreeDecomp`), width bound
     (`renumberInducedTD_widthAtMost`), `bagOffsets`, `bagTotalSize`, and `decompSize`.
2. **Word-RAM primitives (`rocRowPrepMod`):**
   - `rocMarkVal`: sets `dst[arr[i]] := val` for `i < len` (used both for marking `U` with `1` and
     for marking each branch `vLists[u]` with `u + 1`).
   - `rocMapCopy`: writes `dst[j] := lut[src[j]]` for `j < len` (used for renumbering bags and
     lifting BFS branch vertices/tree edges through `origV`/`origE`).
   - `rocBuildNewId`: builds `nid[origV[i]] := i` for `i < n'`.
   - `rocBuildVLabel`: builds `vLabel[nid[S[i]]] := i + 1` for `i < a`.
   - `rocUnpackMappedTD`: unpacks `D.encode` into `(bagOffsets D', D'.bags.flatten, edgeCells D'.treeEdges)`.
   - `rocParseVLists`: parses `encLists vLists` from `BagQuery` output into `brId` and `roots`.
   - `rocRunBranchBfs`: runs `gfBranchBfsOne` across all `rN` branches in total `O(G.size + rN + 1)`
     time, packing all `Q_u` and `T_u` contiguously into `vBuf` and `teBuf`.
   - `rocEmitWitness`: maps `Q_u`, `T_u`, and first joining edges from `encLists eLists` through
     `origV` and `origE` to emit `RowWitness.encode W`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Section 1: Pure renumbering of induced tree decompositions and size bounds -/

/-- Renumber every bag of `D` through `inducedNewId U`. -/
def renumberInducedTD (U : Finset ℕ) (D : TreeDecomp) : TreeDecomp where
  bags := D.bags.map fun b => b.map (inducedNewId U)
  treeEdges := D.treeEdges

theorem renumberInducedTD_k (U : Finset ℕ) (D : TreeDecomp) :
    (renumberInducedTD U D).k = D.k := by
  simp [renumberInducedTD, TreeDecomp.k]

theorem renumberInducedTD_bagTotalSize (U : Finset ℕ) (D : TreeDecomp) :
    Mso.bagTotalSize (renumberInducedTD U D) = Mso.bagTotalSize D := by
  simp [Mso.bagTotalSize, renumberInducedTD, List.map_map, Function.comp_def]

theorem renumberInducedTD_bagOffsets (U : Finset ℕ) (D : TreeDecomp) :
    Mso.bagOffsets (renumberInducedTD U D) = Mso.bagOffsets D := by
  simp only [Mso.bagOffsets, renumberInducedTD_k]
  apply List.map_congr_left; intro i _
  simp [renumberInducedTD, ← List.map_take, List.map_map, Function.comp_def]

theorem renumberInducedTD_decompSize (U : Finset ℕ) (D : TreeDecomp) :
    Mso.decompSize (renumberInducedTD U D) = Mso.decompSize D := by
  simp [Mso.decompSize, renumberInducedTD_k, renumberInducedTD_bagTotalSize]

theorem renumberInducedTD_isTreeDecomp {G : Graph} (hG : G.IsValid)
    {U : Finset ℕ} (hU : U ⊆ Finset.range G.n) {D : TreeDecomp}
    (hD : D.IsInducedTreeDecomp G U) :
    (renumberInducedTD U D).IsTreeDecomposition (inducedSubgraph G U) := by
  classical
  let D' := renumberInducedTD U D
  have hk : D'.k = D.k := renumberInducedTD_k U D
  have hU_empty_iff : U = ∅ ↔ (inducedSubgraph G U).n = 0 := by
    constructor
    · intro h; subst h; simp [inducedSubgraph, Wram.subGraph, Wram.subOrigV]
    · intro h; ext v; simp only [Finset.notMem_empty, iff_false]
      intro hv; have := inducedNewId_lt (Finset.mem_range.mp (hU hv)) hv; wr_omega
  have hbag : ∀ t : Fin D'.k, D'.bag t.1 = (D.bag t.1).image (inducedNewId U) := by
    intro t
    have ht : t.1 < D.bags.length := Nat.lt_of_lt_of_eq t.2 hk
    ext x
    simp only [D', renumberInducedTD, TreeDecomp.bag, List.mem_toFinset, Finset.mem_image]
    rw [List.getD_eq_getElem (D.bags.map fun b => b.map (inducedNewId U)) [] (by simp [ht]),
      List.getElem_map, List.mem_map, List.getD_eq_getElem D.bags [] ht]
  let htree_iso : D.tree ≃g D'.tree :=
    { toEquiv := finCongr hk.symm
      map_rel_iff' := fun {a b} => by
        have hcoe : ∀ x : Fin D.k, ((finCongr hk.symm x : Fin D'.k) : ℕ) = (x : ℕ) := fun _ => rfl
        have hinj : finCongr hk.symm a ≠ finCongr hk.symm b ↔ a ≠ b :=
          not_congr (finCongr hk.symm).injective.eq_iff
        change (finCongr hk.symm a ≠ finCongr hk.symm b ∧
            ∃ e ∈ D.treeEdges, Joins e ((finCongr hk.symm a : Fin D'.k) : ℕ) ((finCongr hk.symm b : Fin D'.k) : ℕ)) ↔
          (a ≠ b ∧ ∃ e ∈ D.treeEdges, Joins e a.1 b.1)
        simp only [hcoe, hinj] }
  refine ⟨?_, hD.2.1, htree_iso.isTree_iff.mp hD.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨h1, h2, h3⟩ := hD.1 e he; exact ⟨hk ▸ h1, hk ▸ h2, h3⟩
  · intro h0; rw [hk]; exact hD.2.2.2.1 (hU_empty_iff.mpr h0)
  · intro t i hi
    rw [hbag t, Finset.mem_image] at hi
    obtain ⟨v, hv, rfl⟩ := hi
    have hvU := hD.2.2.2.2.1 ⟨t.1, hk ▸ t.2⟩ hv
    exact inducedNewId_lt (Finset.mem_range.mp (hU hvU)) hvU
  · intro i hi
    obtain ⟨_, hvU⟩ := inducedOrigV_getD_mem hi
    obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 _ hvU
    refine ⟨⟨t.1, hk.symm ▸ t.2⟩, ?_⟩
    rw [hbag, Finset.mem_image]
    exact ⟨(inducedOrigV G U).getD i 0, ht, inducedNewId_origV_getD hi⟩
  · intro e he
    have hV := inducedSubgraph_isValid hG U e he
    by_cases heq : e.1 = e.2
    · obtain ⟨_, hvU⟩ := inducedOrigV_getD_mem hV.1
      obtain ⟨t, ht⟩ := hD.2.2.2.2.2.1 _ hvU
      refine ⟨⟨t.1, hk.symm ▸ t.2⟩, ?_, ?_⟩
      · rw [hbag, Finset.mem_image]
        exact ⟨(inducedOrigV G U).getD e.1 0, ht, inducedNewId_origV_getD hV.1⟩
      · rw [← heq, hbag, Finset.mem_image]
        exact ⟨(inducedOrigV G U).getD e.1 0, ht, inducedNewId_origV_getD hV.1⟩
    · have hadj' : (inducedSubgraph G U).adj.Adj e.1 e.2 := ⟨heq, e, he, Or.inl ⟨rfl, rfl⟩⟩
      have hadjG := (inducedSubgraph_adj_iff hG hV.1 hV.2).mp hadj'
      obtain ⟨t, ht1, ht2⟩ := hD.2.2.2.2.2.2.1 _ (inducedOrigV_getD_mem hV.1).2
        _ (inducedOrigV_getD_mem hV.2).2 hadjG
      refine ⟨⟨t.1, hk.symm ▸ t.2⟩, ?_, ?_⟩
      · rw [hbag, Finset.mem_image]; exact ⟨_, ht1, inducedNewId_origV_getD hV.1⟩
      · rw [hbag, Finset.mem_image]; exact ⟨_, ht2, inducedNewId_origV_getD hV.2⟩
  · intro i hi
    obtain ⟨_, hvU⟩ := inducedOrigV_getD_mem hi
    have hconn := hD.2.2.2.2.2.2.2 _ hvU
    have hmem_iff : ∀ t : Fin D'.k, i ∈ D'.bag t.1 ↔
        (inducedOrigV G U).getD i 0 ∈ D.bag t.1 := by
      intro t
      rw [hbag t, Finset.mem_image]
      constructor
      · rintro ⟨v, hv, hvi⟩
        have hvU' := hD.2.2.2.2.1 ⟨t.1, hk ▸ t.2⟩ hv
        have heq := inducedNewId_injOn hU Finset.Subset.rfl hvU' hvU
          (hvi.trans (inducedNewId_origV_getD hi).symm)
        rwa [← heq]
      · intro hv; exact ⟨_, hv, inducedNewId_origV_getD hi⟩
    obtain ⟨⟨t₀, ht₀⟩⟩ := hconn.nonempty
    have : Nonempty {t : Fin D'.k | i ∈ D'.bag t.1} :=
      ⟨⟨⟨t₀.1, hk.symm ▸ t₀.2⟩, (hmem_iff _).mpr ht₀⟩⟩
    refine ⟨fun a b => ?_⟩
    have hr := hconn.preconnected ⟨⟨a.1.1, hk ▸ a.1.2⟩, (hmem_iff a.1).mp a.2⟩
      ⟨⟨b.1.1, hk ▸ b.1.2⟩, (hmem_iff b.1).mp b.2⟩
    rcases hr with ⟨p⟩
    suffices ∀ {x y : {t : Fin D.k | (inducedOrigV G U).getD i 0 ∈ D.bag t.1}}
        (_ : (D.tree.induce _).Walk x y),
        (D'.tree.induce {t : Fin D'.k | i ∈ D'.bag t.1}).Reachable
          ⟨⟨x.1.1, hk.symm ▸ x.1.2⟩, (hmem_iff _).mpr x.2⟩
          ⟨⟨y.1.1, hk.symm ▸ y.1.2⟩, (hmem_iff _).mpr y.2⟩ from this p
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v _ huv _ ih =>
      have hadj' : (D'.tree.induce {t : Fin D'.k | i ∈ D'.bag t.1}).Adj
          ⟨⟨u.1.1, hk.symm ▸ u.1.2⟩, (hmem_iff _).mpr u.2⟩
          ⟨⟨v.1.1, hk.symm ▸ v.1.2⟩, (hmem_iff _).mpr v.2⟩ := by
        change D'.tree.Adj ⟨u.1.1, hk.symm ▸ u.1.2⟩ ⟨v.1.1, hk.symm ▸ v.1.2⟩
        have h := (htree_iso.map_rel_iff' (a := u.1) (b := v.1)).mpr huv
        exact h
      exact hadj'.reachable.trans ih

theorem renumberInducedTD_widthAtMost {U : Finset ℕ} {D : TreeDecomp} {b : ℕ}
    (hw : D.WidthAtMost b) : Mso.WidthAtMost (renumberInducedTD U D) b := by
  intro t
  have hk : (renumberInducedTD U D).k = D.k := renumberInducedTD_k U D
  have ht : t.1 < D.bags.length := Nat.lt_of_lt_of_eq t.2 hk
  have hbag : (renumberInducedTD U D).bag t.1 = (D.bag t.1).image (inducedNewId U) := by
    ext x
    simp only [renumberInducedTD, TreeDecomp.bag, List.mem_toFinset, Finset.mem_image]
    rw [List.getD_eq_getElem (D.bags.map fun b => b.map (inducedNewId U)) [] (by simp [ht]),
      List.getElem_map, List.mem_map, List.getD_eq_getElem D.bags [] ht]
  rw [hbag]
  exact le_trans Finset.card_image_le (hw ⟨t.1, ht⟩)

theorem length_encLists_eq (ls : List (List ℕ)) :
    (encLists ls).length = 1 + ls.length + (ls.map List.length).sum := by
  unfold encLists encList
  simp only [List.length_cons, List.length_flatMap]
  suffices h : (ls.map fun x => x.length + 1).sum = ls.length + (ls.map List.length).sum by wr_omega
  induction ls with
  | nil => simp
  | cons x xs ih => simp [ih]; wr_omega

theorem length_encPairs_eq (ps : List (ℕ × ℕ)) :
    (encPairs ps).length = 1 + 2 * ps.length := by
  induction ps with
  | nil => simp [encPairs]
  | cons x xs ih =>
    simp only [encPairs, List.length_cons, List.flatMap_cons, List.length_append,
      List.length_nil] at ih ⊢
    wr_omega

theorem encPairs_eq_cons_edgeCells (ps : List (ℕ × ℕ)) :
    encPairs ps = ps.length :: WordRAM.Std.edgeCells ps := by
  unfold encPairs WordRAM.Std.edgeCells
  rfl

theorem td_encode_length_eq (D : TreeDecomp) :
    D.encode.length = 2 + Mso.decompSize D + 2 * D.treeEdges.length := by
  unfold TreeDecomp.encode Mso.decompSize Mso.bagTotalSize TreeDecomp.k
  rw [List.length_append, length_encLists_eq, length_encPairs_eq]
  wr_omega

theorem markPred_eq_mem_toFinset {U : List ℕ} {n : ℕ} {mark : List ℕ}
    (hU : ∀ v ∈ U, v < n) (hlen : mark.length = n)
    (hval : ∀ v < n, mark.getD v 0 = if v ∈ U then 1 else 0) :
    Wram.markPred mark = fun v => decide (v ∈ U.toFinset) := by
  funext v
  unfold Wram.markPred
  by_cases hv : v < n
  · rw [hval v hv]
    by_cases hm : v ∈ U <;> simp [hm]
  · have hnot : v ∉ U := fun hm => hv (hU v hm)
    have hget : mark.getD v 0 = 0 := List.getD_eq_default _ _ (by wr_omega)
    rw [hget]; simp [hnot]

theorem inducedGraph_eq_inducedSubgraph {J : Graph} {U : List ℕ} {mark : List ℕ}
    (hU : ∀ v ∈ U, v < J.n) (hlen : mark.length = J.n)
    (hval : ∀ v < J.n, mark.getD v 0 = if v ∈ U then 1 else 0) :
    Wram.inducedGraph J mark = inducedSubgraph J U.toFinset ∧
    Wram.inducedOrigV J mark = inducedOrigV J U.toFinset ∧
    Wram.inducedOrigE J mark = Wram.subOrigE J (fun e => decide (e.1 ∈ U.toFinset ∧ e.2 ∈ U.toFinset)) := by
  have hp := markPred_eq_mem_toFinset hU hlen hval
  have hq : Wram.inducedEdgePred mark = fun e => decide (e.1 ∈ U.toFinset ∧ e.2 ∈ U.toFinset) := by
    funext e; unfold Wram.inducedEdgePred; rw [hp]; simp
  exact ⟨by unfold Wram.inducedGraph inducedSubgraph; rw [hp, hq],
         by unfold Wram.inducedOrigV inducedOrigV; rw [hp],
         by unfold Wram.inducedOrigE; rw [hq]⟩

/-! ## Section 2: Small linear-time Word-RAM helpers -/

/-- Set `dst[arr[i]] := val` for `i = 0, …, len - 1`. -/
wram_def rocMarkVal (arr, len, dst, val) {
  for i in 0 .. len {
    v := mem[arr + i]
    mem[dst + v] := val
  }
  return 0
}

def rocMarkValSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (xs, dst0, val) args => ⨆ (a : ℕ) (d : ℕ),
    ⌜args = [a, xs.length, d, val] ∧ (∀ v ∈ xs, v < dst0.length) ∧
      val < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list a xs * Assn.list d dst0
  post := fun (xs, dst0, val) args r => ⨆ (a : ℕ) (d : ℕ) (dst1 : List ℕ),
    ⌜args = [a, xs.length, d, val] ∧ r = 0 ∧ dst1.length = dst0.length ∧
      (∀ v < dst0.length, dst1.getD v 0 = if v ∈ xs then val else dst0.getD v 0)⌝ *
    Assn.list a xs * Assn.list d dst1

theorem rocMarkVal_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocMarkVal) :
    Meets w p f ((rocMarkValSpec w).withCost fun x _ => 25 * x.1.length + 15) := by
  sep_enter ⟨xs, dst0, val⟩ with hlt hval hw1
  sep_for (fun i (st : List ℕ × ℕ) =>
    ⟨[a, xs.length, d, val, i, st.2],
     i ≤ xs.length ∧ st.1.length = dst0.length ∧
       (∀ v < dst0.length, st.1.getD v 0 = if v ∈ xs.take i then val else dst0.getD v 0),
     16 * (xs.length - i) + 4,
     [Assn.list a xs, Assn.list d st.1]⟩)
    with ⟨cur, vReg⟩
  · have hv_lt : xs[i]'hhi < cur.length := by
      have := hlt _ (List.getElem_mem hhi); wr_omega
    sep_step -- v := mem[arr + i]
    sep_step -- mem[dst + v] := val
    intro u hu
    have hu' : u < cur.length := by wr_omega
    rw [List.getD_eq_getElem _ _ (by simp [hu']), List.getElem_set]
    simp only [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.mem_append,
      List.mem_singleton]
    by_cases huv : xs[i]'hhi = u
    · simp only [huv, ↓reduceIte, or_true]
    · simp only [huv, ↓reduceIte, Ne.symm huv, or_false, ← List.getD_eq_getElem cur 0 hu']
      exact hinv_2 u hu
  · sep_step -- return 0
    intro u hu
    simpa [List.take_length] using hinv_2 u hu

/-- Copy `len` words from `src` to `dst` mapping each word through lookup table `lut`:
`dst[j] := lut[src[j]]`. -/
wram_def rocMapCopy (src, dst, len, lut) {
  for j in 0 .. len {
    v := mem[src + j]
    nv := mem[lut + v]
    mem[dst + j] := nv
    skip
  }
  return 0
}

def rocMapCopySpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (xs, dst0, lut) args => ⨆ (s : ℕ) (d : ℕ) (l : ℕ),
    ⌜args = [s, d, xs.length, l] ∧ dst0.length = xs.length ∧
      (∀ v ∈ xs, v < lut.length) ∧ 1 < 2 ^ w⌝ *
    Assn.list s xs * Assn.list d dst0 * Assn.list l lut
  post := fun (xs, _, lut) args r => ⨆ (s : ℕ) (d : ℕ) (l : ℕ),
    ⌜args = [s, d, xs.length, l] ∧ r = 0⌝ *
    Assn.list s xs * Assn.list d (xs.map fun v => lut.getD v 0) * Assn.list l lut

theorem rocMapCopy_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocMapCopy) :
    Meets w p f ((rocMapCopySpec w).withCost fun x _ => 30 * x.1.length + 15) := by
  sep_enter ⟨xs, dst0, lut⟩ with hdlen hlt hw1
  sep_for (fun j (st : ℕ × ℕ) =>
    ⟨[s, d, xs.length, l, j, st.1, st.2],
     j ≤ xs.length,
     20 * (xs.length - j) + 4,
     [Assn.list s xs,
      Assn.list d ((xs.take j).map (fun v => lut.getD v 0) ++ dst0.drop j),
      Assn.list l lut]⟩)
    with ⟨vReg, nvReg⟩
  · have hv_lt : xs[j]'hhi < lut.length := hlt _ (List.getElem_mem hhi)
    have hbuf_j : j < ((xs.take j).map (fun v => lut.getD v 0) ++ dst0.drop j).length := by
      simp only [List.length_append, List.length_map, List.length_take, List.length_drop]; wr_omega
    sep_step -- v := mem[src + j]
    sep_step -- nv := mem[lut + v]
    sep_step -- mem[dst + j] := nv
    have hupd : (((xs.take j).map (fun v => lut.getD v 0) ++ dst0.drop j).set j (lut[xs[j]'hhi]'hv_lt)) =
        (xs.take (j + 1)).map (fun v => lut.getD v 0) ++ dst0.drop (j + 1) := by
      have htk : ((xs.take j).map (fun v => lut.getD v 0)).length = j := by
        simp only [List.length_map, List.length_take]; wr_omega
      have hdrop : dst0.drop j = dst0[j]'(by wr_omega) :: dst0.drop (j + 1) :=
        List.drop_eq_getElem_cons (by wr_omega)
      rw [hdrop, List.set_append, htk, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl j)),
        Nat.sub_self, List.set_cons_zero, List.take_add_one, List.getElem?_eq_getElem hhi,
        Option.toList_some, List.map_append, List.map_singleton, List.getD_eq_getElem _ _ hv_lt,
        List.append_assoc, List.singleton_append]
    sep_apply (congrArg (Assn.list d) hupd)
    sep_step -- skip
  · have hdone : (xs.take xs.length).map (fun v => lut.getD v 0) ++ dst0.drop xs.length =
        xs.map (fun v => lut.getD v 0) := by simp [hdlen]
    sep_apply (congrArg (Assn.list d) hdone)
    sep_step -- return 0

/-- Build inverse vertex-renumbering array `nid` from `origV = inducedOrigV J U`:
sets `nid[origV[i]] := i` for `i < origV.length`. -/
wram_def rocBuildNewId (origV, n', nid) {
  for i in 0 .. n' {
    v := mem[origV + i]
    mem[nid + v] := i
  }
  return 0
}

def rocBuildNewIdSpec (w : ℕ) : Spec (Graph × Finset ℕ) where
  pre := fun (J, U) args => ⨆ (ov : ℕ) (nid : ℕ),
    ⌜args = [ov, (inducedOrigV J U).length, nid] ∧ 1 < 2 ^ w⌝ *
    Assn.list ov (inducedOrigV J U) * Assn.list nid (List.replicate J.n 0)
  post := fun (J, U) args r => ⨆ (ov : ℕ) (nid : ℕ) (nid1 : List ℕ),
    ⌜args = [ov, (inducedOrigV J U).length, nid] ∧ r = 0 ∧
      nid1.length = J.n ∧ (∀ v < J.n, v ∈ U → nid1.getD v 0 = inducedNewId U v)⌝ *
    Assn.list ov (inducedOrigV J U) * Assn.list nid nid1

theorem rocBuildNewId_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocBuildNewId) :
    Meets w p f ((rocBuildNewIdSpec w).withCost fun x _ => 25 * (inducedOrigV x.1 x.2).length + 15) := by
  sep_enter ⟨J, U⟩ with hw1
  wr_set ovL := inducedOrigV J U
  sep_for (fun i (st : List ℕ × ℕ) =>
    ⟨[ov, ovL.length, nid, i, st.2],
     i ≤ ovL.length ∧ st.1.length = J.n ∧
       (∀ k < i, ∀ hk : k < ovL.length, st.1.getD (ovL[k]'hk) 0 = k),
     16 * (ovL.length - i) + 4,
     [Assn.list ov ovL, Assn.list nid st.1]⟩)
    with ⟨cur, vReg⟩
  · have hv_lt : ovL[i]'hhi < J.n := by
      have h1 := (inducedOrigV_getD_mem (G := J) (U := U) hhi).1
      rwa [List.getD_eq_getElem _ _ hhi] at h1
    sep_step -- v := mem[origV + i]
    sep_step -- mem[nid + v] := i
    intro k hk hkl
    have hvk_lt : ovL[k]'hkl < cur.length := by
      have h1 := (inducedOrigV_getD_mem (G := J) (U := U) hkl).1
      rw [List.getD_eq_getElem _ _ hkl] at h1; wr_omega
    rw [List.getD_eq_getElem _ _ (by simp [hvk_lt]), List.getElem_set]
    by_cases hki : k = i
    · subst hki; simp
    · have hne : ovL[i]'hhi ≠ ovL[k]'hkl := fun hEq =>
        hki ((List.Nodup.getElem_inj_iff (Wram.subOrigV_nodup J.n _)).mp hEq).symm
      simp only [hne, ↓reduceIte, ← List.getD_eq_getElem cur 0 hvk_lt]
      exact hinv_2 k (by wr_omega) hkl
  · sep_step -- return 0
    intro v hv hvU
    have hidx : inducedNewId U v < ovL.length := inducedNewId_lt hv hvU
    have hget : ovL[inducedNewId U v]'hidx = v := by
      have h1 := inducedOrigV_getD_newId hv hvU
      rwa [List.getD_eq_getElem _ _ hidx] at h1
    conv_lhs => rw [← hget]
    exact hinv_2 (inducedNewId U v) hidx hidx

/-- Fill `vLabel[nid[S[i]]] := i + 1` for `i < S.length`, producing `(labelledInduced J U S).vLabel`. -/
wram_def rocBuildVLabel (sPtr, a, nid, vl) {
  for i in 0 .. a {
    v := mem[sPtr + i]
    nv := mem[nid + v]
    mem[vl + nv] := i + 1
  }
  return 0
}

def rocBuildVLabelSpec (w : ℕ) : Spec (Graph × Finset ℕ × List ℕ × List ℕ) where
  pre := fun (J, U, S, nid) args => ⨆ (sPtr : ℕ) (nidPtr : ℕ) (vlPtr : ℕ),
    ⌜args = [sPtr, S.length, nidPtr, vlPtr] ∧
      S.Nodup ∧ U ⊆ Finset.range J.n ∧ S.toFinset ⊆ U ∧
      nid.length = J.n ∧ (∀ v < J.n, v ∈ U → nid.getD v 0 = inducedNewId U v) ∧
      S.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list sPtr S * Assn.list nidPtr nid * Assn.list vlPtr (List.replicate (inducedSubgraph J U).n 0)
  post := fun (J, U, S, nid) args r => ⨆ (sPtr : ℕ) (nidPtr : ℕ) (vlPtr : ℕ),
    ⌜args = [sPtr, S.length, nidPtr, vlPtr] ∧ r = 0⌝ *
    Assn.list sPtr S * Assn.list nidPtr nid * Assn.list vlPtr (labelledInduced J U S).vLabel

theorem rocBuildVLabel_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rocBuildVLabel) :
    Meets w p f ((rocBuildVLabelSpec w).withCost fun x _ => 30 * x.2.2.1.length + 15) := by
  sep_enter ⟨J, U, S, nid⟩ with hSnd hU hSU hnidLen hnidVal hSw hw1
  wr_set n' := (inducedSubgraph J U).n
  sep_for (fun i (st : List ℕ × ℕ × ℕ) =>
    ⟨[sPtr, S.length, nidPtr, vlPtr, i, st.2.1, st.2.2],
     i ≤ S.length ∧ st.1.length = n' ∧
       (∀ v (hv : v < n'), st.1.getD v 0 =
         if (inducedOrigV J U).getD v 0 ∈ S.take i then S.idxOf ((inducedOrigV J U).getD v 0) + 1 else 0),
     20 * (S.length - i) + 4,
     [Assn.list sPtr S, Assn.list nidPtr nid, Assn.list vlPtr st.1]⟩)
    with ⟨cur, vReg, nvReg⟩
  · have hSiU : S[i]'hhi ∈ U := hSU (List.mem_toFinset.mpr (List.getElem_mem hhi))
    have hSiG : S[i]'hhi < J.n := Finset.mem_range.mp (hU hSiU)
    have hnid_get : nid[S[i]'hhi]'(by wr_omega) = inducedNewId U (S[i]'hhi) := by
      have h1 := hnidVal (S[i]'hhi) hSiG hSiU
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h1
    have hnv_lt : inducedNewId U (S[i]'hhi) < n' := inducedNewId_lt hSiG hSiU
    sep_step -- v := mem[sPtr + i]
    sep_step -- nv := mem[nid + v]
    subst nv
    rw [hnid_get]
    sep_step -- mem[vl + nv] := i + 1
    intro v hv
    have hv_cur : v < cur.length := by wr_omega
    rw [List.getD_eq_getElem _ _ (by simp [hv_cur]), List.getElem_set]
    simp only [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.mem_append,
      List.mem_singleton]
    by_cases hveq : inducedNewId U (S[i]'hhi) = v
    · simp only [hveq, ↓reduceIte]
      have horig : (inducedOrigV J U).getD v 0 = S[i]'hhi := by
        rw [← hveq, inducedOrigV_getD_newId hSiG hSiU]
      simp only [horig, or_true, ↓reduceIte, List.Nodup.idxOf_getElem hSnd i hhi]
    · simp only [hveq, ↓reduceIte, ← List.getD_eq_getElem cur 0 hv_cur]
      have hnot : (inducedOrigV J U).getD v 0 ≠ S[i]'hhi := fun hEq =>
        hveq (by rw [← hEq, inducedNewId_origV_getD hv])
      simp only [hnot, or_false]
      exact hinv_2 v hv
  · have hvl_eq : cur = (labelledInduced J U S).vLabel := by
      apply List.ext_getElem (by rw [hinv_1]; simp [labelledInduced, inducedSubgraph_n, n'])
      intro v hv1 hv2
      have hv : v < n' := by wr_omega
      have h1 := hinv_2 v hv
      rw [List.take_length, List.getD_eq_getElem _ _ hv1] at h1
      rw [h1]
      simp only [labelledInduced, List.getElem_map]
      have hv' : v < (inducedOrigV J U).length := by rw [← inducedSubgraph_n]; exact hv
      rw [List.getD_eq_getElem _ _ hv']
    rw [hvl_eq]
    sep_step -- return 0

/-- Unpack `D.encode` into `(bagOffsets D', D'.bags.flatten, edgeCells D'.treeEdges)` where
`D' = renumberInducedTD U D`, using `mapCopyP` (`rocMapCopy`) and `copyP` (`WordRAM.Std.copy`). -/
wram_def rocUnpackMappedTD (mapCopyP copyP : ℕ) (dPtr, nid, boAddr, beAddr, teAddr, outMeta) {
  kBags := mem[dPtr]
  pos := dPtr + 1
  off := 0
  mem[boAddr] := 0
  for t in 0 .. kBags {
    blen := mem[pos]
    pos := pos + 1
    ign := mapCopyP(pos, beAddr + off, blen, nid)
    off := off + blen
    pos := pos + blen
    mem[boAddr + t + 1] := off
    skip
  }
  teLen := mem[pos]
  pos := pos + 1
  te2 := teLen + teLen
  ign := copyP(pos, teAddr, te2)
  mem[outMeta] := kBags
  mem[outMeta + 1] := off
  mem[outMeta + 2] := teLen
  return 0
}

def rocUnpackMappedTDSpec (w : ℕ) : Spec (Graph × Finset ℕ × TreeDecomp × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (J, U, D, nid, boCap, beCap, teCap) args =>
    ⨆ (dPtr : ℕ) (nidPtr : ℕ) (boAddr : ℕ) (beAddr : ℕ) (teAddr : ℕ) (outMeta : ℕ),
    ⌜args = [dPtr, nidPtr, boAddr, beAddr, teAddr, outMeta] ∧
      U ⊆ Finset.range J.n ∧ D.IsInducedTreeDecomp J U ∧
      nid.length = J.n ∧ (∀ v < J.n, v ∈ U → nid.getD v 0 = inducedNewId U v) ∧
      D.k + 1 ≤ boCap ∧ Mso.bagTotalSize D ≤ beCap ∧ 2 * D.treeEdges.length ≤ teCap ∧
      dPtr + D.encode.length < 2 ^ w ∧
      boAddr + boCap < 2 ^ w ∧ beAddr + beCap < 2 ^ w ∧ teAddr + teCap < 2 ^ w ∧
      outMeta + 3 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list dPtr D.encode * Assn.list nidPtr nid *
    Assn.free boAddr boCap * Assn.free beAddr beCap * Assn.free teAddr teCap *
    Assn.free outMeta 3
  post := fun (_J, U, D, nid, boCap, beCap, teCap) args r =>
    ⨆ (dPtr : ℕ) (nidPtr : ℕ) (boAddr : ℕ) (beAddr : ℕ) (teAddr : ℕ) (outMeta : ℕ),
    let D' := renumberInducedTD U D
    ⌜args = [dPtr, nidPtr, boAddr, beAddr, teAddr, outMeta] ∧ r = 0⌝ *
    Assn.list dPtr D.encode * Assn.list nidPtr nid *
    Assn.list boAddr (Mso.bagOffsets D') *
      Assn.free (boAddr + (D'.k + 1)) (boCap - (D'.k + 1)) *
    Assn.list beAddr D'.bags.flatten *
      Assn.free (beAddr + Mso.bagTotalSize D') (beCap - Mso.bagTotalSize D') *
    Assn.list teAddr (WordRAM.Std.edgeCells D'.treeEdges) *
      Assn.free (teAddr + 2 * D'.treeEdges.length) (teCap - 2 * D'.treeEdges.length) *
    Assn.list outMeta [D'.k, Mso.bagTotalSize D', D'.treeEdges.length]

private lemma bagOffsets_take_succ (D : TreeDecomp) {t : ℕ} (ht : t < D.k) :
    (Mso.bagOffsets D).take (t + 1) ++ [((D.bags.take (t + 1)).map List.length).sum] =
      (Mso.bagOffsets D).take (t + 2) := by
  have h1 : t + 1 < (Mso.bagOffsets D).length := by rw [Mso.length_bagOffsets]; wr_omega
  rw [show t + 2 = (t + 1) + 1 by wr_omega, List.take_add_one (i := t + 1),
    List.getElem?_eq_getElem h1, Option.toList_some]
  congr 1; simp [Mso.bagOffsets]

private lemma take_flatten_succ {α : Type*} (ls : List (List α)) {t : ℕ} (ht : t < ls.length) :
    (ls.take t).flatten ++ ls[t]'ht = (ls.take (t + 1)).flatten := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.flatten_append,
    List.flatten_singleton]

private lemma flatMap_encList_split (ls : List (List ℕ)) {t : ℕ} (ht : t < ls.length) :
    ls.flatMap encList =
      (ls.take t).flatMap encList ++ ((ls[t]'ht).length :: (ls[t]'ht)) ++
      (ls.drop (t + 1)).flatMap encList := by
  have hsplit : ls = ls.take t ++ ls[t]'ht :: ls.drop (t + 1) := by
    rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rfl

set_option maxHeartbeats 800000 in
theorem rocUnpackMappedTD_meets {w : ℕ} {p : Program} {f mapCopyP copyP : ℕ}
    (hp : p.procs[f]? = some (rocUnpackMappedTD mapCopyP copyP))
    (hmap : Meets w p mapCopyP ((rocMapCopySpec w).withCost fun x _ => 30 * x.1.length + 15))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((rocUnpackMappedTDSpec w).withCost fun x _ => 80 * x.2.2.1.encode.length + 120) := by
  sep_enter ⟨J, U, D, nid, boCap, beCap, teCap⟩
    with hU hD hnidLen hnidVal hboCap hbeCap hteCap hdW hboW hbeW hteW homW hw1
  wr_set D' := renumberInducedTD U D
  have hEncLen := td_encode_length_eq D
  have hD'k : D'.k = D.k := renumberInducedTD_k U D
  have hD'tot : Mso.bagTotalSize D' = Mso.bagTotalSize D := renumberInducedTD_bagTotalSize U D
  have hD'off : Mso.bagOffsets D' = Mso.bagOffsets D := renumberInducedTD_bagOffsets U D
  -- Split `Assn.list dPtr D.encode` into `[D.k] ++ flatMap encList D.bags ++ [teLen] ++ edgeCells`
  have hd_split : Assn.list dPtr D.encode =
      (dPtr ↦ D.k) *
      Assn.list (dPtr + 1) (D.bags.flatMap encList) *
      ((dPtr + 1 + (D.bags.flatMap encList).length) ↦ D.treeEdges.length) *
      Assn.list (dPtr + 1 + (D.bags.flatMap encList).length + 1) (WordRAM.Std.edgeCells D.treeEdges) := by
    unfold TreeDecomp.encode encLists TreeDecomp.k
    rw [encPairs_eq_cons_edgeCells, List.cons_append, Assn.list_cons, Assn.list_append,
      Assn.list_cons, mul_assoc, mul_assoc]
  -- Split `boAddr`, `beAddr`, `teAddr` into active + free tail
  have hbo_split : Assn.free boAddr boCap =
      Assn.list boAddr (List.replicate (D.k + 1) 0) * Assn.free (boAddr + (D.k + 1)) (boCap - (D.k + 1)) := by
    conv_lhs => rw [show boCap = (D.k + 1) + (boCap - (D.k + 1)) by wr_omega]
    rw [Assn.free_add', Assn.free]
  have hbe_split : Assn.free beAddr beCap =
      Assn.list beAddr (List.replicate (Mso.bagTotalSize D) 0) *
      Assn.free (beAddr + Mso.bagTotalSize D) (beCap - Mso.bagTotalSize D) := by
    conv_lhs => rw [show beCap = Mso.bagTotalSize D + (beCap - Mso.bagTotalSize D) by wr_omega]
    rw [Assn.free_add', Assn.free]
  have hte_split : Assn.free teAddr teCap =
      Assn.list teAddr (List.replicate (2 * D.treeEdges.length) 0) *
      Assn.free (teAddr + 2 * D.treeEdges.length) (teCap - 2 * D.treeEdges.length) := by
    conv_lhs => rw [show teCap = 2 * D.treeEdges.length + (teCap - 2 * D.treeEdges.length) by wr_omega]
    rw [Assn.free_add', Assn.free]
  sep_apply hd_split
  sep_apply hbo_split
  sep_apply hbe_split
  sep_apply hte_split
  sep_step -- kBags := mem[dPtr]
  sep_step -- pos := dPtr + 1
  sep_step -- off := 0
  sep_step -- mem[boAddr] := 0
  have hbo0 : (List.replicate (D.k + 1) 0).set 0 0 =
      (Mso.bagOffsets D').take 1 ++ List.replicate D.k 0 := by
    have h1 : (Mso.bagOffsets D').take 1 = [0] := by
      unfold Mso.bagOffsets
      rw [← List.map_take, show (List.range (D'.k + 1)).take 1 = [0] by
        rw [List.take_range, Nat.min_eq_left (by wr_omega)]; rfl]
      simp
    rw [List.replicate_succ, List.set_cons_zero, h1, List.singleton_append]
  sep_apply (congrArg (Assn.list boAddr) hbo0)
  have hbe0 : List.replicate (Mso.bagTotalSize D) 0 =
      (D'.bags.take 0).flatten ++ List.replicate (Mso.bagTotalSize D - ((D.bags.take 0).map List.length).sum) 0 := by
    simp
  sep_apply (congrArg (Assn.list beAddr) hbe0)
  have hsum_drop : ∀ t ≤ D.k,
      ((D.bags.take t).map List.length).sum + ((D.bags.drop t).map List.length).sum = Mso.bagTotalSize D := by
    intro t _
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]; rfl
  have hflat_drop : ∀ t ≤ D.k,
      ((D.bags.take t).flatMap encList).length + ((D.bags.drop t).flatMap encList).length =
      (D.bags.flatMap encList).length := by
    intro t _
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
  have hflat_len : ∀ ls : List (List ℕ), (ls.flatMap encList).length = ls.length + (ls.map List.length).sum := by
    intro ls
    have h1 := length_encLists_eq ls
    simp only [encLists, List.length_cons] at h1; wr_omega
  sep_for (fun t (st : ℕ × ℕ) =>
    let offT := ((D.bags.take t).map List.length).sum
    let posT := dPtr + 1 + ((D.bags.take t).flatMap encList).length
    let remF := ((D.bags.drop t).flatMap encList).length
    ⟨[dPtr, nidPtr, boAddr, beAddr, teAddr, outMeta, D.k, posT, offT, t, st.1, st.2, 0, 0],
     t ≤ D.k,
     45 * remF + 20 * (D.k - t) + 40 * D.treeEdges.length + 60,
     [dPtr ↦ D.k,
      Assn.list (dPtr + 1) (D.bags.flatMap encList),
      (dPtr + 1 + (D.bags.flatMap encList).length) ↦ D.treeEdges.length,
      Assn.list (dPtr + 1 + (D.bags.flatMap encList).length + 1) (WordRAM.Std.edgeCells D.treeEdges),
      Assn.list nidPtr nid,
      Assn.list boAddr ((Mso.bagOffsets D').take (t + 1) ++ List.replicate (D.k - t) 0),
      Assn.free (boAddr + (D.k + 1)) (boCap - (D.k + 1)),
      Assn.list beAddr ((D'.bags.take t).flatten ++ List.replicate (Mso.bagTotalSize D - offT) 0),
      Assn.free (beAddr + Mso.bagTotalSize D) (beCap - Mso.bagTotalSize D),
      Assn.list teAddr (List.replicate (2 * D.treeEdges.length) 0),
      Assn.free (teAddr + 2 * D.treeEdges.length) (teCap - 2 * D.treeEdges.length),
      Assn.free outMeta 3]⟩)
    with ⟨blenR, ignR⟩
  · wr_set b := D.bags[t]'hhi
    wr_set offT := ((D.bags.take t).map List.length).sum
    wr_set pLen := ((D.bags.take t).flatMap encList).length
    have hsplit_enc := flatMap_encList_split D.bags hhi
    have hpre_split : Assn.list (dPtr + 1) (D.bags.flatMap encList) =
        Assn.list (dPtr + 1) ((D.bags.take t).flatMap encList) *
        ((dPtr + 1 + pLen) ↦ b.length) *
        Assn.list (dPtr + 1 + pLen + 1) b *
        Assn.list (dPtr + 1 + pLen + 1 + b.length) ((D.bags.drop (t + 1)).flatMap encList) := by
      conv_lhs => rw [hsplit_enc]
      rw [Assn.list_append, Assn.list_append, Assn.list_cons, List.length_append, List.length_cons,
        show dPtr + 1 + (pLen + (b.length + 1)) = dPtr + 1 + pLen + 1 + b.length by wr_omega]
      simp only [pLen, b, mul_assoc]
    have hsum_t1 : ((D.bags.take (t + 1)).map List.length).sum = offT + b.length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
    have hsum_le : offT + b.length ≤ Mso.bagTotalSize D := by
      have := hsum_drop (t + 1) (by wr_omega); wr_omega
    have hD'tk_len : ((D'.bags.take t).flatten).length = offT := by
      rw [List.length_flatten, show D'.bags.take t = (D.bags.take t).map (List.map (inducedNewId U)) by
        simp [D', renumberInducedTD, ← List.map_take], List.map_map]
      simp [Function.comp_def, offT]
    have hbe_slice : Assn.list beAddr ((D'.bags.take t).flatten ++ List.replicate (Mso.bagTotalSize D - offT) 0) =
        Assn.list beAddr (D'.bags.take t).flatten *
        Assn.list (beAddr + offT) (List.replicate b.length 0) *
        Assn.list (beAddr + offT + b.length) (List.replicate (Mso.bagTotalSize D - (offT + b.length)) 0) := by
      rw [show Mso.bagTotalSize D - offT = b.length + (Mso.bagTotalSize D - (offT + b.length)) by wr_omega,
        List.replicate_add, ← List.append_assoc, Assn.list_append, Assn.list_append, hD'tk_len]
      simp only [List.length_append, List.length_replicate, hD'tk_len, Nat.add_assoc]
    have hb_lt : ∀ v ∈ b, v < nid.length := fun v hv => by
      have hvU : v ∈ U := hD.2.2.2.2.1 ⟨t, hhi⟩ (by
        simp only [TreeDecomp.bag, List.mem_toFinset]
        rwa [List.getD_eq_getElem D.bags [] hhi])
      have hvG := Finset.mem_range.mp (hU hvU)
      wr_omega
    have hdrop_step : ((D.bags.drop t).flatMap encList).length =
        1 + b.length + ((D.bags.drop (t + 1)).flatMap encList).length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
      simp [encList, b]; wr_omega
    have hpLen_le : pLen + 1 + b.length ≤ Mso.decompSize D := by
      have h1 := hflat_drop t (by wr_omega)
      have h2 : (D.bags.flatMap encList).length = Mso.decompSize D := by rw [hflat_len]; rfl
      wr_omega
    sep_apply hpre_split
    sep_apply hbe_slice
    sep_step -- blen := mem[pos]
    sep_step -- pos := pos + 1
    sep_step from (b, List.replicate b.length 0, nid) -- mapCopyP(pos, beAddr + off, blen, nid)
    sep_step -- off := off + blen
    sep_step -- pos := pos + blen
    have hbo_idx : t + 1 < ((Mso.bagOffsets D').take (t + 1) ++ List.replicate (D.k - t) 0).length := by
      simp only [List.length_append, List.length_take, Mso.length_bagOffsets, List.length_replicate, hD'k]
      wr_omega
    sep_step -- mem[boAddr + t + 1] := off
    -- Reassemble `D.bags.flatMap encList`, `beAddr`, `boAddr`
    have hmap_eq : b.map (fun v => nid.getD v 0) = b.map (inducedNewId U) := by
      apply List.map_congr_left; intro v hv
      have hvU : v ∈ U := hD.2.2.2.2.1 ⟨t, hhi⟩ (by
        simp only [TreeDecomp.bag, List.mem_toFinset]
        rwa [List.getD_eq_getElem D.bags [] hhi])
      exact hnidVal v (Finset.mem_range.mp (hU hvU)) hvU
    have hbe_re : Assn.list beAddr (D'.bags.take t).flatten *
        Assn.list (beAddr + offT) (b.map fun v => nid.getD v 0) *
        Assn.list (beAddr + offT + b.length) (List.replicate (Mso.bagTotalSize D - (offT + b.length)) 0) =
        Assn.list beAddr ((D'.bags.take (t + 1)).flatten ++
          List.replicate (Mso.bagTotalSize D - ((D.bags.take (t + 1)).map List.length).sum) 0) := by
      rw [hmap_eq, hsum_t1]
      have hD't : D'.bags[t]'(by simp [D', renumberInducedTD]; exact hhi) = b.map (inducedNewId U) := by
        simp [D', renumberInducedTD]; rfl
      rw [← take_flatten_succ D'.bags (by simp [D', renumberInducedTD]; exact hhi), hD't,
        Assn.list_append, Assn.list_append, hD'tk_len, List.length_append, hD'tk_len, List.length_map,
        Nat.add_assoc]
    have hbo_re : ((Mso.bagOffsets D').take (t + 1) ++ List.replicate (D.k - t) 0).set (t + 1) (offT + b.length) =
        (Mso.bagOffsets D').take (t + 2) ++ List.replicate (D.k - (t + 1)) 0 := by
      have htk : ((Mso.bagOffsets D').take (t + 1)).length = t + 1 := by
        rw [List.length_take, Mso.length_bagOffsets, hD'k]; wr_omega
      have hrep : List.replicate (D.k - t) 0 = 0 :: List.replicate (D.k - (t + 1)) 0 := by
        rw [show D.k - t = (D.k - (t + 1)) + 1 by wr_omega, List.replicate_succ]
      rw [hrep, List.set_append, htk, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl _)),
        Nat.sub_self, List.set_cons_zero, ← List.singleton_append, ← List.append_assoc,
        ← hsum_t1, hD'off, bagOffsets_take_succ D hhi]
    have hpos_t1 : dPtr + 1 + pLen + 1 + b.length =
        dPtr + 1 + ((D.bags.take (t + 1)).flatMap encList).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton, List.length_append]
      simp [encList, pLen, b]; wr_omega
    sep_apply hpre_split.symm
    sep_apply hbe_re
    sep_apply (congrArg (Assn.list boAddr) hbo_re)
    sep_step -- skip
  · -- After bag loop: `t = D.k`
    have htk_flat : (D.bags.take D.k).flatMap encList = D.bags.flatMap encList := by simp [TreeDecomp.k]
    have htk_sum : ((D.bags.take D.k).map List.length).sum = Mso.bagTotalSize D := by
      simp [TreeDecomp.k, Mso.bagTotalSize]
    have hbo_done : (Mso.bagOffsets D').take (D.k + 1) ++ List.replicate (D.k - D.k) 0 = Mso.bagOffsets D' := by
      simp [Mso.length_bagOffsets, hD'k]
    have hbe_done : (D'.bags.take D.k).flatten ++ List.replicate (Mso.bagTotalSize D - Mso.bagTotalSize D) 0 =
        D'.bags.flatten := by
      simp [D', renumberInducedTD, TreeDecomp.k, List.take_of_length_le]
    have hflat_tot : (D.bags.flatMap encList).length = Mso.decompSize D := by
      rw [hflat_len]; rfl
    rw [htk_flat, htk_sum]
    sep_apply (congrArg (Assn.list boAddr) hbo_done)
    sep_apply (congrArg (Assn.list beAddr) hbe_done)
    sep_step -- teLen := mem[pos]
    sep_step -- pos := pos + 1
    sep_step -- te2 := teLen + teLen
    have hte_eq : (WordRAM.Std.edgeCells D.treeEdges).length = 2 * D.treeEdges.length := by
      rw [WordRAM.Std.length_edgeCells]; wr_omega
    sep_step from (WordRAM.Std.edgeCells D.treeEdges, List.replicate (2 * D.treeEdges.length) 0) -- copyP
    have hom_free : Assn.free outMeta 3 = Assn.list outMeta [0, 0, 0] := rfl
    sep_apply hom_free
    sep_step -- mem[outMeta] := kBags
    sep_step -- mem[outMeta + 1] := off
    sep_step -- mem[outMeta + 2] := teLen
    sep_apply hd_split.symm
    have hdrop_k : D.bags.drop D.k = [] := List.drop_of_length_le (by simp [TreeDecomp.k])
    rw [hdrop_k]
    sep_step -- return 0
    · change (([0, 0, 0].set 0 D.k).set 1 (Mso.bagTotalSize D)).set 2 teLen =
        [D'.k, Mso.bagTotalSize D', D'.treeEdges.length]
      simp [hD'k, hD'tot, hteLen]; rfl
    · rw [show (renumberInducedTD U D).k = D.k from hD'k,
          show Mso.bagTotalSize (renumberInducedTD U D) = Mso.bagTotalSize D from hD'tot,
          show (renumberInducedTD U D).treeEdges = D.treeEdges from rfl]
      sep_entail
  · have hflat0 : ((D.bags.drop 0).flatMap encList).length = D.k + Mso.bagTotalSize D := by
      simpa [Mso.bagTotalSize, TreeDecomp.k] using hflat_len D.bags
    rw [hflat0]; dsimp only [Mso.decompSize] at hEncLen; push_cast; wr_omega

/-- Parse `encLists vLists` at `outAddr`: marks `brId[v] := u + 1` for every `v ∈ vLists[u]` and
stores `roots[u] := vLists[u][0]`, returning the pointer to `encLists eLists` right after it. -/
wram_def rocParseVLists (markValP : ℕ) (outAddr, rN, brId, roots) {
  pos := outAddr + 1
  for u in 0 .. rN {
    blen := mem[pos]
    pos := pos + 1
    r0 := mem[pos]
    mem[roots + u] := r0
    ign := markValP(pos, blen, brId, u + 1)
    pos := pos + blen
    skip
  }
  return pos
}

def rocParseVListsSpec (w : ℕ) : Spec (Graph × List (List ℕ) × List ℕ) where
  pre := fun (G, vLists, tail) args => ⨆ (outAddr : ℕ) (brIdA : ℕ) (rootsA : ℕ),
    ⌜args = [outAddr, vLists.length, brIdA, rootsA] ∧
      (∀ u (hu : u < vLists.length), 0 < (vLists[u]'hu).length ∧
        ∀ v ∈ vLists[u]'hu, v < G.n) ∧
      (∀ u (hu : u < vLists.length) v (hv : v < vLists.length), u ≠ v →
        Disjoint (vLists[u]'hu).toFinset (vLists[v]'hv).toFinset) ∧
      outAddr + (encLists vLists).length < 2 ^ w ∧
      vLists.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list outAddr (encLists vLists ++ tail) *
    Assn.list brIdA (List.replicate G.n 0) *
    Assn.list rootsA (List.replicate vLists.length 0)
  post := fun (G, vLists, tail) args r => ⨆ (outAddr : ℕ) (brIdA : ℕ) (rootsA : ℕ) (brId1 : List ℕ),
    ⌜args = [outAddr, vLists.length, brIdA, rootsA] ∧
      r = outAddr + (encLists vLists).length ∧
      brId1.length = G.n ∧
      (∀ u (hu : u < vLists.length), ∀ v < G.n, brId1.getD v 0 = u + 1 ↔ v ∈ vLists[u]'hu)⌝ *
    Assn.list outAddr (encLists vLists ++ tail) *
    Assn.list brIdA brId1 *
    Assn.list rootsA (vLists.map fun l => l.getD 0 0)

set_option maxHeartbeats 800000 in
theorem rocParseVLists_meets {w : ℕ} {p : Program} {f markValP : ℕ}
    (hp : p.procs[f]? = some (rocParseVLists markValP))
    (hmark : Meets w p markValP ((rocMarkValSpec w).withCost fun x _ => 25 * x.1.length + 15)) :
    Meets w p f ((rocParseVListsSpec w).withCost fun x _ => 80 * (encLists x.2.1).length + 50) := by
  sep_enter ⟨G, vLists, tail⟩ with hne hdisj houtW hrW hw1
  have henc_pos : 1 ≤ (encLists vLists).length := by simp [encLists]
  have hsplit0 : Assn.list outAddr (encLists vLists ++ tail) =
      (outAddr ↦ vLists.length) *
      Assn.list (outAddr + 1) (vLists.flatMap encList) *
      Assn.list (outAddr + (encLists vLists).length) tail := by
    rw [Assn.list_append, encLists, Assn.list_cons]
  sep_apply hsplit0
  sep_step -- pos := outAddr + 1
  sep_for (fun u (st : List ℕ × ℕ × ℕ × ℕ) =>
    let posU := outAddr + 1 + ((vLists.take u).flatMap encList).length
    let remF := ((vLists.drop u).flatMap encList).length
    ⟨[outAddr, vLists.length, brIdA, rootsA, posU, u, st.2.1, st.2.2.1, st.2.2.2],
     u ≤ vLists.length ∧ st.1.length = G.n ∧
       (∀ v < G.n,
         (∀ j (hj : j < u) (hjl : j < vLists.length), v ∈ vLists[j]'hjl → st.1.getD v 0 = j + 1) ∧
         ((∀ j (hj : j < u) (hjl : j < vLists.length), v ∉ vLists[j]'hjl) → st.1.getD v 0 = 0)),
     40 * remF + 25 * (vLists.length - u) + 15,
     [outAddr ↦ vLists.length,
      Assn.list (outAddr + 1) (vLists.flatMap encList),
      Assn.list (outAddr + (encLists vLists).length) tail,
      Assn.list brIdA st.1,
      Assn.list rootsA ((vLists.take u).map (fun l : List ℕ => l.getD 0 0) ++ List.replicate (vLists.length - u) 0)]⟩)
    with ⟨brCur, blenR, r0R, ignR⟩
  · wr_set b := vLists[u]'hhi
    wr_set pLen := ((vLists.take u).flatMap encList).length
    have hsplit_enc := flatMap_encList_split vLists hhi
    have hpre_split : Assn.list (outAddr + 1) (vLists.flatMap encList) =
        Assn.list (outAddr + 1) ((vLists.take u).flatMap encList) *
        ((outAddr + 1 + pLen) ↦ b.length) *
        Assn.list (outAddr + 1 + pLen + 1) b *
        Assn.list (outAddr + 1 + pLen + 1 + b.length) ((vLists.drop (u + 1)).flatMap encList) := by
      conv_lhs => rw [hsplit_enc]
      rw [Assn.list_append, Assn.list_append, Assn.list_cons, List.length_append, List.length_cons,
        show outAddr + 1 + (pLen + (b.length + 1)) = outAddr + 1 + pLen + 1 + b.length by wr_omega]
      simp only [pLen, b, mul_assoc]
    have hb_pos : 0 < b.length := (hne u hhi).1
    have hb_lt : ∀ v ∈ b, v < brCur.length := fun v hv => by
      have := (hne u hhi).2 v hv; wr_omega
    have hdrop_step : ((vLists.drop u).flatMap encList).length =
        1 + b.length + ((vLists.drop (u + 1)).flatMap encList).length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
      simp [encList, b]; wr_omega
    have hpLen_le : 1 + pLen + 1 + b.length ≤ (encLists vLists).length := by
      have h1 : ((vLists.take u).flatMap encList).length + ((vLists.drop u).flatMap encList).length =
          (vLists.flatMap encList).length := by
        rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
      simp only [encLists, List.length_cons]
      wr_omega
    sep_apply hpre_split
    sep_step -- blen := mem[pos]
    sep_step -- pos := pos + 1
    sep_step -- r0 := mem[pos]
    have hrt_idx : u < ((vLists.take u).map (fun l : List ℕ => l.getD 0 0) ++ List.replicate (vLists.length - u) 0).length := by
      simp only [List.length_append, List.length_map, List.length_take, List.length_replicate]; wr_omega
    sep_step -- mem[roots + u] := r0
    sep_step from (b, brCur, u + 1) -- markValP(pos, blen, brId, u + 1)
    sep_step -- pos := pos + blen
    have hrt_upd : ((vLists.take u).map (fun l : List ℕ => l.getD 0 0) ++ List.replicate (vLists.length - u) 0).set u (b[0]'hb_pos) =
        (vLists.take (u + 1)).map (fun l : List ℕ => l.getD 0 0) ++ List.replicate (vLists.length - (u + 1)) 0 := by
      have htk : ((vLists.take u).map (fun l : List ℕ => l.getD 0 0)).length = u := by
        simp only [List.length_map, List.length_take]; wr_omega
      have hrep : List.replicate (vLists.length - u) 0 = 0 :: List.replicate (vLists.length - (u + 1)) 0 := by
        rw [show vLists.length - u = (vLists.length - (u + 1)) + 1 by wr_omega, List.replicate_succ]
      rw [hrep, List.set_append, htk, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl u)),
        Nat.sub_self, List.set_cons_zero, List.take_add_one, List.getElem?_eq_getElem hhi,
        Option.toList_some, List.map_append, List.map_singleton, List.getD_eq_getElem _ _ hb_pos,
        List.append_assoc, List.singleton_append]
    have hpos_u1 : outAddr + 1 + pLen + 1 + b.length =
        outAddr + 1 + ((vLists.take (u + 1)).flatMap encList).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton, List.length_append]
      simp [encList, pLen, b]; wr_omega
    sep_apply hpre_split.symm
    sep_apply (congrArg (Assn.list rootsA) hrt_upd)
    sep_step -- skip
    · intro v hv; refine ⟨fun j hj hjl hvj => ?_, fun hnone => ?_⟩
      · rw [h_2 v (by wr_omega)]
        by_cases hju : j = u
        · subst hju; simp [b, hvj]
        · have hnotb : v ∉ b := fun hvb =>
            Finset.disjoint_left.mp (hdisj j hjl u hhi hju) (List.mem_toFinset.mpr hvj)
              (List.mem_toFinset.mpr hvb)
          simp only [hnotb, ↓reduceIte]
          exact (hinv_2 v hv).1 j (by wr_omega) hjl hvj
      · rw [h_2 v (by wr_omega)]
        have hnotb : v ∉ b := hnone u (Nat.lt_succ_self u) hhi
        simp only [hnotb, ↓reduceIte]
        exact (hinv_2 v hv).2 fun j hj hjl => hnone j (Nat.lt_succ_of_lt hj) hjl
  · have hpos_done : outAddr + 1 + ((vLists.take vLists.length).flatMap encList).length =
        outAddr + (encLists vLists).length := by
      simp [encLists]; wr_omega
    have hrt_done : (vLists.take vLists.length).map (fun l : List ℕ => l.getD 0 0) ++
        List.replicate (vLists.length - vLists.length) 0 = vLists.map fun l => l.getD 0 0 := by
      simp
    rw [hpos_done]
    sep_apply (congrArg (Assn.list rootsA) hrt_done)
    sep_apply hsplit0.symm
    sep_step -- return pos
    intro u hu v hv
    constructor
    · intro heq
      by_contra hnot
      by_cases hex : ∃ j, ∃ hjl : j < vLists.length, v ∈ vLists[j]'hjl
      · obtain ⟨j, hjl, hvj⟩ := hex
        have h1 := (hinv_2 v hv).1 j hjl hjl hvj
        have hju : j = u := by wr_omega
        subst hju; exact hnot hvj
      · push Not at hex
        have h0 := (hinv_2 v hv).2 fun j _ hjl => hex j hjl
        wr_omega
    · intro hmem; exact (hinv_2 v hv).1 u hu hu hmem
  · have hlen := length_encLists_eq vLists
    have hdrop0 : ((vLists.drop 0).flatMap encList).length = (encLists vLists).length - 1 := by
      simp [encLists]
    rw [hdrop0]; push_cast; wr_omega

/-- Run `gfBranchBfsOne` across all `rN` branches in total linear time `O(G.size + rN + 1)`,
packing `Q_0, …, Q_{rN-1}` into `vBuf` and `T_0, …, T_{rN-1}` into `teBuf` with lengths in
`qLens` and `tLens`. -/
wram_def rocRunBranchBfs (bfsP : ℕ)
    (rN, oG, bG, eG, brId, vis, vBuf, teBuf, roots, qLens, tLens, outMeta) {
  vPos := 0
  tePos := 0
  for u in 0 .. rN {
    r0 := mem[roots + u]
    ign := bfsP(oG, bG, eG, brId, vis, vBuf, teBuf, u + 1, r0, vPos, tePos, outMeta)
    nv := mem[outMeta]
    nt := mem[outMeta + 1]
    mem[qLens + u] := nv - vPos
    mem[tLens + u] := nt - tePos
    vPos := nv
    tePos := nt
    skip
  }
  return 0
}

def rocRunBranchBfsSpec (w : ℕ) : Spec (Graph × List (Finset ℕ) × List ℕ × List ℕ) where
  pre := fun (G, Bs, brId, roots) args =>
    ⨆ (oG : ℕ) (bG : ℕ) (eG : ℕ) (brIdA : ℕ) (visA : ℕ) (vBufA : ℕ) (teBufA : ℕ)
      (rootsA : ℕ) (qLensA : ℕ) (tLensA : ℕ) (outMeta : ℕ),
    ⌜args = [Bs.length, oG, bG, eG, brIdA, visA, vBufA, teBufA, rootsA, qLensA, tLensA, outMeta] ∧
      G.IsValid ∧ brId.length = G.n ∧ roots.length = Bs.length ∧
      (∀ u (hu : u < Bs.length),
        Bs[u]'hu ⊆ Finset.range G.n ∧ G.IsConnectedSet ((Bs[u]'hu) : Set ℕ) ∧
        roots.getD u 0 ∈ Bs[u]'hu ∧
        ∀ v < G.n, brId.getD v 0 = u + 1 ↔ v ∈ Bs[u]'hu) ∧
      (∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv)) ∧
      G.n < 2 ^ w ∧ Bs.length + 1 < 2 ^ w ∧ outMeta + 2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Wram.incAssn oG bG eG G *
    Assn.list brIdA brId *
    Assn.list visA (List.replicate G.n 0) *
    Assn.list vBufA (List.replicate G.n 0) *
    Assn.list teBufA (List.replicate G.n 0) *
    Assn.list rootsA roots *
    Assn.list qLensA (List.replicate Bs.length 0) *
    Assn.list tLensA (List.replicate Bs.length 0) *
    Assn.list outMeta [0, 0]
  post := fun (G, Bs, brId, roots) args r =>
    ⨆ (oG : ℕ) (bG : ℕ) (eG : ℕ) (brIdA : ℕ) (visA : ℕ) (vBufA : ℕ) (teBufA : ℕ)
      (rootsA : ℕ) (qLensA : ℕ) (tLensA : ℕ) (outMeta : ℕ)
      (vis1 : List ℕ) (Qs : List (List ℕ)) (Ts : List (List ℕ))
      (vTail : List ℕ) (teTail : List ℕ) (om1 : List ℕ),
    ⌜args = [Bs.length, oG, bG, eG, brIdA, visA, vBufA, teBufA, rootsA, qLensA, tLensA, outMeta] ∧
      r = 0 ∧ vis1.length = G.n ∧ om1.length = 2 ∧
      Qs.length = Bs.length ∧ Ts.length = Bs.length ∧
      Qs.flatten.length + vTail.length = G.n ∧ Ts.flatten.length + teTail.length = G.n ∧
      (∀ u (hu : u < Bs.length),
        (Qs.getD u []).Nodup ∧ (Qs.getD u []).toFinset = Bs[u]'hu ∧
        IsBranchTree G (Bs[u]'hu) (Ts.getD u []))⌝ *
    Wram.incAssn oG bG eG G *
    Assn.list brIdA brId *
    Assn.list visA vis1 *
    Assn.list vBufA (Qs.flatten ++ vTail) *
    Assn.list teBufA (Ts.flatten ++ teTail) *
    Assn.list rootsA roots *
    Assn.list qLensA (Qs.map List.length) *
    Assn.list tLensA (Ts.map List.length) *
    Assn.list outMeta om1

private lemma disjoint_finset_sum_card_le {n : ℕ} (Bs : List (Finset ℕ))
    (hsub : ∀ u (hu : u < Bs.length), Bs[u]'hu ⊆ Finset.range n)
    (hdisj : ∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv)) :
    (Bs.map Finset.card).sum ≤ n := by
  have hgo : ∀ (L : List (Finset ℕ)),
      (∀ B ∈ L, B ⊆ Finset.range n) →
      L.Pairwise Disjoint →
      (L.map Finset.card).sum ≤ (L.foldr (· ∪ ·) (∅ : Finset ℕ)).card ∧
        L.foldr (· ∪ ·) (∅ : Finset ℕ) ⊆ Finset.range n := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons B rest ih =>
      intro hS hP
      rw [List.pairwise_cons] at hP
      obtain ⟨hsum, hsubR⟩ := ih (fun X hX => hS X (List.mem_cons_of_mem _ hX)) hP.2
      have hdisjU : Disjoint B (rest.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]; intro x hxB hxU
        have hmem : ∀ R : List (Finset ℕ), x ∈ R.foldr (· ∪ ·) ∅ → ∃ Y ∈ R, x ∈ Y := by
          intro R; induction R with
          | nil => simp
          | cons Y Ys ihR =>
            intro hx; rw [List.foldr_cons, Finset.mem_union] at hx
            rcases hx with h | h
            · exact ⟨Y, List.mem_cons_self, h⟩
            · obtain ⟨Z, hZ, hxZ⟩ := ihR h; exact ⟨Z, List.mem_cons_of_mem _ hZ, hxZ⟩
        obtain ⟨Y, hY, hxY⟩ := hmem rest hxU
        exact Finset.disjoint_left.mp (hP.1 Y hY) hxB hxY
      refine ⟨?_, Finset.union_subset (hS B List.mem_cons_self) hsubR⟩
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.card_union_of_disjoint hdisjU]
      wr_omega
  have hPw : Bs.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact hdisj i hi j hj (Nat.ne_of_lt hij)
  have h1 := hgo Bs (fun B hB => by obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hB; exact hsub u hu) hPw
  exact le_trans h1.1 ((Finset.card_le_card h1.2).trans (by simp))

private lemma disjoint_finset_sum_deg_le {G : Graph} (hG : G.IsValid) (Bs : List (Finset ℕ))
    (hsub : ∀ u (hu : u < Bs.length), Bs[u]'hu ⊆ Finset.range G.n)
    (hdisj : ∀ u (hu : u < Bs.length) v (hv : v < Bs.length), u ≠ v → Disjoint (Bs[u]'hu) (Bs[v]'hv)) :
    (Bs.map fun B => ∑ v ∈ B, (Wram.incNbrList G v).length).sum ≤ 2 * G.m := by
  have hgo : ∀ (L : List (Finset ℕ)),
      (∀ B ∈ L, B ⊆ Finset.range G.n) →
      L.Pairwise Disjoint →
      (L.map fun B => ∑ v ∈ B, (Wram.incNbrList G v).length).sum =
        ∑ v ∈ L.foldr (· ∪ ·) ∅, (Wram.incNbrList G v).length ∧
      L.foldr (· ∪ ·) ∅ ⊆ Finset.range G.n := by
    intro L; induction L with
    | nil => intro _ _; simp
    | cons B rest ih =>
      intro hS hP
      rw [List.pairwise_cons] at hP
      obtain ⟨hsum, hsubR⟩ := ih (fun X hX => hS X (List.mem_cons_of_mem _ hX)) hP.2
      have hdisjU : Disjoint B (rest.foldr (· ∪ ·) ∅) := by
        rw [Finset.disjoint_left]; intro x hxB hxU
        have hmem : ∀ R : List (Finset ℕ), x ∈ R.foldr (· ∪ ·) ∅ → ∃ Y ∈ R, x ∈ Y := by
          intro R; induction R with
          | nil => simp
          | cons Y Ys ihR =>
            intro hx; rw [List.foldr_cons, Finset.mem_union] at hx
            rcases hx with h | h
            · exact ⟨Y, List.mem_cons_self, h⟩
            · obtain ⟨Z, hZ, hxZ⟩ := ihR h; exact ⟨Z, List.mem_cons_of_mem _ hZ, hxZ⟩
        obtain ⟨Y, hY, hxY⟩ := hmem rest hxU
        exact Finset.disjoint_left.mp (hP.1 Y hY) hxB hxY
      refine ⟨?_, Finset.union_subset (hS B List.mem_cons_self) hsubR⟩
      simp only [List.map_cons, List.sum_cons, List.foldr_cons, Finset.sum_union hdisjU, hsum]
  have hPw : Bs.Pairwise Disjoint := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    exact hdisj i hi j hj (Nat.ne_of_lt hij)
  obtain ⟨heq, hsubU⟩ := hgo Bs
    (fun B hB => by obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hB; exact hsub u hu) hPw
  rw [heq]
  have hle := Finset.sum_le_sum_of_subset (f := fun v => (Wram.incNbrList G v).length) hsubU
  have htot : ∑ v ∈ Finset.range G.n, (Wram.incNbrList G v).length = 2 * G.m := by
    have h1 := Wram.start_incNbrList_eq hG
    have h2 : start (Wram.incNbrList G) G.n =
        ∑ v ∈ Finset.range G.n, (Wram.incNbrList G v).length := by
      unfold start
      rw [← List.sum_toFinset _ List.nodup_range]
      congr 1; ext x; simp
    wr_omega
  wr_omega

set_option maxHeartbeats 1200000 in
theorem rocRunBranchBfs_meets {w : ℕ} {p : Program} {f bfsP : ℕ}
    (hp : p.procs[f]? = some (rocRunBranchBfs bfsP))
    (hbfs : Meets w p bfsP ((gfBranchBfsOneSpec w).withCost fun x _ => gfBranchBfsOneCost x.1 x.2.1)) :
    Meets w p f ((rocRunBranchBfsSpec w).withCost fun x _ =>
      130 * x.1.m + 80 * x.1.n + 150 * x.2.1.length + 60) := by
  sep_enter ⟨G, Bs, brId, roots⟩ with hG hbrLen hrtLen hBs hdisj hnW hrW homW hw1
  let costRem : ℕ → ℕ := fun u =>
    ((Bs.drop u).map fun B => gfBranchBfsOneCost G B + 55).sum
  have hcost0 : costRem 0 ≤ 130 * G.m + 80 * G.n + 135 * Bs.length := by
    have hsum_split : ∀ L : List (Finset ℕ),
        (L.map fun B => gfBranchBfsOneCost G B + 55).sum =
        65 * (L.map fun B => ∑ v ∈ B, (Wram.incNbrList G v).length).sum +
        80 * (L.map Finset.card).sum + 135 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons B rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, gfBranchBfsOneCost] at ih ⊢
        wr_omega
    have hd := disjoint_finset_sum_deg_le hG Bs (fun u hu => (hBs u hu).1) hdisj
    have hc := disjoint_finset_sum_card_le Bs (fun u hu => (hBs u hu).1) hdisj
    dsimp only [costRem]
    rw [List.drop_zero, hsum_split Bs]; wr_omega
  have hcard_tot : (Bs.map Finset.card).sum ≤ G.n :=
    disjoint_finset_sum_card_le Bs (fun u hu => (hBs u hu).1) hdisj
  sep_step -- vPos := 0
  sep_step -- tePos := 0
  have hq0 : Assn.list qLensA (List.replicate Bs.length 0) =
      Assn.list qLensA (([] : List (List ℕ)).map List.length ++ List.replicate (Bs.length - 0) 0) := by simp
  have ht0 : Assn.list tLensA (List.replicate Bs.length 0) =
      Assn.list tLensA (([] : List (List ℕ)).map List.length ++ List.replicate (Bs.length - 0) 0) := by simp
  sep_apply hq0
  sep_apply ht0
  sep_for (fun u (st : List ℕ × List (List ℕ) × List (List ℕ) × List ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let visC := st.1
    let Qs := st.2.1
    let Ts := st.2.2.1
    let omC := st.2.2.2.1
    let vPos := Qs.flatten.length
    let tePos := Ts.flatten.length
    ⟨[Bs.length, oG, bG, eG, brIdA, visA, vBufA, teBufA, rootsA, qLensA, tLensA, outMeta,
      vPos, tePos, u, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2],
     u ≤ Bs.length ∧ visC.length = G.n ∧ omC.length = 2 ∧
       Qs.length = u ∧ Ts.length = u ∧
       vPos = ((Bs.take u).map Finset.card).sum ∧
       tePos ≤ vPos ∧
       (∀ v < G.n, (∀ j (hj : j < u) (hjl : j < Bs.length), v ∉ Bs[j]'hjl) → visC.getD v 0 = 0) ∧
       (∀ j (hj : j < u) (hjl : j < Bs.length),
         (Qs.getD j []).Nodup ∧ (Qs.getD j []).toFinset = Bs[j]'hjl ∧
         IsBranchTree G (Bs[j]'hjl) (Ts.getD j [])),
     costRem u + 10,
     [Wram.incAssn oG bG eG G,
      Assn.list brIdA brId,
      Assn.list visA visC,
      Assn.list vBufA (Qs.flatten ++ List.replicate (G.n - vPos) 0),
      Assn.list teBufA (Ts.flatten ++ List.replicate (G.n - tePos) 0),
      Assn.list rootsA roots,
      Assn.list qLensA (Qs.map List.length ++ List.replicate (Bs.length - u) 0),
      Assn.list tLensA (Ts.map List.length ++ List.replicate (Bs.length - u) 0),
      Assn.list outMeta omC]⟩)
    with ⟨visC, Qs, Ts, omC, r0R, ignR, nvR, ntR⟩
  · wr_set B := Bs[u]'hhi
    wr_set vPos := Qs.flatten.length
    wr_set tePos := Ts.flatten.length
    have hvPos_add : vPos + B.card ≤ G.n := by
      have h1 : ((Bs.take (u + 1)).map Finset.card).sum = vPos + B.card := by
        rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.map_append,
          List.sum_append, List.map_singleton, List.sum_singleton, ← hinv_5]
      have h2 : ((Bs.take (u + 1)).map Finset.card).sum ≤ (Bs.map Finset.card).sum := by
        have hsp := List.take_append_drop (u + 1) Bs
        conv_rhs => rw [← hsp, List.map_append, List.sum_append]
        wr_omega
      wr_omega
    have htePos_add : tePos + B.card ≤ G.n := by wr_omega
    have hvis_B : ∀ v ∈ B, visC.getD v 0 = 0 := fun v hvB =>
      hinv_7 v (Finset.mem_range.mp ((hBs u hhi).1 hvB)) fun j hj hjl hvj =>
        Finset.disjoint_left.mp (hdisj j hjl u hhi (Nat.ne_of_lt hj)) hvj hvB
    have hcost_step : costRem u = gfBranchBfsOneCost G B + 55 + costRem (u + 1) := by
      dsimp only [costRem]
      rw [List.drop_eq_getElem_cons hhi, List.map_cons, List.sum_cons]
    have hvBuf_len : (Qs.flatten ++ List.replicate (G.n - vPos) 0).length = G.n := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    have hteBuf_len : (Ts.flatten ++ List.replicate (G.n - tePos) 0).length = G.n := by
      simp only [List.length_append, List.length_replicate]; wr_omega
    have hBsub : B ⊆ Finset.range G.n := (hBs u hhi).1
    have hBconn : G.IsConnectedSet (B : Set ℕ) := (hBs u hhi).2.1
    have hrt_u : roots[u]'(by wr_omega) ∈ B := by
      have h1 := (hBs u hhi).2.2.1
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at h1
    have hbr_B : ∀ v < G.n, brId.getD v 0 = u + 1 ↔ v ∈ B := (hBs u hhi).2.2.2
    sep_step -- r0 := mem[roots + u]
    sep_step from (G, B, u + 1, roots[u]'(by wr_omega), brId, visC,
        Qs.flatten ++ List.replicate (G.n - vPos) 0,
        Ts.flatten ++ List.replicate (G.n - tePos) 0, vPos, tePos, omC)
      -- bfsP(...)
    sep_step -- nv := mem[outMeta]
    sep_step -- nt := mem[outMeta + 1]
    change nv = vPos + Q.length at hnv; subst hnv
    change nt = tePos + T.length at hnt; subst hnt
    have hql_idx : u < (Qs.map List.length ++ List.replicate (Bs.length - u) 0).length := by
      simp only [List.length_append, List.length_map, List.length_replicate]; wr_omega
    have htl_idx : u < (Ts.map List.length ++ List.replicate (Bs.length - u) 0).length := by
      simp only [List.length_append, List.length_map, List.length_replicate]; wr_omega
    sep_step -- mem[qLens + u] := nv - vPos
    sep_step -- mem[tLens + u] := nt - tePos
    sep_step -- vPos := nv
    sep_step -- tePos := nt
    have hvBuf_upd : (Qs.flatten ++ List.replicate (G.n - vPos) 0).take vPos ++ Q ++
        (Qs.flatten ++ List.replicate (G.n - vPos) 0).drop (vPos + Q.length) =
        (Qs ++ [Q]).flatten ++ List.replicate (G.n - (Qs ++ [Q]).flatten.length) 0 := by
      rw [List.take_left, List.drop_append, List.drop_of_length_le (by dsimp only [vPos]; wr_omega),
        List.nil_append, show vPos + Q.length - Qs.flatten.length = Q.length by dsimp only [vPos]; wr_omega,
        List.drop_replicate, List.flatten_append, List.flatten_singleton, List.length_append,
        show G.n - vPos - Q.length = G.n - (Qs.flatten.length + Q.length) by
          dsimp only [vPos]; wr_omega]
    have hteBuf_upd : (Ts.flatten ++ List.replicate (G.n - tePos) 0).take tePos ++ T ++
        (Ts.flatten ++ List.replicate (G.n - tePos) 0).drop (tePos + T.length) =
        (Ts ++ [T]).flatten ++ List.replicate (G.n - (Ts ++ [T]).flatten.length) 0 := by
      rw [List.take_left, List.drop_append, List.drop_of_length_le (by dsimp only [tePos]; wr_omega),
        List.nil_append, show tePos + T.length - Ts.flatten.length = T.length by dsimp only [tePos]; wr_omega,
        List.drop_replicate, List.flatten_append, List.flatten_singleton, List.length_append,
        show G.n - tePos - T.length = G.n - (Ts.flatten.length + T.length) by
          dsimp only [tePos]; wr_omega]
    have hql_upd : (Qs.map List.length ++ List.replicate (Bs.length - u) 0).set u (vPos + Q.length - vPos) =
        (Qs ++ [Q]).map List.length ++ List.replicate (Bs.length - (u + 1)) 0 := by
      have hlenQ : (Qs.map List.length).length = u := by simp [hinv_3]
      have hrep : List.replicate (Bs.length - u) 0 = 0 :: List.replicate (Bs.length - (u + 1)) 0 := by
        rw [show Bs.length - u = (Bs.length - (u + 1)) + 1 by wr_omega, List.replicate_succ]
      rw [hrep, List.set_append, hlenQ, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl u)),
        Nat.sub_self, List.set_cons_zero, Nat.add_sub_cancel_left, List.map_append,
        List.map_singleton, List.append_assoc, List.singleton_append]
    have htl_upd : (Ts.map List.length ++ List.replicate (Bs.length - u) 0).set u (tePos + T.length - tePos) =
        (Ts ++ [T]).map List.length ++ List.replicate (Bs.length - (u + 1)) 0 := by
      have hlenT : (Ts.map List.length).length = u := by simp [hinv_4]
      have hrep : List.replicate (Bs.length - u) 0 = 0 :: List.replicate (Bs.length - (u + 1)) 0 := by
        rw [show Bs.length - u = (Bs.length - (u + 1)) + 1 by wr_omega, List.replicate_succ]
      rw [hrep, List.set_append, hlenT, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl u)),
        Nat.sub_self, List.set_cons_zero, Nat.add_sub_cancel_left, List.map_append,
        List.map_singleton, List.append_assoc, List.singleton_append]
    have hvPos_u1 : vPos + Q.length = (Qs ++ [Q]).flatten.length := by
      rw [List.flatten_append, List.flatten_singleton, List.length_append]
    have htePos_u1 : tePos + T.length = (Ts ++ [T]).flatten.length := by
      rw [List.flatten_append, List.flatten_singleton, List.length_append]
    have hcard_u1 : (Qs ++ [Q]).flatten.length = ((Bs.take (u + 1)).map Finset.card).sum := by
      rw [← hvPos_u1, h_4, List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hinv_5]
    sep_apply (congrArg (Assn.list vBufA) hvBuf_upd)
    sep_apply (congrArg (Assn.list teBufA) hteBuf_upd)
    sep_apply (congrArg (Assn.list qLensA) hql_upd)
    sep_apply (congrArg (Assn.list tLensA) htl_upd)
    sep_step -- skip
    · intro v hv hnone
      rw [h_8 v hv (hnone u (Nat.lt_succ_self u) hhi)]
      exact hinv_7 v hv fun j hj hjl => hnone j (Nat.lt_succ_of_lt hj) hjl
    · intro j hj hjl
      by_cases hju : j = u
      · subst hju
        have hgQ : (Qs ++ [Q]).getD j [] = Q := by
          rw [List.getD_append_right _ _ _ _ (by wr_omega), hinv_3, Nat.sub_self, List.getD_cons_zero]
        have hgT : (Ts ++ [T]).getD j [] = T := by
          rw [List.getD_append_right _ _ _ _ (by wr_omega), hinv_4, Nat.sub_self, List.getD_cons_zero]
        rw [hgQ, hgT]; exact ⟨h_2, h_3, h_5⟩
      · have hgQ : (Qs ++ [Q]).getD j [] = Qs.getD j [] :=
          List.getD_append _ _ _ _ (by wr_omega)
        have hgT : (Ts ++ [T]).getD j [] = Ts.getD j [] :=
          List.getD_append _ _ _ _ (by wr_omega)
        rw [hgQ, hgT]; exact hinv_8 j (by wr_omega) hjl
  · have hql_done : Qs.map List.length ++ List.replicate (Bs.length - Bs.length) 0 = Qs.map List.length := by simp
    have htl_done : Ts.map List.length ++ List.replicate (Bs.length - Bs.length) 0 = Ts.map List.length := by simp
    have hq_le : Qs.flatten.length ≤ G.n := by rw [hinv_5, List.take_length]; exact hcard_tot
    sep_apply (congrArg (Assn.list qLensA) hql_done)
    sep_apply (congrArg (Assn.list tLensA) htl_done)
    sep_step -- return 0
    exact fun u hu => hinv_8 u hu hu

/-- Emit `RowWitness.encode W` at `dst` from the packed BFS arrays `(vBuf, qLens, teBuf, tLens)`,
the `encLists eLists` slice at `eListsPtr`, and the back-maps `origV` and `origE`. -/
wram_def rocEmitWitness (mapCopyP : ℕ)
    (rN, rE, eListsPtr, origV, origE, vBuf, teBuf, qLens, tLens, dst) {
  mem[dst] := rN
  cur := dst + 1
  vPos := 0
  for u in 0 .. rN {
    ql := mem[qLens + u]
    mem[cur] := ql
    cur := cur + 1
    ign := mapCopyP(vBuf + vPos, cur, ql, origV)
    vPos := vPos + ql
    cur := cur + ql
    skip
  }
  mem[cur] := rN
  cur := cur + 1
  tPos := 0
  for u in 0 .. rN {
    tl := mem[tLens + u]
    mem[cur] := tl
    cur := cur + 1
    ign := mapCopyP(teBuf + tPos, cur, tl, origE)
    tPos := tPos + tl
    cur := cur + tl
    skip
  }
  mem[cur] := rE
  cur := cur + 1
  ePos := eListsPtr + 1
  for j in 0 .. rE {
    el := mem[ePos]
    eid := mem[ePos + 1]
    oe := mem[origE + eid]
    mem[cur] := oe
    cur := cur + 1
    ePos := ePos + 1 + el
    skip
  }
  return cur
}

def rocEmitWitnessSpec (w : ℕ) :
    Spec (List (List ℕ) × List (List ℕ) × List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (Qs, Ts, eLists, origV, origE, vTail, teTail, cap) args =>
    ⨆ (ePtr : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vBufA : ℕ) (teBufA : ℕ)
      (qLensA : ℕ) (tLensA : ℕ) (dst : ℕ),
    let W : RowWitness :=
      { branches := Qs.map (List.map fun v => origV.getD v 0)
        branchTrees := Ts.map (List.map fun e => origE.getD e 0)
        joinEdges := (eLists.map fun l => l.getD 0 0).map fun e => origE.getD e 0 }
    ⌜args = [Qs.length, eLists.length, ePtr, ovPtr, oePtr, vBufA, teBufA, qLensA, tLensA, dst] ∧
      Ts.length = Qs.length ∧
      (∀ v ∈ Qs.flatten, v < origV.length) ∧
      (∀ e ∈ Ts.flatten, e < origE.length) ∧
      (∀ j (hj : j < eLists.length), ∃ hpos : 0 < (eLists[j]'hj).length,
        (eLists[j]'hj)[0]'hpos < origE.length) ∧
      W.encode.length ≤ cap ∧
      ePtr + (encLists eLists).length < 2 ^ w ∧
      vBufA + (Qs.flatten ++ vTail).length < 2 ^ w ∧
      teBufA + (Ts.flatten ++ teTail).length < 2 ^ w ∧
      dst + cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list ePtr (encLists eLists) *
    Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.list vBufA (Qs.flatten ++ vTail) *
    Assn.list teBufA (Ts.flatten ++ teTail) *
    Assn.list qLensA (Qs.map List.length) *
    Assn.list tLensA (Ts.map List.length) *
    Assn.free dst cap
  post := fun (Qs, Ts, eLists, origV, origE, vTail, teTail, cap) args r =>
    ⨆ (ePtr : ℕ) (ovPtr : ℕ) (oePtr : ℕ) (vBufA : ℕ) (teBufA : ℕ)
      (qLensA : ℕ) (tLensA : ℕ) (dst : ℕ),
    let W : RowWitness :=
      { branches := Qs.map (List.map fun v => origV.getD v 0)
        branchTrees := Ts.map (List.map fun e => origE.getD e 0)
        joinEdges := (eLists.map fun l => l.getD 0 0).map fun e => origE.getD e 0 }
    ⌜args = [Qs.length, eLists.length, ePtr, ovPtr, oePtr, vBufA, teBufA, qLensA, tLensA, dst] ∧
      r = dst + W.encode.length⌝ *
    Assn.list ePtr (encLists eLists) *
    Assn.list ovPtr origV * Assn.list oePtr origE *
    Assn.list vBufA (Qs.flatten ++ vTail) *
    Assn.list teBufA (Ts.flatten ++ teTail) *
    Assn.list qLensA (Qs.map List.length) *
    Assn.list tLensA (Ts.map List.length) *
    Assn.list dst W.encode *
    Assn.free (dst + W.encode.length) (cap - W.encode.length)

set_option maxHeartbeats 1200000 in
theorem rocEmitWitness_meets {w : ℕ} {p : Program} {f mapCopyP : ℕ}
    (hp : p.procs[f]? = some (rocEmitWitness mapCopyP))
    (hmap : Meets w p mapCopyP ((rocMapCopySpec w).withCost fun x _ => 30 * x.1.length + 15)) :
    Meets w p f ((rocEmitWitnessSpec w).withCost fun x _ =>
      140 * (x.1.flatten.length + x.2.1.flatten.length + x.1.length + x.2.2.1.length) + 250) := by
  sep_enter ⟨Qs, Ts, eLists, origV, origE, vTail, teTail, cap⟩
    with hTlen hQlt hTlt hElt hcap heW hvW htW hdstW hw1
  wr_set fV : ℕ → ℕ := fun v => origV.getD v 0
  wr_set fE : ℕ → ℕ := fun e => origE.getD e 0
  wr_set brL := Qs.map (List.map fV)
  wr_set trL := Ts.map (List.map fE)
  wr_set jL := (eLists.map fun l => l.getD 0 0).map fE
  wr_set W : RowWitness := { branches := brL, branchTrees := trL, joinEdges := jL }
  have hW_enc : W.encode = encLists brL ++ encLists trL ++ encList jL := rfl
  have hW_len : W.encode.length = (encLists brL).length + (encLists trL).length + (encList jL).length := by
    rw [hW_enc, List.length_append, List.length_append]
  have hcap_pos : 1 ≤ cap := by
    have : 0 < (encLists brL).length := by simp [encLists]
    wr_omega
  have hfree0 : Assn.free dst cap =
      (dst ↦ 0) * Assn.free (dst + 1) (cap - 1) := by
    conv_lhs => rw [show cap = (cap - 1) + 1 by wr_omega, Assn.free_succ]
  sep_apply hfree0
  sep_step -- mem[dst] := rN
  sep_step -- cur := dst + 1
  sep_step -- vPos := 0
  have hloop1_0 : Assn.free (dst + 1) (cap - 1) =
      Assn.list (dst + 1) ((brL.take 0).flatMap encList) *
      Assn.free (dst + 1 + ((brL.take 0).flatMap encList).length)
        (cap - (1 + ((brL.take 0).flatMap encList).length)) := by simp
  sep_apply hloop1_0
  -- initial output length fits in `cap`
  have hcap1_0 : 1 + ((brL.take 0).flatMap encList).length ≤ cap := by
    simpa using hcap_pos
  -- Loop 1: emit `brL.flatMap encList`
  sep_for (fun u (st : ℕ × ℕ) =>
    let vPos := (Qs.take u).flatten.length
    let outP := ((brL.take u).flatMap encList).length
    let remV := (Qs.drop u).flatten.length
    ⟨[Qs.length, eLists.length, ePtr, ovPtr, oePtr, vBufA, teBufA, qLensA, tLensA, dst,
      dst + 1 + outP, vPos, u, st.1, st.2, 0, 0, 0, 0, 0, 0, 0],
     u ≤ Qs.length ∧ 1 + outP ≤ cap,
     35 * remV + 55 * (Qs.length - u) + 35 * Ts.flatten.length + 65 * Ts.length + 45 * eLists.length + 110,
     [Assn.list ePtr (encLists eLists),
      Assn.list ovPtr origV, Assn.list oePtr origE,
      Assn.list vBufA (Qs.flatten ++ vTail),
      Assn.list teBufA (Ts.flatten ++ teTail),
      Assn.list qLensA (Qs.map List.length),
      Assn.list tLensA (Ts.map List.length),
      dst ↦ Qs.length,
      Assn.list (dst + 1) ((brL.take u).flatMap encList),
      Assn.free (dst + 1 + outP) (cap - (1 + outP))]⟩)
    with ⟨qlR, ign1R⟩
  · wr_set q := Qs[u]'hhi
    wr_set vPos := (Qs.take u).flatten.length
    wr_set outP := ((brL.take u).flatMap encList).length
    have hspQ : Qs.flatten = (Qs.take u).flatten ++ q ++ (Qs.drop (u + 1)).flatten := by
      have h1 : Qs = Qs.take u ++ q :: Qs.drop (u + 1) := by
        rw [← List.drop_eq_getElem_cons hhi, List.take_append_drop]
      conv_lhs => rw [h1]
      simp [List.flatten_append, List.append_assoc]
    have hvPos_le : vPos + q.length ≤ (Qs.flatten ++ vTail).length := by
      rw [hspQ]; simp only [List.length_append, vPos]; wr_omega
    have hv_split : Assn.list vBufA (Qs.flatten ++ vTail) =
        Assn.list vBufA (Qs.take u).flatten *
        Assn.list (vBufA + vPos) q *
        Assn.list (vBufA + vPos + q.length) ((Qs.drop (u + 1)).flatten ++ vTail) := by
      conv_lhs => rw [hspQ, List.append_assoc, List.append_assoc, Assn.list_append, Assn.list_append]
      rw [← mul_assoc]
    have hq_lt : ∀ v ∈ q, v < origV.length := fun v hv =>
      hQlt v (List.mem_flatten.mpr ⟨q, List.getElem_mem hhi, hv⟩)
    have hbr_u : brL[u]'(by simp [brL, hhi]) = q.map fV := by simp [brL, q]
    have hout_u1 : ((brL.take (u + 1)).flatMap encList).length = outP + 1 + q.length := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [brL, hhi]), Option.toList_some,
        List.flatMap_append, List.flatMap_singleton, List.length_append, hbr_u]
      simp [encList, outP]; wr_omega
    have hout_le_cap : 1 + (outP + 1 + q.length) ≤ cap := by
      have h1 : ((brL.take (u + 1)).flatMap encList).length ≤ (brL.flatMap encList).length := by
        conv_rhs => rw [← List.take_append_drop (u + 1) brL, List.flatMap_append, List.length_append]
        wr_omega
      have h2 : 1 + (brL.flatMap encList).length = (encLists brL).length := by simp [encLists]; wr_omega
      wr_omega
    have hfree_step : Assn.free (dst + 1 + outP) (cap - (1 + outP)) =
        ((dst + 1 + outP) ↦ 0) *
        Assn.list (dst + 1 + outP + 1) (List.replicate q.length 0) *
        Assn.free (dst + 1 + outP + 1 + q.length) (cap - (1 + (outP + 1 + q.length))) := by
      conv_lhs => rw [show cap - (1 + outP) = (q.length + (cap - (1 + (outP + 1 + q.length)))) + 1 by wr_omega,
        Assn.free_succ, Assn.free_add', Assn.free, ← mul_assoc]
    have hremV_step : (Qs.drop u).flatten.length = q.length + (Qs.drop (u + 1)).flatten.length := by
      rw [List.drop_eq_getElem_cons hhi, List.flatten_cons, List.length_append]
    sep_apply hv_split
    sep_apply hfree_step
    sep_step -- ql := mem[qLens + u]
    have hql_eq : ql = q.length := by simpa [q] using hql
    subst hql_eq
    sep_step -- mem[cur] := ql
    sep_step -- cur := cur + 1
    sep_step from (q, List.replicate q.length 0, origV) -- mapCopyP
    sep_step -- vPos := vPos + ql
    sep_step -- cur := cur + ql
    have hbr_re : Assn.list (dst + 1) ((brL.take u).flatMap encList) *
        ((dst + 1 + outP) ↦ q.length) * Assn.list (dst + 1 + outP + 1) (q.map fV) =
        Assn.list (dst + 1) ((brL.take (u + 1)).flatMap encList) := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [brL, hhi]), Option.toList_some,
        List.flatMap_append, List.flatMap_singleton, hbr_u, Assn.list_append]
      change _ = Assn.list (dst + 1) ((brL.take u).flatMap encList) *
        Assn.list (dst + 1 + outP) ((q.map fV).length :: q.map fV)
      rw [List.length_map, Assn.list_cons, mul_assoc]
    sep_apply hv_split.symm
    sep_apply hbr_re
    have hvPos_u1 : vPos + q.length = (Qs.take (u + 1)).flatten.length := by
      rw [← take_flatten_succ Qs hhi, List.length_append]
    sep_step -- skip
  · -- After loop 1: `u = Qs.length`, emit `trL`!
    have hbr_done : (dst ↦ Qs.length) * Assn.list (dst + 1) ((brL.take Qs.length).flatMap encList) =
        Assn.list dst (encLists brL) := by
      have : brL.take Qs.length = brL := by simp [brL]
      rw [this]; simp [encLists, brL, Assn.list_cons]
    have hout1_len : 1 + ((brL.take Qs.length).flatMap encList).length = (encLists brL).length := by
      have : brL.take Qs.length = brL := by simp [brL]
      rw [this]; simp [encLists]; wr_omega
    sep_apply hbr_done
    have hpos1 : (encLists brL).length + 1 ≤ cap := by
      have : 0 < (encLists trL).length := by simp [encLists]
      wr_omega
    have hfree1 : Assn.free (dst + (encLists brL).length) (cap - (encLists brL).length) =
        ((dst + (encLists brL).length) ↦ 0) *
        Assn.free (dst + (encLists brL).length + 1) (cap - ((encLists brL).length + 1)) := by
      conv_lhs => rw [show cap - (encLists brL).length = (cap - ((encLists brL).length + 1)) + 1 by wr_omega,
        Assn.free_succ]
    rw [show dst + 1 + ((brL.take Qs.length).flatMap encList).length = dst + (encLists brL).length by wr_omega,
      show cap - (1 + ((brL.take Qs.length).flatMap encList).length) = cap - (encLists brL).length by wr_omega]
    sep_apply hfree1
    sep_step -- mem[cur] := rN
    sep_step -- cur := cur + 1
    sep_step -- tPos := 0
    -- Loop 2: emit `trL.flatMap encList` (reuses register 12 for loop var `u` and 14 for `ign`)
    wr_set p1 := (encLists brL).length
    have hloop2_0 : Assn.free (dst + p1 + 1) (cap - (p1 + 1)) =
        Assn.list (dst + p1 + 1) ((trL.take 0).flatMap encList) *
        Assn.free (dst + p1 + 1 + ((trL.take 0).flatMap encList).length)
          (cap - (p1 + 1 + ((trL.take 0).flatMap encList).length)) := by simp
    sep_apply hloop2_0
    -- initial output length for loop 2 fits in `cap`
    have hcap2_0 : p1 + 1 + ((trL.take 0).flatMap encList).length ≤ cap := by
      simpa [p1] using hpos1
    sep_for (fun u (st : ℕ × ℕ) =>
      let tPos := (Ts.take u).flatten.length
      let outP := ((trL.take u).flatMap encList).length
      let remT := (Ts.drop u).flatten.length
      ⟨[Qs.length, eLists.length, ePtr, ovPtr, oePtr, vBufA, teBufA, qLensA, tLensA, dst,
        dst + p1 + 1 + outP, (Qs.take Qs.length).flatten.length, u, qlR, st.2, tPos, st.1, 0, 0, 0, 0, 0],
       u ≤ Ts.length ∧ p1 + 1 + outP ≤ cap,
       35 * remT + 55 * (Ts.length - u) + 45 * eLists.length + 60,
       [Assn.list ePtr (encLists eLists),
        Assn.list ovPtr origV, Assn.list oePtr origE,
        Assn.list vBufA (Qs.flatten ++ vTail),
        Assn.list teBufA (Ts.flatten ++ teTail),
        Assn.list qLensA (Qs.map List.length),
        Assn.list tLensA (Ts.map List.length),
        Assn.list dst (encLists brL),
        (dst + p1) ↦ Ts.length,
        Assn.list (dst + p1 + 1) ((trL.take u).flatMap encList),
        Assn.free (dst + p1 + 1 + outP) (cap - (p1 + 1 + outP))]⟩)
      with ⟨tlR, ign2R⟩
    · have huT : u < Ts.length := by wr_omega
      wr_set t := Ts[u]'huT
      wr_set tPos := (Ts.take u).flatten.length
      wr_set outP := ((trL.take u).flatMap encList).length
      have hspT : Ts.flatten = (Ts.take u).flatten ++ t ++ (Ts.drop (u + 1)).flatten := by
        have h1 : Ts = Ts.take u ++ t :: Ts.drop (u + 1) := by
          rw [← List.drop_eq_getElem_cons huT, List.take_append_drop]
        conv_lhs => rw [h1]
        simp [List.flatten_append, List.append_assoc]
      have htPos_le : tPos + t.length ≤ (Ts.flatten ++ teTail).length := by
        rw [hspT]; simp only [List.length_append, tPos]; wr_omega
      have ht_split : Assn.list teBufA (Ts.flatten ++ teTail) =
          Assn.list teBufA (Ts.take u).flatten *
          Assn.list (teBufA + tPos) t *
          Assn.list (teBufA + tPos + t.length) ((Ts.drop (u + 1)).flatten ++ teTail) := by
        conv_lhs => rw [hspT, List.append_assoc, List.append_assoc, Assn.list_append, Assn.list_append]
        rw [← mul_assoc]
      have ht_lt : ∀ e ∈ t, e < origE.length := fun e he =>
        hTlt e (List.mem_flatten.mpr ⟨t, List.getElem_mem huT, he⟩)
      have htr_u : trL[u]'(by simp [trL, huT]) = t.map fE := by simp [trL, t]
      have hout_u1 : ((trL.take (u + 1)).flatMap encList).length = outP + 1 + t.length := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [trL, huT]), Option.toList_some,
          List.flatMap_append, List.flatMap_singleton, List.length_append, htr_u]
        simp [encList, outP]; wr_omega
      have hout_le_cap : p1 + 1 + (outP + 1 + t.length) ≤ cap := by
        have h1 : ((trL.take (u + 1)).flatMap encList).length ≤ (trL.flatMap encList).length := by
          conv_rhs => rw [← List.take_append_drop (u + 1) trL, List.flatMap_append, List.length_append]
          wr_omega
        have h2 : 1 + (trL.flatMap encList).length = (encLists trL).length := by simp [encLists]; wr_omega
        wr_omega
      have hfree_step : Assn.free (dst + p1 + 1 + outP) (cap - (p1 + 1 + outP)) =
          ((dst + p1 + 1 + outP) ↦ 0) *
          Assn.list (dst + p1 + 1 + outP + 1) (List.replicate t.length 0) *
          Assn.free (dst + p1 + 1 + outP + 1 + t.length) (cap - (p1 + 1 + (outP + 1 + t.length))) := by
        conv_lhs => rw [show cap - (p1 + 1 + outP) = (t.length + (cap - (p1 + 1 + (outP + 1 + t.length)))) + 1 by wr_omega,
          Assn.free_succ, Assn.free_add', Assn.free, ← mul_assoc]
      have hremT_step : (Ts.drop u).flatten.length = t.length + (Ts.drop (u + 1)).flatten.length := by
        rw [List.drop_eq_getElem_cons huT, List.flatten_cons, List.length_append]
      sep_apply ht_split
      sep_apply hfree_step
      sep_step -- tl := mem[tLens + u]
      have htl_eq : tl = t.length := by simpa [t] using htl
      subst htl_eq
      sep_step -- mem[cur] := tl
      sep_step -- cur := cur + 1
      sep_step from (t, List.replicate t.length 0, origE) -- mapCopyP
      sep_step -- tPos := tPos + tl
      sep_step -- cur := cur + tl
      have htr_re : Assn.list (dst + p1 + 1) ((trL.take u).flatMap encList) *
          ((dst + p1 + 1 + outP) ↦ t.length) * Assn.list (dst + p1 + 1 + outP + 1) (t.map fE) =
          Assn.list (dst + p1 + 1) ((trL.take (u + 1)).flatMap encList) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [trL, huT]), Option.toList_some,
          List.flatMap_append, List.flatMap_singleton, htr_u, Assn.list_append]
        change _ = Assn.list (dst + p1 + 1) ((trL.take u).flatMap encList) *
          Assn.list (dst + p1 + 1 + outP) ((t.map fE).length :: t.map fE)
        rw [List.length_map, Assn.list_cons, mul_assoc]
      sep_apply ht_split.symm
      sep_apply htr_re
      have htPos_u1 : tPos + t.length = (Ts.take (u + 1)).flatten.length := by
        rw [← take_flatten_succ Ts huT, List.length_append]
      sep_step -- skip
    · -- After loop 2: emit `encList jL`!
      have htr_done : Assn.list dst (encLists brL) * ((dst + p1) ↦ Ts.length) *
          Assn.list (dst + p1 + 1) ((trL.take Qs.length).flatMap encList) =
          Assn.list dst (encLists brL ++ encLists trL) := by
        have : trL.take Qs.length = trL := by simp [trL, ← hTlen]
        rw [this, Assn.list_append]
        simp [encLists, trL, Assn.list_cons, p1, mul_assoc]
      have hout2_len : p1 + 1 + ((trL.take Qs.length).flatMap encList).length =
          (encLists brL ++ encLists trL).length := by
        have : trL.take Qs.length = trL := by simp [trL, ← hTlen]
        rw [this, List.length_append]; simp [encLists, p1]; wr_omega
      wr_set p2 := (encLists brL ++ encLists trL).length
      sep_apply htr_done
      rw [show dst + p1 + 1 + ((trL.take Qs.length).flatMap encList).length = dst + p2 by wr_omega,
        show cap - (p1 + 1 + ((trL.take Qs.length).flatMap encList).length) = cap - p2 by wr_omega]
      have hW2 : W.encode.length = p2 + 1 + eLists.length := by
        simp [W, RowWitness.encode, encList, p2, jL]; wr_omega
      have hfree2 : Assn.free (dst + p2) (cap - p2) =
          ((dst + p2) ↦ 0) * Assn.list (dst + p2 + 1) (List.replicate eLists.length 0) *
          Assn.free (dst + W.encode.length) (cap - W.encode.length) := by
        conv_lhs => rw [show cap - p2 = (eLists.length + (cap - W.encode.length)) + 1 by wr_omega,
          Assn.free_succ, Assn.free_add', Assn.free, ← mul_assoc]
        congr 2; wr_omega
      have he_split0 : Assn.list ePtr (encLists eLists) =
          (ePtr ↦ eLists.length) * Assn.list (ePtr + 1) (eLists.flatMap encList) := by
        simp [encLists, Assn.list_cons]
      have he_pos : 1 ≤ (encLists eLists).length := by simp [encLists]
      sep_apply hfree2
      sep_apply he_split0
      sep_step -- mem[cur] := rE
      sep_step -- cur := cur + 1
      sep_step -- ePos := eListsPtr + 1
      have hloop3_0 : Assn.list (dst + p2 + 1) (List.replicate eLists.length 0) =
          Assn.list (dst + p2 + 1) (jL.take 0 ++ List.replicate (eLists.length - 0) 0) := by simp
      sep_apply hloop3_0
      -- Loop 3: emit `jL`
      sep_for (fun j (st : ℕ × ℕ × ℕ) =>
        let ePosJ := ePtr + 1 + ((eLists.take j).flatMap encList).length
        ⟨[Qs.length, eLists.length, ePtr, ovPtr, oePtr, vBufA, teBufA, qLensA, tLensA, dst,
          dst + p2 + 1 + j, (Qs.take Qs.length).flatten.length, Qs.length, qlR, ign2R,
          (Ts.take Qs.length).flatten.length, tlR, ePosJ, j, st.1, st.2.1, st.2.2],
         j ≤ eLists.length,
         35 * (eLists.length - j) + 15,
         [ePtr ↦ eLists.length,
          Assn.list (ePtr + 1) (eLists.flatMap encList),
          Assn.list ovPtr origV, Assn.list oePtr origE,
          Assn.list vBufA (Qs.flatten ++ vTail),
          Assn.list teBufA (Ts.flatten ++ teTail),
          Assn.list qLensA (Qs.map List.length),
          Assn.list tLensA (Ts.map List.length),
          Assn.list dst (encLists brL ++ encLists trL),
          (dst + p2) ↦ eLists.length,
          Assn.list (dst + p2 + 1) (jL.take j ++ List.replicate (eLists.length - j) 0),
          Assn.free (dst + W.encode.length) (cap - W.encode.length)]⟩)
        with ⟨elR, eidR, oeR⟩
      · wr_set el := eLists[j]'hhi
        wr_set epLen := ((eLists.take j).flatMap encList).length
        have hsplit_e := flatMap_encList_split eLists hhi
        have he_step : Assn.list (ePtr + 1) (eLists.flatMap encList) =
            Assn.list (ePtr + 1) ((eLists.take j).flatMap encList) *
            ((ePtr + 1 + epLen) ↦ el.length) *
            Assn.list (ePtr + 1 + epLen + 1) el *
            Assn.list (ePtr + 1 + epLen + 1 + el.length) ((eLists.drop (j + 1)).flatMap encList) := by
          conv_lhs => rw [hsplit_e]
          rw [Assn.list_append, Assn.list_append, Assn.list_cons, List.length_append, List.length_cons,
            show ePtr + 1 + (epLen + (el.length + 1)) = ePtr + 1 + epLen + 1 + el.length by wr_omega]
          simp only [epLen, el, mul_assoc]
        have hep_le : 1 + epLen + 1 + el.length ≤ (encLists eLists).length := by
          have h1 : ((eLists.take j).flatMap encList).length + ((eLists.drop j).flatMap encList).length =
              (eLists.flatMap encList).length := by
            rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
          have h2 : ((eLists.drop j).flatMap encList).length =
              1 + el.length + ((eLists.drop (j + 1)).flatMap encList).length := by
            rw [List.drop_eq_getElem_cons hhi, List.flatMap_cons, List.length_append]
            simp [encList, el]; wr_omega
          simp only [encLists, List.length_cons]; wr_omega
        obtain ⟨hel_pos, heid_lt⟩ := hElt j hhi
        have hj_idx : j < (jL.take j ++ List.replicate (eLists.length - j) 0).length := by
          simp only [List.length_append, List.length_take, List.length_replicate, jL, List.length_map]
          wr_omega
        sep_apply he_step
        sep_step -- el := mem[ePos]
        sep_step -- eid := mem[ePos + 1]
        sep_step -- oe := mem[origE + eid]
        sep_step -- mem[cur] := oe
        sep_step -- cur := cur + 1
        sep_step -- ePos := ePos + 1 + el
        have hj_upd : (jL.take j ++ List.replicate (eLists.length - j) 0).set j (origE[el[0]'hel_pos]'heid_lt) =
            jL.take (j + 1) ++ List.replicate (eLists.length - (j + 1)) 0 := by
          have htk : (jL.take j).length = j := by rw [List.length_take]; simp [jL]; wr_omega
          have hrep : List.replicate (eLists.length - j) 0 = 0 :: List.replicate (eLists.length - (j + 1)) 0 := by
            rw [show eLists.length - j = (eLists.length - (j + 1)) + 1 by wr_omega, List.replicate_succ]
          have hj_get : jL[j]'(by simp [jL, hhi]) = origE[el[0]'hel_pos]'heid_lt := by
            simp only [jL, List.getElem_map, fE]
            rw [List.getD_eq_getElem _ _ hel_pos, List.getD_eq_getElem _ _ heid_lt]
          rw [hrep, List.set_append, htk, ite_eq_right_iff.mpr (fun h => absurd h (lt_irrefl j)),
            Nat.sub_self, List.set_cons_zero, List.take_add_one,
            List.getElem?_eq_getElem (by simp [jL, hhi]), Option.toList_some, hj_get,
            List.append_assoc, List.singleton_append]
        have hep_u1 : ePtr + 1 + epLen + 1 + el.length =
            ePtr + 1 + ((eLists.take (j + 1)).flatMap encList).length := by
          rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some, List.flatMap_append,
            List.flatMap_singleton, List.length_append]
          simp [encList, epLen, el]; wr_omega
        sep_apply he_step.symm
        sep_apply (congrArg (Assn.list (dst + p2 + 1)) hj_upd)
        sep_step -- skip
      · -- After loop 3: return cur!
        have hj_done : jL.take eLists.length ++ List.replicate (eLists.length - eLists.length) 0 = jL := by
          simp [jL]
        sep_apply (congrArg (Assn.list (dst + p2 + 1)) hj_done)
        have hW_re : Assn.list dst (encLists brL ++ encLists trL) *
            ((dst + p2) ↦ eLists.length) * Assn.list (dst + p2 + 1) jL =
            Assn.list dst W.encode := by
          conv_rhs => rw [hW_enc, Assn.list_append]
          change _ = Assn.list dst (encLists brL ++ encLists trL) *
            Assn.list (dst + p2) (jL.length :: jL)
          rw [Assn.list_cons, mul_assoc]; simp [jL]
        sep_apply hW_re
        sep_apply he_split0.symm
        sep_step -- return cur
        change dst + p2 + 1 + eLists.length = dst + W.encode.length
        wr_omega
    · simp only [List.drop_zero]; push_cast; wr_omega
  · simp only [List.drop_zero]; push_cast; wr_omega

/-! ## Section 3: Bundled helper module `rocRowPrepMod` -/

/-- Linkable deterministic module bundling the labelled-TD and BFS-witness helper routines.
Calls `WordRAM.Std.copy` (from `arrayMod`) and `gfBranchBfsOne`. -/
def rocRowPrepMod : Module String :=
  ⟨[("rocMarkVal", fun _ => rocMarkVal),
    ("rocMapCopy", fun _ => rocMapCopy),
    ("rocBuildNewId", fun _ => rocBuildNewId),
    ("rocBuildVLabel", fun _ => rocBuildVLabel),
    ("rocUnpackMappedTD", fun idx => rocUnpackMappedTD (idx "rocMapCopy") (idx "copy")),
    ("rocParseVLists", fun idx => rocParseVLists (idx "rocMarkVal")),
    ("gfBranchBfsOne", fun _ => gfBranchBfsOne),
    ("rocRunBranchBfs", fun idx => rocRunBranchBfs (idx "gfBranchBfsOne")),
    ("rocEmitWitness", fun idx => rocEmitWitness (idx "rocMapCopy"))]⟩

theorem rocRowPrepMod_noRand : rocRowPrepMod.NoRand := by
  unfold rocRowPrepMod; wram_no_rand

end MinorDecomp
