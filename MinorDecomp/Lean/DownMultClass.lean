module

public import MinorDecomp.Lean.DownMultRefine
import MinorDecomp.Wram.FastArithHook

/-!
# The classes of a list of hyperedges by vertex set (Lemma 9.4)

Lemma 9.4 (`lem:algdownwlsemiconmult`) puts the hyperedges `A[0], …, A[n - 1]` into classes by
their vertex sets. `muCls` does this in `O(K + n + ∑ |V(A[i])|)` steps, where `2K` is the length of
the buffer of pairs and `K ≥ ∑ |V(A[i])|`. It numbers the vertices of the hyperedges (`muNum`),
builds the buckets of the numbers (`adjBuild`), refines by the buckets (`muRefine`), and clears the
numbering (`hgClearMarks`).

The bucket of the number `u` lists the indices `i` with the vertex numbered `u` in `A[i]`
(`mem_adjOf_numPairs_iff`), each at most once (`nodup_adjOf_numPairs`). So two indices lie in the
same buckets exactly when their hyperedges have the same vertex set (`same_buckets_iff`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The buckets of the numbering -/

lemma adjOf_append (E F : List (ℕ × ℕ)) (u : ℕ) : adjOf (E ++ F) u = adjOf E u ++ adjOf F u := by
  simp [adjOf, List.filter_append]

/-- The bucket of `u` in one block: the index `i` once for each slot with the number `u`. -/
lemma adjOf_numBlk (S : HGState) (vm slots : List ℕ) (i u : ℕ) :
    adjOf (numBlk S vm slots i) u =
      (slots.filter fun s => vm.getD (S.incV.getD s 0) 0 - 1 = u).map fun _ => i := by
  induction slots with
  | nil => rfl
  | cons s ss ih =>
    simp only [numBlk, adjOf, List.map_cons, List.filter_cons] at ih ⊢
    split_ifs <;> simp_all

lemma mem_adjOf_numPairs_iff (S : HGState) (vm A : List ℕ) (n u i : ℕ) :
    i ∈ adjOf (numPairs S vm A n) u ↔
      i < n ∧ ∃ s ∈ S.eSlots (A.getD i 0), vm.getD (S.incV.getD s 0) 0 - 1 = u := by
  induction n with
  | zero => simp [numPairs, adjOf]
  | succ n ih =>
    rw [numPairs_succ, adjOf_append, List.mem_append, ih, adjOf_numBlk]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨hi, s, hs, hsu⟩ | ⟨s, ⟨hs, hsu⟩, rfl⟩)
      · exact ⟨by wr_omega, s, hs, hsu⟩
      · exact ⟨by wr_omega, s, hs, hsu⟩
    · rintro ⟨hi, s, hs, hsu⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨hi, s, hs, hsu⟩
      · exact Or.inr ⟨s, ⟨hs, hsu⟩, rfl⟩

/-- The facts of a numbering of all vertices of the hyperedges of `A`. -/
structure NumAll (S : HGState) (A vm vo : List ℕ) (m : ℕ) : Prop where
  ok : NumOk S vm vo m
  verts : (vo.take m).toFinset = S.toHGraph.edgeVerts A.toFinset

lemma NumAll.mem_take {S : HGState} {A vm vo : List ℕ} {m : ℕ} (h : NumAll S A vm vo m)
    {e : ℕ} (he : e ∈ A) {v : ℕ} (hv : v ∈ S.toHGraph.inc e) : v ∈ vo.take m := by
  have : v ∈ S.toHGraph.edgeVerts A.toFinset := by
    unfold HGraph.edgeVerts
    exact Finset.mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, hv⟩
  rw [← h.verts] at this
  exact List.mem_toFinset.mp this

/-- A numbered vertex has the number `u` exactly when it is `vo[u]`. -/
lemma NumOk.sub_one_eq_iff {S : HGState} {vm vo : List ℕ} {m : ℕ} (h : NumOk S vm vo m)
    {v u : ℕ} (hv : v ∈ vo.take m) (hu : u < m) : vm.getD v 0 - 1 = u ↔ v = vo.getD u 0 := by
  have hpos := (h.of_mem hv).2.2
  have hat := h.at_idx u hu
  have hmem : vo.getD u 0 ∈ vo.take m := by
    have hlen := h.le
    rw [List.getD_eq_getElem _ _ (by wr_omega)]
    exact List.mem_iff_getElem.mpr ⟨u, by simp; wr_omega, by simp⟩
  constructor
  · intro hvu
    exact h.inj hv hmem (by wr_omega)
  · rintro rfl
    wr_omega

/-- **The bucket of `u`.** For `u < m`, the index `i < n` lies in the bucket of `u` exactly when
the vertex `vo[u]` is in `A[i]`. -/
lemma mem_adjOf_numPairs_iff' {S : HGState} (hV : S.Valid) {A vm vo : List ℕ} {m : ℕ}
    (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges) (h : NumAll S A vm vo m) {u : ℕ} (hu : u < m)
    {i : ℕ} (hi : i < A.length) :
    i ∈ adjOf (numPairs S vm A A.length) u ↔ vo.getD u 0 ∈ S.toHGraph.inc A[i] := by
  have he := hA _ (List.getElem_mem hi)
  have hfacts := lsEdge_facts hV he
  rw [mem_adjOf_numPairs_iff, List.getD_eq_getElem _ _ hi]
  constructor
  · rintro ⟨-, s, hs, hsu⟩
    have hvi : S.incV.getD s 0 ∈ S.toHGraph.inc A[i] := (hfacts.2.2.2 _).mpr ⟨s, hs, rfl⟩
    have hvt := h.mem_take (List.getElem_mem hi) hvi
    rw [h.ok.sub_one_eq_iff hvt hu] at hsu
    rwa [← hsu]
  · intro hv
    obtain ⟨s, hs, hsv⟩ := (hfacts.2.2.2 _).mp hv
    refine ⟨hi, s, hs, ?_⟩
    have hvt := h.mem_take (List.getElem_mem hi) hv
    rw [← hsv] at hvt
    exact (h.ok.sub_one_eq_iff hvt hu).mpr hsv

/-- Each bucket lists an index at most once. -/
lemma nodup_adjOf_numPairs {S : HGState} (hV : S.Valid) {A vm vo : List ℕ} {m : ℕ}
    (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges) (h : NumAll S A vm vo m) (u : ℕ) {n : ℕ}
    (hn : n ≤ A.length) : (adjOf (numPairs S vm A n) u).Nodup := by
  suffices hs : (adjOf (numPairs S vm A n) u).Sublist (List.range n) from hs.nodup List.nodup_range
  induction n with
  | zero => simp [numPairs, adjOf]
  | succ n ih =>
    have hnA : n < A.length := by wr_omega
    rw [numPairs_succ, adjOf_append, adjOf_numBlk, List.range_succ]
    refine (ih (by wr_omega)).append ?_
    have he := hA _ (List.getElem_mem hnA)
    have hfacts := lsEdge_facts hV he
    rw [List.getD_eq_getElem _ _ hnA]
    -- The slots of `A[n]` have distinct numbers, so at most one has the number `u`.
    have hnd : ((S.eSlots A[n]).map fun s => vm.getD (S.incV.getD s 0) 0 - 1).Nodup := by
      refine hfacts.1.map_on fun s hs s' hs' hss => ?_
      have hv := h.mem_take (List.getElem_mem hnA) ((hfacts.2.2.2 _).mpr ⟨s, hs, rfl⟩)
      have hv' := h.mem_take (List.getElem_mem hnA) ((hfacts.2.2.2 _).mpr ⟨s', hs', rfl⟩)
      have h1 := (h.ok.of_mem hv).2.2
      have h2 := (h.ok.of_mem hv').2.2
      have hvv := h.ok.inj hv hv' (by wr_omega)
      have hnd2 := ((hV.eSLL A[n] (lt_of_lt_of_le (hV.mem_edges_iff.mp he).1
        hV.edgeNext_le)).1 (hV.mem_edges_iff.mp he).2).2.2.1
      exact (List.inj_on_of_nodup_map hnd2) hs hs' hvv
    have hle : ((S.eSlots A[n]).filter fun s => vm.getD (S.incV.getD s 0) 0 - 1 = u).length ≤ 1 := by
      have hc := List.nodup_iff_count_le_one.mp hnd u
      rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter] at hc
      convert hc using 3
      funext x
      simp only [Function.comp_def]
      exact (beq_eq_decide _ _).symm
    generalize ((S.eSlots A[n]).filter fun s => vm.getD (S.incV.getD s 0) 0 - 1 = u) = l at hle
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp
    · simp
    · simp at hle

/-- **Same buckets, same vertex set.** -/
lemma same_buckets_iff {S : HGState} (hV : S.Valid) {A vm vo : List ℕ} {m : ℕ}
    (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges) (h : NumAll S A vm vo m) {i j : ℕ}
    (hi : i < A.length) (hj : j < A.length) :
    (∀ u < m, (i ∈ adjOf (numPairs S vm A A.length) u ↔ j ∈ adjOf (numPairs S vm A A.length) u))
      ↔ S.toHGraph.inc A[i] = S.toHGraph.inc A[j] := by
  constructor
  · intro hb
    ext v
    -- Every vertex of `A[i]` or `A[j]` is `vo[u]` for some `u < m`.
    have key : ∀ k (hk : k < A.length), v ∈ S.toHGraph.inc A[k] →
        ∃ u < m, vo.getD u 0 = v := by
      intro k hk hv
      have hvt := h.mem_take (List.getElem_mem hk) hv
      obtain ⟨u, hu, hvu⟩ := List.getElem_of_mem hvt
      simp only [List.length_take, lt_min_iff] at hu
      refine ⟨u, hu.1, ?_⟩
      rw [List.getD_eq_getElem _ _ hu.2, ← hvu, List.getElem_take]
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := key i hi hv
      exact (mem_adjOf_numPairs_iff' hV hA h hu hj).mp
        ((hb u hu).mp ((mem_adjOf_numPairs_iff' hV hA h hu hi).mpr hv))
    · intro hv
      obtain ⟨u, hu, rfl⟩ := key j hj hv
      exact (mem_adjOf_numPairs_iff' hV hA h hu hi).mp
        ((hb u hu).mpr ((mem_adjOf_numPairs_iff' hV hA h hu hj).mpr hv))
  · intro heq u hu
    rw [mem_adjOf_numPairs_iff' hV hA h hu hi, mem_adjOf_numPairs_iff' hV hA h hu hj, heq]

/-- The first entry of a pair is the number of a vertex, so it is below `m`. -/
lemma numPairs_fst_lt {S : HGState} (hV : S.Valid) {A vm vo : List ℕ} {m : ℕ}
    (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges) (h : NumAll S A vm vo m) :
    ∀ x ∈ numPairs S vm A A.length, x.1 < m := by
  intro x hx
  simp only [numPairs, numBlk, List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨i, hi, s, hs, rfl⟩ := hx
  have he := hA _ (List.getElem_mem hi)
  rw [List.getD_eq_getElem _ _ hi] at hs
  have hv := h.mem_take (List.getElem_mem hi) (((lsEdge_facts hV he).2.2.2 _).mpr ⟨s, hs, rfl⟩)
  exact (h.ok.of_mem hv).1

/-! ## The program -/

/-- The classes of the `n` hyperedges at `aP` by vertex set. The buffers: pairs at `pP` (`kk2`
cells), vertices at `vOutP`, labels at `clsP` (`nc` cells), stamps at `stP` and new labels at
`chP` (`cap` cells each), and a cell at `cntP`. The adjacency arrays are taken from the tank at
`h`. Return the number of labels used plus one; the new tank pointer is left at `cntP`. -/
wram_def muCls (numP adjP refP fillP clrP : ℕ)
    (descP, aP, n, pP, kk2, vOutP, clsP, nc, stP, chP, cap, cntP, h) {
  z := fillP(pP, kk2, 0)
  m := numP(descP, aP, n, pP, vOutP, cntP)
  np := mem[cntP]
  z := fillP(clsP, nc, 0)
  z := fillP(stP, cap, 0)
  hEnd := adjP(pP, m, np, h)
  t := h + m + 1
  c := refP(clsP, stP, chP, h, t, m)
  z := clrP(descP, vOutP, m)
  mem[cntP] := hEnd
  return c
}

/-- The input of `muCls`: the hypergraph, the hyperedges, the bound `K`, the five buffers, and the
part of the tank that is left over. -/
structure ClsIn where
  L : HGLayout
  S : HGState
  A : List ℕ
  K : ℕ
  pb : List ℕ
  vb : List ℕ
  cb : List ℕ
  sb : List ℕ
  chb : List ℕ
  r : ℕ

def muClsSpec (w : ℕ) : Spec ClsIn where
  pre := fun x args => ⨆ (aP : ℕ) (pP : ℕ) (vOutP : ℕ) (clsP : ℕ) (stP : ℕ) (chP : ℕ) (cntP : ℕ)
      (c0 : ℕ) (h : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, pP, x.pb.length, vOutP, clsP, x.cb.length, stP, chP,
        x.sb.length, cntP, h] ∧
      x.S.Valid ∧ (∀ e ∈ x.A, e ∈ x.S.toHGraph.edges) ∧ lsSumInc x.S.toHGraph x.A ≤ x.K ∧
      x.pb.length = 2 * x.K ∧ x.K ≤ x.vb.length ∧ x.A.length ≤ x.cb.length ∧
      x.K + 1 ≤ x.sb.length ∧ x.chb.length = x.sb.length ∧ HgWalkOk w x.L x.S ∧
      x.L.vMarkP + x.S.capV < 2 ^ w ∧ 2 < 2 ^ w ∧ x.vb.length < 2 ^ w ∧
      aP + x.A.length < 2 ^ w ∧ pP + 2 * x.K < 2 ^ w ∧ vOutP + x.vb.length < 2 ^ w ∧
      clsP + x.cb.length < 2 ^ w ∧ stP + x.sb.length < 2 ^ w ∧ chP + x.sb.length < 2 ^ w ∧
      h + 2 * x.K + 1 < 2 ^ w⌝ *
    hgAssn x.L x.S * Assn.list aP x.A * Assn.list pP x.pb * Assn.list vOutP x.vb *
    Assn.list clsP x.cb * Assn.list stP x.sb * Assn.list chP x.chb * (cntP ↦ c0) *
    Assn.tank h (2 * x.K + 1 + x.r)
  post := fun x args c => ⨆ (aP : ℕ) (pP : ℕ) (vOutP : ℕ) (clsP : ℕ) (stP : ℕ) (chP : ℕ)
      (cntP : ℕ) (h : ℕ) (cls : List ℕ) (pb' : List ℕ) (vb' : List ℕ) (sb' : List ℕ)
      (chb' : List ℕ) (d : ℕ),
    ⌜args = [x.L.descP, aP, x.A.length, pP, x.pb.length, vOutP, clsP, x.cb.length, stP, chP,
        x.sb.length, cntP, h] ∧
      cls.length = x.cb.length ∧ pb'.length = x.pb.length ∧ vb'.length = x.vb.length ∧
      sb'.length = x.sb.length ∧ chb'.length = x.sb.length ∧ d ≤ 2 * x.K + 1 ∧
      1 ≤ c ∧ c ≤ 1 + lsSumInc x.S.toHGraph x.A ∧ (∀ i < x.A.length, cls.getD i 0 < c) ∧
      ∀ i (hi : i < x.A.length) j (hj : j < x.A.length),
        cls.getD i 0 = cls.getD j 0 ↔ x.S.toHGraph.inc x.A[i] = x.S.toHGraph.inc x.A[j]⌝ *
    hgAssn x.L x.S * Assn.list aP x.A * Assn.list pP pb' * Assn.list vOutP vb' *
    Assn.list clsP cls * Assn.list stP sb' * Assn.list chP chb' * (cntP ↦ h + d) *
    Assn.tank (h + d) (2 * x.K + 1 + x.r - d)

theorem muCls_meets {w : ℕ} {p : Program} {f numP adjP refP fillP clrP : ℕ}
    (hp : p.procs[f]? = some (muCls numP adjP refP fillP clrP))
    (hnum : Meets w p numP ((muNumSpec w).withCost fun x _ =>
      100 * lsSumInc x.2.1.toHGraph x.2.2.1 + 150 * x.2.2.1.length + 50))
    (hadj : Meets w p adjP ((adjBuildSpec w).withCost fun x _ => adjBuildCost x.1 x.2.1.length))
    (href : Meets w p refP ((muRefineSpec w).withCost fun x _ =>
      60 * start x.2.2.1 x.2.1 + 100 * x.2.1 + 30))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hclr : Meets w p clrP ((hgClearMarksSpec w).withCost fun x _ => 40 * x.2.2.2.2 + 40)) :
    Meets w p f ((muClsSpec w).withCost fun x _ =>
      30 * x.K + 15 * x.cb.length + 15 * x.sb.length + 450 * lsSumInc x.S.toHGraph x.A +
        150 * x.A.length + 400) := by
  sep_enter x with hV hA hK hpb hvb hcb hsb hch hwalk hvM hw2 hvbW haP hpP hvOutP hclsP hstP
    hchP hh
  have hwalk' := hwalk
  obtain ⟨hdesc, -⟩ := hwalk'
  sep_step from ((x.pb, 0) : List ℕ × ℕ)
  have hrep : List.replicate x.pb.length 0 = List.replicate (2 * x.K) 0 := by rw [hpb]
  rw [hrep]
  sep_step from ((x.L, x.S, x.A, x.vb, x.K) : HGLayout × HGState × List ℕ × List ℕ × ℕ) with
    hok hvo' hmle hverts
  wr_set E := numPairs x.S vm x.A x.A.length with hEdef
  have hNA : NumAll x.S x.A vm vo' m := ⟨hok, hverts⟩
  have hElen : E.length = lsSumInc x.S.toHGraph x.A := by
    rw [hEdef, length_numPairs hV hA le_rfl, List.take_length]
  have hfst := numPairs_fst_lt hV hA hNA
  have hG : ∀ u < m, (adjOf E u).Nodup ∧ ∀ i ∈ adjOf E u, i < x.cb.length := fun u _ =>
    ⟨nodup_adjOf_numPairs hV hA hNA u le_rfl, fun i hi => by
      have := ((mem_adjOf_numPairs_iff _ _ _ _ _ _).mp hi).1; wr_omega⟩
  have hstart : start (adjOf E) m = E.length := start_adjOf_eq hfst
  have hc : (cntP ↦ lsSumInc x.S.toHGraph x.A) = (cntP ↦ E.length) := by rw [hElen]
  sep_apply hc
  sep_step
  sep_step from ((x.cb, 0) : List ℕ × ℕ)
  sep_step from ((x.sb, 0) : List ℕ × ℕ)
  sep_apply (Assn.list_append pP (edgeCells E)
    (List.replicate (2 * (x.K - lsSumInc x.S.toHGraph x.A)) 0))
  have ht : Assn.tank h (2 * x.K + 1 + x.r) =
      Assn.tank h ((m + 1 + E.length) + (2 * x.K + 1 + x.r - (m + 1 + E.length))) := by
    congr 1; wr_omega
  sep_apply ht
  sep_step from ((m, E, 2 * x.K + 1 + x.r - (m + 1 + E.length)) : ℕ × List (ℕ × ℕ) × ℕ)
  sep_step
  sep_apply (adj_eq h (h + m + 1) m (adjOf E)).symm
  sep_step from ((x.cb.length, m, adjOf E, x.sb.length, x.chb) :
    ℕ × ℕ × (ℕ → List ℕ) × ℕ × List ℕ) with hl1 hl2 hl3 hc1 hc2 hcl hiff
  have hm1 := hok.lenM
  have hm2 := hok.le
  have hm3 := hok.lt
  have hm4 := hok.outside
  sep_step from ((x.L, x.S, vm, vo', m) : HGLayout × HGState × List ℕ × List ℕ × ℕ)
  sep_apply (Assn.list_append pP (edgeCells E)
    (List.replicate (2 * (x.K - lsSumInc x.S.toHGraph x.A)) 0)).symm
  sep_run
  all_goals first
    | (intro i hi; exact hcl i (by wr_omega))
    | (intro i hi j hj; rw [hiff i (by wr_omega) j (by wr_omega)]; exact same_buckets_iff hV hA hNA hi hj)
    | (simp only [List.length_append, length_edgeCells, List.length_replicate]; wr_omega)
    | (rw [hstart, adjBuildCost]; push_cast; wr_omega)

end MinorDecomp
