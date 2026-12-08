module

public import MinorDecomp.Lean.DownSicGroup
import MinorDecomp.Wram.FastArithHook

/-!
# Numbering the vertices of a list of hyperedges (Lemma 9.4)

Lemma 9.4 (`lem:algdownwlsemiconmult`) sorts the hyperedges of `torso(t)` other than `e_p` into
classes by their vertex sets. The program first numbers the vertices of these hyperedges
`0, 1, …` in the order in which it meets them, and writes, for each hyperedge `A[i]` and each
vertex `v` of it, the pair `(number of v, i)`. The pairs then give, for each number `u`, the list
of the indices of the hyperedges that contain the vertex numbered `u` (`adjBuild`).

* `muNumEdge` walks the vertex list of one hyperedge. A vertex without a mark gets the next
  number `m`, the mark `m + 1`, and the place `m` of the list `vOut`.
* `muNum` does this for all hyperedges of a list `A`, in `O(|A| + ∑ |V(e)|)` steps.

`NumOk S vm vo m` says that the marks `vm` number the vertices `vo[0], …, vo[m - 1]`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## The numbering -/

/-- The marks `vm` number the vertices `vo[0], …, vo[m - 1]`: the vertex `vo[j]` has the mark
`j + 1`, and every other vertex has the mark `0`. -/
structure NumOk (S : HGState) (vm vo : List ℕ) (m : ℕ) : Prop where
  lenM : vm.length = S.capV
  le : m ≤ vo.length
  nd : (vo.take m).Nodup
  lt : ∀ v ∈ vo.take m, v < S.capV
  at_idx : ∀ j < m, vm.getD (vo.getD j 0) 0 = j + 1
  outside : ∀ v < S.capV, v ∉ vo.take m → vm.getD v 0 = 0

namespace NumOk

variable {S : HGState} {vm vo : List ℕ} {m : ℕ}

/-- No vertex is numbered at the start. -/
lemma init (hV : S.Valid) (vo : List ℕ) : NumOk S S.vMark vo 0 := by
  refine ⟨hV.len_vMark, Nat.zero_le _, by simp, by simp, fun j hj => by wr_omega, fun v hv _ => ?_⟩
  rw [hV.vMark_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; wr_omega),
    List.getElem_replicate]
  rfl

/-- A numbered vertex `v` has a positive mark, and its number `vm[v] - 1` gives it back. -/
lemma of_mem (h : NumOk S vm vo m) {v : ℕ} (hv : v ∈ vo.take m) :
    vm.getD v 0 - 1 < m ∧ vo.getD (vm.getD v 0 - 1) 0 = v ∧ vm.getD v 0 ≠ 0 := by
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
  have hjm : j < m := by simp at hj; wr_omega
  have hjo : vo.getD j 0 = v := by
    rw [List.getD_eq_getElem _ _ (by have := h.le; simp at hj; wr_omega)]
    rw [← hjv, List.getElem_take]
  have hm := h.at_idx j hjm
  rw [hjo] at hm
  rw [hm, Nat.add_sub_cancel]
  exact ⟨hjm, hjo, by wr_omega⟩

/-- A vertex has the mark `0` exactly when it is not numbered. -/
lemma zero_iff (h : NumOk S vm vo m) {v : ℕ} (hv : v < S.capV) :
    vm.getD v 0 = 0 ↔ v ∉ vo.take m :=
  ⟨fun h0 hm => (h.of_mem hm).2.2 h0, fun hm => h.outside v hv hm⟩

/-- Two numbered vertices with the same mark are equal. -/
lemma inj (h : NumOk S vm vo m) {u v : ℕ} (hu : u ∈ vo.take m) (hv : v ∈ vo.take m)
    (huv : vm.getD u 0 = vm.getD v 0) : u = v := by
  have h1 := (h.of_mem hu).2.1
  have h2 := (h.of_mem hv).2.1
  rw [huv] at h1
  exact h1.symm.trans h2

/-- Numbering one more vertex. -/
lemma push (h : NumOk S vm vo m) {v : ℕ} (hv : v < S.capV) (hvn : v ∉ vo.take m)
    (hm : m < vo.length) : NumOk S (vm.set v (m + 1)) (vo.set m v) (m + 1) := by
  have htake : (vo.set m v).take (m + 1) = vo.take m ++ [v] := by
    rw [List.take_add_one, List.take_set_of_le (le_refl m), List.getElem?_set_self hm,
      Option.toList_some]
  have hlv : v < vm.length := by rw [h.lenM]; exact hv
  refine ⟨by simp [h.lenM], by rw [List.length_set]; wr_omega, ?_, ?_, fun j hj => ?_,
    fun u hu hun => ?_⟩
  · rw [htake, List.nodup_append]
    exact ⟨h.nd, List.nodup_singleton v, fun x hx y hy hxy => by
      rw [List.mem_singleton.mp hy] at hxy; exact hvn (hxy ▸ hx)⟩
  · rw [htake]
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact h.lt u hu
    · rw [List.mem_singleton.mp hu]; exact hv
  · by_cases hjm : j = m
    · subst hjm
      rw [List.getD_eq_getElem (vo.set j v) 0 (by rw [List.length_set]; wr_omega),
        List.getElem_set_self]
      exact hg_getD_set_self hlv
    · have hj' : j < m := by wr_omega
      have hjo : (vo.set m v).getD j 0 = vo.getD j 0 := hg_getD_set_ne (Ne.symm hjm)
      rw [hjo]
      have hmem : vo.getD j 0 ∈ vo.take m := by
        rw [List.getD_eq_getElem _ _ (by have := h.le; wr_omega)]
        exact List.mem_iff_getElem.mpr ⟨j, by simp; have := h.le; wr_omega, by simp⟩
      have hne : vo.getD j 0 ≠ v := fun he => hvn (he ▸ hmem)
      rw [hg_getD_set_ne (Ne.symm hne)]
      exact h.at_idx j hj'
  · rw [htake] at hun
    have hne : u ≠ v := fun he => hun (List.mem_append_right _ (by simp [he]))
    rw [hg_getD_set_ne (Ne.symm hne)]
    exact h.outside u hu fun hm => hun (List.mem_append_left _ hm)

/-- A later numbering that extends this one keeps the marks of the numbered vertices. -/
lemma keep (h : NumOk S vm vo m) {vm' vo' : List ℕ} {m' : ℕ} (h' : NumOk S vm' vo' m')
    (hmm : m ≤ m') (hpre : vo'.take m = vo.take m) {v : ℕ} (hv : v ∈ vo.take m) :
    vm'.getD v 0 = vm.getD v 0 := by
  obtain ⟨hlt, hvo, -⟩ := h.of_mem hv
  wr_set j := vm.getD v 0 - 1 with hj
  have hvo' : vo'.getD j 0 = v := by
    have h1 : (vo'.take m).getD j 0 = (vo.take m).getD j 0 := by rw [hpre]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt, ↓reduceIte] at h1 hvo ⊢
    rw [h1, hvo]
  have := h'.at_idx j (by wr_omega)
  rw [hvo'] at this
  rw [this]
  have := (h.of_mem hv).2.2
  wr_omega

end NumOk

/-- The pairs `(number of v, i)` for the vertices `v` on the slot list `slots`. -/
def numBlk (S : HGState) (vm slots : List ℕ) (i : ℕ) : List (ℕ × ℕ) :=
  slots.map fun s => (vm.getD (S.incV.getD s 0) 0 - 1, i)

lemma numBlk_append (S : HGState) (vm a b : List ℕ) (i : ℕ) :
    numBlk S vm (a ++ b) i = numBlk S vm a i ++ numBlk S vm b i := by
  simp [numBlk]

lemma numBlk_congr {S : HGState} {vm vm' slots : List ℕ} {i : ℕ}
    (h : ∀ s ∈ slots, vm'.getD (S.incV.getD s 0) 0 = vm.getD (S.incV.getD s 0) 0) :
    numBlk S vm' slots i = numBlk S vm slots i :=
  List.map_congr_left fun s hs => by rw [h s hs]

/-! ## One hyperedge -/

/-- Number the vertices of `e` that have no number yet, and write the pairs
`(number of v, i)` for the vertices `v` of `e` from the place `pos` on. Return the new count of
numbered vertices. -/
wram_def muNumEdge (descP, e, i, pP, pos, m, vOutP) {
  vMarkP := mem[descP + 3]
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  c := mem[eIncHeadP + e]
  while 0 < c {
    v := mem[incVP + c]
    x := mem[vMarkP + v]
    if x == 0 {
      mem[vOutP + m] := v
      m := m + 1
      x := m
      mem[vMarkP + v] := m
    }
    mem[pP + 2 * pos] := x - 1
    mem[pP + 2 * pos + 1] := i
    pos := pos + 1
    c := mem[eiNextP + c]
  }
  return m
}

/-- The word bounds of the walks along the slot lists of the store. -/
@[expose] def HgWalkOk (w : ℕ) (L : HGLayout) (S : HGState) : Prop :=
  L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧ L.eSizeP + S.capE < 2 ^ w ∧
    L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w

def muNumEdgeSpec (w : ℕ) :
    Spec (HGLayout × HGState × ℕ × ℕ × List ℕ × List ℕ × ℕ × List (ℕ × ℕ) × ℕ) where
  pre := fun (L, S, e, i, vm, vo, m, E, K) args => ⨆ (pP : ℕ) (vOutP : ℕ),
    ⌜args = [L.descP, e, i, pP, E.length, m, vOutP] ∧ S.Valid ∧ e ∈ S.toHGraph.edges ∧
      NumOk S vm vo m ∧ m + (S.toHGraph.inc e).card ≤ vo.length ∧
      (S.toHGraph.inc e).card ≤ K ∧ vo.length < 2 ^ w ∧ i < 2 ^ w ∧
      pP + 2 * (E.length + K) < 2 ^ w ∧ HgWalkOk w L S ∧ vOutP + vo.length < 2 ^ w⌝ *
    hgAssn L { S with vMark := vm } * Assn.list vOutP vo *
    Assn.list pP (edgeCells E ++ List.replicate (2 * K) 0)
  post := fun (L, S, e, i, vm, vo, m, E, K) args r =>
    ⨆ (pP : ℕ) (vOutP : ℕ) (vm' : List ℕ) (vo' : List ℕ),
    ⌜args = [L.descP, e, i, pP, E.length, m, vOutP] ∧ NumOk S vm' vo' r ∧
      vo'.length = vo.length ∧ m ≤ r ∧ r ≤ m + (S.toHGraph.inc e).card ∧
      vo'.take m = vo.take m ∧
      (vo'.take r).toFinset = (vo.take m).toFinset ∪ S.toHGraph.inc e⌝ *
    hgAssn L { S with vMark := vm' } * Assn.list vOutP vo' *
    Assn.list pP (edgeCells (E ++ numBlk S vm' (S.eSlots e) i) ++
      List.replicate (2 * (K - (S.toHGraph.inc e).card)) 0)

private structure NumEdgeInv (S : HGState) (e : ℕ) (vo₀ : List ℕ) (m₀ : ℕ)
    (done rem vm vo : List ℕ) (m : ℕ) : Prop where
  split : S.eSlots e = done ++ rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  ok : NumOk S vm vo m
  lenO : vo.length = vo₀.length
  m_ge : m₀ ≤ m
  m_le : m ≤ m₀ + done.length
  pre : vo.take m₀ = vo₀.take m₀
  verts : (vo.take m).toFinset = (vo₀.take m₀).toFinset ∪ (done.map fun s => S.incV.getD s 0).toFinset

private lemma hgAssn_eq' (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize *
      Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext *
      Assn.list L.eiNextP S.eiNext := rfl

set_option maxHeartbeats 1000000 in
theorem muNumEdge_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some muNumEdge) :
    Meets w p f ((muNumEdgeSpec w).withCost fun x _ =>
      100 * (x.2.1.toHGraph.inc x.2.2.1).card + 80) := by
  sep_enter ⟨L, S, e, i, vm₀, vo₀, m₀, E, K⟩ with hV he hok hcapO hK hvoW hiW hpW hwalk hvOutP
  obtain ⟨hdesc, hvM, -, heH, hiV, heiN⟩ := hwalk
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, hnd_v, hprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hvset : ((S.eSlots e).map fun s => S.incV.getD s 0).toFinset = S.toHGraph.inc e := by
    ext v; simp [HGState.toHGraph]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  sep_apply (hgAssn_eq' L { S with vMark := vm₀ })
  unfold HGLayout.descList
  rw [hg_list_thirteen]
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hc; subst hc
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgAssn_eq' L { S with vMark := vm₀ }).symm
  -- Registers: [descP, e, i, pP, pos, m, vOutP, vMarkP, eIncHeadP, incVP, eiNextP, c, v, x]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, e, i, pP, E.length + q.1.length, q.2.2.2.2.1, vOutP, L.vMarkP, L.eIncHeadP,
        L.incVP, L.eiNextP, q.2.1.headD 0, q.2.2.2.2.2.1, q.2.2.2.2.2.2],
      NumEdgeInv S e vo₀ m₀ q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1,
      100 * q.2.1.length + 40,
      [hgAssn L { S with vMark := q.2.2.1 }, Assn.list vOutP q.2.2.2.1,
        Assn.list pP (edgeCells (E ++ numBlk S q.2.2.1 q.1 i) ++
          List.replicate (2 * (K - q.1.length)) 0)]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, vm₀, vo₀, m₀, 0, 0)
    with ⟨done, rem, vm, vo, m, v_r, x_r⟩
  · obtain ⟨hsplit, hsll, hok', hlo, hmge, hmle, hpre, hverts⟩ := hinv
    cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_in0 : s ∈ S.eSlots e := by rw [hsplit]; simp
      have hs_b := hsll.bounds s (List.mem_cons_self ..)
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hv_lt : S.incV.getD s 0 < S.capV := (hprops0 s hs_in0).2
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlm := hok'.lenM
      have hlt_vm : S.incV.getD s 0 < vm.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have hvm_g : vm[S.incV.getD s 0]'hlt_vm = vm.getD (S.incV.getD s 0) 0 :=
        (List.getD_eq_getElem _ _ _).symm
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := (List.getD_eq_getElem _ _ _).symm
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hsll.tail
      have hsplit' : S.eSlots e = (done ++ [s]) ++ rest := by rw [hsplit]; simp
      have hdlen : done.length + 1 ≤ (S.toHGraph.inc e).card := by
        have := congrArg List.length hsplit; simp at this; wr_omega
      -- The vertex `v` of `s` is not a vertex of an earlier slot.
      have hv_new : S.incV.getD s 0 ∉ done.map fun s => S.incV.getD s 0 := by
        have hnd := hnd_v
        rw [hsplit, List.map_append, List.nodup_append] at hnd
        exact fun hm => hnd.2.2 _ hm _ (List.mem_map_of_mem (List.mem_cons_self ..)) rfl
      have hXl : (edgeCells (E ++ numBlk S vm done i)).length = 2 * (E.length + done.length) := by
        rw [edgeCells_length]; simp [numBlk]
      have hrep : 2 * (K - done.length) = 2 * (K - (done.length + 1)) + 2 := by wr_omega
      have hpos : 2 * (E.length + done.length) < (edgeCells (E ++ numBlk S vm done i) ++
          List.replicate (2 * (K - done.length)) 0).length := by
        simp only [List.length_append, hXl, List.length_replicate]; wr_omega
      sep_apply (hgAssn_eq' L { S with vMark := vm })
      sep_step; rw [hiV_g] at hv; subst hv
      sep_step; rw [hvm_g] at hx; subst hx
      sep_step
      · -- A vertex without a number gets the number `m`.
        have hvn : S.incV.getD s 0 ∉ vo.take m := (hok'.zero_iff hv_lt).mp hcond_1
        have hmo : m < vo.length := by rw [hlo]; wr_omega
        have hok2 := hok'.push hv_lt hvn hmo
        have hblk : numBlk S (vm.set (S.incV.getD s 0) (m + 1)) (done ++ [s]) i =
            numBlk S vm done i ++ [(m, i)] := by
          rw [numBlk_append]
          congr 1
          · refine numBlk_congr fun s' hs' => hg_getD_set_ne ?_
            intro heq
            have hmem : S.incV.getD s' 0 ∈ vo.take m := by
              rw [← List.mem_toFinset, hverts]
              exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hs'))
            exact hvn (heq ▸ hmem)
          · simp only [numBlk, List.map_cons, List.map_nil, hg_getD_set_self hlt_vm,
              Nat.add_sub_cancel]
        have hfin := set_two_replicate' hXl (2 * (K - (done.length + 1))) m i
        have hinv2 : NumEdgeInv S e vo₀ m₀ (done ++ [s]) rest (vm.set (S.incV.getD s 0) (m + 1))
            (vo.set m (S.incV.getD s 0)) (m + 1) := by
          have htk : (vo.set m (S.incV.getD s 0)).take (m + 1) =
              vo.take m ++ [S.incV.getD s 0] := by
            rw [List.take_add_one, List.take_set_of_le (le_refl m), List.getElem?_set_self hmo,
              Option.toList_some]
          refine ⟨hsplit', htail.head_eq ▸ htail, hok2, by rw [List.length_set, hlo], by wr_omega,
            by rw [List.length_append, List.length_singleton]; wr_omega, ?_, ?_⟩
          · rw [List.take_set_of_le hmge]; exact hpre
          · rw [htk, List.toFinset_append, hverts, List.map_append, List.toFinset_append,
              Finset.union_assoc]
            rfl
        have hcells : ((edgeCells (E ++ numBlk S vm done i) ++
            List.replicate (2 * (K - (done.length + 1)) + 2) 0).set
              (2 * (E.length + done.length)) (m + 1 - 1)).set
              (2 * (E.length + done.length) + 1) i =
            edgeCells (E ++ numBlk S (vm.set (S.incV.getD s 0) (m + 1)) (done ++ [s]) i) ++
              List.replicate (2 * (K - (done ++ [s]).length)) 0 := by
          rw [Nat.add_sub_cancel, hfin, hblk, List.length_append, List.length_singleton]
          simp only [edgeCells_append, List.append_assoc]
          rfl
        rw [hrep] at hpos ⊢
        sep_run
        sep_apply (hgAssn_eq' L { S with vMark := vm.set (S.incV.getD s 0) (m + 1) }).symm
        sep_exists (done ++ [s], rest, vm.set (S.incV.getD s 0) (m + 1),
          vo.set m (S.incV.getD s 0), m + 1, S.incV.getD s 0, m + 1)
        all_goals first
          | (rw [heiN_g, htail.head_eq]; rfl)
          | exact hinv2
          | exact hcells
          | (simp only [List.length_append, List.length_singleton]; wr_omega)
      · -- A vertex with a number keeps it.
        have hx0 : vm.getD (S.incV.getD s 0) 0 ≠ 0 := hcond_1
        have hvm : S.incV.getD s 0 ∈ vo.take m := by
          by_contra hn; exact hx0 ((hok'.zero_iff hv_lt).mpr hn)
        have hblk : numBlk S vm (done ++ [s]) i =
            numBlk S vm done i ++ [(vm.getD (S.incV.getD s 0) 0 - 1, i)] := by
          rw [numBlk_append]; rfl
        have hfin := set_two_replicate' hXl (2 * (K - (done.length + 1)))
          (vm.getD (S.incV.getD s 0) 0 - 1) i
        have hinv2 : NumEdgeInv S e vo₀ m₀ (done ++ [s]) rest vm vo m := by
          refine ⟨hsplit', htail.head_eq ▸ htail, hok', hlo, hmge,
            by rw [List.length_append, List.length_singleton]; wr_omega, hpre, ?_⟩
          rw [hverts, List.map_append, List.toFinset_append]
          have : (vo₀.take m₀).toFinset ∪ (done.map fun s => S.incV.getD s 0).toFinset ∪
              ([s].map fun s => S.incV.getD s 0).toFinset =
              (vo₀.take m₀).toFinset ∪ (done.map fun s => S.incV.getD s 0).toFinset := by
            apply Finset.union_eq_left.mpr
            intro u hu
            simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
              insert_empty_eq, Finset.mem_singleton] at hu
            rw [hu, ← hverts]; exact List.mem_toFinset.mpr hvm
          rw [← Finset.union_assoc]; exact this.symm
        have hcells : ((edgeCells (E ++ numBlk S vm done i) ++
            List.replicate (2 * (K - (done.length + 1)) + 2) 0).set
              (2 * (E.length + done.length)) (vm.getD (S.incV.getD s 0) 0 - 1)).set
              (2 * (E.length + done.length) + 1) i =
            edgeCells (E ++ numBlk S vm (done ++ [s]) i) ++
              List.replicate (2 * (K - (done ++ [s]).length)) 0 := by
          rw [hfin, hblk, List.length_append, List.length_singleton]
          simp only [edgeCells_append, List.append_assoc]
          rfl
        rw [hrep] at hpos ⊢
        sep_run
        sep_apply (hgAssn_eq' L { S with vMark := vm }).symm
        sep_exists (done ++ [s], rest, vm, vo, m, S.incV.getD s 0, vm.getD (S.incV.getD s 0) 0)
        all_goals first
          | (rw [heiN_g, htail.head_eq]; rfl)
          | exact hinv2
          | exact hcells
          | (simp only [List.length_append, List.length_singleton]; wr_omega)
  · obtain ⟨hsplit, hsll, hok', hlo, hmge, hmle, hpre, hverts⟩ := hinv
    have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hsll.bounds s (List.mem_cons_self ..)).1
        simp at hcond; wr_omega
    subst hnil
    have hdone : done = S.eSlots e := by simpa using hsplit.symm
    subst hdone
    have hfin : (vo.take m).toFinset = (vo₀.take m₀).toFinset ∪ S.toHGraph.inc e := by
      rw [hverts, hvset]
    sep_run
    all_goals first
      | exact hfin
      | (rw [hcard0] at hmle; wr_omega)
      | (rw [hcard0]; done)
  all_goals first
    | rw [hsll0.head_eq]
    | (simp [numBlk]; done)
    | exact ⟨by simp, hsll0.head_eq ▸ hsll0, hok, rfl, le_rfl, by simp, rfl, by simp⟩
    | (rw [hcard0]; push_cast; wr_omega)

/-! ## All hyperedges of a list -/

/-- The pairs `(number of v, i)` for the vertices `v` of `A[i]`, for all `i < j`. -/
def numPairs (S : HGState) (vm A : List ℕ) (j : ℕ) : List (ℕ × ℕ) :=
  (List.range j).flatMap fun i => numBlk S vm (S.eSlots (A.getD i 0)) i

lemma numPairs_succ (S : HGState) (vm A : List ℕ) (j : ℕ) :
    numPairs S vm A (j + 1) = numPairs S vm A j ++ numBlk S vm (S.eSlots (A.getD j 0)) j := by
  simp [numPairs, List.range_succ, List.flatMap_append]

lemma numPairs_congr {S : HGState} {vm vm' A : List ℕ} {j : ℕ}
    (h : ∀ i < j, ∀ s ∈ S.eSlots (A.getD i 0),
      vm'.getD (S.incV.getD s 0) 0 = vm.getD (S.incV.getD s 0) 0) :
    numPairs S vm' A j = numPairs S vm A j := by
  unfold numPairs
  refine List.flatMap_congr fun i hi => numBlk_congr (h i (List.mem_range.mp hi))

lemma lsSumInc_take_succ (H : HGraph ℕ ℕ) {A : List ℕ} {i : ℕ} (hi : i < A.length) :
    lsSumInc H (A.take (i + 1)) = lsSumInc H (A.take i) + (H.inc A[i]).card := by
  unfold lsSumInc
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append]
  simp

lemma lsSumInc_take_add_drop (H : HGraph ℕ ℕ) (A : List ℕ) (i : ℕ) :
    lsSumInc H (A.take i) + lsSumInc H (A.drop i) = lsSumInc H A := by
  unfold lsSumInc
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

lemma length_numPairs {S : HGState} (hV : S.Valid) {vm A : List ℕ}
    (hA : ∀ e ∈ A, e ∈ S.toHGraph.edges) {j : ℕ} (hj : j ≤ A.length) :
    (numPairs S vm A j).length = lsSumInc S.toHGraph (A.take j) := by
  induction j with
  | zero => simp [numPairs, lsSumInc]
  | succ j ih =>
    have hjA : j < A.length := by wr_omega
    rw [numPairs_succ, List.length_append, ih (by wr_omega), lsSumInc_take_succ _ hjA]
    have he := hA _ (List.getElem_mem hjA)
    rw [List.getD_eq_getElem _ _ hjA]
    simp [numBlk, (lsEdge_facts hV he).2.1]

lemma edgeVerts_take_succ (H : HGraph ℕ ℕ) {A : List ℕ} {i : ℕ} (hi : i < A.length) :
    H.edgeVerts (A.take (i + 1)).toFinset = H.edgeVerts (A.take i).toFinset ∪ H.inc A[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.toFinset_append]
  unfold HGraph.edgeVerts
  rw [Finset.union_biUnion]
  simp

/-- Number the vertices of the hyperedges `A[0], …, A[n - 1]` in the order of the lists, and
write the pairs `(number of v, i)` for the vertices `v` of each `A[i]`. Return the count of
numbered vertices. -/
wram_def muNum (edgeP : ℕ) (descP, aP, n, pP, vOutP, cntP) {
  eSizeP := mem[descP + 5]
  m := 0
  pos := 0
  i := 0
  while i < n {
    e := mem[aP + i]
    m := edgeP(descP, e, i, pP, pos, m, vOutP)
    z := mem[eSizeP + e]
    pos := pos + z
    i := i + 1
  }
  mem[cntP] := pos
  return m
}

def muNumSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, A, vo, K) args => ⨆ (aP : ℕ) (pP : ℕ) (vOutP : ℕ) (cntP : ℕ) (c0 : ℕ),
    ⌜args = [L.descP, aP, A.length, pP, vOutP, cntP] ∧ S.Valid ∧ (∀ e ∈ A, e ∈ S.toHGraph.edges) ∧
      lsSumInc S.toHGraph A ≤ vo.length ∧ lsSumInc S.toHGraph A ≤ K ∧ vo.length < 2 ^ w ∧
      A.length < 2 ^ w ∧ pP + 2 * K < 2 ^ w ∧ HgWalkOk w L S ∧ vOutP + vo.length < 2 ^ w ∧
      aP + A.length < 2 ^ w⌝ *
    hgAssn L S * Assn.list aP A * Assn.list vOutP vo * Assn.list pP (List.replicate (2 * K) 0) *
    (cntP ↦ c0)
  post := fun (L, S, A, vo, K) args r => ⨆ (aP : ℕ) (pP : ℕ) (vOutP : ℕ) (cntP : ℕ) (vm : List ℕ)
      (vo' : List ℕ),
    ⌜args = [L.descP, aP, A.length, pP, vOutP, cntP] ∧ NumOk S vm vo' r ∧ vo'.length = vo.length ∧
      r ≤ lsSumInc S.toHGraph A ∧
      (vo'.take r).toFinset = S.toHGraph.edgeVerts A.toFinset⌝ *
    hgAssn L { S with vMark := vm } * Assn.list aP A * Assn.list vOutP vo' *
    Assn.list pP (edgeCells (numPairs S vm A A.length) ++
      List.replicate (2 * (K - lsSumInc S.toHGraph A)) 0) * (cntP ↦ lsSumInc S.toHGraph A)

private structure NumInv (S : HGState) (A vo₀ : List ℕ) (i : ℕ) (vm vo : List ℕ) (m : ℕ) :
    Prop where
  hi : i ≤ A.length
  ok : NumOk S vm vo m
  lenO : vo.length = vo₀.length
  m_le : m ≤ lsSumInc S.toHGraph (A.take i)
  verts : (vo.take m).toFinset = S.toHGraph.edgeVerts (A.take i).toFinset

theorem muNum_meets {w : ℕ} {p : Program} {f edgeP : ℕ} (hp : p.procs[f]? = some (muNum edgeP))
    (hedge : Meets w p edgeP ((muNumEdgeSpec w).withCost fun x _ =>
      100 * (x.2.1.toHGraph.inc x.2.2.1).card + 80)) :
    Meets w p f ((muNumSpec w).withCost fun x _ =>
      100 * lsSumInc x.2.1.toHGraph x.2.2.1 + 150 * x.2.2.1.length + 50) := by
  sep_enter ⟨L, S, A, vo₀, K⟩ with hV hA hcapO hK hvoW hnW hpW hwalk hvOutP haP
  have hwalk' := hwalk
  obtain ⟨hdesc, -, heS, -, -, -⟩ := hwalk'
  have hlen_eS := hV.len_eSize
  sep_apply (hgAssn_eq' L S)
  unfold HGLayout.descList
  rw [hg_list_thirteen]
  sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  sep_apply (hgAssn_eq' L { S with vMark := S.vMark }).symm
  sep_step; sep_step; sep_step
  have h0 : List.replicate (2 * K) 0 = edgeCells (numPairs S S.vMark A 0) ++
      List.replicate (2 * (K - lsSumInc S.toHGraph (A.take 0))) 0 := by
    simp [numPairs, lsSumInc, edgeCells]
  rw [h0]
  -- Registers: [descP, aP, n, pP, vOutP, cntP, eSizeP, m, pos, i, e, z]
  sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, aP, A.length, pP, vOutP, cntP, L.eSizeP, q.2.2.2.1,
        lsSumInc S.toHGraph (A.take q.1), q.1, q.2.2.2.2.1, q.2.2.2.2.2],
      NumInv S A vo₀ q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      100 * lsSumInc S.toHGraph (A.drop q.1) + 150 * (A.length - q.1) + 30,
      [hgAssn L { S with vMark := q.2.1 }, Assn.list aP A, Assn.list vOutP q.2.2.1,
        Assn.list pP (edgeCells (numPairs S q.2.1 A q.1) ++
          List.replicate (2 * (K - lsSumInc S.toHGraph (A.take q.1))) 0), (cntP ↦ c0)]⟩ : SInv))
    (fun q => A.length - q.1)
    from (0, S.vMark, vo₀, 0, 0, 0)
    with ⟨i, vm, vo, m, e_r, z_r⟩
  · obtain ⟨hi, hok, hlo, hmle, hverts⟩ := hinv
    have he : A[i] ∈ S.toHGraph.edges := hA _ (List.getElem_mem hcond)
    have hAg : A.getD i 0 = A[i] := List.getD_eq_getElem _ _ hcond
    have hts := lsSumInc_take_succ S.toHGraph hcond
    have htd := lsSumInc_take_add_drop S.toHGraph A (i + 1)
    have htd0 := lsSumInc_take_add_drop S.toHGraph A i
    have hds := lsSumInc_drop (H := S.toHGraph) hcond
    have hlenE := length_numPairs (vm := vm) hV hA (le_of_lt hcond)
    have hcard := (lsEdge_facts hV he).2.1
    obtain ⟨he_lt, -⟩ := hV.mem_edges_iff.mp he
    have he_cap : A[i] < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
    have heS_g : S.eSize[A[i]]'(by wr_omega) = (S.toHGraph.inc A[i]).card := by
      rw [← List.getD_eq_getElem _ 0, hV.eSize_eq_card_inc he]
    sep_step
    sep_step from (L, S, A[i], i, vm, vo, m, numPairs S vm A i,
      K - lsSumInc S.toHGraph (A.take i))
    -- The marks of the vertices of the earlier hyperedges stay.
    have hkeep : numPairs S vm' A i = numPairs S vm A i := by
      refine numPairs_congr fun j hj s hs => ?_
      have hjA : j < A.length := by wr_omega
      have hAj : A.getD j 0 ∈ S.toHGraph.edges := by
        rw [List.getD_eq_getElem _ _ hjA]; exact hA _ (List.getElem_mem hjA)
      have hv : S.incV.getD s 0 ∈ vo.take m := by
        rw [← List.mem_toFinset, hverts, HGraph.mem_edgeVerts]
        refine ⟨A.getD j 0, ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ hjA]
          exact List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨j, by simp; wr_omega, by simp⟩)
        · exact ((lsEdge_facts hV hAj).2.2.2 _).mpr ⟨s, hs, rfl⟩
      exact hok.keep ‹_› ‹_› ‹_› hv
    sep_apply (hgAssn_eq' L { S with vMark := vm' })
    sep_step
    rw [heS_g] at hz; subst hz
    sep_apply (hgAssn_eq' L { S with vMark := vm' }).symm
    have hinv2 : NumInv S A vo₀ (i + 1) vm' vo' m_1 := by
      refine ⟨by wr_omega, ‹_›, by rw [‹vo'.length = vo.length›, hlo], by wr_omega, ?_⟩
      rw [‹(vo'.take m_1).toFinset = (vo.take m).toFinset ∪ S.toHGraph.inc A[i]›, hverts,
        edgeVerts_take_succ _ hcond]
    sep_step; sep_step
    all_goals first
      | exact hinv2
      | (rw [numPairs_succ, hkeep, hAg, hts, Nat.sub_sub])
      | (rw [hts])
      | (rw [hds]; push_cast; wr_omega)
  · obtain ⟨hi, hok, hlo, hmle, hverts⟩ := hinv
    have hiA : i = A.length := by wr_omega
    subst hiA
    simp only [List.take_length] at hmle hverts ⊢
    sep_run
  all_goals first
    | exact ⟨Nat.zero_le _, NumOk.init hV vo₀, rfl, by simp [lsSumInc], by simp [HGraph.edgeVerts]⟩
    | (rw [List.drop_zero]; push_cast; wr_omega)
    | skip

end MinorDecomp
