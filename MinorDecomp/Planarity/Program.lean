module

public import MinorDecomp.Planarity.Spec
public import MinorDecomp.Planarity.DfsOrientProg
public import MinorDecomp.Planarity.LowptProg
public import MinorDecomp.Planarity.SolverCorrect
public import MinorDecomp.Planarity.SolverProg
public import MinorDecomp.Planarity.EmbedMath
public import MinorDecomp.Planarity.EmbedProg
import MinorDecomp.Wram.MemStep
import MinorDecomp.Wram.LinkAuto
import MinorDecomp.Wram.StdLink
import MinorDecomp.Wram.FastArithHook

/-!
# Full Linear-Time Planarity Test with Spherical Embedding

This file links all verified Word-RAM phases of Brandes' Left-Right Planarity Test into the module
list `planarityModules`, with entry module `planarityEntryMod`, and proves `planarity_meets_placed`:
when these modules are placed in a host program, the entry `planarityEntry` meets
`(planaritySpec w).withCost fun G _ => planarityCost G.n G.m`.

## Phases linked
1. Trivial graphs (`G.n < 2`): `emitTrivialRot` writes `trivialRotSystem` in `O(1)` time.
2. Pass 1A (`dfsOrient`): DFS orientation, vertex heights, parent edges, and postorder in `O(n + m)`.
3. Pass 1B + 1C (`planarityLowpt`): `initLowpts`, `propLowpts`, `computeNestingDepth`, and
   `sortOutEdges` compute `(lowpt, lowpt2)` and nesting-depth-sorted outgoing CSR lists in `O(n + m)`.
4. Pass 2 (`planaritySolveWrap` → `solveAll`): Brandes' conflict-pair constraint solver and linear-time
   sign-forest resolution in `O(n + m)`. Returns `0` with `¬ G.EmbedsIn 2 True` on failure.
5. Pass 3 (`planarityEmbedWrap` → `embedProc`): linear-time embedding phase constructing a spherical
   rotation system `rotSystem h (buildRotSystem G D (outSorted D) side)` in `O(n + m)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp.Planarity

open Solver

/-! ## 1. Bridge lemmas from `DfsState.Inv.toDfsForest` and `Assn.free` carving -/

section Bridge

private theorem dfsState_edgeKind_ne_zero {G : Graph} (hG : G.IsSimple) {st : DfsState}
    (hinv : st.Inv G) (hsp0 : st.sp = 0) (hall : ∀ v < G.n, st.height.getD v 0 < G.n)
    {e : ℕ} (he : e < G.m) : st.edgeKind.getD e 0 ≠ 0 := by
  have hall_done : ∀ v < G.n, v ∈ st.postOrder.take st.postCnt := by
    intro v hv
    rcases (hinv.visited_iff v hv).mp (hall v hv) with h | h
    · rw [hsp0, List.take_zero] at h; cases h
    · exact h
  have hjoins : Joins (G.edge ⟨e, he⟩) (G.edge ⟨e, he⟩).1 (G.edge ⟨e, he⟩).2 := Or.inl ⟨rfl, rfl⟩
  obtain ⟨hu_lt, j, hj_lo, hj_hi, hje⟩ := DfsState.exists_inc_of_joins hG he hjoins
  have hfin := hinv.done_finished _ (hall_done _ hu_lt)
  have hori := hinv.scanned_oriented _ hu_lt j hj_lo (by wr_omega)
  rwa [hje] at hori

private theorem heightList_toDfsForest {G : Graph} (hG : G.IsSimple) {st : DfsState}
    (hinv : st.Inv G) (hsp0 : st.sp = 0) (hall : ∀ v < G.n, st.height.getD v 0 < G.n) :
    heightList (hinv.toDfsForest hG hsp0 hall) = st.height := by
  apply List.ext_getElem (by simp [heightList, hinv.len_h])
  intro v hv _
  rw [length_heightList] at hv
  simp only [heightList, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem st.height 0 (by rw [hinv.len_h]; exact hv)

private theorem parentEdgeList_toDfsForest {G : Graph} (hG : G.IsSimple) {st : DfsState}
    (hinv : st.Inv G) (hsp0 : st.sp = 0) (hall : ∀ v < G.n, st.height.getD v 0 < G.n) :
    parentEdgeList (hinv.toDfsForest hG hsp0 hall) = st.parentEdge := by
  apply List.ext_getElem (by simp [parentEdgeList, hinv.len_pe])
  intro v hv _
  rw [length_parentEdgeList] at hv
  simp only [parentEdgeList, List.getElem_map, List.getElem_range]
  change (DfsState.parentOpt G.m st.parentEdge v).getD G.m =
    st.parentEdge[v]'(by rw [hinv.len_pe]; exact hv)
  have hps := hinv.parent_spec v hv
  have hvis := hall v hv
  rw [ite_eq_right (by wr_omega)] at hps
  have hpe_get : st.parentEdge.getD v G.m = st.parentEdge.getD v 0 := by
    rw [List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hv),
      List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hv)]
  have hpe_elem : st.parentEdge.getD v 0 = st.parentEdge[v]'(by rw [hinv.len_pe]; exact hv) :=
    List.getD_eq_getElem _ _ (by rw [hinv.len_pe]; exact hv)
  unfold DfsState.parentOpt
  rw [hpe_get, ← hpe_elem]
  rcases hps with ⟨hpm, _⟩ | ⟨e, he, hpe, _, _, _⟩
  · rw [hpm]; simp
  · rw [hpe]; simp [he]

private theorem edgeSrcList_toDfsForest {G : Graph} (hG : G.IsSimple) {st : DfsState}
    (hinv : st.Inv G) (hsp0 : st.sp = 0) (hall : ∀ v < G.n, st.height.getD v 0 < G.n) :
    edgeSrcList (hinv.toDfsForest hG hsp0 hall) = st.edgeSrc := by
  apply List.ext_getElem (by simp [edgeSrcList, hinv.len_src])
  intro e he _
  rw [length_edgeSrcList] at he
  simp only [edgeSrcList, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem st.edgeSrc 0 (by rw [hinv.len_src]; exact he)

private theorem edgeDstList_toDfsForest {G : Graph} (hG : G.IsSimple) {st : DfsState}
    (hinv : st.Inv G) (hsp0 : st.sp = 0) (hall : ∀ v < G.n, st.height.getD v 0 < G.n) :
    edgeDstList (hinv.toDfsForest hG hsp0 hall) = st.edgeDst := by
  apply List.ext_getElem (by simp [edgeDstList, hinv.len_dst])
  intro e he _
  rw [length_edgeDstList] at he
  simp only [edgeDstList, List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem st.edgeDst 0 (by rw [hinv.len_dst]; exact he)

private theorem edgeKindList_toDfsForest {G : Graph} (hG : G.IsSimple) {st : DfsState}
    (hinv : st.Inv G) (hsp0 : st.sp = 0) (hall : ∀ v < G.n, st.height.getD v 0 < G.n) :
    edgeKindList (hinv.toDfsForest hG hsp0 hall) = st.edgeKind := by
  apply List.ext_getElem (by simp [edgeKindList, hinv.len_kind])
  intro e he _
  rw [length_edgeKindList] at he
  simp only [edgeKindList, List.getElem_map, List.getElem_range]
  change (if decide (st.edgeKind.getD e 0 = 1) = true then 1 else 2) =
    st.edgeKind[e]'(by rw [hinv.len_kind]; exact he)
  have hne0 := dfsState_edgeKind_ne_zero hG hinv hsp0 hall he
  have hle2 := hinv.edge_kind_le e he
  have hget : st.edgeKind.getD e 0 = st.edgeKind[e]'(by rw [hinv.len_kind]; exact he) :=
    List.getD_eq_getElem _ _ (by rw [hinv.len_kind]; exact he)
  rw [hget] at hne0 hle2 ⊢
  by_cases h1 : st.edgeKind[e]'(by rw [hinv.len_kind]; exact he) = 1
  · simp [h1]
  · simp [h1]; wr_omega

private lemma pl_step_lt {a k r W : ℕ} (h : a + (k + r) < W) :
    a + k < W ∧ (a + k) + r < W := ⟨by wr_omega, by wr_omega⟩

private lemma pl_step_lt2 {a k1 k2 r W : ℕ} (h : a + ((k1 + k2) + r) < W) :
    a + k1 < W ∧ a + k1 + k2 < W ∧ (a + k1 + k2) + r < W :=
  ⟨by wr_omega, by wr_omega, by wr_omega⟩

private lemma pl_step_lt3 {a k1 k2 k3 r W : ℕ} (h : a + ((k1 + k2 + k3) + r) < W) :
    a + k1 < W ∧ a + k1 + k2 < W ∧ a + k1 + k2 + k3 < W ∧ (a + k1 + k2 + k3) + r < W :=
  ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

private theorem free_split (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  show Assn.list p (List.replicate (a + b) 0) =
    Assn.list p (List.replicate a 0) * Assn.list (p + a) (List.replicate b 0)
  rw [List.replicate_add, Assn.list_append, List.length_replicate]

private theorem free_cons {p p' q a b : ℕ} {P : Assn} (hp : p = p') (hq : p + a = q)
    (h : Assn.free q b = P) :
    Assn.free p (a + b) = Assn.free p' a * P := by
  rw [free_split, hq, hp, h]

private theorem free_cons_list {p p' q a b : ℕ} {P : Assn} (hp : p = p') (hq : p + a = q)
    (h : Assn.free q b = P) :
    Assn.free p (a + b) = Assn.list p' (List.replicate a 0) * P := by
  rw [free_split, hq, hp, h]; rfl

private theorem free_leaf_list {p p' a : ℕ} (hp : p = p') :
    Assn.free p a = Assn.list p' (List.replicate a 0) := by
  rw [hp]; rfl

private theorem free_leaf {p p' a : ℕ} (hp : p = p') :
    Assn.free p a = Assn.free p' a := by
  rw [hp]

end Bridge

/-! ## 2. Stage wrappers (`planarityLowpt`, `planaritySolveWrap`, `planarityEmbedWrap`) -/

/-- Wrapper for Pass 1B + 1C: carves `wLp` (`6n + 6m + 4` words) into `(lp1, lp2, outOff, outE)`
and scratch, computes lowpoints, nesting depth, and nesting-depth-sorted outgoing CSR arrays,
and drops the temporary bucket-sort scratch arrays on return. -/
wram_def planarityLowpt (initLpP propLpP compNdP sortOutP : ℕ)
    (o, ed, ht, pe, esrc, edst, ekind, post, n, m, wLp) {
  lp1 := wLp
  lp2 := lp1 + m
  outOff := lp2 + m
  outE := outOff + n + 1
  nd := outE + m
  perm0 := nd + m
  cnt1 := perm0 + m
  pos1 := cnt1 + n + n + 1
  byDepth := pos1 + n + n + 1
  pos2 := byDepth + m
  r := initLpP(ht, esrc, edst, ekind, lp1, lp2, m)
  r := propLpP(o, ed, pe, esrc, post, lp1, lp2, n, m)
  r := compNdP(ht, esrc, lp1, lp2, nd, m)
  r := sortOutP(esrc, nd, perm0, cnt1, pos1, byDepth, outOff, pos2, outE, n, m)
  return 0
}

def planarityLowptSpec (w : ℕ) : Spec (Sigma fun G : Graph => DfsForest G) where
  pre := fun ⟨G, D⟩ args =>
    ⨆ (o : ℕ) (ed : ℕ) (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (post : ℕ) (wLp : ℕ),
      ⌜args = [o, ed, ht, pe, esrc, edst, ekind, post, G.n, G.m, wLp] ∧
        G.IsSimple ∧ wLp + (6 * G.n + 6 * G.m + 4) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list o (incOffsets G) * Assn.list ed (incEdges G) *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list esrc (edgeSrcList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list post D.postOrder *
      Assn.free wLp (6 * G.n + 6 * G.m + 4)
  post := fun ⟨G, D⟩ args res =>
    ⨆ (o : ℕ) (ed : ℕ) (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (post : ℕ) (wLp : ℕ),
      ⌜args = [o, ed, ht, pe, esrc, edst, ekind, post, G.n, G.m, wLp] ∧ res = 0⌝ *
      Assn.list o (incOffsets G) * Assn.list ed (incEdges G) *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list esrc (edgeSrcList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list post D.postOrder *
      Assn.list wLp (lowptList D) *
      Assn.list (wLp + G.m) (lowpt2List D) *
      Assn.list (wLp + G.m + G.m) (outSortedOffsets D) *
      Assn.list (wLp + G.m + G.m + G.n + 1) (outSortedEdges D)

private theorem carve_lowpt_scratch {wLp lp2 outOff outE nd perm0 cnt1 pos1 byDepth pos2 n m : ℕ}
    (h2 : lp2 = wLp + m) (h3 : outOff = lp2 + m) (h4 : outE = outOff + n + 1)
    (h5 : nd = outE + m) (h6 : perm0 = nd + m) (h7 : cnt1 = perm0 + m)
    (h8 : pos1 = cnt1 + n + n + 1) (h9 : byDepth = pos1 + n + n + 1) (h10 : pos2 = byDepth + m) :
    Assn.free wLp (6 * n + 6 * m + 4) =
      Assn.list wLp (List.replicate m 0) *
      (Assn.list lp2 (List.replicate m 0) *
      (Assn.list outOff (List.replicate (n + 1) 0) *
      (Assn.list outE (List.replicate m 0) *
      (Assn.list nd (List.replicate m 0) *
      (Assn.list perm0 (List.replicate m 0) *
      (Assn.list cnt1 (List.replicate (2 * n + 1) 0) *
      (Assn.list pos1 (List.replicate (2 * n + 1) 0) *
      (Assn.list byDepth (List.replicate m 0) *
       Assn.list pos2 (List.replicate (n + 1) 0))))))))) := by
  have hsz : 6 * n + 6 * m + 4 =
      m + (m + ((n + 1) + (m + (m + (m + ((2 * n + 1) + ((2 * n + 1) + (m + (n + 1))))))))) := by
    wr_omega
  rw [hsz]
  exact free_cons_list rfl h2.symm
    (free_cons_list rfl h3.symm
    (free_cons_list rfl (by rw [h4, Nat.add_assoc])
    (free_cons_list rfl h5.symm
    (free_cons_list rfl h6.symm
    (free_cons_list rfl h7.symm
    (free_cons_list rfl (by rw [h8, Nat.two_mul, ← Nat.add_assoc, ← Nat.add_assoc])
    (free_cons_list rfl (by rw [h9, Nat.two_mul, ← Nat.add_assoc, ← Nat.add_assoc])
    (free_cons_list rfl h10.symm
    (free_leaf_list rfl)))))))))

theorem planarityLowpt_meets {w : ℕ} {p : Program} {f initLpP propLpP compNdP sortOutP : ℕ}
    (hp : p.procs[f]? = some (planarityLowpt initLpP propLpP compNdP sortOutP))
    (hinit : Meets w p initLpP ((initLowptsSpec w).withCost fun x _ => 60 * x.1.m + 20))
    (hprop : Meets w p propLpP ((propLowptsSpec w).withCost fun x _ => propLowptsCost x.1.n x.1.m))
    (hnd : Meets w p compNdP ((computeNestingDepthSpec w).withCost fun x _ => 65 * x.1.m + 20))
    (hsort : Meets w p sortOutP ((sortOutEdgesSpec w).withCost fun x _ => sortOutEdgesCost x.1.n x.1.m)) :
    Meets w p f ((planarityLowptSpec w).withCost fun x _ => 300 * x.1.n + 650 * x.1.m + 650) := by
  sep_enter ⟨G, D⟩ with hG hfit hw
  have hrem : wLp + (G.m + (G.m + ((G.n + 1) + (G.m + (G.m + (G.m +
      ((G.n + G.n + 1) + ((G.n + G.n + 1) + (G.m + (G.n + 1)))))))))) < 2 ^ w := by wr_omega
  sep_step -- lp1
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hlp2] at hrem; clear h1 -- lp2
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← houtOff] at hrem; clear h1 -- outOff
  obtain ⟨h1, h2, hrem⟩ := pl_step_lt2 hrem; sep_step; rw [← houtE] at hrem; clear h1 h2 -- outE
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hnd_1] at hrem; clear h1 -- nd
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hperm0] at hrem; clear h1 -- perm0
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hcnt1] at hrem; clear h1 -- cnt1
  obtain ⟨h1, h2, h3, hrem⟩ := pl_step_lt3 hrem; sep_step; rw [← hpos1] at hrem; clear h1 h2 h3 -- pos1
  obtain ⟨h1, h2, h3, hrem⟩ := pl_step_lt3 hrem; sep_step; rw [← hbyDepth] at hrem; clear h1 h2 h3 -- byDepth
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; clear h1 hrem -- pos2
  sep_apply carve_lowpt_scratch (wLp := wLp) (lp2 := lp2) (outOff := outOff) (outE := outE)
    (nd := nd) (perm0 := perm0) (cnt1 := cnt1) (pos1 := pos1) (byDepth := byDepth) (pos2 := pos2)
    (n := G.n) (m := G.m) hlp2 houtOff houtE hnd_1 hperm0 hcnt1 hpos1 hbyDepth hpos2
  sep_step from ⟨G, D, List.replicate G.m 0, List.replicate G.m 0⟩ -- initLpP
  sep_step from ⟨G, D⟩ -- propLpP
  sep_step from ⟨G, D, List.replicate G.m 0⟩ -- compNdP
  sep_step from ⟨G, D, List.replicate G.m 0, List.replicate (2 * G.n + 1) 0,
      List.replicate G.m 0, List.replicate (G.n + 1) 0, List.replicate G.m 0⟩ -- sortOutP
  have houtOff_eq : outOff = wLp + G.m + G.m := by rw [houtOff, hlp2]
  have houtE_eq : outE = wLp + G.m + G.m + G.n + 1 := by rw [houtE, houtOff_eq]
  sep_apply congrArg (fun p => Assn.list p (lowpt2List D)) hlp2
  sep_apply congrArg (fun p => Assn.list p (outSortedOffsets D)) houtOff_eq
  sep_apply congrArg (fun p => Assn.list p (outSortedEdges D)) houtE_eq
  sep_run
  simp only [propLowptsCost, sortOutEdgesCost]; wr_omega

/-- Wrapper for Pass 2 (constraint solver): carves `wSol` (`6m + 2` words) into the solver stack
and sign-forest arrays, runs `solveAll`, drops `wSol` on return, and yields `side` (when `res = 1`)
or a proof `¬ G.EmbedsIn 2 True` (when `res = 0`). -/
wram_def planaritySolveWrap (solveAllP : ℕ)
    (ht, pe, edst, ekind, lp1, outOff, outE, side, n, m, wSol) {
  ref := wSol
  flip := ref + m
  sLLo := flip + m
  sLHi := sLLo + m
  sRLo := sLHi + m
  sRHi := sRLo + m
  buf := sRHi + m
  ok := solveAllP(ht, pe, edst, ekind, lp1, outOff, outE, ref, flip,
                  sLLo, sLHi, sRLo, sRHi, buf, side, n, m)
  if ok == 0 {
    return 0
  } else {
    return 1
  }
}

def planaritySolveWrapSpec (w : ℕ) : Spec (Sigma fun G : Graph => DfsForest G) where
  pre := fun ⟨G, D⟩ args =>
    ⨆ (ht : ℕ) (pe : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (side : ℕ) (wSol : ℕ),
      ⌜args = [ht, pe, edst, ekind, lp1, outOff, outE, side, G.n, G.m, wSol] ∧
        G.IsSimple ∧ G.n + 1 < 2 ^ w ∧ wSol + (6 * G.m + 2) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) *
      Assn.list side (List.replicate G.m 0) * Assn.free wSol (6 * G.m + 2)
  post := fun ⟨G, D⟩ args res =>
    ⨆ (ht : ℕ) (pe : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (outOff : ℕ) (outE : ℕ)
      (side : ℕ) (wSol : ℕ),
      ⌜args = [ht, pe, edst, ekind, lp1, outOff, outE, side, G.n, G.m, wSol] ∧
        (res = 0 ∨ res = 1)⌝ *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list edst (edgeDstList D) * Assn.list ekind (edgeKindList D) *
      Assn.list lp1 (lowptList D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) *
      if res = 0 then
        ⌜¬ G.EmbedsIn 2 True⌝
      else
        ⨆ (sd : ℕ → Bool),
          ⌜D.IsLRPartition sd ∧ LowptUniform D sd⌝ *
          Assn.list side (sideList G.m sd)

private theorem carve_solver_scratch {wSol flip sLLo sLHi sRLo sRHi buf m : ℕ}
    (h1 : flip = wSol + m) (h2 : sLLo = flip + m) (h3 : sLHi = sLLo + m)
    (h4 : sRLo = sLHi + m) (h5 : sRHi = sRLo + m) (h6 : buf = sRHi + m) :
    Assn.free wSol (6 * m + 2) =
      Assn.list wSol (List.replicate m 0) *
      (Assn.list flip (List.replicate m 0) *
      (Assn.list sLLo (List.replicate m 0) *
      (Assn.list sLHi (List.replicate m 0) *
      (Assn.list sRLo (List.replicate m 0) *
      (Assn.list sRHi (List.replicate m 0) *
       Assn.list buf (List.replicate 2 0)))))) := by
  have hsz : 6 * m + 2 = m + (m + (m + (m + (m + (m + 2))))) := by wr_omega
  rw [hsz]
  exact free_cons_list rfl h1.symm
    (free_cons_list rfl h2.symm
    (free_cons_list rfl h3.symm
    (free_cons_list rfl h4.symm
    (free_cons_list rfl h5.symm
    (free_cons_list rfl h6.symm
    (free_leaf_list rfl))))))

theorem planaritySolveWrap_meets {w : ℕ} {p : Program} {f solveAllP : ℕ}
    (hp : p.procs[f]? = some (planaritySolveWrap solveAllP))
    (hsa : Meets w p solveAllP ((solveAllSpec w).withCost fun x _ => solveAllCost x.1.n x.1.m)) :
    Meets w p f ((planaritySolveWrapSpec w).withCost fun x _ => 3450 * x.1.n + 3950 * x.1.m + 700) := by
  sep_enter ⟨G, D⟩ with hG hnfit hfit hw
  have hout := outSorted_isOutSorted hG D
  have hrem : wSol + (G.m + (G.m + (G.m + (G.m + (G.m + (G.m + 2)))))) < 2 ^ w := by wr_omega
  sep_step -- ref
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hflip] at hrem; clear h1 -- flip
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hsLLo] at hrem; clear h1 -- sLLo
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hsLHi] at hrem; clear h1 -- sLHi
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hsRLo] at hrem; clear h1 -- sRLo
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hsRHi] at hrem; clear h1 -- sRHi
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; clear h1 hrem -- buf
  sep_apply carve_solver_scratch (wSol := wSol) (flip := flip) (sLLo := sLLo) (sLHi := sLHi)
    (sRLo := sRLo) (sRHi := sRHi) (buf := buf) (m := G.m)
    hflip hsLLo hsLHi hsRLo hsRHi hbuf
  sep_step from ⟨G, D, List.replicate G.m 0, List.replicate G.m 0,
      List.replicate G.m 0, List.replicate G.m 0, List.replicate G.m 0, List.replicate G.m 0,
      List.replicate 2 0, List.replicate G.m 0⟩ -- solveAllP
  cases hsa_res : solveAll D (outSorted D) with
  | none =>
    have hnot_emb : ¬ G.EmbedsIn 2 True := fun hemb => by
      have hlr := (hasLRPartition_iff_embedsIn_sphere hG D).mpr hemb
      have hsome := solveAll_complete hG hout hlr
      rw [hsa_res] at hsome; cases hsome
    sep_step -- if ok == 0 (true)
    sep_run
    simp only [↓reduceIte]
    sep_entail
    simp only [solveAllCost]; wr_omega
  | some F =>
    obtain ⟨_, hlr, hunif⟩ := solveAll_sound hG hout hsa_res
    sep_step -- if ok == 0 (false)
    sep_run
    simp only [Nat.one_ne_zero, ↓reduceIte]
    sep_entail
    simp only [solveAllCost]; wr_omega

/-- Wrapper for Pass 3 (embedding phase): carves `wEmb` (`12n + 13m + 3` words) into the 15
embedding scratch arrays and invokes `embedProc` to write `rotSystem h (buildRotSystem ...)`. -/
wram_def planarityEmbedWrap (embedP : ℕ)
    (ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, side, n, m, h, wEmb) {
  nm := n + m
  lp1E := wEmb
  lp2E := lp1E + m
  roots := lp2E + m
  extPe := roots + n
  extSrc := extPe + n
  extDst := extSrc + nm
  extKind := extDst + nm
  outExtOff := extKind + nm
  outExtE := outExtOff + n + 1
  actChild := outExtE + nm
  backSeq := actChild + n
  backSlot := backSeq + m
  inOff := backSlot + m
  inPos := inOff + nm + nm + 1
  inE := inPos + nm + nm + 1
  r := embedP(ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, side,
              lp1E, lp2E, roots, extPe, extSrc, extDst, extKind,
              outExtOff, outExtE, actChild, backSeq, backSlot, inOff, inPos, inE, n, m, h)
  return 0
}

def planarityEmbedWrapSpec (w : ℕ) :
    Spec (Sigma fun G : Graph => DfsForest G × (ℕ → Bool)) where
  pre := fun ⟨G, D, side⟩ args =>
    ⨆ (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ)
      (outOff : ℕ) (outE : ℕ) (post : ℕ) (sideA : ℕ) (h : ℕ) (wEmb : ℕ),
      ⌜args = [ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, sideA,
          G.n, G.m, h, wEmb] ∧
        G.IsSimple ∧ 2 ≤ G.n ∧ D.IsLRPartition side ∧ LowptUniform D side ∧
        h + 7 * (G.n + G.m + 2) < 2 ^ w ∧
        wEmb + (12 * G.n + 13 * G.m + 3) < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list ht (heightList D) * Assn.list pe (parentEdgeList D) *
      Assn.list esrc (edgeSrcList D) * Assn.list edst (edgeDstList D) *
      Assn.list ekind (edgeKindList D) * Assn.list lp1 (lowptList D) *
      Assn.list lp2 (lowpt2List D) * Assn.list outOff (outSortedOffsets D) *
      Assn.list outE (outSortedEdges D) * Assn.list post D.postOrder *
      Assn.list sideA (sideList G.m side) *
      Assn.free h (7 * (G.n + G.m + 2)) *
      Assn.free wEmb (12 * G.n + 13 * G.m + 3)
  post := fun ⟨G, D, side⟩ args res =>
    ⨆ (ht : ℕ) (pe : ℕ) (esrc : ℕ) (edst : ℕ) (ekind : ℕ) (lp1 : ℕ) (lp2 : ℕ)
      (outOff : ℕ) (outE : ℕ) (post : ℕ) (sideA : ℕ) (h : ℕ) (wEmb : ℕ),
      ⌜args = [ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, sideA,
          G.n, G.m, h, wEmb] ∧ res = 0⌝ *
      rotSystem h (buildRotSystem G D (outSorted D) side)

private theorem carve_embed_scratch
    {wEmb lp2E roots extPe extSrc extDst extKind outExtOff outExtE actChild backSeq backSlot
      inOff inPos inE n m : ℕ}
    (h1 : lp2E = wEmb + m) (h2 : roots = lp2E + m) (h3 : extPe = roots + n)
    (h4 : extSrc = extPe + n) (h5 : extDst = extSrc + (n + m)) (h6 : extKind = extDst + (n + m))
    (h7 : outExtOff = extKind + (n + m)) (h8 : outExtE = outExtOff + n + 1)
    (h9 : actChild = outExtE + (n + m)) (h10 : backSeq = actChild + n)
    (h11 : backSlot = backSeq + m) (h12 : inOff = backSlot + m)
    (h13 : inPos = inOff + (2 * (n + m) + 1)) (h14 : inE = inPos + (2 * (n + m) + 1)) :
    Assn.free wEmb (12 * n + 13 * m + 3) =
      Assn.list wEmb (List.replicate m 0) *
      (Assn.list lp2E (List.replicate m 0) *
      (Assn.list roots (List.replicate n 0) *
      (Assn.list extPe (List.replicate n 0) *
      (Assn.list extSrc (List.replicate (n + m) 0) *
      (Assn.list extDst (List.replicate (n + m) 0) *
      (Assn.list extKind (List.replicate (n + m) 0) *
      (Assn.list outExtOff (List.replicate (n + 1) 0) *
      (Assn.list outExtE (List.replicate (n + m) 0) *
      (Assn.list actChild (List.replicate n 0) *
      (Assn.list backSeq (List.replicate m 0) *
      (Assn.list backSlot (List.replicate m 0) *
      (Assn.list inOff (List.replicate (2 * (n + m) + 1) 0) *
      (Assn.list inPos (List.replicate (2 * (n + m) + 1) 0) *
       Assn.list inE (List.replicate m 0)))))))))))))) := by
  have hsz : 12 * n + 13 * m + 3 =
      m + (m + (n + (n + ((n + m) + ((n + m) + ((n + m) + ((n + 1) + ((n + m) +
        (n + (m + (m + ((2 * (n + m) + 1) + ((2 * (n + m) + 1) + m))))))))))))) := by wr_omega
  rw [hsz]
  exact free_cons_list rfl h1.symm
    (free_cons_list rfl h2.symm
    (free_cons_list rfl h3.symm
    (free_cons_list rfl h4.symm
    (free_cons_list rfl h5.symm
    (free_cons_list rfl h6.symm
    (free_cons_list rfl h7.symm
    (free_cons_list rfl (by rw [h8, Nat.add_assoc])
    (free_cons_list rfl h9.symm
    (free_cons_list rfl h10.symm
    (free_cons_list rfl h11.symm
    (free_cons_list rfl h12.symm
    (free_cons_list rfl h13.symm
    (free_cons_list rfl h14.symm
    (free_leaf_list rfl))))))))))))))

set_option maxHeartbeats 600000 in
theorem planarityEmbedWrap_meets {w : ℕ} {p : Program} {f embedP : ℕ}
    (hp : p.procs[f]? = some (planarityEmbedWrap embedP))
    (hemb : Meets w p embedP ((embedProcSpec w).withCost fun x _ => embedProcCost x.1.n x.1.m)) :
    Meets w p f ((planarityEmbedWrapSpec w).withCost fun x _ => 2450 * x.1.n + 2050 * x.1.m + 1450) := by
  sep_enter ⟨G, D, side⟩ with hG hn hlr hunif hhfit hwfit hw
  have hnm_fit : G.n + G.m < 2 ^ w := by wr_omega
  sep_step -- nm
  have hrem : wEmb + (G.m + (G.m + (G.n + (G.n + (nm + (nm + (nm + ((G.n + 1) + (nm +
      (G.n + (G.m + (G.m + ((nm + nm + 1) + ((nm + nm + 1) + G.m)))))))))))))) < 2 ^ w := by wr_omega
  sep_step -- lp1E
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hlp2E] at hrem; clear h1 -- lp2E
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hroots] at hrem; clear h1 -- roots
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hextPe] at hrem; clear h1 -- extPe
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hextSrc] at hrem; clear h1 -- extSrc
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; clear h1 -- extDst (`extSrc + nm`)
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hextKind] at hrem; clear h1 -- extKind
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; clear h1 -- outExtOff (`extKind + nm`)
  obtain ⟨h1, h2, hrem⟩ := pl_step_lt2 hrem; sep_step; rw [← houtExtE] at hrem; clear h1 h2 -- outExtE
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; clear h1 -- actChild (`outExtE + nm`)
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hbackSeq] at hrem; clear h1 -- backSeq
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hbackSlot] at hrem; clear h1 -- backSlot
  obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hinOff] at hrem; clear h1 -- inOff
  obtain ⟨h1, h2, h3, hrem⟩ := pl_step_lt3 hrem; sep_step; rw [← hinPos] at hrem; clear h1 h2 h3 -- inPos
  obtain ⟨h1, h2, h3, hrem⟩ := pl_step_lt3 hrem; sep_step; clear h1 h2 h3 hrem -- inE
  sep_apply carve_embed_scratch (wEmb := wEmb) (lp2E := lp2E) (roots := roots) (extPe := extPe)
    (extSrc := extSrc) (extDst := extSrc + nm) (extKind := extKind) (outExtOff := extKind + nm)
    (outExtE := outExtE) (actChild := outExtE + nm) (backSeq := backSeq) (backSlot := backSlot)
    (inOff := inOff) (inPos := inPos) (inE := inE) (n := G.n) (m := G.m)
    hlp2E hroots hextPe hextSrc (by rw [hnm]) (by rw [hextKind, hnm]) (by rw [hnm]) houtExtE
    (by rw [hnm]) hbackSeq hbackSlot hinOff
    (by rw [hinPos, hnm]; wr_omega) (by rw [hinE, hnm]; wr_omega)
  sep_step from ⟨G, D, side⟩ -- embedP
  sep_run
  simp only [embedProcCost]; wr_omega

/-! ## 3. Top-level entry procedure `planarityEntry` -/

/-- Entry procedure for the linear-time planarity test with spherical embedding. -/
wram_def planarityEntry (trivP dfsP lowptP solveP embP : ℕ) (o, nb, ed, n, m, h) {
  if n < 2 {
    r := trivP(h)
    return 1
  } else {
    nm := n + m
    nm2 := nm + 2
    s2 := nm2 + nm2
    s4 := s2 + s2
    s7 := s4 + s2 + nm2
    cur := h + s7
    ht := cur + n
    pe := ht + n
    esrc := pe + n
    edst := esrc + m
    ekind := edst + m
    stk := ekind + m
    post := stk + n
    wLp := post + n
    lp1 := wLp
    lp2 := lp1 + m
    outOff := lp2 + m
    outE := outOff + n + 1
    nm6 := nm + nm + nm + nm + nm + nm
    wSol := wLp + nm6 + 4
    m6 := m + m + m + m + m + m
    side := wSol + m6 + 2
    wEmb := side + m
    r := dfsP(o, nb, ed, cur, ht, pe, esrc, edst, ekind, stk, post, n, m)
    r := lowptP(o, ed, ht, pe, esrc, edst, ekind, post, n, m, wLp)
    ok := solveP(ht, pe, edst, ekind, lp1, outOff, outE, side, n, m, wSol)
    if ok == 0 {
      return 0
    } else {
      r := embP(ht, pe, esrc, edst, ekind, lp1, lp2, outOff, outE, post, side, n, m, h, wEmb)
      return 1
    }
  }
}

/-- Explicit linear cost bound for `planarityEntry`: `7500 * (n + m + 1)`. -/
def planarityCost (n m : ℕ) : ℕ := 7500 * (n + m + 1)

private theorem carve_planarity_space
    {h cur ht pe esrc edst ekind stk post wLp wSol side wEmb n m : ℕ}
    (h1 : cur = h + 7 * (n + m + 2)) (h2 : ht = cur + n) (h3 : pe = ht + n)
    (h4 : esrc = pe + n) (h5 : edst = esrc + m) (h6 : ekind = edst + m)
    (h7 : stk = ekind + m) (h8 : post = stk + n) (h9 : wLp = post + n)
    (h10 : wSol = wLp + (6 * n + 6 * m + 4)) (h11 : side = wSol + (6 * m + 2))
    (h12 : wEmb = side + m) :
    Assn.free h (planaritySpace n m) =
      Assn.free h (7 * (n + m + 2)) *
      (Assn.list cur (List.replicate n 0) *
      (Assn.list ht (List.replicate n 0) *
      (Assn.list pe (List.replicate n 0) *
      (Assn.list esrc (List.replicate m 0) *
      (Assn.list edst (List.replicate m 0) *
      (Assn.list ekind (List.replicate m 0) *
      (Assn.list stk (List.replicate n 0) *
      (Assn.list post (List.replicate n 0) *
      (Assn.free wLp (6 * n + 6 * m + 4) *
      (Assn.free wSol (6 * m + 2) *
      (Assn.list side (List.replicate m 0) *
      (Assn.free wEmb (12 * n + 13 * m + 3) *
       Assn.free (wEmb + (12 * n + 13 * m + 3)) (34 * n + 28 * m + 105))))))))))))) := by
  unfold planaritySpace
  have hsz : 64 * (n + m + 2) =
      7 * (n + m + 2) + (n + (n + (n + (m + (m + (m + (n + (n +
        ((6 * n + 6 * m + 4) + ((6 * m + 2) + (m +
        ((12 * n + 13 * m + 3) + (34 * n + 28 * m + 105))))))))))))) := by wr_omega
  rw [hsz]
  exact free_cons rfl h1.symm
    (free_cons_list rfl h2.symm
    (free_cons_list rfl h3.symm
    (free_cons_list rfl h4.symm
    (free_cons_list rfl h5.symm
    (free_cons_list rfl h6.symm
    (free_cons_list rfl h7.symm
    (free_cons_list rfl h8.symm
    (free_cons_list rfl h9.symm
    (free_cons rfl h10.symm
    (free_cons rfl h11.symm
    (free_cons_list rfl h12.symm
    (free_cons rfl rfl
    (free_leaf rfl)))))))))))))

set_option maxHeartbeats 800000 in
theorem planarityEntry_meets {w : ℕ} {p : Program} {f trivP dfsP lowptP solveP embP : ℕ}
    (hp : p.procs[f]? = some (planarityEntry trivP dfsP lowptP solveP embP))
    (htriv : Meets w p trivP ((emitTrivialRotSpec w).withCost fun _ _ => 100))
    (hdfs : Meets w p dfsP ((dfsOrientSpec w).withCost fun G _ => dfsOrientCost G.n G.m))
    (hlp : Meets w p lowptP ((planarityLowptSpec w).withCost fun x _ => 300 * x.1.n + 650 * x.1.m + 650))
    (hsol : Meets w p solveP ((planaritySolveWrapSpec w).withCost fun x _ => 3450 * x.1.n + 3950 * x.1.m + 700))
    (hemb : Meets w p embP ((planarityEmbedWrapSpec w).withCost fun x _ => 2450 * x.1.n + 2050 * x.1.m + 1450)) :
    Meets w p f ((planaritySpec w).withCost fun G _ => planarityCost G.n G.m) := by
  sep_enter G with hG hfit
  have hpspace : planaritySpace G.n G.m = 64 * (G.n + G.m + 2) := rfl
  sep_step -- if n < 2
  · -- Trivial case `G.n < 2`
    have h14 : Assn.free h (planaritySpace G.n G.m) =
        Assn.free h 14 * Assn.free (h + 14) (planaritySpace G.n G.m - 14) := by
      conv_lhs => rw [show planaritySpace G.n G.m = 14 + (planaritySpace G.n G.m - 14) by
        rw [hpspace]; wr_omega]
      exact free_split h 14 _
    sep_apply h14
    sep_step from () -- trivP(h)
    sep_run
    simp only [Nat.one_ne_zero, ↓reduceIte]
    obtain ⟨hC, hS, hbn, hbm⟩ := trivialRotSystem_spec hG (by wr_omega)
    sep_entail
    simp only [planarityCost]; wr_omega
  · -- General case `2 ≤ G.n`
    have hn2 : 2 ≤ G.n := by wr_omega
    have hnm_w : G.n + G.m < 2 ^ w := by wr_linarith only [hfit, hpspace]
    sep_step -- nm
    have hnm2_w : nm + 2 < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm]
    sep_step -- nm2
    have hs2_w : (nm + 2) + (nm + 2) < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm]
    sep_step -- s2
    have hs4_w : s2 + s2 < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm, hs2]
    sep_step -- s4
    have hs7_w1 : (s2 + s2) + s2 < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm, hs2]
    have hs7_w2 : (s2 + s2) + s2 + (nm + 2) < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm, hs2]
    sep_step -- s7
    have hs7_eq : s7 = 7 * (G.n + G.m + 2) := by wr_linarith only [hnm, hs2, hs7]
    have hrem : h + (s7 + (G.n + (G.n + (G.n + (G.m + (G.m + (G.m + (G.n + (G.n +
        ((6 * G.n + 6 * G.m + 4) + ((6 * G.m + 2) + (G.m +
        ((12 * G.n + 13 * G.m + 3) + (34 * G.n + 28 * G.m + 105)))))))))))))) < 2 ^ w := by
      wr_linarith only [hfit, hpspace, hs7_eq]
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; clear h1 -- cur (`h + s7`)
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hht] at hrem; clear h1 -- ht
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hpe] at hrem; clear h1 -- pe
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hesrc] at hrem; clear h1 -- esrc
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hedst] at hrem; clear h1 -- edst
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hekind] at hrem; clear h1 -- ekind
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hstk] at hrem; clear h1 -- stk
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hpost] at hrem; clear h1 -- post
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hwLp] at hrem; clear h1 -- wLp
    have hlp_rem : wLp + (G.m + (G.m + ((G.n + 1) + (5 * G.n + 4 * G.m + 3)))) < 2 ^ w := by
      have : wLp + (6 * G.n + 6 * G.m + 4) < 2 ^ w := (pl_step_lt hrem).1
      wr_omega
    sep_step -- lp1
    obtain ⟨h1, hlp_rem⟩ := pl_step_lt hlp_rem; sep_step; rw [← hlp2] at hlp_rem; clear h1 -- lp2
    obtain ⟨h1, hlp_rem⟩ := pl_step_lt hlp_rem; sep_step; rw [← houtOff] at hlp_rem; clear h1 -- outOff
    obtain ⟨h1, h2, _⟩ := pl_step_lt2 hlp_rem; sep_step; clear h1 h2 hlp_rem -- outE
    have hnm6_1 : nm + nm < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm]
    have hnm6_2 : nm + nm + nm < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm]
    have hnm6_3 : nm + nm + nm + nm < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm]
    have hnm6_4 : nm + nm + nm + nm + nm < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm]
    have hnm6_5 : nm + nm + nm + nm + nm + nm < 2 ^ w := by wr_linarith only [hfit, hpspace, hnm]
    sep_step -- nm6
    clear hnm6_1 hnm6_2 hnm6_3 hnm6_4 hnm6_5
    have hnm6_eq : nm6 = 6 * G.n + 6 * G.m := by wr_linarith only [hnm, hnm6]
    have hrem' : wLp + ((nm6 + 4) + ((6 * G.m + 2) + (G.m +
        ((12 * G.n + 13 * G.m + 3) + (34 * G.n + 28 * G.m + 105))))) < 2 ^ w := by
      rw [hnm6_eq]; exact hrem
    obtain ⟨h1, h2, hrem⟩ := pl_step_lt2 hrem'; sep_step; rw [← hwSol] at hrem; clear h1 h2 hrem' -- wSol
    have hm6_1 : G.m + G.m < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hm6_2 : G.m + G.m + G.m < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hm6_3 : G.m + G.m + G.m + G.m < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hm6_4 : G.m + G.m + G.m + G.m + G.m < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hm6_5 : G.m + G.m + G.m + G.m + G.m + G.m < 2 ^ w := by wr_linarith only [hfit, hpspace]
    sep_step -- m6
    clear hm6_1 hm6_2 hm6_3 hm6_4 hm6_5
    have hm6_eq : m6 = 6 * G.m := by wr_linarith only [hm6]
    have hrem' : wSol + ((m6 + 2) + (G.m +
        ((12 * G.n + 13 * G.m + 3) + (34 * G.n + 28 * G.m + 105)))) < 2 ^ w := by
      rw [hm6_eq]; exact hrem
    obtain ⟨h1, h2, hrem⟩ := pl_step_lt2 hrem'; sep_step; rw [← hside] at hrem; clear h1 h2 hrem' -- side
    obtain ⟨h1, hrem⟩ := pl_step_lt hrem; sep_step; rw [← hwEmb] at hrem; clear h1 -- wEmb
    have hw2 : 2 < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hn1_fit : G.n + 1 < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hdfs_fit : G.n + 2 * G.m + 2 < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hh_fit : h + 7 * (G.n + G.m + 2) < 2 ^ w := by wr_linarith only [hfit, hpspace]
    have hwEmb_fit : wEmb + (12 * G.n + 13 * G.m + 3) < 2 ^ w := (pl_step_lt hrem).1
    have hwSol_fit : wSol + (6 * G.m + 2) < 2 ^ w := by wr_linarith only [hwEmb_fit, hside, hwEmb, hm6_eq]
    have hwLp_fit : wLp + (6 * G.n + 6 * G.m + 4) < 2 ^ w := by wr_linarith only [hwSol_fit, hwSol, hnm6_eq]
    clear hrem
    sep_apply carve_planarity_space (h := h) (cur := h + s7) (ht := ht) (pe := pe)
      (esrc := esrc) (edst := edst) (ekind := ekind) (stk := stk) (post := post)
      (wLp := wLp) (wSol := wSol) (side := side) (wEmb := wEmb) (n := G.n) (m := G.m)
      (by rw [hs7_eq]) hht hpe hesrc hedst hekind hstk hpost hwLp
      (by rw [hwSol, hnm6_eq, Nat.add_assoc]) (by rw [hside, hm6_eq, Nat.add_assoc]) hwEmb
    sep_step from G -- dfsP
    obtain ⟨D, hD_eq⟩ : ∃ D : DfsForest G,
        D = ‹DfsState.Inv G st›.toDfsForest hG ‹st.sp = 0›
          ‹∀ u < G.n, st.height.getD u 0 < G.n› := ⟨_, rfl⟩
    have hht_eq : st.height = heightList D := by
      rw [hD_eq]; exact (heightList_toDfsForest hG ‹DfsState.Inv G st› ‹st.sp = 0› _).symm
    have hpe_eq : st.parentEdge = parentEdgeList D := by
      rw [hD_eq]; exact (parentEdgeList_toDfsForest hG ‹DfsState.Inv G st› ‹st.sp = 0› _).symm
    have hsrc_eq : st.edgeSrc = edgeSrcList D := by
      rw [hD_eq]; exact (edgeSrcList_toDfsForest hG ‹DfsState.Inv G st› ‹st.sp = 0› _).symm
    have hdst_eq : st.edgeDst = edgeDstList D := by
      rw [hD_eq]; exact (edgeDstList_toDfsForest hG ‹DfsState.Inv G st› ‹st.sp = 0› _).symm
    have hkind_eq : st.edgeKind = edgeKindList D := by
      rw [hD_eq]; exact (edgeKindList_toDfsForest hG ‹DfsState.Inv G st› ‹st.sp = 0› _).symm
    have hpost_eq : st.postOrder = D.postOrder := by rw [hD_eq]; rfl
    rw [hht_eq, hpe_eq, hsrc_eq, hdst_eq, hkind_eq, hpost_eq]
    clear hD_eq hht_eq hpe_eq hsrc_eq hdst_eq hkind_eq hpost_eq
    have hunf_inc : incArrays o nb ed G =
        Assn.list o (incOffsets G) * Assn.list nb (incNbrs G) * Assn.list ed (incEdges G) := rfl
    sep_apply hunf_inc
    sep_step from ⟨G, D⟩ -- lowptP
    sep_apply hunf_inc.symm
    rw [hlp2.symm, houtOff.symm, houtE.symm]
    sep_step from ⟨G, D⟩ -- solveP
    sep_step -- if ok == 0
    · -- Non-planar (`ok = 0`)
      clear htriv hdfs hlp hsol hemb
      simp only [hcond_1, ↓reduceIte]
      sep_run
      simp only [↓reduceIte]
      sep_entail
      simp only [dfsOrientCost, planarityCost]; push_cast
      wr_linarith only [Int.natCast_nonneg G.n, Int.natCast_nonneg G.m]
    · -- Planar (`ok = 1`)
      have hok1 : ok = 1 := by
        rcases ‹ok = 0 ∨ ok = 1› with h0 | h1
        · exact absurd h0 ‹ok ≠ 0›
        · exact h1
      simp only [hok1, Nat.one_ne_zero, ↓reduceIte]
      sep_step from ⟨G, D, sd⟩ -- embP
      clear htriv hdfs hlp hsol hemb
      sep_run
      simp only [Nat.one_ne_zero, ↓reduceIte]
      have hout := outSorted_isOutSorted hG D
      obtain ⟨hC, hS, hbn, hbm⟩ := buildRotSystem_spec hG hout ‹D.IsLRPartition sd› ‹LowptUniform D sd›
      sep_entail
      simp only [dfsOrientCost, planarityCost]; push_cast
      wr_linarith only [Int.natCast_nonneg G.n, Int.natCast_nonneg G.m]

/-! ## 4. Module linking and the main theorem (`planarity_meets_placed`) -/

/-- Entry module for the planarity test, placing `planarityEntry` at index `0`. -/
def planarityEntryMod : Module String :=
  ⟨[("planarityEntry", fun idx =>
      planarityEntry (idx "emitTrivialRot") (idx "dfsOrient")
        (idx "planarityLowpt") (idx "planaritySolveWrap") (idx "planarityEmbedWrap")),
    ("planarityLowpt", fun idx =>
      planarityLowpt (idx "initLowpts") (idx "propLowpts")
        (idx "computeNestingDepth") (idx "sortOutEdges")),
    ("planaritySolveWrap", fun idx => planaritySolveWrap (idx "solveAll")),
    ("planarityEmbedWrap", fun idx => planarityEmbedWrap (idx "embedProc"))]⟩

/-- All modules of the planarity test. -/
def planarityModules : List (Module String) :=
  [planarityEntryMod, arrayMod, bucketMod, dfsOrientMod, lowptMod, solverMod, embedMod]

/-- Correctness and linear cost when the planarity routines are placed in a host program. -/
theorem planarity_meets_placed (w : ℕ) {p : Program} {idx : String → ℕ}
    (hP_entry : planarityEntryMod.Placed p idx) (hP_arr : arrayMod.Placed p idx)
    (hP_bkt : bucketMod.Placed p idx) (hP_dfs : dfsOrientMod.Placed p idx)
    (hP_lp : lowptMod.Placed p idx) (hP_sol : solverMod.Placed p idx)
    (hP_emb : embedMod.Placed p idx) :
    Meets w p (idx "planarityEntry") ((planaritySpec w).withCost fun G _ => planarityCost G.n G.m) := by
  -- `arrayMod` primitives
  have hcopy := Wram.arrayMod_copy_meets (w := w) hP_arr
  have hfill := Wram.arrayMod_fill_meets (w := w) hP_arr
  have hrev := reverse_meets (w := w) (get_proc hP_arr "reverse")
  have hpre := Wram.arrayMod_prefixSums_meets (w := w) hP_arr
  -- `bucketMod`
  have hfillRng := fillRange_meets (w := w) (get_proc hP_bkt "fillRange")
  have hbcnt := bcount_meets (w := w) (get_proc hP_bkt "bcount")
  have hbscat := bscatterProc_meets (w := w) (get_proc hP_bkt "bscatterProc")
  have hbg := bucketGroup_meets (get_proc hP_bkt "bucketGroup") hbcnt hpre hcopy hbscat
  -- `dfsOrientMod`
  have hroot := dfsFromRoot_meets (w := w) (get_proc hP_dfs "dfsFromRoot")
  have hdfs := dfsOrient_meets (get_proc hP_dfs "dfsOrient") hcopy hfill hroot
  -- `lowptMod`
  have hinitLp := initLowpts_meets (w := w) (get_proc hP_lp "initLowpts")
  have hscan := scanChildLowpts_meets (w := w) (get_proc hP_lp "scanChildLowpts")
  have hpropLp := propLowpts_meets (get_proc hP_lp "propLowpts") hscan
  have hcompNd := computeNestingDepth_meets (w := w) (get_proc hP_lp "computeNestingDepth")
  have hsortOut := sortOutEdges_meets (get_proc hP_lp "sortOutEdges") hfillRng hbg
  -- `solverMod`
  have hhasAbove := hasAboveProc_meets (w := w) (get_proc hP_sol "hasAbove")
  have hhasAtLeast := hasAtLeastProc_meets (w := w) (get_proc hP_sol "hasAtLeast")
  have hlinkInt := linkIntervalsProc_meets (w := w) (get_proc hP_sol "linkIntervals")
  have htrimInt := trimIntervalProc_meets (w := w) (get_proc hP_sol "trimInterval")
  have htrimStk := trimStackProc_meets (get_proc hP_sol "trimStack") hhasAtLeast htrimInt
  have hcolStep := collapseStepProc_meets (get_proc hP_sol "collapseStep") hhasAbove hlinkInt
  have hcolChild := collapseChildProc_meets (get_proc hP_sol "collapseChild") hcolStep
  have hmergeOnto := mergeOntoStackProc_meets (get_proc hP_sol "mergeOntoStack") hhasAbove hlinkInt
  have hgetRep := getLowptRepProc_meets (w := w) (get_proc hP_sol "getLowptRep")
  have hmergeSib := mergeSiblingProc_meets (get_proc hP_sol "mergeSibling") hgetRep hcolChild hmergeOnto
  have hsolveE := solveEdgeProc_meets (get_proc hP_sol "solveEdge") hmergeSib htrimStk
  have hsolveV := solveVertexProc_meets (get_proc hP_sol "solveVertex") hsolveE hmergeSib htrimStk
  have hresSide := resolveSideProc_meets (get_proc hP_sol "resolveSide") hfill
  have hsolveAll := solveAllProc_meets (get_proc hP_sol "solveAll") hfill hsolveV hresSide
  -- `embedMod`
  have htriv := emitTrivialRot_meets (w := w) (get_proc hP_emb "emitTrivialRot")
  have hscanW := scanWitnesses_meets (w := w) (get_proc hP_emb "scanWitnesses")
  have hcompW := computeWitnesses_meets (get_proc hP_emb "computeWitnesses") hscanW
  have hevalB := evalBucket_meets (w := w) (get_proc hP_emb "evalBucket")
  have hwireB := wireBridges_meets (w := w) (get_proc hP_emb "wireBridges")
  have hbuildT := buildExtTree_meets (get_proc hP_emb "buildExtTree") hwireB
  have happB := appendBridges_meets (w := w) (get_proc hP_emb "appendBridges")
  have happV := appendVertexOutOrdered_meets (get_proc hP_emb "appendVertexOutOrdered") hevalB
  have hbuildO := buildOutExt_meets (get_proc hP_emb "buildOutExt") happV happB
  have hcolB := collectBackProc_meets (w := w) (get_proc hP_emb "collectBack")
  have hemitE := emitEdgeRot_meets (w := w) (get_proc hP_emb "emitEdgeRot")
  have hemitVE := emitVertexEdges_meets (get_proc hP_emb "emitVertexEdges") hemitE
  have hemitVR := emitVertexRot_meets (get_proc hP_emb "emitVertexRot") hemitVE
  have hemitR := emitRotSystem_meets (get_proc hP_emb "emitRotSystem") hemitVR
  have hembPrep := embedPrepProc_meets (get_proc hP_emb "embedPrep") hcompW hbuildT hbuildO
  have hembFin := embedFinishProc_meets (get_proc hP_emb "embedFinish") hcolB hrev hfill hbg hemitR
  have hembP := embedProc_meets (get_proc hP_emb "embedProc") hembPrep hembFin
  -- `planarityEntryMod`
  have hlpW := planarityLowpt_meets (get_proc hP_entry "planarityLowpt") hinitLp hpropLp hcompNd hsortOut
  have hsolW := planaritySolveWrap_meets (get_proc hP_entry "planaritySolveWrap") hsolveAll
  have hembW := planarityEmbedWrap_meets (get_proc hP_entry "planarityEmbedWrap") hembP
  exact planarityEntry_meets (get_proc hP_entry "planarityEntry") htriv hdfs hlpW hsolW hembW

end MinorDecomp.Planarity
