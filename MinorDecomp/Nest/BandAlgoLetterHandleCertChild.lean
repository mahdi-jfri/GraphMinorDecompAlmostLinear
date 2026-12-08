module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertTabs
public import MinorDecomp.Nest.BandAlgoLetterChildCylTab
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder of the handle program (Lemma 10.7)

The handle program writes the words of the child cylinder of its band at level `0`
(`cyl'` of `letterHandleDet`). Here we show that these are the words of the child that
`BandSphereData.l107ChildOf` builds from the band data `lhData G` of the given objects `G`, once
the sphere of `G` is the sphere `lhSphW pc` of the program (`letterHandleDet_cyl`). We also show
that the tables of the program are the parts of the band data that the child reads
(`letterHandleDet_childParts`): the words of the sphere, the masks of the outstanding sets and of
the core, and the cuts and joins of the gap radial paths.

The proof feeds the tables of the program to `BandSphereData.letterChildCylDet_tab_eq`. Its
hypotheses are the facts of `BandAlgoLetterHandleCertTabs` (the tables are the parts of the
sphere), of `BandAlgoLetterHandleCertOut` (the outstanding masks), and of
`BandAlgoLetterChildSets` (at level `0` the vortex is the core with the outstanding sets, and the
center is the outstanding sets).
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.LetterKind

public section

/-! ## 1. Small facts about lists -/

/-- A mask of a set reads that set. -/
private theorem setMask_getD_ne_zero {N : ℕ} {X : Set ℕ} {v : ℕ} (hv : v < N) :
    (setMask N X).getD v 0 ≠ 0 ↔ v ∈ X := by
  classical
  rw [List.getD_eq_getElem _ _ (by simp [setMask, hv])]
  simp only [setMask, List.getElem_ofFn]
  split_ifs with h <;> simp [h]

/-- A list over `range n` is a list over `Fin n` when the entries agree. -/
private theorem range_map_eq_ofFn {α : Type*} (n : ℕ) (g : ℕ → α) (f : Fin n → α)
    (h : ∀ k : Fin n, g k.1 = f k) : (List.range n).map g = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact h ⟨i, by simpa using h1⟩

/-- A list is the list of its entries. -/
private theorem ofFn_getD_eq {N : ℕ} (l : List ℕ) (h : N = l.length) :
    List.ofFn (fun u : Fin N => l.getD u.1 0) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

/-! ## 2. The band data of the given objects -/

section Handle

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  {hrun : LetterHandleRunHit cc st run}
  (G : LetterHandleGiven H.hn idx.T idx.hR idx.arcChoice H.hs idx.hN idx.P
    ⟨idx.c, bandStep_c_lt H.hn H.hc_room⟩ H.hc_room (lhBlk idx H.hK) idx.L (fun _ => idx.n)
    (fun _ => idx.gap) (lhSetup hrun))

attribute [local irreducible] letterHandleSphereDet letterPasteRingDet letterRing8SkelDet

/-- **The band data of a handle band** built from its given objects `G`
(`letterHandleData_of_given`). -/
noncomputable abbrev lhData :=
  letterHandleData_of_given H.hn idx.T idx.hR idx.arcChoice H.hs idx.hN idx.P
    ⟨idx.c, bandStep_c_lt H.hn H.hc_room⟩ H.hc_room (lhBlk idx H.hK) H.hlink (fun _ => idx.n)
    (fun _ => idx.gap) (lhSetup hrun) G

/-- At level `0`, with no extra deletions and every vertex sent to the one opening, the
assignment is valid: there is one opening, and nothing is deleted. -/
theorem lhData_isAssign : (lhData G).IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) := by
  have ho : ∀ o : Fin (BandKind.letter .handle).openings, o = ⟨0, Nat.one_pos⟩ := fun o =>
    Fin.ext (Nat.lt_one_iff.mp (o.2 : o.1 < 1))
  exact ⟨by simp, fun o _ _ => by rw [ho o], fun _ _ _ _ _ => rfl⟩

/-- **The child of the band data at level `0`** (`BandSphereData.l107ChildOf`). -/
noncomputable abbrev lhChild (hA : (lhData G).IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) :=
  ((lhData G).l107ChildOf (m := 0) (q := 3 * idx.n) (Nat.zero_add _) hA ⟨0, Nat.one_pos⟩).some.ch

include G in
/-- The opening nodes of the pieces are not deleted: they are the opening nodes of the sphere of
`G` (`G.hports`), which are nodes of its map, and no node of the sphere is deleted
(`G.sph_Z`). -/
theorem lhGiven_ports_notZ :
    ∀ v ∈ (lhSetup hrun).openPorts, v ∉ (lhSetup hrun).Zs := fun v hv => by
  rw [← G.hports] at hv
  exact G.sph_Z.1 v (G.sph.port_isNode hv)

variable (pc : LetterHandlePasteCert hrun) (hG : G.sph = lhSphW pc)

include hG in
theorem lhData_sph (o : Fin (BandKind.letter .handle).openings) : (lhData G).sph o = lhSphW pc :=
  hG

/-! ## 3. The masks and lists of the program are those of the band data -/

/-- The outstanding vertex mask of the program is the mask of `Vout` of the band data. -/
theorem lhOutD_voutMask_eq :
    (lhOutD idx st).voutMask = setMask idx.S.graph.n (lhData G).Vout :=
  lhVoutMask_eq hrun (lhGiven_ports_notZ G)

/-- The outstanding edge mask of the program is the mask of `Eout` of the band data. -/
theorem lhOutD_eoutMask_eq :
    (lhOutD idx st).eoutMask = setMask idx.S.graph.m (lhData G).Eout :=
  lhEoutMask_eq hrun

include hG in
/-- The core vertex mask of the program is the mask of the core of the sphere of the band data. -/
theorem lhSpD_coreVTop_eq :
    (lhSpD idx st).lv.coreVTop = setMask idx.S.graph.n ((lhData G).sph ⟨0, Nat.one_pos⟩).coreV := by
  rw [lhData_sph G pc hG]
  exact lhSphW_coreVTop pc

include hG in
/-- The core edge mask of the program is the mask of the core edges of the sphere of the band
data. -/
theorem lhSpD_coreETop_eq :
    (lhSpD idx st).lv.coreETop = setMask idx.S.graph.m ((lhData G).sph ⟨0, Nat.one_pos⟩).coreE := by
  rw [lhData_sph G pc hG]
  exact lhSphW_coreETop pc

include hG in
/-- **The cuts of the program** are the cuts of the gap radial paths of the band data: the program
cuts each gap radial path at its first opening node (`bandCutDet_eq`). -/
theorem lhOutD_cut_eq : (lhOutD idx st).cut = List.ofFn ((lhData G).cut ⟨0, Nat.one_pos⟩) := by
  have hdef : (lhOutD idx st).cut = (List.range idx.n).map fun k =>
      if h : k < idx.n then
        bandCutDet (idx.P (idx.gap ⟨k, h⟩)) (markListMask idx.S.graph.n (lhOutD idx st).opening)
      else 0 := rfl
  rw [hdef]
  refine range_map_eq_ofFn _ _ _ fun k => ?_
  rw [dite_eq_left k.2, lhOutD_opening hrun, ← lhSphW_ports pc, ← lhData_sph G pc hG ⟨0, Nat.one_pos⟩]
  exact (lhData G).bandCutDet_eq ⟨0, Nat.one_pos⟩ k

include hG in
/-- An entry of the cuts of the program. -/
theorem lhOutD_cut_getD (k : Fin idx.n) :
    (lhOutD idx st).cut.getD k.1 0 = (lhData G).cut ⟨0, Nat.one_pos⟩ k := by
  rw [lhOutD_cut_eq G pc hG, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

include hG in
/-- **The joins of the program** are the joins of the gap radial paths of the band data: the program
reads the top level cycle and the top trace of the sphere (`bandJoinDet_eq`). -/
theorem lhOutD_join_eq : (lhOutD idx st).join = List.ofFn ((lhData G).join ⟨0, Nat.one_pos⟩) := by
  have hdef : (lhOutD idx st).join = (List.range idx.n).map fun k =>
      if h : k < idx.n then
        bandJoinDet (idx.P (idx.gap ⟨k, h⟩)) ((lhOutD idx st).cut.getD k 0)
          (markListMask idx.S.graph.n ((lhSpD idx st).D.getD (3 * idx.n + 1) ⟨[], []⟩).verts)
          (markListMask idx.S.graph.n
            ((lcFlagsFin (lhSpD idx st).A_sph ((lhSpD idx st).lv.Γ.getD (3 * idx.n + 1) [])).map
              fun z => (lhSpD idx st).A_sph.labN z.1 - 1))
      else 0 := rfl
  rw [hdef]
  refine range_map_eq_ofFn _ _ _ fun k => ?_
  rw [dite_eq_left k.2, lhOutD_cut_getD G pc hG k, lhSphW_topList pc,
    show 3 * idx.n + 1 = (BandSphere.top idx.n).1 from rfl, lhSphW_D pc,
    ← lhData_sph G pc hG ⟨0, Nat.one_pos⟩]
  exact (lhData G).bandJoinDet_eq ⟨0, Nat.one_pos⟩ k

include hG in
/-- An entry of the joins of the program. -/
theorem lhOutD_join_getD (k : Fin idx.n) :
    (lhOutD idx st).join.getD k.1 0 = (lhData G).join ⟨0, Nat.one_pos⟩ k := by
  rw [lhOutD_join_eq G pc hG, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

include hG in
/-- **The vortex vertex mask of the program** marks the vortex of the child at level `0`: the core
of the sphere with the outstanding vertices (`holeV_zero`). -/
theorem lhOutD_holeV_iff : ∀ v < idx.S.graph.n, (lhOutD idx st).holeVMask.getD v 0 ≠ 0 ↔
    v ∈ (lhData G).holeV 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩ := by
  intro v hv
  change (orMasks idx.S.graph.n (lhSpD idx st).lv.coreVTop (lhOutD idx st).voutMask).getD v 0 ≠ 0 ↔ _
  rw [orMasks_getD_ne_zero _ _ _ hv, lhSpD_coreVTop_eq G pc hG, lhOutD_voutMask_eq G,
    setMask_getD_ne_zero hv, setMask_getD_ne_zero hv, (lhData G).holeV_zero _ (fun _ => rfl)]
  exact Iff.rfl

include hG in
/-- **The vortex edge mask of the program** marks the vortex edges of the child at level `0`. -/
theorem lhOutD_holeE_iff : ∀ e < idx.S.graph.m, (lhOutD idx st).holeEMask.getD e 0 ≠ 0 ↔
    e ∈ (lhData G).holeE 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩ := by
  intro e he
  change (orMasks idx.S.graph.m (lhSpD idx st).lv.coreETop (lhOutD idx st).eoutMask).getD e 0 ≠ 0 ↔ _
  rw [orMasks_getD_ne_zero _ _ _ he, lhSpD_coreETop_eq G pc hG, lhOutD_eoutMask_eq G,
    setMask_getD_ne_zero he, setMask_getD_ne_zero he, (lhData G).holeE_zero _ (fun _ => rfl)]
  exact Iff.rfl

/-- The center vertices that the program passes are those of the child at level `0`: the
outstanding vertices (`ctrV_zero`). -/
theorem lhOutD_ctrV : ascCompactList idx.S.graph.n (lhOutD idx st).voutMask =
    setList idx.S.graph.n ((lhData G).ctrV 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩) := by
  rw [(lhData G).ctrV_zero _ (fun _ => rfl)]
  exact ascCompactList_eq_setList fun v hv => by
    rw [lhOutD_voutMask_eq G, setMask_getD_ne_zero hv]

/-- The center edges that the program passes are those of the child at level `0`: the
outstanding edges (`ctrE_zero`). -/
theorem lhOutD_ctrE : ascCompactList idx.S.graph.m (lhOutD idx st).eoutMask =
    setList idx.S.graph.m ((lhData G).ctrE 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩) := by
  rw [(lhData G).ctrE_zero _ (fun _ => rfl)]
  exact ascCompactList_eq_setList fun e he => by
    rw [lhOutD_eoutMask_eq G, setMask_getD_ne_zero he]

/-! ## 4. The child cylinder -/

include hG in
/-- **The child cylinder words of the handle program** are the words of the child
`lhChild G hA` of the band data at level `0`, with the radial paths of the child
(`letterChildCylDet_tab_eq`). -/
theorem letterHandleDet_cyl
    (hA : (lhData G).IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) :
    (letterHandleDet idx st).cyl' =
      encodeCylinder (lhChild G hA).T_c (lhChild G hA).hR_c (lhChild G hA).arcChoice_c
        (lhChild G hA).hN_c ((lhData G).childRay (hP := H.hP)
          (hmq := (by wr_omega : 0 + 3 * idx.n = 3 * idx.n)) (lhChild G hA)) := by
  have hsph := lhData_sph G pc hG ⟨0, Nat.one_pos⟩
  change (lhOutD idx st).cyl' = _
  refine (lhData G).letterChildCylDet_tab_eq H.hP (by wr_omega) hA ⟨0, Nat.one_pos⟩ rfl ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ (holeVMask := (lhOutD idx st).holeVMask)
    (holeEMask := (lhOutD idx st).holeEMask) (lhOutD_holeV_iff G pc hG)
    (lhOutD_holeE_iff G pc hG) (opening := (lhOutD idx st).opening) ?_ (lhOutD_ctrV G)
    (lhOutD_ctrE G) ?_ rfl rfl rfl (fun _ => rfl) _
  · rw [hsph]; exact lhSphW_M pc
  · rw [hsph]; exact lhSphW_Γtop pc
  · rw [hsph]; exact lhSphW_fOpen pc
  · rw [hsph]; exact lhSphW_cells pc
  · rw [hsph]; exact lhSphW_faceAs pc
  · rw [hsph]; exact lhSphW_faceBs pc
  · have key : ∀ B : BandSphere idx.S.graph idx.n, B = lhSphW pc →
        ∀ k : Fin B.cells.length, ∀ a ∈ B.cells[k].ports, ∀ b ∈ B.cells[k].ports, a ≠ b →
          (lhSpD idx st).sphChord k.1 a b = ((B.refs k).chord a b).1 := by
      rintro B rfl
      exact lhSphW_chord pc
    exact key _ hsph
  · rw [hsph]; exact fun i => lhSphW_D pc ⟨i.1, by wr_omega⟩
  · have key : ∀ B : BandSphere idx.S.graph idx.n, B = lhSphW pc →
        ∀ i : Fin (3 * idx.n), ∀ e < idx.S.graph.m,
          (((lhSpD idx st).lv.coreE.getD i.1 []).getD e 0 = 1 ↔
            ∃ k : Fin B.cells.length, onChosenSide B.M.toMap (B.Γ ⟨i.1, by wr_omega⟩) B.fOpen
              (B.refs k).faceA ∧ e ∈ B.cells[k].edges) := by
      rintro B rfl i
      exact lhSphW_coreE pc ⟨i.1, by wr_omega⟩
    exact key _ hsph
  · rw [hsph, lhSphW_ports pc]; exact lhOutD_opening hrun
  · refine range_map_eq_ofFn _ _ _ fun k => ?_
    rw [dite_eq_left k.2]
    exact congrArg (pullPath _ _) (congrArg₂ (Path.subpath _) (lhOutD_join_getD G pc hG k)
      (lhOutD_cut_getD G pc hG k))

include hG in
/-- **The tables of the handle program are the parts of the band data that the child reads**:
the words of the sphere, the masks of the outstanding sets and of the core, and the cuts and
joins of the gap radial paths. The opening is not reversed (`rev`). -/
theorem letterHandleDet_childParts :
    ((lhData G).sph ⟨0, Nat.one_pos⟩).words =
        lpSphereWords (lhSphRec (idx := idx) (lhSpD idx st) (lhOutD idx st).opening) ∧
      (lhOutD idx st).voutMask = setMask idx.S.graph.n (lhData G).Vout ∧
      (lhOutD idx st).eoutMask = setMask idx.S.graph.m (lhData G).Eout ∧
      (lhSpD idx st).lv.coreVTop =
        setMask idx.S.graph.n ((lhData G).sph ⟨0, Nat.one_pos⟩).coreV ∧
      (lhSpD idx st).lv.coreETop =
        setMask idx.S.graph.m ((lhData G).sph ⟨0, Nat.one_pos⟩).coreE ∧
      (lhOutD idx st).cut = List.ofFn ((lhData G).cut ⟨0, Nat.one_pos⟩) ∧
      (lhOutD idx st).join = List.ofFn ((lhData G).join ⟨0, Nat.one_pos⟩) ∧
      (lhData G).rev ⟨0, Nat.one_pos⟩ = false := by
  refine ⟨?_, lhOutD_voutMask_eq G, lhOutD_eoutMask_eq G, lhSpD_coreVTop_eq G pc hG,
    lhSpD_coreETop_eq G pc hG, lhOutD_cut_eq G pc hG, lhOutD_join_eq G pc hG, rfl⟩
  rw [lhData_sph G pc hG]
  exact lhSphW_words pc ((lhSphW_ports pc).trans (lhOutD_opening hrun).symm)

/-! ## 5. The split input, the vortex lists and the embedding of the child -/

omit G in
/-- The split input of the handle program reads the vortex masks of the program, in the graph of
the society. Both branches of the program write the same graph and masks. -/
theorem letterHandleDet_split :
    (letterHandleDet idx st).split.G = idx.S.graph ∧
      (letterHandleDet idx st).split.vMask = (lhOutD idx st).holeVMask ∧
      (letterHandleDet idx st).split.eMask = (lhOutD idx st).holeEMask := by
  unfold letterHandleDet
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

include hG in
/-- The vortex vertices that the program writes are those of the child at level `0`. A vertex
the program lists is marked in the mask (`mem_ascCompactList`). A vertex of the vortex is a
vertex of the graph (`lt_of_mem_holeV_zero`), and so is marked. -/
theorem letterHandleDet_Vh (v : ℕ) : v ∈ (letterHandleDet idx st).fill.Vh ↔
    v ∈ (lhData G).holeV 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩ := by
  change v ∈ ascCompactList idx.S.graph.n (lhOutD idx st).holeVMask ↔ _
  rw [mem_ascCompactList]
  constructor
  · rintro ⟨hv, h⟩
    exact (lhOutD_holeV_iff G pc hG v hv).mp h
  · intro h
    have hv := (lhData G).lt_of_mem_holeV_zero _ (fun _ => rfl) h
    exact ⟨hv, (lhOutD_holeV_iff G pc hG v hv).mpr h⟩

include hG in
/-- The vortex edges that the program writes are those of the child at level `0`, as in
`letterHandleDet_Vh`. -/
theorem letterHandleDet_Eh (e : ℕ) : e ∈ (letterHandleDet idx st).fill.Eh ↔
    e ∈ (lhData G).holeE 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩) ⟨0, Nat.one_pos⟩ := by
  change e ∈ ascCompactList idx.S.graph.m (lhOutD idx st).holeEMask ↔ _
  rw [mem_ascCompactList]
  constructor
  · rintro ⟨he, h⟩
    exact (lhOutD_holeE_iff G pc hG e he).mp h
  · intro h
    have he := (lhData G).lt_of_mem_holeE_zero _ (fun _ => rfl) h
    exact ⟨he, (lhOutD_holeE_iff G pc hG e he).mpr h⟩

include hG in
/-- **The vertex embedding of the child** is the list of vortex vertices that the split input
reads: the child relabels its vertices along this list (`hvEmb`, `hS_eq` of
`L107SphereChildData`). -/
theorem letterHandleDet_vEmb (hA : (lhData G).IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) :
    ascCompactList (letterHandleDet idx st).split.G.n (letterHandleDet idx st).split.vMask =
      List.ofFn fun u : Fin (lhChild G hA).S_c.graph.n => (lhChild G hA).emb.vEmb u := by
  obtain ⟨hGr, hV, -⟩ := letterHandleDet_split (idx := idx) (st := st)
  rw [hGr, hV, ascCompactList_eq_l107ChildSetList (lhOutD_holeV_iff G pc hG),
    ((lhData G).l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA ⟨0, Nat.one_pos⟩).some.hvEmb]
  exact (ofFn_getD_eq _ (by
    rw [((lhData G).l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA ⟨0, Nat.one_pos⟩).some.hS_eq]
    rfl)).symm

include hG in
/-- **The edge embedding of the child** is the list of vortex edges that the split input reads,
as in `letterHandleDet_vEmb`. -/
theorem letterHandleDet_eEmb (hA : (lhData G).IsAssign 0 ∅ (fun _ => some ⟨0, Nat.one_pos⟩)) :
    ascCompactList (letterHandleDet idx st).split.G.m (letterHandleDet idx st).split.eMask =
      List.ofFn fun i : Fin (lhChild G hA).S_c.graph.m => (lhChild G hA).emb.eEmb i := by
  obtain ⟨hGr, -, hE⟩ := letterHandleDet_split (idx := idx) (st := st)
  rw [hGr, hE, ascCompactList_eq_l107ChildSetList (lhOutD_holeE_iff G pc hG),
    ((lhData G).l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA ⟨0, Nat.one_pos⟩).some.heEmb]
  exact (ofFn_getD_eq _ (by
    rw [((lhData G).l107ChildOf (m := 0) (q := 3 * idx.n) (by wr_omega) hA ⟨0, Nat.one_pos⟩).some.hS_eq]
    simp [l107ChildSociety, l107ChildGraph, Graph.m])).symm

end Handle

end

end MinorDecomp
