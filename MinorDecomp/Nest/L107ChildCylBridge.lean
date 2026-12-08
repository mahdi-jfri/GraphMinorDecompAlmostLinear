module

public import MinorDecomp.Nest.L107ChildEmitD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Bridge from `L107SphereChildData` to Emitters (`L107ChildCylBridge`)

Kind-generic (valid for EVERY `κ : BandKind`, any `m + q = 3 * n`, any opening `o`) pure-math
lemmas showing that the concrete list-level outputs of our Word-RAM emitters (`L107ChildEmitA`–`D`,
`l107ChildPeel1Or2`, `l107ChildRefineBdry`, and the W2 specs) equal every part of
`cylParts ch.T_c ch.hR_c (fun _ => false) ch.hN_c (d.childRay hP hmq ch)` word-for-word, and
verifying all domain/validity preconditions for those emitters.
-/

namespace MinorDecomp

open scoped Classical

public section

/-! ## 1. NodeMap relabeling and trace-label extraction helpers -/

theorem nodeMapLabEnc_relabel (M : NodeMap) (vInv : List ℕ) (f : ℕ → ℕ)
    (hdom : ∀ z : Fin M.F, ∀ v, M.lab z = some v → v < vInv.length ∧ vInv.getD v 0 = f v) :
    nodeMapLabEnc { toMap := M.toMap, lab := fun z => (M.lab z).map f } =
      (nodeMapLabEnc M).map fun c => if c = 0 then 0 else vInv.getD (c - 1) 0 + 1 := by
  apply List.ext_getElem
  · simp [nodeMapLabEnc_length]
  · intro i h1 h2
    have hi : i < M.F := by rw [nodeMapLabEnc_length] at h1; exact h1
    simp only [nodeMapLabEnc, WordRAM.tab, List.getElem_map, List.getElem_range, NodeMap.labN,
      hi, ↓reduceDIte]
    cases hl : M.lab ⟨i, hi⟩ with
    | none => simp [labCode]
    | some v =>
      obtain ⟨_, hv_eq⟩ := hdom ⟨i, hi⟩ v hl
      simp only [labCode, Option.map_some, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_sub_cancel, hv_eq]

theorem nodeMapLabEnc_dom (M : NodeMap) (N : ℕ)
    (hdom : ∀ z : Fin M.F, ∀ v, M.lab z = some v → v < N) :
    ∀ c ∈ nodeMapLabEnc M, c = 0 ∨ c - 1 < N := by
  intro c hc
  rw [nodeMapLabEnc, WordRAM.tab, List.mem_map] at hc
  obtain ⟨i, hi, rfl⟩ := hc
  have hi' : i < M.F := List.mem_range.mp hi
  simp only [NodeMap.labN, hi', ↓reduceDIte]
  cases hl : M.lab ⟨i, hi'⟩ with
  | none => left; simp [labCode]
  | some v =>
    right
    have hv := hdom ⟨i, hi'⟩ v hl
    simp [labCode]; wr_omega

theorem traceLabels_eq_map (M : NodeMap) (cyc : List (Fin M.F))
    (hsome : ∀ z ∈ cyc, (M.lab z).isSome) :
    (cyc.map Fin.val).map (fun z => (nodeMapLabEnc M).getD z 0 - 1) =
      cyc.map fun z => (M.lab z).getD 0 := by
  rw [List.map_map]
  apply List.map_congr_left
  intro z hz
  simp only [Function.comp_def]
  rw [List.getD_eq_getElem _ 0 (by rw [nodeMapLabEnc_length]; exact z.2)]
  simp only [nodeMapLabEnc, WordRAM.tab, List.getElem_map, List.getElem_range, NodeMap.labN,
    z.2, ↓reduceDIte]
  have hs := hsome z hz
  cases hl : M.lab z with
  | none => simp [hl] at hs
  | some v => simp [labCode]

theorem l107_map_getD_vInv (vList : List ℕ) (nV : ℕ) (xs : List ℕ)
    (hxs : ∀ v ∈ xs, v < nV) :
    xs.map (fun v => (List.ofFn fun u : Fin nV => l107ChildVInv vList u.1).getD v 0) =
      xs.map (l107ChildVInv vList) := by
  apply List.map_congr_left
  intro v hv
  have hlt := hxs v hv
  rw [List.getD_eq_getElem _ 0 (by simp [hlt]), List.getElem_ofFn]

theorem l107_map_getD_eInv (eList : List ℕ) (nE : ℕ) (xs : List ℕ)
    (hxs : ∀ e ∈ xs, e < nE) :
    xs.map (fun e => (List.ofFn fun i : Fin nE => l107ChildEInv eList i.1).getD e 0) =
      xs.map (l107ChildEInv eList) :=
  l107_map_getD_vInv eList nE xs hxs

/-! ## 2. Pure bridge for `BandSphereData` (ANY `κ : BandKind`) -/

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

private lemma idxOf_bdry_eq_filter_count {N : ℕ} (isInt : Fin N → Bool)
    (j : Fin N) (hj : isInt j = false) :
    (l107ChildBdryKs N isInt).idxOf j =
      ((List.range j.1).filter fun i => (List.ofFn fun t : Fin N => (isInt t).toNat).getD i 0 != 1).length := by
  have hmem : j ∈ l107ChildBdryKs N isInt := by
    simp [l107ChildBdryKs, hj]
  have hnd : (l107ChildBdryKs N isInt).Nodup := (List.nodup_finRange N).filter _
  have hval : ((l107ChildBdryKs N isInt).map Fin.val) =
      (List.range N).filter fun i =>
        (List.ofFn fun t : Fin N => (isInt t).toNat).getD i 0 != 1 := by
    unfold l107ChildBdryKs
    rw [List.finRange_eq_pmap_range]
    have haux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < N),
        ((l.pmap (fun a ha => (⟨a, ha⟩ : Fin N)) hl).filter (fun k => !isInt k)).map Fin.val =
        l.filter fun i => (List.ofFn fun t : Fin N => (isInt t).toNat).getD i 0 != 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hx : x < N := hl x List.mem_cons_self
        have hxs : ∀ y ∈ xs, y < N := fun y hy => hl y (List.mem_cons_of_mem _ hy)
        simp only [List.pmap, List.filter_cons]
        have hb : ((List.ofFn fun t : Fin N => (isInt t).toNat).getD x 0 != 1) = !isInt ⟨x, hx⟩ := by
          rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_ofFn]
          cases isInt ⟨x, hx⟩ <;> rfl
        rw [hb]
        cases isInt ⟨x, hx⟩ <;> simp [ih hxs]
    exact haux (List.range N) (fun _ h => List.mem_range.mp h)
  have hidx_map : (l107ChildBdryKs N isInt).idxOf j =
      ((l107ChildBdryKs N isInt).map Fin.val).idxOf j.1 := by
    have haux : ∀ (l : List (Fin N)) (a : Fin N), (l.map Fin.val).idxOf a.1 = l.idxOf a := by
      intro l a
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.idxOf_cons]
        have hbeq : (x.1 == a.1) = (x == a) := by
          by_cases h : x = a
          · subst h; simp
          · have h1 : x.1 ≠ a.1 := fun heq => h (Fin.ext heq)
            simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h]
        rw [hbeq]; cases (x == a) <;> simp [ih]
    exact (haux _ j).symm
  rw [hidx_map, hval]
  have hsplit : List.range N = List.range j.1 ++ j.1 :: (List.range (N - j.1 - 1)).map (fun t => j.1 + 1 + t) := by
    have hN : N = j.1 + (1 + (N - j.1 - 1)) := by wr_omega
    conv_lhs => rw [hN, List.range_add, List.range_add]
    simp [List.range_one, List.map_map, Function.comp_def, Nat.add_assoc]
  have hb_j : ((List.ofFn fun t : Fin N => (isInt t).toNat).getD j.1 0 != 1) = true := by
    rw [List.getD_eq_getElem _ 0 (by simp [j.2]), List.getElem_ofFn, hj]; rfl
  rw [hsplit, List.filter_append, List.filter_cons, hb_j, ite_eq_left rfl]
  have hnot : j.1 ∉ (List.range j.1).filter fun i =>
      (List.ofFn fun t : Fin N => (isInt t).toNat).getD i 0 != 1 := by
    intro h; have := List.mem_range.mp (List.mem_of_mem_filter h); wr_omega
  rw [List.idxOf_append_of_notMem hnot, List.idxOf_cons_self, Nat.add_zero]

private lemma filter_range_isInt_eq {N : ℕ} (isInt : Fin N → Bool) :
    ((List.range N).filter fun j =>
        (List.ofFn fun t : Fin N => (isInt t).toNat).getD j 0 == 0) =
      (l107ChildBdryKs N isInt).map Fin.val := by
  unfold l107ChildBdryKs
  rw [List.finRange_eq_pmap_range]
  have haux : ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < N),
      l.filter (fun j => (List.ofFn fun t : Fin N => (isInt t).toNat).getD j 0 == 0) =
      ((l.pmap (fun a ha => (⟨a, ha⟩ : Fin N)) hl).filter (fun k => !isInt k)).map Fin.val := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : x < N := hl x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y < N := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      simp only [List.pmap, List.filter_cons]
      have hb : ((List.ofFn fun t : Fin N => (isInt t).toNat).getD x 0 == 0) = !isInt ⟨x, hx⟩ := by
        rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_ofFn]
        cases isInt ⟨x, hx⟩ <;> rfl
      rw [hb]
      cases isInt ⟨x, hx⟩
      · simp only [Bool.not_false, ↓reduceIte, List.map_cons, ih hxs]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih hxs]
  exact haux (List.range N) (fun _ h => List.mem_range.mp h)

private lemma flatMap_map_getD (xs ys : List ℕ) (f : ℕ → ℕ → ℕ) (r' c' : ℕ)
    (hr' : r' < xs.length) (hc' : c' < ys.length) :
    (xs.flatMap fun a => ys.map fun b => f a b).getD (r' * ys.length + c') 0 =
      f (xs.getD r' 0) (ys.getD c' 0) := by
  induction xs generalizing r' with
  | nil => simp at hr'
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases r' with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by simp [hc']),
        List.getD_eq_getElem _ 0 (by simp [hc']), List.getElem_map,
        List.getD_eq_getElem _ 0 hc']
    | succ r' =>
      simp only [List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp [Nat.succ_mul]; wr_omega)]
      simp only [List.length_map]
      rw [show (r' + 1) * ys.length + c' - ys.length = r' * ys.length + c' by
        rw [Nat.succ_mul]; wr_omega]
      exact ih r' (by simpa using hr')

private lemma l107Child_intChord_eq {G : Graph} {n m : ℕ} (B : BandSphere G n)
    (hm : m ≤ 3 * n) (k : Fin B.cells.length)
    (hkm : B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA)
    {otn : List ℕ}
    (hotn : ∀ z : Fin B.M.F, B.outM m z → (B.inTop z ∨ B.M.OnCycle (B.Γ (BandSphere.top n)) z) →
      otn.getD z.1 0 = (B.l107PeelOtn m hm z).1) :
    l107OneIntChordList (B.refWords k) B.cells[k].ports.length otn =
      l107ChildIntChordWords B m hm k := by
  have hnd : B.cells[k].ports.Nodup := (B.cell_nd _ (List.getElem_mem k.2)).1
  unfold l107OneIntChordList l107ChordRowList l107ChildIntChordWords
  have hps_eq : B.cells[k].ports = (List.range B.cells[k].ports.length).map
      fun idx => B.cells[k].ports.getD idx 0 := by
    apply List.ext_getElem (by simp)
    intro t ht1 ht2; rw [List.getElem_map, List.getElem_range]
    exact (List.getD_eq_getElem _ 0 ht1).symm
  conv_rhs => rw [hps_eq]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro rr hrr
  have hrr_lt : rr < B.cells[k].ports.length := List.mem_range.mp hrr
  simp only [Function.comp_def, List.map_map]
  apply List.map_congr_left
  intro cc hcc
  have hcc_lt : cc < B.cells[k].ports.length := List.mem_range.mp hcc
  have heq_iff : B.cells[k].ports.getD rr 0 = B.cells[k].ports.getD cc 0 ↔ cc = rr := by
    rw [List.getD_eq_getElem _ 0 hrr_lt, List.getD_eq_getElem _ 0 hcc_lt,
      List.Nodup.getElem_inj_iff hnd]; exact eq_comm
  by_cases hcr : cc = rr
  · rw [ite_eq_left hcr, ite_eq_left (heq_iff.mpr hcr)]
    simp only [BandSphere.refWords, List.cons_append, List.getD_cons_zero]
    exact hotn (B.refs k).faceA hkm.1 (Or.inl hkm.2)
  · rw [ite_eq_right hcr, ite_eq_right (fun h => hcr (heq_iff.mp h))]
    have href_get : (B.refWords k).getD (2 + rr * B.cells[k].ports.length + cc) 0 =
        ((B.refs k).chord (B.cells[k].ports.getD rr 0) (B.cells[k].ports.getD cc 0)).1 := by
      unfold BandSphere.refWords
      rw [show 2 + rr * B.cells[k].ports.length + cc = 2 + (rr * B.cells[k].ports.length + cc) by wr_omega,
        List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
      exact flatMap_map_getD B.cells[k].ports B.cells[k].ports
        (fun a b => ((B.refs k).chord a b).1) rr cc hrr_lt hcc_lt
    rw [href_get]
    have hrr_mem : B.cells[k].ports.getD rr 0 ∈ B.cells[k].ports := by
      rw [List.getD_eq_getElem _ 0 hrr_lt]; exact List.getElem_mem hrr_lt
    have hcc_mem : B.cells[k].ports.getD cc 0 ∈ B.cells[k].ports := by
      rw [List.getD_eq_getElem _ 0 hcc_lt]; exact List.getElem_mem hcc_lt
    have hsf := (B.refs k).chord_sameFace_faceA _ hrr_mem _ hcc_mem (fun h => hcr (heq_iff.mp h))
    have hsfSide : ∀ Γ, B.M.SameFaceSide Γ
        ((B.refs k).chord (B.cells[k].ports.getD rr 0) (B.cells[k].ports.getD cc 0)) (B.refs k).faceA :=
      fun _ => (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ h => Or.inl h
    have hch_out : B.outM m ((B.refs k).chord (B.cells[k].ports.getD rr 0) (B.cells[k].ports.getD cc 0)) :=
      fun hpos hlt => Relation.EqvGen.trans _ _ _ (hsfSide _) (hkm.1 hpos hlt)
    have hch_top : B.inTop ((B.refs k).chord (B.cells[k].ports.getD rr 0) (B.cells[k].ports.getD cc 0)) :=
      Relation.EqvGen.trans _ _ _ (hsfSide _) hkm.2
    exact hotn _ hch_out (Or.inl hch_top)

/-- Complete pure-math equivalence between the emitter outputs and `cylParts` for ANY `κ : BandKind`. -/
theorem l107ChildCyl_emit_bridge {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    (_hgap : ∀ o, StrictMono (gap o))
    {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings)
    (chData : (d.sph o).L107SphereChildData m q (by wr_omega)
      (setList S.graph.n (d.ctrV m Z₂ side o)) (setList S.graph.m (d.ctrE m Z₂ side o))
      (d.rev o) (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
      (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
      (l107ChildTracedMap (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
        (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
        ((d.sph o).l107PeelMap m (by wr_omega)) ((d.sph o).l107PeelOuterF m (by wr_omega)).1
        ⟨(d.sph o).l107PeelCtrPorts m (by wr_omega),
          setList S.graph.n (d.ctrV m Z₂ side o),
          setList S.graph.m (d.ctrE m Z₂ side o),
          ((d.sph o).l107PeelCenterF m (by wr_omega)).1⟩
        ((d.sph o).l107PeelOrdCells m (by wr_omega)) ((d.sph o).l107PeelIsInt m (by wr_omega))
        ((d.sph o).l107PeelOrdCells_face_lt m (by wr_omega))))
    {otn : List ℕ}
    (hotn : L107PeelOtnValid ⟨S.graph, n, d.sph o, m, by wr_omega⟩ otn) :
    let B := d.sph o
    let hm : m ≤ 3 * n := by wr_omega
    let vList := l107ChildSetList S.graph.n (d.holeV m Z₂ side o)
    let eList := l107ChildSetList S.graph.m (d.holeE m Z₂ side o)
    let V_ctr := setList S.graph.n (d.ctrV m Z₂ side o)
    let E_ctr := setList S.graph.m (d.ctrE m Z₂ side o)
    let vInv := List.ofFn fun v : Fin S.graph.n => l107ChildVInv vList v.1
    let eInv := List.ofFn fun e : Fin S.graph.m => l107ChildEInv eList e.1
    let survKs := (B.l107PeelSurvKs m).map Fin.val
    let isIntW := List.ofFn fun j => (B.l107PeelIsInt m hm j).toNat
    let M_c := B.l107PeelMap m hm
    let outerF := (B.l107PeelOuterF m hm).1
    let ctrF := (B.l107PeelCenterF m hm).1
    let ctrPorts := B.l107PeelCtrPorts m hm
    let R_c_map : NodeMap := { toMap := M_c.toMap, lab := fun z => (M_c.lab z).map (l107ChildVInv vList) }
    let ctrCell' : Cell := ⟨ctrPorts.map fun v => vInv.getD v 0,
      V_ctr.map fun v => vInv.getD v 0, E_ctr.map fun e => eInv.getD e 0, ctrF⟩
    let p0 := [q, nG o, 1 + survKs.length]
    let p1 := vList.length :: encPairs (eList.map fun e =>
      (vInv.getD (S.graph.edges.getD e (0, 0)).1 0, vInv.getD (S.graph.edges.getD e (0, 0)).2 0))
    let p2 := (if d.rev o then B.topList.reverse else B.topList).map fun v => vInv.getD v 0
    let p3 := (R_c_map.F :: (mapT0Table R_c_map.toMap ++ mapT1Table R_c_map.toMap ++
        mapT2Table R_c_map.toMap ++ nodeMapLabEnc R_c_map)) ++
      [outerF, 1 + survKs.length] ++ ctrCell'.encode ++
      l107SurvCellsOut B.parts B.cells.length B.cells survKs otn vInv eInv ++ [0]
    let p4 := chData.ch.T_c.map.F :: (mapT0Table chData.ch.T_c.map.toMap ++
      mapT1Table chData.ch.T_c.map.toMap ++ mapT2Table chData.ch.T_c.map.toMap ++
      nodeMapLabEnc chData.ch.T_c.map)
    let p5 := [outerF, ctrF]
    let sf := l107ShrunkFacesLists B.words B.cells.length survKs isIntW otn M_c.F ctrF
    let p8 := List.replicate (1 + survKs.length) 0
    let ringsV := l107MappedRangeParts B.parts (3 + 2 * B.cells.length + m) q vInv
    let ringsE := l107MappedRangeParts B.parts (3 + 2 * B.cells.length + (3 * n + 2) + m) q eInv
    let rayEnds := List.ofFn fun k => d.rayEnd (m := m) hP hm o k
    let raysV := l107RaySlicesParts (cylParts T hR arcChoice hN P) (9 + 2 * s)
      (List.ofFn fun k => (gap o k).1) (List.ofFn fun k => d.join o k) rayEnds 1 vInv
    let raysE := l107RaySlicesParts (cylParts T hR arcChoice hN P) (9 + 2 * s + K)
      (List.ofFn fun k => (gap o k).1) (List.ofFn fun k => d.join o k) rayEnds 0 eInv
    let masks := List.ofFn fun i : Fin q => l107ChildInnerMask B m q (by wr_omega) E_ctr eList i
    let chords := l107ChordPartsList B.parts B.cells.length survKs isIntW otn M_c.F
    ([p0, p1, p2, p3, p4, p5, sf.1, sf.2, p8] ++ ringsV ++ ringsE ++ raysV ++ raysE ++
      masks ++ chords) =
      cylParts chData.ch.T_c chData.ch.hR_c (fun _ => false) chData.ch.hN_c
        (d.childRay hP hmq chData.ch) := by
  intro B hm vList eList V_ctr E_ctr vInv eInv survKs isIntW M_c outerF ctrF ctrPorts
    R_c_map ctrCell' p0 p1 p2 p3 p4 p5 sf p8 ringsV ringsE rayEnds raysV raysE masks chords
  have hsurv_len : survKs.length = (B.l107PeelSurvKs m).length := List.length_map _
  have hRc_len : chData.ch.R_c.cells.length = 1 + survKs.length := by
    rw [hsurv_len]; exact chData.hRc_len
  -- Helper: otn lookup on surviving faces
  have hotn_faceA : ∀ (j : ℕ) (hj : j < (B.l107PeelSurvKs m).length),
      let k := (B.l107PeelSurvKs m)[j]'hj
      otn.getD (B.refs k).faceA.1 0 = (B.l107PeelOtn m hm (B.refs k).faceA).1 := by
    intro j hj k
    have hkm := (B.l107PeelSurvKs_mem m k).mp (List.getElem_mem hj)
    exact hotn.2.2 (B.refs k).faceA hkm.1 (Or.inl hkm.2)
  have hotn_ref0 : ∀ (j : ℕ) (hj : j < (B.l107PeelSurvKs m).length),
      let k := (B.l107PeelSurvKs m)[j]'hj
      (B.parts.getD (3 + B.cells.length + k.1) []).getD 0 0 = (B.refs k).faceA.1 := by
    intro j hj k
    rw [B.sphParts_getD_ref k]; simp [BandSphere.refWords]
  -- Part 0
  have hp0 : p0 = [q, nG o, chData.ch.R_c.cells.length] := by
    simp [p0, hRc_len]
  -- Part 1
  have hp1 : p1 = chData.ch.S_c.graph.encode := by
    rw [chData.hS_eq]
    simp only [p1, l107ChildSociety, l107ChildGraph, Graph.encode]
    congr 1; congr 1
    apply List.map_congr_left
    intro e he
    have hholeE_lt : ∀ x ∈ d.holeE m Z₂ side o, x < S.graph.m := fun x hx => by
      rcases hx with ⟨hcore, _⟩ | ⟨hreg, _⟩
      · exact (B.insideE_ends (B.coreE_sub_insideE hcore)).1
      · exact (d.regE_ends hreg).1
    have hhe : e ∈ d.holeE m Z₂ side o := (mem_l107ChildSetList hholeE_lt).mp he
    have he_lt : e < S.graph.m := hholeE_lt e hhe
    have h2 : (S.graph.edge ⟨e, he_lt⟩).1 < S.graph.n ∧ (S.graph.edge ⟨e, he_lt⟩).2 < S.graph.n := by
      rcases hhe with ⟨hcore, _⟩ | ⟨hreg, _⟩
      · obtain ⟨_, hu, hv⟩ := B.insideE_ends (B.coreE_sub_insideE hcore)
        exact ⟨B.insideV_lt hu, B.insideV_lt hv⟩
      · obtain ⟨_, hu, hv⟩ := d.regE_ends hreg
        exact ⟨(d.regV_lt_Z hu).1, (d.regV_lt_Z hv).1⟩
    have hends : (S.graph.edges.getD e (0, 0)).1 < S.graph.n ∧
        (S.graph.edges.getD e (0, 0)).2 < S.graph.n := by
      rw [List.getD_eq_getElem _ _ he_lt]; exact h2
    dsimp only [vInv]
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact hends.1),
      List.getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact hends.2),
      List.getElem_ofFn, List.getElem_ofFn]
  -- Part 2
  have hp2 : p2 = chData.ch.S_c.sites := by
    rw [chData.hS_eq]
    simp only [p2, l107ChildSociety]
    apply l107_map_getD_vInv
    intro v hv
    have hv_top : v ∈ B.topList := by
      split_ifs at hv
      · exact List.mem_reverse.mp hv
      · exact hv
    exact B.insideV_lt (B.coreV_sub_insideV (d.topList_coreV hv_top))
  -- Part 3
  have hp3 : p3 = chData.ch.R_c.encode := by
    rw [chData.hR_eq]
    simp only [p3, Rendition.encode, l107ChildRend, Rendition.relabel, List.map_cons,
      List.flatMap_cons, List.length_cons, List.length_map, BandSphere.l107PeelOrdCells]
    rw [← nodeMap_encode_eq_tables R_c_map]
    have hctr_eq : ctrCell' =
        ⟨(B.l107PeelCtrPorts m hm).map (l107ChildVInv vList),
         V_ctr.map (l107ChildVInv vList), E_ctr.map (l107ChildEInv eList), ctrF⟩ := by
      dsimp only [ctrCell']
      congr 1
      · apply l107_map_getD_vInv
        intro v hv
        dsimp only [ctrPorts] at hv
        unfold BandSphere.l107PeelCtrPorts at hv
        split_ifs at hv with h0
        · obtain ⟨x, _, pos, _, _, hlab⟩ := B.ports_app
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          exact B.nodes_lt _ ⟨_, hlab ⟨i, hi⟩⟩
        · rw [List.mem_map] at hv
          obtain ⟨z, hz, rfl⟩ := hv
          obtain ⟨⟨u, huD, hzu⟩, _⟩ := B.Γ_lab ⟨m - 1, by wr_omega⟩ z hz
          rw [hzu]; simp only [Option.getD_some]
          exact B.nodes_lt u ⟨z, hzu⟩
      · apply l107_map_getD_vInv; intro v hv; exact d.ctrV_lt v ((mem_setList d.ctrV_lt).mp hv)
      · apply l107_map_getD_eInv; intro e he
        exact ((d.ctr_conds hm hA o).2.1 e ((mem_setList d.ctrE_lt).mp he)).1
    have hsurv_eq : l107SurvCellsOut B.parts B.cells.length B.cells survKs otn vInv eInv =
        ((B.l107PeelSurvKs m).map fun k =>
          Cell.mk (B.cells[k].ports.map (l107ChildVInv vList))
            (B.cells[k].verts.map (l107ChildVInv vList))
            (B.cells[k].edges.map (l107ChildEInv eList))
            (B.l107PeelOtn m hm (B.refs k).faceA).1).flatMap Cell.encode := by
      simp only [l107SurvCellsOut, survKs, List.flatMap_map]
      apply List.flatMap_congr
      intro k hk
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hk
      let kj := (B.l107PeelSurvKs m)[j]'hj
      have hcell_get : B.cells.getD kj.1 ⟨[], [], [], 0⟩ = B.cells[kj] :=
        List.getD_eq_getElem B.cells _ kj.2
      rw [hcell_get, hotn_ref0 j hj, hotn_faceA j hj]
      congr 1; congr 1
      · apply l107_map_getD_vInv; intro v hv
        exact (B.cell_nd _ (List.getElem_mem kj.2)).2.2 v ((B.cell_nd _ (List.getElem_mem kj.2)).2.1 v hv)
      · apply l107_map_getD_vInv; intro v hv
        exact (B.cell_nd _ (List.getElem_mem kj.2)).2.2 v hv
      · apply l107_map_getD_eInv; intro e he
        exact (B.cell_edges _ (List.getElem_mem kj.2) e he).1
    rw [hctr_eq, hsurv_eq]
    simp only [List.map_map, Function.comp_def, List.append_assoc, List.cons_append,
      List.nil_append, hsurv_len, outerF, ctrF, M_c, R_c_map]
    rw [Nat.add_comm 1]
  -- Part 4
  have hp4 : p4 = chData.ch.T_c.map.encode := (nodeMap_encode_eq_tables chData.ch.T_c.map).symm
  -- Part 5
  have hp5 : p5 = [chData.ch.T_c.outerFlag.1, chData.ch.T_c.centerFlag.1] := by
    simp [p5, chData.houter, chData.hcenter, outerF, ctrF, B]
  -- Parts 6 & 7
  have hsf : sf.1 = List.ofFn (fun i => (chData.ch.T_c.shrunkFace (fun _ => false) i).1) ∧
      sf.2 = List.ofFn (fun i => (chData.ch.T_c.shrunkFace (fun _ => true) i).1) := by
    have hsf_len : sf.1.length = 1 + survKs.length ∧ sf.2.length = 1 + survKs.length := by
      simp [sf, l107ShrunkFacesLists]; wr_omega
    have hordL : (B.l107PeelOrdCells m hm).length = (B.l107PeelSurvKs m).length :=
      B.l107PeelOrdCells_length m hm
    have hrefW_get : ∀ (j : ℕ) (hj : j < (B.l107PeelSurvKs m).length),
        let k := (B.l107PeelSurvKs m)[j]'hj
        B.words.getD (4 + B.cells.length + k.1) 0 = partStart B.parts (3 + B.cells.length + k.1) ∧
        B.words.getD (partStart B.parts (3 + B.cells.length + k.1)) 0 = (B.refs k).faceA.1 ∧
        B.words.getD (partStart B.parts (3 + B.cells.length + k.1) + 1) 0 = (B.refs k).faceB.1 := by
      intro j hj k
      have hlt : 3 + B.cells.length + k.1 < B.parts.length := by rw [B.sphParts_length]; wr_omega
      have h1 : 4 + B.cells.length + k.1 = (3 + B.cells.length + k.1) + 1 := by wr_omega
      have href := B.sphParts_getD_ref k
      refine ⟨h1 ▸ encParts_getD_start B.parts (Nat.le_of_lt hlt), ?_, ?_⟩
      · have h0 := encParts_getD_part B.parts hlt (j := 0) (by rw [href]; simp [BandSphere.refWords])
        rw [href, BandSphere.refWords] at h0; simpa [BandSphere.words] using h0
      · have h1' := encParts_getD_part B.parts hlt (j := 1) (by rw [href]; simp [BandSphere.refWords])
        rw [href, BandSphere.refWords] at h1'; simpa [BandSphere.words] using h1'
    constructor
    · apply List.ext_getElem (by rw [hsf_len.1, List.length_ofFn, hRc_len])
      intro idx h1 h2
      rw [List.getElem_ofFn]
      cases idx with
      | zero =>
        simp only [sf, l107ShrunkFacesLists, List.getElem_cons_zero]
        exact (chData.hshrunk_zero false (by wr_omega)).symm
      | succ j =>
        have hj : j < (B.l107PeelOrdCells m hm).length := by
          rw [hordL, ← hsurv_len]; simp [sf, l107ShrunkFacesLists] at h1; wr_omega
        have hjS : j < (B.l107PeelSurvKs m).length := by rw [← hordL]; exact hj
        let jF : Fin (B.l107PeelOrdCells m hm).length := ⟨j, hj⟩
        simp only [sf, l107ShrunkFacesLists, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        have his_get : isIntW.getD j 0 = (B.l107PeelIsInt m hm jF).toNat := by
          dsimp only [isIntW]; rw [List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_ofFn]
        cases hbi : B.l107PeelIsInt m hm jF with
        | true =>
          have his1 : isIntW.getD j 0 = 1 := by rw [his_get, hbi]; rfl
          rw [ite_eq_left his1]
          have hsk_get : survKs.getD j 0 = ((B.l107PeelSurvKs m)[j]'hjS).1 := by
            dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
          obtain ⟨hw1, hw2, _⟩ := hrefW_get j hjS
          rw [hsk_get, hw1, hw2, hotn_faceA j hjS]
          exact (chData.hshrunk_int jF hbi).1.symm
        | false =>
          have his0 : isIntW.getD j 0 ≠ 1 := by rw [his_get, hbi]; decide
          rw [ite_eq_right his0]
          rw [(chData.hshrunk_bdry jF hbi).1]
          congr 1; congr 1
          exact (idxOf_bdry_eq_filter_count (B.l107PeelIsInt m hm) jF hbi).symm
    · apply List.ext_getElem (by rw [hsf_len.2, List.length_ofFn, hRc_len])
      intro idx h1 h2
      rw [List.getElem_ofFn]
      cases idx with
      | zero =>
        simp only [sf, l107ShrunkFacesLists, List.getElem_cons_zero]
        exact (chData.hshrunk_zero true (by wr_omega)).symm
      | succ j =>
        have hj : j < (B.l107PeelOrdCells m hm).length := by
          rw [hordL, ← hsurv_len]; simp [sf, l107ShrunkFacesLists] at h1; wr_omega
        have hjS : j < (B.l107PeelSurvKs m).length := by rw [← hordL]; exact hj
        let jF : Fin (B.l107PeelOrdCells m hm).length := ⟨j, hj⟩
        simp only [sf, l107ShrunkFacesLists, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        have his_get : isIntW.getD j 0 = (B.l107PeelIsInt m hm jF).toNat := by
          dsimp only [isIntW]; rw [List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_ofFn]
        cases hbi : B.l107PeelIsInt m hm jF with
        | true =>
          have his1 : isIntW.getD j 0 = 1 := by rw [his_get, hbi]; rfl
          rw [ite_eq_left his1]
          have hsk_get : survKs.getD j 0 = ((B.l107PeelSurvKs m)[j]'hjS).1 := by
            dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
          obtain ⟨hw1, _, hw3⟩ := hrefW_get j hjS
          have hfb_mem : B.outM m (B.refs ((B.l107PeelSurvKs m)[j]'hjS)).faceB ∧
              B.inTop (B.refs ((B.l107PeelSurvKs m)[j]'hjS)).faceB := by
            unfold BandSphere.l107PeelIsInt at hbi
            exact of_decide_eq_true hbi
          rw [hsk_get, hw1, hw3, hotn.2.2 _ hfb_mem.1 (Or.inl hfb_mem.2)]
          exact (chData.hshrunk_int jF hbi).2.symm
        | false =>
          have his0 : isIntW.getD j 0 ≠ 1 := by rw [his_get, hbi]; decide
          rw [ite_eq_right his0]
          rw [(chData.hshrunk_bdry jF hbi).2]
          congr 1; congr 1; congr 1
          exact (idxOf_bdry_eq_filter_count (B.l107PeelIsInt m hm) jF hbi).symm
  -- Part 8
  have hp8 : p8 = List.ofFn (fun _ : Fin chData.ch.R_c.cells.length => (false).toNat) := by
    apply List.ext_getElem (by simp [p8, hRc_len])
    intro _ _ _; simp [p8]
  -- Cycles verts & edges
  have hringsV : ringsV = List.ofFn (fun i : Fin q => (chData.ch.C_c i).verts) := by
    apply List.ext_getElem (by simp [ringsV, l107MappedRangeParts])
    intro i h1 h2
    simp only [ringsV, l107MappedRangeParts, List.getElem_ofFn]
    have hi : i < q := by simpa using h2
    rw [chData.ch.hCc_eq ⟨i, hi⟩, pullCycle, chData.hvInv]
    have hidx : 3 + 2 * B.cells.length + m + i = 3 + 2 * B.cells.length + (⟨m + i, by wr_omega⟩ : Fin (3 * n + 2)).1 := by
      dsimp; wr_omega
    rw [hidx, B.sphParts_getD_Dverts]
    exact l107_map_getD_vInv vList S.graph.n _ (fun v hv => (B.D_cyc _).2.2.2.2.1 v hv)
  have hringsE : ringsE = List.ofFn (fun i : Fin q => (chData.ch.C_c i).edges) := by
    apply List.ext_getElem (by simp [ringsE, l107MappedRangeParts])
    intro i h1 h2
    simp only [ringsE, l107MappedRangeParts, List.getElem_ofFn]
    have hi : i < q := by simpa using h2
    rw [chData.ch.hCc_eq ⟨i, hi⟩, pullCycle, chData.heInv]
    have hidx : 3 + 2 * B.cells.length + (3 * n + 2) + m + i =
        3 + 2 * B.cells.length + (3 * n + 2) + (⟨m + i, by wr_omega⟩ : Fin (3 * n + 2)).1 := by
      dsimp; wr_omega
    rw [hidx, B.sphParts_getD_Dedges]
    exact l107_map_getD_eInv eList S.graph.m _ (fun e he => by
      obtain ⟨k, hk⟩ := B.D_cov _ e he
      exact (B.cell_edges _ (List.getElem_mem k.2) e hk).1)
  -- Radial paths verts & edges
  have hraysV : raysV = List.ofFn (fun k : Fin (nG o) => (d.childRay hP hmq chData.ch k).verts) := by
    apply List.ext_getElem (by simp [raysV, l107RaySlicesParts])
    intro k h1 h2
    have hk : k < nG o := by simpa using h2
    have hre : rayEnds.getD k 0 = d.rayEnd (m := m) hP hm o ⟨k, hk⟩ := by
      dsimp only [rayEnds]; rw [List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_ofFn]
    simp only [raysV, l107RaySlicesParts, List.getElem_ofFn,
      List.getD_eq_getElem _ 0 (by simp [hk] : k < (List.ofFn fun k => (gap o k).1).length),
      List.getD_eq_getElem _ 0 (by simp [hk] : k < (List.ofFn fun k => d.join o k).length), hre]
    rw [cylParts_getD_rayVerts T hR arcChoice hN P (gap o ⟨k, hk⟩),
      d.childRay_verts_eq hP hmq chData ⟨k, hk⟩]
    have hb := d.seg_bounds hP hm o ⟨k, hk⟩
    have hslice : (((P (gap o ⟨k, hk⟩)).verts.drop (d.join o ⟨k, hk⟩)).take
        (d.rayEnd (m := m) hP hm o ⟨k, hk⟩ - d.join o ⟨k, hk⟩ + 1)) =
        (List.range (d.rayEnd (m := m) hP hm o ⟨k, hk⟩ - d.join o ⟨k, hk⟩ + 1)).map
          fun j => (P (gap o ⟨k, hk⟩)).verts.getD (d.join o ⟨k, hk⟩ + j) 0 := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; wr_omega
      · intro j hj1 hj2
        rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem _ 0 (by simp at hj2; wr_omega)).symm
    rw [hslice, List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_def]
    have hj_lt : d.join o ⟨k, hk⟩ + j < (P (gap o ⟨k, hk⟩)).verts.length := by
      rw [List.mem_range] at hj; wr_omega
    have hv_lt : (P (gap o ⟨k, hk⟩)).verts.getD (d.join o ⟨k, hk⟩ + j) 0 < S.graph.n := by
      rw [List.getD_eq_getElem _ 0 hj_lt]
      exact (hP.1 (gap o ⟨k, hk⟩)).1.1.2.2.2.1 _ (List.getElem_mem hj_lt)
    have hget : ∀ x < S.graph.n, vInv.getD x 0 = l107ChildVInv vList x := fun x hx => by
      dsimp only [vInv]; rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_ofFn]
    exact hget _ hv_lt
  have hraysE : raysE = List.ofFn (fun k : Fin (nG o) => (d.childRay hP hmq chData.ch k).edges) := by
    apply List.ext_getElem (by simp [raysE, l107RaySlicesParts])
    intro k h1 h2
    have hk : k < nG o := by simpa using h2
    have hre : rayEnds.getD k 0 = d.rayEnd (m := m) hP hm o ⟨k, hk⟩ := by
      dsimp only [rayEnds]; rw [List.getD_eq_getElem _ 0 (by simp [hk]), List.getElem_ofFn]
    simp only [raysE, l107RaySlicesParts, List.getElem_ofFn,
      List.getD_eq_getElem _ 0 (by simp [hk] : k < (List.ofFn fun k => (gap o k).1).length),
      List.getD_eq_getElem _ 0 (by simp [hk] : k < (List.ofFn fun k => d.join o k).length), hre, Nat.add_zero]
    rw [cylParts_getD_rayEdges T hR arcChoice hN P (gap o ⟨k, hk⟩),
      d.childRay_edges_eq hP hmq chData ⟨k, hk⟩]
    have hb := d.seg_bounds hP hm o ⟨k, hk⟩
    have hpe : (P (gap o ⟨k, hk⟩)).edges.length + 1 = (P (gap o ⟨k, hk⟩)).verts.length :=
      (hP.1 (gap o ⟨k, hk⟩)).1.1.2.2.1
    have hslice : (((P (gap o ⟨k, hk⟩)).edges.drop (d.join o ⟨k, hk⟩)).take
        (d.rayEnd (m := m) hP hm o ⟨k, hk⟩ - d.join o ⟨k, hk⟩)) =
        (List.range (d.rayEnd (m := m) hP hm o ⟨k, hk⟩ - d.join o ⟨k, hk⟩)).map
          fun j => (P (gap o ⟨k, hk⟩)).edges.getD (d.join o ⟨k, hk⟩ + j) 0 := by
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; wr_omega
      · intro j hj1 hj2
        rw [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem _ 0 (by simp at hj2; wr_omega)).symm
    rw [hslice, List.map_map]
    apply List.map_congr_left
    intro j hj
    simp only [Function.comp_def]
    have hj_lt : d.join o ⟨k, hk⟩ + j < (P (gap o ⟨k, hk⟩)).edges.length := by
      rw [List.mem_range] at hj; wr_omega
    have he_lt : (P (gap o ⟨k, hk⟩)).edges.getD (d.join o ⟨k, hk⟩ + j) 0 < S.graph.m := by
      rw [List.getD_eq_getElem _ 0 hj_lt]
      exact ((hP.1 (gap o ⟨k, hk⟩)).1.1.2.2.2.2 ⟨_, hj_lt⟩).1
    have hget : ∀ x < S.graph.m, eInv.getD x 0 = l107ChildEInv eList x := fun x hx => by
      dsimp only [eInv]; rw [List.getD_eq_getElem _ 0 (by simp [hx]), List.getElem_ofFn]
    exact hget _ he_lt
  -- Inner masks
  have hmasks : masks = List.ofFn (fun i : Fin q =>
      chData.ch.T_c.innerMask (fun _ => false)
        (chData.ch.T_c.fullTrace chData.ch.hR_c (chData.ch.hN_c.grounded i)
          (chData.ch.hN_c.avoids_center i))) := by
    apply List.ext_getElem (by simp [masks])
    intro i h1 h2
    simp only [masks, List.getElem_ofFn]
    have h := chData.hinnerMask ⟨i, by simpa using h2⟩
    rw [chData.harc] at h
    exact h.symm
  -- Chord words
  have hchords : chords = List.ofFn chData.ch.T_c.chordWords := by
    have hordL : (B.l107PeelOrdCells m hm).length = (B.l107PeelSurvKs m).length :=
      B.l107PeelOrdCells_length m hm
    apply List.ext_getElem (by simp [chords, l107ChordPartsList, hRc_len]; wr_omega)
    intro idx h1 h2
    rw [List.getElem_ofFn]
    cases idx with
    | zero =>
      simp only [chords, l107ChordPartsList, List.getElem_cons_zero]
      exact (chData.hchord_zero (by wr_omega)).symm
    | succ j =>
      have hj : j < (B.l107PeelOrdCells m hm).length := by
        rw [hordL, ← hsurv_len]; simp [chords, l107ChordPartsList] at h1; wr_omega
      have hjS : j < (B.l107PeelSurvKs m).length := by rw [← hordL]; exact hj
      let jF : Fin (B.l107PeelOrdCells m hm).length := ⟨j, hj⟩
      simp only [chords, l107ChordPartsList, List.getElem_cons_succ, List.getElem_ofFn]
      have his_get : isIntW.getD j 0 = (B.l107PeelIsInt m hm jF).toNat := by
        dsimp only [isIntW]; rw [List.getD_eq_getElem _ 0 (by simp [hj]), List.getElem_ofFn]
      cases hbi : B.l107PeelIsInt m hm jF with
      | true =>
        have his1 : isIntW.getD j 0 = 1 := by rw [his_get, hbi]; rfl
        rw [ite_eq_left his1, chData.hchord_int jF hbi]
        let k := (B.l107PeelSurvKs m)[j]'hjS
        have hsk_get : survKs.getD j 0 = k.1 := by
          dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
        rw [hsk_get, B.sphParts_getD_cell k, B.sphParts_getD_ref k]
        have hd_eq : B.cells[k].encode.getD 0 0 = B.cells[k].ports.length := by
          simp [Cell.encode, encList]
        rw [hd_eq]
        exact l107Child_intChord_eq B hm k
          ((B.l107PeelSurvKs_mem m k).mp (List.getElem_mem hjS)) hotn.2.2
      | false =>
        have his0 : isIntW.getD j 0 ≠ 1 := by rw [his_get, hbi]; decide
        rw [ite_eq_right his0, chData.hchord_bdry jF hbi]
        congr 1
        exact (idxOf_bdry_eq_filter_count (B.l107PeelIsInt m hm) jF hbi).symm
  -- Combine all parts into cylParts
  unfold cylParts
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hsf.1, hsf.2, hp8, hringsV, hringsE, hraysV, hraysE,
    hmasks, hchords]

/-- Pure-math bridge for `l107PrepRefine` + `l107ChildRefineBdry`: proves that `l107PrepRefineLists`
produces the exact `(bdryFaces, bdryPortsU, bdryPortsV)` inputs for `l107ChildRefineBdry`, that
all five `l107ChildRefineBdrySpec` preconditions hold on `(R_c.map, bdryCells, bdryFaces)`, and
that `l107ChildRefineList R_c.map bdryCells bdryFaces = chData.ch.T_c.map`. -/
theorem l107ChildPrepRefine_bridge {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings)
    (chData : (d.sph o).L107SphereChildData m q (by wr_omega)
      (setList S.graph.n (d.ctrV m Z₂ side o)) (setList S.graph.m (d.ctrE m Z₂ side o))
      (d.rev o) (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
      (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
      (l107ChildTracedMap (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
        (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
        ((d.sph o).l107PeelMap m (by wr_omega)) ((d.sph o).l107PeelOuterF m (by wr_omega)).1
        ⟨(d.sph o).l107PeelCtrPorts m (by wr_omega),
          setList S.graph.n (d.ctrV m Z₂ side o),
          setList S.graph.m (d.ctrE m Z₂ side o),
          ((d.sph o).l107PeelCenterF m (by wr_omega)).1⟩
        ((d.sph o).l107PeelOrdCells m (by wr_omega)) ((d.sph o).l107PeelIsInt m (by wr_omega))
        ((d.sph o).l107PeelOrdCells_face_lt m (by wr_omega))))
    {otn : List ℕ}
    (hotn : L107PeelOtnValid ⟨S.graph, n, d.sph o, m, by wr_omega⟩ otn) :
    let B := d.sph o
    let hm : m ≤ 3 * n := by wr_omega
    let vList := l107ChildSetList S.graph.n (d.holeV m Z₂ side o)
    let vInv := List.ofFn fun v : Fin S.graph.n => l107ChildVInv vList v.1
    let survKs := (B.l107PeelSurvKs m).map Fin.val
    let isIntW := List.ofFn fun j => (B.l107PeelIsInt m hm j).toNat
    let M_c := B.l107PeelMap m hm
    let R_c := chData.ch.R_c
    let bdryKs := l107ChildBdryKs (B.l107PeelOrdCells m hm).length (B.l107PeelIsInt m hm)
    let bdryCells := bdryKs.map fun j =>
      R_c.cells[j.1 + 1]'(by rw [chData.hRc_len, ← B.l107PeelOrdCells_length m hm]; wr_omega)
    let bdryFaces : Fin bdryCells.length → Fin R_c.map.F := fun p =>
      let j := bdryKs[p.1]'(by simpa [bdryCells] using p.2)
      ⟨(B.l107PeelOrdCells m hm)[j].face, by
        rw [show R_c.map.F = M_c.F by dsimp only [R_c]; rw [chData.hR_eq]; rfl]
        exact B.l107PeelOrdCells_face_lt m hm j⟩
    let out := l107PrepRefineLists B.words B.cells.length survKs isIntW otn vInv
    out.1 = (List.ofFn fun p : Fin bdryCells.length => (bdryFaces p).1) ∧
    out.2.1 = (bdryCells.map fun c => c.ports.getD 0 0) ∧
    out.2.2 = (bdryCells.map fun c => c.ports.getD 1 0) ∧
    R_c.map.IsValid ∧
    (∀ i : Fin bdryCells.length, bdryCells[i].ports.length = 2) ∧
    (∀ i : Fin bdryCells.length, bdryCells[i].ports.Nodup) ∧
    (∀ i : Fin bdryCells.length, R_c.map.AppearsAround (bdryFaces i) bdryCells[i].ports) ∧
    (∀ i j : Fin bdryCells.length, i ≠ j → ¬ R_c.map.SameFace (bdryFaces i) (bdryFaces j)) ∧
    l107ChildRefineList R_c.map bdryCells bdryFaces = chData.ch.T_c.map ∧
    (∀ i : Fin bdryCells.length,
      bdryCells[i].ports.getD 0 0 < vList.length ∧ bdryCells[i].ports.getD 1 0 < vList.length) := by
  intro B hm vList vInv survKs isIntW M_c R_c bdryKs bdryCells bdryFaces out
  have hordL : (B.l107PeelOrdCells m hm).length = (B.l107PeelSurvKs m).length :=
    B.l107PeelOrdCells_length m hm
  have hsurvL : survKs.length = (B.l107PeelOrdCells m hm).length := by
    rw [hordL]; exact List.length_map _
  have hjs : ((List.range survKs.length).filter fun j => isIntW.getD j 0 == 0) =
      bdryKs.map Fin.val := by
    rw [hsurvL]; exact filter_range_isInt_eq (B.l107PeelIsInt m hm)
  -- Obtain `hbdry_two` via `B.l107PeelHost`
  obtain ⟨c1', c3', c5'⟩ := d.ctr_conds hm hA o
  have hV_iff : ∀ v, v ∈ setList S.graph.n (d.ctrV m Z₂ side o) ↔ v ∈ d.ctrV m Z₂ side o :=
    fun v => mem_setList d.ctrV_lt
  have hE_iff : ∀ e, e ∈ setList S.graph.m (d.ctrE m Z₂ side o) ↔ e ∈ d.ctrE m Z₂ side o :=
    fun e => mem_setList d.ctrE_lt
  obtain ⟨ph⟩ := B.l107PeelHost (q := q) (by wr_omega)
    (setList S.graph.n (d.ctrV m Z₂ side o)) (setList S.graph.m (d.ctrE m Z₂ side o)) (d.rev o)
    (fun v hv => (hV_iff v).mpr (c1' v hv))
    (fun v hv => d.ctrV_lt v ((hV_iff v).mp hv))
    (fun e he => by obtain ⟨h, h1, h2⟩ := c3' e ((hE_iff e).mp he); exact ⟨h, (hV_iff _).mpr h1, (hV_iff _).mpr h2⟩)
    (fun e he k hk => ((hE_iff e).mp he).2.2 k hk)
    (fun v hv z hz hl => c5' v ((hV_iff v).mp hv) z hz hl)
    (fun k hk v hv hvk => ((hV_iff v).mp hv).2.2.2 k hk hvk)
  -- Helper: R_c.cells[j.1 + 1]
  have hRc_cell : ∀ j : Fin (B.l107PeelOrdCells m hm).length,
      let c := (B.l107PeelOrdCells m hm)[j]
      R_c.cells[j.1 + 1]'(by rw [chData.hRc_len, ← hordL]; wr_omega) =
        ⟨c.ports.map (l107ChildVInv vList), c.verts.map (l107ChildVInv vList),
          c.edges.map (l107ChildEInv (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))), c.face⟩ := by
    intro j
    have hcells : R_c.cells = (⟨B.l107PeelCtrPorts m hm, setList S.graph.n (d.ctrV m Z₂ side o),
        setList S.graph.m (d.ctrE m Z₂ side o), (B.l107PeelCenterF m hm).1⟩ :: B.l107PeelOrdCells m hm).map
        fun c => ⟨c.ports.map (l107ChildVInv vList), c.verts.map (l107ChildVInv vList),
          c.edges.map (l107ChildEInv (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))), c.face⟩ := by
      show chData.ch.R_c.cells = _
      rw [chData.hR_eq]; rfl
    have hget : ∀ (l₁ l₂ : List Cell) (hl : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
        l₁[i]'h1 = l₂[i]'h2 := by rintro _ _ rfl _ _ _; rfl
    rw [hget _ _ hcells (j.1 + 1) _ (by simp)]
    simp only [List.map_cons, List.getElem_cons_succ, List.getElem_map]; rfl
  have hbdry_false : ∀ j ∈ bdryKs, B.l107PeelIsInt m hm j = false := fun j hj => by
    have := (List.mem_filter.mp hj).2; simp at this; exact this
  have hlen2 : ∀ i : Fin bdryCells.length, bdryCells[i].ports.length = 2 := fun i => by
    have hi : i.1 < bdryKs.length := by simpa [bdryCells] using i.2
    let j := bdryKs[i.1]'hi
    show (bdryCells[i.1]'i.2).ports.length = 2
    simp only [bdryCells, List.getElem_map]
    rw [hRc_cell j]
    simp only [List.length_map]
    exact ph.hbdry_two j (hbdry_false j (List.getElem_mem hi))
  have hRc_valid := chData.ch.hR_c
  have hbdry_idx_lt : ∀ i : Fin bdryCells.length,
      (bdryKs[i.1]'(by simpa [bdryCells] using i.2)).1 + 1 < R_c.cells.length := fun i => by
    rw [chData.hRc_len, ← hordL]; wr_omega
  have hbdry_cell_eq : ∀ i : Fin bdryCells.length,
      bdryCells[i] = R_c.cells[(bdryKs[i.1]'(by simpa [bdryCells] using i.2)).1 + 1]'(hbdry_idx_lt i) := fun i => by
    simp [bdryCells]
  have hbdry_face_eq : ∀ i : Fin bdryCells.length,
      (bdryFaces i).1 = bdryCells[i].face := fun i => by
    have hi : i.1 < bdryKs.length := by simpa [bdryCells] using i.2
    show (B.l107PeelOrdCells m hm)[bdryKs[i.1]'hi].face = (bdryCells[i.1]'i.2).face
    simp only [bdryCells, List.getElem_map]
    rw [hRc_cell (bdryKs[i.1]'hi)]
  have hbdry_nodup : bdryKs.Nodup := (List.nodup_finRange _).filter _
  -- Check out.1, out.2.1, out.2.2
  have hout1 : out.1 = List.ofFn fun p : Fin bdryCells.length => (bdryFaces p).1 := by
    dsimp only [out, l107PrepRefineLists]
    rw [hjs, List.map_map]
    apply List.ext_getElem (by simp [bdryCells])
    intro i h1 h2
    have hi : i < bdryKs.length := by simpa using h1
    let j := bdryKs[i]'hi
    have hjS : j.1 < (B.l107PeelSurvKs m).length := by rw [← hordL]; exact j.2
    let k := (B.l107PeelSurvKs m)[j.1]'hjS
    simp only [List.getElem_map, Function.comp_def, List.getElem_ofFn, bdryFaces]
    have hsk : survKs.getD j.1 0 = k.1 := by
      dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
    rw [hsk]
    have hp_lt : 3 + B.cells.length + k.1 < B.parts.length := by
      rw [B.sphParts_length]; wr_omega
    have hstart : B.words.getD (4 + B.cells.length + k.1) 0 = partStart B.parts (3 + B.cells.length + k.1) := by
      have hhd := encParts_getD_start B.parts (Nat.le_of_lt hp_lt)
      rw [show 4 + B.cells.length + k.1 = 3 + B.cells.length + k.1 + 1 by wr_omega]
      exact hhd
    have href0 : B.words.getD (B.words.getD (4 + B.cells.length + k.1) 0) 0 = (B.refs k).faceA.1 := by
      rw [hstart, ← Nat.add_zero (partStart B.parts (3 + B.cells.length + k.1))]
      have hb := encParts_getD_part B.parts hp_lt (j := 0)
        (by rw [B.sphParts_getD_ref k]; simp [BandSphere.refWords])
      rw [show B.words = encParts B.parts from rfl, hb, B.sphParts_getD_ref k]
      simp [BandSphere.refWords]
    rw [href0, congrArg Cell.face (B.l107PeelOrdCells_get_eq m hm j)]
    have hkm := (B.l107PeelSurvKs_mem m k).mp (List.getElem_mem hjS)
    exact hotn.2.2 _ hkm.1 (Or.inl hkm.2)
  have hport_get : ∀ (i : ℕ) (hi : i < bdryKs.length) (idx : ℕ) (hidx : idx < 2),
      let j := bdryKs[i]'hi
      let k := (B.l107PeelSurvKs m)[j.1]'(by rw [← hordL]; exact j.2)
      vInv.getD (B.words.getD (B.words.getD (4 + k.1) 0 + (idx + 1)) 0) 0 =
        (bdryCells[i]'(by simpa [bdryCells] using hi)).ports.getD idx 0 := by
    intro i hi idx hidx j k
    have hjS : j.1 < (B.l107PeelSurvKs m).length := by rw [← hordL]; exact j.2
    have hp_lt : 3 + k.1 < B.parts.length := by rw [B.sphParts_length]; wr_omega
    have hstart : B.words.getD (4 + k.1) 0 = partStart B.parts (3 + k.1) := by
      have hhd := encParts_getD_start B.parts (Nat.le_of_lt hp_lt)
      rw [show 4 + k.1 = 3 + k.1 + 1 by wr_omega]
      exact hhd
    have hpl2 : B.cells[k].ports.length = 2 := by
      have h2 := ph.hbdry_two j (hbdry_false j (List.getElem_mem hi))
      rwa [congrArg Cell.ports (B.l107PeelOrdCells_get_eq m hm j)] at h2
    have hcell_get : B.words.getD (B.words.getD (4 + k.1) 0 + (idx + 1)) 0 =
        B.cells[k].ports[idx]'(by wr_omega) := by
      rw [hstart]
      have hb := encParts_getD_part B.parts hp_lt (j := idx + 1)
        (by rw [B.sphParts_getD_cell k]; simp [Cell.encode, encList]; wr_omega)
      rw [show B.words = encParts B.parts from rfl, hb, B.sphParts_getD_cell k]
      simp only [Cell.encode, encList, List.append_assoc, List.cons_append, List.getD_cons_succ]
      rw [List.getD_append _ _ _ _ (by wr_omega), List.getD_eq_getElem _ 0 (by wr_omega)]
    rw [hcell_get]
    have hv_lt : B.cells[k].ports[idx]'(by wr_omega) < S.graph.n :=
      (B.cell_nd _ (List.getElem_mem k.2)).2.2 _
        ((B.cell_nd _ (List.getElem_mem k.2)).2.1 _ (List.getElem_mem _))
    have hv_inv : vInv.getD (B.cells[k].ports[idx]'(by wr_omega)) 0 =
        l107ChildVInv vList (B.cells[k].ports[idx]'(by wr_omega)) := by
      dsimp only [vInv]; rw [List.getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact hv_lt), List.getElem_ofFn]
    rw [hv_inv]
    simp only [bdryCells, List.getElem_map]
    rw [hRc_cell j, congrArg Cell.ports (B.l107PeelOrdCells_get_eq m hm j)]
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_map]; change idx < B.cells[k].ports.length; wr_omega),
      List.getElem_map]
  have hout21 : out.2.1 = bdryCells.map fun c => c.ports.getD 0 0 := by
    dsimp only [out, l107PrepRefineLists]
    rw [hjs, List.map_map]
    apply List.ext_getElem (by simp [bdryCells])
    intro i h1 h2
    have hi : i < bdryKs.length := by simpa using h1
    let j := bdryKs[i]'hi
    have hjS : j.1 < (B.l107PeelSurvKs m).length := by rw [← hordL]; exact j.2
    have hsk : survKs.getD j.1 0 = ((B.l107PeelSurvKs m)[j.1]'hjS).1 := by
      dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
    simp only [List.getElem_map, Function.comp_def]
    rw [hsk]
    simpa using hport_get i hi 0 (by wr_omega)
  have hout22 : out.2.2 = bdryCells.map fun c => c.ports.getD 1 0 := by
    dsimp only [out, l107PrepRefineLists]
    rw [hjs, List.map_map]
    apply List.ext_getElem (by simp [bdryCells])
    intro i h1 h2
    have hi : i < bdryKs.length := by simpa using h1
    let j := bdryKs[i]'hi
    have hjS : j.1 < (B.l107PeelSurvKs m).length := by rw [← hordL]; exact j.2
    have hsk : survKs.getD j.1 0 = ((B.l107PeelSurvKs m)[j.1]'hjS).1 := by
      dsimp only [survKs]; rw [List.getD_eq_getElem _ 0 (by simp [hjS]), List.getElem_map]
    simp only [List.getElem_map, Function.comp_def]
    rw [hsk]
    simpa using hport_get i hi 1 (by wr_omega)
  refine ⟨hout1, hout21, hout22, hRc_valid.1, hlen2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have h := hRc_valid.2.2.2.2.1 bdryCells[i] (by rw [hbdry_cell_eq i]; exact List.getElem_mem _)
    exact h.1
  · intro i
    have h := hRc_valid.2.2.2.2.1 bdryCells[i] (by rw [hbdry_cell_eq i]; exact List.getElem_mem _)
    obtain ⟨hf_lt, happ⟩ := h.2.2.2
    have hf : bdryFaces i = ⟨bdryCells[i].face, hf_lt⟩ := Fin.ext (hbdry_face_eq i)
    rw [hf]; exact happ
  · intro i j hij
    have hi : i.1 < bdryKs.length := by simpa [bdryCells] using i.2
    have hj : j.1 < bdryKs.length := by simpa [bdryCells] using j.2
    have hne_idx : (bdryKs[i.1]'hi).1 + 1 ≠ (bdryKs[j.1]'hj).1 + 1 := fun h => by
      have hfin : bdryKs[i.1]'hi = bdryKs[j.1]'hj := Fin.ext (by wr_omega)
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hbdry_nodup).mp hfin))
    have hfi_lt : (R_c.cells[(bdryKs[i.1]'hi).1 + 1]'(hbdry_idx_lt i)).face < R_c.map.F := by
      rw [← hbdry_cell_eq i, ← hbdry_face_eq i]; exact (bdryFaces i).2
    have hfj_lt : (R_c.cells[(bdryKs[j.1]'hj).1 + 1]'(hbdry_idx_lt j)).face < R_c.map.F := by
      rw [← hbdry_cell_eq j, ← hbdry_face_eq j]; exact (bdryFaces j).2
    have hdisj := hRc_valid.2.2.2.2.2.2.1 ⟨_, hbdry_idx_lt i⟩ ⟨_, hbdry_idx_lt j⟩
      (fun h => hne_idx (congrArg Fin.val h)) hfi_lt hfj_lt
    have hfi : bdryFaces i = ⟨(R_c.cells[(bdryKs[i.1]'hi).1 + 1]'(hbdry_idx_lt i)).face, hfi_lt⟩ :=
      Fin.ext ((hbdry_face_eq i).trans (congrArg Cell.face (hbdry_cell_eq i)))
    have hfj : bdryFaces j = ⟨(R_c.cells[(bdryKs[j.1]'hj).1 + 1]'(hbdry_idx_lt j)).face, hfj_lt⟩ :=
      Fin.ext ((hbdry_face_eq j).trans (congrArg Cell.face (hbdry_cell_eq j)))
    rw [hfi, hfj]; exact hdisj
  · rw [chData.hT_map]
    unfold l107ChildTracedMap
    have hR := chData.hR_eq
    have htransfer : ∀ (R1 R2 : Rendition) (hR12 : R1 = R2)
        (bc1 : List Cell) (bc2 : List Cell) (hbc : bc1 = bc2)
        (bf1 : Fin bc1.length → Fin R1.map.F) (bf2 : Fin bc2.length → Fin R2.map.F)
        (hbf : ∀ (i : ℕ) (h1 : i < bc1.length) (h2 : i < bc2.length), (bf1 ⟨i, h1⟩).1 = (bf2 ⟨i, h2⟩).1),
        l107ChildRefineList R1.map bc1 bf1 = l107ChildRefineList R2.map bc2 bf2 := by
      intro R1 R2 hR12 bc1 bc2 hbc bf1 bf2 hbf
      subst hR12; subst hbc
      congr 1; funext i; exact Fin.ext (hbf i.1 i.2 i.2)
    refine htransfer R_c _ hR bdryCells _ ?_ bdryFaces _ ?_
    · apply List.ext_getElem (by dsimp [bdryCells, bdryKs, B]; simp)
      intro i h1 h2
      simp only [bdryCells, List.getElem_map]
      have hcellEq : ∀ (R1 R2 : Rendition) (he : R1 = R2) (idx : ℕ)
          (ha : idx < R1.cells.length) (hb : idx < R2.cells.length),
          R1.cells[idx]'ha = R2.cells[idx]'hb := by rintro _ _ rfl _ _ _; rfl
      exact hcellEq R_c _ hR _ _ _
    · intro i h1 h2; rfl
  · intro i
    have h2 := hlen2 i
    have hcell_sub := hRc_valid.2.2.2.2.1 bdryCells[i] (by rw [hbdry_cell_eq i]; exact List.getElem_mem _)
    have hports_v : ∀ idx < 2, bdryCells[i].ports.getD idx 0 < chData.ch.S_c.graph.n := fun idx hidx => by
      rw [List.getD_eq_getElem _ 0 (by wr_omega)]
      exact hcell_sub.2.2.1 _ (hcell_sub.2.1 _ (List.getElem_mem _))
    have hgn : chData.ch.S_c.graph.n = vList.length := by rw [chData.hS_eq]; rfl
    rw [← hgn]
    exact ⟨hports_v 0 (by wr_omega), hports_v 1 (by wr_omega)⟩

end BandSphereData

end

end MinorDecomp
