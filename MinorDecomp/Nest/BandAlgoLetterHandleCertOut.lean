module

public import MinorDecomp.Nest.BandAlgoLetterHandleCertRectMask
public import MinorDecomp.Nest.BandAlgoPlanarCertSpheresHelpers
import MinorDecomp.Nest.LetterHandleInputGraph
import MinorDecomp.Nest.Lemma107LetterHandleNodup
import MinorDecomp.Nest.PlanarSplitHelpers
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The outstanding masks of the handle program (Lemma 10.7)

The handle program marks the outstanding vertices and edges of the band in two masks
(`voutMask` and `eoutMask` of `letterHandleOutDet`). It builds them from the inner part of the
restricted graph, the deleted vertices `Zl`, the masks of the two rectangles, and the opening nodes.
Here we show that they are the masks of the sets `Vout` and `Eout` of the pieces (`lhVoutMask_eq`,
`lhEoutMask_eq`).

The program keeps a vertex when it is inner, not deleted and in no rectangle, or when it is an
opening node. The pieces keep a vertex when it is not deleted and in no source (the annulus and
the two rectangles), or when it is an opening node. The two agree. A vertex in no source is
not outer, since the annulus holds every outer vertex. And an inner vertex of the annulus lies on
the cycle `Ω_g`. There it lies in a gap, so it is an opening node, or on a boundary, so it lies in a
rectangle.

For edges, the program keeps an inner edge with no deleted end in no rectangle cell. Such an edge
is in no annulus cell either, since those cells hold only outer edges. So it is outstanding, by
`HandleInput.cover_E`. Back, an outstanding edge is in no annulus cell, so it is not outer, since
the annulus cells hold every outer edge.
-/

namespace MinorDecomp

open MinorDecomp.Nest MinorDecomp.Wall MinorDecomp.Wram MinorDecomp.LetterKind

public section

/-- An opening node of a sphere is a node of its map. -/
theorem BandSphere.port_isNode {G : Graph} {n : ℕ} (B : BandSphere G n) {v : ℕ}
    (hv : v ∈ B.ports) : B.M.IsNode v := by
  obtain ⟨x, _, pos, _, _, hlab⟩ := B.ports_app
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ⟨_, hlab ⟨i, hi⟩⟩

/-- The outputs of the handle program (`letterHandleOutDet`). -/
noncomputable abbrev lhOutD (idx : Lemma107Idx) (st : LetterHandleStripOut) : LetterHandleOutDet :=
  letterHandleOutDet idx (letterHandleCropDet idx) (lhRcD idx st) (lhSpD idx st)

end

/-! ## 1. Bits of the masks -/

private theorem markListMask_bit' (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 = 0 ∨ (markListMask N ls).getD i 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs <;> simp

private theorem bandVoutMaskDet_bit' (n : ℕ) (innerVMask z1Mask rectVMask portsMask : List ℕ)
    {v : ℕ} (hv : v < n) :
    (bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask).getD v 0 = 0 ∨
    (bandVoutMaskDet n innerVMask z1Mask rectVMask portsMask).getD v 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [bandVoutMaskDet, hv])]
  simp only [bandVoutMaskDet, List.getElem_ofFn]
  split_ifs <;> simp

private theorem bandEoutMaskDet_bit' (G : Graph) (innerEMask z1Mask rectEMask : List ℕ)
    {e : ℕ} (he : e < G.m) :
    (bandEoutMaskDet G innerEMask z1Mask rectEMask).getD e 0 = 0 ∨
    (bandEoutMaskDet G innerEMask z1Mask rectEMask).getD e 0 = 1 := by
  rw [List.getD_eq_getElem _ _ (by simp [bandEoutMaskDet, he])]
  simp only [bandEoutMaskDet, List.getElem_ofFn]
  split_ifs <;> simp

/-- A 0/1 mask entry is `1` when it is not `0`. -/
private theorem eq_one_iff_ne_zero_of_bit {x : ℕ} (h : x = 0 ∨ x = 1) : x = 1 ↔ x ≠ 0 := by
  wr_omega

/-! ## 2. The handle band -/

public section

variable {idx : Lemma107Idx} {H : LetterHandlePre idx} {cc : LetterHandleCropCert H}
  {st : LetterHandleStripOut}
  {run : LetterHandleRun idx.T idx.hR idx.arcChoice H.hn H.hs idx.hN H.hc_room (lhPaths idx)
    (lhRadX idx H.hK) (lhRadY idx H.hK) (lhRadG idx)}
  (hrun : LetterHandleRunHit cc st run)

/-- **The opening of the handle program** is the list `openPorts` of the pieces
(`lhPortsFull_eq`). -/
theorem lhOutD_opening : (lhOutD idx st).opening = (lhSetup hrun).openPorts :=
  lhPortsFull_eq hrun

/-- The restriction of the run is the restriction of the restriction certificate. -/
private theorem lh_rc_eq : (lhSetup hrun).ext.rc = cc.ring.rc := hrun.hrc

/-- The inner vertex mask of the program marks the inner vertices of the restricted graph. -/
private theorem lh_innerV_iff {v : ℕ} (hv : v < idx.S.graph.n) :
    (letterHandleCropDet idx).ring.vMask_g.getD v 0 = 1 ↔
      v ∈ (idx.T.innerSubgraph idx.arcChoice (lhSetup hrun).ext.rc.Γ_g).verts := by
  rw [cc.hring, lh_rc_eq hrun, ← cc.ring.hvMask_iff v hv]
  refine eq_one_iff_ne_zero_of_bit ?_
  change (markListMask idx.S.graph.n _).getD v 0 = 0 ∨ (markListMask idx.S.graph.n _).getD v 0 = 1
  exact markListMask_bit' _ _ hv

/-- The inner edge mask of the program marks the inner edges of the restricted graph. -/
private theorem lh_innerE_iff {e : ℕ} (he : e < idx.S.graph.m) :
    (letterHandleCropDet idx).ring.eMask_g.getD e 0 = 1 ↔
      e ∈ (idx.T.innerSubgraph idx.arcChoice (lhSetup hrun).ext.rc.Γ_g).edges := by
  rw [cc.hring, lh_rc_eq hrun, ← cc.ring.heMask_iff e he]
  refine eq_one_iff_ne_zero_of_bit ?_
  change (markListMask idx.S.graph.m _).getD e 0 = 0 ∨ (markListMask idx.S.graph.m _).getD e 0 = 1
  exact markListMask_bit' _ _ he

/-- The mask of `Zl` marks the deletions `Zs` of the pieces (`lhRcD_Zl`). -/
private theorem lh_z1_iff {v : ℕ} (hv : v < idx.S.graph.n) :
    (markListMask idx.S.graph.n (lhRcD idx st 0).Zl).getD v 0 = 0 ↔
      v ∉ ((lhSetup hrun).Zs : Set ℕ) := by
  rw [← not_iff_not, not_not, ← ne_eq, markListMask_getD_ne_zero _ _ hv, Finset.mem_coe,
    ← (lhRcD_Zl hrun).2, List.mem_toFinset]

/-- A vertex on the boundary `Λ φ` of rectangle `φ` is a node of the refined rectangle: the cap face
of the rectangle reads `Λ φ` (`cap_labs`). -/
private theorem lh_InR_of_Λ {φ : Fin 2} {v : ℕ} (hv : v ∈ (lhSetup hrun).Λ φ) :
    (lhSetup hrun).InR φ v := by
  have hfl : some v ∈ ((lhSetup hrun).msR φ).M'.toNodeMap.faceLabs
      (letterCap (lhSetup hrun).ext.rc ((lhSetup hrun).prep.rect φ) ((lhSetup hrun).msR φ)) := by
    rw [(lhSetup hrun).cap_labs φ]
    exact List.mem_map_of_mem hv
  obtain ⟨z, -, hz⟩ := flag_of_faceLabs hfl
  exact Or.inl ⟨z, hz⟩

/-- **The outstanding vertex mask of the handle program** is the mask of `Vout`, once the
opening nodes are not deleted (`hZp`). See the module docstring for the proof. -/
theorem lhVoutMask_eq (hZp : ∀ v ∈ (lhSetup hrun).openPorts, v ∉ (lhSetup hrun).Zs) :
    (lhOutD idx st).voutMask = setMask idx.S.graph.n (lhSetup hrun).Vout := by
  wr_set su := lhSetup hrun
  have hout : (lhOutD idx st).voutMask = bandVoutMaskDet idx.S.graph.n
      (letterHandleCropDet idx).ring.vMask_g (markListMask idx.S.graph.n (lhRcD idx st 0).Zl)
      (orMasks idx.S.graph.n (lhRcD idx st 0).rectVMask (lhRcD idx st 1).rectVMask)
      (markListMask idx.S.graph.n (lhOutD idx st).opening) := rfl
  have hR : ∀ v < idx.S.graph.n,
      (orMasks idx.S.graph.n (lhRcD idx st 0).rectVMask (lhRcD idx st 1).rectVMask).getD v 0 = 0 ↔
        v ∉ {v | su.InR 0 v ∨ su.InR 1 v} := fun v hv => by
    rw [← not_iff_not, not_not, ← ne_eq, orMasks_getD_ne_zero _ _ _ hv, lhRcD_rectV_iff hrun 0 hv,
      lhRcD_rectV_iff hrun 1 hv]
    rfl
  have hP : ∀ v < idx.S.graph.n,
      (markListMask idx.S.graph.n (lhOutD idx st).opening).getD v 0 = 1 ↔
        v ∈ {v | v ∈ su.openPorts} := fun v hv => by
    rw [markListMask_getD_eq_one_iff_lt, lhOutD_opening hrun]
    exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  obtain ⟨hlen, hiff⟩ := bandVoutMaskDet_spec _ _ _ _ _ _ _ _ (fun v hv => lh_innerV_iff hrun hv)
    (fun v hv => lh_z1_iff hrun hv) hR hP
  rw [hout]
  refine list_eq_setMask_of_bits _ _ _ hlen (fun v hv => bandVoutMaskDet_bit' _ _ _ _ _ hv)
    (fun v hv => (hiff v hv).trans ?_)
  have hIO : v ∈ (idx.T.innerSubgraph idx.arcChoice su.ext.rc.Γ_g).verts ∪
      (idx.T.outerSubgraph idx.arcChoice su.ext.rc.Γ_g).verts := by
    rw [(HandleInput.part_g su).2.2.2.1]; exact hv
  constructor
  · rintro (⟨hI, hZ, hRv⟩ | hp)
    · have hR0 : ¬ su.InR 0 v := fun h => hRv (Or.inl h)
      have hR1 : ¬ su.InR 1 v := fun h => hRv (Or.inr h)
      refine ⟨hv, hZ, ?_⟩
      by_cases hA : su.InA v
      · -- An inner vertex of the annulus lies on `Ω_g`: in a gap or on a boundary.
        have hO := (HandleInput.Ma_hasVert_iff su v).mp hA
        have hΩ : v ∈ su.Ωc := su.mem_Ωc.mpr (su.inOut hI hO)
        rw [su.Ωc_eq] at hΩ
        simp only [List.mem_append] at hΩ
        right
        rcases hΩ with ((((((hX0 | hG1) | hX1) | hG2) | hY0) | hG3) | hY1) | hG4
        · exact absurd (lh_InR_of_Λ hrun (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ hX0)))) hR0
        · simp [LetterHandleSetup.openPorts, hG1]
        · exact absurd (lh_InR_of_Λ hrun (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ hX1)))) hR1
        · simp [LetterHandleSetup.openPorts, hG2]
        · exact absurd (lh_InR_of_Λ hrun (List.mem_append_left _ (List.mem_append_right _ hY0))) hR0
        · simp [LetterHandleSetup.openPorts, hG3]
        · exact absurd (lh_InR_of_Λ hrun (List.mem_append_left _ (List.mem_append_right _ hY1))) hR1
        · simp [LetterHandleSetup.openPorts, hG4]
      · exact Or.inl ⟨hA, hR0, hR1⟩
    · exact ⟨hv, hZp v hp, Or.inr hp⟩
  · rintro ⟨-, hZ, ⟨hA, hR0, hR1⟩ | hp⟩
    · refine Or.inl ⟨hIO.resolve_right fun hO => hA ((HandleInput.Ma_hasVert_iff su v).mpr hO),
        hZ, ?_⟩
      rintro (h | h)
      exacts [hR0 h, hR1 h]
    · exact Or.inr hp

/-- **The outstanding edge mask of the handle program** is the mask of `Eout`. See the module
docstring for the proof. -/
theorem lhEoutMask_eq :
    (lhOutD idx st).eoutMask = setMask idx.S.graph.m (lhSetup hrun).Eout := by
  wr_set su := lhSetup hrun
  have hout : (lhOutD idx st).eoutMask = bandEoutMaskDet idx.S.graph
      (letterHandleCropDet idx).ring.eMask_g (markListMask idx.S.graph.n (lhRcD idx st 0).Zl)
      (orMasks idx.S.graph.m (lhRcD idx st 0).rectEMask (lhRcD idx st 1).rectEMask) := rfl
  have hG : ∀ e : Fin idx.S.graph.m,
      (idx.S.graph.edge e).1 < idx.S.graph.n ∧ (idx.S.graph.edge e).2 < idx.S.graph.n :=
    fun e => H.hS.1 _ (List.getElem_mem e.2)
  have hR : ∀ e < idx.S.graph.m,
      (orMasks idx.S.graph.m (lhRcD idx st 0).rectEMask (lhRcD idx st 1).rectEMask).getD e 0 = 0 ↔
        e ∉ {e | ∃ φ, ∃ c ∈ liftRectCells su.ext.rc (su.prep.rect φ), e ∈ c.edges} :=
    fun e he => by
    rw [← not_iff_not, not_not, ← ne_eq, orMasks_getD_ne_zero _ _ _ he, lhRcD_rectE_iff hrun 0 he,
      lhRcD_rectE_iff hrun 1 he]
    constructor
    · rintro (h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩]
    · rintro ⟨φ, h⟩
      fin_cases φ
      exacts [Or.inl h, Or.inr h]
  obtain ⟨hlen, hiff⟩ := bandEoutMaskDet_spec hG _ _ _ _ _ _ (fun e he => lh_innerE_iff hrun he)
    (fun v hv => lh_z1_iff hrun hv) hR
  rw [hout]
  refine list_eq_setMask_of_bits _ _ _ hlen (fun e he => bandEoutMaskDet_bit' _ _ _ _ he)
    (fun e he => (hiff e he).trans ?_)
  have hdisj := (HandleInput.part_g su).2.2.2.2.1
  constructor
  · rintro ⟨hI, h1, h2, hRe⟩
    by_contra hE
    rcases HandleInput.cover_E su e he h1 h2 hE with ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩ | ⟨c, hc, hec⟩
    · obtain ⟨-, hO, -⟩ := su.ext.rc.houterCells_edges c hc e hec
      exact Set.disjoint_left.mp hdisj hI hO
    · exact hRe ⟨0, c, hc, hec⟩
    · exact hRe ⟨1, c, hc, hec⟩
  · rintro ⟨h, h1, h2, hO, hRc⟩
    have hIO : e ∈ (idx.T.innerSubgraph idx.arcChoice su.ext.rc.Γ_g).edges ∪
        (idx.T.outerSubgraph idx.arcChoice su.ext.rc.Γ_g).edges := by
      rw [(HandleInput.part_g su).2.2.2.2.2.1]; exact he
    refine ⟨hIO.resolve_right fun heO => ?_, h1.2.1, h2.2.1, ?_⟩
    · obtain ⟨i, hi, -⟩ := su.ext.rc.houterCells_cov e heO
      exact hO _ (List.getElem_mem i.2) hi
    · rintro ⟨φ, c, hc, hec⟩
      exact hRc φ c hc hec

end

end MinorDecomp
