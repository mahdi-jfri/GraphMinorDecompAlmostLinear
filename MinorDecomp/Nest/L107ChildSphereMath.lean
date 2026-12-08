module

public import MinorDecomp.Nest.L107ChildPeelBuild
public import MinorDecomp.Nest.L107ChildCylMath
public import MinorDecomp.Nest.L107ChildHostMath
public import MinorDecomp.Nest.Lemma107BandResult
public import MinorDecomp.Nest.Lemma108Contract
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic sphere child and planar children words (`L107ChildSphereMath`)

Connects `BandSphere.l107PeelHost` (`L107ChildPeelBuild.lean`), `buildL107ChildCyl`
(`L107ChildCylMath.lean`), and `BandSphereData.l107ChildHostFill` (`L107ChildHostMath.lean`) to
produce:
1. `BandSphere.l107SphereChild`: a deterministic `BandSphere.SphereChild` with exact word-level
   formulas for `S_c`, `R_c`, `T_c.map`, `outerFlag`, `centerFlag`, `shrunkFace`, `chordWords`,
   and `innerMask`.
2. `BandSphereData.l107ChildOf`: instantiates `l107SphereChild` for opening `o` using
   `vList = l107ChildSetList S.graph.n (d.holeV m Z₂ side o)` and
   `eList = l107ChildSetList S.graph.m (d.holeE m Z₂ side o)`.
3. `BandSphereData.l107PlanarChildren`: exact characterization of all 10 parts of
   `bc.childrenParts` (and `bc.childrenWords = encParts bc.childrenParts`) for `.planar`.
-/

namespace MinorDecomp

@[expose] public section

/-- Expected chord words for an interior surviving cell `j` (`k = survKs[j]`) of a peeled sphere:
diagonal entries `(r = c)` emit `otn (B.refs k).faceA`, off-diagonal entries `(r ≠ c)` emit
`otn ((B.refs k).chord ports[r] ports[c])`. -/
noncomputable def l107ChildIntChordWords {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m : ℕ) (hm : m ≤ 3 * n) (k : Fin B.cells.length) : List ℕ :=
  B.cells[k].ports.flatMap fun a =>
    B.cells[k].ports.map fun b =>
      if a = b then (B.l107PeelOtn m hm (B.refs k).faceA).1
      else (B.l107PeelOtn m hm ((B.refs k).chord a b)).1

/-- Expected chord words for the `p`-th boundary 2-terminal cell (`M_c.F + 4*p`, `M_c.F + 4*p + 1`).
-/
def l107ChildBdryChordWords (Fc p : ℕ) : List ℕ :=
  [Fc + 4 * p, Fc + 4 * p, Fc + 4 * p + 1, Fc + 4 * p + 1]

/-- Deterministic inner-graph edge mask of child cycle `i`: word `idx` is `1` iff `eList[idx]` lies
in `E_ctr` or in a surviving cell `k` whose `faceA` lies on the `fOpen` side of `B.Γ (m + i)`. -/
noncomputable def l107ChildInnerMask {G : Graph} {n : ℕ} (B : BandSphere G n)
    (m q : ℕ) (hmq : m + q ≤ 3 * n) (E_ctr eList : List ℕ) (i : Fin q) : List ℕ :=
  open Classical in
  eList.map fun e =>
    if e ∈ E_ctr ∨
        ∃ k ∈ B.l107PeelSurvKs m,
          B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs k).faceA B.fOpen ∧
            e ∈ B.cells[k].edges
    then 1 else 0

end

public section

/-! ## 1. `l107ChildSetList` helpers -/

theorem l107ChildSetList_eq_setList (N : ℕ) (X : Set ℕ) :
    l107ChildSetList N X = setList N X := by
  classical
  unfold l107ChildSetList setList
  apply List.filter_congr
  intro x _
  rfl

theorem l107ChildSetList_nodup (N : ℕ) (X : Set ℕ) : (l107ChildSetList N X).Nodup := by
  unfold l107ChildSetList
  exact List.nodup_range.filter _

/-! ## 2. Deterministic sphere child (`BandSphere.l107SphereChild`) -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

/-- Deterministic `BandSphere.SphereChild` bundle with exact closed-form word descriptions of
every component of `encodeCylinder`. -/
structure L107SphereChildData (m q : ℕ) (hmq : m + q ≤ 3 * n) (V_ctr E_ctr : List ℕ)
    (rev : Bool) (vList eList : List ℕ) (M_tr : NodeMap) where
  ch : B.SphereChild m q hmq V_ctr E_ctr rev
  hS_eq : ch.S_c = l107ChildSociety G vList eList (if rev then B.topList.reverse else B.topList)
  hR_eq : ch.R_c = l107ChildRend vList eList (B.l107PeelMap m (by wr_omega))
    (B.l107PeelOuterF m (by wr_omega)).1
    ⟨B.l107PeelCtrPorts m (by wr_omega), V_ctr, E_ctr, (B.l107PeelCenterF m (by wr_omega)).1⟩
    (B.l107PeelOrdCells m (by wr_omega))
  hT_map : ch.T_c.map = M_tr
  harc : ch.arcChoice_c = fun _ => false
  hvInv : ch.vInv = l107ChildVInv vList
  heInv : ch.eInv = l107ChildEInv eList
  hvEmb : ch.emb.vEmb = fun u => vList.getD u 0
  heEmb : ch.emb.eEmb = fun i => eList.getD i 0
  houter : ch.T_c.outerFlag.1 = (B.l107PeelOuterF m (by wr_omega)).1
  hcenter : ch.T_c.centerFlag.1 = (B.l107PeelCenterF m (by wr_omega)).1
  hRc_len : ch.R_c.cells.length = 1 + (B.l107PeelSurvKs m).length
  hshrunk_zero : ∀ b (h0 : 0 < ch.R_c.cells.length),
    (ch.T_c.shrunkFace (fun _ => b) ⟨0, h0⟩).1 = (B.l107PeelCenterF m (by wr_omega)).1
  hshrunk_int : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length),
    B.l107PeelIsInt m (by wr_omega) j = true →
    let k := (B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
    (ch.T_c.shrunkFace (fun _ => false) ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m (by wr_omega)]; wr_omega⟩).1 =
      (B.l107PeelOtn m (by wr_omega) (B.refs k).faceA).1 ∧
    (ch.T_c.shrunkFace (fun _ => true) ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m (by wr_omega)]; wr_omega⟩).1 =
      (B.l107PeelOtn m (by wr_omega) (B.refs k).faceB).1
  hshrunk_bdry : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length),
    B.l107PeelIsInt m (by wr_omega) j = false →
    (ch.T_c.shrunkFace (fun _ => false) ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m (by wr_omega)]; wr_omega⟩).1 =
      (B.l107PeelMap m (by wr_omega)).F +
        4 * (l107ChildBdryKs (B.l107PeelOrdCells m (by wr_omega)).length (B.l107PeelIsInt m (by wr_omega))).idxOf j ∧
    (ch.T_c.shrunkFace (fun _ => true) ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m (by wr_omega)]; wr_omega⟩).1 =
      (B.l107PeelMap m (by wr_omega)).F +
        4 * (l107ChildBdryKs (B.l107PeelOrdCells m (by wr_omega)).length (B.l107PeelIsInt m (by wr_omega))).idxOf j + 2
  hchord_zero : ∀ (h0 : 0 < ch.R_c.cells.length),
    ch.T_c.chordWords ⟨0, h0⟩ = []
  hchord_int : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length),
    B.l107PeelIsInt m (by wr_omega) j = true →
    let k := (B.l107PeelSurvKs m)[j.1]'(by simpa [l107PeelOrdCells] using j.2)
    ch.T_c.chordWords ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m (by wr_omega)]; wr_omega⟩ =
      l107ChildIntChordWords B m (by wr_omega) k
  hchord_bdry : ∀ (j : Fin (B.l107PeelOrdCells m (by wr_omega)).length),
    B.l107PeelIsInt m (by wr_omega) j = false →
    ch.T_c.chordWords ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m (by wr_omega)]; wr_omega⟩ =
      l107ChildBdryChordWords (B.l107PeelMap m (by wr_omega)).F
        ((l107ChildBdryKs (B.l107PeelOrdCells m (by wr_omega)).length (B.l107PeelIsInt m (by wr_omega))).idxOf j)
  hinnerMask : ∀ i : Fin q,
    ch.T_c.innerMask ch.arcChoice_c
        (ch.T_c.fullTrace ch.hR_c (ch.hN_c.grounded i) (ch.hN_c.avoids_center i)) =
      l107ChildInnerMask B m q hmq E_ctr eList i

theorem l107PeelOrdCells_get_eq (m : ℕ) (hm : m ≤ 3 * n)
    (j : Fin (B.l107PeelOrdCells m hm).length) :
    (B.l107PeelOrdCells m hm)[j] =
      let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm ▸ j.2)
      ⟨B.cells[k].ports, B.cells[k].verts, B.cells[k].edges, (B.l107PeelOtn m hm (B.refs k).faceA).1⟩ :=
  List.getElem_map _

theorem l107PeelOrdCells_face_lt (m : ℕ) (hm : m ≤ 3 * n)
    (j : Fin (B.l107PeelOrdCells m hm).length) :
    (B.l107PeelOrdCells m hm)[j].face < (B.l107PeelMap m hm).F := by
  rw [congrArg Cell.face (B.l107PeelOrdCells_get_eq m hm j)]
  exact (B.l107PeelOtn m hm _).2

/-- Build the deterministic `BandSphere.L107SphereChildData` for `vList` and `eList`. -/
theorem l107SphereChild (m q : ℕ) (hmq : m + q ≤ 3 * n) (V_ctr E_ctr : List ℕ) (rev : Bool)
    (c1 : ∀ v ∈ B.rimN m, v ∈ V_ctr) (c2 : ∀ v ∈ V_ctr, v < G.n)
    (c3 : ∀ e ∈ E_ctr, ∃ h : e < G.m, (G.edge ⟨e, h⟩).1 ∈ V_ctr ∧ (G.edge ⟨e, h⟩).2 ∈ V_ctr)
    (c4 : ∀ e ∈ E_ctr, ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA → e ∉ B.cells[k].edges)
    (c5 : ∀ v ∈ V_ctr, ∀ z, B.outM m z → B.M.lab z = some v → v ∈ B.rimN m)
    (c6 : ∀ k : Fin B.cells.length, B.outM m (B.refs k).faceA →
      ∀ v ∈ V_ctr, v ∈ B.cells[k].verts → v ∈ B.rimN m)
    {vList eList : List ℕ}
    (hv_nd : vList.Nodup)
    (hv_mem : ∀ v, v ∈ vList ↔
      (∃ z : Fin B.M.F, B.outM m z ∧ (B.inTop z ∨ B.M.OnCycle (B.Γ (top n)) z) ∧ B.M.lab z = some v) ∨
      v ∈ V_ctr ∨
      ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧ v ∈ B.cells[k].verts)
    (he_nd : eList.Nodup)
    (he_mem : ∀ e, e ∈ eList ↔
      e ∈ E_ctr ∨
      ∃ k : Fin B.cells.length, B.outM m (B.refs k).faceA ∧ B.inTop (B.refs k).faceA ∧ e ∈ B.cells[k].edges) :
    Nonempty (B.L107SphereChildData m q hmq V_ctr E_ctr rev vList eList
      (l107ChildTracedMap vList eList (B.l107PeelMap m (by wr_omega)) (B.l107PeelOuterF m (by wr_omega)).1
        ⟨B.l107PeelCtrPorts m (by wr_omega), V_ctr, E_ctr, (B.l107PeelCenterF m (by wr_omega)).1⟩
        (B.l107PeelOrdCells m (by wr_omega)) (B.l107PeelIsInt m (by wr_omega))
        (B.l107PeelOrdCells_face_lt m (by wr_omega)))) := by
  classical
  have hm_le : m ≤ 3 * n := by wr_omega
  obtain ⟨ph⟩ := B.l107PeelHost hmq V_ctr E_ctr rev c1 c2 c3 c4 c5 c6
  let c_ctr : Cell := ⟨B.l107PeelCtrPorts m hm_le, V_ctr, E_ctr, (B.l107PeelCenterF m hm_le).1⟩
  let ordCells := B.l107PeelOrdCells m hm_le
  let M_c := B.l107PeelMap m hm_le
  let outerF := B.l107PeelOuterF m hm_le
  let centerF := B.l107PeelCenterF m hm_le
  let isInt := B.l107PeelIsInt m hm_le
  have hord_f_lt : ∀ j : Fin ordCells.length, ordCells[j].face < M_c.F :=
    B.l107PeelOrdCells_face_lt m hm_le
  have hv_mem' : ∀ v, v ∈ vList ↔ v ∈ ph.H_c.verts := fun v => (hv_mem v).trans (ph.hH_verts v).symm
  have he_mem' : ∀ e, e ∈ eList ↔ e ∈ ph.H_c.edges := fun e => (he_mem e).trans (ph.hH_edges e).symm
  have hint_faceA : ∀ (j : Fin ordCells.length) (hj : isInt j = true) (hfk : ordCells[j].face < M_c.F),
      M_c.SameFace (ph.intRef j hj).faceA ⟨ordCells[j].face, hfk⟩ := fun j hj hfk => by
    have heq : (ph.intRef j hj).faceA = ⟨ordCells[j].face, hfk⟩ := by
      apply Fin.ext
      rw [ph.hint_faceA_eq j hj]
      exact (congrArg Cell.face (B.l107PeelOrdCells_get_eq m hm_le j)).symm
    rw [heq]; exact M_c.toMap.sameFace_refl _
  obtain ⟨cyl⟩ := buildL107ChildCyl ph.hH_sub ph.hΩ_nd ph.hΩ_sub hv_nd hv_mem' he_nd he_mem'
    outerF centerF c_ctr ordCells rfl ph.hR_host ph.hord_le3 isInt ph.hbdry_two ph.intRef
    hint_faceA ph.hint_ne_outer ph.hint_ne_center ph.hint_ne_bdry ph.hint_faces_disj
    ph.hint_chords_disj hord_f_lt
    (fun i : Fin q => B.D ⟨m + i.1, by wr_omega⟩)
    (fun i : Fin q => B.l107PeelRingTrace m q hmq i)
    ph.hD_cyc ph.hD_disj ph.hD_avoids_ctr ph.hD_two_cells ph.hD_int_cells
    ph.hΓ_cyc ph.hΓ_lab_some ph.hΓ_nodes ph.hΓ_sep ph.hΓ_nested ph.hΓ_match
  let ch : B.SphereChild m q hmq V_ctr E_ctr rev := {
    H_c := ph.H_c
    Ω_c := ph.Ω_c
    S_c := cyl.tr.S_c
    emb := cyl.tr.emb
    vInv := cyl.tr.vInv
    eInv := cyl.tr.eInv
    R_c := cyl.tr.R_c
    hR_c := cyl.tr.hR_c
    hCyl_c := cyl.tr.hCyl_c
    T_c := cyl.tr.T_c
    arcChoice_c := fun _ => false
    C_c := cyl.C_c
    hN_c := cyl.hN_c
    hS_c := cyl.tr.hS_c
    hH_sub := ph.hH_sub
    hΩ_eq := ph.hΩ_eq
    hv_left := cyl.tr.hv_left
    hv_right := cyl.tr.hv_right
    he_left := cyl.tr.he_left
    he_right := cyl.tr.he_right
    hCc_eq := cyl.hCc_eq
    hH_verts := ph.hH_verts
    hH_edges := ph.hH_edges
    hIV_M := fun i u hu => by
      rw [cyl.hinner_verts i u hu]
      constructor
      · rintro (⟨hD, hnode⟩ | hctr | ⟨j, hfj, hsfs, hvj⟩ | ⟨z, hlz, hsfs⟩)
        · exact Or.inl ⟨hD, (ph.hNode_D i _ hD).mp hnode⟩
        · exact Or.inr (Or.inl hctr)
        · let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)
          have hkm := (B.l107PeelSurvKs_mem m k).mp (List.getElem_mem _)
          have hvs : cyl.tr.emb.vEmb u ∈ B.cells[k].verts := by
            rw [congrArg Cell.verts (B.l107PeelOrdCells_get_eq m hm_le j)] at hvj; exact hvj
          exact Or.inr (Or.inr (Or.inl ⟨k, hkm.1, hkm.2, (ph.hCell_sfs i j hfj).mp hsfs, hvs⟩))
        · rcases (ph.hFlag_sfs i (cyl.tr.emb.vEmb u)).mp ⟨z, hlz, hsfs⟩ with
            ⟨z₀, hout₀, htop₀, hlz₀, hsfs₀⟩ | ⟨c, hc, hce⟩
          · exact Or.inr (Or.inr (Or.inr ⟨z₀, hout₀, htop₀, hlz₀, hsfs₀⟩))
          · exact Or.inr (Or.inl (hce ▸ (ph.hR_host.2.2.2.2.1 c_ctr List.mem_cons_self).2.1 c hc))
      · rintro (⟨hD, hnode⟩ | hctr | ⟨k, houtk, htopk, hsfs, hvk⟩ | ⟨z₀, hout₀, htop₀, hlz₀, hsfs₀⟩)
        · exact Or.inl ⟨hD, (ph.hNode_D i _ hD).mpr hnode⟩
        · exact Or.inr (Or.inl hctr)
        · have hkm : k ∈ B.l107PeelSurvKs m := (B.l107PeelSurvKs_mem m k).mpr ⟨houtk, htopk⟩
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hkm
          let jF : Fin ordCells.length := ⟨j, (B.l107PeelOrdCells_length m hm_le).symm ▸ hj⟩
          refine Or.inr (Or.inr (Or.inl ⟨jF, hord_f_lt jF, (ph.hCell_sfs i jF (hord_f_lt jF)).mpr ?_, ?_⟩))
          · change B.M.SameFaceSide _ (B.refs (B.l107PeelSurvKs m)[j]).faceA _; rw [hget]; exact hsfs
          · rw [congrArg Cell.verts (B.l107PeelOrdCells_get_eq m hm_le jF)]
            change cyl.tr.emb.vEmb u ∈ B.cells[(B.l107PeelSurvKs m)[j]].verts
            rw [congrArg (fun x : Fin B.cells.length => B.cells[x].verts) hget]; exact hvk
        · exact Or.inr (Or.inr (Or.inr ((ph.hFlag_sfs i _).mpr (Or.inl ⟨z₀, hout₀, htop₀, hlz₀, hsfs₀⟩))))
    hIE_M := fun i e he => by
      rw [cyl.hinner_edges i e he]
      constructor
      · rintro (hctr | ⟨j, hfj, hsfs, hej⟩)
        · exact Or.inl hctr
        · let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)
          have hkm := (B.l107PeelSurvKs_mem m k).mp (List.getElem_mem _)
          have hes : cyl.tr.emb.eEmb e ∈ B.cells[k].edges := by
            rw [congrArg Cell.edges (B.l107PeelOrdCells_get_eq m hm_le j)] at hej; exact hej
          exact Or.inr ⟨k, hkm.1, hkm.2, (ph.hCell_sfs i j hfj).mp hsfs, hes⟩
      · rintro (hctr | ⟨k, houtk, htopk, hsfs, hek⟩)
        · exact Or.inl hctr
        · have hkm : k ∈ B.l107PeelSurvKs m := (B.l107PeelSurvKs_mem m k).mpr ⟨houtk, htopk⟩
          obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hkm
          let jF : Fin ordCells.length := ⟨j, (B.l107PeelOrdCells_length m hm_le).symm ▸ hj⟩
          refine Or.inr ⟨jF, hord_f_lt jF, (ph.hCell_sfs i jF (hord_f_lt jF)).mpr ?_, ?_⟩
          · change B.M.SameFaceSide _ (B.refs (B.l107PeelSurvKs m)[j]).faceA _; rw [hget]; exact hsfs
          · rw [congrArg Cell.edges (B.l107PeelOrdCells_get_eq m hm_le jF)]
            change cyl.tr.emb.eEmb e ∈ B.cells[(B.l107PeelSurvKs m)[j]].edges
            rw [congrArg (fun x : Fin B.cells.length => B.cells[x].edges) hget]; exact hek
  }
  have hRc_len : ch.R_c.cells.length = 1 + (B.l107PeelSurvKs m).length :=
    cyl.tr.hRc_len.trans (by rw [B.l107PeelOrdCells_length m hm_le])
  refine ⟨⟨ch, ph.hΩ_eq ▸ cyl.tr.hS_eq, cyl.tr.hR_eq, cyl.tr.hT_map, rfl,
    cyl.tr.hvInv_eq, cyl.tr.heInv_eq, cyl.tr.hemb_v, cyl.tr.hemb_e,
    congrArg Fin.val cyl.tr.houter_eq, congrArg Fin.val cyl.tr.hctr_eq, hRc_len,
    cyl.tr.hshrunk_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    have h := cyl.tr.hshrunk_int j hj
    rw [ph.hint_faceA_eq j hj, ph.hint_faceB_eq j hj] at h
    exact h
  · intro j hj
    exact cyl.tr.hshrunk_bdry j hj
  · intro h0
    unfold TracedMap.chordWords
    rw [dite_eq_left cyl.tr.hRc_center.symm]
  · intro j hj
    let k := (B.l107PeelSurvKs m)[j.1]'(B.l107PeelOrdCells_length m hm_le ▸ j.2)
    have hne0 : j.1 + 1 ≠ ch.R_c.center := by rw [cyl.tr.hRc_center]; wr_omega
    unfold TracedMap.chordWords l107ChildIntChordWords
    rw [dite_eq_right hne0]
    have hcell : ch.R_c.cells[j.1 + 1]'(by rw [hRc_len, ← B.l107PeelOrdCells_length m hm_le]; wr_omega) =
        ⟨ordCells[j].ports.map cyl.tr.vInv, ordCells[j].verts.map cyl.tr.vInv,
         ordCells[j].edges.map cyl.tr.eInv, ordCells[j].face⟩ := cyl.tr.hRc_cell_succ j
    have hports_eq : (ordCells[j.1]'j.2).ports = B.cells[k].ports := by
      have h := congrArg Cell.ports (B.l107PeelOrdCells_get_eq m hm_le j)
      exact h
    simp only [Fin.getElem_fin, hcell, List.flatMap_map, List.map_map]
    rw [hports_eq]
    apply List.flatMap_congr
    intro a ha
    apply List.map_congr_left
    intro b hb
    have haV : a ∈ ph.H_c.verts :=
      (ph.hR_host.2.2.2.2.1 ordCells[j] (List.mem_cons_of_mem _ (List.getElem_mem j.2))).2.2.1 a
        ((ph.hR_host.2.2.2.2.1 ordCells[j] (List.mem_cons_of_mem _ (List.getElem_mem j.2))).2.1 a (hports_eq.symm ▸ ha))
    have hbV : b ∈ ph.H_c.verts :=
      (ph.hR_host.2.2.2.2.1 ordCells[j] (List.mem_cons_of_mem _ (List.getElem_mem j.2))).2.2.1 b
        ((ph.hR_host.2.2.2.2.1 ordCells[j] (List.mem_cons_of_mem _ (List.getElem_mem j.2))).2.1 b (hports_eq.symm ▸ hb))
    have hch := cyl.tr.hchord_int ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m hm_le]; wr_omega⟩ hne0 hj
      (cyl.tr.vInv a) (cyl.tr.vInv b)
    simp only [Function.comp_apply]
    rw [congrArg Fin.val hch]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      exact congrArg Fin.val (ph.hint_faceA_eq j hj)
    · have hne_inv : cyl.tr.vInv a ≠ cyl.tr.vInv b := fun heq =>
        hab (by rw [← (cyl.tr.hv_right a haV).1, ← (cyl.tr.hv_right b hbV).1, heq])
      simp only [hab, hne_inv, ↓reduceIte]
      rw [(cyl.tr.hv_right a haV).1, (cyl.tr.hv_right b hbV).1]
      exact congrArg Fin.val (ph.hint_chord_eq j hj a ha b hb hab)
  · intro j hj
    have hne0 : j.1 + 1 ≠ ch.R_c.center := by rw [cyl.tr.hRc_center]; wr_omega
    unfold TracedMap.chordWords l107ChildBdryChordWords
    rw [dite_eq_right hne0]
    let jIdx : Fin ch.R_c.cells.length := ⟨j.1 + 1, by rw [hRc_len, ← B.l107PeelOrdCells_length m hm_le]; wr_omega⟩
    have hcp := cyl.tr.hR_c.cell_props (List.getElem_mem jIdx.2)
    have hlen2 : (ch.R_c.cells[jIdx.1]'jIdx.2).ports.length = 2 := by
      show (cyl.tr.R_c.cells[j.1 + 1]'jIdx.2).ports.length = 2
      rw [cyl.tr.hRc_cell_succ j, List.length_map]
      exact ph.hbdry_two j hj
    rcases hp : (ch.R_c.cells[jIdx.1]'jIdx.2).ports with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · rw [hp] at hlen2; simp at hlen2
    · rw [hp] at hlen2; simp at hlen2
    · have huv : u ≠ v := by
        have hnd : (ch.R_c.cells[jIdx.1]'jIdx.2).ports.Nodup := hcp.1
        rw [hp] at hnd; simpa using hnd
      have h0 : (ch.R_c.cells[jIdx]).ports.getD 0 0 = u := by
        change (ch.R_c.cells[jIdx.1]'jIdx.2).ports.getD 0 0 = u
        rw [hp]; rfl
      simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append]
      have h1 := cyl.tr.hchord_bdry jIdx hne0 hj u u
      have h2 := cyl.tr.hchord_bdry jIdx hne0 hj u v
      have h3 := cyl.tr.hchord_bdry jIdx hne0 hj v u
      have h4 := cyl.tr.hchord_bdry jIdx hne0 hj v v
      rw [h0] at h1 h2 h3 h4
      simp only [↓reduceIte, huv.symm] at h1 h2 h3 h4
      change [((cyl.tr.T_c.cellData jIdx hne0).chord u u).1,
              ((cyl.tr.T_c.cellData jIdx hne0).chord u v).1,
              ((cyl.tr.T_c.cellData jIdx hne0).chord v u).1,
              ((cyl.tr.T_c.cellData jIdx hne0).chord v v).1] = _
      have hjIdx_sub : (⟨jIdx.1 - 1, by simp [jIdx]; exact j.2⟩ : Fin ordCells.length) = j :=
        Fin.ext (by simp [jIdx])
      rw [h1, h2, h3, h4, hjIdx_sub]
    · rw [hp] at hlen2; simp at hlen2
  · intro i
    unfold TracedMap.innerMask l107ChildInnerMask
    have hlen_m : ch.S_c.graph.m = eList.length := by
      have hSeq : ch.S_c = l107ChildSociety G vList eList ph.Ω_c := cyl.tr.hS_eq
      rw [hSeq]; simp [l107ChildSociety, l107ChildGraph, Graph.m]
    apply List.ext_getElem (by simp [hlen_m])
    intro idx h1 h2
    have hidx_e : idx < eList.length := by simpa using h2
    have hidx_m : idx < ch.S_c.graph.m := hlen_m.symm ▸ hidx_e
    rw [List.getElem_ofFn, List.getElem_map]
    have hemb : ch.emb.eEmb idx = eList[idx]'hidx_e := by
      rw [cyl.tr.hemb_e]; exact List.getD_eq_getElem _ _ hidx_e
    have hiff : idx ∈ (ch.T_c.innerSubgraph ch.arcChoice_c
          (ch.T_c.fullTrace ch.hR_c (ch.hN_c.grounded i) (ch.hN_c.avoids_center i))).edges ↔
        eList[idx]'hidx_e ∈ E_ctr ∨
          ∃ k ∈ B.l107PeelSurvKs m,
            B.M.SameFaceSide (B.Γ ⟨m + i.1, by wr_omega⟩) (B.refs k).faceA B.fOpen ∧
              eList[idx]'hidx_e ∈ B.cells[k].edges := by
      rw [ch.hIE_M i idx hidx_m, hemb]
      constructor
      · rintro (h | ⟨k, ho, ht, hs, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, (B.l107PeelSurvKs_mem m k).mpr ⟨ho, ht⟩, hs, he⟩
      · rintro (h | ⟨k, hkm, hs, he⟩)
        · exact Or.inl h
        · obtain ⟨ho, ht⟩ := (B.l107PeelSurvKs_mem m k).mp hkm
          exact Or.inr ⟨k, ho, ht, hs, he⟩
    by_cases hcond : idx ∈ (ch.T_c.innerSubgraph ch.arcChoice_c
        (ch.T_c.fullTrace ch.hR_c (ch.hN_c.grounded i) (ch.hN_c.avoids_center i))).edges
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
    · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.mpr h))]

end BandSphere

/-! ## 3. Deterministic `BandSphereData` children and planar words -/

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-- Build the deterministic `L107SphereChildData` for opening `o` using sorted lists
`vList = l107ChildSetList S.graph.n (d.holeV m Z₂ side o)` and
`eList = l107ChildSetList S.graph.m (d.holeE m Z₂ side o)`. -/
theorem l107ChildOf {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side) (o : Fin κ.openings) :
    let B := d.sph o
    let V_ctr := setList S.graph.n (d.ctrV m Z₂ side o)
    let E_ctr := setList S.graph.m (d.ctrE m Z₂ side o)
    let vList := l107ChildSetList S.graph.n (d.holeV m Z₂ side o)
    let eList := l107ChildSetList S.graph.m (d.holeE m Z₂ side o)
    Nonempty (B.L107SphereChildData m q (by wr_omega) V_ctr E_ctr (d.rev o) vList eList
      (l107ChildTracedMap vList eList (B.l107PeelMap m (by wr_omega)) (B.l107PeelOuterF m (by wr_omega)).1
        ⟨B.l107PeelCtrPorts m (by wr_omega), V_ctr, E_ctr, (B.l107PeelCenterF m (by wr_omega)).1⟩
        (B.l107PeelOrdCells m (by wr_omega)) (B.l107PeelIsInt m (by wr_omega))
        (B.l107PeelOrdCells_face_lt m (by wr_omega)))) := by
  intro B V_ctr E_ctr vList eList
  have hm : m ≤ 3 * n := by wr_omega
  obtain ⟨c1', c3', c5'⟩ := d.ctr_conds hm hA o
  have hV_iff : ∀ v, v ∈ V_ctr ↔ v ∈ d.ctrV m Z₂ side o := fun v => mem_setList d.ctrV_lt
  have hE_iff : ∀ e, e ∈ E_ctr ↔ e ∈ d.ctrE m Z₂ side o := fun e => mem_setList d.ctrE_lt
  have hholeV_lt : ∀ v ∈ d.holeV m Z₂ side o, v < S.graph.n := fun v hv => by
    rcases hv with ⟨hcore, _⟩ | ⟨hreg, _, _⟩
    · exact B.insideV_lt (B.coreV_sub_insideV hcore)
    · exact (d.regV_lt_Z hreg).1
  have hholeE_lt : ∀ e ∈ d.holeE m Z₂ side o, e < S.graph.m := fun e he => by
    rcases he with ⟨hcore, _⟩ | ⟨hreg, _⟩
    · exact (B.insideE_ends (B.coreE_sub_insideE hcore)).1
    · exact (d.regE_ends hreg).1
  exact B.l107SphereChild m q (by wr_omega) V_ctr E_ctr (d.rev o)
    (fun v hv => (hV_iff v).mpr (c1' v hv))
    (fun v hv => d.ctrV_lt v ((hV_iff v).mp hv))
    (fun e he => by
      obtain ⟨h, h1, h2⟩ := c3' e ((hE_iff e).mp he)
      exact ⟨h, (hV_iff _).mpr h1, (hV_iff _).mpr h2⟩)
    (fun e he k hk => ((hE_iff e).mp he).2.2 k hk)
    (fun v hv z hz hl => c5' v ((hV_iff v).mp hv) z hz hl)
    (fun k hk v hv hvk => ((hV_iff v).mp hv).2.2.2 k hk hvk)
    (l107ChildSetList_nodup _ _)
    (fun v => by
      rw [mem_l107ChildSetList hholeV_lt, ← d.child_holeV hm hA o v]
      simp only [hV_iff]; rfl)
    (l107ChildSetList_nodup _ _)
    (fun e => by
      rw [mem_l107ChildSetList hholeE_lt, ← d.child_holeE hm hA o e]
      simp only [hE_iff]; rfl)

/-- Word-level summary of `bc.childrenParts` when `bc` is assembled from `d.l107ChildHostFill` and
`d.l107ChildOf`. -/
theorem l107Children_parts (hCyl : R.IsCylindrical) {hs : 0 < s}
    (hP : T.IsRays hR arcChoice hN hs P) (hgap : ∀ o, StrictMono (gap o))
    {m q : ℕ} (hmq : m + q = 3 * n) (hq : 0 < q)
    {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)} (hA : d.IsAssign m Z₂ side)
    (out : d.HostFill m Z₂ side)
    (hout_holes : ∀ o, (out.holes o).1 = (d.hole o).1)
    {M_tr : Fin κ.openings → NodeMap}
    (chData : ∀ o : Fin κ.openings,
      (d.sph o).L107SphereChildData m q (by wr_omega)
        (setList S.graph.n (d.ctrV m Z₂ side o))
        (setList S.graph.m (d.ctrE m Z₂ side o)) (d.rev o)
        (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
        (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
        (M_tr o)) :
    let bc := d.childrenOf hCyl hP hgap hmq hq hA out (fun o => (chData o).ch)
    bc.childrenParts =
      [out.B.encode, List.ofFn fun o => (d.hole o).1] ++
      List.ofFn (fun o => l107ChildSetList S.graph.n (d.holeV m Z₂ side o)) ++
      List.ofFn (fun o => l107ChildSetList S.graph.m (d.holeE m Z₂ side o)) ++
      List.ofFn (fun o =>
        encodeCylinder (chData o).ch.T_c (chData o).ch.hR_c (fun _ => false)
          (chData o).ch.hN_c (d.childRay hP hmq (chData o).ch)) ++
      List.ofFn (fun o => List.ofFn fun k => d.rayEnd (m := m) hP (by wr_omega) o k) := by
  intro bc
  unfold BandChildren.childrenParts
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · simp only [bc, BandSphereData.childrenOf, hout_holes]
        · congr 1; funext o
          have hvlen : (bc.S' o).graph.n = (l107ChildSetList S.graph.n (d.holeV m Z₂ side o)).length := by
            show (chData o).ch.S_c.graph.n = _; rw [(chData o).hS_eq]; rfl
          apply List.ext_getElem (by simp [hvlen])
          intro u h1 h2
          rw [List.getElem_ofFn]
          show (chData o).ch.emb.vEmb u = _
          rw [(chData o).hvEmb]
          exact List.getD_eq_getElem _ _ h2
      · congr 1; funext o
        have helen : (bc.S' o).graph.m = (l107ChildSetList S.graph.m (d.holeE m Z₂ side o)).length := by
          show (chData o).ch.S_c.graph.m = _
          rw [(chData o).hS_eq]; simp [l107ChildSociety, l107ChildGraph, Graph.m]
        apply List.ext_getElem (by simp [helen])
        intro i h1 h2
        rw [List.getElem_ofFn]
        show (chData o).ch.emb.eEmb i = _
        rw [(chData o).heEmb]
        exact List.getD_eq_getElem _ _ h2
    · congr 1; funext o
      show encodeCylinder (chData o).ch.T_c (chData o).ch.hR_c (chData o).ch.arcChoice_c
          (chData o).ch.hN_c (d.childRay hP hmq (chData o).ch) = _
      rw [(chData o).harc]

end BandSphereData

end

end MinorDecomp
