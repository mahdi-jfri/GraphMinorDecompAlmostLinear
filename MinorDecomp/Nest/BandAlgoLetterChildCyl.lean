module

public import MinorDecomp.Nest.BandAlgoLetterHandleDet
public import MinorDecomp.Nest.L107ChildSphereMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# The child cylinder words of a letter band (Lemma 10.7)

Lemma 10.7 (`lem:band-step`) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) cuts the traced sphere of an
opening along its top trace and reads a cylinder from the inside. The answer of a letter band holds
this cylinder as words. The program of a handle band writes them by `letterChildCylDet`, and the
program of a crosscap band by `lcEncodeChildCylDet`, which computes the same words.

Here we show that these words are the words of the child cylinder of nest, for any band kind, at
the level `m = 0` (`BandSphereData.letterChildCylDet_eq`). The child cylinder is the one of
`BandSphereData.l107ChildOf`, whose fields give each part of the words in closed form. The
theorem asks that the inputs of `letterChildCylDet` are these closed forms: the lists of the
child, the peeled map, its two faces, the kept cells and their faces and chords, the level cycles,
the core edge masks of the levels, and the pulled back gap radial paths. The program's tables give
these inputs; the letter certificates show it.

The proof compares the parts of the words one by one with `cylParts`.
-/

namespace MinorDecomp

public section

/-! ## 1. Small facts on lists -/

/-- A list of `1 + N` entries given as a head and a map over `Fin N` is a `List.ofFn`. -/
private theorem cons_map_finRange_eq_ofFn {α : Type*} {N M : ℕ} (a : α) (f : Fin N → α)
    (g : Fin M → α) (hNM : N + 1 = M) (h0 : ∀ h : 0 < M, g ⟨0, h⟩ = a)
    (hs : ∀ j (hj : j < N) (h : j + 1 < M), g ⟨j + 1, h⟩ = f ⟨j, hj⟩) :
    a :: (List.finRange N).map f = List.ofFn g := by
  apply List.ext_getElem (by simp; wr_omega)
  intro i h1 h2
  rw [List.getElem_ofFn]
  cases i with
  | zero => exact (h0 _).symm
  | succ j =>
    have hj : j < N := by simp at h1; wr_omega
    simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_finRange]
    exact (hs j hj _).symm

/-- The length of the chord words of a cell that is not the center. -/
private theorem chordWords_length {S : Society} {R : Rendition} (T : TracedMap S R)
    (i : Fin R.cells.length) (hi : i.1 ≠ R.center) :
    (T.chordWords i).length = R.cells[i].ports.length * R.cells[i].ports.length := by
  unfold TracedMap.chordWords
  rw [dite_eq_right hi, List.length_flatMap]
  simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]

/-- The words of a two-terminal boundary cell. -/
private theorem bdry_words_two {a b : ℕ} (hab : a ≠ b) (x : ℕ) :
    ([a, b].flatMap fun u => [a, b].map fun _ => if u = ([a, b].getD 0 0) then x else x + 1) =
      [x, x, x + 1, x + 1] := by
  simp [hab.symm]

/-- The pairs of words of a cell, with its terminals moved by a map that is one-to-one on them. -/
private theorem flatMap_map_inj {ps : List ℕ} (f g : ℕ → ℕ) (F : ℕ → ℕ → ℕ) (x : ℕ)
    (hgf : ∀ a ∈ ps, g (f a) = a) :
    ((ps.map f).flatMap fun a => (ps.map f).map fun b => if a = b then x else F (g a) (g b)) =
      ps.flatMap fun a => ps.map fun b => if a = b then x else F a b := by
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro a ha
  rw [List.map_map]
  apply List.map_congr_left
  intro b hb
  have hiff : f a = f b ↔ a = b := by
    constructor
    · intro h; rw [← hgf a ha, ← hgf b hb, h]
    · intro h; rw [h]
  simp only [Function.comp_apply]
  by_cases h : a = b
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, hgf a ha, hgf b hb]

/-- The cells of `l107ChildRend`: the center and the kept cells, with terminals moved by `vInv`. -/
private theorem l107ChildRend_cells_ports {vList eList : List ℕ} {M_c : NodeMap} {outerF : ℕ}
    {c_ctr : Cell} {ordCells : List Cell} {R : Rendition}
    (hR : R = l107ChildRend vList eList M_c outerF c_ctr ordCells) (j : ℕ)
    (hj : j < ordCells.length) (h : j + 1 < R.cells.length) :
    R.cells[(⟨j + 1, h⟩ : Fin R.cells.length)].ports =
      ordCells[(⟨j, hj⟩ : Fin ordCells.length)].ports.map (l107ChildVInv vList) := by
  subst hR
  simp [l107ChildRend, Rendition.relabel]

private theorem l107ChildRend_center {vList eList : List ℕ} {M_c : NodeMap} {outerF : ℕ}
    {c_ctr : Cell} {ordCells : List Cell} {R : Rendition}
    (hR : R = l107ChildRend vList eList M_c outerF c_ctr ordCells) : R.center = 0 := by
  subst hR
  rfl

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

/-! ## 2. The words of the child cylinder -/

/-- **The words `letterChildCylDet` of the program are those of a child cylinder of nest** at
level `0`, when its inputs are the closed forms of the fields of `X`. The child `X` is any
`L107SphereChildData` of the form that `l107ChildOf` builds. -/
theorem letterChildCylDet_eq_of_data {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    (hmq : 0 + 3 * n = 3 * n) {Z₂ : Finset ℕ} {side : ℕ → Option (Fin κ.openings)}
    (o : Fin κ.openings)
    (X : (d.sph o).L107SphereChildData 0 (3 * n) (by wr_omega)
      (setList S.graph.n (d.ctrV 0 Z₂ side o)) (setList S.graph.m (d.ctrE 0 Z₂ side o)) (d.rev o)
      (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o))
      (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o))
      (l107ChildTracedMap (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o))
        (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o)) ((d.sph o).l107PeelMap 0 (by wr_omega))
        ((d.sph o).l107PeelOuterF 0 (by wr_omega)).1
        ⟨(d.sph o).l107PeelCtrPorts 0 (by wr_omega), setList S.graph.n (d.ctrV 0 Z₂ side o),
          setList S.graph.m (d.ctrE 0 Z₂ side o), ((d.sph o).l107PeelCenterF 0 (by wr_omega)).1⟩
        ((d.sph o).l107PeelOrdCells 0 (by wr_omega)) ((d.sph o).l107PeelIsInt 0 (by wr_omega))
        ((d.sph o).l107PeelOrdCells_face_lt 0 (by wr_omega))))
    {Ds : List Cycle} {coreE : List (List ℕ)} {vList eList Ω_c opening ctrV ctrE : List ℕ}
    {M_c : NodeMap} {outerF centerF : ℕ} {ordCells : List Cell} {ordFaceAs ordFaceBs : List ℕ}
    {ordChord : ℕ → ℕ → ℕ → ℕ} {isInt : Fin ordCells.length → Bool}
    {hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F} {P_c : List Path}
    (hvList : vList = l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o))
    (heList : eList = l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o))
    (hΩ : Ω_c = if d.rev o then (d.sph o).topList.reverse else (d.sph o).topList)
    (hopen : opening = (d.sph o).l107PeelCtrPorts 0 (Nat.zero_le _))
    (hctrV : ctrV = setList S.graph.n (d.ctrV 0 Z₂ side o))
    (hctrE : ctrE = setList S.graph.m (d.ctrE 0 Z₂ side o))
    (hM_c : M_c = (d.sph o).l107PeelMap 0 (Nat.zero_le _))
    (houter : outerF = ((d.sph o).l107PeelOuterF 0 (Nat.zero_le _)).1)
    (hcenter : centerF = ((d.sph o).l107PeelCenterF 0 (Nat.zero_le _)).1)
    (hord : ordCells = (d.sph o).l107PeelOrdCells 0 (Nat.zero_le _))
    (hisInt : ∀ j (hj : j.1 < ((d.sph o).l107PeelOrdCells 0 (Nat.zero_le _)).length),
      isInt j = (d.sph o).l107PeelIsInt 0 (Nat.zero_le _) ⟨j.1, hj⟩)
    (hfA : ∀ j (hj : j < ((d.sph o).l107PeelSurvKs 0).length),
      (d.sph o).l107PeelIsInt 0 (Nat.zero_le _)
        ⟨j, ((d.sph o).l107PeelOrdCells_length 0 (Nat.zero_le _)).symm ▸ hj⟩ = true →
      ordFaceAs.getD j 0 = ((d.sph o).l107PeelOtn 0 (Nat.zero_le _)
        ((d.sph o).refs ((d.sph o).l107PeelSurvKs 0)[j]).faceA).1)
    (hfB : ∀ j (hj : j < ((d.sph o).l107PeelSurvKs 0).length),
      (d.sph o).l107PeelIsInt 0 (Nat.zero_le _)
        ⟨j, ((d.sph o).l107PeelOrdCells_length 0 (Nat.zero_le _)).symm ▸ hj⟩ = true →
      ordFaceBs.getD j 0 = ((d.sph o).l107PeelOtn 0 (Nat.zero_le _)
        ((d.sph o).refs ((d.sph o).l107PeelSurvKs 0)[j]).faceB).1)
    (hchord : ∀ j (hj : j < ((d.sph o).l107PeelSurvKs 0).length),
      (d.sph o).l107PeelIsInt 0 (Nat.zero_le _)
        ⟨j, ((d.sph o).l107PeelOrdCells_length 0 (Nat.zero_le _)).symm ▸ hj⟩ = true →
      ∀ a ∈ (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports,
      ∀ b ∈ (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports, a ≠ b →
      ordChord j a b = ((d.sph o).l107PeelOtn 0 (Nat.zero_le _)
        (((d.sph o).refs ((d.sph o).l107PeelSurvKs 0)[j]).chord a b)).1)
    (hDs : ∀ i : Fin (3 * n), Ds.getD i.1 ⟨[], []⟩ = (d.sph o).D ⟨i.1, by wr_omega⟩)
    (hcoreE : ∀ i : Fin (3 * n), ∀ e < S.graph.m, (coreE.getD i.1 []).getD e 0 = 1 ↔
      ∃ k : Fin (d.sph o).cells.length, onChosenSide (d.sph o).M.toMap
        ((d.sph o).Γ ⟨i.1, by wr_omega⟩) (d.sph o).fOpen ((d.sph o).refs k).faceA ∧
        e ∈ (d.sph o).cells[k].edges)
    (hP_c : P_c = List.ofFn fun k : Fin (nG o) =>
      pullPath (l107ChildVInv vList) (l107ChildEInv eList) (d.seg hP (m := 0) (Nat.zero_le _) o k)) :
    letterChildCylDet S.graph Ds coreE vList eList Ω_c opening ctrV ctrE M_c outerF centerF
      ordCells ordFaceAs ordFaceBs ordChord isInt hord_f_lt (3 * n) P_c =
    encodeCylinder X.ch.T_c X.ch.hR_c X.ch.arcChoice_c X.ch.hN_c
      (d.childRay hP hmq X.ch) := by
  subst hvList heList hΩ hopen hctrV hctrE hM_c houter hcenter hord hP_c
  have hI : isInt = (d.sph o).l107PeelIsInt 0 (Nat.zero_le _) := funext fun j => hisInt j j.2
  subst hI
  have hm0 : 0 ≤ 3 * n := Nat.zero_le _
  have hlenO : ((d.sph o).l107PeelOrdCells 0 hm0).length = ((d.sph o).l107PeelSurvKs 0).length :=
    (d.sph o).l107PeelOrdCells_length 0 hm0
  have hRlen : X.ch.R_c.cells.length = ((d.sph o).l107PeelOrdCells 0 hm0).length + 1 := by
    rw [X.hRc_len, hlenO]; wr_omega
  -- the nodes of the kept cells are in the child, and `vList` reads them back
  have hback : ∀ j (hj : j < ((d.sph o).l107PeelSurvKs 0).length),
      ∀ a ∈ (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports,
        (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)).getD
          (l107ChildVInv (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)) a) 0 = a := by
    intro j hj a ha
    have hk := ((d.sph o).l107PeelSurvKs_mem 0 _).mp (List.getElem_mem hj)
    have hav : a ∈ (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].verts :=
      ((d.sph o).cell_nd _ (List.getElem_mem _)).2.1 a ha
    have hH : a ∈ X.ch.H_c.verts :=
      (X.ch.hH_verts a).mpr (Or.inr (Or.inr ⟨_, hk.1, hk.2, hav⟩))
    have h := (X.ch.hv_right a hH).1
    rw [X.hvEmb, X.hvInv] at h
    exact h
  -- the parts, one by one
  have hp0 : [3 * n, (List.ofFn fun k : Fin (nG o) =>
        pullPath (l107ChildVInv (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)))
          (l107ChildEInv (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o)))
          (d.seg hP (m := 0) hm0 o k)).length, 1 + ((d.sph o).l107PeelOrdCells 0 hm0).length] =
      [3 * n, nG o, X.ch.R_c.cells.length] := by
    rw [List.length_ofFn, hRlen, Nat.add_comm]
  have hsF : (((d.sph o).l107PeelCenterF 0 hm0).1 :: (List.finRange ((d.sph o).l107PeelOrdCells 0 hm0).length).map
      fun k => if (d.sph o).l107PeelIsInt 0 hm0 k then ordFaceAs.getD k.1 0
        else ((d.sph o).l107PeelMap 0 hm0).F + 4 *
          (l107ChildBdryKs ((d.sph o).l107PeelOrdCells 0 hm0).length ((d.sph o).l107PeelIsInt 0 hm0)).idxOf k) =
      List.ofFn fun i => (X.ch.T_c.shrunkFace (fun _ => false) i).1 := by
    refine cons_map_finRange_eq_ofFn _ _ _ hRlen.symm (fun h => X.hshrunk_zero false h)
      fun j hj h => ?_
    cases hb : (d.sph o).l107PeelIsInt 0 hm0 ⟨j, hj⟩
    · rw [ite_eq_right (by simp)]
      exact (X.hshrunk_bdry ⟨j, hj⟩ hb).1
    · rw [ite_eq_left rfl, hfA j (hlenO ▸ hj) hb]
      exact (X.hshrunk_int ⟨j, hj⟩ hb).1
  have hsT : (((d.sph o).l107PeelCenterF 0 hm0).1 :: (List.finRange ((d.sph o).l107PeelOrdCells 0 hm0).length).map
      fun k => if (d.sph o).l107PeelIsInt 0 hm0 k then ordFaceBs.getD k.1 0
        else ((d.sph o).l107PeelMap 0 hm0).F + 4 *
          (l107ChildBdryKs ((d.sph o).l107PeelOrdCells 0 hm0).length ((d.sph o).l107PeelIsInt 0 hm0)).idxOf k + 2) =
      List.ofFn fun i => (X.ch.T_c.shrunkFace (fun _ => true) i).1 := by
    refine cons_map_finRange_eq_ofFn _ _ _ hRlen.symm (fun h => X.hshrunk_zero true h)
      fun j hj h => ?_
    cases hb : (d.sph o).l107PeelIsInt 0 hm0 ⟨j, hj⟩
    · rw [ite_eq_right (by simp)]
      exact (X.hshrunk_bdry ⟨j, hj⟩ hb).2
    · rw [ite_eq_left rfl, hfB j (hlenO ▸ hj) hb]
      exact (X.hshrunk_int ⟨j, hj⟩ hb).2
  have harc : List.replicate (1 + ((d.sph o).l107PeelOrdCells 0 hm0).length) 0 =
      List.ofFn fun i => (X.ch.arcChoice_c i).toNat := by
    rw [X.harc]
    simp only [Bool.toNat_false, List.ofFn_const, hRlen, Nat.add_comm]
  have hCv : ((List.range (3 * n)).map fun i =>
        pullCycle (l107ChildVInv (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)))
          (l107ChildEInv (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o)))
          (Ds.getD i ⟨[], []⟩)) = List.ofFn X.ch.C_c := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, X.ch.hCc_eq, X.hvInv, X.heInv,
      hDs ⟨i, by simpa using h2⟩]
    congr 2
    exact Fin.ext (Nat.zero_add i).symm
  have hPv : (List.ofFn fun k : Fin (nG o) =>
        pullPath (l107ChildVInv (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)))
          (l107ChildEInv (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o)))
          (d.seg hP (m := 0) hm0 o k)) = List.ofFn (d.childRay hP hmq X.ch) := by
    congr 1
    funext k
    simp only [childRay, X.hvInv, X.heInv]
  have hmask : ((List.range (3 * n)).map fun i =>
        (l107ChildSetList S.graph.m (d.holeE 0 Z₂ side o)).map fun e =>
          if (coreE.getD i []).getD e 0 = 1 ∨
              (markListMask S.graph.m (setList S.graph.m (d.ctrE 0 Z₂ side o))).getD e 0 = 1
          then 1 else 0) =
      List.ofFn fun i => X.ch.T_c.innerMask X.ch.arcChoice_c
        (X.ch.T_c.fullTrace X.ch.hR_c (X.ch.hN_c.grounded i) (X.ch.hN_c.avoids_center i)) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < 3 * n := by simpa using h2
    rw [List.getElem_ofFn, X.hinnerMask ⟨i, hi⟩, List.getElem_map, List.getElem_range]
    unfold l107ChildInnerMask
    apply List.map_congr_left
    intro e he
    have hem : e < S.graph.m := by
      simp only [l107ChildSetList, List.mem_filter, List.mem_range] at he; exact he.1
    have hmark : (markListMask S.graph.m (setList S.graph.m (d.ctrE 0 Z₂ side o))).getD e 0 = 1 ↔
        e ∈ setList S.graph.m (d.ctrE 0 Z₂ side o) := by
      rw [← markListMask_getD_ne_zero _ _ hem]
      simp only [markListMask]
      rw [List.getD_eq_getElem _ _ (by simp [hem]), List.getElem_map, List.getElem_range]
      split_ifs <;> simp
    have hcore := hcoreE ⟨i, hi⟩ e hem
    have hΓ : (d.sph o).Γ ⟨0 + i, by wr_omega⟩ = (d.sph o).Γ ⟨i, by wr_omega⟩ := congrArg (d.sph o).Γ (Fin.ext (Nat.zero_add i))
    have hiff : ((coreE.getD i []).getD e 0 = 1 ∨
        (markListMask S.graph.m (setList S.graph.m (d.ctrE 0 Z₂ side o))).getD e 0 = 1) ↔
        (e ∈ setList S.graph.m (d.ctrE 0 Z₂ side o) ∨
          ∃ k ∈ (d.sph o).l107PeelSurvKs 0, (d.sph o).M.SameFaceSide ((d.sph o).Γ ⟨0 + i, by wr_omega⟩) ((d.sph o).refs k).faceA
            (d.sph o).fOpen ∧ e ∈ (d.sph o).cells[k].edges) := by
      rw [hmark, hcore, hΓ, or_comm]
      refine or_congr_right ⟨fun ⟨k, hk, hek⟩ => ⟨k, ((d.sph o).l107PeelSurvKs_mem 0 k).mpr
        ⟨(d.sph o).outM_zero _, (d.sph o).Γ_nested ⟨i, by wr_omega⟩ (BandSphere.top n)
          (by simp only [BandSphere.top, Fin.mk_lt_mk]; wr_omega) _ hk⟩, hk, hek⟩,
        fun ⟨k, _, hk, hek⟩ => ⟨k, hk, hek⟩⟩
    by_cases h : e ∈ setList S.graph.m (d.ctrE 0 Z₂ side o) ∨
        ∃ k ∈ (d.sph o).l107PeelSurvKs 0, (d.sph o).M.SameFaceSide ((d.sph o).Γ ⟨0 + i, by wr_omega⟩) ((d.sph o).refs k).faceA
          (d.sph o).fOpen ∧ e ∈ (d.sph o).cells[k].edges
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  have hchords : ([] :: (List.finRange ((d.sph o).l107PeelOrdCells 0 hm0).length).map fun k =>
        let portsC := ((d.sph o).l107PeelOrdCells 0 hm0)[k].ports.map
          (l107ChildVInv (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)))
        if (d.sph o).l107PeelIsInt 0 hm0 k then
          portsC.flatMap fun a => portsC.map fun b =>
            if a = b then ordFaceAs.getD k.1 0
            else ordChord k.1 ((l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)).getD a 0)
              ((l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)).getD b 0)
        else
          let p0 := portsC.getD 0 0
          let bi := (l107ChildBdryKs ((d.sph o).l107PeelOrdCells 0 hm0).length
            ((d.sph o).l107PeelIsInt 0 hm0)).idxOf k
          portsC.flatMap fun a => portsC.map fun _ =>
            if a = p0 then ((d.sph o).l107PeelMap 0 hm0).F + 4 * bi
            else ((d.sph o).l107PeelMap 0 hm0).F + 4 * bi + 1) =
      List.ofFn X.ch.T_c.chordWords := by
    refine cons_map_finRange_eq_ofFn _ _ _ hRlen.symm (fun h => X.hchord_zero h)
      fun j hj h => ?_
    have hjS : j < ((d.sph o).l107PeelSurvKs 0).length := hlenO ▸ hj
    have hcell : ((d.sph o).l107PeelOrdCells 0 hm0)[(⟨j, hj⟩ : Fin _)].ports =
        (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports := by
      rw [congrArg Cell.ports ((d.sph o).l107PeelOrdCells_get_eq 0 hm0 ⟨j, hj⟩)]
    simp only []
    rw [hcell]
    cases hb : (d.sph o).l107PeelIsInt 0 hm0 ⟨j, hj⟩
    · -- a boundary cell: two terminals
      rw [ite_eq_right (by simp), X.hchord_bdry ⟨j, hj⟩ hb]
      have hlen := chordWords_length X.ch.T_c ⟨j + 1, h⟩
        (by rw [l107ChildRend_center X.hR_eq]; exact Nat.succ_ne_zero j)
      rw [X.hchord_bdry ⟨j, hj⟩ hb, l107ChildRend_cells_ports X.hR_eq j hj h, hcell] at hlen
      simp only [l107ChildBdryChordWords, List.length_cons, List.length_nil, List.length_map]
        at hlen
      have h2 : (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports.length = 2 := by
        rcases Nat.lt_or_ge ((d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports.length) 3 with h3 | h3
        · interval_cases ((d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports.length) <;> wr_omega
        · wr_nlinarith
      obtain ⟨a, b, hab⟩ : ∃ a b, (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports = [a, b] := by
        match hps : (d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]].ports, h2 with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have hnd := ((d.sph o).cell_nd ((d.sph o).cells[((d.sph o).l107PeelSurvKs 0)[j]])
        (by simp)).1
      rw [hab] at hnd
      have hne : a ≠ b := by simpa using hnd
      have hga := hback j hjS a (by rw [hab]; simp)
      have hgb := hback j hjS b (by rw [hab]; simp)
      have hne' : l107ChildVInv (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)) a ≠
          l107ChildVInv (l107ChildSetList S.graph.n (d.holeV 0 Z₂ side o)) b := by
        intro h'; apply hne; rw [← hga, ← hgb, h']
      rw [hab, List.map_cons, List.map_cons, List.map_nil]
      exact (bdry_words_two hne' _).symm
    · -- an interior cell: the faces and chords of the sphere
      rw [ite_eq_left rfl, X.hchord_int ⟨j, hj⟩ hb]
      rw [flatMap_map_inj _ _ (fun a b => ordChord j a b) _ (hback j hjS)]
      unfold l107ChildIntChordWords
      apply List.flatMap_congr
      intro a ha
      apply List.map_congr_left
      intro b hb'
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab, hfA j hjS hb]
      · rw [ite_eq_right hab, ite_eq_right hab, hchord j hjS hb a ha b hb' hab]
  -- put the parts together
  unfold letterChildCylDet encodeCylinder cylParts
  simp only []
  have hS1 := congrArg (fun S : Society => S.graph.encode) X.hS_eq
  have hS2 := congrArg Society.sites X.hS_eq
  have hR1 := congrArg Rendition.encode X.hR_eq
  have hT1 := congrArg NodeMap.encode X.hT_map
  have hfl : [((d.sph o).l107PeelOuterF 0 hm0).1, ((d.sph o).l107PeelCenterF 0 hm0).1] =
      [X.ch.T_c.outerFlag.1, X.ch.T_c.centerFlag.1] := by
    rw [X.houter, X.hcenter]
  rw [hp0, hsF, hsT, harc, hCv, hPv, hmask, hchords, ← hS1, ← hS2, ← hR1, ← hT1, hfl,
    List.map_ofFn, List.map_ofFn, List.map_ofFn, List.map_ofFn]
  rfl

end BandSphereData

end

end MinorDecomp
