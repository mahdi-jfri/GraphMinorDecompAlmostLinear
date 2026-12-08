module

public import MinorDecomp.Nest.L107ChildAddLoopMath
public import MinorDecomp.Nest.L107ChildRefineMath
public import MinorDecomp.Nest.DiskSplitHyp
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic child society and traced-map builder (`L107ChildTracedMath`)

Deterministic counterpart of `ChildTraced.lean` for the children step of planar Lemma 10.7:
1. Compacts a child subgraph `(H_c, Ω_c)` using sorted vertex/edge lists `vList`/`eList` into a
   standalone society `l107ChildSociety` with `vInv := vList.idxOf` and `eInv := eList.idxOf`.
2. Relabels the host rendition `(M_c, outerF, c_ctr :: ordCells, 0)` by `(vInv, eInv)` and
   refines every boundary 2-terminal cell deterministically via `l107ChildRefineList`.
3. Builds `TracedMap S_c R_c` with exact closed-form formulas for `T_c.map`, `outerFlag`,
   `centerFlag`, `shrunkFace`, and `chord` (using `faceA` on diagonal `a = b` for interior
   cells so no unkept flags are ever read).
-/

namespace MinorDecomp

@[expose] public section

/-! ## 1. Deterministic society compaction -/

/-- Inverse vertex map: index of `v` in the sorted vertex list `vList`. -/
def l107ChildVInv (vList : List ℕ) (v : ℕ) : ℕ := vList.idxOf v

/-- Inverse edge map: index of `e` in the sorted edge list `eList`. -/
def l107ChildEInv (eList : List ℕ) (e : ℕ) : ℕ := eList.idxOf e

/-- Compacted child graph induced by vertex list `vList` and edge list `eList`. -/
def l107ChildGraph (G : Graph) (vList eList : List ℕ) : Graph where
  n := vList.length
  edges := eList.map fun e =>
    let p := G.edges.getD e (0, 0)
    (l107ChildVInv vList p.1, l107ChildVInv vList p.2)

/-- Compacted child society with society vertices `Ω_c` mapped through `l107ChildVInv vList`. -/
def l107ChildSociety (G : Graph) (vList eList Ω_c : List ℕ) : Society where
  graph := l107ChildGraph G vList eList
  sites := Ω_c.map (l107ChildVInv vList)

/-- Relabeled child rendition on `(vList, eList)`. -/
def l107ChildRend (vList eList : List ℕ) (M_c : NodeMap) (outerF : ℕ)
    (c_ctr : Cell) (ordCells : List Cell) : Rendition :=
  (Rendition.mk M_c outerF (c_ctr :: ordCells) 0).relabel
    (l107ChildVInv vList) (l107ChildEInv eList)

/-- Indices of boundary (non-interior) cells among `ordCells`, in order. -/
def l107ChildBdryKs (n : ℕ) (isInt : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter fun k => !isInt k

/-- Deterministic traced map obtained by refining the boundary 2-terminal cells of `l107ChildRend`.
-/
noncomputable def l107ChildTracedMap (vList eList : List ℕ) (M_c : NodeMap) (outerF : ℕ)
    (c_ctr : Cell) (ordCells : List Cell) (isInt : Fin ordCells.length → Bool)
    (hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F) : NodeMap :=
  let R_c := l107ChildRend vList eList M_c outerF c_ctr ordCells
  let bdryKs := l107ChildBdryKs ordCells.length isInt
  let bdryCells := bdryKs.map fun k =>
    R_c.cells[k.1 + 1]'(by simp [R_c, l107ChildRend, Rendition.relabel])
  let bdryFaces : Fin bdryCells.length → Fin R_c.map.F := fun p =>
    let k := bdryKs[p.1]'(by simpa [bdryCells] using p.2)
    ⟨ordCells[k].face, hord_f_lt k⟩
  l107ChildRefineList R_c.map bdryCells bdryFaces

end

public section

theorem l107ChildVInv_getD {vList : List ℕ} (hnd : vList.Nodup) {u : ℕ} (hu : u < vList.length) :
    l107ChildVInv vList (vList.getD u 0) = u := by
  unfold l107ChildVInv
  rw [List.getD_eq_getElem _ _ hu]
  have hlt : vList.idxOf (vList[u]'hu) < vList.length :=
    List.idxOf_lt_length_iff.mpr (List.getElem_mem hu)
  exact (List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)

theorem l107ChildGetD_vInv {vList : List ℕ} {v : ℕ} (hv : v ∈ vList) :
    vList.getD (l107ChildVInv vList v) 0 = v ∧ l107ChildVInv vList v < vList.length := by
  unfold l107ChildVInv
  have hlt : vList.idxOf v < vList.length := List.idxOf_lt_length_iff.mpr hv
  refine ⟨?_, hlt⟩
  rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

theorem l107ChildEInv_getD {eList : List ℕ} (hnd : eList.Nodup) {i : ℕ} (hi : i < eList.length) :
    l107ChildEInv eList (eList.getD i 0) = i :=
  l107ChildVInv_getD hnd hi

theorem l107ChildGetD_eInv {eList : List ℕ} {e : ℕ} (he : e ∈ eList) :
    eList.getD (l107ChildEInv eList e) 0 = e ∧ l107ChildEInv eList e < eList.length :=
  l107ChildGetD_vInv he

/-- Construct the `SocietyEmbed` for `l107ChildSociety G vList eList Ω_c`. -/
def l107ChildSocEmbed {G : Graph} {H_c : Subgraph} (hH_c : H_c.IsSubgraphOf G)
    {Ω_c : List ℕ} (hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts)
    {vList eList : List ℕ}
    (hv_nd : vList.Nodup) (hv_mem : ∀ v, v ∈ vList ↔ v ∈ H_c.verts)
    (he_nd : eList.Nodup) (he_mem : ∀ e, e ∈ eList ↔ e ∈ H_c.edges) :
    SocietyEmbed (l107ChildSociety G vList eList Ω_c) G H_c.verts H_c.edges Ω_c where
  vEmb u := vList.getD u 0
  eEmb i := eList.getD i 0
  hv_inj := fun u₁ hu₁ u₂ hu₂ heq => by
    change u₁ < vList.length at hu₁
    change u₂ < vList.length at hu₂
    have h1 := l107ChildVInv_getD hv_nd hu₁
    have h2 := l107ChildVInv_getD hv_nd hu₂
    dsimp only at heq
    rw [← h1, ← h2, heq]
  hv_img := fun v => by
    constructor
    · intro hv
      obtain ⟨hget, hlt⟩ := l107ChildGetD_vInv ((hv_mem v).mpr hv)
      exact ⟨l107ChildVInv vList v, hlt, hget⟩
    · rintro ⟨u, hu, rfl⟩
      change u < vList.length at hu
      rw [List.getD_eq_getElem _ _ hu]
      exact (hv_mem _).mp (List.getElem_mem hu)
  hv_lt := fun u hu => by
    change u < vList.length at hu
    rw [List.getD_eq_getElem _ _ hu]
    exact hH_c.1 _ ((hv_mem _).mp (List.getElem_mem hu))
  he_inj := fun i₁ hi₁ i₂ hi₂ heq => by
    have h1 : i₁ < eList.length := by simpa [l107ChildSociety, l107ChildGraph, Graph.m] using hi₁
    have h2 : i₂ < eList.length := by simpa [l107ChildSociety, l107ChildGraph, Graph.m] using hi₂
    have hr1 := l107ChildEInv_getD he_nd h1
    have hr2 := l107ChildEInv_getD he_nd h2
    dsimp only at heq
    rw [← hr1, ← hr2, heq]
  he_img := fun e => by
    constructor
    · intro he
      obtain ⟨hget, hlt⟩ := l107ChildGetD_eInv ((he_mem e).mpr he)
      exact ⟨l107ChildEInv eList e, by simpa [l107ChildSociety, l107ChildGraph, Graph.m] using hlt, hget⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' : i < eList.length := by simpa [l107ChildSociety, l107ChildGraph, Graph.m] using hi
      rw [List.getD_eq_getElem _ _ hi']
      exact (he_mem _).mp (List.getElem_mem hi')
  he_lt := fun i hi => by
    have hi' : i < eList.length := by simpa [l107ChildSociety, l107ChildGraph, Graph.m] using hi
    rw [List.getD_eq_getElem _ _ hi']
    exact (hH_c.2 _ ((he_mem _).mp (List.getElem_mem hi'))).1
  he_ends := fun i hi => by
    have hi' : i < eList.length := by simpa [l107ChildSociety, l107ChildGraph, Graph.m] using hi
    have he_in : eList[i]'hi' ∈ H_c.edges := (he_mem _).mp (List.getElem_mem hi')
    obtain ⟨he_lt, hend1, hend2⟩ := hH_c.2 _ he_in
    have hget_e : eList.getD i 0 = eList[i]'hi' := List.getD_eq_getElem _ _ hi'
    have hGget : G.edges.getD (eList[i]'hi') (0, 0) = G.edge ⟨eList[i]'hi', he_lt⟩ := by
      unfold Graph.edge; exact List.getD_eq_getElem _ _ he_lt
    have hSedge : (l107ChildSociety G vList eList Ω_c).graph.edge ⟨i, hi⟩ =
        (l107ChildVInv vList (G.edge ⟨eList[i]'hi', he_lt⟩).1,
         l107ChildVInv vList (G.edge ⟨eList[i]'hi', he_lt⟩).2) := by
      have hmap : (l107ChildGraph G vList eList).edges[i]'hi =
          (let p := G.edges.getD (eList[i]'hi') (0, 0)
           (l107ChildVInv vList p.1, l107ChildVInv vList p.2)) :=
        List.getElem_map (f := fun e =>
          let p := G.edges.getD e (0, 0)
          (l107ChildVInv vList p.1, l107ChildVInv vList p.2))
      exact hmap.trans (by dsimp only; rw [hGget])
    rw [hSedge]
    have h1 := (l107ChildGetD_vInv ((hv_mem _).mpr hend1)).1
    have h2 := (l107ChildGetD_vInv ((hv_mem _).mpr hend2)).1
    rw [h1, h2]
    have hfin : (⟨eList.getD i 0, by rw [hget_e]; exact he_lt⟩ : Fin G.m) = ⟨eList[i]'hi', he_lt⟩ :=
      Fin.ext hget_e
    rw [hfin]
  hsites := by
    change (Ω_c.map (l107ChildVInv vList)).map (fun u => vList.getD u 0) = Ω_c
    rw [List.map_map]
    conv_rhs => rw [← List.map_id Ω_c]
    apply List.map_congr_left
    intro v hv
    exact (l107ChildGetD_vInv ((hv_mem v).mpr (hΩ_sub v hv))).1

theorem l107ChildSociety_isValid {G : Graph} {H_c : Subgraph} (hH_c : H_c.IsSubgraphOf G)
    {Ω_c : List ℕ} (hΩ_nd : Ω_c.Nodup) (hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts)
    {vList eList : List ℕ}
    (hv_mem : ∀ v, v ∈ vList ↔ v ∈ H_c.verts)
    (he_mem : ∀ e, e ∈ eList ↔ e ∈ H_c.edges) :
    (l107ChildSociety G vList eList Ω_c).IsValid := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [l107ChildSociety, l107ChildGraph, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    have heH : e ∈ H_c.edges := (he_mem e).mp he
    obtain ⟨he_lt, hend1, hend2⟩ := hH_c.2 e heH
    have hGget : G.edges.getD e (0, 0) = G.edge ⟨e, he_lt⟩ := List.getD_eq_getElem _ _ he_lt
    rw [hGget]
    exact ⟨(l107ChildGetD_vInv ((hv_mem _).mpr hend1)).2,
           (l107ChildGetD_vInv ((hv_mem _).mpr hend2)).2⟩
  · refine List.Nodup.map_on ?_ hΩ_nd
    intro a ha b hb hab
    have ha' := (l107ChildGetD_vInv ((hv_mem a).mpr (hΩ_sub a ha))).1
    have hb' := (l107ChildGetD_vInv ((hv_mem b).mpr (hΩ_sub b hb))).1
    rw [← ha', ← hb', hab]
  · intro u hu
    simp only [l107ChildSociety, List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact (l107ChildGetD_vInv ((hv_mem v).mpr (hΩ_sub v hv))).2

end

/-! ## 2. Safe interior cell refinement lifting -/

private theorem l107LiftRelabel_cellRefinement {M_c M_tr : NodeMap} {c : Cell}
    (cr : CellRefinement M_c c) (vInv eInv : ℕ → ℕ)
    (hV_inj : Set.InjOn vInv {v | v ∈ c.ports})
    (hF : M_c.F ≤ M_tr.F)
    (hlab : ∀ z : Fin M_c.F, M_tr.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ = (M_c.lab z).map vInv)
    (ht0 : ∀ z : Fin M_c.F, M_tr.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M_c.t0 z).1, Nat.lt_of_lt_of_le (M_c.t0 z).2 hF⟩)
    (ht2 : ∀ z : Fin M_c.F, M_tr.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩ =
      ⟨(M_c.t2 z).1, Nat.lt_of_lt_of_le (M_c.t2 z).2 hF⟩)
    (hse : ∀ a b : Fin M_c.F,
      M_tr.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF⟩ ↔
        M_c.SameEdge a b)
    (hsfA : ∀ w : Fin M_c.F,
      M_tr.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩
        ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ↔ M_c.SameFace cr.faceA w)
    (hsfA_mem : ∀ z : Fin M_tr.F,
      M_tr.SameFace ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ z →
        ∃ w : Fin M_c.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ∧ M_c.SameFace cr.faceA w)
    (hsfB : ∀ w : Fin M_c.F,
      M_tr.SameFace ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩
        ⟨w.1, Nat.lt_of_lt_of_le w.2 hF⟩ ↔ M_c.SameFace cr.faceB w)
    (vEmb : ℕ → ℕ) (hright : ∀ v ∈ c.ports, vEmb (vInv v) = v) :
    let c' : Cell := ⟨c.ports.map vInv, c.verts.map vInv, c.edges.map eInv, c.face⟩
    ∃ cr' : CellRefinement M_tr c',
      cr'.faceA = ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩ ∧
      cr'.faceB = ⟨cr.faceB.1, Nat.lt_of_lt_of_le cr.faceB.2 hF⟩ ∧
      (∀ a b, cr'.chord a b =
        if a = b then ⟨cr.faceA.1, Nat.lt_of_lt_of_le cr.faceA.2 hF⟩
        else ⟨(cr.chord (vEmb a) (vEmb b)).1, Nat.lt_of_lt_of_le (cr.chord (vEmb a) (vEmb b)).2 hF⟩) := by
  intro c'
  let liftF (z : Fin M_c.F) : Fin M_tr.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF⟩
  have hport_emb : ∀ u ∈ c'.ports, vEmb u ∈ c.ports ∧ vInv (vEmb u) = u := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [hright v hv]; exact ⟨hv, rfl⟩
  have hlen : c'.ports.length = c.ports.length := List.length_map _
  let cr' : CellRefinement M_tr c' := {
    faceA := liftF cr.faceA
    faceB := liftF cr.faceB
    chord := fun a b => if a = b then liftF cr.faceA else liftF (cr.chord (vEmb a) (vEmb b))
    faceB_eq_of_ne_two := fun h => congrArg liftF (cr.faceB_eq_of_ne_two (hlen ▸ h))
    faceA_ne_faceB_of_two := fun h hsf =>
      cr.faceA_ne_faceB_of_two (hlen ▸ h) ((hsfA cr.faceB).mp hsf)
    port_in_faceA := fun u hu => by
      obtain ⟨hv, hvu⟩ := hport_emb u hu
      obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceA (vEmb u) hv
      exact ⟨liftF z, ((hsfA z).mpr hzf.symm).symm, by rw [hlab z, hlz, Option.map_some, hvu]⟩
    port_in_faceB := fun u hu => by
      obtain ⟨hv, hvu⟩ := hport_emb u hu
      obtain ⟨z, hzf, hlz⟩ := cr.port_in_faceB (vEmb u) hv
      exact ⟨liftF z, ((hsfB z).mpr hzf.symm).symm, by rw [hlab z, hlz, Option.map_some, hvu]⟩
    chord_lab := fun a ha b hb hab => by
      simp only [hab, ↓reduceIte]
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      obtain ⟨h1, h2⟩ := cr.chord_lab _ ha_p _ hb_p hne
      exact ⟨by rw [hlab, h1, Option.map_some, ha_inv],
        by rw [ht0, hlab, h2, Option.map_some, hb_inv]⟩
    chord_t0 := fun a ha b hb hab => by
      simp only [hab, Ne.symm hab, ↓reduceIte]
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      rw [ht0]; exact congrArg liftF (cr.chord_t0 _ ha_p _ hb_p hne)
    chord_sameFace_faceA := fun a ha b hb hab => by
      simp only [hab, ↓reduceIte]
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      exact ((hsfA _).mpr (cr.chord_sameFace_faceA _ ha_p _ hb_p hne).symm).symm
    chord_t2_faceB_of_two := fun h2 a ha b hb hab => by
      simp only [hab, ↓reduceIte]
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      rw [ht2]
      exact ((hsfB _).mpr (cr.chord_t2_faceB_of_two (hlen ▸ h2) _ ha_p _ hb_p hne).symm).symm
    chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' hab' => by
      simp only [hab, hab', ↓reduceIte]
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      obtain ⟨ha'_p, ha'_inv⟩ := hport_emb a' ha'
      obtain ⟨hb'_p, hb'_inv⟩ := hport_emb b' hb'
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      have hne' : vEmb a' ≠ vEmb b' := fun h => hab' (by rw [← ha'_inv, ← hb'_inv, h])
      rw [hse, cr.chord_sameEdge_iff _ ha_p _ hb_p hne _ ha'_p _ hb'_p hne']
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨by rw [← ha_inv, ← ha'_inv, h1], by rw [← hb_inv, ← hb'_inv, h2]⟩
        · right; exact ⟨by rw [← ha_inv, ← hb'_inv, h1], by rw [← hb_inv, ← ha'_inv, h2]⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    tri_boundary := fun h3 z hz => by
      obtain ⟨w, rfl, hw⟩ := hsfA_mem z hz.symm
      obtain ⟨a0, ha0, b0, hb0, hab0, hse0⟩ := cr.tri_boundary (hlen ▸ h3) w hw.symm
      have hne_i : vInv a0 ≠ vInv b0 := fun h => hab0 (hV_inj ha0 hb0 h)
      refine ⟨vInv a0, List.mem_map_of_mem ha0, vInv b0, List.mem_map_of_mem hb0, hne_i, ?_⟩
      change M_tr.SameEdge (liftF w)
        (if vInv a0 = vInv b0 then liftF cr.faceA else liftF (cr.chord (vEmb (vInv a0)) (vEmb (vInv b0))))
      rw [ite_eq_right hne_i, hright a0 ha0, hright b0 hb0, hse]
      exact hse0
    tri_t2_ne := fun h3 a ha b hb hab hsf => by
      simp only [hab, ↓reduceIte] at hsf
      obtain ⟨ha_p, ha_inv⟩ := hport_emb a ha
      obtain ⟨hb_p, hb_inv⟩ := hport_emb b hb
      have hne : vEmb a ≠ vEmb b := fun h => hab (by rw [← ha_inv, ← hb_inv, h])
      rw [ht2] at hsf
      exact cr.tri_t2_ne (hlen ▸ h3) _ ha_p _ hb_p hne ((hsfA _).mp hsf.symm).symm }
  exact ⟨cr', rfl, rfl, fun _ _ => rfl⟩

private theorem l107CellRefinement_cast_eq {M : NodeMap} {c₁ c₂ : Cell} (h : c₁ = c₂)
    (r : CellRefinement M c₁) :
    (h ▸ r).faceA = r.faceA ∧ (h ▸ r).faceB = r.faceB ∧
    ∀ a b, (h ▸ r).chord a b = r.chord a b := by
  subst h; exact ⟨rfl, rfl, fun _ _ => rfl⟩

/-! ## 3. Opaque intermediate boundary-refinement bundle (prevents `whnf` blowup) -/

private structure L107ChildBdryRef {G : Graph} (H_c : Subgraph) (Ω_c : List ℕ)
    (vList eList : List ℕ) (M_c : NodeMap) (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell) (isInt : Fin ordCells.length → Bool)
    (M_tr_out : NodeMap) where
  S_c : Society
  hS_eq : S_c = l107ChildSociety G vList eList Ω_c
  emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c
  hemb_v : emb.vEmb = fun u => vList.getD u 0
  hemb_e : emb.eEmb = fun i => eList.getD i 0
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  hvInv_eq : vInv = l107ChildVInv vList
  heInv_eq : eInv = l107ChildEInv eList
  R_c : Rendition
  hR_eq : R_c = l107ChildRend vList eList M_c outerF.1 c_ctr ordCells
  hR_c : R_c.IsRendition S_c
  hCyl_c : R_c.IsCylindrical
  hS_c : S_c.IsValid
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hRc_center : R_c.center = 0
  hRc_outer : R_c.outer = outerF.1
  hRc_mapF : R_c.map.F = M_c.F
  hRc_map_lab : ∀ z : Fin M_c.F, R_c.map.lab ⟨z.1, hRc_mapF.symm ▸ z.2⟩ = (M_c.lab z).map vInv
  htoR_sf : ∀ u v : Fin M_c.F,
    R_c.map.SameFace ⟨u.1, hRc_mapF.symm ▸ u.2⟩ ⟨v.1, hRc_mapF.symm ▸ v.2⟩ ↔ M_c.SameFace u v
  htoR_se : ∀ u v : Fin M_c.F,
    R_c.map.SameEdge ⟨u.1, hRc_mapF.symm ▸ u.2⟩ ⟨v.1, hRc_mapF.symm ▸ v.2⟩ ↔ M_c.SameEdge u v
  htoR_t0 : ∀ z : Fin M_c.F, (R_c.map.t0 ⟨z.1, hRc_mapF.symm ▸ z.2⟩).1 = (M_c.t0 z).1
  htoR_t2 : ∀ z : Fin M_c.F, (R_c.map.t2 ⟨z.1, hRc_mapF.symm ▸ z.2⟩).1 = (M_c.t2 z).1
  htoR_sfs : ∀ (Γ : List (Fin M_c.F)) (u v : Fin M_c.F),
    R_c.map.SameFaceSide (Γ.map fun z => ⟨z.1, hRc_mapF.symm ▸ z.2⟩)
      ⟨u.1, hRc_mapF.symm ▸ u.2⟩ ⟨v.1, hRc_mapF.symm ▸ v.2⟩ ↔ M_c.SameFaceSide Γ u v
  hRc_len : R_c.cells.length = 1 + ordCells.length
  hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
    R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩
  hRc_cell_succ : ∀ k : Fin ordCells.length,
    R_c.cells[k.1 + 1]'(by wr_omega) =
      ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩
  hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v
  hnode_Rc : ∀ u, R_c.map.IsNode u → ∃ (w : Fin M_c.F) (v : ℕ), M_c.lab w = some v ∧ vInv v = u
  bdryKs : List (Fin ordCells.length)
  hbdryKs_eq : bdryKs = l107ChildBdryKs ordCells.length isInt
  hbdryKs_mem : ∀ k : Fin ordCells.length, k ∈ bdryKs ↔ isInt k = false
  bdryCells : List Cell
  hbdry_len : bdryCells.length = bdryKs.length
  hbdry_get : ∀ p : Fin bdryCells.length,
    bdryCells[p] = R_c.cells[(bdryKs[p.1]'(hbdry_len ▸ p.2)).1 + 1]'(by wr_omega)
  bdryFaces : Fin bdryCells.length → Fin R_c.map.F
  hbdry_face : ∀ p : Fin bdryCells.length,
    (bdryFaces p).1 = ordCells[bdryKs[p.1]'(hbdry_len ▸ p.2)].face
  M_tr : NodeMap
  hMtr_eq : M_tr = M_tr_out
  hF_tr : R_c.map.F ≤ M_tr.F
  bdryRefs : ∀ i : Fin bdryCells.length, CellRefinement M_tr bdryCells[i]
  hbdry_exact : ∀ i : Fin bdryCells.length,
    (bdryRefs i).faceA.1 = M_c.F + 4 * i.1 ∧
    (bdryRefs i).faceB.1 = M_c.F + 4 * i.1 + 2 ∧
    ∀ a b, ((bdryRefs i).chord a b).1 =
      if a = bdryCells[i].ports.getD 0 0 then M_c.F + 4 * i.1 else M_c.F + 4 * i.1 + 1
  hMtr_val : M_tr.IsValid
  hMtr_chi : M_tr.eulerChar = 2
  hMtr_lab : ∀ z : Fin R_c.map.F, M_tr.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ = R_c.map.lab z
  hMtr_node : ∀ v, M_tr.IsNode v ↔ R_c.map.IsNode v
  hMtr_t0 : ∀ z : Fin R_c.map.F, M_tr.t0 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ =
    ⟨(R_c.map.t0 z).1, Nat.lt_of_lt_of_le (R_c.map.t0 z).2 hF_tr⟩
  hMtr_t2 : ∀ z : Fin R_c.map.F, M_tr.t2 ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ =
    ⟨(R_c.map.t2 z).1, Nat.lt_of_lt_of_le (R_c.map.t2 z).2 hF_tr⟩
  hMtr_se : ∀ a b : Fin R_c.map.F,
    M_tr.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔ R_c.map.SameEdge a b
  hMtr_unt : ∀ u : Fin R_c.map.F, (∀ i : Fin bdryCells.length, ¬ R_c.map.SameFace (bdryFaces i) u) →
    (∀ v : Fin R_c.map.F,
      M_tr.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ ⟨v.1, Nat.lt_of_lt_of_le v.2 hF_tr⟩ ↔ R_c.map.SameFace u v) ∧
    (∀ z : Fin M_tr.F, M_tr.SameFace ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ z →
      ∃ w : Fin R_c.map.F, z = ⟨w.1, Nat.lt_of_lt_of_le w.2 hF_tr⟩ ∧ R_c.map.SameFace u w) ∧
    (∀ ω : List ℕ, R_c.map.AppearsAround u ω → M_tr.AppearsAround ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ ω)
  hMtr_ne_unt : ∀ (i : Fin bdryCells.length) (u : Fin R_c.map.F),
    (∀ j : Fin bdryCells.length, ¬ R_c.map.SameFace (bdryFaces j) u) →
    ¬ M_tr.SameFace (bdryRefs i).faceA ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩ ∧
    ¬ M_tr.SameFace (bdryRefs i).faceB ⟨u.1, Nat.lt_of_lt_of_le u.2 hF_tr⟩
  hMtr_ne_tl : ∀ i j : Fin bdryCells.length, i ≠ j →
    ¬ M_tr.SameFace (bdryRefs i).faceA (bdryRefs j).faceA ∧
    ¬ M_tr.SameFace (bdryRefs i).faceA (bdryRefs j).faceB ∧
    ¬ M_tr.SameFace (bdryRefs i).faceB (bdryRefs j).faceA ∧
    ¬ M_tr.SameFace (bdryRefs i).faceB (bdryRefs j).faceB
  hMtr_ch_old : ∀ (i : Fin bdryCells.length),
    ∀ a ∈ bdryCells[i].ports, ∀ b ∈ bdryCells[i].ports, a ≠ b →
    ∀ z : Fin R_c.map.F, ¬ M_tr.SameEdge ((bdryRefs i).chord a b) ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩
  hMtr_ch_tl : ∀ (i j : Fin bdryCells.length), i ≠ j →
    ∀ a ∈ bdryCells[i].ports, ∀ b ∈ bdryCells[i].ports, a ≠ b →
    ∀ a' ∈ bdryCells[j].ports, ∀ b' ∈ bdryCells[j].ports, a' ≠ b' →
      ¬ M_tr.SameEdge ((bdryRefs i).chord a b) ((bdryRefs j).chord a' b')
  hMtr_sfs : ∀ (Γ : List (Fin R_c.map.F)) (a b : Fin R_c.map.F),
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔ R_c.map.SameFaceSide Γ a b
  hMtr_face_sfs : ∀ (i : Fin bdryCells.length) (Γ : List (Fin R_c.map.F)),
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      (bdryRefs i).faceA ⟨(bdryFaces i).1, Nat.lt_of_lt_of_le (bdryFaces i).2 hF_tr⟩ ∧
    M_tr.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      (bdryRefs i).faceB ⟨(bdryFaces i).1, Nat.lt_of_lt_of_le (bdryFaces i).2 hF_tr⟩

private theorem buildL107ChildBdryRef {G : Graph} {H_c : Subgraph} (hH_c : H_c.IsSubgraphOf G)
    {Ω_c : List ℕ} (hΩ_nd : Ω_c.Nodup) (hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts)
    {vList eList : List ℕ}
    (hv_nd : vList.Nodup) (hv_mem : ∀ v, v ∈ vList ↔ v ∈ H_c.verts)
    (he_nd : eList.Nodup) (he_mem : ∀ e, e ∈ eList ↔ e ∈ H_c.edges)
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3)
    (isInt : Fin ordCells.length → Bool)
    (hbdry_two : ∀ k : Fin ordCells.length, isInt k = false → ordCells[k].ports.length = 2)
    (hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F) :
    Nonempty (L107ChildBdryRef (G := G) H_c Ω_c vList eList M_c outerF centerF c_ctr ordCells isInt
      (l107ChildTracedMap vList eList M_c outerF.1 c_ctr ordCells isInt hord_f_lt)) := by
  classical
  let S_c := l107ChildSociety G vList eList Ω_c
  let emb := l107ChildSocEmbed hH_c hΩ_sub hv_nd hv_mem he_nd he_mem
  let vInv := l107ChildVInv vList
  let eInv := l107ChildEInv eList
  have hS_c : S_c.IsValid := l107ChildSociety_isValid hH_c hΩ_nd hΩ_sub hv_mem he_mem
  have hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u := fun u hu => l107ChildVInv_getD hv_nd hu
  have hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n :=
    fun v hv => l107ChildGetD_vInv ((hv_mem v).mpr hv)
  have he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i := fun i hi =>
    l107ChildEInv_getD he_nd (by simpa [S_c, l107ChildSociety, l107ChildGraph, Graph.m] using hi)
  have he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m := fun e he => by
    obtain ⟨h1, h2⟩ := l107ChildGetD_eInv ((he_mem e).mpr he)
    exact ⟨h1, by simpa [S_c, l107ChildSociety, l107ChildGraph, Graph.m] using h2⟩
  let R_host : Rendition := ⟨M_c, outerF.1, c_ctr :: ordCells, 0⟩
  let R_c : Rendition := l107ChildRend vList eList M_c outerF.1 c_ctr ordCells
  have hR_c : R_c.IsRendition S_c :=
    Rendition.relabel_pullback_isRendition emb hS_c hv_left hv_right he_right hR_host
  have hRc_len : R_c.cells.length = 1 + ordCells.length := by
    simp [R_c, l107ChildRend, Rendition.relabel]; wr_omega
  have hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
      R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩ :=
    fun _ => rfl
  have hRc_cell_succ : ∀ k : Fin ordCells.length,
      R_c.cells[k.1 + 1]'(by wr_omega) =
        ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩ :=
    fun k => by simp [R_c, l107ChildRend, Rendition.relabel, vInv, eInv]
  have hRc_ctr : R_c.center = 0 := rfl
  have hCyl_c : R_c.IsCylindrical := by
    refine ⟨by wr_omega, fun j hj => ?_⟩
    have hj0 : j.1 ≠ 0 := by rw [← hRc_ctr]; exact hj
    let k : Fin ordCells.length := ⟨j.1 - 1, by wr_omega⟩
    have hjk : j.1 = k.1 + 1 := by dsimp only [k]; wr_omega
    have hget : R_c.cells[j] = R_c.cells[k.1 + 1]'(by wr_omega) := by simp only [Fin.getElem_fin, hjk]
    rw [hget, hRc_cell_succ k]; simp only [List.length_map]
    exact hord_le3 ordCells[k] (List.getElem_mem k.2)
  let bdryKs : List (Fin ordCells.length) := l107ChildBdryKs ordCells.length isInt
  have hbdryKs_nd : bdryKs.Nodup := (List.nodup_finRange _).filter _
  let bdryCells : List Cell := bdryKs.map fun k => R_c.cells[k.1 + 1]'(by wr_omega)
  have hbdry_len : bdryCells.length = bdryKs.length := List.length_map _
  let bdryFaces : Fin bdryCells.length → Fin R_c.map.F := fun p =>
    let k := bdryKs[p.1]'(hbdry_len ▸ p.2)
    ⟨ordCells[k].face, hord_f_lt k⟩
  have hbdry_cs : ∀ p : Fin bdryCells.length,
      bdryCells[p].ports.length = 2 ∧ bdryCells[p].ports.Nodup ∧ R_c.map.AppearsAround (bdryFaces p) bdryCells[p].ports := by
    intro p
    have hp : p.1 < bdryKs.length := hbdry_len ▸ p.2
    let k := bdryKs[p.1]'hp
    have hk_false : isInt k = false := by
      have hm := List.getElem_mem hp
      simp only [bdryKs, l107ChildBdryKs, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hm
      exact hm
    have hget_c : bdryCells[p] = R_c.cells[k.1 + 1]'(by wr_omega) := List.getElem_map _
    have hcp := hR_c.cell_props (List.getElem_mem (show k.1 + 1 < R_c.cells.length by wr_omega))
    rw [hget_c]
    refine ⟨?_, hcp.1, ?_⟩
    · rw [hRc_cell_succ k]; simp only [List.length_map]; exact hbdry_two k hk_false
    · have hf_eq : bdryFaces p = ⟨(R_c.cells[k.1 + 1]'(by wr_omega)).face, hcp.2.2.2.1⟩ := by
        apply Fin.ext; dsimp only [bdryFaces]; rw [hRc_cell_succ k]
      rw [hf_eq]; exact hcp.2.2.2.2
  have hbdry_disj : ∀ p₁ p₂ : Fin bdryCells.length, p₁ ≠ p₂ → ¬ R_c.map.SameFace (bdryFaces p₁) (bdryFaces p₂) := by
    intro p₁ p₂ hne
    have hp1 : p₁.1 < bdryKs.length := hbdry_len ▸ p₁.2
    have hp2 : p₂.1 < bdryKs.length := hbdry_len ▸ p₂.2
    have hkne : bdryKs[p₁.1]'hp1 ≠ bdryKs[p₂.1]'hp2 := fun h =>
      hne (Fin.ext ((List.Nodup.getElem_inj_iff hbdryKs_nd).mp h))
    have hne_rc : (⟨(bdryKs[p₁.1]'hp1).1 + 1, by simp only [List.length_cons]; exact Nat.succ_lt_succ (bdryKs[p₁.1]'hp1).2⟩ : Fin (c_ctr :: ordCells).length) ≠
        ⟨(bdryKs[p₂.1]'hp2).1 + 1, by simp only [List.length_cons]; exact Nat.succ_lt_succ (bdryKs[p₂.1]'hp2).2⟩ := fun h =>
      hkne (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))
    exact hR_host.2.2.2.2.2.2.1 _ _ hne_rc (hord_f_lt _) (hord_f_lt _)
  obtain ⟨bdryRefs, hbdry_exact, hMtr_val, hMtr_chi, hMtr_lab, hMtr_node, hMtr_t0, hMtr_t2,
      hMtr_se, hMtr_unt, hMtr_ne_unt, hMtr_ne_tl, hMtr_ch_old, hMtr_ch_tl, hMtr_sfs, hMtr_face_sfs⟩ :=
    l107ChildRefineList_spec bdryCells hR_c.1 hR_c.2.1 bdryFaces hbdry_cs hbdry_disj
  have hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v := by
    intro v hv; constructor
    · rintro ⟨z, hz⟩
      simp only [R_c, l107ChildRend, Rendition.relabel, Option.map_eq_some_iff] at hz
      obtain ⟨w, hlw, hvw⟩ := hz
      have hwV : w ∈ H_c.verts := hR_host.2.2.1 w ⟨z, hlw⟩
      have hweq : w = v := by rw [← (hv_right w hwV).1, ← (hv_right v hv).1]; exact congrArg emb.vEmb hvw
      exact ⟨z, hweq ▸ hlw⟩
    · rintro ⟨z, hlv⟩; exact ⟨z, by simp [R_c, l107ChildRend, Rendition.relabel, hlv, vInv]⟩
  have hnode_Rc : ∀ u, R_c.map.IsNode u → ∃ (w : Fin M_c.F) (v : ℕ), M_c.lab w = some v ∧ vInv v = u := by
    intro u ⟨z, hz⟩
    simp only [R_c, l107ChildRend, Rendition.relabel, Option.map_eq_some_iff] at hz
    obtain ⟨v, hlv, hvu⟩ := hz; exact ⟨z, v, hlv, hvu⟩
  exact ⟨⟨S_c, rfl, emb, rfl, rfl, vInv, eInv, rfl, rfl, R_c, rfl, hR_c, hCyl_c, hS_c,
    hv_left, hv_right, he_left, he_right, rfl, rfl, rfl, fun _ => rfl,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun Γ u v => (congrArg (fun l => M_c.SameFaceSide l u v)
      (List.ext_getElem (List.length_map _) fun i _ _ => (List.getElem_map _).trans (Fin.ext rfl))).to_iff,
    hRc_len, hRc_cell_zero, hRc_cell_succ, hnode_pull, hnode_Rc,
    bdryKs, rfl, fun k => by simp [bdryKs, l107ChildBdryKs], bdryCells, hbdry_len, fun p => List.getElem_map _,
    bdryFaces, fun _ => rfl,
    l107ChildRefineList R_c.map bdryCells bdryFaces, rfl,
    by rw [l107ChildRefineList_F]; exact Nat.le_add_right _ _,
    bdryRefs, hbdry_exact, hMtr_val, hMtr_chi, hMtr_lab, hMtr_node, hMtr_t0, hMtr_t2,
    hMtr_se, hMtr_unt, hMtr_ne_unt, hMtr_ne_tl, hMtr_ch_old, hMtr_ch_tl, hMtr_sfs, hMtr_face_sfs⟩⟩

/-! ## 4. Public deterministic traced-map bundle and constructor -/

public section

/-- Deterministic traced-map bundle with opaque `S_c`, `R_c` fields (matching `l107ChildSociety`
and `l107ChildRend` via `hS_eq`/`hR_eq`) and exact closed-form formulas for `T_c.map`, `outerFlag`,
`centerFlag`, `shrunkFace`, and `chord`. -/
structure L107ChildTracedData {G : Graph} (H_c : Subgraph) (Ω_c : List ℕ)
    (vList eList : List ℕ)
    (M_c : NodeMap) (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (isInt : Fin ordCells.length → Bool)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    (M_tr : NodeMap) where
  S_c : Society
  hS_eq : S_c = l107ChildSociety G vList eList Ω_c
  emb : SocietyEmbed S_c G H_c.verts H_c.edges Ω_c
  hemb_v : emb.vEmb = fun u => vList.getD u 0
  hemb_e : emb.eEmb = fun i => eList.getD i 0
  vInv : ℕ → ℕ
  eInv : ℕ → ℕ
  hvInv_eq : vInv = l107ChildVInv vList
  heInv_eq : eInv = l107ChildEInv eList
  R_c : Rendition
  hR_eq : R_c = l107ChildRend vList eList M_c outerF.1 c_ctr ordCells
  hS_c : S_c.IsValid
  hR_c : R_c.IsRendition S_c
  hCyl_c : R_c.IsCylindrical
  T_c : TracedMap S_c R_c
  hT_map : T_c.map = M_tr
  hF_tr : M_c.F ≤ T_c.map.F
  hv_left : ∀ u < S_c.graph.n, vInv (emb.vEmb u) = u
  hv_right : ∀ v ∈ H_c.verts, emb.vEmb (vInv v) = v ∧ vInv v < S_c.graph.n
  he_left : ∀ i < S_c.graph.m, eInv (emb.eEmb i) = i
  he_right : ∀ e ∈ H_c.edges, emb.eEmb (eInv e) = e ∧ eInv e < S_c.graph.m
  hRc_center : R_c.center = 0
  hRc_len : R_c.cells.length = 1 + ordCells.length
  hRc_cell_zero : ∀ h0 : 0 < R_c.cells.length,
    R_c.cells[0]'h0 = ⟨c_ctr.ports.map vInv, c_ctr.verts.map vInv, c_ctr.edges.map eInv, c_ctr.face⟩
  hRc_cell_succ : ∀ k : Fin ordCells.length,
    R_c.cells[k.1 + 1]'(by wr_omega) =
      ⟨ordCells[k].ports.map vInv, ordCells[k].verts.map vInv, ordCells[k].edges.map eInv, ordCells[k].face⟩
  hlab_lift : ∀ z : Fin M_c.F,
    T_c.map.lab ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩ = (M_c.lab z).map vInv
  hMtr_se : ∀ a b : Fin M_c.F,
    T_c.map.SameEdge ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔
      M_c.SameEdge a b
  hctr_eq : T_c.centerFlag = ⟨centerF.1, Nat.lt_of_lt_of_le centerF.2 hF_tr⟩
  houter_eq : T_c.outerFlag = ⟨outerF.1, Nat.lt_of_lt_of_le outerF.2 hF_tr⟩
  hnode_pull : ∀ v ∈ H_c.verts, R_c.map.IsNode (vInv v) ↔ M_c.IsNode v
  hnode_Rc : ∀ u, R_c.map.IsNode u → ∃ (w : Fin M_c.F) (v : ℕ), M_c.lab w = some v ∧ vInv v = u
  hMtr_sfs : ∀ (Γ : List (Fin M_c.F)) (a b : Fin M_c.F),
    T_c.map.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      ⟨a.1, Nat.lt_of_lt_of_le a.2 hF_tr⟩ ⟨b.1, Nat.lt_of_lt_of_le b.2 hF_tr⟩ ↔ M_c.SameFaceSide Γ a b
  hshrunk_zero : ∀ b (h0 : 0 < R_c.cells.length),
    (T_c.shrunkFace (fun _ => b) ⟨0, h0⟩).1 = centerF.1
  hshrunk_int : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
    (T_c.shrunkFace (fun _ => false) ⟨k.1 + 1, by wr_omega⟩).1 = (intRef k hk).faceA.1 ∧
    (T_c.shrunkFace (fun _ => true) ⟨k.1 + 1, by wr_omega⟩).1 = (intRef k hk).faceB.1
  hshrunk_bdry : ∀ (k : Fin ordCells.length) (_hk : isInt k = false),
    (T_c.shrunkFace (fun _ => false) ⟨k.1 + 1, by wr_omega⟩).1 =
      M_c.F + 4 * (l107ChildBdryKs ordCells.length isInt).idxOf k ∧
    (T_c.shrunkFace (fun _ => true) ⟨k.1 + 1, by wr_omega⟩).1 =
      M_c.F + 4 * (l107ChildBdryKs ordCells.length isInt).idxOf k + 2
  hchord_int : ∀ (j : Fin R_c.cells.length) (hj : j.1 ≠ R_c.center)
    (hk : isInt ⟨j.1 - 1, by wr_omega⟩ = true) (a b : ℕ),
    (T_c.cellData j hj).chord a b =
      if a = b then
        ⟨(intRef ⟨j.1 - 1, by wr_omega⟩ hk).faceA.1,
          Nat.lt_of_lt_of_le (intRef ⟨j.1 - 1, by wr_omega⟩ hk).faceA.2 hF_tr⟩
      else
        ⟨((intRef ⟨j.1 - 1, by wr_omega⟩ hk).chord (emb.vEmb a) (emb.vEmb b)).1,
          Nat.lt_of_lt_of_le ((intRef ⟨j.1 - 1, by wr_omega⟩ hk).chord (emb.vEmb a) (emb.vEmb b)).2 hF_tr⟩
  hchord_bdry : ∀ (j : Fin R_c.cells.length) (hj : j.1 ≠ R_c.center)
    (_hk : isInt ⟨j.1 - 1, by wr_omega⟩ = false) (a b : ℕ),
    ((T_c.cellData j hj).chord a b).1 =
      if a = (R_c.cells[j]).ports.getD 0 0
      then M_c.F + 4 * (l107ChildBdryKs ordCells.length isInt).idxOf ⟨j.1 - 1, by wr_omega⟩
      else M_c.F + 4 * (l107ChildBdryKs ordCells.length isInt).idxOf ⟨j.1 - 1, by wr_omega⟩ + 1
  hshrunk_faceA : ∀ (Γ : List (Fin M_c.F)) (k : Fin ordCells.length) (hfk : ordCells[k].face < M_c.F),
    T_c.map.SameFaceSide (Γ.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩)
      (T_c.shrunkFace (fun _ => false) ⟨k.1 + 1, by wr_omega⟩)
      ⟨ordCells[k].face, Nat.lt_of_lt_of_le hfk hF_tr⟩

/-- Build the deterministic `L107ChildTracedData` on `S_c = l107ChildSociety G vList eList Ω_c`,
`R_c = l107ChildRend vList eList M_c outerF.1 c_ctr ordCells`, and `M_tr = l107ChildTracedMap ...`.
-/
theorem buildL107ChildTraced {G : Graph} {H_c : Subgraph} (hH_c : H_c.IsSubgraphOf G)
    {Ω_c : List ℕ} (hΩ_nd : Ω_c.Nodup) (hΩ_sub : ∀ v ∈ Ω_c, v ∈ H_c.verts)
    {vList eList : List ℕ}
    (hv_nd : vList.Nodup) (hv_mem : ∀ v, v ∈ vList ↔ v ∈ H_c.verts)
    (he_nd : eList.Nodup) (he_mem : ∀ e, e ∈ eList ↔ e ∈ H_c.edges)
    {M_c : NodeMap} (outerF centerF : Fin M_c.F)
    (c_ctr : Cell) (ordCells : List Cell)
    (hc_ctr_face : c_ctr.face = centerF.1)
    (hR_host : (Rendition.mk M_c outerF.1 (c_ctr :: ordCells) 0).IsRenditionOn G H_c.verts H_c.edges Ω_c)
    (hord_le3 : ∀ c ∈ ordCells, c.ports.length ≤ 3)
    (isInt : Fin ordCells.length → Bool)
    (hbdry_two : ∀ k : Fin ordCells.length, isInt k = false → ordCells[k].ports.length = 2)
    (intRef : ∀ k : Fin ordCells.length, isInt k = true → CellRefinement M_c ordCells[k])
    (hint_faceA : ∀ (k : Fin ordCells.length) (hk : isInt k = true) (hfk : ordCells[k].face < M_c.F),
      M_c.SameFace (intRef k hk).faceA ⟨ordCells[k].face, hfk⟩)
    (hint_ne_outer : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA outerF ∧ ¬ M_c.SameFace (intRef k hk).faceB outerF)
    (hint_ne_center : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ¬ M_c.SameFace (intRef k hk).faceA centerF ∧ ¬ M_c.SameFace (intRef k hk).faceB centerF)
    (hint_ne_bdry : ∀ (k : Fin ordCells.length) (hk : isInt k = true)
      (j : Fin ordCells.length), isInt j = false → ∀ (hj : ordCells[j].face < M_c.F),
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceA ∧
      ¬ M_c.SameFace ⟨ordCells[j].face, hj⟩ (intRef k hk).faceB)
    (hint_faces_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceA (intRef k₂ hk₂).faceB ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceA ∧
        ¬ M_c.SameFace (intRef k₁ hk₁).faceB (intRef k₂ hk₂).faceB)
    (hint_chords_disj : ∀ (k₁ k₂ : Fin ordCells.length) (hk₁ : isInt k₁ = true) (hk₂ : isInt k₂ = true),
      k₁ ≠ k₂ →
      ∀ a ∈ ordCells[k₁].ports, ∀ b ∈ ordCells[k₁].ports, a ≠ b →
      ∀ a' ∈ ordCells[k₂].ports, ∀ b' ∈ ordCells[k₂].ports, a' ≠ b' →
        ¬ M_c.SameEdge ((intRef k₁ hk₁).chord a b) ((intRef k₂ hk₂).chord a' b'))
    (hord_f_lt : ∀ k : Fin ordCells.length, ordCells[k].face < M_c.F) :
    Nonempty (L107ChildTracedData (G := G) H_c Ω_c vList eList M_c outerF centerF c_ctr ordCells
      isInt intRef (l107ChildTracedMap vList eList M_c outerF.1 c_ctr ordCells isInt hord_f_lt)) := by
  classical
  obtain ⟨b⟩ := buildL107ChildBdryRef hH_c hΩ_nd hΩ_sub hv_nd hv_mem he_nd he_mem
    outerF centerF c_ctr ordCells hR_host hord_le3 isInt hbdry_two hord_f_lt
  have hF_tr : M_c.F ≤ b.M_tr.F := Nat.le_trans (Nat.le_of_eq b.hRc_mapF.symm) b.hF_tr
  let toR (z : Fin M_c.F) : Fin b.R_c.map.F := ⟨z.1, b.hRc_mapF.symm ▸ z.2⟩
  let liftF (z : Fin M_c.F) : Fin b.M_tr.F := ⟨z.1, Nat.lt_of_lt_of_le z.2 hF_tr⟩
  have htoR_sf := b.htoR_sf
  have htoR_se := b.htoR_se
  have htoR_t0 := b.htoR_t0
  have htoR_t2 := b.htoR_t2
  have htoR_sfs := b.htoR_sfs
  have hbdry_face_eq : ∀ p : Fin b.bdryCells.length,
      b.bdryFaces p = toR ⟨ordCells[b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)].face, hord_f_lt _⟩ :=
    fun p => Fin.ext (b.hbdry_face p)
  have hlab_lift : ∀ z : Fin M_c.F, b.M_tr.lab (liftF z) = (M_c.lab z).map b.vInv := fun z =>
    (b.hMtr_lab (toR z)).trans (b.hRc_map_lab z)
  have hMtr_t0' : ∀ z : Fin M_c.F, b.M_tr.t0 (liftF z) = liftF (M_c.t0 z) := fun z =>
    (b.hMtr_t0 (toR z)).trans (Fin.ext (htoR_t0 z))
  have hMtr_t2' : ∀ z : Fin M_c.F, b.M_tr.t2 (liftF z) = liftF (M_c.t2 z) := fun z =>
    (b.hMtr_t2 (toR z)).trans (Fin.ext (htoR_t2 z))
  have hMtr_se' : ∀ u v : Fin M_c.F, b.M_tr.SameEdge (liftF u) (liftF v) ↔ M_c.SameEdge u v := fun u v =>
    (b.hMtr_se (toR u) (toR v)).trans (htoR_se u v)
  have hMtr_sfs' : ∀ (Γ : List (Fin M_c.F)) (u v : Fin M_c.F),
      b.M_tr.SameFaceSide (Γ.map liftF) (liftF u) (liftF v) ↔ M_c.SameFaceSide Γ u v := fun Γ u v => by
    have hmap : Γ.map liftF = (Γ.map toR).map (fun z : Fin b.R_c.map.F => ⟨z.1, Nat.lt_of_lt_of_le z.2 b.hF_tr⟩) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact (b.hMtr_sfs (Γ.map toR) (toR u) (toR v)).trans (htoR_sfs Γ u v)
  have hbdry_not_outer : ∀ p : Fin b.bdryCells.length, ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR outerF) := fun p => by
    rw [hbdry_face_eq p, htoR_sf]
    exact hR_host.2.2.2.2.2.1 _ (List.mem_cons_of_mem c_ctr (List.getElem_mem (b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)).2)) _ outerF.2
  have hbdry_not_ctr : ∀ p : Fin b.bdryCells.length, ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR centerF) := fun p => by
    rw [hbdry_face_eq p, htoR_sf]
    have h0ne : (⟨(b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)).1 + 1, by simp⟩ : Fin (c_ctr :: ordCells).length) ≠ ⟨0, by simp⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hdisj := hR_host.2.2.2.2.2.2.1 _ _ h0ne (hord_f_lt _) (hc_ctr_face.symm ▸ centerF.2)
    have hcf : (⟨(c_ctr :: ordCells)[0].face, hc_ctr_face.symm ▸ centerF.2⟩ : Fin M_c.F) = centerF :=
      Fin.ext hc_ctr_face
    change ¬ M_c.SameFace ⟨ordCells[b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)].face, hord_f_lt _⟩
      ⟨(c_ctr :: ordCells)[0].face, hc_ctr_face.symm ▸ centerF.2⟩ at hdisj
    rw [hcf] at hdisj; exact hdisj
  have hbdry_not_int : ∀ (k : Fin ordCells.length) (hk : isInt k = true) (p : Fin b.bdryCells.length),
      ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR (intRef k hk).faceA) ∧
      ¬ b.R_c.map.SameFace (b.bdryFaces p) (toR (intRef k hk).faceB) := fun k hk p => by
    rw [hbdry_face_eq p, htoR_sf, htoR_sf]
    have hj_false : isInt (b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)) = false :=
      (b.hbdryKs_mem _).mp (List.getElem_mem (b.hbdry_len ▸ p.2))
    exact hint_ne_bdry k hk _ hj_false (hord_f_lt _)
  have hV_inj_cell : ∀ (k : Fin ordCells.length), Set.InjOn b.vInv {v | v ∈ ordCells[k].ports} := by
    intro k v₁ hv₁ v₂ hv₂ hab
    have h1V := (hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v₁
      ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.1 v₁ hv₁)
    have h2V := (hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v₂
      ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.1 v₂ hv₂)
    rw [← (b.hv_right v₁ h1V).1, ← (b.hv_right v₂ h2V).1, hab]
  have hright_cell : ∀ (k : Fin ordCells.length), ∀ v ∈ ordCells[k].ports, b.emb.vEmb (b.vInv v) = v := fun k v hv =>
    (b.hv_right v ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.2.1 v
      ((hR_host.2.2.2.2.1 _ (List.mem_cons_of_mem _ (List.getElem_mem k.2))).2.1 v hv))).1
  have hint_lifted : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      ∃ cr' : CellRefinement b.M_tr (b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; wr_omega)),
        cr'.faceA = liftF (intRef k hk).faceA ∧
        cr'.faceB = liftF (intRef k hk).faceB ∧
        ∀ x y, cr'.chord x y =
          if x = y then liftF (intRef k hk).faceA
          else liftF ((intRef k hk).chord (b.emb.vEmb x) (b.emb.vEmb y)) := by
    intro k hk
    have huntA := b.hMtr_unt (toR (intRef k hk).faceA) (fun p => (hbdry_not_int k hk p).1)
    have huntB := b.hMtr_unt (toR (intRef k hk).faceB) (fun p => (hbdry_not_int k hk p).2)
    obtain ⟨cr', hfA, hfB, hch⟩ := l107LiftRelabel_cellRefinement (intRef k hk) b.vInv b.eInv
      (hV_inj_cell k) hF_tr hlab_lift hMtr_t0' hMtr_t2' hMtr_se'
      (fun v => (huntA.1 (toR v)).trans (htoR_sf _ _))
      (fun z hz => let ⟨w, hw, hsf⟩ := huntA.2.1 z hz; ⟨⟨w.1, Nat.lt_of_lt_of_eq w.2 b.hRc_mapF⟩, hw, (htoR_sf _ _).mp hsf⟩)
      (fun v => (huntB.1 (toR v)).trans (htoR_sf _ _))
      b.emb.vEmb (hright_cell k)
    refine ⟨(b.hRc_cell_succ k).symm ▸ cr', ?_, ?_, ?_⟩
    · exact (l107CellRefinement_cast_eq _ _).1.trans hfA
    · exact (l107CellRefinement_cast_eq _ _).2.1.trans hfB
    · intro x y; exact ((l107CellRefinement_cast_eq _ _).2.2 x y).trans (hch x y)
  have hcell_idx_eq : ∀ {x y : ℕ} (hx : x < b.R_c.cells.length) (hy : y < b.R_c.cells.length),
      x = y → b.R_c.cells[x]'hx = b.R_c.cells[y]'hy := fun _ _ h => by subst h; rfl
  let ordRef : ∀ k : Fin ordCells.length, CellRefinement b.M_tr (b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; wr_omega)) := fun k =>
    if hk : isInt k = true then (hint_lifted k hk).choose
    else
      have hkf : isInt k = false := Bool.eq_false_iff.mpr hk
      have hkm : k ∈ b.bdryKs := (b.hbdryKs_mem k).mpr hkf
      let p : Fin b.bdryCells.length := ⟨b.bdryKs.idxOf k, by rw [b.hbdry_len]; exact List.idxOf_lt_length_iff.mpr hkm⟩
      have hcp : b.bdryCells[p] = b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; wr_omega) := by
        have h2 : b.bdryKs[p.1]'(b.hbdry_len ▸ p.2) = k := List.getElem_idxOf _
        exact (b.hbdry_get p).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val h2)))
      hcp ▸ b.bdryRefs p
  have hordRef_int : ∀ (k : Fin ordCells.length) (hk : isInt k = true),
      (ordRef k).faceA = liftF (intRef k hk).faceA ∧
      (ordRef k).faceB = liftF (intRef k hk).faceB ∧
      ∀ x y, (ordRef k).chord x y =
        if x = y then liftF (intRef k hk).faceA
        else liftF ((intRef k hk).chord (b.emb.vEmb x) (b.emb.vEmb y)) := fun k hk => by
    dsimp only [ordRef]; rw [dite_eq_left hk]; exact (hint_lifted k hk).choose_spec
  have hordRef_bdry : ∀ (k : Fin ordCells.length) (hk : isInt k = false),
      ∃ p : Fin b.bdryCells.length, p.1 = b.bdryKs.idxOf k ∧
        b.bdryKs[p.1]'(b.hbdry_len ▸ p.2) = k ∧
        (ordRef k).faceA = (b.bdryRefs p).faceA ∧
        (ordRef k).faceB = (b.bdryRefs p).faceB ∧
        ∀ x y, (ordRef k).chord x y = (b.bdryRefs p).chord x y := fun k hk => by
    have hnot : ¬ isInt k = true := by rw [hk]; exact Bool.noConfusion
    have hkm : k ∈ b.bdryKs := (b.hbdryKs_mem k).mpr hk
    let p : Fin b.bdryCells.length := ⟨b.bdryKs.idxOf k, by rw [b.hbdry_len]; exact List.idxOf_lt_length_iff.mpr hkm⟩
    refine ⟨p, rfl, List.getElem_idxOf _, ?_, ?_, ?_⟩
    · dsimp only [ordRef]; rw [dite_eq_right hnot]; exact (l107CellRefinement_cast_eq _ _).1
    · dsimp only [ordRef]; rw [dite_eq_right hnot]; exact (l107CellRefinement_cast_eq _ _).2.1
    · intro x y; dsimp only [ordRef]; rw [dite_eq_right hnot]; exact (l107CellRefinement_cast_eq _ _).2.2 x y
  let cellData_c : ∀ j : Fin b.R_c.cells.length, j.1 ≠ b.R_c.center → CellRefinement b.M_tr b.R_c.cells[j] := fun j hj =>
    have hj0 : j.1 ≠ 0 := by rw [← b.hRc_center]; exact hj
    have hjk : b.R_c.cells[(j.1 - 1) + 1]'(by have := b.hRc_len; wr_omega) = b.R_c.cells[j] :=
      hcell_idx_eq _ j.2 (by wr_omega)
    hjk ▸ ordRef ⟨j.1 - 1, by have := b.hRc_len; wr_omega⟩
  have hcd_eq : ∀ (j : Fin b.R_c.cells.length) (hj : j.1 ≠ b.R_c.center),
      let k : Fin ordCells.length := ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; wr_omega⟩
      (cellData_c j hj).faceA = (ordRef k).faceA ∧
      (cellData_c j hj).faceB = (ordRef k).faceB ∧
      ∀ x y, (cellData_c j hj).chord x y = (ordRef k).chord x y := fun j hj => by
    dsimp only [cellData_c]; exact l107CellRefinement_cast_eq _ _
  have houter_rc : toR outerF = ⟨b.R_c.outer, b.hR_c.outer_appears.1⟩ := Fin.ext b.hRc_outer.symm
  have hctr_rc : ∀ h0 : b.R_c.center < b.R_c.cells.length,
      toR centerF = ⟨(b.R_c.cells[b.R_c.center]'h0).face,
        (b.hR_c.cell_props (List.getElem_mem h0)).2.2.2.1⟩ := fun h0 => by
    apply Fin.ext; dsimp only [toR]
    rw [hcell_idx_eq h0 (by have := b.hRc_len; wr_omega) b.hRc_center, b.hRc_cell_zero]
    exact hc_ctr_face.symm
  let T_c : TracedMap b.S_c b.R_c := {
    map := b.M_tr
    valid := b.hMtr_val
    sphere := b.hMtr_chi
    hF := b.hF_tr
    lab_old := b.hMtr_lab
    isNode_iff := b.hMtr_node
    outerFlag := liftF outerF
    outer_appears := (b.hMtr_unt (toR outerF) hbdry_not_outer).2.2 b.S_c.sites (houter_rc ▸ b.hR_c.outer_appears.2)
    centerFlag := liftF centerF
    center_appears := fun h0 =>
      (b.hMtr_unt (toR centerF) hbdry_not_ctr).2.2 _ (hctr_rc h0 ▸ (b.hR_c.cell_props (List.getElem_mem h0)).2.2.2.2)
    outer_ne_center := fun h => by
      have h1 := (htoR_sf outerF centerF).mp (((b.hMtr_unt (toR outerF) hbdry_not_outer).1 (toR centerF)).mp h)
      have hcf : (⟨c_ctr.face, hc_ctr_face.symm ▸ centerF.2⟩ : Fin M_c.F) = centerF := Fin.ext hc_ctr_face
      have hne := hR_host.2.2.2.2.2.1 c_ctr List.mem_cons_self (hc_ctr_face.symm ▸ centerF.2) outerF.2
      rw [hcf] at hne; exact hne h1.symm
    cellData := cellData_c
    cell_ne_outer := fun j hj => by
      obtain ⟨hfA, hfB, _⟩ := hcd_eq j hj
      rw [hfA, hfB]
      let k : Fin ordCells.length := ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; wr_omega⟩
      rcases hk : isInt k with _ | _
      · obtain ⟨p, _, _, hpA, hpB, _⟩ := hordRef_bdry k hk
        rw [hpA, hpB]; exact b.hMtr_ne_unt p (toR outerF) hbdry_not_outer
      · obtain ⟨hiA, hiB, _⟩ := hordRef_int k hk
        rw [hiA, hiB,
          (b.hMtr_unt (toR (intRef k hk).faceA) (fun p => (hbdry_not_int k hk p).1)).1 (toR outerF),
          (b.hMtr_unt (toR (intRef k hk).faceB) (fun p => (hbdry_not_int k hk p).2)).1 (toR outerF),
          htoR_sf, htoR_sf]
        exact hint_ne_outer k hk
    cell_ne_center := fun j hj => by
      obtain ⟨hfA, hfB, _⟩ := hcd_eq j hj
      rw [hfA, hfB]
      let k : Fin ordCells.length := ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; wr_omega⟩
      rcases hk : isInt k with _ | _
      · obtain ⟨p, _, _, hpA, hpB, _⟩ := hordRef_bdry k hk
        rw [hpA, hpB]; exact b.hMtr_ne_unt p (toR centerF) hbdry_not_ctr
      · obtain ⟨hiA, hiB, _⟩ := hordRef_int k hk
        rw [hiA, hiB,
          (b.hMtr_unt (toR (intRef k hk).faceA) (fun p => (hbdry_not_int k hk p).1)).1 (toR centerF),
          (b.hMtr_unt (toR (intRef k hk).faceB) (fun p => (hbdry_not_int k hk p).2)).1 (toR centerF),
          htoR_sf, htoR_sf]
        exact hint_ne_center k hk
    cells_face_disjoint := fun j₁ j₂ hj₁ hj₂ hne => by
      obtain ⟨hfA1, hfB1, _⟩ := hcd_eq j₁ hj₁
      obtain ⟨hfA2, hfB2, _⟩ := hcd_eq j₂ hj₂
      rw [hfA1, hfB1, hfA2, hfB2]
      let k₁ : Fin ordCells.length := ⟨j₁.1 - 1, by have := b.hRc_len; wr_omega⟩
      let k₂ : Fin ordCells.length := ⟨j₂.1 - 1, by have := b.hRc_len; wr_omega⟩
      have hkne : k₁ ≠ k₂ := fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; have hc := b.hRc_center; change j₁.1 - 1 = j₂.1 - 1 at hv; wr_omega))
      rcases hk1 : isInt k₁ with _ | _ <;> rcases hk2 : isInt k₂ with _ | _
      · obtain ⟨p₁, _, hp1, hA1, hB1, _⟩ := hordRef_bdry k₁ hk1
        obtain ⟨p₂, _, hp2, hA2, hB2, _⟩ := hordRef_bdry k₂ hk2
        rw [hA1, hB1, hA2, hB2]
        exact b.hMtr_ne_tl p₁ p₂ fun hp => hkne (hp1.symm.trans ((congrArg (fun q : Fin b.bdryCells.length => b.bdryKs[q.1]'(b.hbdry_len ▸ q.2)) hp).trans hp2))
      · obtain ⟨p₁, _, _, hA1, hB1, _⟩ := hordRef_bdry k₁ hk1
        obtain ⟨hA2, hB2, _⟩ := hordRef_int k₂ hk2
        rw [hA1, hB1, hA2, hB2]
        have h1 := b.hMtr_ne_unt p₁ (toR (intRef k₂ hk2).faceA) (fun p => (hbdry_not_int k₂ hk2 p).1)
        have h2 := b.hMtr_ne_unt p₁ (toR (intRef k₂ hk2).faceB) (fun p => (hbdry_not_int k₂ hk2 p).2)
        exact ⟨h1.1, h2.1, h1.2, h2.2⟩
      · obtain ⟨hA1, hB1, _⟩ := hordRef_int k₁ hk1
        obtain ⟨p₂, _, _, hA2, hB2, _⟩ := hordRef_bdry k₂ hk2
        rw [hA1, hB1, hA2, hB2]
        have h1 := b.hMtr_ne_unt p₂ (toR (intRef k₁ hk1).faceA) (fun p => (hbdry_not_int k₁ hk1 p).1)
        have h2 := b.hMtr_ne_unt p₂ (toR (intRef k₁ hk1).faceB) (fun p => (hbdry_not_int k₁ hk1 p).2)
        exact ⟨fun h => h1.1 h.symm, fun h => h1.2 h.symm, fun h => h2.1 h.symm, fun h => h2.2 h.symm⟩
      · obtain ⟨hA1, hB1, _⟩ := hordRef_int k₁ hk1
        obtain ⟨hA2, hB2, _⟩ := hordRef_int k₂ hk2
        rw [hA1, hB1, hA2, hB2,
          (b.hMtr_unt (toR (intRef k₁ hk1).faceA) (fun p => (hbdry_not_int k₁ hk1 p).1)).1 (toR (intRef k₂ hk2).faceA),
          (b.hMtr_unt (toR (intRef k₁ hk1).faceA) (fun p => (hbdry_not_int k₁ hk1 p).1)).1 (toR (intRef k₂ hk2).faceB),
          (b.hMtr_unt (toR (intRef k₁ hk1).faceB) (fun p => (hbdry_not_int k₁ hk1 p).2)).1 (toR (intRef k₂ hk2).faceA),
          (b.hMtr_unt (toR (intRef k₁ hk1).faceB) (fun p => (hbdry_not_int k₁ hk1 p).2)).1 (toR (intRef k₂ hk2).faceB),
          htoR_sf, htoR_sf, htoR_sf, htoR_sf]
        exact hint_faces_disj k₁ k₂ hk1 hk2 hkne
    chords_disjoint_cells := fun j₁ j₂ hj₁ hj₂ hne x hx y hy hxy x' hx' y' hy' hxy' => by
      obtain ⟨_, _, hch1⟩ := hcd_eq j₁ hj₁
      obtain ⟨_, _, hch2⟩ := hcd_eq j₂ hj₂
      rw [hch1, hch2]
      let k₁ : Fin ordCells.length := ⟨j₁.1 - 1, by have := b.hRc_len; wr_omega⟩
      let k₂ : Fin ordCells.length := ⟨j₂.1 - 1, by have := b.hRc_len; wr_omega⟩
      have hkne : k₁ ≠ k₂ := fun h => hne (Fin.ext (by have hv := congrArg Fin.val h; have hc := b.hRc_center; change j₁.1 - 1 = j₂.1 - 1 at hv; wr_omega))
      have hget1 : b.R_c.cells[j₁] = b.R_c.cells[k₁.1 + 1]'(by have := b.hRc_len; wr_omega) :=
        hcell_idx_eq j₁.2 _ (by have := b.hRc_center; dsimp only [k₁]; wr_omega)
      have hget2 : b.R_c.cells[j₂] = b.R_c.cells[k₂.1 + 1]'(by have := b.hRc_len; wr_omega) :=
        hcell_idx_eq j₂.2 _ (by have := b.hRc_center; dsimp only [k₂]; wr_omega)
      have hport_in : ∀ (k : Fin ordCells.length) {u : ℕ}, u ∈ (b.R_c.cells[k.1 + 1]'(by have := b.hRc_len; wr_omega)).ports →
          b.emb.vEmb u ∈ ordCells[k].ports ∧ b.vInv (b.emb.vEmb u) = u := fun k u hu => by
        rw [b.hRc_cell_succ k, List.mem_map] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        rw [hright_cell k v hv]; exact ⟨hv, rfl⟩
      rcases hk1 : isInt k₁ with _ | _ <;> rcases hk2 : isInt k₂ with _ | _
      · obtain ⟨p₁, _, hp1, _, _, hch_b1⟩ := hordRef_bdry k₁ hk1
        obtain ⟨p₂, _, hp2, _, _, hch_b2⟩ := hordRef_bdry k₂ hk2
        rw [hch_b1, hch_b2]
        have hbc1 : b.bdryCells[p₁] = b.R_c.cells[k₁.1 + 1]'(by have := b.hRc_len; wr_omega) :=
          (b.hbdry_get p₁).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp1)))
        have hbc2 : b.bdryCells[p₂] = b.R_c.cells[k₂.1 + 1]'(by have := b.hRc_len; wr_omega) :=
          (b.hbdry_get p₂).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp2)))
        exact b.hMtr_ch_tl p₁ p₂
          (fun hp => hkne (hp1.symm.trans ((congrArg (fun q : Fin b.bdryCells.length => b.bdryKs[q.1]'(b.hbdry_len ▸ q.2)) hp).trans hp2)))
          x (hbc1.symm ▸ hget1 ▸ hx) y (hbc1.symm ▸ hget1 ▸ hy) hxy
          x' (hbc2.symm ▸ hget2 ▸ hx') y' (hbc2.symm ▸ hget2 ▸ hy') hxy'
      · obtain ⟨p₁, _, hp1, _, _, hch_b1⟩ := hordRef_bdry k₁ hk1
        obtain ⟨_, _, hch_i2⟩ := hordRef_int k₂ hk2
        rw [hch_b1, hch_i2, ite_eq_right hxy']
        have hbc1 : b.bdryCells[p₁] = b.R_c.cells[k₁.1 + 1]'(by have := b.hRc_len; wr_omega) :=
          (b.hbdry_get p₁).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp1)))
        exact b.hMtr_ch_old p₁ x (hbc1.symm ▸ hget1 ▸ hx) y (hbc1.symm ▸ hget1 ▸ hy) hxy (toR _)
      · obtain ⟨_, _, hch_i1⟩ := hordRef_int k₁ hk1
        obtain ⟨p₂, _, hp2, _, _, hch_b2⟩ := hordRef_bdry k₂ hk2
        rw [hch_i1, hch_b2, ite_eq_right hxy]
        have hbc2 : b.bdryCells[p₂] = b.R_c.cells[k₂.1 + 1]'(by have := b.hRc_len; wr_omega) :=
          (b.hbdry_get p₂).trans (hcell_idx_eq _ _ (congrArg (· + 1) (congrArg Fin.val hp2)))
        exact fun h => b.hMtr_ch_old p₂ x' (hbc2.symm ▸ hget2 ▸ hx') y' (hbc2.symm ▸ hget2 ▸ hy') hxy' (toR _) h.symm
      · obtain ⟨_, _, hch_i1⟩ := hordRef_int k₁ hk1
        obtain ⟨_, _, hch_i2⟩ := hordRef_int k₂ hk2
        rw [hch_i1, hch_i2, ite_eq_right hxy, ite_eq_right hxy', hMtr_se']
        obtain ⟨hx1, hx1_i⟩ := hport_in k₁ (hget1 ▸ hx)
        obtain ⟨hy1, hy1_i⟩ := hport_in k₁ (hget1 ▸ hy)
        obtain ⟨hx2, hx2_i⟩ := hport_in k₂ (hget2 ▸ hx')
        obtain ⟨hy2, hy2_i⟩ := hport_in k₂ (hget2 ▸ hy')
        exact hint_chords_disj k₁ k₂ hk1 hk2 hkne
          _ hx1 _ hy1 (fun h => hxy (by rw [← hx1_i, ← hy1_i, h]))
          _ hx2 _ hy2 (fun h => hxy' (by rw [← hx2_i, ← hy2_i, h])) }
  refine ⟨⟨b.S_c, b.hS_eq, b.emb, b.hemb_v, b.hemb_e, b.vInv, b.eInv, b.hvInv_eq, b.heInv_eq,
    b.R_c, b.hR_eq, b.hS_c, b.hR_c, b.hCyl_c, T_c, b.hMtr_eq, hF_tr,
    b.hv_left, b.hv_right, b.he_left, b.he_right, b.hRc_center, b.hRc_len, b.hRc_cell_zero, b.hRc_cell_succ,
    hlab_lift, hMtr_se', rfl, rfl, b.hnode_pull, b.hnode_Rc, hMtr_sfs', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro fl h0
    unfold TracedMap.shrunkFace
    rw [dite_eq_left b.hRc_center.symm]
  · intro k hk
    have hne0 : k.1 + 1 ≠ b.R_c.center := by rw [b.hRc_center]; wr_omega
    obtain ⟨hA, hB, _⟩ := hordRef_int k hk
    obtain ⟨hcdA, hcdB, _⟩ := hcd_eq ⟨k.1 + 1, by have := b.hRc_len; wr_omega⟩ hne0
    constructor
    · unfold TracedMap.shrunkFace; rw [dite_eq_right hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact congrArg Fin.val (hcdA.trans hA)
    · unfold TracedMap.shrunkFace; rw [dite_eq_right hne0]; simp only [↓reduceIte]
      exact congrArg Fin.val (hcdB.trans hB)
  · intro k hk
    have hne0 : k.1 + 1 ≠ b.R_c.center := by rw [b.hRc_center]; wr_omega
    obtain ⟨p, hp_idx, _, hA, hB, _⟩ := hordRef_bdry k hk
    obtain ⟨hcdA, hcdB, _⟩ := hcd_eq ⟨k.1 + 1, by have := b.hRc_len; wr_omega⟩ hne0
    obtain ⟨hexA, hexB, _⟩ := b.hbdry_exact p
    constructor
    · unfold TracedMap.shrunkFace; rw [dite_eq_right hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (congrArg Fin.val (hcdA.trans hA)).trans (hexA.trans (by rw [hp_idx, b.hbdryKs_eq]))
    · unfold TracedMap.shrunkFace; rw [dite_eq_right hne0]; simp only [↓reduceIte]
      exact (congrArg Fin.val (hcdB.trans hB)).trans (hexB.trans (by rw [hp_idx, b.hbdryKs_eq]))
  · intro j hj hk a b'
    exact ((hcd_eq j hj).2.2 a b').trans ((hordRef_int ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; wr_omega⟩ hk).2.2 a b')
  · intro j hj hk a b'
    let k : Fin ordCells.length := ⟨j.1 - 1, by have := b.hRc_len; have := b.hRc_center; wr_omega⟩
    obtain ⟨p, hp_idx, hp, _, _, hch⟩ := hordRef_bdry k hk
    have hkv : (b.bdryKs[p.1]'(b.hbdry_len ▸ p.2)).1 = k.1 := congrArg Fin.val hp
    have hbc : b.bdryCells[p.1]'p.2 = b.R_c.cells[j.1]'j.2 :=
      (b.hbdry_get p).trans (hcell_idx_eq _ j.2 (by rw [hkv]; dsimp only [k]; have := b.hRc_center; wr_omega))
    have h1 := ((hcd_eq j hj).2.2 a b').trans (hch a b')
    have h2 : ((b.bdryRefs p).chord a b').1 =
        if a = (b.bdryCells[p.1]'p.2).ports.getD 0 0 then M_c.F + 4 * p.1 else M_c.F + 4 * p.1 + 1 :=
      (b.hbdry_exact p).2.2 a b'
    rw [hbc] at h2
    exact (congrArg Fin.val h1).trans (h2.trans (by rw [hp_idx, b.hbdryKs_eq]; rfl))
  · intro Γ k hfk
    have hne0 : k.1 + 1 ≠ b.R_c.center := by rw [b.hRc_center]; wr_omega
    have hsf_def : T_c.shrunkFace (fun _ => false) ⟨k.1 + 1, by have := b.hRc_len; wr_omega⟩ = (ordRef k).faceA := by
      unfold TracedMap.shrunkFace; rw [dite_eq_right hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hcd_eq ⟨k.1 + 1, by have := b.hRc_len; wr_omega⟩ hne0).1
    rw [hsf_def]
    rcases hk : isInt k with _ | _
    · obtain ⟨p, _, hp, hA, _, _⟩ := hordRef_bdry k hk
      rw [hA]
      have hmap : Γ.map liftF = (Γ.map toR).map (fun z : Fin b.R_c.map.F => ⟨z.1, Nat.lt_of_lt_of_le z.2 b.hF_tr⟩) := by
        rw [List.map_map]; rfl
      rw [hmap]
      have hfb := (b.hMtr_face_sfs p (Γ.map toR)).1
      have hbf_eq : (⟨(b.bdryFaces p).1, Nat.lt_of_lt_of_le (b.bdryFaces p).2 b.hF_tr⟩ : Fin b.M_tr.F) =
          liftF ⟨ordCells[k].face, hfk⟩ := by
        apply Fin.ext; dsimp only [liftF]
        exact (b.hbdry_face p).trans (congrArg (fun j : Fin ordCells.length => ordCells[j].face) hp)
      rwa [hbf_eq] at hfb
    · obtain ⟨hA, _, _⟩ := hordRef_int k hk
      rw [hA]
      exact (hMtr_sfs' Γ (intRef k hk).faceA ⟨ordCells[k].face, hfk⟩).mpr
        ((Map.sameFace_iff_eqvGen.mp (hint_faceA k hk hfk)).mono fun _ _ hf => Or.inl hf)

end

end MinorDecomp
