module

public import MinorDecomp.Wall.Lemma131PeelHelpers
import MinorDecomp.Wall.PeelSide
import MinorDecomp.Maps.Basic
import MinorDecomp.Maps.Faces
import Mathlib.Data.Finset.Card
import MinorDecomp.Wram.FastArithHook

/-!
# Concrete Mathematical Bridge for the Working-Disk Collapse Program

Defines the logical index `L131CollapseIdx`, precondition `L131CollapsePre`, and postcondition
`L131CollapsePost` of the working-disk collapse of Lemma 13.1,
constructs the concrete collapsed sphere rendition `l131CollRend`, cycle `l131CollCycle`, and faces
from the `0/1` side array `side` returned by `traceSideScan`, proves `l131CollapseConcrete_correct`,
and supplies the exact `SurfaceRendition.encode` indexing, cell-slicing, and linear-length bounds
used by the Word-RAM collapse program (`L131CollapseProcs`, `L131CollapseCells`,
`L131CollapseAlgo`).
-/

namespace MinorDecomp.Wall

open scoped Classical

/-! ## Section 1: Logical index, pre/postconditions, and concrete collapsed definitions -/

@[expose] public section

/-- Logical index for the working-disk collapse program: the graph `G`, deletion set `Z`, sphere
rendition `R_sph`, separating cycle `Γ_work_sph`, faces `f_e` and `f_ext`, working-disk vertex and
edge lists `vs_work` and `edges_work`, and caller's remaining free memory `rem`. -/
structure L131CollapseIdx where
  G : Graph
  Z : Finset ℕ
  R_sph : SurfaceRendition
  Γ_work_sph : List (Fin R_sph.map.F)
  f_e : Fin R_sph.map.F
  f_ext : Fin R_sph.map.F
  vs_work : List ℕ
  edges_work : List (Fin G.m)
  rem : ℕ

/-- The exact hypotheses of the working-disk collapse on `idx`. -/
def L131CollapsePre (idx : L131CollapseIdx) : Prop :=
  idx.R_sph.IsRenditionOff idx.G idx.Z ∧
  idx.R_sph.map.eulerChar = 2 ∧
  idx.R_sph.map.toMap.IsCycle idx.Γ_work_sph ∧
  (∀ c ∈ idx.Γ_work_sph, ∃ v, idx.R_sph.map.lab c = some v) ∧
  ¬ idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_e idx.f_ext ∧
  (∀ c ∈ idx.R_sph.cells, ∀ hc : c.face < idx.R_sph.map.F,
    idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_ext ⟨c.face, hc⟩ → c.IsOrdinary) ∧
  (∀ v : ℕ, v ∈ idx.vs_work ↔
    v ∈ Finset.range idx.G.n \ idx.Z ∧
      ((∃ z : Fin idx.R_sph.map.F, idx.R_sph.map.lab z = some v ∧
          (idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_e z ∨
           idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_e (idx.R_sph.map.t2 z))) ∨
       ∃ c ∈ idx.R_sph.cells, ∃ hc : c.face < idx.R_sph.map.F,
         idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_e ⟨c.face, hc⟩ ∧ v ∈ c.verts)) ∧
  (∀ e : Fin idx.G.m, e ∈ idx.edges_work ↔
    ∃ c ∈ idx.R_sph.cells, ∃ hc : c.face < idx.R_sph.map.F,
      idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_e ⟨c.face, hc⟩ ∧ e.1 ∈ c.edges)

/-- The exact conclusion of the working-disk collapse for outputs
`(R_coll, Γ_coll, f_e', f_ext', i₀)`. -/
def L131CollapsePost (idx : L131CollapseIdx) (R_coll : SurfaceRendition)
    (Γ_coll : List (Fin R_coll.map.F)) (f_e' f_ext' : Fin R_coll.map.F)
    (i₀ : Fin R_coll.cells.length) : Prop :=
  R_coll.IsRenditionOff idx.G idx.Z ∧
  R_coll.map.eulerChar = 2 ∧
  R_coll.map.toMap.IsCycle Γ_coll ∧
  Γ_coll.filterMap R_coll.map.lab = idx.Γ_work_sph.filterMap idx.R_sph.map.lab ∧
  ¬ R_coll.map.toMap.SameFaceSide Γ_coll f_e' f_ext' ∧
  (∀ c ∈ R_coll.cells, ∀ hc : c.face < R_coll.map.F,
    R_coll.map.toMap.SameFaceSide Γ_coll f_ext' ⟨c.face, hc⟩ → c.IsOrdinary) ∧
  (∀ c ∈ idx.R_sph.cells, ∀ hc : c.face < idx.R_sph.map.F,
    idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_ext ⟨c.face, hc⟩ →
    ∃ c' ∈ R_coll.cells, ∃ hc' : c'.face < R_coll.map.F,
      R_coll.map.toMap.SameFaceSide Γ_coll f_ext' ⟨c'.face, hc'⟩ ∧
      c'.ports = c.ports) ∧
  R_coll.cells[i₀].face = f_e'.1 ∧
  R_coll.cells[i₀].ports = Γ_coll.filterMap R_coll.map.lab ∧
  (∀ v, v ∈ R_coll.cells[i₀].verts ↔ v ∈ idx.vs_work) ∧
  (∀ j, j ∈ R_coll.cells[i₀].edges ↔ ∃ e ∈ idx.edges_work, e.1 = j) ∧
  (∀ i : Fin R_coll.cells.length, i ≠ i₀ → ∃ hc : R_coll.cells[i].face < R_coll.map.F,
    R_coll.map.toMap.SameFaceSide Γ_coll f_ext' ⟨R_coll.cells[i].face, hc⟩)

/-- Concrete peeled map `M_coll` obtained by peeling `M` along `C` to the `f_ext`-side (`side = 1`). -/
noncomputable abbrev l131CollMap (M : NodeMap) (C : List (Fin M.F)) (f_ext : Fin M.F)
    (side : List ℕ) : NodeMap :=
  concretePeelMap M (M.toMap.alignCycleToSide C f_ext) (keptFlagsBySide M.toMap side)

/-- Concrete working-disk cell `c_work` (`i₀ = 0`). -/
def l131CollWorkCell {mG : ℕ} (Ω_work vs_work : List ℕ) (edges_work : List (Fin mG))
    (feNew : ℕ) : Cell where
  ports := Ω_work
  verts := vs_work
  edges := edges_work.map Fin.val
  face := feNew

/-- Concrete exterior cell obtained by reindexing `c.face` through `oldToNewTable M side`. -/
def l131CollExtCell (M : Map) (side : List ℕ) (c : Cell) : Cell where
  ports := c.ports
  verts := c.verts
  edges := c.edges
  face := (oldToNewTable M side).getD c.face 0

/-- Concrete filtered exterior cell list of `R_sph`. -/
def l131CollExtCells (R_sph : SurfaceRendition) (side : List ℕ) : List Cell :=
  (R_sph.cells.filter fun c => side.getD c.face 0 == 1).map (l131CollExtCell R_sph.map.toMap side)

/-- Concrete collapsed sphere rendition `R_coll`. -/
noncomputable abbrev l131CollRend {mG : ℕ} (R_sph : SurfaceRendition) (C : List (Fin R_sph.map.F))
    (f_ext : Fin R_sph.map.F) (side : List ℕ) (vs_work : List ℕ)
    (edges_work : List (Fin mG)) (feNew : ℕ) : SurfaceRendition where
  map := l131CollMap R_sph.map C f_ext side
  cells := l131CollWorkCell (C.filterMap R_sph.map.lab) vs_work edges_work feNew ::
    l131CollExtCells R_sph side

/-- Raw `ℕ`-valued cycle list `Γ_coll.map Fin.val` computed by looking up `C'` in `oldToNewTable`. -/
noncomputable def l131CollCycleVals (M : Map) (C : List (Fin M.F)) (f_ext : Fin M.F)
    (side : List ℕ) : List ℕ :=
  (M.alignCycleToSide C f_ext).map fun c => (oldToNewTable M side).getD c.1 0

/-- Byte offset of cell `i` inside `SurfaceRendition.encode R`. -/
def surfCellEncOffset (R : SurfaceRendition) (i : ℕ) : ℕ :=
  1 + 4 * R.map.F + 1 + ((R.cells.take i).flatMap Cell.encode).length

end

/-! ## Section 2: Encoding, indexing, and linear length bounds -/

public section

lemma labCode_sub_one (o : Option ℕ) : labCode o - 1 = o.getD 0 := by
  cases o with
  | none => rfl
  | some v => simp [labCode]

lemma surfRend_encode_map_getElem (R : SurfaceRendition) :
    let enc := R.encode
    let F := R.map.F
    enc.length = 1 + 4 * F + 1 + (R.cells.flatMap Cell.encode).length ∧
    enc[0]'(by rw [surfaceRendition_encode_length]; wr_omega) = F ∧
    (∀ z : Fin F,
      enc[1 + z.1]'(by rw [surfaceRendition_encode_length]; wr_omega) = (R.map.t0 z).1 ∧
      enc[1 + F + z.1]'(by rw [surfaceRendition_encode_length]; wr_omega) = (R.map.t1 z).1 ∧
      enc[1 + 2 * F + z.1]'(by rw [surfaceRendition_encode_length]; wr_omega) = (R.map.t2 z).1 ∧
      enc[1 + 3 * F + z.1]'(by rw [surfaceRendition_encode_length]; wr_omega) = labCode (R.map.lab z)) ∧
    enc[1 + 4 * F]'(by rw [surfaceRendition_encode_length]; wr_omega) = R.cells.length := by
  intro enc F
  have hlen := surfaceRendition_encode_length R
  have henc_def : enc =
      [F] ++ (List.ofFn fun x => (R.map.t0 x : ℕ)) ++ (List.ofFn fun x => (R.map.t1 x : ℕ)) ++
      (List.ofFn fun x => (R.map.t2 x : ℕ)) ++ (List.ofFn fun x => labCode (R.map.lab x)) ++
      [R.cells.length] ++ R.cells.flatMap Cell.encode := by
    simp only [enc, SurfaceRendition.encode, NodeMap.encode, Map.encode, List.cons_append,
      List.nil_append, List.append_assoc, F]
  refine ⟨by wr_omega, ?_, fun z => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [enc, SurfaceRendition.encode, NodeMap.encode, Map.encode, F]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; exact z.2)]
    simp [F]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_left (by simp; wr_omega)]
    simp [show 1 + F + z.1 - 1 - R.map.F = z.1 by dsimp only [F]; wr_omega]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_left (by simp; wr_omega)]
    simp [show 1 + 2 * F + z.1 - 1 - R.map.F - R.map.F = z.1 by dsimp only [F]; wr_omega]
  · simp only [henc_def, List.append_assoc]
    rw [List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_right (by simp; wr_omega),
        List.getElem_append_left (by simp; wr_omega)]
    simp [show 1 + 3 * F + z.1 - 1 - R.map.F - R.map.F - R.map.F = z.1 by dsimp only [F]; wr_omega]
  · simp only [enc, SurfaceRendition.encode]
    rw [List.getElem_append_right (by rw [nodeMap_encode_length])]
    simp [nodeMap_encode_length, F]

private lemma drop_take_append_mid' (a b c : List ℕ) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_append_of_le_length le_rfl]
  simp

private lemma getD_append_mid' (a b c : List ℕ) (k : ℕ) (hk : k < b.length) :
    (a ++ b ++ c).getD (a.length + k) 0 = b[k]'hk := by
  rw [List.append_assoc, List.getD_eq_getElem _ _ (by simp; wr_omega),
      List.getElem_append_right (by wr_omega)]
  simp [show a.length + k - a.length = k by wr_omega, List.getElem_append_left hk]

lemma surfRend_encode_cell_slice (R : SurfaceRendition) (i : ℕ) (hi : i < R.cells.length) :
    let c := R.cells[i]'hi
    let pos0 := surfCellEncOffset R i
    let pos1 := pos0 + 1 + c.ports.length
    let pos2 := pos1 + 1 + c.verts.length
    let pos3 := pos2 + 1 + c.edges.length
    pos3 + 1 = surfCellEncOffset R (i + 1) ∧
    pos3 + 1 ≤ R.encode.length ∧
    R.encode.getD pos0 0 = c.ports.length ∧
    R.encode.getD pos1 0 = c.verts.length ∧
    R.encode.getD pos2 0 = c.edges.length ∧
    R.encode.getD pos3 0 = c.face ∧
    (R.encode.drop pos0).take (pos3 - pos0) = encList c.ports ++ encList c.verts ++ encList c.edges := by
  intro c pos0 pos1 pos2 pos3
  have htake_succ : R.cells.take (i + 1) = R.cells.take i ++ [c] :=
    List.take_succ_eq_append_getElem hi
  have hfm_succ : ((R.cells.take (i + 1)).flatMap Cell.encode).length =
      ((R.cells.take i).flatMap Cell.encode).length + c.encode.length := by
    rw [htake_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]
  have hpos3_eq : pos3 + 1 = surfCellEncOffset R (i + 1) := by
    simp only [pos3, pos2, pos1, pos0, surfCellEncOffset, hfm_succ, cell_encode_length]; wr_omega
  have hfm_split : R.cells.flatMap Cell.encode =
      (R.cells.take i).flatMap Cell.encode ++ c.encode ++ (R.cells.drop (i + 1)).flatMap Cell.encode := by
    have h1 : R.cells = R.cells.take i ++ c :: R.cells.drop (i + 1) := by
      have := List.take_append_drop i R.cells
      rw [← List.cons_getElem_drop_succ (h := hi)] at this
      exact this.symm
    conv_lhs => rw [h1]
    simp [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  let pref := R.map.encode ++ [R.cells.length] ++ (R.cells.take i).flatMap Cell.encode
  let suff := (R.cells.drop (i + 1)).flatMap Cell.encode
  have hpref_len : pref.length = pos0 := by
    simp [pref, nodeMap_encode_length, pos0, surfCellEncOffset]; wr_omega
  have hsplit : R.encode = pref ++ c.encode ++ suff := by
    simp [pref, suff, SurfaceRendition.encode, hfm_split, List.append_assoc]
  have hpos3_le : pos3 + 1 ≤ R.encode.length := by
    rw [hsplit]
    simp only [List.length_append, hpref_len, cell_encode_length, pos3, pos2, pos1]
    wr_omega
  have hc_body : c.encode = (encList c.ports ++ encList c.verts ++ encList c.edges) ++ [c.face] := by
    simp [Cell.encode, List.append_assoc]
  have hc_eq : c.encode =
      [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] := by
    simp [Cell.encode, encList, List.append_assoc]
  have hsplit_eq : R.encode =
      pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
      [c.edges.length] ++ c.edges ++ [c.face] ++ suff := by
    rw [hsplit, hc_eq]; simp only [List.append_assoc]
  refine ⟨hpos3_eq, hpos3_le, ?_, ?_, ?_, ?_, ?_⟩
  · have h := getD_append_mid' pref [c.ports.length]
      (c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length] ++ c.edges ++ [c.face] ++ suff) 0 (by simp)
    rw [hpref_len, Nat.add_zero] at h
    rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h
  · have h := getD_append_mid' (pref ++ [c.ports.length] ++ c.ports) [c.verts.length]
      (c.verts ++ [c.edges.length] ++ c.edges ++ [c.face] ++ suff) 0 (by simp)
    have hl : (pref ++ [c.ports.length] ++ c.ports).length = pos1 := by simp [hpref_len, pos1]; wr_omega
    rw [hl, Nat.add_zero] at h; rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h
  · have h := getD_append_mid' (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts)
      [c.edges.length] (c.edges ++ [c.face] ++ suff) 0 (by simp)
    have hl : (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts).length = pos2 := by
      simp [hpref_len, pos2, pos1]; wr_omega
    rw [hl, Nat.add_zero] at h; rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h
  · have h := getD_append_mid'
      (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++ [c.edges.length] ++ c.edges)
      [c.face] suff 0 (by simp)
    have hl : (pref ++ [c.ports.length] ++ c.ports ++ [c.verts.length] ++ c.verts ++
        [c.edges.length] ++ c.edges).length = pos3 := by simp [hpref_len, pos3, pos2, pos1]; wr_omega
    rw [hl, Nat.add_zero] at h; rw [hsplit_eq]; simpa only [List.append_assoc, List.getElem_cons_zero] using h
  · have hbody_len : (encList c.ports ++ encList c.verts ++ encList c.edges).length = pos3 - pos0 := by
      simp only [List.length_append, encList, List.length_cons, pos3, pos2, pos1]; wr_omega
    have h := drop_take_append_mid' pref (encList c.ports ++ encList c.verts ++ encList c.edges)
      ([c.face] ++ suff)
    rw [hpref_len, hbody_len] at h
    rw [hsplit, hc_body]; simpa only [List.append_assoc] using h

lemma concretePeelMap_encode_eq (M : NodeMap) (C' kept : List (Fin M.F)) :
    (concretePeelMap M C' kept).encode =
      [kept.length] ++ mapT0Table (concretePeelMap M C' kept).toMap ++
      mapT1Table (concretePeelMap M C' kept).toMap ++
      mapT2Table (concretePeelMap M C' kept).toMap ++
      kept.map (fun z => labCode (M.lab z)) := by
  have hfn : ∀ {n : ℕ} (f : Fin n → ℕ), List.ofFn f = (List.finRange n).map f := fun f => by
    apply List.ext_getElem <;> simp
  unfold NodeMap.encode Map.encode
  simp only [List.cons_append, List.nil_append, List.append_assoc, hfn, mapT0Table, mapT1Table,
    mapT2Table, concretePeelMap]
  congr 4
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma flatMap_cell_encode_filter_le (cells : List Cell) (p : Cell → Bool) (f : Cell → ℕ) :
    (((cells.filter p).map fun c => { c with face := f c }).flatMap Cell.encode).length ≤
      (cells.flatMap Cell.encode).length := by
  induction cells with
  | nil => simp
  | cons c cs ih =>
    simp only [List.filter_cons, List.flatMap_cons, List.length_append]
    cases p c
    · simp only [Bool.false_eq_true, ↓reduceIte]; wr_omega
    · simp only [↓reduceIte, List.map_cons, List.flatMap_cons, List.length_append,
        cell_encode_length]; wr_omega

lemma l131CollRend_encode_length_le {mG : ℕ} (R_sph : SurfaceRendition)
    (C : List (Fin R_sph.map.F)) (f_ext : Fin R_sph.map.F) (side : List ℕ)
    (vs_work : List ℕ) (edges_work : List (Fin mG)) (feNew : ℕ) :
    (l131CollRend R_sph C f_ext side vs_work edges_work feNew).encode.length ≤
      R_sph.encode.length + C.length + vs_work.length + edges_work.length + 4 := by
  rw [surfaceRendition_encode_length, surfaceRendition_encode_length]
  have hF_le : (l131CollMap R_sph.map C f_ext side).F ≤ R_sph.map.F := by
    change (keptFlagsBySide R_sph.map.toMap side).length ≤ R_sph.map.F
    simpa [keptFlagsBySide] using List.length_filter_le _ (List.finRange R_sph.map.F)
  have hΩ_le : (C.filterMap R_sph.map.lab).length ≤ C.length := List.length_filterMap_le _ _
  have hext_le : ((l131CollExtCells R_sph side).flatMap Cell.encode).length ≤
      (R_sph.cells.flatMap Cell.encode).length :=
    flatMap_cell_encode_filter_le R_sph.cells (fun c => side.getD c.face 0 == 1)
      (fun c => (oldToNewTable R_sph.map.toMap side).getD c.face 0)
  simp only [List.flatMap_cons, List.length_append, cell_encode_length, l131CollWorkCell,
    List.length_map]
  wr_omega

end

/-! ## Section 3: Concrete correctness theorem `l131CollapseConcrete_correct` -/

private lemma nodeMap_lab_of_sameVertex_c {M : NodeMap} (hM : M.IsValid) {x y : Fin M.F}
    (hsv : M.SameVertex x y) : M.lab x = M.lab y :=
  eqvGen_cls_eq M.lab (fun a b hab => by
    rcases hab with rfl | rfl
    · exact (hM.2.1 a).1.symm
    · exact (hM.2.1 a).2.symm) (Map.sameVertex_iff_eqvGen.mp hsv)

private lemma map_sameEdge_four_cases_c {M : Map} (hM : M.IsClosed) {x c : Fin M.F}
    (hse : M.SameEdge x c) :
    x = c ∨ x = M.t0 c ∨ x = M.t2 c ∨ x = M.t0 (M.t2 c) :=
  (M.sameEdge_iff hM).mp hse.symm

private lemma map_sameEdge_sameVertex_ends_c {M : Map} (hM : M.IsClosed) {x c : Fin M.F}
    (hse : M.SameEdge x c) : M.SameVertex x c ∨ M.SameVertex x (M.t0 c) := by
  rcases map_sameEdge_four_cases_c hM hse with rfl | rfl | rfl | rfl
  · exact Or.inl (M.sameVertex_refl _)
  · exact Or.inr (M.sameVertex_refl _)
  · exact Or.inl (M.sameVertex_t2 c).symm
  · exact Or.inr (by rw [hM.t0_t2]; exact (M.sameVertex_t2 (M.t0 c)).symm)

private lemma not_onCycle_of_not_mem_filterMap_c {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} (hΓ : M.toMap.IsCycle Γ)
    {u : ℕ} (hu : u ∉ Γ.filterMap M.lab) {z : Fin M.F} (hzl : M.lab z = some u) :
    ¬ M.toMap.OnCycle Γ z := by
  rintro ⟨c, hc, hse⟩
  rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
  rcases map_sameEdge_sameVertex_ends_c hM.1 hse.symm with hsv | hsv
  · have hl : M.lab (Γ[i]'hi) = some u := (nodeMap_lab_of_sameVertex_c hM hsv).symm.trans hzl
    exact hu (List.mem_filterMap.mpr ⟨Γ[i]'hi, List.getElem_mem hi, hl⟩)
  · have hmod : (i + 1) % Γ.length < Γ.length := Nat.mod_lt _ (by wr_omega)
    have hsv' : M.SameVertex z (Γ[(i + 1) % Γ.length]'hmod) := hsv.trans (hΓ.2.2.2 ⟨i, hi⟩)
    have hl : M.lab (Γ[(i + 1) % Γ.length]'hmod) = some u :=
      (nodeMap_lab_of_sameVertex_c hM hsv').symm.trans hzl
    exact hu (List.mem_filterMap.mpr ⟨Γ[(i + 1) % Γ.length]'hmod, List.getElem_mem hmod, hl⟩)

private lemma sameFaceSide_of_sameVertex_not_filterMap_c {M : NodeMap} (hM : M.IsValid)
    {Γ : List (Fin M.F)} (hΓ : M.toMap.IsCycle Γ)
    {u : ℕ} (hu : u ∉ Γ.filterMap M.lab) {z₁ z₂ : Fin M.F}
    (h1 : M.lab z₁ = some u) (h2 : M.lab z₂ = some u) :
    M.toMap.SameFaceSide Γ z₁ z₂ := by
  have heqv := Map.sameVertex_iff_eqvGen.mp (hM.2.2 z₁ z₂ u h1 h2)
  have hgen : ∀ a b : Fin M.F, Relation.EqvGen M.vStep a b →
      M.lab a = some u → M.toMap.SameFaceSide Γ a b := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      intro hxl
      rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl (Or.inr rfl))
      · exact Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, not_onCycle_of_not_mem_filterMap_c hM hΓ hu hxl⟩)
    | refl _ => intro _; exact .refl _
    | symm x y hxy ih =>
      intro hyl
      have hxl : M.lab x = some u :=
        (nodeMap_lab_of_sameVertex_c hM (Map.sameVertex_iff_eqvGen.mpr hxy)).trans hyl
      exact .symm _ _ (ih hxl)
    | trans x y z hxy _ ih1 ih2 =>
      intro hxl
      have hyl : M.lab y = some u :=
        (nodeMap_lab_of_sameVertex_c hM (Map.sameVertex_iff_eqvGen.mpr hxy)).symm.trans hxl
      exact .trans _ _ _ (ih1 hxl) (ih2 hyl)
  exact hgen z₁ z₂ heqv h1

private lemma sameFaceSide_dichotomy_c {M : Map} (hM : M.IsClosed) (hS : M.eulerChar = 2)
    {Γ : List (Fin M.F)} (hΓ : M.IsCycle Γ) {u v : Fin M.F} (hsep : ¬ M.SameFaceSide Γ u v)
    (z : Fin M.F) : M.SameFaceSide Γ u z ∨ M.SameFaceSide Γ v z := by
  rcases Map.cycle_two_sides hM hS hΓ with ⟨_, _, htwo⟩
  have hc0 : Γ[0]'hΓ.1 ∈ Γ := List.getElem_mem _
  rcases htwo _ hc0 u with hu | hu <;> rcases htwo _ hc0 v with hv | hv <;> rcases htwo _ hc0 z with hz | hz
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim
  · exact Or.inl (Relation.EqvGen.trans _ _ _ hu hz.symm)
  · exact Or.inr (Relation.EqvGen.trans _ _ _ hv hz.symm)
  · exact Or.inr (Relation.EqvGen.trans _ _ _ hv hz.symm)
  · exact Or.inl (Relation.EqvGen.trans _ _ _ hu hz.symm)
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim
  · exact (hsep (Relation.EqvGen.trans _ _ _ hu hv.symm)).elim

private lemma sameFace_eq_faceStep_or_t0_c {M : Map} (hM : M.IsClosed) (f₀ z : Fin M.F)
    (hsf : M.SameFace f₀ z) :
    ∃ n < M.faceLength f₀, z = M.faceStep^[n] f₀ ∨ z = M.t0 (M.faceStep^[n] f₀) := by
  rcases hM.sameFace_iff_orbits.mp hsf with h1 | h2
  · obtain ⟨n, hn, rfl⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit h1
    exact ⟨n, hn, Or.inl rfl⟩
  · have ht1 : M.SameFaceOrbit (M.t1 f₀) z :=
      Map.sameFaceOrbit_trans (hM.sameFaceOrbit_symm (hM.sameFaceOrbit_t0_t1 f₀)) h2
    rcases ht1 with ⟨m, hm⟩
    have hinv : M.faceStepInv^[m] f₀ = M.t1 z := by
      have := congrArg M.t1 hm
      rw [hM.faceStep_iterate_t1, hM.t1_t1] at this
      exact this
    have horb : M.SameFaceOrbit f₀ (M.t1 z) :=
      hM.sameFaceOrbit_symm ⟨m, by rw [← hinv, hM.faceStep_iterate_faceStepInv]⟩
    have horb2 : M.SameFaceOrbit f₀ (M.t0 z) :=
      Map.sameFaceOrbit_trans horb
        (hM.sameFaceOrbit_symm ⟨1, by simp [Map.faceStep, hM.t0_t0]⟩)
    obtain ⟨n, hn, hfn⟩ := hM.exists_lt_faceLength_of_sameFaceOrbit horb2
    exact ⟨n, hn, Or.inr (by rw [hfn, hM.t0_t0])⟩

private lemma filterMap_lab_length_c {M : NodeMap} (l : List (Fin M.F))
    (hl : ∀ c ∈ l, ∃ v, M.lab c = some v) :
    (l.filterMap M.lab).length = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨v, hv⟩ := hl a List.mem_cons_self
    simp only [List.filterMap_cons, hv, List.length_cons]
    exact congrArg (· + 1) (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

private lemma filterMap_lab_getElem_c {M : NodeMap} (l : List (Fin M.F))
    (hl : ∀ c ∈ l, ∃ v, M.lab c = some v) (i : ℕ) (hi : i < l.length) :
    M.lab (l[i]'hi) = some ((l.filterMap M.lab)[i]'(by rw [filterMap_lab_length_c l hl]; exact hi)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    obtain ⟨v, hv⟩ := hl a List.mem_cons_self
    cases i with
    | zero => simp [hv]
    | succ k =>
      simp only [List.getElem_cons_succ, List.filterMap_cons, hv]
      exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc)) k (Nat.lt_of_succ_lt_succ hi)

private lemma filterMap_lab_nodup_c {M : NodeMap} (hM : M.IsValid) {Γ : List (Fin M.F)}
    (hΓ : M.toMap.IsCycle Γ) (hl : ∀ c ∈ Γ, ∃ v, M.lab c = some v) :
    (Γ.filterMap M.lab).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  by_contra hne
  have hlen := filterMap_lab_length_c Γ hl
  have hi : i.1 < Γ.length := hlen ▸ i.2
  have hj : j.1 < Γ.length := hlen ▸ j.2
  have h1 := filterMap_lab_getElem_c Γ hl i.1 hi
  have h2 := filterMap_lab_getElem_c Γ hl j.1 hj
  have heq' : (Γ.filterMap M.lab)[i.1]'i.2 = (Γ.filterMap M.lab)[j.1]'j.2 := heq
  rw [heq'] at h1
  have hsv := hM.2.2 (Γ[i.1]'hi) (Γ[j.1]'hj) ((Γ.filterMap M.lab)[j.1]'j.2) h1 h2
  exact hΓ.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hne (Fin.ext (Fin.mk.inj h))) hsv

private lemma list_filter_eq_finRange_map {α : Type*} (l : List α) (p : α → Bool) :
    l.filter p = ((List.finRange l.length).filter fun i => p l[i]).map (fun i => l[i]) := by
  have hl : l = (List.finRange l.length).map (fun i => l[i]) := by
    apply List.ext_getElem <;> simp
  conv_lhs => rw [hl]
  rw [List.filter_map]; rfl

public section

set_option maxHeartbeats 400000 in
/-- **Concrete working-disk collapse theorem:** given `L131CollapsePre idx` and the `0/1` face-side
array `side` for `idx.Γ_work_sph` and `idx.f_ext`, the concrete collapsed rendition `R_coll =
l131CollRend ...` with `i₀ = ⟨0, _⟩`, cycle `Γ_coll` (matching `l131CollCycleVals`), and faces
`(f_e', f_ext')` (matching `oldToNewTable`) satisfies `L131CollapsePost idx`. -/
theorem l131CollapseConcrete_correct (idx : L131CollapseIdx) (hPre : L131CollapsePre idx)
    (side : List ℕ)
    (hside : ∀ z : Fin idx.R_sph.map.F, side.getD z.1 0 = 1 ↔
      idx.R_sph.map.toMap.SameFaceSide idx.Γ_work_sph idx.f_ext z) :
    let M := idx.R_sph.map
    let C' := M.toMap.alignCycleToSide idx.Γ_work_sph idx.f_ext
    let otn := oldToNewTable M.toMap side
    let feNew := otn.getD (M.t2 (C'[0]'(by rw [Map.alignCycleToSide_length]; exact hPre.2.2.1.1))).1 0
    let fextNew := otn.getD idx.f_ext.1 0
    let R_coll := l131CollRend idx.R_sph idx.Γ_work_sph idx.f_ext side idx.vs_work idx.edges_work feNew
    ∃ (Γ_coll : List (Fin R_coll.map.F)) (f_e' f_ext' : Fin R_coll.map.F)
      (i₀ : Fin R_coll.cells.length),
      i₀.1 = 0 ∧
      f_e'.1 = feNew ∧
      f_ext'.1 = fextNew ∧
      Γ_coll.map Fin.val = l131CollCycleVals M.toMap idx.Γ_work_sph idx.f_ext side ∧
      L131CollapsePost idx R_coll Γ_coll f_e' f_ext' i₀ := by
  intro M C' otn feNew fextNew R_coll
  obtain ⟨hR_sph, hχ, hΓ_cyc, hΓ_lab, hf_sep, hext_ord, hvs_iff, hedges_iff⟩ := hPre
  have hMv : M.IsValid := hR_sph.1
  let V_off : Finset ℕ := Finset.range idx.G.n \ idx.Z
  let Ω_work : List ℕ := idx.Γ_work_sph.filterMap M.lab
  have hΩ_len : Ω_work.length = idx.Γ_work_sph.length := filterMap_lab_length_c idx.Γ_work_sph hΓ_lab
  have hΩ_nd : Ω_work.Nodup := filterMap_lab_nodup_c hMv hΓ_cyc hΓ_lab
  have hΩ_get : ∀ i (hi : i < idx.Γ_work_sph.length),
      M.lab (idx.Γ_work_sph[i]'hi) = some (Ω_work[i]'(hΩ_len ▸ hi)) :=
    filterMap_lab_getElem_c idx.Γ_work_sph hΓ_lab
  have hΓ'_cyc := M.toMap.alignCycleToSide_isCycle hMv.1 hΓ_cyc idx.f_ext
  have hΓ'_side := M.toMap.alignCycleToSide_on_side hMv.1 hχ hΓ_cyc idx.f_ext
  have hΓ'_sfs := M.toMap.alignCycleToSide_sameFaceSide_iff idx.Γ_work_sph idx.f_ext
  have hΓ'_len : C'.length = idx.Γ_work_sph.length := M.toMap.alignCycleToSide_length idx.Γ_work_sph idx.f_ext
  have hΓ'_lab : ∀ i (hi : i < C'.length), M.lab (C'[i]'hi) = M.lab (idx.Γ_work_sph[i]'(hΓ'_len ▸ hi)) :=
    fun i hi => M.alignCycleToSide_lab hMv idx.Γ_work_sph idx.f_ext i hi
  let kept := keptFlagsBySide M.toMap side
  let M_coll := l131CollMap M idx.Γ_work_sph idx.f_ext side
  obtain ⟨e, f_e', he_val, he_symm, hfe'_val, hMc_v, hMc_χ, hMc_lab, hMc_t0, hMc_t2, hMc_sv, hMc_se,
      hMc_felen, hMc_festep, hMc_unt⟩ :=
    concretePeelMap_spec hMv hχ hΓ_cyc idx.f_ext side hside
  have hotn_eq : ∀ z ∈ kept, otn.getD z.1 0 = kept.idxOf z := oldToNewTable_getD_eq M.toMap side
  obtain ⟨_, hkept_mem0⟩ := keptFlagsBySide_spec idx.Γ_work_sph idx.f_ext side hside
  have hC0_mem : M.t2 (C'[0]'(by rw [hΓ'_len]; exact hΓ_cyc.1)) ∈ kept := by
    apply (hkept_mem0 _).mpr; right
    rw [hMv.1.t2_t2]
    exact (hΓ'_sfs _ _).mp (hΓ'_side _ (List.getElem_mem _))
  have hfeNew_eq : f_e'.1 = feNew := hfe'_val.trans (hotn_eq _ hC0_mem).symm
  let f_ext' : Fin M_coll.F := e ⟨idx.f_ext, Or.inl (.refl _)⟩
  have hfext_mem : idx.f_ext ∈ kept := (hkept_mem0 _).mpr (Or.inl (.refl _))
  have hfextNew_eq : f_ext'.1 = fextNew := (he_val ⟨idx.f_ext, Or.inl (.refl _)⟩).trans (hotn_eq _ hfext_mem).symm
  let Γ_coll : List (Fin M_coll.F) := C'.pmap (fun c hc => e ⟨c, Or.inl hc⟩) hΓ'_side
  have hΓc_len : Γ_coll.length = C'.length := List.length_pmap
  have hΓc_get : ∀ i (hi : i < C'.length),
      Γ_coll[i]'(hΓc_len ▸ hi) = e ⟨C'[i]'hi, Or.inl (hΓ'_side _ (List.getElem_mem hi))⟩ := fun i hi =>
    @List.getElem_pmap _ _ _ (fun c hc => e ⟨c, Or.inl hc⟩) C' hΓ'_side i (hΓc_len ▸ hi)
  have hΓc_vals : Γ_coll.map Fin.val = l131CollCycleVals M.toMap idx.Γ_work_sph idx.f_ext side := by
    apply List.ext_getElem
    · simp [l131CollCycleVals, hΓc_len, C']
    · intro i h1 h2
      have hi : i < C'.length := by simpa [hΓc_len] using h1
      simp only [List.getElem_map, l131CollCycleVals]
      rw [hΓc_get i hi, he_val]
      exact (hotn_eq _ ((hkept_mem0 _).mpr (Or.inl ((hΓ'_sfs _ _).mp (hΓ'_side _ (List.getElem_mem hi)))))).symm
  -- `Γ_coll` is a simple cycle in `M_coll` with the same vertex labels `Ω_work`.
  have hΓc_cyc : M_coll.toMap.IsCycle Γ_coll := by
    refine ⟨by rw [hΓc_len]; exact hΓ'_cyc.1, ?_, ?_, ?_⟩
    · intro i j hij hsv
      have hi : i.1 < C'.length := hΓc_len ▸ i.2
      have hj : j.1 < C'.length := hΓc_len ▸ j.2
      simp only [Fin.getElem_fin] at hsv
      rw [hΓc_get i.1 hi, hΓc_get j.1 hj, hMc_sv] at hsv
      exact hΓ'_cyc.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hsv
    · intro i j hij hse
      have hi : i.1 < C'.length := hΓc_len ▸ i.2
      have hj : j.1 < C'.length := hΓc_len ▸ j.2
      simp only [Fin.getElem_fin] at hse
      rw [hΓc_get i.1 hi, hΓc_get j.1 hj, hMc_se] at hse
      exact hΓ'_cyc.2.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h))) hse
    · intro i
      have hi : i.1 < C'.length := hΓc_len ▸ i.2
      have hin : (i.1 + 1) % C'.length < C'.length := Nat.mod_lt _ (by wr_omega)
      have ht0_eq : M_coll.t0 (e ⟨C'[i.1]'hi, Or.inl (hΓ'_side _ (List.getElem_mem hi))⟩) =
          e ⟨M.t0 (C'[i.1]'hi), by
            have h := hMc_t0 ⟨C'[i.1]'hi, Or.inl (hΓ'_side _ (List.getElem_mem hi))⟩
            rw [← h]; exact (e.symm _).2⟩ := by
        apply e.symm.injective; rw [e.symm_apply_apply]; exact Subtype.ext (hMc_t0 _)
      have hnext : Γ_coll[(i.1 + 1) % Γ_coll.length]'(Nat.mod_lt _ (by wr_omega)) =
          Γ_coll[(i.1 + 1) % C'.length]'(hΓc_len ▸ hin) := by
        congr 1; exact congrArg ((i.1 + 1) % ·) hΓc_len
      change M_coll.SameVertex (M_coll.t0 (Γ_coll[i.1]'i.2))
        (Γ_coll[(i.1 + 1) % Γ_coll.length]'(Nat.mod_lt _ (by wr_omega)))
      rw [hnext, hΓc_get i.1 hi, ht0_eq, hΓc_get ((i.1 + 1) % C'.length) hin, hMc_sv]
      exact hΓ'_cyc.2.2.2 ⟨i.1, hi⟩
  have hΓc_lab_eq : ∀ i (hi : i < idx.Γ_work_sph.length),
      M_coll.lab (Γ_coll[i]'(by rw [hΓc_len, hΓ'_len]; exact hi)) = M.lab (idx.Γ_work_sph[i]'hi) := by
    intro i hi
    have hi' : i < C'.length := hΓ'_len.symm ▸ hi
    rw [hΓc_get i hi', hMc_lab, hΓ'_lab i hi']
  have hΓc_lab_ex : ∀ c ∈ Γ_coll, ∃ v, M_coll.lab c = some v := by
    intro c hc
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    have hiw : i < idx.Γ_work_sph.length := by rw [hΓc_len, hΓ'_len] at hi; exact hi
    rw [hΓc_lab_eq i hiw]; exact hΓ_lab _ (List.getElem_mem hiw)
  have hΩ_coll_eq : Γ_coll.filterMap M_coll.lab = Ω_work := by
    apply List.ext_getElem
    · rw [filterMap_lab_length_c Γ_coll hΓc_lab_ex, hΩ_len, hΓc_len, hΓ'_len]
    · intro i h1 h2
      have hi : i < idx.Γ_work_sph.length := hΩ_len ▸ h2
      have hA := filterMap_lab_getElem_c Γ_coll hΓc_lab_ex i (by rw [hΓc_len, hΓ'_len]; exact hi)
      have hB := hΩ_get i hi
      rw [hΓc_lab_eq i hi, hB] at hA
      exact Option.some.inj hA.symm
  -- Face `f_e'` is the entire `f_e'`-side of `Γ_coll`.
  have hfe'_step_eq : ∀ i (hi : i < C'.length),
      M_coll.faceStep^[i] f_e' = M_coll.t2 (Γ_coll[i]'(hΓc_len ▸ hi)) := by
    intro i hi
    apply e.symm.injective; apply Subtype.ext
    rw [(hMc_festep ⟨i, hi⟩).1, hΓc_get i hi, hMc_t2]; rfl
  have hfe'_onCycle : ∀ z : Fin M_coll.F, M_coll.SameFace f_e' z → M_coll.toMap.OnCycle Γ_coll z := by
    intro z hsf
    obtain ⟨n, hn, hz⟩ := sameFace_eq_faceStep_or_t0_c hMc_v.1 f_e' z hsf
    rw [hMc_felen] at hn
    refine ⟨Γ_coll[n]'(hΓc_len ▸ hn), List.getElem_mem _, ?_⟩
    rcases hz with rfl | rfl
    · rw [hfe'_step_eq n hn]; exact M_coll.toMap.sameEdge_t2 _
    · rw [hfe'_step_eq n hn]; exact (M_coll.toMap.sameEdge_t2 _).trans (M_coll.toMap.sameEdge_t0 _)
  have hfe'_side_iff : ∀ z : Fin M_coll.F,
      M_coll.toMap.SameFaceSide Γ_coll f_e' z ↔ M_coll.SameFace f_e' z := by
    intro z
    constructor
    · intro hsf
      have hstep : ∀ a b : Fin M_coll.F,
          (M_coll.fStep a b ∨ (b = M_coll.t2 a ∧ ¬ M_coll.toMap.OnCycle Γ_coll a)) →
          (M_coll.SameFace f_e' a ↔ M_coll.SameFace f_e' b) := by
        intro a b hab
        rcases hab with (rfl | rfl) | ⟨rfl, hnot⟩
        · exact ⟨fun h => h.trans (M_coll.sameFace_t0 a), fun h => h.trans (M_coll.sameFace_t0 a).symm⟩
        · exact ⟨fun h => h.trans (M_coll.sameFace_t1 a), fun h => h.trans (M_coll.sameFace_t1 a).symm⟩
        · constructor
          · intro ha; exact (hnot (hfe'_onCycle a ha)).elim
          · intro hb
            rcases hfe'_onCycle (M_coll.t2 a) hb with ⟨c, hc, hse⟩
            exact (hnot ⟨c, hc, hse.trans (M_coll.toMap.sameEdge_t2 a).symm⟩).elim
      exact ((eqvGen_cls_eq (fun x => M_coll.SameFace f_e' x)
        (fun a b hab => propext (hstep a b hab)) hsf).to_iff).mp (M_coll.sameFace_refl f_e')
    · intro hsf
      exact (Map.sameFace_iff_eqvGen.mp hsf).mono fun _ _ h => Or.inl h
  have hf_sep' : ¬ M_coll.toMap.SameFaceSide Γ_coll f_e' f_ext' := by
    rw [hfe'_side_iff]
    exact (hMc_unt idx.f_ext (.refl _)).choose_spec.1
  have hf_ext'_side_of_not_sameFace : ∀ z : Fin M_coll.F, ¬ M_coll.SameFace f_e' z →
      M_coll.toMap.SameFaceSide Γ_coll f_ext' z := by
    intro z hne
    rcases sameFaceSide_dichotomy_c hMc_v.1 hMc_χ hΓc_cyc hf_sep' z with h1 | h2
    · exact (hne ((hfe'_side_iff z).mp h1)).elim
    · exact h2
  -- Relate `l131CollExtCells` to `extIdxs : List (Fin idx.R_sph.cells.length)`.
  have hcell_face_lt : ∀ i : Fin idx.R_sph.cells.length, idx.R_sph.cells[i].face < M.F :=
    fun i => (hR_sph.2.2.1 _ (List.getElem_mem i.2)).2.2.2.choose
  let cellFace (i : Fin idx.R_sph.cells.length) : Fin M.F := ⟨idx.R_sph.cells[i].face, hcell_face_lt i⟩
  let isExt (i : Fin idx.R_sph.cells.length) : Prop := M.toMap.SameFaceSide idx.Γ_work_sph idx.f_ext (cellFace i)
  let extIdxs : List (Fin idx.R_sph.cells.length) :=
    (List.finRange idx.R_sph.cells.length).filter fun i => side.getD idx.R_sph.cells[i].face 0 == 1
  have hextIdxs_nd : extIdxs.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have hmem_extIdxs : ∀ i, i ∈ extIdxs ↔ isExt i := fun i => by
    simp only [extIdxs, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
    exact hside (cellFace i)
  have hext_keep : ∀ i, isExt i → M.toMap.SameFaceSide C' idx.f_ext (cellFace i) :=
    fun i hi => (hΓ'_sfs _ _).mpr hi
  let extFace (i : Fin idx.R_sph.cells.length) : Fin M_coll.F :=
    if hi : isExt i then e ⟨cellFace i, (hMc_unt (cellFace i) (hext_keep i hi)).choose⟩ else f_e'
  have hextFace_eq : ∀ i (hi : isExt i),
      extFace i = e ⟨cellFace i, (hMc_unt (cellFace i) (hext_keep i hi)).choose⟩ :=
    fun i hi => dite_eq_left hi
  have hextFace_val : ∀ i (hi : isExt i),
      (extFace i).1 = otn.getD idx.R_sph.cells[i].face 0 := by
    intro i hi
    rw [hextFace_eq i hi, he_val]
    exact (hotn_eq (cellFace i) ((hkept_mem0 (cellFace i)).mpr (Or.inl hi))).symm
  have hextFace_ne_fe' : ∀ i, isExt i → ¬ M_coll.SameFace f_e' (extFace i) := fun i hi => by
    rw [hextFace_eq i hi]; exact (hMc_unt (cellFace i) (hext_keep i hi)).choose_spec.1
  have hextFace_side : ∀ i, isExt i → M_coll.toMap.SameFaceSide Γ_coll f_ext' (extFace i) :=
    fun i hi => hf_ext'_side_of_not_sameFace (extFace i) (hextFace_ne_fe' i hi)
  have hextFace_app : ∀ i, isExt i → M_coll.AppearsAround (extFace i) idx.R_sph.cells[i].ports := by
    intro i hi
    rw [hextFace_eq i hi]
    exact (hMc_unt (cellFace i) (hext_keep i hi)).choose_spec.2.2.2.2 _
      (hR_sph.2.2.1 _ (List.getElem_mem i.2)).2.2.2.choose_spec
  have hextFace_disj : ∀ ia ib, isExt ia → isExt ib → ia ≠ ib →
      ¬ M_coll.SameFace (extFace ia) (extFace ib) := by
    intro ia ib hia hib hne hsf
    rw [hextFace_eq ia hia, hextFace_eq ib hib] at hsf
    have hsfM := ((hMc_unt (cellFace ia) (hext_keep ia hia)).choose_spec.2.2.2.1 _).mp hsf
    exact hR_sph.2.2.2.1 ia ib hne (hcell_face_lt ia) (hcell_face_lt ib) hsfM
  let c_work : Cell := l131CollWorkCell Ω_work idx.vs_work idx.edges_work feNew
  let mkExtCell (i : Fin idx.R_sph.cells.length) : Cell := l131CollExtCell M.toMap side idx.R_sph.cells[i]
  have hcells_eq : R_coll.cells = c_work :: extIdxs.map mkExtCell := by
    change c_work :: l131CollExtCells idx.R_sph side = c_work :: extIdxs.map mkExtCell
    congr 1
    unfold l131CollExtCells
    rw [list_filter_eq_finRange_map idx.R_sph.cells (fun c => side.getD c.face 0 == 1), List.map_map]
    rfl
  have hcells_len : R_coll.cells.length = extIdxs.length + 1 := by
    rw [hcells_eq]; simp
  have hmkExt_face : ∀ i, isExt i → (mkExtCell i).face = (extFace i).1 :=
    fun i hi => (hextFace_val i hi).symm
  let i₀ : Fin R_coll.cells.length := ⟨0, by rw [hcells_eq]; simp⟩
  -- Helper lemmas for `R_coll.IsRenditionOff`.
  have hMc_node_M : ∀ v, M_coll.IsNode v → M.IsNode v := by
    rintro v ⟨z, hz⟩
    exact ⟨(e.symm z).1, by rw [← hMc_lab (e.symm z), e.apply_symm_apply]; exact hz⟩
  have hMc_node_of_ext : ∀ i, isExt i → ∀ v ∈ idx.R_sph.cells[i].verts, M.IsNode v → M_coll.IsNode v := by
    intro i hi v hv hnd
    have hvp : v ∈ idx.R_sph.cells[i].ports := hR_sph.2.2.2.2.2.2.2.1 _ (List.getElem_mem i.2) v hv hnd
    rcases hextFace_app i hi with ⟨f0, _, idxF, _, _, hstep⟩
    rcases List.mem_iff_getElem.mp hvp with ⟨k, hk, rfl⟩
    exact ⟨M_coll.faceStep^[idxF ⟨k, hk⟩] f0, hstep ⟨k, hk⟩⟩
  have hΩ_app_fe' : M_coll.AppearsAround f_e' Ω_work := by
    refine ⟨f_e', M_coll.sameFace_refl f_e', fun i => i.1, fun _ _ h => h, ?_, ?_⟩
    · intro i; rw [hMc_felen, hΓ'_len, ← hΩ_len]; exact i.2
    · intro i
      have hi' : i.1 < C'.length := by rw [hΓ'_len, ← hΩ_len]; exact i.2
      rw [(hMc_festep ⟨i.1, hi'⟩).2, Fin.getElem_fin, hΓ'_lab i.1 hi']
      exact hΩ_get i.1 (hΓ'_len ▸ hi')
  have hΩ_sub_vs : ∀ v ∈ Ω_work, v ∈ idx.vs_work := by
    intro v hv
    rcases List.mem_filterMap.mp hv with ⟨c, hc, hcl⟩
    refine (hvs_iff v).mpr ⟨hR_sph.2.1 v ⟨c, hcl⟩, Or.inl ⟨c, hcl, ?_⟩⟩
    rcases sameFaceSide_dichotomy_c hMv.1 hχ hΓ_cyc hf_sep c with h1 | h2
    · exact Or.inl h1
    · right
      rcases Map.cycle_two_sides hMv.1 hχ hΓ_cyc with ⟨_, _, hcov⟩
      rcases hcov c hc idx.f_e with ha | hb
      · exact (hf_sep (Relation.EqvGen.trans _ _ _ ha h2.symm)).elim
      · exact hb
  have hMc_node_in_vs_mem_Ω : ∀ v ∈ idx.vs_work, M_coll.IsNode v → v ∈ Ω_work := by
    intro v hvs ⟨z, hz⟩
    by_contra hnotΩ
    have hz_lab : M.lab (e.symm z).1 = some v := by
      rw [← hMc_lab (e.symm z), e.apply_symm_apply]; exact hz
    have hz_notOn : ¬ M.toMap.OnCycle idx.Γ_work_sph (e.symm z).1 :=
      not_onCycle_of_not_mem_filterMap_c hMv hΓ_cyc hnotΩ hz_lab
    have hz_ext : M.toMap.SameFaceSide idx.Γ_work_sph idx.f_ext (e.symm z).1 := by
      rcases (e.symm z).2 with h1 | h2
      · exact (hΓ'_sfs _ _).mp h1
      · exact Relation.EqvGen.trans _ _ _ ((hΓ'_sfs _ _).mp h2)
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hz_notOn⟩)))
    have hall_ext : ∀ w : Fin M.F, M.lab w = some v → M.toMap.SameFaceSide idx.Γ_work_sph idx.f_ext w :=
      fun w hwl => Relation.EqvGen.trans _ _ _ hz_ext
        (sameFaceSide_of_sameVertex_not_filterMap_c hMv hΓ_cyc hnotΩ hz_lab hwl)
    rcases ((hvs_iff v).mp hvs).2 with ⟨w, hwl, hw_fe⟩ | ⟨c, hc_mem, hc_f, hc_fe, hv_c⟩
    · have hw_notOn : ¬ M.toMap.OnCycle idx.Γ_work_sph w :=
        not_onCycle_of_not_mem_filterMap_c hMv hΓ_cyc hnotΩ hwl
      have hw_fe' : M.toMap.SameFaceSide idx.Γ_work_sph idx.f_e w := by
        rcases hw_fe with h1 | h2
        · exact h1
        · exact Relation.EqvGen.trans _ _ _ h2
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, hw_notOn⟩)))
      exact hf_sep (Relation.EqvGen.trans _ _ _ hw_fe' (hall_ext w hwl).symm)
    · have hv_port : v ∈ c.ports := hR_sph.2.2.2.2.2.2.2.1 c hc_mem v hv_c ⟨(e.symm z).1, hz_lab⟩
      rcases (hR_sph.2.2.1 c hc_mem).2.2.2 with ⟨hc_f2, f0, hf0, idxF, _, _, hstep⟩
      rcases List.mem_iff_getElem.mp hv_port with ⟨k, hk, hk_eq⟩
      let w := M.faceStep^[idxF ⟨k, hk⟩] f0
      have hwl : M.lab w = some v := hk_eq ▸ hstep ⟨k, hk⟩
      have hsf_cw : M.SameFace ⟨c.face, hc_f⟩ w :=
        (show (⟨c.face, hc_f⟩ : Fin M.F) = ⟨c.face, hc_f2⟩ from rfl) ▸
          hf0.trans (M.sameFace_faceStep_iterate f0 (idxF ⟨k, hk⟩))
      have hw_fe : M.toMap.SameFaceSide idx.Γ_work_sph idx.f_e w :=
        Relation.EqvGen.trans _ _ _ hc_fe ((Map.sameFace_iff_eqvGen.mp hsf_cw).mono fun _ _ h => Or.inl h)
      exact hf_sep (Relation.EqvGen.trans _ _ _ hw_fe (hall_ext w hwl).symm)
  -- Verify `R_coll.IsRenditionOff idx.G idx.Z`.
  have hR_coll : R_coll.IsRenditionOff idx.G idx.Z := by
    refine ⟨hMc_v, fun v hv => hR_sph.2.1 v (hMc_node_M v hv), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [hcells_eq] at hc
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨i, hi_mem, rfl⟩
      · have hcw_face : c_work.face = f_e'.1 := hfeNew_eq.symm
        refine ⟨hΩ_nd, hΩ_sub_vs, fun v hv => ((hvs_iff v).mp hv).1, hcw_face.symm ▸ f_e'.2, ?_⟩
        have hfin : (⟨c_work.face, hcw_face.symm ▸ f_e'.2⟩ : Fin M_coll.F) = f_e' := Fin.ext hcw_face
        rw [hfin]; exact hΩ_app_fe'
      · have hi := (hmem_extIdxs i).mp hi_mem
        have hcp := hR_sph.2.2.1 _ (List.getElem_mem i.2)
        have hfm := hmkExt_face i hi
        refine ⟨hcp.1, hcp.2.1, hcp.2.2.1, hfm ▸ (extFace i).2, ?_⟩
        have hfin : (⟨(mkExtCell i).face, hfm ▸ (extFace i).2⟩ : Fin M_coll.F) = extFace i := Fin.ext hfm
        rw [hfin]; exact hextFace_app i hi
    · intro a b hab ha hb hsf
      have ha_lt : a.1 < extIdxs.length + 1 := hcells_len ▸ a.2
      have hb_lt : b.1 < extIdxs.length + 1 := hcells_len ▸ b.2
      cases ha0 : a.1 with
      | zero =>
        cases hb0 : b.1 with
        | zero => exact hab (Fin.ext (ha0.trans hb0.symm))
        | succ kb =>
          have hkb : kb < extIdxs.length := by wr_omega
          have hfa : (⟨R_coll.cells[a].face, ha⟩ : Fin M_coll.F) = f_e' := by
            apply Fin.ext
            have : R_coll.cells[a].face = c_work.face := by
              change (R_coll.cells[a.1]'a.2).face = _; simp [hcells_eq, ha0]
            exact this.trans hfeNew_eq.symm
          have hfb : (⟨R_coll.cells[b].face, hb⟩ : Fin M_coll.F) = extFace (extIdxs[kb]'hkb) := by
            apply Fin.ext
            have : R_coll.cells[b].face = (mkExtCell (extIdxs[kb]'hkb)).face := by
              change (R_coll.cells[b.1]'b.2).face = _; simp [hcells_eq, hb0]
            exact this.trans (hmkExt_face _ ((hmem_extIdxs _).mp (List.getElem_mem hkb)))
          rw [hfa, hfb] at hsf
          exact hextFace_ne_fe' _ ((hmem_extIdxs _).mp (List.getElem_mem hkb)) hsf
      | succ ka =>
        have hka : ka < extIdxs.length := by wr_omega
        have hfa : (⟨R_coll.cells[a].face, ha⟩ : Fin M_coll.F) = extFace (extIdxs[ka]'hka) := by
          apply Fin.ext
          have : R_coll.cells[a].face = (mkExtCell (extIdxs[ka]'hka)).face := by
            change (R_coll.cells[a.1]'a.2).face = _; simp [hcells_eq, ha0]
          exact this.trans (hmkExt_face _ ((hmem_extIdxs _).mp (List.getElem_mem hka)))
        cases hb0 : b.1 with
        | zero =>
          have hfb : (⟨R_coll.cells[b].face, hb⟩ : Fin M_coll.F) = f_e' := by
            apply Fin.ext
            have : R_coll.cells[b].face = c_work.face := by
              change (R_coll.cells[b.1]'b.2).face = _; simp [hcells_eq, hb0]
            exact this.trans hfeNew_eq.symm
          rw [hfa, hfb] at hsf
          exact hextFace_ne_fe' _ ((hmem_extIdxs _).mp (List.getElem_mem hka)) hsf.symm
        | succ kb =>
          have hkb : kb < extIdxs.length := by wr_omega
          have hfb : (⟨R_coll.cells[b].face, hb⟩ : Fin M_coll.F) = extFace (extIdxs[kb]'hkb) := by
            apply Fin.ext
            have : R_coll.cells[b].face = (mkExtCell (extIdxs[kb]'hkb)).face := by
              change (R_coll.cells[b.1]'b.2).face = _; simp [hcells_eq, hb0]
            exact this.trans (hmkExt_face _ ((hmem_extIdxs _).mp (List.getElem_mem hkb)))
          have hne_i : extIdxs[ka]'hka ≠ extIdxs[kb]'hkb := fun h =>
            hab (Fin.ext (by rw [ha0, hb0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hextIdxs_nd).mp h)))
          rw [hfa, hfb] at hsf
          exact hextFace_disj _ _ ((hmem_extIdxs _).mp (List.getElem_mem hka))
            ((hmem_extIdxs _).mp (List.getElem_mem hkb)) hne_i hsf
    · intro c hc j hj
      rw [hcells_eq] at hc; simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨i, _, rfl⟩
      · rcases List.mem_map.mp hj with ⟨eG, heG, rfl⟩
        obtain ⟨c', hc'_mem, hc'_f, hc'_fe, he_in⟩ := (hedges_iff eG).mp heG
        obtain ⟨_, h1, h2⟩ := hR_sph.2.2.2.2.1 c' hc'_mem eG.1 he_in
        have h1_off := (hR_sph.2.2.1 c' hc'_mem).2.2.1 _ h1
        have h2_off := (hR_sph.2.2.1 c' hc'_mem).2.2.1 _ h2
        exact ⟨eG.2, (hvs_iff _).mpr ⟨h1_off, Or.inr ⟨c', hc'_mem, hc'_f, hc'_fe, h1⟩⟩,
          (hvs_iff _).mpr ⟨h2_off, Or.inr ⟨c', hc'_mem, hc'_f, hc'_fe, h2⟩⟩⟩
      · exact hR_sph.2.2.2.2.1 _ (List.getElem_mem i.2) j hj
    · intro eG h1off h2off
      obtain ⟨i, he_i, huniq⟩ := hR_sph.2.2.2.2.2.1 eG h1off h2off
      have hlen : R_coll.cells.length = extIdxs.length + 1 := by rw [hcells_eq]; simp
      rcases sameFaceSide_dichotomy_c hMv.1 hχ hΓ_cyc hf_sep (cellFace i) with hfe | hfex
      · refine ⟨⟨0, by wr_omega⟩, by
            change eG.1 ∈ (R_coll.cells[0]'(by wr_omega)).edges
            simp only [hcells_eq, List.getElem_cons_zero, c_work, l131CollWorkCell]
            exact List.mem_map.mpr ⟨eG, (hedges_iff eG).mpr
              ⟨idx.R_sph.cells[i], List.getElem_mem i.2, hcell_face_lt i, hfe, he_i⟩, rfl⟩, ?_⟩
        intro a' ha'
        cases ha0 : a'.1 with
        | zero => exact Fin.ext ha0
        | succ k' =>
          have hk' : k' < extIdxs.length := by have := a'.2; wr_omega
          have he_k' : eG.1 ∈ idx.R_sph.cells[extIdxs[k']'hk'].edges := by
            have : eG.1 ∈ (R_coll.cells[a'.1]'a'.2).edges := ha'
            simpa [hcells_eq, ha0, mkExtCell, l131CollExtCell] using this
          have hi_eq : extIdxs[k']'hk' = i := huniq _ he_k'
          have h_ext : isExt i := hi_eq ▸ (hmem_extIdxs _).mp (List.getElem_mem hk')
          exact (hf_sep (Relation.EqvGen.trans _ _ _ hfe h_ext.symm)).elim
      · have hi_mem : i ∈ extIdxs := (hmem_extIdxs i).mpr hfex
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hi_mem
        refine ⟨⟨k + 1, by wr_omega⟩, by
            change eG.1 ∈ (R_coll.cells[k + 1]'(by wr_omega)).edges
            simpa [hcells_eq, hkeq, mkExtCell, l131CollExtCell] using he_i, ?_⟩
        intro a' ha'
        cases ha0 : a'.1 with
        | zero =>
          have h0 : eG.1 ∈ c_work.edges := by
            have : eG.1 ∈ (R_coll.cells[a'.1]'a'.2).edges := ha'
            simpa [hcells_eq, ha0] using this
          rcases List.mem_map.mp h0 with ⟨eG', heG', heq⟩
          have heG_eq : eG' = eG := Fin.ext heq; subst heG_eq
          obtain ⟨c', hc'_mem, hc'_f, hc'_fe, he_c'⟩ := (hedges_iff eG').mp heG'
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'_mem
          have hji : (⟨j, hj⟩ : Fin idx.R_sph.cells.length) = i := huniq ⟨j, hj⟩ he_c'
          subst hji
          exact (hf_sep (Relation.EqvGen.trans _ _ _ hc'_fe hfex.symm)).elim
        | succ k' =>
          have hk' : k' < extIdxs.length := by have := a'.2; wr_omega
          have he_k' : eG.1 ∈ idx.R_sph.cells[extIdxs[k']'hk'].edges := by
            have : eG.1 ∈ (R_coll.cells[a'.1]'a'.2).edges := ha'
            simpa [hcells_eq, ha0, mkExtCell, l131CollExtCell] using this
          have hi_eq : extIdxs[k']'hk' = extIdxs[k]'hk := (huniq _ he_k').trans hkeq.symm
          exact Fin.ext (by rw [ha0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hextIdxs_nd).mp hi_eq))
    · intro v hv
      rcases hR_sph.2.2.2.2.2.2.1 v hv with ⟨z, hz⟩ | ⟨c, hc_mem, hv_c⟩
      · rcases sameFaceSide_dichotomy_c hMv.1 hχ hΓ_cyc hf_sep z with hfe | hfex
        · exact Or.inr ⟨c_work, by rw [hcells_eq]; exact List.mem_cons_self ..,
            (hvs_iff v).mpr ⟨hv, Or.inl ⟨z, hz, Or.inl hfe⟩⟩⟩
        · exact Or.inl ⟨e ⟨z, Or.inl ((hΓ'_sfs _ _).mpr hfex)⟩, (hMc_lab _).trans hz⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_mem
        rcases sameFaceSide_dichotomy_c hMv.1 hχ hΓ_cyc hf_sep (cellFace ⟨i, hi⟩) with hfe | hfex
        · exact Or.inr ⟨c_work, by rw [hcells_eq]; exact List.mem_cons_self ..,
            (hvs_iff v).mpr ⟨hv, Or.inr ⟨idx.R_sph.cells[i]'hi, List.getElem_mem hi, hcell_face_lt ⟨i, hi⟩, hfe, hv_c⟩⟩⟩
        · exact Or.inr ⟨mkExtCell ⟨i, hi⟩,
            by rw [hcells_eq]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, hi⟩, (hmem_extIdxs ⟨i, hi⟩).mpr hfex, rfl⟩), hv_c⟩
    · intro c hc v hv hnd
      rw [hcells_eq] at hc; simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨i, _, rfl⟩
      · exact hMc_node_in_vs_mem_Ω v hv hnd
      · exact hR_sph.2.2.2.2.2.2.2.1 _ (List.getElem_mem i.2) v hv (hMc_node_M v hnd)
    · intro a b hab v hva hvb
      have ha_lt : a.1 < extIdxs.length + 1 := hcells_len ▸ a.2
      have hb_lt : b.1 < extIdxs.length + 1 := hcells_len ▸ b.2
      have hshared_work_ext : ∀ (i : Fin idx.R_sph.cells.length), isExt i →
          v ∈ idx.vs_work → v ∈ idx.R_sph.cells[i].verts → M_coll.IsNode v := by
        intro i hi hvw hvi
        apply hMc_node_of_ext i hi v hvi
        rcases ((hvs_iff v).mp hvw).2 with ⟨z, hz, _⟩ | ⟨c', hc'_mem, hc'_f, hc'_fe, hvc'⟩
        · exact ⟨z, hz⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'_mem
          have hne : (⟨j, hj⟩ : Fin idx.R_sph.cells.length) ≠ i := fun h => by
            subst h; exact hf_sep (Relation.EqvGen.trans _ _ _ hc'_fe hi.symm)
          exact hR_sph.2.2.2.2.2.2.2.2 ⟨j, hj⟩ i hne v hvc' hvi
      cases ha0 : a.1 with
      | zero =>
        cases hb0 : b.1 with
        | zero => exact (hab (Fin.ext (ha0.trans hb0.symm))).elim
        | succ kb =>
          have hkb : kb < extIdxs.length := by wr_omega
          exact hshared_work_ext (extIdxs[kb]'hkb) ((hmem_extIdxs _).mp (List.getElem_mem hkb))
            (by have : v ∈ (R_coll.cells[a.1]'a.2).verts := hva; simpa [hcells_eq, ha0, c_work, l131CollWorkCell] using this)
            (by have : v ∈ (R_coll.cells[b.1]'b.2).verts := hvb; simpa [hcells_eq, hb0, mkExtCell, l131CollExtCell] using this)
      | succ ka =>
        have hka : ka < extIdxs.length := by wr_omega
        cases hb0 : b.1 with
        | zero =>
          exact hshared_work_ext (extIdxs[ka]'hka) ((hmem_extIdxs _).mp (List.getElem_mem hka))
            (by have : v ∈ (R_coll.cells[b.1]'b.2).verts := hvb; simpa [hcells_eq, hb0, c_work, l131CollWorkCell] using this)
            (by have : v ∈ (R_coll.cells[a.1]'a.2).verts := hva; simpa [hcells_eq, ha0, mkExtCell, l131CollExtCell] using this)
        | succ kb =>
          have hkb : kb < extIdxs.length := by wr_omega
          have hne_i : extIdxs[ka]'hka ≠ extIdxs[kb]'hkb := fun h =>
            hab (Fin.ext (by rw [ha0, hb0]; exact congrArg (· + 1) ((List.Nodup.getElem_inj_iff hextIdxs_nd).mp h)))
          have hva' : v ∈ idx.R_sph.cells[extIdxs[ka]'hka].verts := by
            have : v ∈ (R_coll.cells[a.1]'a.2).verts := hva; simpa [hcells_eq, ha0, mkExtCell, l131CollExtCell] using this
          have hvb' : v ∈ idx.R_sph.cells[extIdxs[kb]'hkb].verts := by
            have : v ∈ (R_coll.cells[b.1]'b.2).verts := hvb; simpa [hcells_eq, hb0, mkExtCell, l131CollExtCell] using this
          exact hMc_node_of_ext (extIdxs[ka]'hka) ((hmem_extIdxs _).mp (List.getElem_mem hka)) v hva'
            (hR_sph.2.2.2.2.2.2.2.2 _ _ hne_i v hva' hvb')
  refine ⟨Γ_coll, f_e', f_ext', i₀, rfl, hfeNew_eq, hfextNew_eq, hΓc_vals,
    hR_coll, hMc_χ, hΓc_cyc, hΩ_coll_eq, hf_sep', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hcf hsf
    rw [hcells_eq] at hc; simp only [List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨i, hi_mem, rfl⟩
    · have hcw_face : c_work.face = f_e'.1 := hfeNew_eq.symm
      have hfe_eq : (⟨c_work.face, hcf⟩ : Fin M_coll.F) = f_e' := Fin.ext hcw_face
      rw [hfe_eq] at hsf; exact (hf_sep' hsf.symm).elim
    · have hord := hext_ord idx.R_sph.cells[i] (List.getElem_mem i.2) (hcell_face_lt i) ((hmem_extIdxs i).mp hi_mem)
      simpa only [Cell.IsOrdinary, mkExtCell, l131CollExtCell] using hord
  · intro c hc hcf hsf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have h_ext : isExt ⟨i, hi⟩ := hsf
    have hfm := hmkExt_face ⟨i, hi⟩ h_ext
    refine ⟨mkExtCell ⟨i, hi⟩,
      by rw [hcells_eq]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, hi⟩, (hmem_extIdxs ⟨i, hi⟩).mpr h_ext, rfl⟩),
      hfm ▸ (extFace ⟨i, hi⟩).2, ?_, rfl⟩
    have hfin : (⟨(mkExtCell ⟨i, hi⟩).face, hfm ▸ (extFace ⟨i, hi⟩).2⟩ : Fin M_coll.F) = extFace ⟨i, hi⟩ := Fin.ext hfm
    rw [hfin]; exact hextFace_side ⟨i, hi⟩ h_ext
  · change (R_coll.cells[0]'i₀.2).face = f_e'.1
    simpa [hcells_eq, c_work, l131CollWorkCell] using hfeNew_eq.symm
  · change (R_coll.cells[0]'i₀.2).ports = Γ_coll.filterMap M_coll.lab
    simpa [hcells_eq, c_work, l131CollWorkCell] using hΩ_coll_eq.symm
  · intro v
    change v ∈ (R_coll.cells[0]'i₀.2).verts ↔ v ∈ idx.vs_work
    simp [hcells_eq, c_work, l131CollWorkCell]
  · intro j
    change j ∈ (R_coll.cells[0]'i₀.2).edges ↔ ∃ e ∈ idx.edges_work, e.1 = j
    simp [hcells_eq, c_work, l131CollWorkCell]
  · intro i hi
    cases hi0 : i.1 with
    | zero => exact (hi (Fin.ext hi0)).elim
    | succ k =>
      have hk : k < extIdxs.length := by have := i.2; wr_omega
      have hface_eq : R_coll.cells[i].face = (extFace (extIdxs[k]'hk)).1 := by
        have h1 : R_coll.cells[i].face = (mkExtCell (extIdxs[k]'hk)).face := by
          change (R_coll.cells[i.1]'i.2).face = _; simp [hcells_eq, hi0]
        exact h1.trans (hmkExt_face _ ((hmem_extIdxs _).mp (List.getElem_mem hk)))
      refine ⟨hface_eq ▸ (extFace (extIdxs[k]'hk)).2, ?_⟩
      change M_coll.toMap.SameFaceSide Γ_coll f_ext' ⟨R_coll.cells[i].face, hface_eq ▸ (extFace (extIdxs[k]'hk)).2⟩
      have hfin : (⟨R_coll.cells[i].face, hface_eq ▸ (extFace (extIdxs[k]'hk)).2⟩ : Fin M_coll.F) =
          extFace (extIdxs[k]'hk) := Fin.ext hface_eq
      rw [hfin]
      exact hextFace_side (extIdxs[k]'hk) ((hmem_extIdxs _).mp (List.getElem_mem hk))

end

end MinorDecomp.Wall
