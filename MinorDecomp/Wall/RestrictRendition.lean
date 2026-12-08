module

public import MinorDecomp.Nest.Claim10A
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import MinorDecomp.Wram.FastArithHook

/-!
# Edge-subset restrictions of societies, cylindrical renditions, and traced maps

Given a society `S`, a cylindrical rendition `R` of `S`, a `TracedMap S R`, and a decidable edge
predicate `keep : Fin S.graph.m → Bool`, deleting the edges outside `keep` keeps the sphere map
`R.map`, the refined map `T.map`, the outer and center flags, and every cell's terminals, vertices,
and face unchanged. Consequently:

* `restrictSociety S keep`, `restrictRendition S R keep`, and `restrictTracedMap S R T keep` form
  a valid cylindrical rendition and traced map.
* Any grounded cycle `C` avoiding `R.center` whose edges satisfy `keep` lifts to a grounded cycle
  `C'` with the exact same `fullTrace` in `T.map` and the exact same `innerSubgraph.verts`,
  `outerSubgraph.verts`, and `closedInnerSubgraph.verts`.
* Any sub-nest and any orthogonal radial path whose edges satisfy `keep` lift verbatim to the
  restricted traced map, and any path in `restrictSociety S keep` projects back to `S.graph` with
  identical vertex list and every edge satisfying `keep`.
-/

namespace MinorDecomp

namespace Wall

@[expose] public section

/-- The list of edge indices of `S.graph` retained by `keep`. -/
def keptEdges (S : Society) (keep : Fin S.graph.m → Bool) : List (Fin S.graph.m) :=
  (List.finRange S.graph.m).filter keep

/-- Restrict `S` to the edges satisfying `keep`, preserving vertex count `S.graph.n` and `S.sites`. -/
def restrictSociety (S : Society) (keep : Fin S.graph.m → Bool) : Society where
  graph :=
    { n := S.graph.n
      edges := (keptEdges S keep).map S.graph.edge }
  sites := S.sites

/-- Restrict a cell's edge list to the reindexed edges of `restrictSociety S keep`, preserving
`ports`, `verts`, and `face`. -/
def restrictCell (S : Society) (keep : Fin S.graph.m → Bool) (c : Cell) : Cell where
  ports := c.ports
  verts := c.verts
  edges :=
    let ks := keptEdges S keep
    ((List.finRange ks.length).filter (fun idx => decide ((ks[idx.1]'idx.2).1 ∈ c.edges))).map Fin.val
  face := c.face

/-- Restrict a rendition `R` to `restrictSociety S keep`, keeping `R.map`, `R.outer`, `R.center`,
and every cell's `ports`, `verts`, and `face` verbatim. -/
def restrictRendition (S : Society) (R : Rendition) (keep : Fin S.graph.m → Bool) : Rendition where
  map := R.map
  outer := R.outer
  cells := R.cells.map (restrictCell S keep)
  center := R.center

/-- Transport `arcChoice` across `restrictRendition` (same number of cells). -/
def restrictArcChoice (S : Society) (R : Rendition) (keep : Fin S.graph.m → Bool)
    (arcChoice : Fin R.cells.length → Bool) :
    Fin (restrictRendition S R keep).cells.length → Bool :=
  fun i => arcChoice ⟨i.1, by simpa [restrictRendition] using i.2⟩

/-- Transport `CellRefinement` across any cell with identical `ports`, preserving `faceA`, `faceB`,
and `chord` definitionally. -/
def castCellRefinement {M : NodeMap} {c₁ c₂ : Cell} (hp : c₁.ports = c₂.ports)
    (cr : CellRefinement M c₁) : CellRefinement M c₂ where
  faceA := cr.faceA
  faceB := cr.faceB
  chord := cr.chord
  faceB_eq_of_ne_two := fun h => cr.faceB_eq_of_ne_two (hp ▸ h)
  faceA_ne_faceB_of_two := fun h => cr.faceA_ne_faceB_of_two (hp ▸ h)
  port_in_faceA := fun p h => cr.port_in_faceA p (hp ▸ h)
  port_in_faceB := fun p h => cr.port_in_faceB p (hp ▸ h)
  chord_lab := fun a ha b hb => cr.chord_lab a (hp ▸ ha) b (hp ▸ hb)
  chord_t0 := fun a ha b hb => cr.chord_t0 a (hp ▸ ha) b (hp ▸ hb)
  chord_sameFace_faceA := fun a ha b hb => cr.chord_sameFace_faceA a (hp ▸ ha) b (hp ▸ hb)
  chord_t2_faceB_of_two := fun h2 a ha b hb => cr.chord_t2_faceB_of_two (hp ▸ h2) a (hp ▸ ha) b (hp ▸ hb)
  chord_sameEdge_iff := fun a ha b hb hab a' ha' b' hb' =>
    cr.chord_sameEdge_iff a (hp ▸ ha) b (hp ▸ hb) hab a' (hp ▸ ha') b' (hp ▸ hb')
  tri_boundary := fun h3 z hz => by
    obtain ⟨a, ha, b, hb, hab, hse⟩ := cr.tri_boundary (hp ▸ h3) z hz
    exact ⟨a, hp ▸ ha, b, hp ▸ hb, hab, hse⟩
  tri_t2_ne := fun h3 a ha b hb => cr.tri_t2_ne (hp ▸ h3) a (hp ▸ ha) b (hp ▸ hb)

/-- Restrict a `TracedMap S R` to `restrictSociety S keep` and `restrictRendition S R keep`,
keeping the underlying sphere map `T.map` verbatim. -/
def restrictTracedMap (S : Society) (R : Rendition) (T : TracedMap S R)
    (keep : Fin S.graph.m → Bool) :
    TracedMap (restrictSociety S keep) (restrictRendition S R keep) where
  map := T.map
  valid := T.valid
  sphere := T.sphere
  hF := T.hF
  lab_old := T.lab_old
  isNode_iff := T.isNode_iff
  outerFlag := T.outerFlag
  outer_appears := T.outer_appears
  centerFlag := T.centerFlag
  center_appears := fun h => by
    have h' : R.center < R.cells.length := by simpa [restrictRendition] using h
    have hm : R.center < (R.cells.map (restrictCell S keep)).length := h
    have hcell : (restrictRendition S R keep).cells[R.center]'h = restrictCell S keep (R.cells[R.center]'h') :=
      List.getElem_map (f := restrictCell S keep) (l := R.cells) (i := R.center) (h := hm)
    change T.map.AppearsAround T.centerFlag ((restrictRendition S R keep).cells[R.center]'h).ports
    rw [hcell]
    exact T.center_appears h'
  outer_ne_center := T.outer_ne_center
  cellData := fun i hi =>
    have hi' : i.1 < R.cells.length := by simpa [restrictRendition] using i.2
    have hm : i.1 < (R.cells.map (restrictCell S keep)).length := i.2
    castCellRefinement
      (c₁ := R.cells[i.1]'hi') (c₂ := (restrictRendition S R keep).cells[i])
      (congrArg Cell.ports (List.getElem_map (f := restrictCell S keep) (l := R.cells) (i := i.1) (h := hm))).symm
      (T.cellData ⟨i.1, hi'⟩ hi)
  cell_ne_outer := fun i hi =>
    T.cell_ne_outer ⟨i.1, by simpa [restrictRendition] using i.2⟩ hi
  cell_ne_center := fun i hi =>
    T.cell_ne_center ⟨i.1, by simpa [restrictRendition] using i.2⟩ hi
  cells_face_disjoint := fun i j hi hj hne =>
    T.cells_face_disjoint ⟨i.1, by simpa [restrictRendition] using i.2⟩
      ⟨j.1, by simpa [restrictRendition] using j.2⟩ hi hj
      (fun h => hne (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h)))
  chords_disjoint_cells := fun i j hi hj hne a ha b hb hab a' ha' b' hb' hab' => by
    have hi' : i.1 < R.cells.length := by simpa [restrictRendition] using i.2
    have hj' : j.1 < R.cells.length := by simpa [restrictRendition] using j.2
    have hmi : i.1 < (R.cells.map (restrictCell S keep)).length := i.2
    have hmj : j.1 < (R.cells.map (restrictCell S keep)).length := j.2
    have hpi : (restrictRendition S R keep).cells[i].ports = (R.cells[i.1]'hi').ports :=
      (congrArg Cell.ports (List.getElem_map (f := restrictCell S keep) (l := R.cells) (i := i.1) (h := hmi))).trans rfl
    have hpj : (restrictRendition S R keep).cells[j].ports = (R.cells[j.1]'hj').ports :=
      (congrArg Cell.ports (List.getElem_map (f := restrictCell S keep) (l := R.cells) (i := j.1) (h := hmj))).trans rfl
    exact T.chords_disjoint_cells ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hi hj
      (fun h => hne (Fin.ext (congrArg (Fin.val (n := R.cells.length)) h)))
      a (hpi ▸ ha) b (hpi ▸ hb) hab a' (hpj ▸ ha') b' (hpj ▸ hb') hab'

end

public section

lemma restrictSociety_m (S : Society) (keep : Fin S.graph.m → Bool) :
    (restrictSociety S keep).graph.m = (keptEdges S keep).length :=
  List.length_map _

lemma restrictSociety_edge (S : Society) (keep : Fin S.graph.m → Bool)
    (j : Fin (restrictSociety S keep).graph.m) :
    (restrictSociety S keep).graph.edge j =
      S.graph.edge ((keptEdges S keep)[j.1]'(Nat.lt_of_lt_of_eq j.2 (restrictSociety_m S keep))) := by
  have hm : j.1 < ((keptEdges S keep).map S.graph.edge).length := j.2
  exact List.getElem_map (f := S.graph.edge) (l := keptEdges S keep) (i := j.1) (h := hm)

lemma restrictSociety_isValid {S : Society} (hS : S.IsValid) (keep : Fin S.graph.m → Bool) :
    (restrictSociety S keep).IsValid := by
  refine ⟨?_, hS.2.1, hS.2.2⟩
  intro e he
  simp only [restrictSociety, List.mem_map] at he
  rcases he with ⟨j, _, rfl⟩
  exact hS.1 _ (List.getElem_mem j.2)

lemma keptEdges_nodup (S : Society) (keep : Fin S.graph.m → Bool) :
    (keptEdges S keep).Nodup :=
  (List.nodup_finRange S.graph.m).filter _

lemma mem_keptEdges_iff {S : Society} {keep : Fin S.graph.m → Bool} (j : Fin S.graph.m) :
    j ∈ keptEdges S keep ↔ keep j = true := by
  simp [keptEdges]

lemma mem_restrictCell_edges_iff {S : Society} {keep : Fin S.graph.m → Bool} {c : Cell} (idx : ℕ) :
    idx ∈ (restrictCell S keep c).edges ↔
      ∃ h : idx < (keptEdges S keep).length, ((keptEdges S keep)[idx]'h).1 ∈ c.edges := by
  simp only [restrictCell, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, hk⟩, hmem, rfl⟩; exact ⟨hk, hmem⟩
  · rintro ⟨hk, hmem⟩; exact ⟨⟨idx, hk⟩, hmem, rfl⟩

lemma restrictRendition_cell_eq (S : Society) (R : Rendition) (keep : Fin S.graph.m → Bool)
    (i : Fin (restrictRendition S R keep).cells.length) :
    (restrictRendition S R keep).cells[i] =
      restrictCell S keep (R.cells[i.1]'(by simpa [restrictRendition] using i.2)) := by
  have hm : i.1 < (R.cells.map (restrictCell S keep)).length := i.2
  exact List.getElem_map (f := restrictCell S keep) (l := R.cells) (i := i.1) (h := hm)

lemma restrictRendition_isRendition {S : Society} {R : Rendition} (hR : R.IsRendition S)
    (keep : Fin S.graph.m → Bool) :
    (restrictRendition S R keep).IsRendition (restrictSociety S keep) := by
  refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [restrictRendition, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩
    exact hR.2.2.2.2.1 c₀ hc₀
  · intro c hc
    simp only [restrictRendition, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩
    exact hR.2.2.2.2.2.1 c₀ hc₀
  · intro i j hne hi hj
    have hi' : i.1 < R.cells.length := by simpa [restrictRendition] using i.2
    have hj' : j.1 < R.cells.length := by simpa [restrictRendition] using j.2
    have hfi : (restrictRendition S R keep).cells[i].face = (R.cells[i.1]'hi').face := by
      rw [restrictRendition_cell_eq]; rfl
    have hfj : (restrictRendition S R keep).cells[j].face = (R.cells[j.1]'hj').face := by
      rw [restrictRendition_cell_eq]; rfl
    have hsf := hR.2.2.2.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩
      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)))
      (hfi ▸ hi) (hfj ▸ hj)
    intro hbad
    have hcong : ∀ {a₁ a₂ b₁ b₂ : Fin R.map.F}, a₁.1 = a₂.1 → b₁.1 = b₂.1 →
        R.map.SameFace a₁ b₁ → R.map.SameFace a₂ b₂ := by
      intro a₁ a₂ b₁ b₂ ha hb h
      have : a₁ = a₂ := Fin.ext ha; have : b₁ = b₂ := Fin.ext hb; subst_vars; exact h
    exact hsf (hcong hfi hfj hbad)
  · intro c hc idx hidx
    simp only [restrictRendition, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩
    obtain ⟨hidx_lt, hmem_c₀⟩ := (mem_restrictCell_edges_iff idx).mp hidx
    have hm : idx < (restrictSociety S keep).graph.m := Nat.lt_of_lt_of_eq hidx_lt (restrictSociety_m S keep).symm
    refine ⟨hm, ?_⟩
    rw [restrictSociety_edge]
    obtain ⟨h_orig, h1, h2⟩ := hR.2.2.2.2.2.2.2.1 c₀ hc₀ _ hmem_c₀
    exact ⟨h1, h2⟩
  · intro idx hidx
    have hidx_lt : idx < (keptEdges S keep).length := Nat.lt_of_lt_of_eq hidx (restrictSociety_m S keep)
    let orig := (keptEdges S keep)[idx]'hidx_lt
    obtain ⟨i, hi_mem, hi_uniq⟩ := hR.2.2.2.2.2.2.2.2.1 orig.1 orig.2
    refine ⟨⟨i.1, by simp [restrictRendition]⟩, ?_, ?_⟩
    · rw [restrictRendition_cell_eq]
      exact (mem_restrictCell_edges_iff idx).mpr ⟨hidx_lt, hi_mem⟩
    · intro i' hi'
      rw [restrictRendition_cell_eq] at hi'
      obtain ⟨_, hmem'⟩ := (mem_restrictCell_edges_iff idx).mp hi'
      have hi'_lt : i'.1 < R.cells.length := by simpa [restrictRendition] using i'.2
      exact Fin.ext (by have := congrArg Fin.val (hi_uniq ⟨i'.1, hi'_lt⟩ hmem'); exact this)
  · intro v hv
    rcases hR.2.2.2.2.2.2.2.2.2.1 v hv with hnode | ⟨c₀, hc₀, hvc₀⟩
    · exact Or.inl hnode
    · exact Or.inr ⟨restrictCell S keep c₀, List.mem_map_of_mem hc₀, hvc₀⟩
  · intro c hc v hv hnode
    simp only [restrictRendition, List.mem_map] at hc
    rcases hc with ⟨c₀, hc₀, rfl⟩
    exact hR.2.2.2.2.2.2.2.2.2.2.1 c₀ hc₀ v hv hnode
  · intro i j hne v hvi hvj
    have hi' : i.1 < R.cells.length := by simpa [restrictRendition] using i.2
    have hj' : j.1 < R.cells.length := by simpa [restrictRendition] using j.2
    rw [restrictRendition_cell_eq] at hvi hvj
    exact hR.2.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩
      (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this))) v hvi hvj

lemma restrictRendition_isCylindrical {S : Society} {R : Rendition} (hCyl : R.IsCylindrical)
    (keep : Fin S.graph.m → Bool) :
    (restrictRendition S R keep).IsCylindrical := by
  refine ⟨by simpa [restrictRendition] using hCyl.1, fun i hi => ?_⟩
  have hi' : i.1 < R.cells.length := by simpa [restrictRendition] using i.2
  rw [restrictRendition_cell_eq]
  exact hCyl.2 ⟨i.1, hi'⟩ hi

/-- Find the index in `(restrictSociety S keep).graph` corresponding to an edge `j : Fin S.graph.m`
satisfying `keep j = true`. -/
lemma exists_restrictEdge {S : Society} {keep : Fin S.graph.m → Bool}
    (j : Fin S.graph.m) (hj : keep j = true) :
    ∃ idx : Fin (restrictSociety S keep).graph.m,
      (keptEdges S keep)[idx.1]'(Nat.lt_of_lt_of_eq idx.2 (restrictSociety_m S keep)) = j ∧
      (restrictSociety S keep).graph.edge idx = S.graph.edge j := by
  have hmem : j ∈ keptEdges S keep := (mem_keptEdges_iff j).mpr hj
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hgk⟩
  refine ⟨⟨k, Nat.lt_of_lt_of_eq hk (restrictSociety_m S keep).symm⟩, hgk, ?_⟩
  rw [restrictSociety_edge]; exact congrArg S.graph.edge hgk

/-- Lift a `Path` in `S.graph` whose edges all satisfy `keep` to a `Path` in
`(restrictSociety S keep).graph` with identical `.verts`, `.first`, `.last`, `.inner`. -/
lemma liftPath_restrict {S : Society} {keep : Fin S.graph.m → Bool} {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hkeep : ∀ (i : Fin P.edges.length), keep ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ = true) :
    ∃ P' : Path,
      P'.IsPathIn (restrictSociety S keep).graph
        {v | v < (restrictSociety S keep).graph.n}
        {e | e < (restrictSociety S keep).graph.m} ∧
      P'.verts = P.verts ∧ P'.first = P.first ∧ P'.last = P.last ∧ P'.inner = P.inner ∧
      P'.edges.length = P.edges.length ∧
      ∀ (i : Fin P.edges.length),
        ∃ hlen : i.1 < P'.edges.length,
        ∃ h : P'.edges[i.1]'hlen < (keptEdges S keep).length,
          ((keptEdges S keep)[P'.edges[i.1]'hlen]'h).1 = P.edges[i] := by
  classical
  have hstep : ∀ i : Fin P.edges.length,
      ∃ idx : Fin (restrictSociety S keep).graph.m,
        (keptEdges S keep)[idx.1]'(Nat.lt_of_lt_of_eq idx.2 (restrictSociety_m S keep)) = ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ ∧
        (restrictSociety S keep).graph.edge idx = S.graph.edge ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ :=
    fun i => exists_restrictEdge ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ (hkeep i)
  let P' : Path := ⟨P.verts, List.ofFn fun i : Fin P.edges.length => (hstep i).choose.1⟩
  refine ⟨P', ⟨hP.1, hP.2.1, by simp [P', hP.2.2.1], hP.2.2.2.1, ?_⟩, rfl, rfl, rfl, rfl, by simp [P'], ?_⟩
  · intro ⟨i, hi⟩
    have hi' : i < P.edges.length := by simpa [P'] using hi
    have hget : P'.edges[i]'hi = (hstep ⟨i, hi'⟩).choose.1 := by simp [P']
    have hlt := (hstep ⟨i, hi'⟩).choose.2
    refine ⟨hget ▸ hlt, hget ▸ hlt, ?_⟩
    have hge : (restrictSociety S keep).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩ =
        (restrictSociety S keep).graph.edge (hstep ⟨i, hi'⟩).choose := by congr 1; exact Fin.ext hget
    change Joins ((restrictSociety S keep).graph.edge ⟨P'.edges[i]'hi, hget ▸ hlt⟩)
      (P.verts.getD i 0) (P.verts.getD (i + 1) 0)
    rw [hge, (hstep ⟨i, hi'⟩).choose_spec.2]
    exact (hP.2.2.2.2 ⟨i, hi'⟩).2.2
  · intro i
    have hlen : i.1 < P'.edges.length := by simp [P']
    have hget : P'.edges[i.1]'hlen = (hstep i).choose.1 := by simp [P']
    have hlt : (hstep i).choose.1 < (keptEdges S keep).length :=
      Nat.lt_of_lt_of_eq (hstep i).choose.2 (restrictSociety_m S keep)
    refine ⟨hlen, hget ▸ hlt, ?_⟩
    have h1 := (hstep i).choose_spec.1
    have h2 : (keptEdges S keep)[P'.edges[i.1]'hlen]'(hget ▸ hlt) =
        (keptEdges S keep)[(hstep i).choose.1]'hlt := by congr 1
    rw [h2, h1]

/-- Project any `Path` in `(restrictSociety S keep).graph` back to `S.graph` with identical vertex
list and every edge `e ∈ P.edges` satisfying `∃ h, keep ⟨e, h⟩ = true`. -/
lemma projectPath_restrict_simple {S : Society} {keep : Fin S.graph.m → Bool} {P' : Path}
    (hP' : P'.IsPathIn (restrictSociety S keep).graph
      {v | v < (restrictSociety S keep).graph.n}
      {e | e < (restrictSociety S keep).graph.m}) :
    ∃ P : Path,
      P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      P.verts = P'.verts ∧ P.first = P'.first ∧ P.last = P'.last ∧ P.inner = P'.inner ∧
      ∀ e ∈ P.edges, ∃ h : e < S.graph.m, keep ⟨e, h⟩ = true := by
  let P : Path :=
    ⟨P'.verts,
     List.ofFn fun i : Fin P'.edges.length =>
       ((keptEdges S keep)[P'.edges[i]]'(Nat.lt_of_lt_of_eq (hP'.2.2.2.2 i).1 (restrictSociety_m S keep))).1⟩
  refine ⟨P, ⟨hP'.1, hP'.2.1, by simp [P, hP'.2.2.1], hP'.2.2.2.1, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
  · intro ⟨i, hi⟩
    have hi' : i < P'.edges.length := by simpa [P] using hi
    have hk : P'.edges[i]'hi' < (keptEdges S keep).length :=
      Nat.lt_of_lt_of_eq (hP'.2.2.2.2 ⟨i, hi'⟩).1 (restrictSociety_m S keep)
    have hget : P.edges[i]'hi = ((keptEdges S keep)[P'.edges[i]'hi']'hk).1 := by simp [P]
    have hlt : P.edges[i]'hi < S.graph.m := hget ▸ ((keptEdges S keep)[P'.edges[i]'hi']'hk).2
    refine ⟨hlt, hlt, ?_⟩
    have hjo := (hP'.2.2.2.2 ⟨i, hi'⟩).2.2
    rw [restrictSociety_edge] at hjo
    have hge : S.graph.edge ⟨P.edges[i]'hi, hlt⟩ = S.graph.edge ((keptEdges S keep)[P'.edges[i]'hi']'hk) := by
      congr 1; exact Fin.ext hget
    change Joins (S.graph.edge ⟨P.edges[i]'hi, hlt⟩) (P'.verts.getD i 0) (P'.verts.getD (i + 1) 0)
    rwa [hge]
  · intro e he
    simp only [P, List.mem_ofFn] at he
    rcases he with ⟨i, rfl⟩
    have hk : P'.edges[i] < (keptEdges S keep).length :=
      Nat.lt_of_lt_of_eq (hP'.2.2.2.2 i).1 (restrictSociety_m S keep)
    exact ⟨((keptEdges S keep)[P'.edges[i]]'hk).2, (mem_keptEdges_iff _).mp (List.getElem_mem hk)⟩

/-- Lift a grounded cycle `C` avoiding `R.center` whose edges all satisfy `keep` to a grounded
cycle `C'` in `restrictSociety S keep` / `restrictRendition S R keep`, preserving `.verts`, cell
ownership, and `fullTrace`. -/
lemma liftCycle_restrict {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (keep : Fin S.graph.m → Bool) {C : Cycle}
    (hG : Rendition.IsGrounded S R C) (hAv : Rendition.AvoidsCenter R C)
    (hkeep : ∀ (i : Fin C.edges.length), keep ⟨C.edges[i], hG.1.edge_lt i⟩ = true) :
    let S' := restrictSociety S keep
    let R' := restrictRendition S R keep
    let T' := restrictTracedMap S R T keep
    let hR' := restrictRendition_isRendition hR keep
    ∃ C' : Cycle,
      C'.verts = C.verts ∧
      C'.edges.length = C.edges.length ∧
      (∀ (i : Fin C.edges.length),
        ∃ hlen : i.1 < C'.edges.length,
        ∃ h : C'.edges[i.1]'hlen < (keptEdges S keep).length,
          ((keptEdges S keep)[C'.edges[i.1]'hlen]'h).1 = C.edges[i]) ∧
      ∃ (hG' : Rendition.IsGrounded S' R' C') (hAv' : Rendition.AvoidsCenter R' C'),
        T'.fullTrace hR' hG' hAv' = T.fullTrace hR hG hAv := by
  classical
  intro S' R' T' hR'
  have hstep : ∀ i : Fin C.edges.length,
      ∃ idx : Fin S'.graph.m,
        (keptEdges S keep)[idx.1]'(Nat.lt_of_lt_of_eq idx.2 (restrictSociety_m S keep)) = ⟨C.edges[i], hG.1.edge_lt i⟩ ∧
        S'.graph.edge idx = S.graph.edge ⟨C.edges[i], hG.1.edge_lt i⟩ :=
    fun i => exists_restrictEdge ⟨C.edges[i], hG.1.edge_lt i⟩ (hkeep i)
  let C' : Cycle := ⟨C.verts, List.ofFn fun i : Fin C.edges.length => (hstep i).choose.1⟩
  have hC'_len : C'.edges.length = C.edges.length := by simp [C']
  have hC'_get : ∀ i : Fin C.edges.length,
      ∃ hlen : i.1 < C'.edges.length,
      ∃ h : C'.edges[i.1]'hlen < (keptEdges S keep).length,
        ((keptEdges S keep)[C'.edges[i.1]'hlen]'h).1 = C.edges[i] := by
    intro i
    have hlen : i.1 < C'.edges.length := by rw [hC'_len]; exact i.2
    have hget : C'.edges[i.1]'hlen = (hstep i).choose.1 := by simp [C']
    have hlt : (hstep i).choose.1 < (keptEdges S keep).length :=
      Nat.lt_of_lt_of_eq (hstep i).choose.2 (restrictSociety_m S keep)
    refine ⟨hlen, hget ▸ hlt, ?_⟩
    have h1 := (hstep i).choose_spec.1
    have h2 : (keptEdges S keep)[C'.edges[i.1]'hlen]'(hget ▸ hlt) =
        (keptEdges S keep)[(hstep i).choose.1]'hlt := by congr 1
    rw [h2, h1]
  have hC'_cyc : C'.IsCycleIn S'.graph := by
    refine ⟨hG.1.1, by simp [C', hG.1.2.1], hG.1.2.2.1, ?_, hG.1.2.2.2.2.1, ?_⟩
    · rw [show C'.edges = _ from rfl, List.nodup_ofFn]
      intro a b hab
      have h1 := (hstep a).choose_spec.1
      have h2 := (hstep b).choose_spec.1
      have hkeq : (keptEdges S keep)[(hstep a).choose.1]'(Nat.lt_of_lt_of_eq (hstep a).choose.2 (restrictSociety_m S keep)) =
          (keptEdges S keep)[(hstep b).choose.1]'(Nat.lt_of_lt_of_eq (hstep b).choose.2 (restrictSociety_m S keep)) := by
        congr 1
      have heeq : C.edges[a] = C.edges[b] := congrArg Fin.val (h1.symm.trans (hkeq.trans h2))
      exact Fin.ext ((hG.1.2.2.2.1.getElem_inj_iff).mp heeq)
    · intro ⟨i, hi⟩
      have hi' : i < C.edges.length := by simpa [C'] using hi
      have hget : C'.edges[i]'hi = (hstep ⟨i, hi'⟩).choose.1 := by simp [C']
      have hlt := (hstep ⟨i, hi'⟩).choose.2
      refine ⟨hget ▸ hlt, ?_⟩
      have hge : S'.graph.edge ⟨C'.edges[i]'hi, hget ▸ hlt⟩ = S'.graph.edge (hstep ⟨i, hi'⟩).choose := by
        congr 1; exact Fin.ext hget
      change Joins (S'.graph.edge ⟨C'.edges[i]'hi, hget ▸ hlt⟩)
        (C.verts.getD i 0) (C.verts.getD ((i + 1) % C.verts.length) 0)
      rw [hge, (hstep ⟨i, hi'⟩).choose_spec.2]
      exact (hG.1.2.2.2.2.2 ⟨i, hi'⟩).choose_spec
  have hG' : Rendition.IsGrounded S' R' C' := by
    refine ⟨hC'_cyc, ?_, ?_⟩
    · intro e he c hc hec
      simp only [C', List.mem_ofFn] at he
      rcases he with ⟨i, rfl⟩
      simp only [R', restrictRendition, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩
      obtain ⟨h_lt, hmem_c₀⟩ := (mem_restrictCell_edges_iff _).mp hec
      have heq := (hstep i).choose_spec.1
      have hce : C.edges[i] ∈ c₀.edges := by
        have : ((keptEdges S keep)[(hstep i).choose.1]'h_lt).1 = C.edges[i] := congrArg Fin.val heq
        rwa [this] at hmem_c₀
      exact hG.2.1 _ (List.getElem_mem i.2) c₀ hc₀ hce
    · rcases hG.2.2 with ⟨i₁, i₂, hne, ⟨e₁, he1, hi1⟩, ⟨e₂, he2, hi2⟩⟩
      rcases List.mem_iff_getElem.mp he1 with ⟨k₁, hk1, rfl⟩
      rcases List.mem_iff_getElem.mp he2 with ⟨k₂, hk2, rfl⟩
      refine ⟨⟨i₁.1, by simp [R', restrictRendition]⟩, ⟨i₂.1, by simp [R', restrictRendition]⟩,
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this)),
        ⟨(hstep ⟨k₁, hk1⟩).choose.1, List.mem_ofFn.mpr ⟨⟨k₁, hk1⟩, rfl⟩, ?_⟩,
        ⟨(hstep ⟨k₂, hk2⟩).choose.1, List.mem_ofFn.mpr ⟨⟨k₂, hk2⟩, rfl⟩, ?_⟩⟩
      · rw [restrictRendition_cell_eq]
        refine (mem_restrictCell_edges_iff _).mpr
          ⟨Nat.lt_of_lt_of_eq (hstep ⟨k₁, hk1⟩).choose.2 (restrictSociety_m S keep), ?_⟩
        rw [congrArg Fin.val (hstep ⟨k₁, hk1⟩).choose_spec.1]; exact hi1
      · rw [restrictRendition_cell_eq]
        refine (mem_restrictCell_edges_iff _).mpr
          ⟨Nat.lt_of_lt_of_eq (hstep ⟨k₂, hk2⟩).choose.2 (restrictSociety_m S keep), ?_⟩
        rw [congrArg Fin.val (hstep ⟨k₂, hk2⟩).choose_spec.1]; exact hi2
  have hAv' : Rendition.AvoidsCenter R' C' := by
    intro h e he hec
    have h' : R.center < R.cells.length := by simpa [R', restrictRendition] using h
    simp only [C', List.mem_ofFn] at he
    rcases he with ⟨i, rfl⟩
    have hce : R'.cells[R'.center]'h = restrictCell S keep (R.cells[R.center]'h') :=
      restrictRendition_cell_eq S R keep ⟨R'.center, h⟩
    rw [hce] at hec
    obtain ⟨_, hmem⟩ := (mem_restrictCell_edges_iff _).mp hec
    rw [congrArg Fin.val (hstep i).choose_spec.1] at hmem
    exact hAv h' _ (List.getElem_mem i.2) hmem
  have hcell_eq : ∀ t : ℕ, (Rendition.cycleCellAt hR' hG'.1 t).1 = (Rendition.cycleCellAt hR hG.1 t).1 := by
    intro t
    let idx' : Fin C'.edges.length := ⟨t % C'.verts.length, by rw [hG'.1.2.1]; exact Nat.mod_lt _ hG'.1.1⟩
    let idx : Fin C.edges.length := ⟨t % C.verts.length, by rw [hG.1.2.1]; exact Nat.mod_lt _ hG.1.1⟩
    let c' := Rendition.cycleCellAt hR' hG'.1 t
    have hm' : C'.edges[idx'] ∈ R'.cells[c'].edges :=
      (hR'.2.2.2.2.2.2.2.2.1 (C'.edges[idx']) (hG'.1.2.2.2.2.2 idx').choose).choose_spec.1
    have hc'_lt : c'.1 < R.cells.length := by simpa [R', restrictRendition] using c'.2
    rw [restrictRendition_cell_eq] at hm'
    obtain ⟨hlt', hmem_orig⟩ := (mem_restrictCell_edges_iff _).mp hm'
    have hget_c' : C'.edges[idx'] = (hstep idx).choose.1 := by simp [C', idx', idx]
    have horig_eq : ((keptEdges S keep)[C'.edges[idx']]'hlt').1 = C.edges[idx] := by
      have h1 := (hstep idx).choose_spec.1
      have h2 : (keptEdges S keep)[C'.edges[idx']]'hlt' =
          (keptEdges S keep)[(hstep idx).choose.1]'(Nat.lt_of_lt_of_eq (hstep idx).choose.2 (restrictSociety_m S keep)) := by
        congr 1
      rw [h2, h1]
    rw [horig_eq] at hmem_orig
    have huniq := (hR.2.2.2.2.2.2.2.2.1 (C.edges[idx]) (hG.1.2.2.2.2.2 idx).choose).choose_spec.2
    exact congrArg Fin.val (huniq ⟨c'.1, hc'_lt⟩ hmem_orig)
  have hft : T'.fullTrace hR' hG' hAv' = T.fullTrace hR hG hAv := by
    unfold TracedMap.fullTrace
    dsimp only [T', restrictTracedMap, castCellRefinement]
    congr 1; funext idx
    have hchord_congr : ∀ {i₁ i₂ : Fin R.cells.length} (hi₁ : i₁.1 ≠ R.center) (hi₂ : i₂.1 ≠ R.center),
        i₁.1 = i₂.1 → ∀ a b, (T.cellData i₁ hi₁).chord a b = (T.cellData i₂ hi₂).chord a b := by
      intro i₁ i₂ hi₁ hi₂ h a b; have : i₁ = i₂ := Fin.ext h; subst this; rfl
    exact hchord_congr _ _ (hcell_eq _) _ _
  exact ⟨C', rfl, hC'_len, hC'_get, hG', hAv', hft⟩

lemma restrictTracedMap_shrunkFace_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (keep : Fin S.graph.m → Bool) (arcChoice : Fin R.cells.length → Bool)
    (i : Fin (restrictRendition S R keep).cells.length) :
    (restrictTracedMap S R T keep).shrunkFace (restrictArcChoice S R keep arcChoice) i =
      T.shrunkFace arcChoice ⟨i.1, by simpa [restrictRendition] using i.2⟩ :=
  rfl

lemma restrictTracedMap_inner_verts_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (keep : Fin S.graph.m → Bool) (arcChoice : Fin R.cells.length → Bool)
    (Γ : List (Fin T.map.F)) :
    ((restrictTracedMap S R T keep).innerSubgraph (restrictArcChoice S R keep arcChoice) Γ).verts =
      (T.innerSubgraph arcChoice Γ).verts := by
  ext v
  simp only [TracedMap.innerSubgraph, Set.mem_union, Set.mem_ofPred_eq]
  have hcells : (∃ i : Fin (restrictRendition S R keep).cells.length,
      (restrictTracedMap S R T keep).onDiskSide Γ
        ((restrictTracedMap S R T keep).shrunkFace (restrictArcChoice S R keep arcChoice) i) ∧
      v ∈ (restrictRendition S R keep).cells[i].verts) ↔
      (∃ i : Fin R.cells.length, T.onDiskSide Γ (T.shrunkFace arcChoice i) ∧ v ∈ R.cells[i].verts) := by
    constructor
    · rintro ⟨i, hs, hv⟩
      have hi' : i.1 < R.cells.length := by simpa [restrictRendition] using i.2
      rw [restrictTracedMap_shrunkFace_eq] at hs
      rw [restrictRendition_cell_eq] at hv
      exact ⟨⟨i.1, hi'⟩, hs, hv⟩
    · rintro ⟨i, hs, hv⟩
      let i' : Fin (restrictRendition S R keep).cells.length := ⟨i.1, by simp [restrictRendition]⟩
      refine ⟨i', ?_, ?_⟩
      · rw [restrictTracedMap_shrunkFace_eq]; exact hs
      · rw [restrictRendition_cell_eq]; exact hv
  exact or_congr (or_congr Iff.rfl hcells) Iff.rfl

lemma restrictTracedMap_closedInner_verts_eq {S : Society} {R : Rendition} (T : TracedMap S R)
    (keep : Fin S.graph.m → Bool) (arcChoice : Fin R.cells.length → Bool)
    (Γ : List (Fin T.map.F)) {C C' : Cycle} (hV : C'.verts = C.verts) :
    ((restrictTracedMap S R T keep).closedInnerSubgraph (restrictArcChoice S R keep arcChoice) Γ C').verts =
      (T.closedInnerSubgraph arcChoice Γ C).verts := by
  simp only [TracedMap.closedInnerSubgraph, Subgraph.union, Cycle.toSubgraph, hV,
    restrictTracedMap_inner_verts_eq]

/-- Lift a sub-nest `m ↦ C (shift m)` (`shift : Fin s' → Fin s` strictly monotone) whose cycle
edges all satisfy `keep` to a nest in `restrictTracedMap S R T keep`. -/
lemma restrictTracedMap_isNest {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (keep : Fin S.graph.m → Bool)
    {s s' : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (shift : Fin s' → Fin s) (hshift : StrictMono shift)
    (hkeep : ∀ (m : Fin s') (i : Fin (C (shift m)).edges.length),
      keep ⟨(C (shift m)).edges[i], (hN.grounded (shift m)).1.edge_lt i⟩ = true) :
    let _S' := restrictSociety S keep
    let _R' := restrictRendition S R keep
    let T' := restrictTracedMap S R T keep
    let hR' := restrictRendition_isRendition hR keep
    ∃ (C' : Fin s' → Cycle) (hN' : T'.IsNest hR' C'),
      (∀ m : Fin s', (C' m).verts = (C (shift m)).verts) ∧
      (∀ (m : Fin s') (i : Fin (C (shift m)).edges.length),
        ∃ hlen : i.1 < (C' m).edges.length,
        ∃ h : (C' m).edges[i.1]'hlen < (keptEdges S keep).length,
          ((keptEdges S keep)[(C' m).edges[i.1]'hlen]'h).1 = (C (shift m)).edges[i]) ∧
      (∀ m : Fin s',
        T'.fullTrace hR' (hN'.grounded m) (hN'.avoids_center m) =
          T.fullTrace hR (hN.grounded (shift m)) (hN.avoids_center (shift m))) := by
  classical
  intro _S' _R' T' hR'
  have hlift := fun m : Fin s' =>
    liftCycle_restrict T hR keep (hN.grounded (shift m)) (hN.avoids_center (shift m)) (hkeep m)
  let C' : Fin s' → Cycle := fun m => (hlift m).choose
  have hV : ∀ m, (C' m).verts = (C (shift m)).verts := fun m => (hlift m).choose_spec.1
  have hE : ∀ m (i : Fin (C (shift m)).edges.length),
      ∃ hlen : i.1 < (C' m).edges.length,
      ∃ h : (C' m).edges[i.1]'hlen < (keptEdges S keep).length,
        ((keptEdges S keep)[(C' m).edges[i.1]'hlen]'h).1 = (C (shift m)).edges[i] :=
    fun m => (hlift m).choose_spec.2.2.1
  have hG' : ∀ m, Rendition.IsGrounded (restrictSociety S keep) (restrictRendition S R keep) (C' m) :=
    fun m => (hlift m).choose_spec.2.2.2.choose
  have hAv' : ∀ m, Rendition.AvoidsCenter (restrictRendition S R keep) (C' m) :=
    fun m => (hlift m).choose_spec.2.2.2.choose_spec.choose
  have hft : ∀ m, T'.fullTrace hR' (hG' m) (hAv' m) =
      T.fullTrace hR (hN.grounded (shift m)) (hN.avoids_center (shift m)) :=
    fun m => (hlift m).choose_spec.2.2.2.choose_spec.choose_spec
  have hN' : T'.IsNest hR' C' :=
    { grounded := hG'
      avoids_center := hAv'
      disjoint := fun i j hne => by
        rw [show {v | v ∈ (C' i).verts} = {v | v ∈ (C (shift i)).verts} by simp [hV i],
            show {v | v ∈ (C' j).verts} = {v | v ∈ (C (shift j)).verts} by simp [hV j]]
        exact hN.disjoint (shift i) (shift j) (hshift.injective.ne hne)
      separates := fun i => by rw [hft i]; exact hN.separates (shift i)
      nested := fun i j hij c hc => by
        rw [hft i] at hc; rw [hft j]; exact hN.nested (shift i) (shift j) (hshift hij) c hc }
  exact ⟨C', hN', hV, hE, hft⟩

/-- Lift an orthogonal radial path `P` (with respect to the shifted sub-nest `C ∘ shift`) whose
edges all satisfy `keep` to an orthogonal radial path `P'` in `restrictTracedMap S R T keep`. -/
lemma restrictTracedMap_isOrthogonal {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (keep : Fin S.graph.m → Bool) (arcChoice : Fin R.cells.length → Bool)
    {s s' : ℕ} (hs' : 0 < s') {C : Fin s → Cycle} (hN : T.IsNest hR C)
    (shift : Fin s' → Fin s) {C' : Fin s' → Cycle}
    (hN' : (restrictTracedMap S R T keep).IsNest (restrictRendition_isRendition hR keep) C')
    (hV : ∀ m : Fin s', (C' m).verts = (C (shift m)).verts)
    (hE : ∀ (m : Fin s') (i : Fin (C (shift m)).edges.length),
      ∃ hlen : i.1 < (C' m).edges.length,
      ∃ h : (C' m).edges[i.1]'hlen < (keptEdges S keep).length,
        ((keptEdges S keep)[(C' m).edges[i.1]'hlen]'h).1 = (C (shift m)).edges[i])
    (hft : ∀ m : Fin s',
      (restrictTracedMap S R T keep).fullTrace (restrictRendition_isRendition hR keep)
          (hN'.grounded m) (hN'.avoids_center m) =
        T.fullTrace hR (hN.grounded (shift m)) (hN.avoids_center (shift m)))
    {P : Path}
    (hP : P.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hP_first : P.first ∈ S.sites)
    (hP_last : P.last ∈ (T.innerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded (shift ⟨0, hs'⟩)) (hN.avoids_center (shift ⟨0, hs'⟩)))).verts)
    (hP_inner : ∀ v ∈ P.inner, v ∉ S.sites)
    (hP_orth : ∀ m : Fin s', IsOrthogonalToCycle P (C (shift m)))
    (hkeep : ∀ i : Fin P.edges.length, keep ⟨P.edges[i], (hP.2.2.2.2 i).1⟩ = true) :
    ∃ P' : Path,
      P'.verts = P.verts ∧ P'.first = P.first ∧ P'.last = P.last ∧
      (restrictTracedMap S R T keep).IsOrthogonal (restrictArcChoice S R keep arcChoice) hs'
        (fun m => (restrictTracedMap S R T keep).fullTrace (restrictRendition_isRendition hR keep)
          (hN'.grounded m) (hN'.avoids_center m)) C' P' := by
  obtain ⟨P', hP'p, hP'v, hP'f, hP'l, hP'in, hP'elen, hP'e⟩ := liftPath_restrict hP hkeep
  refine ⟨P', hP'v, hP'f, hP'l, ⟨hP'p, hP'f ▸ hP_first, ?_, hP'in ▸ hP_inner⟩, fun m => ?_⟩
  · dsimp only
    rw [hP'l, hft ⟨0, hs'⟩, restrictTracedMap_inner_verts_eq]; exact hP_last
  · obtain ⟨a₀, a₁, ha01, ha1lt, hVo, hEo⟩ := hP_orth m
    refine ⟨a₀, a₁, ha01, hP'v.symm ▸ ha1lt, ?_, ?_⟩
    · intro k
      have hk' : k.1 < P.verts.length := hP'v ▸ k.2
      have hgv : P'.verts[k] = P.verts[k.1]'hk' := by
        have hcong : ∀ {l₁ l₂ : List ℕ} (h : l₁ = l₂) (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length),
            l₁[i]'h1 = l₂[i]'h2 := by rintro _ _ rfl _ _ _; rfl
        exact hcong hP'v k.1 k.2 hk'
      rw [hgv, hV m]; exact hVo ⟨k.1, hk'⟩
    · intro k
      have hk' : k.1 < P.edges.length := hP'elen ▸ k.2
      obtain ⟨_, hkp, heq_p⟩ := hP'e ⟨k.1, hk'⟩
      rw [← hEo ⟨k.1, hk'⟩]
      have hlen_cm : (C' m).edges.length = (C (shift m)).edges.length := by
        rw [(hN'.grounded m).1.2.1, hV m, ← (hN.grounded (shift m)).1.2.1]
      constructor
      · intro hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hgj⟩
        have hj' : j < (C (shift m)).edges.length := hlen_cm ▸ hj
        obtain ⟨_, hkc, heq_c⟩ := hE m ⟨j, hj'⟩
        have hidx_eq : P'.edges[k.1]'k.2 = (C' m).edges[j]'hj := hgj.symm
        have hkeq : (keptEdges S keep)[P'.edges[k.1]'k.2]'hkp = (keptEdges S keep)[(C' m).edges[j]'hj]'hkc := by
          congr 1
        have heq_orig : P.edges[k.1]'hk' = (C (shift m)).edges[j]'hj' :=
          heq_p.symm.trans ((congrArg Fin.val hkeq).trans heq_c)
        change P.edges[k.1]'hk' ∈ (C (shift m)).edges
        rw [heq_orig]; exact List.getElem_mem hj'
      · intro hmem
        rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hgj⟩
        obtain ⟨hj', hkc, heq_c⟩ := hE m ⟨j, hj⟩
        have hfin_eq : (keptEdges S keep)[P'.edges[k.1]'k.2]'hkp = (keptEdges S keep)[(C' m).edges[j]'hj']'hkc :=
          Fin.ext (heq_p.trans (hgj.symm.trans heq_c.symm))
        have hidx_eq : P'.edges[k.1]'k.2 = (C' m).edges[j]'hj' :=
          ((keptEdges_nodup S keep).getElem_inj_iff).mp hfin_eq
        rw [show P'.edges[k] = (C' m).edges[j]'hj' from hidx_eq]
        exact List.getElem_mem hj'

end

end Wall

end MinorDecomp
