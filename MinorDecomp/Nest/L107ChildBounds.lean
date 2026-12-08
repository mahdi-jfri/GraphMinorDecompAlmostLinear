module

public import MinorDecomp.Nest.L107ChildSphereMath
public import MinorDecomp.Nest.L107ChildPeelLabN
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Encoding Layout and Linear Size Bounds for Lemma 10.7 Children (`L107ChildBounds`)

Pure mathematical lemmas (all kind-generic for every `κ : BandKind`) supporting the Word-RAM
child-cylinder program (`l107ChildCylWords`) and planar children driver (`l107ChildMain`):

1. `encParts` structural assembly and part-length dominance bounds.
2. Exact part-index formulas for `BandSphere.parts` and `BandSphereData.parts` (for arbitrary
   `κ : BandKind`).
3. Linear size bounds on `S.graph.n`, `S.graph.m`, `B.M.F`, `B.cells.length`, radial path lengths,
   sphere cell/ref/cycle/trace sums, and the complete output length of `encodeCylinder` for
   `(d.l107ChildOf hmq hA o).some`.
4. Exact `List.range` / `List.map` formulas for `d.childRay` vertices and edges.
-/

namespace MinorDecomp

public section

/-! ## 1. `encParts` assembly and length bounds -/

private theorem getD_ofFn' {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem partStarts_snoc (base : ℕ) (xs : List (List ℕ)) (y : List ℕ) :
    partStarts base (xs ++ [y]) =
      partStarts base xs ++ [base + (xs.map List.length).sum + y.length] := by
  induction xs generalizing base with
  | nil => simp [partStarts]
  | cons x xs ih =>
    simp only [List.cons_append, partStarts, List.map_cons, List.sum_cons, ih (base + x.length)]
    simp only [Nat.add_assoc]

theorem sum_map_length_le_encParts (ls : List (List ℕ)) :
    (ls.map List.length).sum ≤ (encParts ls).length := by
  rw [encParts_length]; wr_omega

theorem parts_length_le_encParts (ls : List (List ℕ)) :
    ls.length + 2 ≤ (encParts ls).length := by
  rw [encParts_length]; wr_omega

theorem list_elem_le_sum {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i]'hi ≤ l.sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.sum_cons]
      have := ih (show i < xs.length by simpa using hi)
      wr_omega

theorem part_length_le_sum (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    (ls.getD i []).length ≤ (ls.map List.length).sum := by
  rw [List.getD_eq_getElem _ _ hi]
  have h := list_elem_le_sum (l := ls.map List.length) (i := i) (by simpa using hi)
  simpa using h

theorem part_length_le_encParts (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    (ls.getD i []).length ≤ (encParts ls).length :=
  (part_length_le_sum ls hi).trans (sum_map_length_le_encParts ls)

theorem sum_ofFn_inj_le {K K' : ℕ} (f : Fin K → ℕ) (g : Fin K' → Fin K)
    (hg : Function.Injective g) :
    (List.ofFn (fun k => f (g k))).sum ≤ (List.ofFn f).sum := by
  have h1 : (List.ofFn (fun k => f (g k))).sum = ∑ k : Fin K', f (g k) := by
    rw [List.sum_ofFn]
  have h2 : (List.ofFn f).sum = ∑ j : Fin K, f j := by
    rw [List.sum_ofFn]
  rw [h1, h2]
  have hmap : ∑ k : Fin K', f (g k) = ∑ j ∈ Finset.univ.image g, f j := by
    rw [Finset.sum_image (fun a _ b _ h => hg h)]
  rw [hmap]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-! ## 2. Exact `BandSphere.parts` layout -/

namespace BandSphere

variable {G : Graph} {n : ℕ} (B : BandSphere G n)

theorem sphParts_length :
    B.parts.length = 3 + 2 * B.cells.length + 3 * (3 * n + 2) := by
  simp [BandSphere.parts]; wr_omega

theorem sphParts_getD_map : B.parts.getD 0 [] = B.M.encode := by
  simp [BandSphere.parts]

theorem sphParts_getD_hdr : B.parts.getD 1 [] = [B.fOpen.1, B.fOut.1, B.cells.length] := by
  simp [BandSphere.parts]

theorem sphParts_getD_ports : B.parts.getD 2 [] = B.ports := by
  simp [BandSphere.parts]

local macro "sph_skip" : tactic =>
  `(tactic| rw [List.getD_append_right _ _ _ _ (by simp; try wr_omega)])

theorem sphParts_getD_cell (k : Fin B.cells.length) :
    B.parts.getD (3 + k.1) [] = B.cells[k].encode := by
  unfold BandSphere.parts; simp only [List.append_assoc]
  sph_skip; rw [List.getD_append _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
  exact getD_ofFn' _ k _

theorem sphParts_getD_ref (k : Fin B.cells.length) :
    B.parts.getD (3 + B.cells.length + k.1) [] = B.refWords k := by
  unfold BandSphere.parts; simp only [List.append_assoc]
  sph_skip; sph_skip; rw [List.getD_append _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 3 + B.cells.length + k.1 - 3 - B.cells.length = k.1 by wr_omega]; exact getD_ofFn' _ k _

theorem sphParts_getD_Dverts (i : Fin (3 * n + 2)) :
    B.parts.getD (3 + 2 * B.cells.length + i.1) [] = (B.D i).verts := by
  unfold BandSphere.parts; simp only [List.append_assoc]
  sph_skip; sph_skip; sph_skip; rw [List.getD_append _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 3 + 2 * B.cells.length + i.1 - 3 - B.cells.length - B.cells.length = i.1 by wr_omega]
  exact getD_ofFn' _ i _

theorem sphParts_getD_Dedges (i : Fin (3 * n + 2)) :
    B.parts.getD (3 + 2 * B.cells.length + (3 * n + 2) + i.1) [] = (B.D i).edges := by
  unfold BandSphere.parts; simp only [List.append_assoc]
  sph_skip; sph_skip; sph_skip; sph_skip; rw [List.getD_append _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 3 + 2 * B.cells.length + (3 * n + 2) + i.1 - 3 - B.cells.length - B.cells.length -
        (3 * n + 2) = i.1 by wr_omega]; exact getD_ofFn' _ i _

theorem sphParts_getD_Γ (i : Fin (3 * n + 2)) :
    B.parts.getD (3 + 2 * B.cells.length + 2 * (3 * n + 2) + i.1) [] = (B.Γ i).map Fin.val := by
  unfold BandSphere.parts; simp only [List.append_assoc]
  sph_skip; sph_skip; sph_skip; sph_skip; sph_skip
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 3 + 2 * B.cells.length + 2 * (3 * n + 2) + i.1 - 3 - B.cells.length - B.cells.length -
        (3 * n + 2) - (3 * n + 2) = i.1 by wr_omega]; exact getD_ofFn' _ i _

theorem sph_F_le_words : 4 * B.M.F + 1 ≤ B.words.length := by
  have h := part_length_le_encParts B.parts (i := 0) (by rw [B.sphParts_length]; wr_omega)
  rw [B.sphParts_getD_map, nodeMap_encode_eq_tables] at h
  simp only [List.length_cons, List.length_append, mapT0Table_length, mapT1Table_length,
    mapT2Table_length, nodeMapLabEnc_length] at h
  change 4 * B.M.F + 1 ≤ (encParts B.parts).length; wr_omega

theorem sph_cells_le_words : 2 * B.cells.length ≤ B.words.length := by
  have h := parts_length_le_encParts B.parts
  rw [B.sphParts_length] at h; change 2 * B.cells.length ≤ (encParts B.parts).length; wr_omega

theorem sph_ports_le_words : B.ports.length ≤ B.words.length := by
  have h := part_length_le_encParts B.parts (i := 2) (by rw [B.sphParts_length]; wr_omega)
  rwa [B.sphParts_getD_ports] at h

theorem sph_cells_sum_encode_le_words :
    ((List.ofFn fun k : Fin B.cells.length => B.cells[k].encode).map List.length).sum ≤
      B.words.length := by
  have h : (B.parts.map List.length).sum ≤ B.words.length := sum_map_length_le_encParts B.parts
  conv_lhs at h => unfold BandSphere.parts
  simp only [List.map_append, List.sum_append] at h; wr_omega

theorem sph_refs_sum_le_words :
    ((List.ofFn B.refWords).map List.length).sum ≤ B.words.length := by
  have h : (B.parts.map List.length).sum ≤ B.words.length := sum_map_length_le_encParts B.parts
  conv_lhs at h => unfold BandSphere.parts
  simp only [List.map_append, List.sum_append] at h; wr_omega

theorem sph_Dverts_sum_le_words :
    ((List.ofFn fun i => (B.D i).verts).map List.length).sum ≤ B.words.length := by
  have h : (B.parts.map List.length).sum ≤ B.words.length := sum_map_length_le_encParts B.parts
  conv_lhs at h => unfold BandSphere.parts
  simp only [List.map_append, List.sum_append] at h; wr_omega

theorem sph_Dedges_sum_le_words :
    ((List.ofFn fun i => (B.D i).edges).map List.length).sum ≤ B.words.length := by
  have h : (B.parts.map List.length).sum ≤ B.words.length := sum_map_length_le_encParts B.parts
  conv_lhs at h => unfold BandSphere.parts
  simp only [List.map_append, List.sum_append] at h; wr_omega

theorem sph_Γ_sum_le_words :
    ((List.ofFn fun i => (B.Γ i).map Fin.val).map List.length).sum ≤ B.words.length := by
  have h : (B.parts.map List.length).sum ≤ B.words.length := sum_map_length_le_encParts B.parts
  conv_lhs at h => unfold BandSphere.parts
  simp only [List.map_append, List.sum_append] at h; wr_omega

end BandSphere

/-! ## 3. Exact `BandSphereData.parts` layout (kind-generic for ANY `κ : BandKind`) -/

private theorem length_flatten_ofFn_const {a b : ℕ} (f : Fin a → Fin b → List ℕ) :
    (List.ofFn fun o : Fin a => List.ofFn fun i : Fin b => f o i).flatten.length = a * b := by
  rw [List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

namespace BandSphereData

variable {D : ℕ → ℕ} {p n : ℕ} {S : Society} {R : Rendition} {T : TracedMap S R}
  {hR : R.IsRendition S} {arcChoice : Fin R.cells.length → Bool} {s : ℕ}
  {C : Fin s → Cycle} {hN : T.IsNest hR C} {K : ℕ} {P : Fin K → Path} {c : ℕ}
  {κ : BandKind} {r : ℕ} {blk : Fin (κ.blocks * r) → Fin K} {L Gd : List Path}
  {gpairs : List (ℕ × ℕ)} {nG : Fin κ.openings → ℕ}
  {gap : (o : Fin κ.openings) → Fin (nG o) → Fin K}
  (d : BandSphereData D p n T hR arcChoice hN P c κ r blk L Gd gpairs nG gap)

theorem drParts_length :
    d.parts.length = 7 + 6 * κ.openings + κ.families + 2 * κ.openings * (3 * n + 2) := by
  unfold BandSphereData.parts
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    length_flatten_ofFn_const]
  ring

local macro "dr_skip" : tactic =>
  `(tactic| rw [List.getD_append_right _ _ _ _
    (by simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn,
      length_flatten_ofFn_const, Nat.mul_assoc]; try wr_omega)])

theorem drParts_getD_sph (o : Fin κ.openings) :
    d.parts.getD (4 + 3 * κ.openings + κ.families + o.1) [] = (d.sph o).words := by
  unfold BandSphereData.parts; simp only [List.append_assoc]
  dr_skip; dr_skip; dr_skip; dr_skip; dr_skip; rw [List.getD_append _ _ _ _ (by simp; wr_omega)]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.length_ofFn]
  rw [show 4 + 3 * κ.openings + κ.families + o.1 - 4 - κ.openings - κ.openings - κ.openings -
        κ.families = o.1 by wr_omega]
  exact getD_ofFn' _ o _

theorem sph_words_le_drWords (o : Fin κ.openings) :
    (d.sph o).words.length ≤ d.words.length := by
  have h := part_length_le_encParts d.parts (i := 4 + 3 * κ.openings + κ.families + o.1)
    (by rw [d.drParts_length]; wr_omega)
  rwa [d.drParts_getD_sph o] at h

/-! ## 4. Cylinder input and child-cylinder output size bounds -/

theorem cylEnc_graph_m_le :
    2 + 2 * S.graph.m ≤ (encodeCylinder T hR arcChoice hN P).length := by
  have h := part_length_le_encParts (cylParts T hR arcChoice hN P) (i := 1)
    (by rw [cylParts_length]; wr_omega)
  rw [cylParts_getD_graph] at h
  have hg : S.graph.encode.length = 2 + 2 * S.graph.m := by
    simp [Graph.encode, encPairs, Graph.m, List.length_flatMap]; wr_omega
  rwa [hg] at h

theorem cylEnc_sum_rayVerts_le (o : Fin κ.openings) (hgap : StrictMono (gap o)) :
    (List.ofFn fun k : Fin (nG o) => (P (gap o k)).verts.length).sum ≤
      (encodeCylinder T hR arcChoice hN P).length := by
  have h1 := sum_ofFn_inj_le (fun j : Fin K => (P j).verts.length) (gap o) hgap.injective
  have h2 : ((cylParts T hR arcChoice hN P).map List.length).sum ≤
      (encodeCylinder T hR arcChoice hN P).length :=
    sum_map_length_le_encParts (cylParts T hR arcChoice hN P)
  conv_lhs at h2 => unfold cylParts
  simp only [List.map_append, List.sum_append, List.map_ofFn, Function.comp_def] at h2
  wr_omega

/-- Exact formula for child radial path vertices as a slice of the host gap radial path mapped by
`l107ChildVInv`. -/
theorem childRay_verts_eq {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} {o : Fin κ.openings}
    {M_tr : NodeMap}
    (chData : (d.sph o).L107SphereChildData m q (by wr_omega)
      (setList S.graph.n (d.ctrV m Z₂ side o)) (setList S.graph.m (d.ctrE m Z₂ side o))
      (d.rev o) (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
      (l107ChildSetList S.graph.m (d.holeE m Z₂ side o)) M_tr)
    (k : Fin (nG o)) :
    (d.childRay hP hmq chData.ch k).verts =
      (List.range (d.rayEnd (m := m) hP (by wr_omega) o k - d.join o k + 1)).map
        fun j => l107ChildVInv (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
          ((P (gap o k)).verts.getD (d.join o k + j) 0) := by
  simp only [BandSphereData.childRay, pullPath, BandSphereData.seg, Path.subpath,
    List.map_map, Function.comp_def, chData.hvInv]

/-- Exact formula for child radial path edges as a slice of the host gap radial path mapped by
`l107ChildEInv`. -/
theorem childRay_edges_eq {hs : 0 < s} (hP : T.IsRays hR arcChoice hN hs P)
    {m q : ℕ} (hmq : m + q = 3 * n) {Z₂ : Finset ℕ}
    {side : ℕ → Option (Fin κ.openings)} {o : Fin κ.openings}
    {M_tr : NodeMap}
    (chData : (d.sph o).L107SphereChildData m q (by wr_omega)
      (setList S.graph.n (d.ctrV m Z₂ side o)) (setList S.graph.m (d.ctrE m Z₂ side o))
      (d.rev o) (l107ChildSetList S.graph.n (d.holeV m Z₂ side o))
      (l107ChildSetList S.graph.m (d.holeE m Z₂ side o)) M_tr)
    (k : Fin (nG o)) :
    (d.childRay hP hmq chData.ch k).edges =
      (List.range (d.rayEnd (m := m) hP (by wr_omega) o k - d.join o k)).map
        fun j => l107ChildEInv (l107ChildSetList S.graph.m (d.holeE m Z₂ side o))
          ((P (gap o k)).edges.getD (d.join o k + j) 0) := by
  simp only [BandSphereData.childRay, pullPath, BandSphereData.seg, Path.subpath,
    List.map_map, Function.comp_def, chData.heInv]

end BandSphereData

end

end MinorDecomp
