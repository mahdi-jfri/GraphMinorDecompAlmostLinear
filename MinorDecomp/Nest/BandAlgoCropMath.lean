module

public import MinorDecomp.Nest.Lemma107PlanarCrop
public import MinorDecomp.Surface.CylEncode
public import MinorDecomp.Wall.Lemma131PeelMath
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Deterministic Restriction and Compaction for Lemma 10.7

This file defines the pure deterministic functions for Piece 1 (restriction and compaction) of the
word-RAM program of Lemma 10.7 (`lem:band-step`) and proves their exact
mathematical agreement with `Subgraph.toSocietyEmbed` (`InnerCrop.lean`),
`compactSubgraphSociety` (`StripRect.lean`), `RingCropData` (`InnerCrop.lean`),
`PlanarStripExtract` (`Lemma107PlanarCrop.lean`), `encodeCylinder` (`CylEncode.lean`), and
`concretePeelMap` (`Lemma131PeelMath.lean`):

1. **Cylinder part unpacking (`unpackPart`):** extracts part `i` of `encParts ls` (in particular
   `encodeCylinder`) in a single slice read.
2. **Ascending compaction (`ascCompactList`, `ascInvTable`, `compactGraphDet`,
   `compactSocietyDet`):** compacts a masked subgraph in strictly ascending vertex and edge
   order, proved equal to both `Finset.sort` (`Subgraph.toSocietyEmbed`) and
   `Finset.orderEmbOfFin` (`compactSubgraphSociety`).
3. **Inner/outer masks and `M_CI0` (`innerSideVertMask`, `innerSideEdgeMask`,
   `closedInnerVertMask`, `pullVertMask`):** computes the vertex and edge masks of `I(C_g)` from
   the side-scan array and builds the pulled-back vertex mask `M_CI0` of `C_{c+1}` on `S_g`.
4. **Map splitting and cell filtering (`cropOuterMapDet`, `cropInnerMapDet`, `cropOuterCellsDet`,
   `cropInnerCellsDet`):** peels `T.map` along `Γ_g` toward `T.outerFlag` and `T.centerFlag` via
   `concretePeelMap` and certifies map validity, Euler characteristic `2`, and boundary face labels.
5. **Path restricting and boundary intervals (`lastIdxInMask`, `cropLinkagePathDet`,
   `cropBanksDet`):** computes the unique last `Ω_g`-contact of each orthogonal radial path,
   restrictions linkage paths and guards to `S_g`, and slices the boundary intervals `X_g` and `Y_g`
   verbatim as in `PlanarStripExtract`.
-/

namespace MinorDecomp

/-! ## 1. Unpacking `encParts` and `encodeCylinder` -/

@[expose] public section

/-- Extract part `i` from a word list formatted by `encParts`. -/
def unpackPart (enc : List ℕ) (i : ℕ) : List ℕ :=
  let s := enc.getD (i + 1) 0
  let e := enc.getD (i + 2) 0
  (enc.drop s).take (e - s)

end

public section

/-- `unpackPart` recovers part `i` of `encParts ls` verbatim for every `i < ls.length`. -/
theorem unpackPart_encParts (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    unpackPart (encParts ls) i = ls.getD i [] := by
  unfold unpackPart
  dsimp only
  rw [encParts_getD_start ls (Nat.le_of_lt hi),
    encParts_getD_start ls (Nat.succ_le_of_lt hi),
    partStart_succ ls hi, Nat.add_sub_cancel_left]
  exact encParts_drop_take ls hi

end

/-! ## 2. Ascending Compaction and Equality with `Subgraph.toSocietyEmbed` / `compactSubgraphSociety` -/

@[expose] public section

/-- Ascending list of indices `i < N` with `mask.getD i 0 ≠ 0`. -/
def ascCompactList (N : ℕ) (mask : List ℕ) : List ℕ :=
  (List.range N).filter fun i => mask.getD i 0 != 0

/-- Inverse index table of length `N`, storing `kept.idxOf i` at slot `i`. -/
def ascInvTable (N : ℕ) (kept : List ℕ) : List ℕ :=
  (List.range N).map fun i => kept.idxOf i

/-- Compact the subgraph of `G` given by vertex mask `vMask` and edge mask `eMask` in ascending
order of vertices and edges. -/
def compactGraphDet (G : Graph) (vMask eMask : List ℕ) : Graph :=
  let keptV := ascCompactList G.n vMask
  let keptE := ascCompactList G.m eMask
  let vInv := fun v => keptV.idxOf v
  { n := keptV.length
    edges := keptE.map fun e =>
      if h : e < G.m then (vInv (G.edge ⟨e, h⟩).1, vInv (G.edge ⟨e, h⟩).2) else (0, 0) }

/-- Compact the society `(G, vMask, eMask, Ω)` in ascending order. -/
def compactSocietyDet (G : Graph) (vMask eMask Ω : List ℕ) : Society :=
  let keptV := ascCompactList G.n vMask
  { graph := compactGraphDet G vMask eMask
    sites := Ω.map keptV.idxOf }

end

public section

lemma ascCompactList_nodup (N : ℕ) (mask : List ℕ) : (ascCompactList N mask).Nodup :=
  List.nodup_range.filter _

lemma ascCompactList_pairwise_lt (N : ℕ) (mask : List ℕ) :
    (ascCompactList N mask).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

lemma mem_ascCompactList (N : ℕ) (mask : List ℕ) (i : ℕ) :
    i ∈ ascCompactList N mask ↔ i < N ∧ mask.getD i 0 ≠ 0 := by
  simp [ascCompactList]

lemma ascInvTable_getD (N : ℕ) (kept : List ℕ) {i : ℕ} (hi : i < N) :
    (ascInvTable N kept).getD i 0 = kept.idxOf i := by
  rw [List.getD_eq_getElem _ _ (by simp [ascInvTable, hi])]
  simp [ascInvTable]

private lemma list_eq_of_pairwise_lt_ext {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have hlt1 : b < a := h2.1 a ha'
            have hlt2 : a < b := h1.1 b hb'
            wr_omega
      subst hab
      congr 1
      apply ih h1.2 h2.2
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ (h1.1 _ hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem _ hx))).resolve_left hne
      · intro hx
        have hne : x ≠ a := fun h => by subst h; exact Nat.lt_irrefl _ (h2.1 _ hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem _ hx))).resolve_left hne

/-- Exact equality between `ascCompactList N mask` and `Finset.sort` of
`(Finset.range N).filter (· ∈ P)` whenever `mask` indicates `P` on `0 .. N - 1`. -/
theorem ascCompactList_eq_finset_sort (N : ℕ) (mask : List ℕ) (P : Set ℕ) [DecidablePred (· ∈ P)]
    (hmask : ∀ i < N, mask.getD i 0 ≠ 0 ↔ i ∈ P) :
    ascCompactList N mask = ((Finset.range N).filter (· ∈ P)).sort (· ≤ ·) := by
  have h1 : (ascCompactList N mask).Pairwise (· < ·) := ascCompactList_pairwise_lt N mask
  have h2 : (((Finset.range N).filter (· ∈ P)).sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp fun ⟨hle, hne⟩ =>
      lt_of_le_of_ne hle hne
  apply list_eq_of_pairwise_lt_ext h1 h2
  intro i
  rw [mem_ascCompactList, Finset.mem_sort, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hlt, hnz⟩ => ⟨hlt, (hmask i hlt).mp hnz⟩,
         fun ⟨hlt, hp⟩ => ⟨hlt, (hmask i hlt).mpr hp⟩⟩

/-- `compactSocietyDet` equals the society constructed by `Subgraph.toSocietyEmbed`
(`InnerCrop.lean`) verbatim, with identical inverse maps `vInv` and `eInv`. -/
theorem compactSocietyDet_eq_toSocietyEmbed {G : Graph} {H : Subgraph} (hH : H.IsSubgraphOf G)
    {Ω : List ℕ} (hΩ_nd : Ω.Nodup) (hΩ_sub : ∀ v ∈ Ω, v ∈ H.verts)
    {vMask eMask : List ℕ}
    (hvMask : ∀ v < G.n, vMask.getD v 0 ≠ 0 ↔ v ∈ H.verts)
    (heMask : ∀ e < G.m, eMask.getD e 0 ≠ 0 ↔ e ∈ H.edges) :
    let res := H.toSocietyEmbed G hH Ω hΩ_nd hΩ_sub
    compactSocietyDet G vMask eMask Ω = res.1 ∧
    (∀ u < res.1.graph.n, (ascCompactList G.n vMask).getD u 0 = res.2.1.vEmb u) ∧
    (∀ i < res.1.graph.m, (ascCompactList G.m eMask).getD i 0 = res.2.1.eEmb i) ∧
    (∀ v < G.n, (ascInvTable G.n (ascCompactList G.n vMask)).getD v 0 = res.2.2.1.1 v) ∧
    (∀ e < G.m, (ascInvTable G.m (ascCompactList G.m eMask)).getD e 0 = res.2.2.1.2 e) := by
  classical
  have hV : ascCompactList G.n vMask = ((Finset.range G.n).filter (· ∈ H.verts)).sort (· ≤ ·) :=
    ascCompactList_eq_finset_sort G.n vMask H.verts hvMask
  have hE : ascCompactList G.m eMask = ((Finset.range G.m).filter (· ∈ H.edges)).sort (· ≤ ·) :=
    ascCompactList_eq_finset_sort G.m eMask H.edges heMask
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold compactSocietyDet compactGraphDet Subgraph.toSocietyEmbed
    dsimp only
    rw [hV, hE]
  · intro u _
    unfold Subgraph.toSocietyEmbed; dsimp only; rw [hV]
  · intro i _
    unfold Subgraph.toSocietyEmbed; dsimp only; rw [hE]
  · intro v hv
    rw [ascInvTable_getD _ _ hv]
    unfold Subgraph.toSocietyEmbed; dsimp only; rw [hV]
  · intro e he
    rw [ascInvTable_getD _ _ he]
    unfold Subgraph.toSocietyEmbed; dsimp only; rw [hE]

end

/-! ## 3. Inner/Outer Vertex & Edge Masks and `M_CI0` -/

@[expose] public section

/-- 0/1 mask of length `N` marking membership in `ls`. -/
def markListMask (N : ℕ) (ls : List ℕ) : List ℕ :=
  (List.range N).map fun i => if i ∈ ls then 1 else 0

/-- Bitwise OR of two 0/1 masks on `0 .. N - 1`. -/
def orMasks (N : ℕ) (m1 m2 : List ℕ) : List ℕ :=
  (List.range N).map fun i => if (m1.getD i 0 != 0) || (m2.getD i 0 != 0) then 1 else 0

/-- Empty placeholder cell used for out-of-bounds `List.getD`. -/
def emptyCell : Cell := ⟨[], [], [], 0⟩

/-- Deterministic 0/1 vertex mask of `I(Γ)` on `0 .. S.graph.n - 1` computed from the track list
`Ω` and the side-scan array `side` (`side[z] = 1 ↔ T.onDiskSide Γ z`). -/
def innerSideVertMask (n : ℕ) (cells : List Cell) (shrunkFlags : List ℕ)
    (mapLab : List ℕ) (Ω side : List ℕ) : List ℕ :=
  let cellMark := (List.range cells.length).flatMap fun i =>
    if side.getD (shrunkFlags.getD i 0) 0 == 1 then (cells.getD i emptyCell).verts else []
  let flagMark := (List.range mapLab.length).flatMap fun z =>
    if side.getD z 0 == 1 then
      let code := mapLab.getD z 0
      if code == 0 then [] else [code - 1]
    else []
  markListMask n (Ω ++ cellMark ++ flagMark)

/-- Deterministic 0/1 edge mask of `I(Γ)` on `0 .. m - 1` computed from `cells`, `shrunkFlags`,
and `side`. -/
def innerSideEdgeMask (m : ℕ) (cells : List Cell) (shrunkFlags side : List ℕ) : List ℕ :=
  let cellEdges := (List.range cells.length).flatMap fun i =>
    if side.getD (shrunkFlags.getD i 0) 0 == 1 then (cells.getD i emptyCell).edges else []
  markListMask m cellEdges

/-- Vertex mask of `CI = I(Γ) ∪ C` obtained by OR-ing the inner vertex mask with `C.verts`. -/
def closedInnerVertMask (n : ℕ) (inV Cverts : List ℕ) : List ℕ :=
  orMasks n inV (markListMask n Cverts)

/-- Pull a vertex mask `maskOld` on `S.graph` back to `S_g.graph` via the kept-vertex list
`keptV`. -/
def pullVertMask (keptV maskOld : List ℕ) : List ℕ :=
  keptV.map fun v => if maskOld.getD v 0 != 0 then 1 else 0

end

public section

lemma markListMask_length (N : ℕ) (ls : List ℕ) : (markListMask N ls).length = N := by
  simp [markListMask]

lemma markListMask_getD_ne_zero (N : ℕ) (ls : List ℕ) {i : ℕ} (hi : i < N) :
    (markListMask N ls).getD i 0 ≠ 0 ↔ i ∈ ls := by
  rw [List.getD_eq_getElem _ _ (by simp [markListMask, hi])]
  simp only [markListMask, List.getElem_map, List.getElem_range]
  split_ifs with h <;> simp [h]

lemma orMasks_length (N : ℕ) (m1 m2 : List ℕ) : (orMasks N m1 m2).length = N := by
  simp [orMasks]

lemma orMasks_getD_ne_zero (N : ℕ) (m1 m2 : List ℕ) {i : ℕ} (hi : i < N) :
    (orMasks N m1 m2).getD i 0 ≠ 0 ↔ m1.getD i 0 ≠ 0 ∨ m2.getD i 0 ≠ 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [orMasks, hi])]
  simp only [orMasks, List.getElem_map, List.getElem_range]
  split_ifs with h <;> simp_all

/-- `innerSideVertMask` marks exactly the vertices of `T.innerSubgraph arcChoice Γ`. -/
theorem innerSideVertMask_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) {Γ : List (Fin T.map.F)}
    {Ω side : List ℕ}
    (hΩ : ∀ v, v ∈ Ω ↔ v ∈ T.trackNodes Γ)
    (hside : ∀ z : Fin T.map.F, side.getD z.1 0 = 1 ↔ T.onDiskSide Γ z) :
    let shrunkFlags := List.ofFn fun i : Fin R.cells.length => (T.shrunkFace arcChoice i).1
    let labCodes := List.ofFn fun z : Fin T.map.F => labCode (T.map.lab z)
    let mask := innerSideVertMask S.graph.n R.cells shrunkFlags labCodes Ω side
    mask.length = S.graph.n ∧
    ∀ v < S.graph.n, mask.getD v 0 ≠ 0 ↔ v ∈ (T.innerSubgraph arcChoice Γ).verts := by
  intro shrunkFlags labCodes mask
  refine ⟨markListMask_length _ _, fun v hv => ?_⟩
  dsimp only [mask, innerSideVertMask]
  rw [markListMask_getD_ne_zero _ _ hv]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, beq_iff_eq]
  have hsh : ∀ (i : Fin R.cells.length), shrunkFlags.getD i.1 0 = (T.shrunkFace arcChoice i).1 := by
    intro i; rw [List.getD_eq_getElem _ _ (by simp [shrunkFlags, i.2])]; simp [shrunkFlags]
  have hlc : ∀ (z : Fin T.map.F), labCodes.getD z.1 0 = labCode (T.map.lab z) := by
    intro z; rw [List.getD_eq_getElem _ _ (by simp [labCodes, z.2])]; simp [labCodes]
  have hlen_lc : labCodes.length = T.map.F := by simp [labCodes]
  constructor
  · rintro ((hvΩ | ⟨i, hi, hvcell⟩) | ⟨z, hz, hvflag⟩)
    · exact Or.inl (Or.inl ((hΩ v).mp hvΩ))
    · split_ifs at hvcell with hs
      · rw [hsh ⟨i, hi⟩, hside] at hs
        rw [List.getD_eq_getElem _ _ hi] at hvcell
        exact Or.inl (Or.inr ⟨⟨i, hi⟩, hs, hvcell⟩)
      · simp at hvcell
    · rw [hlen_lc] at hz
      split_ifs at hvflag with hs hcode
      · simp at hvflag
      · rw [hside ⟨z, hz⟩] at hs
        rw [hlc ⟨z, hz⟩] at hvflag hcode
        cases hlab : T.map.lab ⟨z, hz⟩ with
        | none => simp [hlab, labCode] at hcode
        | some u =>
          simp only [hlab, labCode, Nat.add_sub_cancel, List.mem_singleton] at hvflag
          subst hvflag
          exact Or.inr ⟨⟨z, hz⟩, hlab, hs⟩
      · simp at hvflag
  · rintro ((hvtr | ⟨i, hi_side, hvcell⟩) | ⟨z, hlab, hz_side⟩)
    · exact Or.inl (Or.inl ((hΩ v).mpr hvtr))
    · refine Or.inl (Or.inr ⟨i.1, i.2, ?_⟩)
      rw [hsh i, ite_eq_left ((hside _).mpr hi_side), List.getD_eq_getElem _ _ i.2]
      exact hvcell
    · have hz' : z.1 < labCodes.length := by rw [hlen_lc]; exact z.2
      refine Or.inr ⟨z.1, hz', ?_⟩
      rw [ite_eq_left ((hside z).mpr hz_side), hlc z, hlab]
      simp [labCode]

/-- `innerSideEdgeMask` marks exactly the edges of `T.innerSubgraph arcChoice Γ`. -/
theorem innerSideEdgeMask_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (arcChoice : Fin R.cells.length → Bool) {Γ : List (Fin T.map.F)} {side : List ℕ}
    (hside : ∀ z : Fin T.map.F, side.getD z.1 0 = 1 ↔ T.onDiskSide Γ z) :
    let shrunkFlags := List.ofFn fun i : Fin R.cells.length => (T.shrunkFace arcChoice i).1
    let mask := innerSideEdgeMask S.graph.m R.cells shrunkFlags side
    mask.length = S.graph.m ∧
    ∀ e < S.graph.m, mask.getD e 0 ≠ 0 ↔ e ∈ (T.innerSubgraph arcChoice Γ).edges := by
  intro shrunkFlags mask
  refine ⟨markListMask_length _ _, fun e he => ?_⟩
  dsimp only [mask, innerSideEdgeMask]
  rw [markListMask_getD_ne_zero _ _ he]
  simp only [List.mem_flatMap, List.mem_range, beq_iff_eq]
  have hsh : ∀ (i : Fin R.cells.length), shrunkFlags.getD i.1 0 = (T.shrunkFace arcChoice i).1 := by
    intro i; rw [List.getD_eq_getElem _ _ (by simp [shrunkFlags, i.2])]; simp [shrunkFlags]
  constructor
  · rintro ⟨i, hi, hcell⟩
    split_ifs at hcell with hs
    · rw [hsh ⟨i, hi⟩, hside] at hs
      rw [List.getD_eq_getElem _ _ hi] at hcell
      exact ⟨⟨i, hi⟩, hs, hcell⟩
    · simp at hcell
  · rintro ⟨i, hi_side, hcell⟩
    refine ⟨i.1, i.2, ?_⟩
    rw [hsh i, ite_eq_left ((hside _).mpr hi_side), List.getD_eq_getElem _ _ i.2]
    exact hcell

/-- Pulling `closedInnerVertMask` at cycle `j < g` through `keptV` produces a `0/1` vertex mask on
`rc.S_g` matching `rc.T_g.closedInnerSubgraph` (the exact `M_CI0` mask required by
`StripCutsSinglePre` in `Wall/StripCutsContract.lean`). -/
theorem pullVertMask_closedInner_iff {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g) (j : Fin g.1)
    {keptV inV_j : List ℕ}
    (hkeptV_len : keptV.length = rc.S_g.graph.n)
    (hkeptV_emb : ∀ u < rc.S_g.graph.n, keptV.getD u 0 = rc.emb.vEmb u)
    (hinV_j : ∀ v < S.graph.n, inV_j.getD v 0 ≠ 0 ↔
      v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩)
          (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).verts) :
    let mCI0 := pullVertMask keptV (closedInnerVertMask S.graph.n inV_j (C ⟨j.1, lt_trans j.2 g.2⟩).verts)
    mCI0.length = rc.S_g.graph.n ∧
    ∀ u < rc.S_g.graph.n, mCI0.getD u 0 ≠ 0 ↔
      u ∈ (rc.T_g.closedInnerSubgraph rc.arcChoice_g
        (rc.T_g.fullTrace rc.hR_g (rc.hN_g.grounded j) (rc.hN_g.avoids_center j))
        (rc.C_sub j)).verts := by
  intro mCI0
  refine ⟨by simp [mCI0, pullVertMask, hkeptV_len], fun u hu => ?_⟩
  have hu' : u < mCI0.length := by simp [mCI0, pullVertMask, hkeptV_len, hu]
  rw [List.getD_eq_getElem _ _ hu']
  simp only [mCI0, pullVertMask, List.getElem_map]
  have hku : keptV[u]'(hkeptV_len.symm ▸ hu) = rc.emb.vEmb u := by
    rw [← List.getD_eq_getElem _ 0 (hkeptV_len.symm ▸ hu), hkeptV_emb u hu]
  rw [hku]
  have hvlt : rc.emb.vEmb u < S.graph.n := rc.emb.hv_lt u hu
  have hor : (closedInnerVertMask S.graph.n inV_j (C ⟨j.1, lt_trans j.2 g.2⟩).verts).getD
      (rc.emb.vEmb u) 0 ≠ 0 ↔
      rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨j.1, lt_trans j.2 g.2⟩)
          (hN.avoids_center ⟨j.1, lt_trans j.2 g.2⟩))).verts ∨
      rc.emb.vEmb u ∈ (C ⟨j.1, lt_trans j.2 g.2⟩).verts := by
    unfold closedInnerVertMask
    rw [orMasks_getD_ne_zero _ _ _ hvlt, hinV_j _ hvlt, markListMask_getD_ne_zero _ _ hvlt]
  have hite : (if (closedInnerVertMask S.graph.n inV_j (C ⟨j.1, lt_trans j.2 g.2⟩).verts).getD
      (rc.emb.vEmb u) 0 != 0 then 1 else 0) ≠ 0 ↔
      (closedInnerVertMask S.graph.n inV_j (C ⟨j.1, lt_trans j.2 g.2⟩).verts).getD
      (rc.emb.vEmb u) 0 ≠ 0 := by
    split_ifs with h <;> simp_all
  rw [hite, hor]
  change _ ↔ u ∈ (rc.T_g.innerSubgraph rc.arcChoice_g
      (rc.T_g.fullTrace rc.hR_g (rc.hN_g.grounded j) (rc.hN_g.avoids_center j))).verts ∨
    u ∈ (rc.C_sub j).verts
  rw [rc.hinner_verts_iff j u hu, rc.hC_sub j]
  refine or_congr Iff.rfl ?_
  simp only [pullCycle, List.mem_map]
  constructor
  · intro hv
    exact ⟨rc.emb.vEmb u, hv, rc.hv_left u hu⟩
  · rintro ⟨v, hv, hvu⟩
    let jFin : Fin s := ⟨j.1, lt_trans j.2 g.2⟩
    let Fg := T.fullTrace hR (hN.grounded g) (hN.avoids_center g)
    have hFg_cyc : T.map.IsCycle Fg := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
    have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN (show jFin < g from j.2)
    obtain ⟨_, _, _, hV_union, _, _, _, _, _⟩ :=
      T.inner_outer_partition hR hCyl arcChoice hFg_cyc (hN.separates g)
    have hv_in_Fg : v ∈ (T.innerSubgraph arcChoice Fg).verts := by
      have hvlt' : v < S.graph.n := (hN.grounded jFin).1.2.2.2.2.1 v hv
      have hmem : v ∈ (T.innerSubgraph arcChoice Fg).verts ∪ (T.outerSubgraph arcChoice Fg).verts := by
        rw [hV_union]; exact hvlt'
      exact hmem.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hv) (Or.inl hO)
    have hvI : v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := by
      rw [rc.hΓ_eq]
      rcases hv_in_Fg with (⟨c, hc, hlab⟩ | ⟨i, hi, hvcell⟩) | ⟨z, hlab, hz⟩
      · have hon := (T.posTrace_onCycle_iff Fg c).mpr ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
        obtain ⟨d, hd, hse⟩ := hon
        have hΓ_cyc : T.map.IsCycle (T.posTrace Fg) := T.posTrace_isCycle hFg_cyc
        apply Or.inl; apply Or.inl
        rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
        · exact ⟨d, hd, h ▸ hlab⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
          exact ⟨(T.posTrace Fg)[(k + 1) % (T.posTrace Fg).length]'(Nat.mod_lt _ hΓ_cyc.1),
            List.getElem_mem _,
            (T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).symm.trans (h ▸ hlab)⟩
        · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlab)⟩
        · have hct02 : T.map.lab (T.map.t0 (T.map.t2 d)) = some v := h ▸ hlab
          rw [T.valid.1.t0_t2] at hct02
          have hct0 : T.map.lab (T.map.t0 d) = some v :=
            (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 (T.map.t0 d))).trans hct02
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
          exact ⟨(T.posTrace Fg)[(k + 1) % (T.posTrace Fg).length]'(Nat.mod_lt _ hΓ_cyc.1),
            List.getElem_mem _,
            (T.valid.lab_eq_of_sameVertex (hΓ_cyc.2.2.2 ⟨k, hk⟩)).symm.trans hct0⟩
      · exact Or.inl (Or.inr ⟨i, (T.posTrace_sameFaceSide_iff Fg _ _).mpr hi, hvcell⟩)
      · exact Or.inr ⟨z, hlab, (T.posTrace_sameFaceSide_iff Fg _ _).mpr hz⟩
    have heq : rc.emb.vEmb u = v := by
      rw [← hvu]
      exact (rc.hv_right v hvI).1
    exact heq.symm ▸ hv

end

/-! ## 4. Concrete Map Peeling for Outer Annulus and Inner Disk -/

@[expose] public section

/-- Concrete outer annulus map obtained by peeling `M` along `Γ` toward the side indicated by
`sideOut` (where `sideOut[z] = 1 ↔ T.onOuterSide Γ z`). -/
def cropOuterMapDet (M : NodeMap) (Γ : List (Fin M.F)) (sideOut : List ℕ) : NodeMap :=
  concretePeelMap M (alignCycleBySide M.toMap Γ sideOut) (keptFlagsBySide M.toMap sideOut)

/-- Concrete inner disk map obtained by peeling `M` along `Γ` toward the side indicated by
`sideIn` (where `sideIn[z] = 1 ↔ T.onDiskSide Γ z`). -/
def cropInnerMapDet (M : NodeMap) (Γ : List (Fin M.F)) (sideIn : List ℕ) : NodeMap :=
  concretePeelMap M (alignCycleBySide M.toMap Γ sideIn) (keptFlagsBySide M.toMap sideIn)

/-- Deterministic outer cell list for `cropOuterMapDet`: keeps cells whose shrunk face has
`sideOut = 1` and reindexes `c.face` through `keptOut.idxOf`. -/
def cropOuterCellsDet (cells : List Cell) (shrunkFlags : List ℕ)
    (M : Map) (sideOut : List ℕ) : List Cell :=
  let keptOut := (keptFlagsBySide M sideOut).map Fin.val
  (List.range cells.length).filterMap fun i =>
    let sf := shrunkFlags.getD i 0
    if sideOut.getD sf 0 == 1 then
      let c := cells.getD i emptyCell
      some (Cell.mk c.ports c.verts c.edges (keptOut.idxOf sf))
    else none

/-- Deterministic inner cell list for `cropInnerMapDet` on the renumbered society `S_g`:
places the center cell at index `0`, keeps all other cells with `sideIn[shrunkFace] = 1`, and
reindexes terminals, vertices, edges, and faces. -/
def cropInnerCellsDet (cells : List Cell) (center : ℕ) (shrunkFlags : List ℕ)
    (M : Map) (sideIn vInv eInv : List ℕ) : List Cell :=
  let keptIn := (keptFlagsBySide M sideIn).map Fin.val
  let remapCell (i : ℕ) : Cell :=
    let c := cells.getD i emptyCell
    let sf := shrunkFlags.getD i 0
    Cell.mk (c.ports.map fun v => vInv.getD v 0)
            (c.verts.map fun v => vInv.getD v 0)
            (c.edges.map fun e => eInv.getD e 0)
            (keptIn.idxOf sf)
  let others := (List.range cells.length).filterMap fun i =>
    if i != center && sideIn.getD (shrunkFlags.getD i 0) 0 == 1 then some (remapCell i) else none
  remapCell center :: others

end

public section

end

/-! ## 5. Restricting Radial Paths, Linkages, Guards, and Boundary Intervals -/

@[expose] public section

/-- Index of the last element of `vs` with `mask.getD v 0 ≠ 0` (or `0` if none). -/
def lastIdxInMaskAux (mask : List ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, best => best
  | v :: rest, idx, best =>
    lastIdxInMaskAux mask rest (idx + 1) (if mask.getD v 0 != 0 then idx else best)

/-- Deterministic last contact index of a vertex list `vs` with a 0/1 mask `mask`. -/
def lastIdxInMask (mask vs : List ℕ) : ℕ :=
  lastIdxInMaskAux mask vs 0 0

/-- Deterministic path restriction: slices `Q` from `bA` to `Q.verts.length - 1 - bB` and pulls its
vertices and edges into `S_g` through inverse tables `(vInv, eInv)`. -/
def cropLinkagePathDet (bA bB : ℕ) (vInv eInv : List ℕ) (Q : Path) : Path :=
  pullPath (fun v => vInv.getD v 0) (fun e => eInv.getD e 0)
    (Q.subpath bA (Q.verts.length - 1 - bB))

/-- Deterministic boundary intervals `(X_g, Y_g)` on `Ω_g` from the four extreme contact vertices
`x0, xLast, yFirst, yLast`, matching `PlanarStripExtract.hXg_eq` and `hYg_eq`
(`Lemma107PlanarCrop.lean`). -/
def cropBanksDet (Ω : List ℕ) (x0 xLast yFirst yLast : ℕ) : List ℕ × List ℕ :=
  let L := Ω.rotate (Ω.idxOf x0)
  let ixL := L.idxOf xLast
  let iyF := L.idxOf yFirst
  let iyL := L.idxOf yLast
  (L.take (ixL + 1), (L.drop iyF).take (iyL - iyF + 1))

end

public section

private lemma lastIdxInMaskAux_spec (mask : List ℕ) :
    ∀ (vs : List ℕ) (idx best : ℕ),
      (∀ k (hk : k < vs.length), mask.getD (vs[k]'hk) 0 = 0) →
      lastIdxInMaskAux mask vs idx best = best := by
  intro vs
  induction vs with
  | nil => intro _ _ _; rfl
  | cons v rest ih =>
    intro idx best hall
    have h0 : mask.getD v 0 = 0 := hall 0 (by simp)
    simp only [lastIdxInMaskAux, h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (idx + 1) best fun k hk => hall (k + 1) (by simpa using Nat.succ_lt_succ hk)

private lemma lastIdxInMaskAux_eq (mask : List ℕ) :
    ∀ (vs : List ℕ) (idx best b : ℕ) (hb : b < vs.length),
      mask.getD (vs[b]'hb) 0 ≠ 0 →
      (∀ k (hk : k < vs.length), b < k → mask.getD (vs[k]'hk) 0 = 0) →
      lastIdxInMaskAux mask vs idx best = idx + b := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hb; simp at hb
  | cons v rest ih =>
    intro idx best b hb hbm hsuf
    cases b with
    | zero =>
      simp only [List.getElem_cons_zero] at hbm
      have hne : (mask.getD v 0 != 0) = true := bne_iff_ne.mpr hbm
      simp only [lastIdxInMaskAux, hne, ↓reduceIte, Nat.add_zero]
      exact lastIdxInMaskAux_spec mask rest (idx + 1) idx fun k hk =>
        hsuf (k + 1) (by simpa using Nat.succ_lt_succ hk) (Nat.zero_lt_succ k)
    | succ b' =>
      simp only [lastIdxInMaskAux]
      have hb' : b' < rest.length := by simpa using hb
      have hbm' : mask.getD (rest[b']'hb') 0 ≠ 0 := by simpa using hbm
      have hsuf' : ∀ k (hk : k < rest.length), b' < k → mask.getD (rest[k]'hk) 0 = 0 :=
        fun k hk hgt => hsuf (k + 1) (by simpa using Nat.succ_lt_succ hk) (Nat.succ_lt_succ hgt)
      rw [ih (idx + 1) _ b' hb' hbm' hsuf']
      wr_omega

/-- `lastIdxInMask` returns the exact unique last contact index `b` of any orthogonal radial path
with `Ω_g` (matching `bX0`, `bY0`, and `bR` in `PlanarStripExtract` and `CropFamily.lean`). -/
theorem lastIdxInMask_eq_unique (mask vs : List ℕ) {b : ℕ} (hb : b < vs.length)
    (hbm : mask.getD (vs[b]'hb) 0 ≠ 0)
    (hsuf : ∀ k (hk : k < vs.length), b < k → mask.getD (vs[k]'hk) 0 = 0) :
    lastIdxInMask mask vs = b := by
  simpa [lastIdxInMask] using lastIdxInMaskAux_eq mask vs 0 0 b hb hbm hsuf

/-- `cropLinkagePathDet` produces the exact pulled-back path `Q_sub` of
`PlanarStripExtract.hcrop_P` (`Lemma107PlanarCrop.lean`) and `hgSub_push`
(`Lemma107PlanarCrop.lean`). -/
theorem cropLinkagePathDet_eq {S_g : Society} {G : Graph} {V E : Set ℕ} {Ω : List ℕ}
    (_emb : SocietyEmbed S_g G V E Ω) {vInvFn eInvFn : ℕ → ℕ} {vInvTab eInvTab : List ℕ}
    (hvTab : ∀ v < G.n, vInvTab.getD v 0 = vInvFn v)
    (heTab : ∀ e < G.m, eInvTab.getD e 0 = eInvFn e)
    {Q : Path} (hQ : Q.IsPathIn G {v | v < G.n} {e | e < G.m})
    {bA bB : ℕ} (hba : bA ≤ Q.verts.length - 1 - bB) (hbend : Q.verts.length - 1 - bB < Q.verts.length) :
    cropLinkagePathDet bA bB vInvTab eInvTab Q =
      pullPath vInvFn eInvFn (Q.subpath bA (Q.verts.length - 1 - bB)) := by
  have hsub := Path.subpath_isPathIn hQ hba hbend
  unfold cropLinkagePathDet pullPath
  congr 1
  · apply List.map_congr_left
    intro v hv
    exact hvTab v (hsub.2.2.2.1 v hv)
  · apply List.map_congr_left
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact heTab _ (hsub.2.2.2.2 ⟨k, hk⟩).1

end

end MinorDecomp
