module

public import MinorDecomp.Wall.Claim13AAlgo
public import MinorDecomp.Wall.Lemma131
public import MinorDecomp.Nest.ScanAlgo
import MinorDecomp.Maps.Basic
import MinorDecomp.Maps.Faces
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Pure Mathematical Bridges for the Word-RAM Algorithm of Lemma 13.1

This file supplies the pure encoding, wall-slicing, compass-relabeling, and face-order bridges used
by the deterministic parameter-linear Word-RAM program for **Lemma 13.1** (`lem:wall-state`,
Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition
in Almost-Linear Time* (version of November 27, 2026):

1. **Encodings and linear dimension bounds**:
   - `SurfaceRendition.encode`, `Cycle.encode`, `encodeCycles`, and exact word-length identities.
   - Linear bounds `R.map.F ≤ R.encode.length`, `R.cells.length ≤ R.encode.length`, and total cell
     port/vertex/edge counts `≤ R.encode.length`.
2. **Top-left wall slicing (`W → W₀ = W.properSubwallAt`)**:
   - Exact correspondence between `wallHorizVerts`/`wallHorizEdges`/`wallVertVerts`/`wallVertEdges`/
     `wallBranchTable` of `W₀` (`Q × Q`, `Q` odd, deleted corners `(0, 2 * Q - 1)` and `(Q - 1, 0)`)
     and the top-left `Q × Q` slice of `W` (`hW × hW`).
   - Exact row-shift witness `r₀ = claim13AR0 p h a + 2` for `candSubwallInterior` inside `W`.
3. **Compass relabeling and edge embedding (`delEdgeToG`, `compEdgeToG`, `relabelRendToCompass`)**:
   - Lifting the induced-compass disk rendition `R_ind` returned by Claim 13.A slot `0` back to an
     vortex-free disk rendition `R` of `B_Z.compassSociety` preserving `IsDiskMap` (every flag
     labeled in `B_Z.compassVerts`, 2-terminal cells have `faceLength = 2`, 3-terminal cells have
     `faceLength = 3`).
   - Exact edge-copy bijection `compEdgeToG : Fin B_Z.compassGraph.m → Fin G.m`.
4. **Automatic cyclic order for `≤ 3` terminals (`appearsAround_of_le_three`)**:
   - Any nodup list of at most three terminals appearing on a face `f` of a valid `NodeMap` already
     satisfies `M.AppearsAround f ports` without re-sorting.
-/

@[expose] public section

open MinorDecomp.Wram

namespace MinorDecomp

/-! ## 1. Encodings and Linear Size Bounds -/

/-- Encode a `SurfaceRendition` as words: `R.map.encode`, then cell count and concatenated
`Cell.encode` records (matching `Rendition.encode` without `outer` and `center`). -/
def SurfaceRendition.encode (R : SurfaceRendition) : List ℕ :=
  R.map.encode ++ R.cells.length :: R.cells.flatMap Cell.encode

/-- Encode a `Cycle` as words: its vertex list then its edge-index list (matching `Path.encode`). -/
def Cycle.encode (C : Cycle) : List ℕ :=
  encList C.verts ++ encList C.edges

/-- Encode a list of cycles as words: the cycle count followed by concatenated `Cycle.encode`. -/
def encodeCycles (Cs : List Cycle) : List ℕ :=
  Cs.length :: Cs.flatMap Cycle.encode

end MinorDecomp

namespace MinorDecomp.Wall

lemma map_encode_length (M : Map) : M.encode.length = 1 + 3 * M.F := by
  simp only [Map.encode, List.cons_append, List.length_cons, List.length_append, List.length_ofFn]
  wr_omega

lemma nodeMap_encode_length (M : NodeMap) : M.encode.length = 1 + 4 * M.F := by
  simp only [NodeMap.encode, List.length_append, List.length_ofFn, map_encode_length]
  wr_omega

lemma cell_encode_length (c : Cell) :
    c.encode.length = c.ports.length + c.verts.length + c.edges.length + 4 := by
  simp only [Cell.encode, encList, List.length_append, List.length_cons, List.length_nil]
  wr_omega

lemma flatMap_cell_encode_ge_four_mul (cs : List Cell) :
    4 * cs.length ≤ (cs.flatMap Cell.encode).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, cell_encode_length, List.length_cons]
    wr_omega

lemma rendition_encode_length (R : Rendition) :
    R.encode.length = 1 + 4 * R.map.F + 2 + (R.cells.flatMap Cell.encode).length + 1 := by
  simp only [Rendition.encode, List.length_append, List.length_cons, List.length_nil,
    nodeMap_encode_length]
  wr_omega

lemma rendition_F_le_encode (R : Rendition) : R.map.F ≤ R.encode.length := by
  rw [rendition_encode_length]; wr_omega

lemma rendition_cells_le_encode (R : Rendition) : R.cells.length ≤ R.encode.length := by
  rw [rendition_encode_length]
  have := flatMap_cell_encode_ge_four_mul R.cells
  wr_omega

lemma surfaceRendition_encode_length (R : SurfaceRendition) :
    R.encode.length = 1 + 4 * R.map.F + 1 + (R.cells.flatMap Cell.encode).length := by
  simp only [SurfaceRendition.encode, List.length_append, List.length_cons, nodeMap_encode_length]
  wr_omega

lemma cycle_encode_length (C : Cycle) :
    C.encode.length = C.verts.length + C.edges.length + 2 := by
  simp only [Cycle.encode, encList, List.length_append, List.length_cons]
  wr_omega

lemma path_encode_length (P : Path) :
    P.encode.length = P.verts.length + P.edges.length + 2 := by
  simp only [Path.encode, encList, List.length_append, List.length_cons]
  wr_omega

/-! ## 2. Top-Left Wall Slicing (`W → W₀ = W.properSubwallAt`) -/

private lemma gv_div {w i j : ℕ} (hj : j < w) : gridVertex w i j / w = i := by
  unfold gridVertex
  rw [show i * w + j = j + w * i by ring, Nat.add_mul_div_left _ _ (by wr_omega),
    Nat.div_eq_of_lt hj, Nat.zero_add]

private lemma gv_mod {w i j : ℕ} (hj : j < w) : gridVertex w i j % w = j := by
  unfold gridVertex
  rw [show i * w + j = j + w * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private lemma properSubwallAt_corner_imp {H Q i j : ℕ} (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H)
    (hi : i < Q) (hj : j < 2 * Q) (hnc : isElemWallCorner Q Q i j = false) :
    isElemWallCorner H H i j = false := by
  have hQmod : Q % 2 = 1 := by rcases hQodd with ⟨m, rfl⟩; wr_omega
  rw [isElemWallCorner_eq_false_iff] at hnc ⊢
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · subst h1; exact hnc.1 ⟨rfl, by wr_omega⟩
  · split_ifs at h2 with hHe
    · wr_omega
    · have hQH' : Q = H := by wr_omega
      subst hQH'; exact hnc.2 ⟨h1, by rw [ite_eq_right_iff.mpr (by intro h; wr_omega)]; exact h2⟩

private lemma isElemWallCorner_odd_iff {Q i j : ℕ} (hQodd : Odd Q) :
    isElemWallCorner Q Q i j = true ↔ (i = 0 ∧ j = 2 * Q - 1) ∨ (i = Q - 1 ∧ j = 0) := by
  have hQmod : Q % 2 = 1 := by rcases hQodd with ⟨m, rfl⟩; wr_omega
  unfold isElemWallCorner
  simp only [hQmod, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq]

private lemma isElemWallCorner_odd_false_iff {Q i j : ℕ} (hQodd : Odd Q) :
    isElemWallCorner Q Q i j = false ↔ ¬ ((i = 0 ∧ j = 2 * Q - 1) ∨ (i = Q - 1 ∧ j = 0)) := by
  have h := isElemWallCorner_odd_iff (Q := Q) (i := i) (j := j) hQodd
  cases hc : isElemWallCorner Q Q i j
  · simp only [hc, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · simp only [hc, true_iff] at h
    exact ⟨fun hf => absurd hf (by decide), fun hn => (hn h).elim⟩

lemma properSubwallAt_wallBranchTable {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    let W₀ := W.properSubwallAt hQodd hQ3 hQH
    ∀ i < Q, ∀ j < 2 * Q,
      (wallBranchTable W₀).getD (i * (2 * Q) + j) 0 =
        if (i = 0 ∧ j = 2 * Q - 1) ∨ (i = Q - 1 ∧ j = 0) then 0
        else (wallBranchTable W).getD (i * (2 * H) + j) 0 := by
  intro W₀ i hi j hj
  have hlen0 : i * (2 * Q) + j < (wallBranchTable W₀).length := by
    rw [wallBranchTable_length]
    have : (i + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_nlinarith
  have hlenH : i * (2 * H) + j < (wallBranchTable W).length := by
    rw [wallBranchTable_length]
    have : (i + 1) * (2 * H) ≤ H * (2 * H) := Nat.mul_le_mul_right _ (by wr_omega)
    wr_nlinarith
  rw [List.getD_eq_getElem _ _ hlen0, List.getD_eq_getElem _ _ hlenH]
  have hdivQ : (i * (2 * Q) + j) / (2 * Q) = i := gv_div hj
  have hmodQ : (i * (2 * Q) + j) % (2 * Q) = j := gv_mod hj
  have hdivH : (i * (2 * H) + j) / (2 * H) = i := gv_div (by wr_omega)
  have hmodH : (i * (2 * H) + j) % (2 * H) = j := gv_mod (by wr_omega)
  by_cases hcor : (i = 0 ∧ j = 2 * Q - 1) ∨ (i = Q - 1 ∧ j = 0)
  · have hcQ : isElemWallCorner Q Q i j = true := (isElemWallCorner_odd_iff hQodd).mpr hcor
    simp only [hcor, ↓reduceIte]
    simp only [wallBranchTable, List.getElem_map, List.getElem_range, hdivQ, hmodQ, hcQ, ↓reduceIte]
  · have hcQ : isElemWallCorner Q Q i j = false := (isElemWallCorner_odd_false_iff hQodd).mpr hcor
    have hcH : isElemWallCorner H H i j = false := properSubwallAt_corner_imp hQodd hQ3 hQH hi hj hcQ
    simp only [hcor, ↓reduceIte]
    simp only [wallBranchTable, List.getElem_map, List.getElem_range, hdivQ, hmodQ, hdivH, hmodH,
      hcQ, hcH, Bool.false_eq_true, ↓reduceIte]
    change W.subdiv.vertMap (gridVertex (2 * H) ((gridVertex (2 * Q) i j) / (2 * Q))
      ((gridVertex (2 * Q) i j) % (2 * Q))) = _
    rw [gv_div hj, gv_mod hj]

lemma properSubwallAt_wallHorizVerts {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    let W₀ := W.properSubwallAt hQodd hQ3 hQH
    ∀ i < Q, ∀ j < 2 * Q - 1,
      wallHorizVerts W₀ (i * (2 * Q - 1) + j) =
        if (i = 0 ∧ j = 2 * Q - 2) ∨ (i = Q - 1 ∧ j = 0) then []
        else wallHorizVerts W (i * (2 * H - 1) + j) := by
  intro W₀ i hi j hj
  have hdivQ : (i * (2 * Q - 1) + j) / (2 * Q - 1) = i := gv_div hj
  have hmodQ : (i * (2 * Q - 1) + j) % (2 * Q - 1) = j := gv_mod hj
  have hdivH : (i * (2 * H - 1) + j) / (2 * H - 1) = i := gv_div (by wr_omega)
  have hmodH : (i * (2 * H - 1) + j) % (2 * H - 1) = j := gv_mod (by wr_omega)
  unfold wallHorizVerts
  simp only [show 2 * Q - 1 ≠ 0 by wr_omega, show 2 * H - 1 ≠ 0 by wr_omega, ↓reduceIte,
    hdivQ, hmodQ, hdivH, hmodH]
  by_cases hcor : (i = 0 ∧ j = 2 * Q - 2) ∨ (i = Q - 1 ∧ j = 0)
  · simp only [hcor, ↓reduceIte]
    rcases hcor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc2 : isElemWallCorner Q Q 0 (2 * Q - 2 + 1) = true :=
        (isElemWallCorner_odd_iff hQodd).mpr (Or.inl ⟨rfl, by wr_omega⟩)
      simp [hc2]
    · have hc1 : isElemWallCorner Q Q (Q - 1) 0 = true :=
        (isElemWallCorner_odd_iff hQodd).mpr (Or.inr ⟨rfl, rfl⟩)
      simp [hc1]
  · have hc1 : isElemWallCorner Q Q i j = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · wr_omega
        · exact hcor (Or.inr ⟨h1, h2⟩)
    have hc2 : isElemWallCorner Q Q i (j + 1) = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcor (Or.inl ⟨h1, by wr_omega⟩)
        · wr_omega
    have hc1H := properSubwallAt_corner_imp hQodd hQ3 hQH hi (by wr_omega) hc1
    have hc2H := properSubwallAt_corner_imp hQodd hQ3 hQH hi (by wr_omega) hc2
    simp only [hcor, ↓reduceIte, hi, show j + 1 < 2 * Q by wr_omega, hc1, hc2,
      show i < H by wr_omega, show j + 1 < 2 * H by wr_omega, hc1H, hc2H, and_self]
    change (W.subdiv.edgePath s(
      gridVertex (2 * H) ((gridVertex (2 * Q) i j) / (2 * Q)) ((gridVertex (2 * Q) i j) % (2 * Q)),
      gridVertex (2 * H) ((gridVertex (2 * Q) i (j + 1)) / (2 * Q))
        ((gridVertex (2 * Q) i (j + 1)) % (2 * Q)))).verts = _
    rw [gv_div (by wr_omega : j < 2 * Q), gv_mod (by wr_omega : j < 2 * Q),
      gv_div (by wr_omega : j + 1 < 2 * Q), gv_mod (by wr_omega : j + 1 < 2 * Q)]

lemma properSubwallAt_wallHorizEdges {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    let W₀ := W.properSubwallAt hQodd hQ3 hQH
    ∀ i < Q, ∀ j < 2 * Q - 1,
      wallHorizEdges W₀ (i * (2 * Q - 1) + j) =
        if (i = 0 ∧ j = 2 * Q - 2) ∨ (i = Q - 1 ∧ j = 0) then []
        else wallHorizEdges W (i * (2 * H - 1) + j) := by
  intro W₀ i hi j hj
  have hdivQ : (i * (2 * Q - 1) + j) / (2 * Q - 1) = i := gv_div hj
  have hmodQ : (i * (2 * Q - 1) + j) % (2 * Q - 1) = j := gv_mod hj
  have hdivH : (i * (2 * H - 1) + j) / (2 * H - 1) = i := gv_div (by wr_omega)
  have hmodH : (i * (2 * H - 1) + j) % (2 * H - 1) = j := gv_mod (by wr_omega)
  unfold wallHorizEdges
  simp only [show 2 * Q - 1 ≠ 0 by wr_omega, show 2 * H - 1 ≠ 0 by wr_omega, ↓reduceIte,
    hdivQ, hmodQ, hdivH, hmodH]
  by_cases hcor : (i = 0 ∧ j = 2 * Q - 2) ∨ (i = Q - 1 ∧ j = 0)
  · simp only [hcor, ↓reduceIte]
    rcases hcor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc2 : isElemWallCorner Q Q 0 (2 * Q - 2 + 1) = true :=
        (isElemWallCorner_odd_iff hQodd).mpr (Or.inl ⟨rfl, by wr_omega⟩)
      simp [hc2]
    · have hc1 : isElemWallCorner Q Q (Q - 1) 0 = true :=
        (isElemWallCorner_odd_iff hQodd).mpr (Or.inr ⟨rfl, rfl⟩)
      simp [hc1]
  · have hc1 : isElemWallCorner Q Q i j = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · wr_omega
        · exact hcor (Or.inr ⟨h1, h2⟩)
    have hc2 : isElemWallCorner Q Q i (j + 1) = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hcor (Or.inl ⟨h1, by wr_omega⟩)
        · wr_omega
    have hc1H := properSubwallAt_corner_imp hQodd hQ3 hQH hi (by wr_omega) hc1
    have hc2H := properSubwallAt_corner_imp hQodd hQ3 hQH hi (by wr_omega) hc2
    simp only [hcor, ↓reduceIte, hi, show j + 1 < 2 * Q by wr_omega, hc1, hc2,
      show i < H by wr_omega, show j + 1 < 2 * H by wr_omega, hc1H, hc2H, and_self]
    change (W.subdiv.edgePath s(
      gridVertex (2 * H) ((gridVertex (2 * Q) i j) / (2 * Q)) ((gridVertex (2 * Q) i j) % (2 * Q)),
      gridVertex (2 * H) ((gridVertex (2 * Q) i (j + 1)) / (2 * Q))
        ((gridVertex (2 * Q) i (j + 1)) % (2 * Q)))).edges = _
    rw [gv_div (by wr_omega : j < 2 * Q), gv_mod (by wr_omega : j < 2 * Q),
      gv_div (by wr_omega : j + 1 < 2 * Q), gv_mod (by wr_omega : j + 1 < 2 * Q)]

lemma properSubwallAt_wallVertVerts {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    let W₀ := W.properSubwallAt hQodd hQ3 hQH
    ∀ i < Q - 1, ∀ j < 2 * Q,
      wallVertVerts W₀ (i * (2 * Q) + j) = wallVertVerts W (i * (2 * H) + j) := by
  -- Note: for odd `Q`, neither `(0, 2 * Q - 1)` (since `0 % 2 ≠ (2*Q-1) % 2`) nor
  -- `(Q - 1, 0)` (since `(Q - 2) % 2 = 1 ≠ 0 % 2`) has a vertical edge anyway!
  intro W₀ i hi j hj
  have hQmod : Q % 2 = 1 := by rcases hQodd with ⟨m, rfl⟩; wr_omega
  have hdivQ : (i * (2 * Q) + j) / (2 * Q) = i := gv_div hj
  have hmodQ : (i * (2 * Q) + j) % (2 * Q) = j := gv_mod hj
  have hdivH : (i * (2 * H) + j) / (2 * H) = i := gv_div (by wr_omega)
  have hmodH : (i * (2 * H) + j) % (2 * H) = j := gv_mod (by wr_omega)
  unfold wallVertVerts
  simp only [show 2 * Q ≠ 0 by wr_omega, show 2 * H ≠ 0 by wr_omega, ↓reduceIte,
    hdivQ, hmodQ, hdivH, hmodH]
  by_cases hpar : i % 2 = j % 2
  · have hc1 : isElemWallCorner Q Q i j = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨h1, _⟩ <;> wr_omega
    have hc2 : isElemWallCorner Q Q (i + 1) j = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> wr_omega
    have hc1H := properSubwallAt_corner_imp hQodd hQ3 hQH (by wr_omega) hj hc1
    have hc2H := properSubwallAt_corner_imp hQodd hQ3 hQH (by wr_omega) hj hc2
    simp only [show i + 1 < Q by wr_omega, hj, hpar, hc1, hc2,
      show i + 1 < H by wr_omega, show j < 2 * H by wr_omega, hc1H, hc2H, and_self, ↓reduceIte]
    change (W.subdiv.edgePath s(
      gridVertex (2 * H) ((gridVertex (2 * Q) i j) / (2 * Q)) ((gridVertex (2 * Q) i j) % (2 * Q)),
      gridVertex (2 * H) ((gridVertex (2 * Q) (i + 1) j) / (2 * Q))
        ((gridVertex (2 * Q) (i + 1) j) % (2 * Q)))).verts = _
    rw [gv_div hj, gv_mod hj, gv_div hj, gv_mod hj]
  · simp [hpar]

lemma properSubwallAt_wallVertEdges {G : Graph} {H Q : ℕ}
    (hQodd : Odd Q) (hQ3 : 3 ≤ Q) (hQH : Q ≤ H) (W : Wall G H H) :
    let W₀ := W.properSubwallAt hQodd hQ3 hQH
    ∀ i < Q - 1, ∀ j < 2 * Q,
      wallVertEdges W₀ (i * (2 * Q) + j) = wallVertEdges W (i * (2 * H) + j) := by
  intro W₀ i hi j hj
  have hQmod : Q % 2 = 1 := by rcases hQodd with ⟨m, rfl⟩; wr_omega
  have hdivQ : (i * (2 * Q) + j) / (2 * Q) = i := gv_div hj
  have hmodQ : (i * (2 * Q) + j) % (2 * Q) = j := gv_mod hj
  have hdivH : (i * (2 * H) + j) / (2 * H) = i := gv_div (by wr_omega)
  have hmodH : (i * (2 * H) + j) % (2 * H) = j := gv_mod (by wr_omega)
  unfold wallVertEdges
  simp only [show 2 * Q ≠ 0 by wr_omega, show 2 * H ≠ 0 by wr_omega, ↓reduceIte,
    hdivQ, hmodQ, hdivH, hmodH]
  by_cases hpar : i % 2 = j % 2
  · have hc1 : isElemWallCorner Q Q i j = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨h1, _⟩ <;> wr_omega
    have hc2 : isElemWallCorner Q Q (i + 1) j = false :=
      (isElemWallCorner_odd_false_iff hQodd).mpr fun h => by rcases h with ⟨h1, _⟩ | ⟨h1, rfl⟩ <;> wr_omega
    have hc1H := properSubwallAt_corner_imp hQodd hQ3 hQH (by wr_omega) hj hc1
    have hc2H := properSubwallAt_corner_imp hQodd hQ3 hQH (by wr_omega) hj hc2
    simp only [show i + 1 < Q by wr_omega, hj, hpar, hc1, hc2,
      show i + 1 < H by wr_omega, show j < 2 * H by wr_omega, hc1H, hc2H, and_self, ↓reduceIte]
    change (W.subdiv.edgePath s(
      gridVertex (2 * H) ((gridVertex (2 * Q) i j) / (2 * Q)) ((gridVertex (2 * Q) i j) % (2 * Q)),
      gridVertex (2 * H) ((gridVertex (2 * Q) (i + 1) j) / (2 * Q))
        ((gridVertex (2 * Q) (i + 1) j) % (2 * Q)))).edges = _
    rw [gv_div hj, gv_mod hj, gv_div hj, gv_mod hj]
  · simp [hpar]

/-! ## 3. Compass Relabeling and Edge-Index Bijection -/

/-- Original `G`-edge indices retained in `deleteVertsGraph G Z` (in monotone order `0 .. G.m - 1`). -/
def delEdgeToG (G : Graph) (Z : Finset ℕ) : List ℕ :=
  (List.range G.m).filter fun j =>
    !(decide ((G.edges.getD j (0, 0)).1 ∈ Z) || decide ((G.edges.getD j (0, 0)).2 ∈ Z))

private lemma filter_range_getD_spec {α : Type*} (d : α) (l : List α) (p : α → Bool) :
    let idxs := (List.range l.length).filter fun j => p (l.getD j d)
    ∃ hlen : idxs.length = (l.filter p).length,
      (∀ k (hk : k < idxs.length), ∃ hlt : idxs[k]'hk < l.length,
        l[idxs[k]'hk]'hlt = (l.filter p)[k]'(hlen ▸ hk) ∧ p (l[idxs[k]'hk]'hlt) = true) ∧
      (∀ j (hj : j < l.length), p (l[j]'hj) = true → j ∈ idxs) ∧
      idxs.Pairwise (· < ·) := by
  induction l with
  | nil => exact ⟨rfl, fun k hk => by simp at hk, fun j hj => by simp at hj, by simp⟩
  | cons a as ih =>
    rcases ih with ⟨hlen_ih, hget_ih, hmem_ih, hpw_ih⟩
    wr_set idxs_as := (List.range as.length).filter fun j => p (as.getD j d)
    have hsplit : ((List.range (a :: as).length).filter fun j => p ((a :: as).getD j d)) =
        (if p a then [0] else []) ++ idxs_as.map (· + 1) := by
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons]
      have hmap : ((List.range as.length).map (· + 1)).filter (fun j => p ((a :: as).getD j d)) =
          idxs_as.map (· + 1) := by
        rw [List.filter_map]; rfl
      rw [hmap]
      cases hpa : p a <;> simp [hpa]
    dsimp only
    rw [hsplit, List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      have hlen : (idxs_as.map (· + 1)).length = (as.filter p).length := by rw [List.length_map]; exact hlen_ih
      refine ⟨hlen, fun k hk => ?_, fun j hj hpj => ?_,
        List.Pairwise.map (· + 1) (fun _ _ h => Nat.succ_lt_succ h) hpw_ih⟩
      · have hk' : k < idxs_as.length := by simpa using hk
        obtain ⟨hlt, hget, hp⟩ := hget_ih k hk'
        refine ⟨by simp [List.getElem_map]; wr_omega, ?_, ?_⟩
        · simp only [List.getElem_map, List.getElem_cons_succ]; exact hget
        · simp only [List.getElem_map, List.getElem_cons_succ]; exact hp
      · cases j with
        | zero => simp [hpa] at hpj
        | succ j' =>
          exact List.mem_map.mpr ⟨j', hmem_ih j' (Nat.lt_of_succ_lt_succ hj) hpj, rfl⟩
    · simp only [↓reduceIte, List.singleton_append]
      have hlen : (0 :: idxs_as.map (· + 1)).length = (a :: as.filter p).length := by
        simp [hlen_ih]
      refine ⟨hlen, fun k hk => ?_, fun j hj hpj => ?_, ?_⟩
      · cases k with
        | zero => exact ⟨Nat.zero_lt_succ _, rfl, hpa⟩
        | succ k' =>
          have hk' : k' < idxs_as.length := by simp at hk; wr_omega
          obtain ⟨hlt, hget, hp⟩ := hget_ih k' hk'
          refine ⟨by simp [List.getElem_map]; wr_omega, ?_, ?_⟩
          · simp only [List.getElem_cons_succ, List.getElem_map]; exact hget
          · simp only [List.getElem_cons_succ, List.getElem_map]; exact hp
      · cases j with
        | zero => exact List.mem_cons_self ..
        | succ j' =>
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j', hmem_ih j' (Nat.lt_of_succ_lt_succ hj) hpj, rfl⟩)
      · rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, List.Pairwise.map (· + 1) (fun _ _ h => Nat.succ_lt_succ h) hpw_ih⟩
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; wr_omega

lemma delEdgeToG_spec (G : Graph) (Z : Finset ℕ) :
    ∃ hlen : (delEdgeToG G Z).length = (deleteVertsGraph G Z).m,
      (∀ k (hk : k < (delEdgeToG G Z).length),
        ∃ hlt : (delEdgeToG G Z)[k]'hk < G.m,
          G.edge ⟨(delEdgeToG G Z)[k]'hk, hlt⟩ = (deleteVertsGraph G Z).edge ⟨k, hlen ▸ hk⟩ ∧
          (G.edge ⟨(delEdgeToG G Z)[k]'hk, hlt⟩).1 ∉ Z ∧
          (G.edge ⟨(delEdgeToG G Z)[k]'hk, hlt⟩).2 ∉ Z) ∧
      (∀ e : Fin G.m, (G.edge e).1 ∉ Z → (G.edge e).2 ∉ Z → e.1 ∈ delEdgeToG G Z) ∧
      (delEdgeToG G Z).Pairwise (· < ·) := by
  obtain ⟨hlen, hget, hmem, hpw⟩ :=
    filter_range_getD_spec (0, 0) G.edges (fun e => !(decide (e.1 ∈ Z) || decide (e.2 ∈ Z)))
  refine ⟨hlen, fun k hk => ?_, fun e h1 h2 => ?_, hpw⟩
  · obtain ⟨hlt, hg, hp⟩ := hget k hk
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hp
    exact ⟨hlt, hg, hp.1, hp.2⟩
  · simp only [Graph.edge] at h1 h2
    exact hmem e.1 e.2 (by simp [h1, h2])

/-- Original `G`-edge indices of `B_Z.compassGraph` obtained by composing `inducedOrigE` with
`delEdgeToG`. -/
def compEdgeToG (G : Graph) (Z : Finset ℕ) (M_comp : List ℕ) : List ℕ :=
  (inducedOrigE (deleteVertsGraph G Z) M_comp).map fun j => (delEdgeToG G Z).getD j 0

private lemma mem_markSet_iff' (M : List ℕ) (v : ℕ) :
    v ∈ markSet M ↔ v < M.length ∧ M.getD v 0 ≠ 0 := Iff.rfl

lemma compassGraph_edges_eq_induced (G : Graph) {h r : ℕ} (W : Wall G h r) {M_comp : List ℕ}
    (hG : G.IsValid) (hMlen : M_comp.length = G.n) (hM : markSet M_comp = W.compassVerts) :
    ∃ hlen : W.compassGraph.m = (inducedOrigE G M_comp).length,
      (∀ k (hk : k < W.compassGraph.m),
        ∃ hlt : (inducedOrigE G M_comp)[k]'(hlen ▸ hk) < G.m,
          W.compassGraph.edge ⟨k, hk⟩ = G.edge ⟨(inducedOrigE G M_comp)[k]'(hlen ▸ hk), hlt⟩ ∧
          (G.edge ⟨(inducedOrigE G M_comp)[k]'(hlen ▸ hk), hlt⟩).1 ∈ W.compassVerts ∧
          (G.edge ⟨(inducedOrigE G M_comp)[k]'(hlen ▸ hk), hlt⟩).2 ∈ W.compassVerts) ∧
      (inducedOrigE G M_comp).Pairwise (· < ·) := by
  classical
  have hp_eq : ∀ e : ℕ × ℕ, e.1 < G.n → e.2 < G.n →
      decide (e.1 ∈ W.compassVerts ∧ e.2 ∈ W.compassVerts) =
        (markPred M_comp e.1 && markPred M_comp e.2) := by
    intro e h1 h2
    have h1' : e.1 ∈ W.compassVerts ↔ markPred M_comp e.1 = true := by
      rw [← hM, mem_markSet_iff']; simp [markPred, hMlen, h1]
    have h2' : e.2 ∈ W.compassVerts ↔ markPred M_comp e.2 = true := by
      rw [← hM, mem_markSet_iff']; simp [markPred, hMlen, h2]
    cases ha : markPred M_comp e.1 <;> cases hb : markPred M_comp e.2 <;> simp [h1', h2', ha, hb]
  have hcomp_edges : W.compassGraph.edges =
      G.edges.filter (fun e => markPred M_comp e.1 && markPred M_comp e.2) := by
    have hfm_eq : ∀ (l : List (ℕ × ℕ)) (p : ℕ × ℕ → Bool),
        (List.finRange l.length).filterMap (fun j => if p (l[j.1]'j.2) then some (l[j.1]'j.2) else none) =
          l.filter p := by
      intro l p
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.filter_cons]
        change (List.finRange (as.length + 1)).filterMap
            (fun j : Fin (as.length + 1) => if p ((a :: as)[j.1]'j.2) then some ((a :: as)[j.1]'j.2) else none) = _
        rw [List.finRange_succ, List.filterMap_cons, List.filterMap_map]
        have htail : (List.finRange as.length).filterMap
            ((fun j : Fin (as.length + 1) => if p ((a :: as)[j.1]'j.2) then some ((a :: as)[j.1]'j.2) else none) ∘ Fin.succ) =
            as.filter p := ih
        rw [htail]
        cases hpa : p a <;> simp [hpa]
    change (List.finRange G.edges.length).filterMap
        (fun j => if decide (G.edges[j.1].1 ∈ W.compassVerts ∧ G.edges[j.1].2 ∈ W.compassVerts) then some G.edges[j.1] else none) = _
    rw [hfm_eq G.edges (fun e => decide (e.1 ∈ W.compassVerts ∧ e.2 ∈ W.compassVerts))]
    apply List.filter_congr
    intro e he
    have hlt := hG e he
    have h1' : e.1 ∈ W.compassVerts ↔ markPred M_comp e.1 = true := by
      rw [← hM, mem_markSet_iff']; simp [markPred, hMlen, hlt.1]
    have h2' : e.2 ∈ W.compassVerts ↔ markPred M_comp e.2 = true := by
      rw [← hM, mem_markSet_iff']; simp [markPred, hMlen, hlt.2]
    by_cases hc : e.1 ∈ W.compassVerts ∧ e.2 ∈ W.compassVerts
    · rw [decide_eq_true hc, h1'.mp hc.1, h2'.mp hc.2]; rfl
    · rw [decide_eq_false hc]
      cases ha : markPred M_comp e.1 <;> cases hb : markPred M_comp e.2
      · rfl
      · rfl
      · rfl
      · exact (hc ⟨h1'.mpr ha, h2'.mpr hb⟩).elim
  obtain ⟨hlen_f, hget_f, _, hpw_f⟩ :=
    filter_range_getD_spec (0, 0) G.edges (fun e => markPred M_comp e.1 && markPred M_comp e.2)
  have horig_eq : inducedOrigE G M_comp =
      (List.range G.edges.length).filter fun j =>
        (markPred M_comp (G.edges.getD j (0, 0)).1 && markPred M_comp (G.edges.getD j (0, 0)).2) := rfl
  have hlen : W.compassGraph.m = (inducedOrigE G M_comp).length := by
    rw [Graph.m, hcomp_edges, horig_eq, hlen_f]
  refine ⟨hlen, fun k hk => ?_, horig_eq ▸ hpw_f⟩
  have hk' : k < (inducedOrigE G M_comp).length := hlen ▸ hk
  obtain ⟨hlt, hget, hp⟩ := hget_f k (horig_eq ▸ hk')
  refine ⟨hlt, ?_, ?_, ?_⟩
  · simp only [Graph.edge, hcomp_edges]; exact hget.symm
  · have := hG _ (List.getElem_mem hlt)
    rw [← hM, mem_markSet_iff']
    simp only [Bool.and_eq_true, markPred] at hp
    exact ⟨hMlen.symm ▸ this.1, of_decide_eq_true hp.1⟩
  · have := hG _ (List.getElem_mem hlt)
    rw [← hM, mem_markSet_iff']
    simp only [Bool.and_eq_true, markPred] at hp
    exact ⟨hMlen.symm ▸ this.2, of_decide_eq_true hp.2⟩

/-- Explicit compass-to-`G` edge embedding via `compEdgeToG G Z M_comp`, matching the exact
Word-RAM lookup `delEdgeToG[origE[j]]`. -/
lemma compEdgeToG_embedding {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 2 ≤ h)
    {Z : Finset ℕ} (B : Wall G h h) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {M_comp : List ℕ}
    (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp = (B.toDeleteVerts hdisjZ).compassVerts) :
    let B_Z := B.toDeleteVerts hdisjZ
    (compEdgeToG G Z M_comp).length = B_Z.compassGraph.m ∧
    (∀ j : Fin B_Z.compassGraph.m, (compEdgeToG G Z M_comp).getD j.1 0 < G.m) ∧
    ∃ (edgeToG : Fin B_Z.compassGraph.m → Fin G.m),
      (∀ j, (edgeToG j).1 = (compEdgeToG G Z M_comp).getD j.1 0) ∧
      Function.Injective edgeToG ∧
      (∀ j, G.edge (edgeToG j) = B_Z.compassGraph.edge j) ∧
      (∀ j, (G.edge (edgeToG j)).1 ∈ B_Z.compassVerts ∧ (G.edge (edgeToG j)).2 ∈ B_Z.compassVerts) ∧
      (∀ e : Fin G.m, (G.edge e).1 ∈ B_Z.compassVerts → (G.edge e).2 ∈ B_Z.compassVerts →
        ∃ j, edgeToG j = e) := by
  intro B_Z
  have hGdel : (deleteVertsGraph G Z).IsValid := fun e he => hG e (List.mem_filter.mp he).1
  obtain ⟨hdel_len, hdel_get, hdel_mem, hdel_pw⟩ := delEdgeToG_spec G Z
  obtain ⟨hcomp_len, hcomp_get, hcomp_pw⟩ :=
    compassGraph_edges_eq_induced (deleteVertsGraph G Z) B_Z hGdel hMlen hM
  have hlen : (compEdgeToG G Z M_comp).length = B_Z.compassGraph.m := by
    simp only [compEdgeToG, List.length_map, hcomp_len]
  have hlt_all : ∀ j : Fin B_Z.compassGraph.m, (compEdgeToG G Z M_comp).getD j.1 0 < G.m := by
    intro j
    have hj1 : j.1 < (compEdgeToG G Z M_comp).length := hlen.symm ▸ j.2
    rw [List.getD_eq_getElem _ _ hj1]
    simp only [compEdgeToG, List.getElem_map]
    obtain ⟨hj_del, _, _, _⟩ := hcomp_get j.1 j.2
    have hjd : (inducedOrigE (deleteVertsGraph G Z) M_comp)[j.1]'(hcomp_len ▸ j.2) < (delEdgeToG G Z).length :=
      hdel_len.symm ▸ hj_del
    rw [List.getD_eq_getElem _ _ hjd]
    exact (hdel_get _ hjd).1
  let edgeToG : Fin B_Z.compassGraph.m → Fin G.m := fun j => ⟨(compEdgeToG G Z M_comp).getD j.1 0, hlt_all j⟩
  have hget_del : ∀ j : Fin B_Z.compassGraph.m,
      ∃ hjd : (inducedOrigE (deleteVertsGraph G Z) M_comp)[j.1]'(hcomp_len ▸ j.2) < (delEdgeToG G Z).length,
        (edgeToG j).1 = (delEdgeToG G Z)[(inducedOrigE (deleteVertsGraph G Z) M_comp)[j.1]'(hcomp_len ▸ j.2)]'hjd := by
    intro j
    obtain ⟨hj_del, _, _, _⟩ := hcomp_get j.1 j.2
    have hjd : (inducedOrigE (deleteVertsGraph G Z) M_comp)[j.1]'(hcomp_len ▸ j.2) < (delEdgeToG G Z).length :=
      hdel_len.symm ▸ hj_del
    refine ⟨hjd, ?_⟩
    dsimp only [edgeToG]
    rw [List.getD_eq_getElem _ _ (hlen.symm ▸ j.2)]
    simp only [compEdgeToG, List.getElem_map]
    rw [List.getD_eq_getElem _ _ hjd]
  have hinj : Function.Injective edgeToG := by
    intro j₁ j₂ heq
    have hv : (edgeToG j₁).1 = (edgeToG j₂).1 := congrArg Fin.val heq
    obtain ⟨h1, hg1⟩ := hget_del j₁
    obtain ⟨h2, hg2⟩ := hget_del j₂
    rw [hg1, hg2] at hv
    have hnd_del : (delEdgeToG G Z).Nodup := hdel_pw.imp (fun h => Nat.ne_of_lt h)
    have hnd_ind : (inducedOrigE (deleteVertsGraph G Z) M_comp).Nodup :=
      hcomp_pw.imp (fun h => Nat.ne_of_lt h)
    have hidx := (List.Nodup.getElem_inj_iff hnd_del).mp hv
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd_ind).mp hidx)
  have heq_edge : ∀ j, G.edge (edgeToG j) = B_Z.compassGraph.edge j := by
    intro j
    obtain ⟨hjd, hgv⟩ := hget_del j
    obtain ⟨hltG, hge, _, _⟩ := hdel_get _ hjd
    obtain ⟨_, hce, _, _⟩ := hcomp_get j.1 j.2
    have hfin : edgeToG j = ⟨(delEdgeToG G Z)[(inducedOrigE (deleteVertsGraph G Z) M_comp)[j.1]'(hcomp_len ▸ j.2)]'hjd, hltG⟩ :=
      Fin.ext hgv
    rw [hfin, hge, ← hce]
  have hcomp_ends : ∀ j, (G.edge (edgeToG j)).1 ∈ B_Z.compassVerts ∧ (G.edge (edgeToG j)).2 ∈ B_Z.compassVerts := by
    intro j
    rw [heq_edge j]
    obtain ⟨_, hce, hc1, hc2⟩ := hcomp_get j.1 j.2
    rw [hce]; exact ⟨hc1, hc2⟩
  have hsurj : ∀ e : Fin G.m, (G.edge e).1 ∈ B_Z.compassVerts → (G.edge e).2 ∈ B_Z.compassVerts →
      ∃ j, edgeToG j = e := by
    intro e hc1 hc2
    have hdz1 := B.compassVerts_disjoint_deleteVerts hh hh hdisjZ _ hc1
    have hdz2 := B.compassVerts_disjoint_deleteVerts hh hh hdisjZ _ hc2
    have he_del : e.1 ∈ delEdgeToG G Z := hdel_mem e hdz1.2 hdz2.2
    rcases List.mem_iff_getElem.mp he_del with ⟨k_del, hk_del, hk_eq⟩
    have hk_m : k_del < (deleteVertsGraph G Z).m := hdel_len ▸ hk_del
    have hge_del : (deleteVertsGraph G Z).edge ⟨k_del, hk_m⟩ = G.edge e := by
      obtain ⟨hltG, hge, _, _⟩ := hdel_get k_del hk_del
      rw [← hge]; congr 1; exact Fin.ext hk_eq
    have hp1 : markPred M_comp ((deleteVertsGraph G Z).edge ⟨k_del, hk_m⟩).1 = true := by
      rw [hge_del]; simp only [markPred, decide_eq_true_eq]
      exact ((mem_markSet_iff' M_comp _).mp (hM.symm ▸ hc1)).2
    have hp2 : markPred M_comp ((deleteVertsGraph G Z).edge ⟨k_del, hk_m⟩).2 = true := by
      rw [hge_del]; simp only [markPred, decide_eq_true_eq]
      exact ((mem_markSet_iff' M_comp _).mp (hM.symm ▸ hc2)).2
    have hk_in : k_del ∈ inducedOrigE (deleteVertsGraph G Z) M_comp := by
      rw [inducedOrigE, mem_subOrigE_iff]
      refine ⟨hk_m, ?_⟩
      have hgD : (deleteVertsGraph G Z).edges.getD k_del (0, 0) = (deleteVertsGraph G Z).edge ⟨k_del, hk_m⟩ :=
        List.getD_eq_getElem _ _ hk_m
      simp only [inducedEdgePred, hgD, hp1, hp2, Bool.and_self]
    rcases List.mem_iff_getElem.mp hk_in with ⟨j, hj, hjeq⟩
    refine ⟨⟨j, hcomp_len.symm ▸ hj⟩, Fin.ext ?_⟩
    obtain ⟨hjd, hgv⟩ := hget_del ⟨j, hcomp_len.symm ▸ hj⟩
    rw [hgv]; simpa only [hjeq] using hk_eq
  exact ⟨hlen, hlt_all, edgeToG, fun _ => rfl, hinj, heq_edge, hcomp_ends, hsurj⟩

/-- Relabel an induced-compass rendition `R_ind` of `compassInducedSociety B_Z M_comp` back to
original vertex IDs via `origV = inducedOrigV G_del M_comp`, keeping `t0, t1, t2, outer, center,
c.edges, c.face` untouched. -/
def relabelRendToCompass (origV : List ℕ) (R_ind : Rendition) : Rendition where
  map := R_ind.map.relabelNodes fun k => origV.getD k 0
  outer := R_ind.outer
  cells := R_ind.cells.map fun c =>
    { ports := c.ports.map fun k => origV.getD k 0
      verts := c.verts.map fun k => origV.getD k 0
      edges := c.edges
      face := c.face }
  center := R_ind.center

/-- Ghost completion of `relabelRendToCompass` for `W.compassSociety` (whose vertex set is
`0 .. G.n - 1`): appends all isolated vertices `v < G.n` outside `W.compassVerts` to cell `0`
so `Rendition.IsRendition W.compassSociety` holds verbatim while leaving `map`, `outer`, `center`,
every cell's `ports`/`edges`/`face`, and `c.verts.filter (· ∈ W.compassVerts)` identical to
`relabelRendToCompass`. -/
noncomputable def relabelRendToCompassGhost {G : Graph} {h : ℕ} (W : Wall G h h)
    (origV : List ℕ) (R_ind : Rendition) : Rendition :=
  letI := Classical.decPred (fun v : ℕ => v ∈ W.compassVerts)
  let R₀ := relabelRendToCompass origV R_ind
  let extra := (List.range G.n).filter fun v => !(decide (v ∈ W.compassVerts))
  { R₀ with
    cells := R₀.cells.mapIdx fun i c =>
      if i = 0 then { c with verts := c.verts ++ extra } else c }

lemma relabelRendToCompassGhost_cells_nonempty {G : Graph} {h : ℕ} (hh : 2 ≤ h)
    (W : Wall G h h) {M_comp : List ℕ} {B_bag : Finset ℕ} {R_ind : Rendition}
    (hFT : FlatTestResult W M_comp B_bag (some R_ind)) :
    0 < R_ind.cells.length := by
  obtain ⟨_, hM, _, hDisk, _, _⟩ := hFT
  obtain ⟨hRind, _⟩ := hDisk
  have hc0 : isElemWallCorner h h 0 0 = false := by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨_, h2⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  have hc1 : isElemWallCorner h h 0 1 = false := by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨_, h2⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  have hadj : (elemWallAdj h h).Adj (gridVertex (2 * h) 0 0) (gridVertex (2 * h) 0 1) :=
    ⟨0, 0, 0, 1, rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega, hc0, hc1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have hP := W.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc0)
    _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc1) hadj
  have hne : W.subdiv.vertMap (gridVertex (2 * h) 0 0) ≠ W.subdiv.vertMap (gridVertex (2 * h) 0 1) :=
    fun heq => hadj.ne (W.subdiv.vertMap_inj _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc0)
      _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc1) heq)
  have hepos : 0 < (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges.length := by
    by_contra h0
    have hlen1 : (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).verts.length = 1 := by
      have := hP.1.2.2.1; wr_omega
    have hfl : (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).first =
        (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).last := by
      rcases h1 : (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).verts with _ | ⟨a, tl⟩
      · exact (hP.1.1 h1).elim
      · rw [h1] at hlen1; cases tl with
        | nil => simp [Path.first, Path.last, h1]
        | cons _ _ => simp at hlen1
    rcases hP.2 with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · exact hne (hf.symm.trans (hfl.trans hl))
    · exact hne (hl.symm.trans (hfl.symm.trans hf))
  obtain ⟨he_lt, _, hjoins⟩ := hP.1.2.2.2.2 ⟨0, hepos⟩
  have hv0 : (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).verts.getD 0 0 ∈ W.compassVerts := by
    have hlt0 : 0 < (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).verts.length := by
      have := hP.1.2.2.1; wr_omega
    rw [List.getD_eq_getElem _ _ hlt0]
    exact W.verts_subset_compassVerts (Or.inr ⟨_, gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc0,
      _, gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc1, hadj, List.getElem_mem hlt0⟩)
  have hv1 : (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).verts.getD 1 0 ∈ W.compassVerts := by
    have hlt1 : 1 < (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).verts.length := by
      have := hP.1.2.2.1; wr_omega
    rw [List.getD_eq_getElem _ _ hlt1]
    exact W.verts_subset_compassVerts (Or.inr ⟨_, gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc0,
      _, gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hc1, hadj, List.getElem_mem hlt1⟩)
  have he_m : 0 < (compassInducedSociety W M_comp).graph.m := by
    change 0 < (inducedGraph G M_comp).m
    rw [inducedGraph, subGraph_m]
    have hmem : (W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges[0]'hepos ∈
        subOrigE G (inducedEdgePred M_comp) := by
      rw [mem_subOrigE_iff]
      refine ⟨he_lt, ?_⟩
      have hge := hjoins
      simp only [Fin.getElem_fin] at hge
      have h1 : (G.edge ⟨(W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges[0]'hepos, he_lt⟩).1 ∈ W.compassVerts := by
        rcases hge with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] <;> assumption
      have h2 : (G.edge ⟨(W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges[0]'hepos, he_lt⟩).2 ∈ W.compassVerts := by
        rcases hge with ⟨_, b⟩ | ⟨_, b⟩ <;> rw [b] <;> assumption
      have hp1 : markPred M_comp (G.edge ⟨(W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges[0]'hepos, he_lt⟩).1 = true :=
        decide_eq_true ((mem_markSet_iff' M_comp _).mp (hM.symm ▸ h1)).2
      have hp2 : markPred M_comp (G.edge ⟨(W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges[0]'hepos, he_lt⟩).2 = true :=
        decide_eq_true ((mem_markSet_iff' M_comp _).mp (hM.symm ▸ h2)).2
      have hg_getD : G.edges.getD ((W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges[0]'hepos) (0, 0) =
          G.edge ⟨(W.subdiv.edgePath s(gridVertex (2 * h) 0 0, gridVertex (2 * h) 0 1)).edges[0]'hepos, he_lt⟩ :=
        List.getD_eq_getElem G.edges (0, 0) he_lt
      simp only [inducedEdgePred, hg_getD, hp1, hp2, Bool.and_self]
    exact List.length_pos_of_mem hmem
  obtain ⟨i, _, _⟩ := hRind.2.2.2.2.2.2.2.2.1 0 he_m
  exact Fin.pos i

/-- Complete specification of `relabelRendToCompassGhost`:
1. It is an vortex-free disk rendition of `W.compassSociety` with every flag labeled in
   `W.compassVerts`, 2-terminal cells having `faceLength = 2`, and 3-terminal cells having
   `faceLength = 3`.
2. Its map, `outer`, `center`, cell count, and every cell's `ports`, `edges`, `face`, and
   `verts.filter (· ∈ W.compassVerts)` coincide identically with `relabelRendToCompass`. -/
theorem relabelRendToCompassGhost_spec {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 2 ≤ h)
    (W : Wall G h h) {M_comp : List ℕ} {B_bag : Finset ℕ} {R_ind : Rendition}
    (hFT : FlatTestResult W M_comp B_bag (some R_ind)) :
    letI := Classical.decPred (fun v : ℕ => v ∈ W.compassVerts)
    let origV := inducedOrigV G M_comp
    let R0 := relabelRendToCompass origV R_ind
    let R := relabelRendToCompassGhost W origV R_ind
    R.IsRendition W.compassSociety ∧
    R.IsOrdinary ∧
    R.map = R0.map ∧
    R.outer = R0.outer ∧
    R.center = R0.center ∧
    (∃ hlen : R.cells.length = R0.cells.length,
      ∀ i (hi : i < R.cells.length),
        (R.cells[i]'hi).ports = (R0.cells[i]'(hlen ▸ hi)).ports ∧
        (R.cells[i]'hi).edges = (R0.cells[i]'(hlen ▸ hi)).edges ∧
        (R.cells[i]'hi).face = (R0.cells[i]'(hlen ▸ hi)).face ∧
        (R.cells[i]'hi).verts.filter (fun v => decide (v ∈ W.compassVerts)) =
          (R0.cells[i]'(hlen ▸ hi)).verts ∧
        (∀ v ∈ (R0.cells[i]'(hlen ▸ hi)).verts, v ∈ W.compassVerts)) ∧
    (∀ z : Fin R.map.F, ∃ v ∈ W.compassVerts, R.map.lab z = some v) ∧
    (∀ c ∈ R.cells, ∀ hc : c.face < R.map.F,
      (c.ports.length = 2 → R.map.faceLength ⟨c.face, hc⟩ = 2) ∧
      (c.ports.length = 3 → R.map.faceLength ⟨c.face, hc⟩ = 3)) := by
  classical
  intro origV R0 R
  have hcells_pos : 0 < R_ind.cells.length := relabelRendToCompassGhost_cells_nonempty hh W hFT
  obtain ⟨hMlen, hM, _, hDisk, _, _⟩ := hFT
  obtain ⟨hRind, hOrdInd, _, _, hDisk4⟩ := hDisk
  have hsites4 : 4 ≤ (compassInducedSociety W M_comp).sites.length := by
    simp [compassInducedSociety]
  obtain ⟨_, hDiskMap⟩ := hDisk4 hsites4
  obtain ⟨hcomp_len, hcomp_get, _⟩ := compassGraph_edges_eq_induced G W hG hMlen hM
  have horig_nd : origV.Nodup := subOrigV_nodup G.n (markPred M_comp)
  have horig_mem : ∀ k < origV.length, origV.getD k 0 ∈ W.compassVerts ∧ origV.getD k 0 < G.n := by
    intro k hk
    have hmem : origV.getD k 0 ∈ origV := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
    have hsp := (mem_subOrigV_iff (n := G.n) (P := markPred M_comp)).mp hmem
    refine ⟨?_, hsp.1⟩
    rw [← hM, mem_markSet_iff']
    exact ⟨hMlen.symm ▸ hsp.1, of_decide_eq_true hsp.2⟩
  have horig_inj : ∀ u v, u < origV.length → v < origV.length →
      origV.getD u 0 = origV.getD v 0 → u = v := by
    intro u v hu hv heq
    rw [List.getD_eq_getElem _ _ hu, List.getD_eq_getElem _ _ hv] at heq
    exact (List.Nodup.getElem_inj_iff horig_nd).mp heq
  have hn_ind : (compassInducedSociety W M_comp).graph.n = origV.length := rfl
  let extra := (List.range G.n).filter fun v => !(decide (v ∈ W.compassVerts))
  have hextra_mem : ∀ v, v ∈ extra ↔ v < G.n ∧ v ∉ W.compassVerts := by
    intro v; simp [extra]
  have hR0_len : R0.cells.length = R_ind.cells.length := List.length_map _
  have hR_len : R.cells.length = R0.cells.length := List.length_mapIdx
  have hR_cell_get : ∀ i (hi : i < R.cells.length),
      let c0 := R0.cells[i]'(hR_len ▸ hi)
      R.cells[i]'hi = if i = 0 then { c0 with verts := c0.verts ++ extra } else c0 := by
    intro i hi
    simp only [R, relabelRendToCompassGhost, List.getElem_mapIdx]
    rfl
  have hR0_cell_fields : ∀ i (hi : i < R_ind.cells.length),
      (R0.cells[i]'(hR0_len.symm ▸ hi)).ports = (R_ind.cells[i]'hi).ports.map (fun k => origV.getD k 0) ∧
      (R0.cells[i]'(hR0_len.symm ▸ hi)).verts = (R_ind.cells[i]'hi).verts.map (fun k => origV.getD k 0) ∧
      (R0.cells[i]'(hR0_len.symm ▸ hi)).edges = (R_ind.cells[i]'hi).edges ∧
      (R0.cells[i]'(hR0_len.symm ▸ hi)).face = (R_ind.cells[i]'hi).face := by
    intro i hi
    simp [R0, relabelRendToCompass]
  have hR0_verts_comp : ∀ i (hi : i < R0.cells.length), ∀ v ∈ (R0.cells[i]'hi).verts, v ∈ W.compassVerts := by
    intro i hi v hv
    have hi' : i < R_ind.cells.length := hR0_len ▸ hi
    simp only [R0, relabelRendToCompass, List.getElem_map, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩
    exact (horig_mem u (hn_ind ▸ (hRind.2.2.2.2.1 _ (List.getElem_mem hi')).2.2.1 u hu)).1
  have hR_fields : ∀ i (hi : i < R.cells.length),
      (R.cells[i]'hi).ports = (R0.cells[i]'(hR_len ▸ hi)).ports ∧
      (R.cells[i]'hi).edges = (R0.cells[i]'(hR_len ▸ hi)).edges ∧
      (R.cells[i]'hi).face = (R0.cells[i]'(hR_len ▸ hi)).face ∧
      (R.cells[i]'hi).verts.filter (fun v => decide (v ∈ W.compassVerts)) =
        (R0.cells[i]'(hR_len ▸ hi)).verts ∧
      (∀ v ∈ (R0.cells[i]'(hR_len ▸ hi)).verts, v ∈ W.compassVerts) := by
    intro i hi
    have hg := hR_cell_get i hi
    have hvc := hR0_verts_comp i (hR_len ▸ hi)
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte] at hg
      rw [hg]
      refine ⟨rfl, rfl, rfl, ?_, hvc⟩
      rw [List.filter_append]
      have h1 : (R0.cells[0]'(hR_len ▸ hi)).verts.filter (fun v => decide (v ∈ W.compassVerts)) =
          (R0.cells[0]'(hR_len ▸ hi)).verts :=
        List.filter_eq_self.mpr fun v hv => decide_eq_true (hvc v hv)
      have h2 : extra.filter (fun v => decide (v ∈ W.compassVerts)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv; simp [(hextra_mem v).mp hv |>.2]
      rw [h1, h2, List.append_nil]
    · simp only [hi0, ↓reduceIte] at hg
      rw [hg]
      refine ⟨rfl, rfl, rfl, List.filter_eq_self.mpr fun v hv => decide_eq_true (hvc v hv), hvc⟩
  have hR_verts_comp_iff : ∀ i (hi : i < R.cells.length) (v : ℕ),
      v ∈ W.compassVerts → (v ∈ (R.cells[i]'hi).verts ↔ v ∈ (R0.cells[i]'(hR_len ▸ hi)).verts) := by
    intro i hi v hv
    have h1 := congrArg (v ∈ ·) (hR_fields i hi).2.2.2.1
    simpa [List.mem_filter, hv] using h1
  have hvalid : R.map.IsValid :=
    R_ind.map.relabelNodes_isValid hRind.1 fun u v hu hv heq =>
      horig_inj u v (hn_ind ▸ hRind.2.2.1 u hu) (hn_ind ▸ hRind.2.2.1 v hv) heq
  have hlab_comp : ∀ z : Fin R.map.F, ∃ v ∈ W.compassVerts, R.map.lab z = some v := by
    intro z
    have hsome := hDiskMap.1 z
    cases h : R_ind.map.lab z with
    | none => simp [h] at hsome
    | some u =>
      have hu : u < origV.length := hn_ind ▸ hRind.2.2.1 u ⟨z, h⟩
      refine ⟨origV.getD u 0, (horig_mem u hu).1, ?_⟩
      change (R_ind.map.lab z).map (fun k => origV.getD k 0) = _
      rw [h]; rfl
  have hnode_comp : ∀ v, R.map.IsNode v → v ∈ W.compassVerts := by
    rintro v ⟨z, hz⟩
    obtain ⟨w, hw, hzw⟩ := hlab_comp z
    have : w = v := Option.some.inj (hzw.symm.trans hz)
    exact this ▸ hw
  have hsites_eq : (compassInducedSociety W M_comp).sites.map (fun k => origV.getD k 0) =
      W.compassSociety.sites := by
    simp only [compassInducedSociety, Wall.compassSociety, Wall.cornerList, List.map_cons, List.map_nil]
    have hc : ∀ i : Fin 4, origV.getD (subNewId (markPred M_comp) (W.corner i)) 0 = W.corner i := fun i => by
      have hcv : W.corner i ∈ W.compassVerts :=
        W.verts_subset_compassVerts (Or.inl ⟨_, elemWallCorner_mem_verts hh hh i, rfl⟩)
      have hlt := W.compassVerts_lt hh hh hcv
      have hp : markPred M_comp (W.corner i) = true :=
        decide_eq_true ((mem_markSet_iff' M_comp _).mp (hM.symm ▸ hcv)).2
      exact subOrigV_getD_subNewId hlt hp
    rw [hc 0, hc 1, hc 2, hc 3]
  have hm_eq : (compassInducedSociety W M_comp).graph.m = W.compassGraph.m := by
    rw [hcomp_len]; exact subGraph_m G (markPred M_comp) _
  have hedge_eq : ∀ j (hj : j < W.compassGraph.m),
      let eI := (compassInducedSociety W M_comp).graph.edge ⟨j, hm_eq.symm ▸ hj⟩
      (origV.getD eI.1 0, origV.getD eI.2 0) = W.compassGraph.edge ⟨j, hj⟩ := by
    intro j hj
    obtain ⟨hlt, hce, _, _⟩ := hcomp_get j hj
    rw [hce]
    have hj_ind : j < (compassInducedSociety W M_comp).graph.m := hm_eq.symm ▸ hj
    have hback := subGraph_edge_back hG (P := markPred M_comp)
      (Q := inducedEdgePred M_comp)
      (fun e hq => by simp [inducedEdgePred] at hq; exact hq) (k := j) hj_ind
    have h1 := hback.2
    have heI : (compassInducedSociety W M_comp).graph.edges.getD j (0, 0) =
        (compassInducedSociety W M_comp).graph.edge ⟨j, hj_ind⟩ :=
      List.getD_eq_getElem _ _ hj_ind
    have horig_j : (inducedOrigE G M_comp).getD j 0 = (inducedOrigE G M_comp)[j]'(hcomp_len ▸ hj) :=
      List.getD_eq_getElem _ _ (hcomp_len ▸ hj)
    have hG_getD : G.edges.getD ((inducedOrigE G M_comp)[j]'(hcomp_len ▸ hj)) (0, 0) =
        G.edge ⟨(inducedOrigE G M_comp)[j]'(hcomp_len ▸ hj), hlt⟩ :=
      List.getD_eq_getElem _ _ hlt
    change (origV.getD ((compassInducedSociety W M_comp).graph.edge ⟨j, hj_ind⟩).1 0,
            origV.getD ((compassInducedSociety W M_comp).graph.edge ⟨j, hj_ind⟩).2 0) = _
    rw [← heI, ← hG_getD, ← horig_j]
    exact h1
  have hR_isRend : R.IsRendition W.compassSociety := by
    refine ⟨hvalid, hRind.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := (R_ind.map.relabelNodes_isNode_iff _ v).mp hv
      exact (horig_mem u (hn_ind ▸ hRind.2.2.1 u hu)).2
    · obtain ⟨ho, happ⟩ := hRind.2.2.2.1
      exact ⟨ho, hsites_eq ▸ R_ind.map.relabelNodes_appearsAround happ (fun k => origV.getD k 0)⟩
    · intro c hc
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hi' : i < R_ind.cells.length := hR0_len ▸ hR_len ▸ hi
      obtain ⟨hnd, hsub, hlt, hf, happ⟩ := hRind.2.2.2.2.1 _ (List.getElem_mem hi')
      have hflds := hR_fields i hi
      have h0f := hR0_cell_fields i hi'
      have hfe_ind : (R.cells[i]'hi).face = (R_ind.cells[i]'hi').face := hflds.2.2.1.trans h0f.2.2.2
      have hsub0 : ∀ v ∈ (R0.cells[i]'(hR_len ▸ hi)).verts, v ∈ (R.cells[i]'hi).verts := fun v hv =>
        (hR_verts_comp_iff i hi v (hflds.2.2.2.2 v hv)).mpr hv
      refine ⟨?_, ?_, ?_, hfe_ind.symm ▸ hf, ?_⟩
      · rw [hflds.1, h0f.1]
        exact hnd.map_on fun a ha b hb heq =>
          horig_inj a b (hn_ind ▸ hlt a (hsub a ha)) (hn_ind ▸ hlt b (hsub b hb)) heq
      · intro v hv
        rw [hflds.1, h0f.1] at hv
        apply hsub0
        rw [h0f.2.1]
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact List.mem_map.mpr ⟨u, hsub u hu, rfl⟩
      · intro v hv
        have hg := hR_cell_get i hi
        rw [hg] at hv
        split_ifs at hv
        · rcases List.mem_append.mp hv with hv0 | hvx
          · rw [h0f.2.1] at hv0
            rcases List.mem_map.mp hv0 with ⟨u, hu, rfl⟩; exact (horig_mem u (hn_ind ▸ hlt u hu)).2
          · exact ((hextra_mem v).mp hvx).1
        · rw [h0f.2.1] at hv
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩; exact (horig_mem u (hn_ind ▸ hlt u hu)).2
      · rw [hflds.1, h0f.1]
        have hfeq : (⟨(R.cells[i]'hi).face, hfe_ind.symm ▸ hf⟩ : Fin R.map.F) = ⟨(R_ind.cells[i]'hi').face, hf⟩ :=
          Fin.ext hfe_ind
        rw [hfeq]
        exact R_ind.map.relabelNodes_appearsAround happ _
    · intro c hc hcf hof hsf
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hi' : i < R_ind.cells.length := hR0_len ▸ hR_len ▸ hi
      have hfe : (R.cells[i]'hi).face = (R_ind.cells[i]'hi').face :=
        (hR_fields i hi).2.2.1.trans (hR0_cell_fields i hi').2.2.2
      have hfeq : (⟨(R.cells[i]'hi).face, hcf⟩ : Fin R_ind.map.F) = ⟨(R_ind.cells[i]'hi').face, hfe ▸ hcf⟩ :=
        Fin.ext hfe
      exact hRind.2.2.2.2.2.1 _ (List.getElem_mem hi') (hfe ▸ hcf) hof (hfeq ▸ hsf)
    · intro i j hij hi hj hsf
      have hi' : i.1 < R_ind.cells.length := hR0_len ▸ hR_len ▸ i.2
      have hj' : j.1 < R_ind.cells.length := hR0_len ▸ hR_len ▸ j.2
      have hne' : (⟨i.1, hi'⟩ : Fin R_ind.cells.length) ≠ ⟨j.1, hj'⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hfi : (R.cells[i]).face = (R_ind.cells[i.1]'hi').face :=
        (hR_fields i.1 i.2).2.2.1.trans (hR0_cell_fields i.1 hi').2.2.2
      have hfj : (R.cells[j]).face = (R_ind.cells[j.1]'hj').face :=
        (hR_fields j.1 j.2).2.2.1.trans (hR0_cell_fields j.1 hj').2.2.2
      have h1 : (⟨(R.cells[i]).face, hi⟩ : Fin R_ind.map.F) = ⟨(R_ind.cells[i.1]'hi').face, hfi ▸ hi⟩ := Fin.ext hfi
      have h2 : (⟨(R.cells[j]).face, hj⟩ : Fin R_ind.map.F) = ⟨(R_ind.cells[j.1]'hj').face, hfj ▸ hj⟩ := Fin.ext hfj
      exact hRind.2.2.2.2.2.2.1 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne' (hfi ▸ hi) (hfj ▸ hj) (h1 ▸ h2 ▸ hsf)
    · intro c hc j hj
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hi' : i < R_ind.cells.length := hR0_len ▸ hR_len ▸ hi
      have hflds := hR_fields i hi
      have h0f := hR0_cell_fields i hi'
      have hj0 : j ∈ (R_ind.cells[i]'hi').edges := by rw [← h0f.2.2.1, ← hflds.2.1]; exact hj
      obtain ⟨hjm, hv1, hv2⟩ := hRind.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi') j hj0
      have hjm' : j < W.compassGraph.m := hm_eq ▸ hjm
      have he := hedge_eq j hjm'
      have hsub0 : ∀ v ∈ (R0.cells[i]'(hR_len ▸ hi)).verts, v ∈ (R.cells[i]'hi).verts := fun v hv =>
        (hR_verts_comp_iff i hi v (hflds.2.2.2.2 v hv)).mpr hv
      refine ⟨hjm', hsub0 _ ?_, hsub0 _ ?_⟩
      · rw [h0f.2.1]
        have h1 := congrArg Prod.fst he
        change origV.getD ((compassInducedSociety W M_comp).graph.edge ⟨j, hm_eq.symm ▸ hjm'⟩).1 0 =
          (W.compassSociety.graph.edge ⟨j, hjm'⟩).1 at h1
        rw [← h1]
        exact List.mem_map.mpr ⟨_, hv1, rfl⟩
      · rw [h0f.2.1]
        have h2 := congrArg Prod.snd he
        change origV.getD ((compassInducedSociety W M_comp).graph.edge ⟨j, hm_eq.symm ▸ hjm'⟩).2 0 =
          (W.compassSociety.graph.edge ⟨j, hjm'⟩).2 at h2
        rw [← h2]
        exact List.mem_map.mpr ⟨_, hv2, rfl⟩
    · intro j hj
      obtain ⟨i, hi_mem, hi_u⟩ := hRind.2.2.2.2.2.2.2.2.1 j (hm_eq.symm ▸ hj)
      have hiR : i.1 < R.cells.length := by rw [hR_len, hR0_len]; exact i.2
      refine ⟨⟨i.1, hiR⟩, ?_, fun i' hi' => ?_⟩
      · rw [Fin.getElem_fin, (hR_fields i.1 hiR).2.1, (hR0_cell_fields i.1 i.2).2.2.1]
        exact hi_mem
      · have hi'_lt : i'.1 < R_ind.cells.length := hR0_len ▸ hR_len ▸ i'.2
        rw [Fin.getElem_fin, (hR_fields i'.1 i'.2).2.1, (hR0_cell_fields i'.1 hi'_lt).2.2.1] at hi'
        exact Fin.ext (by simpa using congrArg Fin.val (hi_u ⟨i'.1, hi'_lt⟩ hi'))
    · intro v hv
      by_cases hvc : v ∈ W.compassVerts
      · have hp : markPred M_comp v = true :=
          decide_eq_true ((mem_markSet_iff' M_comp v).mp (hM.symm ▸ hvc)).2
        have hlt_u : subNewId (markPred M_comp) v < (compassInducedSociety W M_comp).graph.n :=
          subNewId_lt hv hp
        have hback : origV.getD (subNewId (markPred M_comp) v) 0 = v := subOrigV_getD_subNewId hv hp
        rcases hRind.2.2.2.2.2.2.2.2.2.1 _ hlt_u with hnd | ⟨c0, hc0, hvc0⟩
        · exact Or.inl ((R_ind.map.relabelNodes_isNode_iff _ v).mpr ⟨_, hnd, hback⟩)
        · rcases List.mem_iff_getElem.mp hc0 with ⟨i, hi, rfl⟩
          have hiR : i < R.cells.length := by rw [hR_len, hR0_len]; exact hi
          refine Or.inr ⟨R.cells[i]'hiR, List.getElem_mem hiR, (hR_verts_comp_iff i hiR v hvc).mpr ?_⟩
          rw [(hR0_cell_fields i hi).2.1]
          exact List.mem_map.mpr ⟨_, hvc0, hback⟩
      · have h0R : 0 < R.cells.length := by rw [hR_len, hR0_len]; exact hcells_pos
        refine Or.inr ⟨R.cells[0]'h0R, List.getElem_mem h0R, ?_⟩
        rw [hR_cell_get 0 h0R]
        simp only [↓reduceIte, List.mem_append]
        exact Or.inr ((hextra_mem v).mpr ⟨hv, hvc⟩)
    · intro c hc v hv hnd
      rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
      have hi' : i < R_ind.cells.length := hR0_len ▸ hR_len ▸ hi
      have hvc : v ∈ W.compassVerts := hnode_comp v hnd
      have hv0 := (hR_verts_comp_iff i hi v hvc).mp hv
      rw [(hR0_cell_fields i hi').2.1] at hv0
      rcases List.mem_map.mp hv0 with ⟨u, hu, rfl⟩
      obtain ⟨w, hw, hwu⟩ := (R_ind.map.relabelNodes_isNode_iff _ _).mp hnd
      have huw : w = u := horig_inj w u (hn_ind ▸ hRind.2.2.1 w hw)
        (hn_ind ▸ (hRind.2.2.2.2.1 _ (List.getElem_mem hi')).2.2.1 u hu) hwu
      rw [huw] at hw
      have hup : u ∈ (R_ind.cells[i]'hi').ports :=
        hRind.2.2.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem hi') u hu hw
      rw [(hR_fields i hi).1, (hR0_cell_fields i hi').1]
      exact List.mem_map.mpr ⟨u, hup, rfl⟩
    · intro i j hij v hvi hvj
      have hi' : i.1 < R_ind.cells.length := hR0_len ▸ hR_len ▸ i.2
      have hj' : j.1 < R_ind.cells.length := hR0_len ▸ hR_len ▸ j.2
      have hne' : (⟨i.1, hi'⟩ : Fin R_ind.cells.length) ≠ ⟨j.1, hj'⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hvc : v ∈ W.compassVerts := by
        by_cases hi0 : i.1 = 0
        · have hj0 : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
          have hgj := hR_cell_get j.1 j.2
          simp only [hj0, ↓reduceIte] at hgj
          exact hR0_verts_comp j.1 (hR_len ▸ j.2) v (hgj ▸ hvj)
        · have hgi := hR_cell_get i.1 i.2
          simp only [hi0, ↓reduceIte] at hgi
          exact hR0_verts_comp i.1 (hR_len ▸ i.2) v (hgi ▸ hvi)
      have hvi0 := (hR_verts_comp_iff i.1 i.2 v hvc).mp hvi
      have hvj0 := (hR_verts_comp_iff j.1 j.2 v hvc).mp hvj
      rw [(hR0_cell_fields i.1 hi').2.1] at hvi0
      rw [(hR0_cell_fields j.1 hj').2.1] at hvj0
      rcases List.mem_map.mp hvi0 with ⟨ui, hui, rfl⟩
      rcases List.mem_map.mp hvj0 with ⟨uj, huj, heq⟩
      have huij : uj = ui := horig_inj uj ui
        (hn_ind ▸ (hRind.2.2.2.2.1 _ (List.getElem_mem hj')).2.2.1 uj huj)
        (hn_ind ▸ (hRind.2.2.2.2.1 _ (List.getElem_mem hi')).2.2.1 ui hui) heq
      rw [huij] at huj
      exact (R_ind.map.relabelNodes_isNode_iff _ _).mpr
        ⟨ui, hRind.2.2.2.2.2.2.2.2.2.2.2 ⟨i.1, hi'⟩ ⟨j.1, hj'⟩ hne' ui hui huj, rfl⟩
  have hOrd : R.IsOrdinary := by
    intro c hc
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    have hi' : i < R_ind.cells.length := hR0_len ▸ hR_len ▸ hi
    rw [(hR_fields i hi).1, (hR0_cell_fields i hi').1, List.length_map]
    exact hOrdInd _ (List.getElem_mem hi')
  have hfl : ∀ c ∈ R.cells, ∀ hc : c.face < R.map.F,
      (c.ports.length = 2 → R.map.faceLength ⟨c.face, hc⟩ = 2) ∧
      (c.ports.length = 3 → R.map.faceLength ⟨c.face, hc⟩ = 3) := by
    intro c hc hcf
    rcases List.mem_iff_getElem.mp hc with ⟨i, hi, rfl⟩
    have hi' : i < R_ind.cells.length := hR0_len ▸ hR_len ▸ hi
    have hflds := hR_fields i hi
    have h0f := hR0_cell_fields i hi'
    have hplen : (R.cells[i]'hi).ports.length = (R_ind.cells[i]'hi').ports.length := by
      rw [hflds.1, h0f.1, List.length_map]
    have hfe : (R.cells[i]'hi).face = (R_ind.cells[i]'hi').face := hflds.2.2.1.trans h0f.2.2.2
    have hfl_eq : R.map.faceLength ⟨(R.cells[i]'hi).face, hcf⟩ =
        R_ind.map.faceLength ⟨(R_ind.cells[i]'hi').face, hfe ▸ hcf⟩ := by
      change R_ind.map.faceLength ⟨(R.cells[i]'hi).face, hcf⟩ = _
      congr 1; exact Fin.ext hfe
    rw [hplen, hfl_eq]
    have hdm := hDiskMap.2.2.2 (R_ind.cells[i]'hi') (List.getElem_mem hi') (hfe ▸ hcf)
    exact ⟨hdm.2, hdm.1⟩
  exact ⟨hR_isRend, hOrd, rfl, rfl, rfl, ⟨hR_len, fun i hi => hR_fields i hi⟩, hlab_comp, hfl⟩

/-! ## 4. Automatic Cyclic Order for `≤ 3` Terminals -/

/-- Any nodup list of at most 3 terminals all appearing on face `f` of a valid `NodeMap` already
satisfies `M.AppearsAround f ports` (in either cyclic direction), with no re-sorting needed. -/
theorem appearsAround_of_le_three {M : NodeMap} (hM : M.IsValid) {f : Fin M.F} {ports : List ℕ}
    (hnd : ports.Nodup) (hle : ports.length ≤ 3)
    (hmem : ∀ v ∈ ports, ∃ z : Fin M.F, M.SameFace z f ∧ M.lab z = some v) :
    M.AppearsAround f ports := by
  have ht0_iter : ∀ k (y : Fin M.F), M.t0 (M.faceStep^[k] (M.t0 y)) = M.faceStepInv^[k] y := by
    intro k y
    induction k with
    | zero => exact hM.1.t0_t0 y
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      simp [Map.faceStep, Map.faceStepInv]
  have horb_of_mem : ∀ v ∈ ports, ∀ x : Fin M.F, M.SameFace f x →
      ∃ k < M.faceLength x, M.lab (M.faceStep^[k] x) = some v := by
    intro v hv x hfx
    obtain ⟨z, hzf, hzl⟩ := hmem v hv
    have hxz : M.SameFace x z := hfx.symm.trans hzf.symm
    rcases hM.1.sameFace_iff_orbits.mp hxz with horb | horb
    · obtain ⟨k, hk, hkeq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb
      exact ⟨k, hk, hkeq ▸ hzl⟩
    · have horb1 : M.SameFaceOrbit x (M.t1 z) := by
        obtain ⟨k, hk⟩ := horb
        have hinv : M.faceStepInv^[k] x = M.t0 z := by rw [← ht0_iter k x, hk]
        have hback : M.faceStep^[k] (M.t0 z) = x := by rw [← hinv, hM.1.faceStep_iterate_faceStepInv]
        obtain ⟨m, hm⟩ := hM.1.sameFaceOrbit_symm ⟨k, hback⟩
        exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, Map.faceStep, hM.1.t0_t0]⟩
      obtain ⟨k, hk, hkeq⟩ := hM.1.exists_lt_faceLength_of_sameFaceOrbit horb1
      exact ⟨k, hk, by rw [hkeq, (hM.2.1 z).1, hzl]⟩
  match ports with
  | [] =>
    exact ⟨f, M.sameFace_refl f, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | [a] =>
    obtain ⟨ka, hka, hlab_a⟩ := horb_of_mem a (by simp) f (M.sameFace_refl f)
    refine ⟨f, M.sameFace_refl f, fun _ => ka, fun i j hij => ?_, fun _ => hka, fun i => ?_⟩
    · have hi : i.1 < 1 := i.2
      have hj : j.1 < 1 := j.2
      have : i.1 < j.1 := hij
      wr_omega
    · simp [hlab_a]
  | [a, b] =>
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
    obtain ⟨ka, hka, hlab_a⟩ := horb_of_mem a (by simp) f (M.sameFace_refl f)
    obtain ⟨kb, hkb, hlab_b⟩ := horb_of_mem b (by simp) f (M.sameFace_refl f)
    have hne : ka ≠ kb := fun h => hnd.1 (Option.some.inj (hlab_a.symm.trans (h ▸ hlab_b)))
    by_cases hlt : ka < kb
    · refine ⟨f, M.sameFace_refl f, fun i => if i.1 = 0 then ka else kb, ?_, ?_, ?_⟩
      · intro i j hij
        have hi : i.1 < 2 := i.2
        have hj : j.1 < 2 := j.2
        have h1 : i.1 = 0 := by wr_omega
        have h2 : j.1 = 1 := by wr_omega
        simp [h1, h2, hlt]
      · intro i; dsimp only; split_ifs <;> assumption
      · intro i
        have hi : i.1 < 2 := i.2
        rcases (by wr_omega : i.1 = 0 ∨ i.1 = 1) with h | h <;> simp [h, hlab_a, hlab_b]
    · have hba : M.AppearsAround f [b, a] := by
        refine ⟨f, M.sameFace_refl f, fun i => if i.1 = 0 then kb else ka, ?_, ?_, ?_⟩
        · intro i j hij
          have hi : i.1 < 2 := i.2
          have hj : j.1 < 2 := j.2
          have h1 : i.1 = 0 := by wr_omega
          have h2 : j.1 = 1 := by wr_omega
          simp [h1, h2]; wr_omega
        · intro i; dsimp only; split_ifs <;> assumption
        · intro i
          have hi : i.1 < 2 := i.2
          rcases (by wr_omega : i.1 = 0 ∨ i.1 = 1) with h | h <;> simp [h, hlab_a, hlab_b]
      exact hM.appearsAround_reverse_iff.mp (by simpa using hba)
  | [a, b, c] =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true] at hnd
    obtain ⟨⟨hab, hac⟩, hbc⟩ := hnd
    obtain ⟨ka, hka, hlab_a⟩ := horb_of_mem a (by simp) f (M.sameFace_refl f)
    obtain ⟨kb, hkb, hlab_b⟩ := horb_of_mem b (by simp) f (M.sameFace_refl f)
    obtain ⟨kc, hkc, hlab_c⟩ := horb_of_mem c (by simp) f (M.sameFace_refl f)
    have hkab : ka ≠ kb := fun h => hab (Option.some.inj (hlab_a.symm.trans (h ▸ hlab_b)))
    have hkac : ka ≠ kc := fun h => hac (Option.some.inj (hlab_a.symm.trans (h ▸ hlab_c)))
    have hkbc : kb ≠ kc := fun h => hbc.1 (Option.some.inj (hlab_b.symm.trans (h ▸ hlab_c)))
    have hmk : ∀ x y z kx ky kz, kx < ky → ky < kz →
        kx < M.faceLength f → ky < M.faceLength f → kz < M.faceLength f →
        M.lab (M.faceStep^[kx] f) = some x → M.lab (M.faceStep^[ky] f) = some y →
        M.lab (M.faceStep^[kz] f) = some z → M.AppearsAround f [x, y, z] := by
      intro x y z kx ky kz h1 h2 hkx hky hkz hlx hly hlz
      refine ⟨f, M.sameFace_refl f, fun i => if i.1 = 0 then kx else if i.1 = 1 then ky else kz, ?_, ?_, ?_⟩
      · intro i j hij
        have hi : i.1 < 3 := i.2
        have hj : j.1 < 3 := j.2
        have hij' : i.1 < j.1 := hij
        rcases (by wr_omega : i.1 = 0 ∨ i.1 = 1) with h | h <;>
          rcases (by wr_omega : j.1 = 1 ∨ j.1 = 2) with g | g <;>
          simp [h, g] <;> wr_omega
      · intro i; dsimp only; split_ifs <;> assumption
      · intro i
        have hi : i.1 < 3 := i.2
        rcases (by wr_omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2) with h | h | h <;>
          simp [h, hlx, hly, hlz]
    by_cases h1 : ka < kb
    · by_cases h2 : kb < kc
      · exact hmk a b c ka kb kc h1 h2 hka hkb hkc hlab_a hlab_b hlab_c
      · by_cases h3 : ka < kc
        · have h := hmk a c b ka kc kb h3 (by wr_omega) hka hkc hkb hlab_a hlab_c hlab_b
          have hrev : M.AppearsAround f [b, c, a] := hM.appearsAround_reverse_iff.mpr (by simpa using h)
          simpa [List.rotate] using M.appearsAround_rotate hM.1 2 hrev
        · have h := hmk c a b kc ka kb (by wr_omega) h1 hkc hka hkb hlab_c hlab_a hlab_b
          simpa [List.rotate] using M.appearsAround_rotate hM.1 1 h
    · by_cases h2 : ka < kc
      · have h := hmk b a c kb ka kc (by wr_omega) h2 hkb hka hkc hlab_b hlab_a hlab_c
        have hrev : M.AppearsAround f [c, a, b] := hM.appearsAround_reverse_iff.mpr (by simpa using h)
        simpa [List.rotate] using M.appearsAround_rotate hM.1 1 hrev
      · by_cases h3 : kb < kc
        · have h := hmk b c a kb kc ka h3 (by wr_omega) hkb hkc hka hlab_b hlab_c hlab_a
          simpa [List.rotate] using M.appearsAround_rotate hM.1 2 h
        · have h := hmk c b a kc kb ka (by wr_omega) (by wr_omega) hkc hkb hka hlab_c hlab_b hlab_a
          exact hM.appearsAround_reverse_iff.mpr (by simpa using h)
  | _ :: _ :: _ :: _ :: _ => simp at hle; wr_omega

end MinorDecomp.Wall
