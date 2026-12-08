module

public import MinorDecomp.Wall.Lemma131PrepDriver
public import MinorDecomp.Wall.Lemma131RadialsAlgo
public import MinorDecomp.Wall.Lemma131SphereDriver
public import MinorDecomp.Wall.Lemma131WorkDriver
import MinorDecomp.Wram.FastArithHook

/-!
# Wall-Slicing, Layer-Cycle, and Core-Cell Pure Bridge for Lemma 13.1

This file bridges the concrete wall-CSR arrays, `WallDesc` descriptors, and layer-tracing lists
produced by the Word-RAM procedures for **Lemma 13.1** (`lem:wall-state`, Section 13) of M.
Hajiaghayi and M. JafariRaviz, *Graph Minor Decomposition in Almost-Linear Time* (version of
November 27, 2026) to the mathematical wall definitions:

1. `toDeleteVerts_layerCycle_verts` & `toDeleteVerts_rowSubpathLeft_verts`: `Wall.toDeleteVerts`
   preserves all vertex lists of layer cycles and leftward row subpaths.
2. `candSubwallInterior_step_eq`: each adjacent step `(r₁, c₁) → (r₂, c₂)` of an interior subwall
   `B` inside `W₀` matches `B.subdiv.orientEdgePath` verbatim.
4. `layerRaw_eq_layerCycle`, `layerCycleComp_spec`, and `readCoreCellVal_eq_cellOfEdge`: every
   traced layer `1 ≤ ℓ ≤ σ + 7` is a valid grounded cycle in `B_Z.compassGraph` with vertices equal
   to `(B_Z.layerCycle ℓ).verts`, and `readCoreCellVal` returns the exact cell index owning edge `0`
   of layer `σ + 7`.
-/

namespace MinorDecomp.Wall

open GraphMinor MinorDecomp.Wram

/-! ## 1. Wall-Slicing and `toDeleteVerts` Vertex Preservation -/

private lemma toDeleteVerts_orientEdgePath_verts' {G : Graph} {h r : ℕ} (B : Wall G h r)
    {Z : Finset ℕ} (hdisj : Disjoint B.verts (Z : Set ℕ)) {u v : ℕ}
    (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r) (hadj : (elemWallAdj h r).Adj u v) :
    ((B.toDeleteVerts hdisj).subdiv.orientEdgePath u v).verts =
      (B.subdiv.orientEdgePath u v).verts := by
  have hev := B.toDeleteVerts_edgePath_verts hdisj hu hv hadj
  have hvm := B.toDeleteVerts_vertMap hdisj u
  unfold Subdivision.orientEdgePath
  dsimp only
  have h1 : ((B.toDeleteVerts hdisj).subdiv.edgePath s(u, v)).first =
      (B.subdiv.edgePath s(u, v)).first := by
    simp only [Path.first, hev]
  rw [h1, hvm]
  split_ifs
  · exact hev
  · simp only [Path.rev, hev]

public lemma toDeleteVerts_layerCycle_verts {G : Graph} {h : ℕ} (hodd : Odd h)
    {ℓ : ℕ} (hl : 2 * ℓ + 2 < h) (B : Wall G h h) {Z : Finset ℕ}
    (hdisj : Disjoint B.verts (Z : Set ℕ)) :
    ((B.toDeleteVerts hdisj).layerCycle ℓ).verts = (B.layerCycle ℓ).verts := by
  simp only [Wall.layerCycle, Subdivision.liftElemCycle]
  congr 1; funext i
  have hpos : 0 < (elemWallLayerVerts h ℓ).length := Fin.pos i
  rw [toDeleteVerts_orientEdgePath_verts' B hdisj
    (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem i.2))
    (elemWallLayerVerts_mem_verts hodd hl (List.getElem_mem (Nat.mod_lt _ hpos)))
    (elemWallLayerVerts_adj hodd hl i.1 i.2)]

public lemma toDeleteVerts_rowSubpathLeft_verts {G : Graph} {h w : ℕ} (B : Wall G h w)
    {Z : Finset ℕ} (hdisj : Disjoint B.verts (Z : Set ℕ))
    {r jHi jLo : ℕ} (hr1 : 0 < r) (hr2 : r + 1 < h) (hjle : jLo ≤ jHi) (hjHi : jHi < 2 * w) :
    ((B.toDeleteVerts hdisj).rowSubpathLeft r jHi jLo).verts = (B.rowSubpathLeft r jHi jLo).verts := by
  have hgen : ∀ l : List ℕ,
      (∀ u ∈ l, u ∈ elemWallVerts h w) →
      (∀ i (hi : i + 1 < l.length), (elemWallAdj h w).Adj (l[i]'(by wr_omega)) (l[i + 1]'hi)) →
      ((B.toDeleteVerts hdisj).subdiv.liftElemPath l).verts = (B.subdiv.liftElemPath l).verts := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons u rest ih =>
      intro hmem hadj
      cases rest with
      | nil => simp [Subdivision.liftElemPath, B.toDeleteVerts_vertMap hdisj]
      | cons v rest' =>
        simp only [Subdivision.liftElemPath]
        rw [toDeleteVerts_orientEdgePath_verts' B hdisj
          (hmem u (by simp)) (hmem v (by simp)) (hadj 0 (by simp)),
          ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
            (fun i hi => hadj (i + 1) (by simpa using hi))]
  have hnc : ∀ c < 2 * w, isElemWallCorner h w r c = false := fun c _ => by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  apply hgen
  · intro u hu
    rcases List.mem_map.mp hu with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    exact gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) (hnc _ (by wr_omega))
  · intro i hi
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact ⟨r, jHi - i, r, jHi - (i + 1), rfl, rfl, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
      hnc _ (by wr_omega), hnc _ (by wr_omega), Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩

/-! ## 2. Coordinate-Step Correspondence on Interior Subwalls -/

private lemma gv_div' {w i j : ℕ} (hj : j < w) : gridVertex w i j / w = i := by
  unfold gridVertex
  rw [show i * w + j = j + w * i by ring, Nat.add_mul_div_left _ _ (by wr_omega),
    Nat.div_eq_of_lt hj, Nat.zero_add]

private lemma gv_mod' {w i j : ℕ} (hj : j < w) : gridVertex w i j % w = j := by
  unfold gridVertex
  rw [show i * w + j = j + w * i by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- Exact coordinate-step correspondence between `W₀` CSR tables and `B = candSubwallInterior hh W₀ a`. -/
public lemma candSubwallInterior_step_eq {G : Graph} {p h : ℕ} (hh : 3 ≤ h)
    (W₀ : Wall G (claim13AHeight p h) (claim13AHeight p h)) (a : Fin (claim13AT p))
    (eMap : List ℕ)
    {r1 c1 r2 c2 : ℕ} (hedge : isElemWallEdge h h r1 c1 r2 c2)
    (he_lt : ∀ e ∈ ((candSubwallInterior hh W₀ a).subdiv.edgePath
      s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r2 c2)).edges, e < eMap.length) :
    let Q := claim13AHeight p h
    let rInt := claim13AR0 p h a.1 + 2
    let jInt := claim13AJ0 p h + 2
    let B := candSubwallInterior hh W₀ a
    let P := B.subdiv.orientEdgePath (gridVertex (2 * h) r1 c1) (gridVertex (2 * h) r2 c2)
    WallPairValid (wallHorizVerts W₀) (wallHorizEdges W₀) (wallVertVerts W₀) (wallVertEdges W₀)
      eMap Q (rInt + r1) (jInt + c1) (rInt + r2) (jInt + c2) ∧
    wallPairSegV (wallHorizVerts W₀) (wallVertVerts W₀) (wallBranchTable W₀)
      Q (rInt + r1) (jInt + c1) (rInt + r2) (jInt + c2) = P.verts.dropLast ∧
    wallPairSegE (wallHorizVerts W₀) (wallHorizEdges W₀) (wallVertVerts W₀) (wallVertEdges W₀)
      (wallBranchTable W₀) eMap Q (rInt + r1) (jInt + c1) (rInt + r2) (jInt + c2) =
      P.edges.map (fun e => eMap.getD e 0) := by
  intro Q rInt jInt B P
  have hQ3 : 3 ≤ Q := claim13AHeight_ge_three p h
  have hrb : claim13AR0 p h a.1 + (2 * h + 3) ≤ Q := claim13AR0_add_le p h a.1 a.2
  have hjb : claim13AJ0 p h + 2 * (2 * h + 3) ≤ 2 * Q := claim13AJ0_add_le p h
  have hpar := claim13AR0_j0_parity p h a.1
  obtain ⟨hr1, hc1, hr2, hc2, hnc1, hnc2, hdir⟩ := hedge
  have hnc1' : isElemWallCorner Q Q (rInt + r1) (jInt + c1) = false :=
    candSubwallInterior_nc hh a.2 r1 c1 hr1 hc1 hnc1
  have hnc2' : isElemWallCorner Q Q (rInt + r2) (jInt + c2) = false :=
    candSubwallInterior_nc hh a.2 r2 c2 hr2 hc2 hnc2
  have hvm1 : B.subdiv.vertMap (gridVertex (2 * h) r1 c1) =
      W₀.subdiv.vertMap (gridVertex (2 * Q) (rInt + r1) (jInt + c1)) :=
    W₀.properSubwall_vertMap h h rInt jInt (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      (candSubwallInterior_nc hh a.2) hc1
  have hbt1 : (wallBranchTable W₀).getD ((rInt + r1) * (2 * Q) + (jInt + c1)) 0 =
      B.subdiv.vertMap (gridVertex (2 * h) r1 c1) := by
    have hidx : (rInt + r1) * (2 * Q) + (jInt + c1) < (wallBranchTable W₀).length := by
      rw [wallBranchTable_length]
      have h1 : (rInt + r1 + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
      have h2 : (rInt + r1 + 1) * (2 * Q) = (rInt + r1) * (2 * Q) + 2 * Q := by ring
      change (rInt + r1) * (2 * Q) + (jInt + c1) < Q * (2 * Q)
      wr_omega
    rw [List.getD_eq_getElem _ _ hidx, wallBranchTable_getElem W₀ (by wr_omega) (by wr_omega) hnc1', hvm1]
  have hep_eq : B.subdiv.edgePath s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r2 c2) =
      W₀.subdiv.edgePath s(gridVertex (2 * Q) (rInt + r1) (jInt + c1),
        gridVertex (2 * Q) (rInt + r2) (jInt + c2)) :=
    W₀.properSubwall_edgePath h h rInt jInt (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      (candSubwallInterior_nc hh a.2) hc1 hc2
  have hPval := (B.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hr1 hc1 hnc1)
    _ (gridVertex_mem_elemWallVerts hr2 hc2 hnc2)
    ⟨r1, c1, r2, c2, rfl, rfl, hr1, hc1, hr2, hc2, hnc1, hnc2, hdir⟩).1
  have hvlen : (B.subdiv.edgePath s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r2 c2)).verts.length =
      (B.subdiv.edgePath s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r2 c2)).edges.length + 1 :=
    hPval.2.2.1.symm
  rcases hdir with ⟨hr_eq, hc_step⟩ | ⟨hc_eq, hr_step⟩
  · -- Horizontal step (`r1 = r2`)
    subst hr_eq
    wr_set cMin := (jInt + c1) - if jInt + c2 < jInt + c1 then 1 else 0
    have hcMin_lt : cMin < 2 * Q - 1 := by
      dsimp only [cMin]; rcases hc_step with h | h <;> split_ifs <;> wr_omega
    have hpair_eq : s(gridVertex (2 * Q) (rInt + r1) cMin, gridVertex (2 * Q) (rInt + r1) (cMin + 1)) =
        s(gridVertex (2 * Q) (rInt + r1) (jInt + c1), gridVertex (2 * Q) (rInt + r1) (jInt + c2)) := by
      dsimp only [cMin]
      rcases hc_step with h | h
      · rw [ite_eq_right (by wr_omega), Nat.sub_zero, show jInt + c1 + 1 = jInt + c2 by wr_omega]
      · rw [ite_eq_left (by wr_omega), show jInt + c1 - 1 = jInt + c2 by wr_omega,
            show jInt + c2 + 1 = jInt + c1 by wr_omega, Sym2.eq_swap]
    have hnc_min : isElemWallCorner Q Q (rInt + r1) cMin = false ∧
        isElemWallCorner Q Q (rInt + r1) (cMin + 1) = false := by
      dsimp only [cMin]
      rcases hc_step with h | h
      · rw [ite_eq_right (by wr_omega), Nat.sub_zero, show jInt + c1 + 1 = jInt + c2 by wr_omega]; exact ⟨hnc1', hnc2'⟩
      · rw [ite_eq_left (by wr_omega), show jInt + c1 - 1 = jInt + c2 by wr_omega,
            show jInt + c2 + 1 = jInt + c1 by wr_omega]; exact ⟨hnc2', hnc1'⟩
    have hdiv : ((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1) = rInt + r1 := gv_div' hcMin_lt
    have hmod : ((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1) = cMin := gv_mod' hcMin_lt
    have hHV : wallHorizVerts W₀ ((rInt + r1) * (2 * Q - 1) + cMin) =
        (B.subdiv.edgePath s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r1 c2)).verts := by
      unfold wallHorizVerts
      change (if 2 * Q - 1 = 0 then [] else
        if ((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1) < Q ∧
           ((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1) + 1 < 2 * Q ∧
           isElemWallCorner Q Q (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
             (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1)) = false ∧
           isElemWallCorner Q Q (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
             (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1) + 1) = false then
          (W₀.subdiv.edgePath s(
            gridVertex (2 * Q) (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
              (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1)),
            gridVertex (2 * Q) (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
              (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1) + 1))).verts
        else []) = _
      rw [hdiv, hmod, ite_eq_right (by wr_omega),
        ite_eq_left ⟨by wr_omega, by wr_omega, hnc_min.1, hnc_min.2⟩, hpair_eq, hep_eq]
    have hHE : wallHorizEdges W₀ ((rInt + r1) * (2 * Q - 1) + cMin) =
        (B.subdiv.edgePath s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r1 c2)).edges := by
      unfold wallHorizEdges
      change (if 2 * Q - 1 = 0 then [] else
        if ((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1) < Q ∧
           ((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1) + 1 < 2 * Q ∧
           isElemWallCorner Q Q (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
             (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1)) = false ∧
           isElemWallCorner Q Q (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
             (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1) + 1) = false then
          (W₀.subdiv.edgePath s(
            gridVertex (2 * Q) (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
              (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1)),
            gridVertex (2 * Q) (((rInt + r1) * (2 * Q - 1) + cMin) / (2 * Q - 1))
              (((rInt + r1) * (2 * Q - 1) + cMin) % (2 * Q - 1) + 1))).edges
        else []) = _
      rw [hdiv, hmod, ite_eq_right (by wr_omega),
        ite_eq_left ⟨by wr_omega, by wr_omega, hnc_min.1, hnc_min.2⟩, hpair_eq, hep_eq]
    refine ⟨⟨by wr_omega, by wr_omega, by
      simp only [↓reduceIte]
      exact ⟨hcMin_lt, by rw [hHV, hHE]; exact hvlen, fun t ht => he_lt _ (hHE ▸ List.getElem_mem ht)⟩⟩, ?_, ?_⟩
    · unfold wallPairSegV; simp only [↓reduceIte]
      change orientSegV (wallHorizVerts W₀ ((rInt + r1) * (2 * Q - 1) + cMin)) _ = _
      rw [hHV, hbt1, orientSegV_eq_path]; rfl
    · unfold wallPairSegE; simp only [↓reduceIte]
      change orientSegE (wallHorizVerts W₀ ((rInt + r1) * (2 * Q - 1) + cMin))
        (wallHorizEdges W₀ ((rInt + r1) * (2 * Q - 1) + cMin)) _ _ = _
      rw [hHV, hHE, hbt1, orientSegE_eq_path]; rfl
  · -- Vertical step (`c1 = c2`, `r1 ≠ r2`)
    subst hc_eq
    have hr_ne : rInt + r1 ≠ rInt + r2 := by rcases hr_step with ⟨h, _⟩ | ⟨h, _⟩ <;> wr_omega
    wr_set rMin := (rInt + r1) - if rInt + r2 < rInt + r1 then 1 else 0
    have hrMin_lt : rMin < Q - 1 := by
      dsimp only [rMin]; rcases hr_step with ⟨h, _⟩ | ⟨h, _⟩ <;> split_ifs <;> wr_omega
    have hrMin_par : rMin % 2 = (jInt + c1) % 2 := by
      dsimp only [rMin]
      rcases hr_step with ⟨h, hp⟩ | ⟨h, hp⟩
      · rw [ite_eq_right (by wr_omega), Nat.sub_zero]; wr_omega
      · rw [ite_eq_left (by wr_omega), show rInt + r1 - 1 = rInt + r2 by wr_omega]; wr_omega
    have hpair_eq : s(gridVertex (2 * Q) rMin (jInt + c1), gridVertex (2 * Q) (rMin + 1) (jInt + c1)) =
        s(gridVertex (2 * Q) (rInt + r1) (jInt + c1), gridVertex (2 * Q) (rInt + r2) (jInt + c1)) := by
      dsimp only [rMin]
      rcases hr_step with ⟨h, _⟩ | ⟨h, _⟩
      · rw [ite_eq_right (by wr_omega), Nat.sub_zero, show rInt + r1 + 1 = rInt + r2 by wr_omega]
      · rw [ite_eq_left (by wr_omega), show rInt + r1 - 1 = rInt + r2 by wr_omega,
            show rInt + r2 + 1 = rInt + r1 by wr_omega, Sym2.eq_swap]
    have hnc_min : isElemWallCorner Q Q rMin (jInt + c1) = false ∧
        isElemWallCorner Q Q (rMin + 1) (jInt + c1) = false := by
      dsimp only [rMin]
      rcases hr_step with ⟨h, _⟩ | ⟨h, _⟩
      · rw [ite_eq_right (by wr_omega), Nat.sub_zero, show rInt + r1 + 1 = rInt + r2 by wr_omega]; exact ⟨hnc1', hnc2'⟩
      · rw [ite_eq_left (by wr_omega), show rInt + r1 - 1 = rInt + r2 by wr_omega,
            show rInt + r2 + 1 = rInt + r1 by wr_omega]; exact ⟨hnc2', hnc1'⟩
    have hdiv : (rMin * (2 * Q) + (jInt + c1)) / (2 * Q) = rMin := gv_div' (by wr_omega)
    have hmod : (rMin * (2 * Q) + (jInt + c1)) % (2 * Q) = jInt + c1 := gv_mod' (by wr_omega)
    have hVV : wallVertVerts W₀ (rMin * (2 * Q) + (jInt + c1)) =
        (B.subdiv.edgePath s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r2 c1)).verts := by
      unfold wallVertVerts
      change (if 2 * Q = 0 then [] else
        if (rMin * (2 * Q) + (jInt + c1)) / (2 * Q) + 1 < Q ∧
           (rMin * (2 * Q) + (jInt + c1)) % (2 * Q) < 2 * Q ∧
           ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q)) % 2 = ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)) % 2 ∧
           isElemWallCorner Q Q ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q))
             ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)) = false ∧
           isElemWallCorner Q Q ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q) + 1)
             ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)) = false then
          (W₀.subdiv.edgePath s(
            gridVertex (2 * Q) ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q))
              ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)),
            gridVertex (2 * Q) ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q) + 1)
              ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)))).verts
        else []) = _
      rw [hdiv, hmod, ite_eq_right (by wr_omega),
        ite_eq_left ⟨by wr_omega, by wr_omega, hrMin_par, hnc_min.1, hnc_min.2⟩, hpair_eq, hep_eq]
    have hVE : wallVertEdges W₀ (rMin * (2 * Q) + (jInt + c1)) =
        (B.subdiv.edgePath s(gridVertex (2 * h) r1 c1, gridVertex (2 * h) r2 c1)).edges := by
      unfold wallVertEdges
      change (if 2 * Q = 0 then [] else
        if (rMin * (2 * Q) + (jInt + c1)) / (2 * Q) + 1 < Q ∧
           (rMin * (2 * Q) + (jInt + c1)) % (2 * Q) < 2 * Q ∧
           ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q)) % 2 = ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)) % 2 ∧
           isElemWallCorner Q Q ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q))
             ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)) = false ∧
           isElemWallCorner Q Q ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q) + 1)
             ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)) = false then
          (W₀.subdiv.edgePath s(
            gridVertex (2 * Q) ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q))
              ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)),
            gridVertex (2 * Q) ((rMin * (2 * Q) + (jInt + c1)) / (2 * Q) + 1)
              ((rMin * (2 * Q) + (jInt + c1)) % (2 * Q)))).edges
        else []) = _
      rw [hdiv, hmod, ite_eq_right (by wr_omega),
        ite_eq_left ⟨by wr_omega, by wr_omega, hrMin_par, hnc_min.1, hnc_min.2⟩, hpair_eq, hep_eq]
    refine ⟨⟨by wr_omega, by wr_omega, by
      simp only [hr_ne, ↓reduceIte]
      exact ⟨hrMin_lt, by rw [hVV, hVE]; exact hvlen, fun t ht => he_lt _ (hVE ▸ List.getElem_mem ht)⟩⟩, ?_, ?_⟩
    · unfold wallPairSegV; simp only [hr_ne, ↓reduceIte]
      change orientSegV (wallVertVerts W₀ (rMin * (2 * Q) + (jInt + c1))) _ = _
      rw [hVV, hbt1, orientSegV_eq_path]; rfl
    · unfold wallPairSegE; simp only [hr_ne, ↓reduceIte]
      change orientSegE (wallVertVerts W₀ (rMin * (2 * Q) + (jInt + c1)))
        (wallVertEdges W₀ (rMin * (2 * Q) + (jInt + c1))) _ _ = _
      rw [hVV, hVE, hbt1, orientSegE_eq_path]; rfl

/-! ## 3. Concrete Layer Cycles and Core Cell `i_core` -/

private lemma elemWallLayerCoords_col_lt {h ℓ : ℕ} (hl : 2 * ℓ + 2 < h)
    {p : ℕ × ℕ} (hp : p ∈ elemWallLayerCoords h ℓ) : p.2 < 2 * h := by
  unfold elemWallLayerCoords at hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hp
  rcases hp with ((⟨k, hk, rfl⟩ | ⟨k, hk, hm⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, hm⟩
  · dsimp only; wr_omega
  · split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl <;> dsimp only <;> wr_omega
  · dsimp only; wr_omega
  · split_ifs at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      rcases hm with rfl | rfl <;> dsimp only <;> wr_omega

/-- Exact correspondence between `layerRawVs`/`layerRawEs` of a `WallDesc` for `B` and
`B.layerCycle ℓ`. -/
public theorem layerRaw_eq_layerCycle {G : Graph} {p σ : ℕ} (hσ : 10 ≤ σ)
    (W₀ : Wall G (wallStateHeight p σ) (wallStateHeight p σ)) (a : Fin (claim13AT p))
    (d : WallDesc)
    (hdQ : d.Q = wallStateHeight p σ)
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (eMap : List ℕ) (heMap_len : G.m ≤ eMap.length)
    {ℓ : ℕ} (hl : 2 * ℓ + 2 < 6 * σ + 21) :
    let h := 6 * σ + 21
    let B := candSubwallInterior (by wr_omega : 3 ≤ h) W₀ a
    let cs := layerCoords d.h ℓ
    WallCoordCycleValid d.gHV d.gHE d.gVV d.gVE eMap d.Q d.rInt d.jInt
      (cs.map Prod.fst) (cs.map Prod.snd) ∧
    layerRawVs d ℓ = (B.layerCycle ℓ).verts ∧
    layerRawEs d eMap ℓ = (B.layerCycle ℓ).edges.map (fun e => eMap.getD e 0) := by
  intro h B cs
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hcs_eq : cs = elemWallLayerCoords h ℓ := by
    change layerCoords d.h ℓ = elemWallLayerCoords h ℓ
    rw [layerCoords_def, hdh]
  have hL_pos : 0 < (elemWallLayerCoords h ℓ).length := by
    rw [elemWallLayerCoords_length hl]; wr_omega
  have hstep_adj : ∀ k (hk : k < (elemWallLayerCoords h ℓ).length),
      let p1 := (elemWallLayerCoords h ℓ)[k]'hk
      let p2 := (elemWallLayerCoords h ℓ)[(k + 1) % (elemWallLayerCoords h ℓ).length]'(Nat.mod_lt _ hL_pos)
      isElemWallEdge h h p1.1 p1.2 p2.1 p2.2 := by
    intro k hk
    have hadj := elemWallLayerVerts_adj hodd hl k (by simpa [elemWallLayerVerts] using hk)
    rcases hadj with ⟨i1, j1, i2, j2, heq1, heq2, hedge⟩
    simp only [elemWallLayerVerts, List.getElem_map, List.length_map] at heq1 heq2
    have hp1_lt := elemWallLayerCoords_col_lt hl (List.getElem_mem hk)
    have hp2_lt := elemWallLayerCoords_col_lt hl (List.getElem_mem (Nat.mod_lt (k + 1) hL_pos))
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hp1_lt hedge.2.1 heq1
    obtain ⟨rfl, rfl⟩ := gridVertex_inj hp2_lt hedge.2.2.2.1 heq2
    exact hedge
  have hstep_ok : ∀ k (hk : k < (elemWallLayerCoords h ℓ).length),
      let p1 := (elemWallLayerCoords h ℓ)[k]'hk
      let p2 := (elemWallLayerCoords h ℓ)[(k + 1) % (elemWallLayerCoords h ℓ).length]'(Nat.mod_lt _ hL_pos)
      let P := B.subdiv.orientEdgePath (gridVertex (2 * h) p1.1 p1.2) (gridVertex (2 * h) p2.1 p2.2)
      WallPairValid d.gHV d.gHE d.gVV d.gVE eMap d.Q (d.rInt + p1.1) (d.jInt + p1.2)
        (d.rInt + p2.1) (d.jInt + p2.2) ∧
      wallPairSegV d.gHV d.gVV d.bt d.Q (d.rInt + p1.1) (d.jInt + p1.2)
        (d.rInt + p2.1) (d.jInt + p2.2) = P.verts.dropLast ∧
      wallPairSegE d.gHV d.gHE d.gVV d.gVE d.bt eMap d.Q (d.rInt + p1.1) (d.jInt + p1.2)
        (d.rInt + p2.1) (d.jInt + p2.2) = P.edges.map (fun e => eMap.getD e 0) := by
    intro k hk
    let p1 := (elemWallLayerCoords h ℓ)[k]'hk
    let p2 := (elemWallLayerCoords h ℓ)[(k + 1) % (elemWallLayerCoords h ℓ).length]'(Nat.mod_lt _ hL_pos)
    have hedge : isElemWallEdge h h p1.1 p1.2 p2.1 p2.2 := hstep_adj k hk
    have he_lt : ∀ e ∈ (B.subdiv.edgePath s(gridVertex (2 * h) p1.1 p1.2, gridVertex (2 * h) p2.1 p2.2)).edges,
        e < eMap.length := by
      intro e he
      have hPv := (B.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hedge.1 hedge.2.1 hedge.2.2.2.2.1)
        _ (gridVertex_mem_elemWallVerts hedge.2.2.1 hedge.2.2.2.1 hedge.2.2.2.2.2.1)
        ⟨p1.1, p1.2, p2.1, p2.2, rfl, rfl, hedge⟩).1
      rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
      exact lt_of_lt_of_le (hPv.2.2.2.2 ⟨t, ht⟩).1 heMap_len
    rw [hdQ, hdr, hdj, hdHV, hdHE, hdVV, hdVE, hdbt]
    exact candSubwallInterior_step_eq (by wr_omega) W₀ a eMap hedge he_lt
  have hvalid : WallCoordCycleValid d.gHV d.gHE d.gVV d.gVE eMap d.Q d.rInt d.jInt
      (cs.map Prod.fst) (cs.map Prod.snd) := by
    rw [hcs_eq]
    refine ⟨by simp [hL_pos], by simp, fun k hk => ?_⟩
    have hk' : k < (elemWallLayerCoords h ℓ).length := by simpa using hk
    have hkn : (k + 1) % (elemWallLayerCoords h ℓ).length < (elemWallLayerCoords h ℓ).length :=
      Nat.mod_lt _ hL_pos
    have hg1 : ((elemWallLayerCoords h ℓ).map Prod.fst).getD k 0 = ((elemWallLayerCoords h ℓ)[k]'hk').1 := by
      rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map]
    have hg2 : ((elemWallLayerCoords h ℓ).map Prod.snd).getD k 0 = ((elemWallLayerCoords h ℓ)[k]'hk').2 := by
      rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getElem_map]
    have hg3 : ((elemWallLayerCoords h ℓ).map Prod.fst).getD ((k + 1) % ((elemWallLayerCoords h ℓ).map Prod.fst).length) 0 =
        ((elemWallLayerCoords h ℓ)[(k + 1) % (elemWallLayerCoords h ℓ).length]'hkn).1 := by
      simp only [List.length_map]
      rw [List.getD_eq_getElem _ _ (by simp [hkn]), List.getElem_map]
    have hg4 : ((elemWallLayerCoords h ℓ).map Prod.snd).getD ((k + 1) % ((elemWallLayerCoords h ℓ).map Prod.fst).length) 0 =
        ((elemWallLayerCoords h ℓ)[(k + 1) % (elemWallLayerCoords h ℓ).length]'hkn).2 := by
      simp only [List.length_map]
      rw [List.getD_eq_getElem _ _ (by simp [hkn]), List.getElem_map]
    rw [hg1, hg2, hg3, hg4]
    exact (hstep_ok k hk').1
  have hrange_fin : List.range (elemWallLayerCoords h ℓ).length =
      (List.finRange (elemWallLayerVerts h ℓ).length).map Fin.val := by
    apply List.ext_getElem <;> simp [elemWallLayerVerts]
  refine ⟨hvalid, ?_, ?_⟩
  · rw [layerRawVs_def]
    change wallCoordCycleV d.gHV d.gVV d.bt d.Q d.rInt d.jInt (cs.map Prod.fst) (cs.map Prod.snd) cs.length = _
    rw [hcs_eq]
    simp only [wallCoordCycleV, Wall.layerCycle, Subdivision.liftElemCycle]
    rw [hrange_fin, List.flatMap_map]
    congr 1; funext ⟨k, hk⟩
    have hk' : k < (elemWallLayerCoords h ℓ).length := by simpa [elemWallLayerVerts] using hk
    have hkn : (k + 1) % (elemWallLayerCoords h ℓ).length < (elemWallLayerCoords h ℓ).length :=
      Nat.mod_lt _ hL_pos
    simp only [wallStepSegV, elemWallLayerVerts, List.length_map]
    rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getD_eq_getElem _ _ (by simp [hk']),
        List.getD_eq_getElem _ _ (by simp [hkn]), List.getD_eq_getElem _ _ (by simp [hkn]),
        List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_map,
        List.getElem_map, List.getElem_map]
    exact (hstep_ok k hk').2.1
  · rw [layerRawEs_def]
    change wallCoordCycleE d.gHV d.gHE d.gVV d.gVE d.bt eMap d.Q d.rInt d.jInt
      (cs.map Prod.fst) (cs.map Prod.snd) cs.length = _
    rw [hcs_eq]
    simp only [wallCoordCycleE, Wall.layerCycle, Subdivision.liftElemCycle, List.map_flatMap]
    rw [hrange_fin, List.flatMap_map]
    congr 1; funext ⟨k, hk⟩
    have hk' : k < (elemWallLayerCoords h ℓ).length := by simpa [elemWallLayerVerts] using hk
    have hkn : (k + 1) % (elemWallLayerCoords h ℓ).length < (elemWallLayerCoords h ℓ).length :=
      Nat.mod_lt _ hL_pos
    simp only [wallStepSegE, elemWallLayerVerts, List.length_map]
    rw [List.getD_eq_getElem _ _ (by simp [hk']), List.getD_eq_getElem _ _ (by simp [hk']),
        List.getD_eq_getElem _ _ (by simp [hkn]), List.getD_eq_getElem _ _ (by simp [hkn]),
        List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_map,
        List.getElem_map, List.getElem_map]
    exact (hstep_ok k hk').2.2

/-- Shared helper: `invEdgeTable` is a left inverse of `compEdgeToG_embedding`'s `edgeToG`. -/
public lemma invEdgeTable_compEdgeToG_inv {G : Graph} (hG : G.IsValid) {h : ℕ} (hh : 2 ≤ h)
    {Z : Finset ℕ} (B : Wall G h h) (hdisjZ : Disjoint B.verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp = (B.toDeleteVerts hdisjZ).compassVerts) :
    let B_Z := B.toDeleteVerts hdisjZ
    let origE := inducedOrigE (deleteVertsGraph G Z) M_comp
    let gToComp := invEdgeTable G.m origE (delEdgeToG G Z) origE.length
    origE.length = B_Z.compassGraph.m ∧
    gToComp.length = G.m ∧
    ∃ (edgeToG : Fin B_Z.compassGraph.m → Fin G.m),
      (∀ j, (edgeToG j).1 = (compEdgeToG G Z M_comp).getD j.1 0) ∧
      Function.Injective edgeToG ∧
      (∀ j, G.edge (edgeToG j) = B_Z.compassGraph.edge j) ∧
      (∀ e : Fin G.m, (G.edge e).1 ∈ B_Z.compassVerts → (G.edge e).2 ∈ B_Z.compassVerts →
        ∃ j, edgeToG j = e) ∧
      (∀ j : Fin B_Z.compassGraph.m, gToComp.getD (edgeToG j).1 0 = j.1) := by
  intro B_Z origE gToComp
  obtain ⟨hctg_len, hctg_lt, edgeToG, hctg_eq, hctg_inj, hctg_edge, _, hctg_surj⟩ :=
    compEdgeToG_embedding hG hh B hdisjZ hMlen hM
  have hmap_len : (compEdgeToG G Z M_comp).length = origE.length := List.length_map _
  have hoe_len : origE.length = B_Z.compassGraph.m := hmap_len.symm.trans hctg_len
  refine ⟨hoe_len, invEdgeTable_length G.m origE (delEdgeToG G Z) origE.length,
    edgeToG, hctg_eq, hctg_inj, hctg_edge, hctg_surj, ?_⟩
  intro j
  have hlt_k : ∀ k < origE.length, (delEdgeToG G Z).getD (origE.getD k 0) 0 < G.m := by
    intro k hk
    have h1' := hctg_lt ⟨k, hoe_len ▸ hk⟩
    rw [List.getD_eq_getElem _ _ (hmap_len.symm ▸ hk)] at h1'
    simp only [compEdgeToG, List.getElem_map] at h1'
    rwa [List.getD_eq_getElem _ _ hk]
  have hinj_k : ∀ i1 < origE.length, ∀ k < origE.length,
      (delEdgeToG G Z).getD (origE.getD i1 0) 0 = (delEdgeToG G Z).getD (origE.getD k 0) 0 → i1 = k := by
    intro i1 hi1 k hk heq
    have h1 : (edgeToG ⟨i1, hoe_len ▸ hi1⟩).1 = (delEdgeToG G Z).getD (origE.getD i1 0) 0 := by
      rw [hctg_eq, List.getD_eq_getElem _ _ (hmap_len.symm ▸ hi1)]
      simp only [compEdgeToG, List.getElem_map]
      rw [List.getD_eq_getElem origE 0 hi1]
    have h2 : (edgeToG ⟨k, hoe_len ▸ hk⟩).1 = (delEdgeToG G Z).getD (origE.getD k 0) 0 := by
      rw [hctg_eq, List.getD_eq_getElem _ _ (hmap_len.symm ▸ hk)]
      simp only [compEdgeToG, List.getElem_map]
      rw [List.getD_eq_getElem origE 0 hk]
    exact congrArg Fin.val (hctg_inj (Fin.ext (h1.trans (heq.trans h2.symm))))
  have hfj : (edgeToG j).1 = (delEdgeToG G Z).getD (origE.getD j.1 0) 0 := by
    have hj_oe : j.1 < origE.length := hoe_len.symm ▸ j.2
    rw [hctg_eq, List.getD_eq_getElem _ _ (hmap_len.symm ▸ hj_oe)]
    simp only [compEdgeToG, List.getElem_map]
    rw [List.getD_eq_getElem origE 0 hj_oe]
  rw [hfj]
  exact invEdgeTable_getD_eq hlt_k hinj_k j.1 (hoe_len.symm ▸ j.2)

/-- Any layer `1 ≤ ℓ ≤ σ + 7` mapped through `gToComp` is a valid grounded cycle in
`B_Z.compassGraph` with vertices equal to `(B_Z.layerCycle ℓ).verts`. -/
public theorem layerCycleComp_spec {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (W₀ : Wall G (wallStateHeight p σ) (wallStateHeight p σ))
    (a : Fin (claim13AT p)) (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp = ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassVerts)
    {R : Rendition}
    (hR : R.IsRendition ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R.IsOrdinary)
    (d : WallDesc)
    (hdQ : d.Q = wallStateHeight p σ)
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7) :
    let h := 6 * σ + 21
    let B := candSubwallInterior (by wr_omega : 3 ≤ h) W₀ a
    let B_Z := B.toDeleteVerts hdisjZ
    let origE := inducedOrigE (deleteVertsGraph G Z) M_comp
    let gToComp := invEdgeTable G.m origE (delEdgeToG G Z) origE.length
    let C : Cycle := ⟨layerRawVs d ℓ, layerRawEs d gToComp ℓ⟩
    C.verts = (B_Z.layerCycle ℓ).verts ∧
    C.IsCycleIn B_Z.compassGraph ∧
    Rendition.IsGrounded B_Z.compassSociety R C := by
  intro h B B_Z origE gToComp C
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hl : 2 * ℓ + 2 < h := by wr_omega
  obtain ⟨_, hgLen, edgeToG, _, _, hctg_edge, hctg_surj, hinv_ok⟩ :=
    invEdgeTable_compEdgeToG_inv hG (by wr_omega : 2 ≤ h) B hdisjZ hMlen hM
  obtain ⟨_, hVs, hEs⟩ := layerRaw_eq_layerCycle hσ W₀ a d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
    gToComp (le_of_eq hgLen.symm) hl
  have hC0 := (B.layerCycle_spec hodd hl).1
  have hCv_eq : C.verts = (B_Z.layerCycle ℓ).verts := by
    change layerRawVs d ℓ = _; rw [hVs, toDeleteVerts_layerCycle_verts hodd hl]
  have hB_vert_comp : ∀ v ∈ (B.layerCycle ℓ).verts, v ∈ B_Z.compassVerts := fun v hv =>
    B_Z.verts_subset_compassVerts (by rw [Wall.toDeleteVerts_verts]; exact B.layerCycle_verts_subset hodd hl hv)
  have hC_in : C.IsCycleIn B_Z.compassGraph := by
    have hCE_eq : C.edges = (B.layerCycle ℓ).edges.map (fun e => gToComp.getD e 0) := hEs
    have hCV_eq : C.verts = (B.layerCycle ℓ).verts := hVs
    have hedge_bij : ∀ t : Fin (B.layerCycle ℓ).edges.length,
        ∃ j : Fin B_Z.compassGraph.m,
          gToComp.getD ((B.layerCycle ℓ).edges[t.1]'t.2) 0 = j.1 ∧
          B_Z.compassGraph.edge j = G.edge ⟨(B.layerCycle ℓ).edges[t.1]'t.2, (hC0.2.2.2.2.2 t).1⟩ ∧
          (edgeToG j).1 = (B.layerCycle ℓ).edges[t.1]'t.2 := by
      intro t
      obtain ⟨he_lt, hjoins⟩ := hC0.2.2.2.2.2 t
      simp only [Fin.getElem_fin] at hjoins
      have ht1 : t.1 < (B.layerCycle ℓ).verts.length := hC0.2.1 ▸ t.2
      have ht2 : (t.1 + 1) % (B.layerCycle ℓ).verts.length < (B.layerCycle ℓ).verts.length :=
        Nat.mod_lt _ hC0.1
      rw [List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2] at hjoins
      have hv1 := hB_vert_comp _ (List.getElem_mem ht1)
      have hv2 := hB_vert_comp _ (List.getElem_mem ht2)
      have hce1 : (G.edge ⟨(B.layerCycle ℓ).edges[t.1]'t.2, he_lt⟩).1 ∈ B_Z.compassVerts := by
        rcases hjoins with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rw [a1] <;> assumption
      have hce2 : (G.edge ⟨(B.layerCycle ℓ).edges[t.1]'t.2, he_lt⟩).2 ∈ B_Z.compassVerts := by
        rcases hjoins with ⟨_, a2⟩ | ⟨_, a2⟩ <;> rw [a2] <;> assumption
      obtain ⟨j, hj⟩ := hctg_surj ⟨(B.layerCycle ℓ).edges[t.1]'t.2, he_lt⟩ hce1 hce2
      refine ⟨j, ?_, (hctg_edge j).symm.trans (by rw [hj]), congrArg Fin.val hj⟩
      have := hinv_ok j; rwa [hj] at this
    refine ⟨hCV_eq.symm ▸ hC0.1, by rw [hCE_eq, List.length_map, hCV_eq]; exact hC0.2.1,
      hCV_eq.symm ▸ hC0.2.2.1, ?_, hCV_eq.symm ▸ hC0.2.2.2.2.1, ?_⟩
    · rw [hCE_eq, List.nodup_iff_injective_getElem]
      intro i1 i2 heq
      have hi1 : i1.1 < (B.layerCycle ℓ).edges.length := by simpa using i1.2
      have hi2 : i2.1 < (B.layerCycle ℓ).edges.length := by simpa using i2.2
      simp only [List.getElem_map] at heq
      obtain ⟨j1, hj1, _, he1⟩ := hedge_bij ⟨i1.1, hi1⟩
      obtain ⟨j2, hj2, _, he2⟩ := hedge_bij ⟨i2.1, hi2⟩
      have hj_eq : j1 = j2 := Fin.ext (hj1.symm.trans (heq.trans hj2))
      have hve : (B.layerCycle ℓ).edges[i1.1]'hi1 = (B.layerCycle ℓ).edges[i2.1]'hi2 :=
        he1.symm.trans (congrArg (fun x => (edgeToG x).1) hj_eq |>.trans he2)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hC0.2.2.2.1).mp hve)
    · intro ⟨t, ht⟩
      have ht0 : t < (B.layerCycle ℓ).edges.length := by simpa [hCE_eq] using ht
      obtain ⟨j, hj, hj_edge, _⟩ := hedge_bij ⟨t, ht0⟩
      have hget : C.edges[t]'ht = j.1 := by simp only [hCE_eq, List.getElem_map]; exact hj
      refine ⟨hget ▸ j.2, ?_⟩
      have hfin : (⟨C.edges[t]'ht, hget ▸ j.2⟩ : Fin B_Z.compassGraph.m) = j := Fin.ext hget
      change Joins (B_Z.compassGraph.edge ⟨C.edges[t]'ht, hget ▸ j.2⟩) _ _
      rw [hfin, hj_edge, hCV_eq]
      exact (hC0.2.2.2.2.2 ⟨t, ht0⟩).2
  exact ⟨hCv_eq, hC_in, B_Z.layer_grounded hodd h1 (by wr_omega) hR hOrd hCv_eq hC_in⟩

private lemma elemWallLayerCoords_first_two {h ℓ : ℕ} (hl : 2 * ℓ + 2 < h) :
    ∃ (h0 : 0 < (elemWallLayerCoords h ℓ).length) (h1 : 1 < (elemWallLayerCoords h ℓ).length),
      (elemWallLayerCoords h ℓ)[0]'h0 = (ℓ, 2 * ℓ + ℓ % 2) ∧
      (elemWallLayerCoords h ℓ)[1]'h1 = (ℓ, 2 * ℓ + ℓ % 2 + 1) := by
  have hlen : (elemWallLayerCoords h ℓ).length = 8 * (h - 1 - 2 * ℓ) - 2 :=
    elemWallLayerCoords_length hl
  have h0 : 0 < (elemWallLayerCoords h ℓ).length := by wr_omega
  have h1 : 1 < (elemWallLayerCoords h ℓ).length := by wr_omega
  have hrun := elemWallLayerCoords_eq_runs (h := h) (ℓ := ℓ)
  dsimp only at hrun
  have htb0 : 0 < (layerRunHCoords ℓ (2 * ℓ + ℓ % 2) 1 (2 * (h - 1 - ℓ) - 2 * ℓ + 1)).length := by
    rw [layerRunHCoords_length]; wr_omega
  have htb1 : 1 < (layerRunHCoords ℓ (2 * ℓ + ℓ % 2) 1 (2 * (h - 1 - ℓ) - 2 * ℓ + 1)).length := by
    rw [layerRunHCoords_length]; wr_omega
  refine ⟨h0, h1, ?_, ?_⟩
  · have := List.getElem_of_eq hrun h0
    rw [this, List.getElem_append_left (by simp [layerRunHCoords_length]),
        List.getElem_append_left (by simp [layerRunHCoords_length]),
        List.getElem_append_left htb0]
    simp [layerRunHCoords]
  · have := List.getElem_of_eq hrun h1
    rw [this, List.getElem_append_left (by simp [layerRunHCoords_length]; wr_omega),
        List.getElem_append_left (by simp [layerRunHCoords_length]; wr_omega),
        List.getElem_append_left htb1]
    simp [layerRunHCoords]

/-- `readCoreCellVal` returns the exact index of the cell owning edge `0` of layer `σ + 7`. -/
public theorem readCoreCellVal_eq_cellOfEdge {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (W₀ : Wall G (wallStateHeight p σ) (wallStateHeight p σ))
    (a : Fin (claim13AT p)) (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp = ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassVerts)
    {R : Rendition}
    (hR : R.IsRendition ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassSociety)
    (hOrd : R.IsOrdinary)
    (d : WallDesc)
    (hdQ : d.Q = wallStateHeight p σ)
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (eToCell : List ℕ)
    (heToCell_len : eToCell.length = ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassGraph.m)
    (heToCell : ∀ i : Fin R.cells.length, ∀ e ∈ R.cells[i].edges, eToCell.getD e 0 = i.1) :
    let h := 6 * σ + 21
    let B := candSubwallInterior (by wr_omega : 3 ≤ h) W₀ a
    let B_Z := B.toDeleteVerts hdisjZ
    let origE := inducedOrigE (deleteVertsGraph G Z) M_comp
    let gToComp := invEdgeTable G.m origE (delEdgeToG G Z) origE.length
    let C_core : Cycle := ⟨layerRawVs d (σ + 7), layerRawEs d gToComp (σ + 7)⟩
    let eIdx := readCoreEdgeIdx d σ
    (d.rInt + (σ + 7) < d.Q ∧ d.jInt + (2 * (σ + 7) + (σ + 7) % 2) < 2 * d.Q - 1 ∧
      0 < (d.gHE eIdx).length ∧ (d.gHV eIdx).length = (d.gHE eIdx).length + 1 ∧
      ∀ e ∈ d.gHE eIdx, e < gToComp.length ∧ gToComp.getD e 0 < eToCell.length) ∧
    ∃ (hpos : 0 < C_core.edges.length) (he0_lt : C_core.edges[0]'hpos < B_Z.compassGraph.m),
      readCoreCellVal d σ gToComp eToCell = (Rendition.cellOfEdge hR he0_lt).1 := by
  intro h B B_Z origE gToComp C_core eIdx
  have hC := layerCycleComp_spec hG hσ W₀ a hdisjZ hMlen hM hR hOrd d hdQ hdr hdj hdh
    hdHV hdHE hdVV hdVE hdbt (by wr_omega : 1 ≤ σ + 7) le_rfl
  have hpos : 0 < C_core.edges.length := by rw [hC.2.1.2.1]; exact hC.2.1.1
  have he0_lt : C_core.edges[0]'hpos < B_Z.compassGraph.m := (hC.2.1.2.2.2.2.2 ⟨0, hpos⟩).1
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  have hl : 2 * (σ + 7) + 2 < h := by wr_omega
  obtain ⟨hL_pos, hc1_lt, hc0, hc1⟩ := elemWallLayerCoords_first_two hl
  have hcs : layerCoords d.h (σ + 7) = elemWallLayerCoords h (σ + 7) := by
    rw [layerCoords_def, hdh]
  have hgLen : gToComp.length = G.m := invEdgeTable_length G.m origE (delEdgeToG G Z) origE.length
  obtain ⟨hVal, _, _⟩ := layerRaw_eq_layerCycle hσ W₀ a d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
    gToComp (by wr_omega) hl
  have hseg0_eq : wallStepSegE d.gHV d.gHE d.gVV d.gVE d.bt gToComp d.Q d.rInt d.jInt
      ((layerCoords d.h (σ + 7)).map Prod.fst) ((layerCoords d.h (σ + 7)).map Prod.snd) 0 =
      orientSegE (d.gHV eIdx) (d.gHE eIdx) gToComp
        (d.bt.getD ((d.rInt + (σ + 7)) * (2 * d.Q) + (d.jInt + (2 * (σ + 7) + (σ + 7) % 2))) 0) := by
    simp only [wallStepSegE, hcs, List.length_map, Nat.zero_add, Nat.mod_eq_of_lt hc1_lt]
    rw [List.getD_eq_getElem _ _ (by simp [hL_pos]), List.getD_eq_getElem _ _ (by simp [hL_pos]),
        List.getD_eq_getElem _ _ (by simp [hc1_lt]), List.getD_eq_getElem _ _ (by simp [hc1_lt]),
        List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_map, hc0, hc1]
    simp only [wallPairSegE, ↓reduceIte,
      show ¬ (d.jInt + (2 * (σ + 7) + (σ + 7) % 2 + 1) < d.jInt + (2 * (σ + 7) + (σ + 7) % 2)) by wr_omega,
      Nat.sub_zero, eIdx, readCoreEdgeIdx]
  have hval0 : WallPairValid d.gHV d.gHE d.gVV d.gVE gToComp d.Q
      (d.rInt + (σ + 7)) (d.jInt + (2 * (σ + 7) + (σ + 7) % 2))
      (d.rInt + (σ + 7)) (d.jInt + (2 * (σ + 7) + (σ + 7) % 2 + 1)) := by
    have hv := hVal.2.2 0 (by simp [hcs, hL_pos])
    simp only [hcs, List.length_map, Nat.zero_add, Nat.mod_eq_of_lt hc1_lt] at hv
    rw [List.getD_eq_getElem _ _ (by simp [hL_pos]), List.getD_eq_getElem _ _ (by simp [hL_pos]),
        List.getD_eq_getElem _ _ (by simp [hc1_lt]), List.getD_eq_getElem _ _ (by simp [hc1_lt]),
        List.getElem_map, List.getElem_map, List.getElem_map, List.getElem_map, hc0, hc1] at hv
    exact hv
  have hval0' := hval0
  simp only [WallPairValid, ↓reduceIte,
    show ¬ (d.jInt + (2 * (σ + 7) + (σ + 7) % 2 + 1) < d.jInt + (2 * (σ + 7) + (σ + 7) % 2)) by wr_omega,
    Nat.sub_zero] at hval0'
  -- Step `0` has `≥ 1` edge since endpoints are distinct branch vertices!
  have hseg0_pos : 0 < (d.gHE eIdx).length := by
    have hnc0 : isElemWallCorner h h (σ + 7) (2 * (σ + 7) + (σ + 7) % 2) = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
    have hnc1 : isElemWallCorner h h (σ + 7) (2 * (σ + 7) + (σ + 7) % 2 + 1) = false := by
      rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
    have hedge : isElemWallEdge h h (σ + 7) (2 * (σ + 7) + (σ + 7) % 2)
        (σ + 7) (2 * (σ + 7) + (σ + 7) % 2 + 1) :=
      ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hnc0, hnc1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    have hadj : (elemWallAdj h h).Adj
        (gridVertex (2 * h) (σ + 7) (2 * (σ + 7) + (σ + 7) % 2))
        (gridVertex (2 * h) (σ + 7) (2 * (σ + 7) + (σ + 7) % 2 + 1)) :=
      ⟨_, _, _, _, rfl, rfl, hedge⟩
    have hne_seg := (B.subdiv.orientEdgePath_spec
      (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hnc0)
      (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hnc1) hadj).2.2.2.1
    have he_lt : ∀ e ∈ (B.subdiv.edgePath s(
        gridVertex (2 * h) (σ + 7) (2 * (σ + 7) + (σ + 7) % 2),
        gridVertex (2 * h) (σ + 7) (2 * (σ + 7) + (σ + 7) % 2 + 1))).edges, e < gToComp.length := by
      intro e he
      have hPv := (B.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hnc0)
        _ (gridVertex_mem_elemWallVerts (by wr_omega) (by wr_omega) hnc1) hadj).1
      rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
      exact lt_of_lt_of_le (hPv.2.2.2.2 ⟨t, ht⟩).1 (by wr_omega)
    have hst := (candSubwallInterior_step_eq (by wr_omega) W₀ a gToComp hedge he_lt).2.2
    simp only [wallPairSegE, ↓reduceIte] at hst
    have hlen_st := congrArg List.length hst
    rw [orientSegE_length rfl, List.length_map, ite_eq_right (by wr_omega), Nat.sub_zero] at hlen_st
    have he_eq : d.gHE eIdx = wallHorizEdges (Q := claim13AHeight p (6 * σ + 21)) W₀
        ((claim13AR0 p (6 * σ + 21) a.1 + 2 + (σ + 7)) * (2 * claim13AHeight p (6 * σ + 21) - 1) +
          (claim13AJ0 p (6 * σ + 21) + 2 + (2 * (σ + 7) + (σ + 7) % 2))) := by
      rw [hdHE, show eIdx = (d.rInt + (σ + 7)) * (2 * d.Q - 1) + (d.jInt + (2 * (σ + 7) + (σ + 7) % 2)) from rfl,
          hdQ, hdr, hdj]; rfl
    rw [he_eq, hlen_st]; exact hne_seg
  have hhead_eq : (orientSegE (d.gHV eIdx) (d.gHE eIdx) gToComp
      (d.bt.getD ((d.rInt + (σ + 7)) * (2 * d.Q) + (d.jInt + (2 * (σ + 7) + (σ + 7) % 2))) 0)).headD 0 =
      C_core.edges[0]'hpos := by
    have hsplit : C_core.edges =
        orientSegE (d.gHV eIdx) (d.gHE eIdx) gToComp
          (d.bt.getD ((d.rInt + (σ + 7)) * (2 * d.Q) + (d.jInt + (2 * (σ + 7) + (σ + 7) % 2))) 0) ++
        ((List.range ((layerCoords d.h (σ + 7)).length - 1)).map (· + 1)).flatMap
          (wallStepSegE d.gHV d.gHE d.gVV d.gVE d.bt gToComp d.Q d.rInt d.jInt
            ((layerCoords d.h (σ + 7)).map Prod.fst) ((layerCoords d.h (σ + 7)).map Prod.snd)) := by
      change layerRawEs d gToComp (σ + 7) = _
      rw [layerRawEs_def]
      dsimp only
      unfold wallCoordCycleE
      have hlen_pos : 0 < (layerCoords d.h (σ + 7)).length := by rw [hcs]; exact hL_pos
      have hr : List.range (layerCoords d.h (σ + 7)).length =
          0 :: (List.range ((layerCoords d.h (σ + 7)).length - 1)).map (· + 1) := by
        rw [← List.range_succ_eq_map]; congr 1; wr_omega
      rw [hr, List.flatMap_cons, hseg0_eq]
    rw [List.headD_eq_getD, List.getD_eq_getElem _ _ (by rw [orientSegE_length rfl]; exact hseg0_pos)]
    have hget := List.getElem_of_eq hsplit hpos
    rw [hget, List.getElem_append_left (by rw [orientSegE_length rfl]; exact hseg0_pos)]
  have hall_e : ∀ e ∈ d.gHE eIdx, e < gToComp.length ∧ gToComp.getD e 0 < eToCell.length := by
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
    refine ⟨hval0'.2.2.2.2 t ht, ?_⟩
    have hmem_seg : gToComp.getD ((d.gHE eIdx)[t]'ht) 0 ∈
        orientSegE (d.gHV eIdx) (d.gHE eIdx) gToComp
          (d.bt.getD ((d.rInt + (σ + 7)) * (2 * d.Q) + (d.jInt + (2 * (σ + 7) + (σ + 7) % 2))) 0) := by
      unfold orientSegE
      split_ifs <;> exact List.mem_map.mpr ⟨_, by simp, rfl⟩
    have hmem_C : gToComp.getD ((d.gHE eIdx)[t]'ht) 0 ∈ C_core.edges := by
      change _ ∈ layerRawEs d gToComp (σ + 7)
      rw [layerRawEs_def, wallCoordCycleE, List.mem_flatMap]
      refine ⟨0, List.mem_range.mpr (by rw [hcs]; exact hL_pos), ?_⟩
      rwa [hseg0_eq]
    rcases List.mem_iff_getElem.mp hmem_C with ⟨m, hm, hm_eq⟩
    rw [heToCell_len, ← hm_eq]
    exact (hC.2.1.2.2.2.2.2 ⟨m, hm⟩).1
  refine ⟨⟨hval0'.1, hval0'.2.2.1, hseg0_pos, hval0'.2.2.2.1, hall_e⟩, hpos, he0_lt, ?_⟩
  unfold readCoreCellVal
  change eToCell.getD ((orientSegE (d.gHV eIdx) (d.gHE eIdx) gToComp _).headD 0) 0 = _
  rw [hhead_eq]
  exact heToCell (Rendition.cellOfEdge hR he0_lt) (C_core.edges[0]'hpos) (Rendition.cellOfEdge_mem hR he0_lt)

end MinorDecomp.Wall
