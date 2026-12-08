module

public import MinorDecomp.Wall.Lemma131WallBridge
import MinorDecomp.Wram.FastArithHook

/-!
# Working-Cycle and Orthogonal-Radial Pure Bridge for Lemma 13.1

This file bridges the concrete working-cylinder cycles (`layerLiftedCycle`) and trimmed orthogonal
radial paths (`radialTrimmedPath`) emitted by `liftAllRings` and `buildAllRadials` for **Lemma
13.1** (`lem:wall-state`, Section 13) of M. Hajiaghayi and M. JafariRaviz, *Graph Minor
Decomposition in Almost-Linear Time* (version of November 27, 2026) to the mathematical nest and
radial specifications in `Lemma131.lean`:

1. `radialRaw_eq_rowSubpathLeft`: exact correspondence between `radialRawVs`/`radialRawEs` and
   `B.rowSubpathLeft rowOff jHiOff jLoOff`.
2. `layerLiftedCycle_eq_liftCycleWork`: `layerLiftedCycle d vToWork eToWork (4 + i)` coincides
   verbatim with `liftCycleWork D (C_comp (4 + i))`.
3. `concrete_radials_satisfy_lemma131`: verifies all preconditions of `buildAllRadials`
   (`a ≤ b ≤ qLen`) and all five radial conclusions of Lemma 13.1 (disjointness, orthogonality,
   center terminals, cycle-intersection intervals, and strict boundary order along `S_work.sites`)
   for the exact concrete `radialTrimmedPath` outputs.
-/

namespace MinorDecomp.Wall

open GraphMinor MinorDecomp.Wram

/-! ## 0. Elementary Row Helpers -/

private lemma elemWallRow_subset_verts' {h r i : ℕ} (hi : i < h) :
    ∀ u ∈ elemWallRow h r i, u ∈ elemWallVerts h r := by
  intro u hu
  rcases mem_elemWallRow_iff.mp hu with ⟨j, rfl, hj, hnc⟩
  exact gridVertex_mem_elemWallVerts hi hj hnc

private lemma mem_edgePath_inner_of_ne {P : Path} {a b x : ℕ}
    (hne : P.verts ≠ []) (hfl : (P.first = a ∧ P.last = b) ∨ (P.first = b ∧ P.last = a))
    (hx : x ∈ P.verts) (hxa : x ≠ a) (hxb : x ≠ b) : x ∈ P.inner := by
  have hlast : ∀ (y : ℕ) (l : List ℕ), (y :: l)[(y :: l).length - 1]'(by simp) = (y :: l).getLastD 0 := by
    intro y l; induction l generalizing y with
    | nil => rfl
    | cons z zs ih => simpa using ih z
  rcases P with ⟨vs, es⟩; cases vs with
  | nil => exact (hne rfl).elim
  | cons v0 tl =>
    rcases List.mem_iff_getElem.mp hx with ⟨m, hm, rfl⟩
    have hm0 : m ≠ 0 := fun h0' => by
      subst h0'; simp only [Path.first, List.headD_cons] at hfl
      rcases hfl with ⟨hf, _⟩ | ⟨hf, _⟩ <;> [exact hxa hf; exact hxb hf]
    have hml : m ≠ (v0 :: tl).length - 1 := fun hl' => by
      have hget : (v0 :: tl)[m]'hm = (Path.mk (v0 :: tl) es).last := by
        simpa [Path.last, hl'] using hlast v0 tl
      rw [hget] at hxa hxb; rcases hfl with ⟨_, hl''⟩ | ⟨_, hl''⟩ <;> [exact hxb hl''; exact hxa hl'']
    simp only [Path.inner, List.mem_iff_getElem]
    refine ⟨m - 1, by rw [List.length_dropLast, List.length_tail]; simp only [List.length_cons] at hm hml ⊢; wr_omega, ?_⟩
    rw [List.getElem_dropLast, List.getElem_tail]; congr 1; wr_omega

private lemma vertMap_on_edgePath_ends' {G : Graph} {h r : ℕ} (W : Wall G h r)
    {u v w : ℕ} (hu : u ∈ elemWallVerts h r) (hv : v ∈ elemWallVerts h r)
    (hadj : (elemWallAdj h r).Adj u v) (hw : w ∈ elemWallVerts h r)
    (hm : W.subdiv.vertMap w ∈ (W.subdiv.edgePath s(u, v)).verts) : w = u ∨ w = v := by
  by_contra hne; push Not at hne
  have hP := W.subdiv.edgePath_valid u hu v hv hadj
  exact W.subdiv.inner_disjoint_verts u hu v hv hadj w hw (mem_edgePath_inner_of_ne hP.1.1 hP.2 hm
    (fun h => hne.1 (W.subdiv.vertMap_inj w hw u hu h)) (fun h => hne.2 (W.subdiv.vertMap_inj w hw v hv h)))

private lemma wall_rowVerts_disjoint' {G : Graph} {h r : ℕ} (W : Wall G h r)
    {i₁ i₂ : ℕ} (h1 : i₁ < h) (h2 : i₂ < h) (hne : i₁ ≠ i₂) :
    Disjoint (W.rowVerts i₁) (W.rowVerts i₂) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  have h1v := elemWallRow_subset_verts' (r := r) h1
  have h2v := elemWallRow_subset_verts' (r := r) h2
  have hrow_ne : ∀ u ∈ elemWallRow h r i₁, ∀ v ∈ elemWallRow h r i₂, u ≠ v := by
    intro u hu v hv heq
    rcases mem_elemWallRow_iff.mp hu with ⟨j₁, rfl, hj₁, _⟩
    rcases mem_elemWallRow_iff.mp hv with ⟨j₂, rfl, hj₂, _⟩
    exact hne (gridVertex_inj hj₁ hj₂ heq).1
  rcases hx1 with ⟨u₁, hu1, rfl⟩ | ⟨u₁, hu1, v₁, hv1, ha1, hm1⟩
  · rcases hx2 with ⟨u₂, hu2, heq⟩ | ⟨u₂, hu2, v₂, hv2, ha2, hm2⟩
    · exact hrow_ne u₁ hu1 u₂ hu2 (W.subdiv.vertMap_inj u₁ (h1v u₁ hu1) u₂ (h2v u₂ hu2) heq)
    · rcases vertMap_on_edgePath_ends' W (h2v u₂ hu2) (h2v v₂ hv2) ha2 (h1v u₁ hu1) hm2 with heq | heq
      · exact hrow_ne u₁ hu1 u₂ hu2 heq
      · exact hrow_ne u₁ hu1 v₂ hv2 heq
  · rcases hx2 with ⟨u₂, hu2, heq⟩ | ⟨u₂, hu2, v₂, hv2, ha2, hm2⟩
    · rcases vertMap_on_edgePath_ends' W (h1v u₁ hu1) (h1v v₁ hv1) ha1 (h2v u₂ hu2) (heq ▸ hm1) with heq' | heq'
      · exact hrow_ne u₁ hu1 u₂ hu2 heq'.symm
      · exact hrow_ne v₁ hv1 u₂ hu2 heq'.symm
    · have hne_e : s(u₁, v₁) ≠ s(u₂, v₂) := fun hs => by
        rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact hrow_ne u₁ hu1 u₂ hu2 e1
        · exact hrow_ne u₁ hu1 v₂ hv2 e1
      have hP1 := W.subdiv.edgePath_valid u₁ (h1v u₁ hu1) v₁ (h1v v₁ hv1) ha1
      by_cases hx_end : x = W.subdiv.vertMap u₁ ∨ x = W.subdiv.vertMap v₁
      · rcases hx_end with rfl | rfl
        · rcases vertMap_on_edgePath_ends' W (h2v u₂ hu2) (h2v v₂ hv2) ha2 (h1v u₁ hu1) hm2 with heq | heq
          · exact hrow_ne u₁ hu1 u₂ hu2 heq
          · exact hrow_ne u₁ hu1 v₂ hv2 heq
        · rcases vertMap_on_edgePath_ends' W (h2v u₂ hu2) (h2v v₂ hv2) ha2 (h1v v₁ hv1) hm2 with heq | heq
          · exact hrow_ne v₁ hv1 u₂ hu2 heq
          · exact hrow_ne v₁ hv1 v₂ hv2 heq
      · push Not at hx_end
        exact W.subdiv.edgePath_disjoint u₁ (h1v u₁ hu1) v₁ (h1v v₁ hv1) ha1
          u₂ (h2v u₂ hu2) v₂ (h2v v₂ hv2) ha2 hne_e x
          (mem_edgePath_inner_of_ne hP1.1.1 hP1.2 hm1 hx_end.1 hx_end.2) hm2

/-! ## 1. `radialRawVs` / `radialRawEs` vs `Wall.rowSubpathLeft` -/

private lemma wallBranchTable_shift_eq {G : Graph} {p h : ℕ} (hh : 3 ≤ h)
    (W₀ : Wall G (claim13AHeight p h) (claim13AHeight p h)) (a : Fin (claim13AT p))
    {r c : ℕ} (hr : r < h) (hc : c < 2 * h) (hnc : isElemWallCorner h h r c = false) :
    let Q := claim13AHeight p h
    let rInt := claim13AR0 p h a.1 + 2
    let jInt := claim13AJ0 p h + 2
    let B := candSubwallInterior hh W₀ a
    (wallBranchTable W₀).getD ((rInt + r) * (2 * Q) + (jInt + c)) 0 =
      B.subdiv.vertMap (gridVertex (2 * h) r c) := by
  intro Q rInt jInt B
  have hQ3 : 3 ≤ Q := claim13AHeight_ge_three p h
  have hrb : claim13AR0 p h a.1 + (2 * h + 3) ≤ Q := claim13AR0_add_le p h a.1 a.2
  have hjb : claim13AJ0 p h + 2 * (2 * h + 3) ≤ 2 * Q := claim13AJ0_add_le p h
  have hpar := claim13AR0_j0_parity p h a.1
  have hnc' : isElemWallCorner Q Q (rInt + r) (jInt + c) = false :=
    candSubwallInterior_nc hh a.2 r c hr hc hnc
  have hidx : (rInt + r) * (2 * Q) + (jInt + c) < (wallBranchTable W₀).length := by
    rw [wallBranchTable_length]
    have h1 : (rInt + r + 1) * (2 * Q) ≤ Q * (2 * Q) := Nat.mul_le_mul_right _ (by wr_omega)
    have h2 : (rInt + r + 1) * (2 * Q) = (rInt + r) * (2 * Q) + 2 * Q := by ring
    change (rInt + r) * (2 * Q) + (jInt + c) < Q * (2 * Q); wr_omega
  rw [List.getD_eq_getElem _ _ hidx, wallBranchTable_getElem W₀ (by wr_omega) (by wr_omega) hnc']
  exact (W₀.properSubwall_vertMap h h rInt jInt (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    (candSubwallInterior_nc hh a.2) hc).symm

/-- Exact correspondence between `radialRawVs`/`radialRawEs` of `WallDesc` and
`B.rowSubpathLeft rowOff jHiOff jLoOff`. -/
public theorem radialRaw_eq_rowSubpathLeft {G : Graph} {p σ : ℕ} (hσ : 10 ≤ σ)
    (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    (a : Fin (claim13AT p)) (d : WallDesc)
    (hdQ : d.Q = claim13AHeight p (6 * σ + 21))
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (eMap : List ℕ) (heMap_len : G.m ≤ eMap.length)
    (rowOff jHiOff jLoOff : ℕ)
    (hrow1 : 0 < rowOff) (hrow2 : rowOff + 1 < 6 * σ + 21)
    (hjle : jLoOff ≤ jHiOff) (hjHi : jHiOff < 2 * (6 * σ + 21)) :
    let h := 6 * σ + 21
    let B := candSubwallInterior (by wr_omega : 3 ≤ h) W₀ a
    (ReadRowDescInput.mk 0 d rowOff jHiOff jLoOff eMap 0).RowValid ∧
    radialRawVs d rowOff jHiOff jLoOff = (B.rowSubpathLeft rowOff jHiOff jLoOff).verts ∧
    radialRawEs d eMap rowOff jHiOff jLoOff =
      (B.rowSubpathLeft rowOff jHiOff jLoOff).edges.map (fun e => eMap.getD e 0) := by
  intro h B
  have hQ3 : 3 ≤ claim13AHeight p (6 * σ + 21) := claim13AHeight_ge_three p (6 * σ + 21)
  have hrb : claim13AR0 p (6 * σ + 21) a.1 + (2 * (6 * σ + 21) + 3) ≤ claim13AHeight p (6 * σ + 21) :=
    claim13AR0_add_le p (6 * σ + 21) a.1 a.2
  have hjb : claim13AJ0 p (6 * σ + 21) + 2 * (2 * (6 * σ + 21) + 3) ≤ 2 * claim13AHeight p (6 * σ + 21) :=
    claim13AJ0_add_le p (6 * σ + 21)
  have hnc_row : ∀ c < 2 * h, isElemWallCorner h h rowOff c = false := fun c _ => by
    rw [isElemWallCorner_eq_false_iff]; split_ifs <;> exact ⟨fun ⟨h1, _⟩ => by wr_omega, fun ⟨h1, _⟩ => by wr_omega⟩
  have hstep_ok : ∀ k < jHiOff - jLoOff,
      let c := jHiOff - k
      let P := B.subdiv.orientEdgePath (gridVertex (2 * h) rowOff c) (gridVertex (2 * h) rowOff (c - 1))
      let eI := (d.rInt + rowOff) * (2 * d.Q - 1) + (d.jInt + c - 1)
      (d.gHV eI).length = (d.gHE eI).length + 1 ∧
      (∀ t (ht : t < (d.gHE eI).length), (d.gHE eI)[t]'ht < eMap.length) ∧
      orientSegV (d.gHV eI) (d.bt.getD ((d.rInt + rowOff) * (2 * d.Q) + (d.jInt + c)) 0) = P.verts.dropLast ∧
      orientSegE (d.gHV eI) (d.gHE eI) eMap (d.bt.getD ((d.rInt + rowOff) * (2 * d.Q) + (d.jInt + c)) 0) =
        P.edges.map (fun e => eMap.getD e 0) := by
    intro k hk
    have hedge : isElemWallEdge h h rowOff (jHiOff - k) rowOff (jHiOff - k - 1) :=
      ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, hnc_row _ (by wr_omega), hnc_row _ (by wr_omega),
        Or.inl ⟨rfl, Or.inr (by wr_omega)⟩⟩
    have he_lt : ∀ e ∈ (B.subdiv.edgePath
        s(gridVertex (2 * h) rowOff (jHiOff - k), gridVertex (2 * h) rowOff (jHiOff - k - 1))).edges,
        e < eMap.length := by
      intro e he
      have hPv := (B.subdiv.edgePath_valid _ (gridVertex_mem_elemWallVerts hedge.1 hedge.2.1 hedge.2.2.2.2.1)
        _ (gridVertex_mem_elemWallVerts hedge.2.2.1 hedge.2.2.2.1 hedge.2.2.2.2.2.1)
        ⟨rowOff, jHiOff - k, rowOff, jHiOff - k - 1, rfl, rfl, hedge⟩).1
      rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
      exact lt_of_lt_of_le (hPv.2.2.2.2 ⟨t, ht⟩).1 heMap_len
    have hst := candSubwallInterior_step_eq (by wr_omega : 3 ≤ h) W₀ a eMap hedge he_lt
    simp only [WallPairValid, wallPairSegV, wallPairSegE, ↓reduceIte] at hst
    rw [ite_eq_left (by wr_omega : claim13AJ0 p h + 2 + (jHiOff - k - 1) < claim13AJ0 p h + 2 + (jHiOff - k))] at hst
    rw [hdQ, hdr, hdj, hdHV, hdHE, hdbt]
    exact ⟨hst.1.2.2.2.1, hst.1.2.2.2.2, hst.2.1, hst.2.2⟩
  have hbt_at : ∀ j, j < 2 * h →
      d.bt.getD ((d.rInt + rowOff) * (2 * d.Q) + (d.jInt + j)) 0 =
        B.subdiv.vertMap (gridVertex (2 * h) rowOff j) := fun j hj => by
    rw [hdQ, hdr, hdj, hdbt]
    exact wallBranchTable_shift_eq (by wr_omega) W₀ a (by wr_omega) hj (hnc_row j hj)
  have hlift_ne : ∀ l : List ℕ, l ≠ [] → (B.subdiv.liftElemPath l).verts ≠ [] := by
    intro l; induction l with
    | nil => intro h0; exact (h0 rfl).elim
    | cons x xs ih =>
      intro _; cases xs with
      | nil => simp [Subdivision.liftElemPath]
      | cons y ys => exact List.append_ne_nil_of_right_ne_nil _ (ih (List.cons_ne_nil y ys))
  have hlift_snoc : ∀ (l : List ℕ) (u v : ℕ),
      (B.subdiv.liftElemPath (l ++ [u, v])).verts =
        (B.subdiv.liftElemPath (l ++ [u])).verts.dropLast ++
          (B.subdiv.orientEdgePath u v).verts.dropLast ++ [B.subdiv.vertMap v] ∧
      (B.subdiv.liftElemPath (l ++ [u, v])).edges =
        (B.subdiv.liftElemPath (l ++ [u])).edges ++ (B.subdiv.orientEdgePath u v).edges := by
    intro l u v; induction l with
    | nil => simp [Subdivision.liftElemPath]
    | cons x xs ihx =>
      cases xs with
      | nil =>
        simp only [List.cons_append, List.nil_append, Subdivision.liftElemPath]
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]; simp [List.append_assoc]
      | cons y ys =>
        obtain ⟨ihV', ihE'⟩ := ihx
        have hne : (B.subdiv.liftElemPath (y :: ys ++ [u])).verts ≠ [] := hlift_ne _ (List.cons_ne_nil _ _)
        simp only [List.cons_append, Subdivision.liftElemPath]
        rw [← List.cons_append, ← List.cons_append, ihV', ihE', List.dropLast_append_of_ne_nil hne]
        simp [List.append_assoc]
  have hind : ∀ (m jLo : ℕ), jLo + m = jHiOff → jLoOff ≤ jLo →
      rowLeftSegV d.gHV d.bt d.Q (d.rInt + rowOff) (d.jInt + jHiOff) m ++
        [d.bt.getD ((d.rInt + rowOff) * (2 * d.Q) + (d.jInt + jLo)) 0] =
        (B.rowSubpathLeft rowOff jHiOff jLo).verts ∧
      rowLeftSegE d.gHV d.gHE d.bt eMap d.Q (d.rInt + rowOff) (d.jInt + jHiOff) m =
        (B.rowSubpathLeft rowOff jHiOff jLo).edges.map (fun e => eMap.getD e 0) := by
    intro m; induction m with
    | zero =>
      intro jLo hjm _
      have hj : jLo = jHiOff := by wr_omega
      subst hj
      simp only [rowLeftSegV, rowLeftSegE, Wall.rowSubpathLeft, Nat.sub_self, Nat.zero_add,
        List.range_zero, List.flatMap_nil, List.nil_append, List.range_one, List.map_singleton,
        Nat.sub_zero, Subdivision.liftElemPath]
      exact ⟨congrArg (· :: []) (hbt_at jLo (by wr_omega)), rfl⟩
    | succ m ih =>
      intro jLo hjm hjge; obtain ⟨ihV, ihE⟩ := ih (jLo + 1) (by wr_omega) (by wr_omega)
      have hmap_snoc : ((List.range (jHiOff - jLo + 1)).map fun k => gridVertex (2 * h) rowOff (jHiOff - k)) =
          ((List.range m).map fun k => gridVertex (2 * h) rowOff (jHiOff - k)) ++
            [gridVertex (2 * h) rowOff (jLo + 1), gridVertex (2 * h) rowOff jLo] := by
        rw [show jHiOff - jLo + 1 = (m + 1) + 1 by wr_omega, List.range_succ, List.range_succ,
            List.map_append, List.map_append, List.map_singleton, List.map_singleton, List.append_assoc]
        simp only [List.singleton_append, show jHiOff - m = jLo + 1 by wr_omega, show jHiOff - (m + 1) = jLo by wr_omega]
      have hmap_prev : ((List.range (jHiOff - (jLo + 1) + 1)).map fun k => gridVertex (2 * h) rowOff (jHiOff - k)) =
          ((List.range m).map fun k => gridVertex (2 * h) rowOff (jHiOff - k)) ++
            [gridVertex (2 * h) rowOff (jLo + 1)] := by
        rw [show jHiOff - (jLo + 1) + 1 = m + 1 by wr_omega, List.range_succ, List.map_append,
            List.map_singleton, show jHiOff - m = jLo + 1 by wr_omega]
      have hst := hstep_ok m (by wr_omega)
      have hsub_eq : d.jInt + jHiOff - m = d.jInt + (jHiOff - m) := by wr_omega
      have hjm_eq : jHiOff - m = jLo + 1 := by wr_omega
      have hprev_dl : (B.subdiv.liftElemPath (((List.range m).map fun k => gridVertex (2 * h) rowOff (jHiOff - k)) ++
          [gridVertex (2 * h) rowOff (jLo + 1)])).verts.dropLast =
          rowLeftSegV d.gHV d.bt d.Q (d.rInt + rowOff) (d.jInt + jHiOff) m := by
        rw [← hmap_prev]; change (B.rowSubpathLeft rowOff jHiOff (jLo + 1)).verts.dropLast = _
        rw [← ihV, List.dropLast_concat]
      have hprev_e : (B.subdiv.liftElemPath (((List.range m).map fun k => gridVertex (2 * h) rowOff (jHiOff - k)) ++
          [gridVertex (2 * h) rowOff (jLo + 1)])).edges.map (fun e => eMap.getD e 0) =
          rowLeftSegE d.gHV d.gHE d.bt eMap d.Q (d.rInt + rowOff) (d.jInt + jHiOff) m := by
        rw [← hmap_prev]; exact ihE.symm
      have hsnoc := hlift_snoc ((List.range m).map fun k => gridVertex (2 * h) rowOff (jHiOff - k))
        (gridVertex (2 * h) rowOff (jLo + 1)) (gridVertex (2 * h) rowOff jLo)
      exact ⟨by rw [Wall.rowSubpathLeft, hmap_snoc, hsnoc.1, hprev_dl, rowLeftSegV, List.range_succ,
            List.flatMap_append, List.flatMap_singleton, hsub_eq, hst.2.2.1, hjm_eq,
            show jLo + 1 - 1 = jLo by wr_omega, hbt_at jLo (by wr_omega)]; rfl,
        by rw [Wall.rowSubpathLeft, hmap_snoc, hsnoc.2, List.map_append, hprev_e, rowLeftSegE,
            List.range_succ, List.flatMap_append, List.flatMap_singleton, hsub_eq, hst.2.2.2,
            hjm_eq, show jLo + 1 - 1 = jLo by wr_omega]; rfl⟩
  obtain ⟨hV, hE⟩ := hind (jHiOff - jLoOff) jLoOff (by wr_omega) le_rfl
  refine ⟨?_,
    by rw [radialRawVs_def, show (d.jInt + jHiOff) - (d.jInt + jLoOff) = jHiOff - jLoOff by wr_omega]; exact hV,
    by rw [radialRawEs_def, show (d.jInt + jHiOff) - (d.jInt + jLoOff) = jHiOff - jLoOff by wr_omega]; exact hE⟩
  dsimp only [ReadRowDescInput.RowValid]
  refine ⟨by rw [hdQ, hdr]; wr_omega, by wr_omega, by rw [hdQ, hdj]; wr_omega, fun k hk => ?_⟩
  have hst := hstep_ok k (by wr_omega)
  rw [show d.jInt + jHiOff - k - 1 = d.jInt + (jHiOff - k) - 1 by wr_omega]; exact ⟨hst.1, hst.2.1⟩

/-! ## 2. Concrete Working Cycles (`layerLiftedCycle_eq_liftCycleWork`) -/

/-- Lifting `C_comp (4 + i)` into `D.S_work` coincides verbatim with `layerLiftedCycle`. -/
public lemma layerLiftedCycle_eq_liftCycleWork {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    (a : Fin (claim13AT p))
    (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp = ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassVerts)
    {R_cyl : Rendition}
    (T : TracedMap ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassSociety R_cyl)
    {Γ_e Γ_w : List (Fin T.map.F)}
    (D : WallSphereData Z (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a) hdisjZ T Γ_e Γ_w)
    (hDam : ∀ j : Fin ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a).toDeleteVerts hdisjZ).compassGraph.m,
      D.annEdgeMap j = (D.edges_work.map Fin.val).idxOf ((compEdgeToG G Z M_comp).getD j.1 0))
    (d : WallDesc)
    (hdQ : d.Q = claim13AHeight p (6 * σ + 21))
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (vToWork eToWork : List ℕ)
    (hvTW : ∀ v ∈ D.vs_work, vToWork.getD v 0 = D.vs_work.idxOf v)
    (heTW_len : G.m ≤ eToWork.length)
    (heTW : ∀ e ∈ D.edges_work, eToWork.getD e.1 0 = (D.edges_work.map Fin.val).idxOf e.1)
    (i : Fin σ)
    (hCi_vs : ∀ v ∈ layerRawVs d (4 + i.1), v ∈ D.vs_work)
    (hCi_es : ∀ e ∈ (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a |>.layerCycle (4 + i.1)).edges,
      ∃ e' ∈ D.edges_work, e'.1 = e) :
    let origE := inducedOrigE (deleteVertsGraph G Z) M_comp
    let gToComp := invEdgeTable G.m origE (delEdgeToG G Z) origE.length
    let C_comp_i : Cycle := ⟨layerRawVs d (4 + i.1), layerRawEs d gToComp (4 + i.1)⟩
    layerLiftedCycle d vToWork eToWork (4 + i.1) = liftCycleWork D C_comp_i := by
  intro origE gToComp C_comp_i
  have hodd : Odd (6 * σ + 21) := ⟨3 * σ + 10, by wr_omega⟩
  have hli : 2 * (4 + i.1) + 2 < 6 * σ + 21 := by wr_omega
  let B := candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a
  let B_Z := B.toDeleteVerts hdisjZ
  obtain ⟨_, hgLen, edgeToG, hctg_eq, _, _, hctg_surj, hinv_ok⟩ :=
    invEdgeTable_compEdgeToG_inv hG (by wr_omega : 2 ≤ 6 * σ + 21) B hdisjZ hMlen hM
  obtain ⟨_, _, hEs_g⟩ := layerRaw_eq_layerCycle hσ W₀ a d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
    gToComp (le_of_eq hgLen.symm) hli
  obtain ⟨_, _, hEs_w⟩ := layerRaw_eq_layerCycle hσ W₀ a d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
    eToWork heTW_len hli
  have hsub_v : ∀ v ∈ (B.layerCycle (4 + i.1)).verts, v ∈ B_Z.compassVerts := fun v hv =>
    B_Z.verts_subset_compassVerts (by rw [Wall.toDeleteVerts_verts]; exact B.layerCycle_verts_subset hodd hli hv)
  have hC0 := (B.layerCycle_spec hodd hli).1
  rw [layerLiftedCycle_def]
  unfold liftCycleWork
  congr 1
  · apply List.map_congr_left
    intro v hv; exact hvTW v (hCi_vs v hv)
  · change layerRawEs d eToWork (4 + i.1) = (layerRawEs d gToComp (4 + i.1)).map _
    rw [hEs_w, hEs_g, List.map_map]
    apply List.map_congr_left
    intro e he
    rcases List.mem_iff_getElem.mp he with ⟨t, ht, rfl⟩
    obtain ⟨he_lt, hjoins⟩ := hC0.2.2.2.2.2 ⟨t, ht⟩
    simp only [Fin.getElem_fin] at hjoins
    have ht1 : t < (B.layerCycle (4 + i.1)).verts.length := hC0.2.1 ▸ ht
    have ht2 : (t + 1) % (B.layerCycle (4 + i.1)).verts.length < (B.layerCycle (4 + i.1)).verts.length :=
      Nat.mod_lt _ hC0.1
    rw [List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2] at hjoins
    have hv1 := hsub_v _ (List.getElem_mem ht1)
    have hv2 := hsub_v _ (List.getElem_mem ht2)
    have hce1 : (G.edge ⟨(B.layerCycle (4 + i.1)).edges[t]'ht, he_lt⟩).1 ∈ B_Z.compassVerts := by
      rcases hjoins with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rw [a1] <;> assumption
    have hce2 : (G.edge ⟨(B.layerCycle (4 + i.1)).edges[t]'ht, he_lt⟩).2 ∈ B_Z.compassVerts := by
      rcases hjoins with ⟨_, a2⟩ | ⟨_, a2⟩ <;> rw [a2] <;> assumption
    obtain ⟨j, hj⟩ := hctg_surj ⟨(B.layerCycle (4 + i.1)).edges[t]'ht, he_lt⟩ hce1 hce2
    have hgj : gToComp.getD ((B.layerCycle (4 + i.1)).edges[t]'ht) 0 = j.1 := by
      have := hinv_ok j; rwa [hj] at this
    obtain ⟨e', he'_mem, he'_eq⟩ := hCi_es _ (List.getElem_mem ht)
    change eToWork.getD _ 0 =
      if h : gToComp.getD _ 0 < B_Z.compassGraph.m then D.annEdgeMap ⟨gToComp.getD _ 0, h⟩ else 0
    have hlt_m : gToComp.getD ((B.layerCycle (4 + i.1)).edges[t]'ht) 0 < B_Z.compassGraph.m := hgj ▸ j.2
    have hfin : (⟨gToComp.getD ((B.layerCycle (4 + i.1)).edges[t]'ht) 0, hlt_m⟩ : Fin B_Z.compassGraph.m) = j :=
      Fin.ext hgj
    have h2 : (compEdgeToG G Z M_comp).getD j.1 0 = e'.1 := by
      rw [← hctg_eq j]; exact (congrArg Fin.val hj).trans he'_eq.symm
    rw [dite_eq_left hlt_m, hfin, hDam j, h2, ← he'_eq, heTW e' he'_mem]

/-! ## 3. Concrete Working Radial Paths (`concrete_radials_satisfy_lemma131`) -/

/-- Concrete working radial paths:
`P_work k := radialTrimmedPath d (List.range G.m) onW onE vToWork eToWork ((2 * σ + 6) - k.1) σ`
satisfy ALL preconditions of `buildAllRadials` (`a ≤ b ≤ qLen`) AND all 5 radial conclusions of
Lemma 13.1. -/
public theorem concrete_radials_satisfy_lemma131 {G : Graph} (hG : G.IsValid) {p σ : ℕ} (hσ : 10 ≤ σ)
    {Z : Finset ℕ} (W₀ : Wall G (claim13AHeight p (6 * σ + 21)) (claim13AHeight p (6 * σ + 21)))
    (a_cand : Fin (claim13AT p))
    (hdisjZ : Disjoint (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).verts (Z : Set ℕ))
    {M_comp : List ℕ} (hMlen : M_comp.length = G.n)
    (hM : markSet M_comp = ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassVerts)
    {R_cyl : Rendition}
    (hR_cyl : R_cyl.IsRendition ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety)
    (hCyl : R_cyl.IsCylindrical)
    (T : TracedMap ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety R_cyl)
    (d : WallDesc)
    (hdQ : d.Q = claim13AHeight p (6 * σ + 21))
    (hdr : d.rInt = claim13AR0 p (6 * σ + 21) a_cand.1 + 2)
    (hdj : d.jInt = claim13AJ0 p (6 * σ + 21) + 2)
    (hdh : d.h = 6 * σ + 21)
    (hdHV : d.gHV = wallHorizVerts W₀) (hdHE : d.gHE = wallHorizEdges W₀)
    (hdVV : d.gVV = wallVertVerts W₀) (hdVE : d.gVE = wallVertEdges W₀)
    (hdbt : d.bt = wallBranchTable W₀)
    (C_comp : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ σ + 7 → Cycle)
    (hC_def : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      C_comp ℓ h1 h2 = ⟨layerRawVs d ℓ,
        layerRawEs d (invEdgeTable G.m (inducedOrigE (deleteVertsGraph G Z) M_comp)
          (delEdgeToG G Z) (inducedOrigE (deleteVertsGraph G Z) M_comp).length) ℓ⟩)
    (hC_spec : ∀ ℓ (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ σ + 7),
      (C_comp ℓ h1 h2).verts = (((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).layerCycle ℓ).verts ∧
      (C_comp ℓ h1 h2).IsCycleIn ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassGraph ∧
      Rendition.IsGrounded ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassSociety R_cyl (C_comp ℓ h1 h2))
    {hGe : Rendition.IsGrounded _ R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hAve : Rendition.AvoidsCenter R_cyl (C_comp 2 (by wr_omega) (by wr_omega))}
    {hG3 : Rendition.IsGrounded _ R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hAv3 : Rendition.AvoidsCenter R_cyl (C_comp 3 (by wr_omega) (by wr_omega))}
    {hGw : Rendition.IsGrounded _ R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hAvw : Rendition.AvoidsCenter R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega))}
    {hG6 : Rendition.IsGrounded _ R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    {hAv6 : Rendition.AvoidsCenter R_cyl (C_comp (σ + 6) (by wr_omega) (by wr_omega))}
    (hsep_e : T.SeparatesCenter (T.fullTrace hR_cyl hGe hAve))
    (hsep_w : T.SeparatesCenter (T.fullTrace hR_cyl hGw hAvw))
    (hlab_3 : ∀ c ∈ T.fullTrace hR_cyl hG3 hAv3, ∃ v, T.map.lab c = some v)
    (h3_in_e : ∀ z ∈ T.fullTrace hR_cyl hG3 hAv3, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (hlab_6 : ∀ c ∈ T.fullTrace hR_cyl hG6 hAv6, ∃ v, T.map.lab c = some v)
    (h6_in_w : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGw hAvw) z)
    (h6_in_e : ∀ z ∈ T.fullTrace hR_cyl hG6 hAv6, T.onDiskSide (T.fullTrace hR_cyl hGe hAve) z)
    (D : WallSphereData Z (candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand) hdisjZ T
      (T.fullTrace hR_cyl hGe hAve) (T.fullTrace hR_cyl hGw hAvw))
    (hDam : ∀ j : Fin ((candSubwallInterior (by wr_omega : 3 ≤ 6 * σ + 21) W₀ a_cand).toDeleteVerts hdisjZ).compassGraph.m,
      D.annEdgeMap j = (D.edges_work.map Fin.val).idxOf ((compEdgeToG G Z M_comp).getD j.1 0))
    (T_work : TracedMap D.S_work D.R_work)
    (hNest : T_work.IsNest D.hR_work (fun k : Fin σ => liftCycleWork D (C_comp (4 + k.1) (by wr_omega) (by wr_omega))))
    (onW onE vToWork eToWork : List ℕ)
    (honW : ∀ v < G.n, onW.getD v 0 ≠ 0 ↔ v ∈ T.trackNodes (T.fullTrace hR_cyl hGw hAvw))
    (honE : ∀ v < G.n, onE.getD v 0 ≠ 0 ↔ v ∈ T.trackNodes (T.fullTrace hR_cyl hGe hAve))
    (hvTW : ∀ v ∈ D.vs_work, vToWork.getD v 0 = D.vs_work.idxOf v)
    (heTW : ∀ e ∈ D.edges_work, eToWork.getD e.1 0 = (D.edges_work.map Fin.val).idxOf e.1) :
    let C_work : Fin σ → Cycle := fun i => liftCycleWork D (C_comp (4 + i.1) (by wr_omega) (by wr_omega))
    let Γ_work : Fin σ → List (Fin T_work.map.F) := fun i =>
      T_work.fullTrace D.hR_work (hNest.grounded i) (hNest.avoids_center i)
    let P_work : Fin σ → Path := fun k =>
      radialTrimmedPath d (List.range G.m) onW onE vToWork eToWork ((2 * σ + 6) - k.1) σ
    (∀ k : Fin σ,
      let r := (2 * σ + 6) - k.1
      let qV := radialRawVs d r (2 * σ + 13) 2
      let qE := radialRawEs d (List.range G.m) r (2 * σ + 13) 2
      (ReadRowDescInput.mk 0 d r (2 * σ + 13) 2 (List.range G.m) 0).RowValid ∧
      qV.length = qE.length + 1 ∧ qE.length < G.n ∧
      lastHitPrefix qV onW (qE.length + 1) ≤ (firstHitPrefix qV onE (qE.length + 1)).1 ∧
      (firstHitPrefix qV onE (qE.length + 1)).1 ≤ qE.length ∧
      (∀ t < qV.length, qV.getD t 0 < G.n) ∧
      (∀ t < qE.length, qE.getD t 0 < G.m)) ∧
    (∀ a b : Fin σ, a ≠ b → Disjoint {v | v ∈ (P_work a).verts} {v | v ∈ (P_work b).verts}) ∧
    (∀ (arcChoice : Fin D.R_work.cells.length → Bool) (k : Fin σ),
      T_work.IsOrthogonal arcChoice (by wr_omega : 0 < σ) Γ_work C_work (P_work k)) ∧
    (∀ k : Fin σ, (P_work k).last ∈ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).ports) ∧
    (∀ k : Fin σ, ∃ (a₀ a₁ : Fin σ → ℕ),
      (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < (P_work k).verts.length ∧
        (∀ t : Fin (P_work k).verts.length, (P_work k).verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
        (∀ t : Fin (P_work k).edges.length, (P_work k).edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
      (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) ∧
    (∀ a b : Fin σ, a < b → D.S_work.sites.idxOf (P_work a).first < D.S_work.sites.idxOf (P_work b).first) := by
  intro C_work Γ_work P_work
  let h := 6 * σ + 21
  have hodd : Odd h := ⟨3 * σ + 10, by wr_omega⟩
  let B := candSubwallInterior (by wr_omega : 3 ≤ h) W₀ a_cand
  let B_Z := B.toDeleteVerts hdisjZ
  let origE := inducedOrigE (deleteVertsGraph G Z) M_comp
  let gToComp := invEdgeTable G.m origE (delEdgeToG G Z) origE.length
  let Γ_e := T.fullTrace hR_cyl hGe hAve
  let Γ_w := T.fullTrace hR_cyl hGw hAvw
  obtain ⟨_, hgLen, edgeToG, hctg_eq, _, hctg_edge, hctg_surj, hinv_ok⟩ :=
    invEdgeTable_compEdgeToG_inv hG (by wr_omega : 2 ≤ h) B hdisjZ hMlen hM
  have hrel_inj : ∀ {u v}, u ∈ D.vs_work → v ∈ D.vs_work → D.vs_work.idxOf u = D.vs_work.idxOf v → u = v := by
    intro u v hu hv heq
    rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu),
        ← List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)]; congr 1
  have hper_k : ∀ k : Fin σ,
      let r := (2 * σ + 6) - k.1
      let qV := radialRawVs d r (2 * σ + 13) 2
      let qE := radialRawEs d (List.range G.m) r (2 * σ + 13) 2
      let a := lastHitPrefix qV onW (qE.length + 1)
      let b := (firstHitPrefix qV onE (qE.length + 1)).1
      ((ReadRowDescInput.mk 0 d r (2 * σ + 13) 2 (List.range G.m) 0).RowValid ∧
        qV.length = qE.length + 1 ∧ qE.length < G.n ∧ a ≤ b ∧ b ≤ qE.length ∧
        (∀ t < qV.length, qV.getD t 0 < G.n) ∧ (∀ t < qE.length, qE.getD t 0 < G.m)) ∧
      ∃ (u_f : ℕ),
        (P_work k).IsPathIn D.S_work.graph {v | v < D.S_work.graph.n} {e | e < D.S_work.graph.m} ∧
        (P_work k).first = D.vs_work.idxOf u_f ∧
        u_f ∈ D.Ω_work ∧
        u_f ∈ (B_Z.subdiv.edgePath s(gridVertex (2 * h) r (2 * (σ + 5) + 1),
          gridVertex (2 * h) r (2 * (σ + 5)))).verts ∧
        (P_work k).first ∈ D.S_work.sites ∧
        (P_work k).last ∈ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).ports ∧
        (∀ v ∈ (P_work k).inner, v ∉ D.S_work.sites) ∧
        (∀ v ∈ (P_work k).verts, ∃ u ∈ B_Z.rowVerts r, u ∈ D.vs_work ∧ v = D.vs_work.idxOf u) ∧
        (∃ (a₀ a₁ : Fin σ → ℕ),
          (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < (P_work k).verts.length ∧
            (∀ t : Fin (P_work k).verts.length, (P_work k).verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
            (∀ t : Fin (P_work k).edges.length, (P_work k).edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
          (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) := by
    intro k
    let r := (2 * σ + 6) - k.1
    have hr1 : σ + 6 < r := by dsimp only [r]; wr_omega
    have hr2 : r < 5 * σ + 14 := by dsimp only [r]; wr_omega
    have hjHi_eq : 2 * (σ + 6) + 1 = 2 * σ + 13 := by wr_omega
    obtain ⟨hRV, hqV_eq, hqE_id⟩ := radialRaw_eq_rowSubpathLeft hσ W₀ a_cand d hdQ hdr hdj
      hdHV hdHE hdbt (List.range G.m) (by simp) r (2 * σ + 13) 2 (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    obtain ⟨_, _, hqE_comp⟩ := radialRaw_eq_rowSubpathLeft hσ W₀ a_cand d hdQ hdr hdj
      hdHV hdHE hdbt gToComp (le_of_eq hgLen.symm) r (2 * σ + 13) 2 (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
    change radialRawVs d r (2 * σ + 13) 2 = (B.rowSubpathLeft r (2 * σ + 13) 2).verts at hqV_eq
    change radialRawEs d (List.range G.m) r (2 * σ + 13) 2 =
      (B.rowSubpathLeft r (2 * σ + 13) 2).edges.map (fun e => (List.range G.m).getD e 0) at hqE_id
    change radialRawEs d gToComp r (2 * σ + 13) 2 =
      (B.rowSubpathLeft r (2 * σ + 13) 2).edges.map (fun e => gToComp.getD e 0) at hqE_comp
    have hQ0B := B.rowSubpathLeft_spec (by wr_omega : 0 < r) (by wr_omega : r + 1 < h)
      (by wr_omega : 2 ≤ 2 * σ + 13) (by wr_omega : 2 * σ + 13 < 2 * h)
    have hqE_eq : radialRawEs d (List.range G.m) r (2 * σ + 13) 2 = (B.rowSubpathLeft r (2 * σ + 13) 2).edges := by
      rw [hqE_id]; apply List.ext_getElem (by simp); intro t ht1 ht2
      simp only [List.getElem_map]
      have het : (B.rowSubpathLeft r (2 * σ + 13) 2).edges[t]'ht2 < G.m := (hQ0B.1.2.2.2.2 ⟨t, ht2⟩).1
      rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact het), List.getElem_range]
    have hqV_len : (radialRawVs d r (2 * σ + 13) 2).length = (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length + 1 := by
      rw [hqV_eq, hqE_eq]; exact hQ0B.1.2.2.1.symm
    have hqV_lt : ∀ t < (radialRawVs d r (2 * σ + 13) 2).length, (radialRawVs d r (2 * σ + 13) 2).getD t 0 < G.n := by
      intro t ht; rw [List.getD_eq_getElem _ _ ht]; exact hQ0B.1.2.2.2.1 _ (hqV_eq ▸ List.getElem_mem ht)
    have hqE_lt : ∀ t < (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length,
        (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).getD t 0 < G.m := by
      intro t ht; rw [List.getD_eq_getElem _ _ ht, List.getElem_of_eq hqE_eq ht]
      exact (hQ0B.1.2.2.2.2 ⟨t, hqE_eq ▸ ht⟩).1
    have hqE_lt_n : (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length < G.n := by
      have hsub : (B.rowSubpathLeft r (2 * σ + 13) 2).verts.toFinset ⊆ Finset.range G.n := fun v hv =>
        Finset.mem_range.mpr (hQ0B.1.2.2.2.1 v (List.mem_toFinset.mp hv))
      have hcard : (B.rowSubpathLeft r (2 * σ + 13) 2).verts.length ≤ G.n := by
        rw [← List.toFinset_card_of_nodup hQ0B.1.2.1]; exact le_trans (Finset.card_le_card hsub) (by simp)
      rw [← hqV_eq, hqV_len] at hcard; wr_omega
    let Q : Path := ⟨radialRawVs d r (2 * σ + 13) 2, radialRawEs d gToComp r (2 * σ + 13) 2⟩
    have hQv_B : Q.verts = (B.rowSubpathLeft r (2 * σ + 13) 2).verts := hqV_eq
    have hQv : Q.verts = (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts := by
      rw [hQv_B, hjHi_eq, toDeleteVerts_rowSubpathLeft_verts B hdisjZ (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)]
    have hQrow : ∀ v ∈ Q.verts, v ∈ B_Z.rowVerts r := fun v hv => by
      rcases hQ0B.2.2.2.1 v (hQv_B ▸ hv) with ⟨u, hu, rfl⟩ | ⟨u, hu, v', hv', hadj, hm⟩
      · exact Or.inl ⟨u, hu, (B.toDeleteVerts_vertMap hdisjZ u).symm⟩
      · refine Or.inr ⟨u, hu, v', hv', hadj, ?_⟩
        rw [B.toDeleteVerts_edgePath_verts hdisjZ (elemWallRow_subset_verts' (by wr_omega) u hu)
          (elemWallRow_subset_verts' (by wr_omega) v' hv') hadj]; exact hm
    have hQ_vert_comp : ∀ v ∈ Q.verts, v ∈ B_Z.compassVerts := fun v hv => by
      apply B_Z.verts_subset_compassVerts
      rcases hQrow v hv with ⟨u, hu, rfl⟩ | ⟨u, hu, v', hv', hadj, hm⟩
      · exact Or.inl ⟨u, elemWallRow_subset_verts' (by wr_omega) u hu, rfl⟩
      · exact Or.inr ⟨u, elemWallRow_subset_verts' (by wr_omega) u hu, v',
          elemWallRow_subset_verts' (by wr_omega) v' hv', hadj, hm⟩
    have hQ_edge_bij : ∀ t : Fin (B.rowSubpathLeft r (2 * σ + 13) 2).edges.length,
        ∃ j : Fin B_Z.compassGraph.m,
          gToComp.getD ((B.rowSubpathLeft r (2 * σ + 13) 2).edges[t.1]'t.2) 0 = j.1 ∧
          B_Z.compassGraph.edge j = G.edge ⟨(B.rowSubpathLeft r (2 * σ + 13) 2).edges[t.1]'t.2, (hQ0B.1.2.2.2.2 t).1⟩ ∧
          (edgeToG j).1 = (B.rowSubpathLeft r (2 * σ + 13) 2).edges[t.1]'t.2 := by
      intro t; obtain ⟨he_lt, _, hjoins⟩ := hQ0B.1.2.2.2.2 t; simp only [Fin.getElem_fin] at hjoins
      have ht1 : t.1 < (B.rowSubpathLeft r (2 * σ + 13) 2).verts.length := by have := hQ0B.1.2.2.1; wr_omega
      have ht2 : t.1 + 1 < (B.rowSubpathLeft r (2 * σ + 13) 2).verts.length := by have := hQ0B.1.2.2.1; wr_omega
      rw [List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht2] at hjoins
      have hv1 := hQ_vert_comp _ (by rw [hQv_B]; exact List.getElem_mem ht1)
      have hv2 := hQ_vert_comp _ (by rw [hQv_B]; exact List.getElem_mem ht2)
      have hce1 : (G.edge ⟨(B.rowSubpathLeft r (2 * σ + 13) 2).edges[t.1]'t.2, he_lt⟩).1 ∈ B_Z.compassVerts := by
        rcases hjoins with ⟨a1, _⟩ | ⟨a1, _⟩ <;> rw [a1] <;> assumption
      have hce2 : (G.edge ⟨(B.rowSubpathLeft r (2 * σ + 13) 2).edges[t.1]'t.2, he_lt⟩).2 ∈ B_Z.compassVerts := by
        rcases hjoins with ⟨_, a2⟩ | ⟨_, a2⟩ <;> rw [a2] <;> assumption
      obtain ⟨j, hj⟩ := hctg_surj ⟨(B.rowSubpathLeft r (2 * σ + 13) 2).edges[t.1]'t.2, he_lt⟩ hce1 hce2
      refine ⟨j, ?_, (hctg_edge j).symm.trans (by rw [hj]), congrArg Fin.val hj⟩
      have := hinv_ok j; rwa [hj] at this
    have hQin : Q.IsPathIn B_Z.compassGraph {v | v < B_Z.compassGraph.n} {e | e < B_Z.compassGraph.m} := by
      refine ⟨hQv_B.symm ▸ hQ0B.1.1, hQv_B.symm ▸ hQ0B.1.2.1,
        by change (radialRawEs d gToComp r (2 * σ + 13) 2).length + 1 = Q.verts.length
           rw [hqE_comp, List.length_map, hQv_B]; exact hQ0B.1.2.2.1,
        fun v hv => hQ0B.1.2.2.2.1 v (hQv_B ▸ hv), fun ⟨t, ht⟩ => ?_⟩
      have ht0 : t < (B.rowSubpathLeft r (2 * σ + 13) 2).edges.length := by
        change t < (radialRawEs d gToComp r (2 * σ + 13) 2).length at ht
        rw [hqE_comp, List.length_map] at ht; exact ht
      obtain ⟨j, hj, hj_edge, _⟩ := hQ_edge_bij ⟨t, ht0⟩
      have hget : Q.edges[t]'ht = j.1 := by
        change (radialRawEs d gToComp r (2 * σ + 13) 2)[t]'ht = j.1
        rw [List.getElem_of_eq hqE_comp ht, List.getElem_map]; exact hj
      refine ⟨hget ▸ j.2, hget ▸ j.2, ?_⟩
      have hfin : (⟨Q.edges[t]'ht, hget ▸ j.2⟩ : Fin B_Z.compassGraph.m) = j := Fin.ext hget
      change Joins (B_Z.compassGraph.edge ⟨Q.edges[t]'ht, hget ▸ j.2⟩) (Q.verts.getD t 0) (Q.verts.getD (t + 1) 0)
      rw [hfin, hj_edge, hQv_B]; exact (hQ0B.1.2.2.2.2 ⟨t, ht0⟩).2.2
    obtain ⟨Q_ex, hQex_v, _, _, ⟨kw, hkw, hkw_tr⟩, ⟨ke, hke, hke_tr⟩, _, _, _, _⟩ :=
      middle_row_hits_tracks hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec hsep_e hsep_w hlab_6 h6_in_w h6_in_e hr1 hr2
    have hQv_eq_ex : radialRawVs d r (2 * σ + 13) 2 = Q_ex.verts := hQv.trans hQex_v.symm
    have hhit_w_ex : ∃ t < (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length + 1,
        onW.getD ((radialRawVs d r (2 * σ + 13) 2).getD t 0) 0 ≠ 0 := by
      have hkw' : kw < (radialRawVs d r (2 * σ + 13) 2).length := by rw [hQv_eq_ex]; exact hkw
      exact ⟨kw, by wr_omega, (honW _ (hqV_lt kw hkw')).mpr (by rw [List.getD_eq_getElem _ _ hkw', List.getElem_of_eq hQv_eq_ex hkw']; exact hkw_tr)⟩
    have hhit_e_ex : ∃ t < (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length + 1,
        onE.getD ((radialRawVs d r (2 * σ + 13) 2).getD t 0) 0 ≠ 0 := by
      have hke' : ke < (radialRawVs d r (2 * σ + 13) 2).length := by rw [hQv_eq_ex]; exact hke
      exact ⟨ke, by wr_omega, (honE _ (hqV_lt ke hke')).mpr (by rw [List.getD_eq_getElem _ _ hke', List.getElem_of_eq hQv_eq_ex hke']; exact hke_tr)⟩
    obtain ⟨ha_lt_n, ha_ne, ha_max_m⟩ := lastHitPrefix_spec hhit_w_ex
    obtain ⟨_, hb_lt_n, hb_ne, hb_min_m⟩ := firstHitPrefix_spec hhit_e_ex
    wr_set a := lastHitPrefix (radialRawVs d r (2 * σ + 13) 2) onW ((radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length + 1)
    wr_set b := (firstHitPrefix (radialRawVs d r (2 * σ + 13) 2) onE ((radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length + 1)).1
    have ha_lt : a < Q.verts.length := by change a < (radialRawVs d r (2 * σ + 13) 2).length; wr_omega
    have hb_lt : b < Q.verts.length := by change b < (radialRawVs d r (2 * σ + 13) 2).length; wr_omega
    have ha_tr : Q.verts[a]'ha_lt ∈ T.trackNodes Γ_w := by
      have := (honW _ (hqV_lt a ha_lt)).mp ha_ne; rwa [List.getD_eq_getElem _ _ ha_lt] at this
    have hb_tr : Q.verts[b]'hb_lt ∈ T.trackNodes Γ_e := by
      have := (honE _ (hqV_lt b hb_lt)).mp hb_ne; rwa [List.getD_eq_getElem _ _ hb_lt] at this
    have ha_max : ∀ t (ht : t < Q.verts.length), a < t → Q.verts[t]'ht ∉ T.trackNodes Γ_w := fun t ht hgt htr =>
      ((honW _ (hqV_lt t ht)).mpr (by rw [List.getD_eq_getElem _ _ ht]; exact htr))
        (ha_max_m t (by change t < (radialRawVs d r (2 * σ + 13) 2).length at ht; wr_omega) hgt)
    have hb_min : ∀ t (ht : t < Q.verts.length), t < b → Q.verts[t]'ht ∉ T.trackNodes Γ_e := fun t ht hlt htr =>
      ((honE _ (hqV_lt t ht)).mpr (by rw [List.getD_eq_getElem _ _ ht]; exact htr)) (hb_min_m t hlt)
    obtain ⟨posB, _, _, hposB_mono, _, hposB_seg⟩ := rowSubpathLeft_layer_intervals hodd (by wr_omega : 0 < r)
      (by wr_omega : r + 1 < h) (by wr_omega : 2 ≤ 2 * (σ + 6) + 1) (by wr_omega : 2 * (σ + 6) + 1 < 2 * h) B
    have hqV_B_eq : (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts = Q.verts := by rw [hjHi_eq, hQv_B]
    have ha_in_w : a ≤ posB ⟨(2 * (σ + 6) + 1) - (2 * (σ + 5) + 1) + 1, by wr_omega⟩ := by
      have hseg := hposB_seg (σ + 5) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      have ht0 : a < (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts.length := by rw [hqV_B_eq]; exact ha_lt
      exact ((hseg.1 a ht0).mp (by
        rw [List.getElem_of_eq hqV_B_eq ht0, ← toDeleteVerts_layerCycle_verts hodd (by wr_omega) B hdisjZ,
            ← (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1]; exact T.trackNodes_fullTrace_subset hR_cyl hGw hAvw ha_tr)).2
    have hb_in_e : posB ⟨(2 * (σ + 6) + 1) - (2 * 2 + 1), by wr_omega⟩ ≤ b := by
      have hseg := hposB_seg 2 (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      have ht0 : b < (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts.length := by rw [hqV_B_eq]; exact hb_lt
      exact ((hseg.1 b ht0).mp (by
        rw [List.getElem_of_eq hqV_B_eq ht0, ← toDeleteVerts_layerCycle_verts hodd (by wr_omega) B hdisjZ,
            ← (hC_spec 2 (by wr_omega) (by wr_omega)).1]; exact T.trackNodes_fullTrace_subset hR_cyl hGe hAve hb_tr)).1
    have hab_le : a ≤ b := by
      have hlt : (⟨(2 * (σ + 6) + 1) - (2 * (σ + 5) + 1) + 1, by wr_omega⟩ : Fin (2 * (σ + 6) + 1 - 2 + 1)) <
          ⟨(2 * (σ + 6) + 1) - (2 * 2 + 1), by wr_omega⟩ := Fin.mk_lt_mk.mpr (by wr_omega)
      have := hposB_mono hlt; wr_omega
    have hQ_ring_edge : ∀ (t : ℕ) (ht : t < (pathSlice Q a b).edges.length) (i : Fin σ),
        ∀ (heQ0 : a + t < (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).edges.length),
        (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).edges[a + t]'heQ0 ∈ (B_Z.layerCycle (4 + i.1)).edges →
        (pathSlice Q a b).edges[t]'ht ∈ (C_comp (4 + i.1) (by wr_omega) (by wr_omega)).edges := by
      intro t ht i heQ0 he_mem
      have hQ0Z := B_Z.rowSubpathLeft_spec (by wr_omega : 0 < r) (by wr_omega : r + 1 < h)
        (by wr_omega : 2 ≤ 2 * (σ + 6) + 1) (by wr_omega : 2 * (σ + 6) + 1 < 2 * h)
      have hL0Z := B_Z.layerCycle_spec hodd (by wr_omega : 2 * (4 + i.1) + 2 < h)
      obtain ⟨he_ltZ, _, hjoinsZ⟩ := hQ0Z.1.2.2.2.2 ⟨a + t, heQ0⟩
      rcases List.mem_iff_getElem.mp he_mem with ⟨m, hm, hm_eq⟩
      obtain ⟨hm_ltZ, hjoinsL⟩ := hL0Z.1.2.2.2.2.2 ⟨m, hm⟩
      simp only [Fin.getElem_fin] at hjoinsZ hjoinsL
      have hgeZ : (deleteVertsGraph G Z).edge ⟨(B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).edges[a + t]'heQ0, he_ltZ⟩ =
          (deleteVertsGraph G Z).edge ⟨(B_Z.layerCycle (4 + i.1)).edges[m]'hm, hm_ltZ⟩ := by
        congr 1; exact Fin.ext hm_eq.symm
      rw [hgeZ] at hjoinsZ
      have ht1Z : a + t < (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts.length := by have := hQ0Z.1.2.2.1; wr_omega
      have ht2Z : a + t + 1 < (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts.length := by have := hQ0Z.1.2.2.1; wr_omega
      have hmv1 : m < (B_Z.layerCycle (4 + i.1)).verts.length := hL0Z.1.2.1 ▸ hm
      have hmv2 : (m + 1) % (B_Z.layerCycle (4 + i.1)).verts.length < (B_Z.layerCycle (4 + i.1)).verts.length :=
        Nat.mod_lt _ hL0Z.1.1
      rw [List.getD_eq_getElem _ _ ht1Z, List.getD_eq_getElem _ _ ht2Z] at hjoinsZ
      rw [List.getD_eq_getElem _ _ hmv1, List.getD_eq_getElem _ _ hmv2] at hjoinsL
      have hrv_eq := toDeleteVerts_rowSubpathLeft_verts B hdisjZ (by wr_omega : 0 < r) (by wr_omega : r + 1 < h)
        (by wr_omega : 2 ≤ 2 * (σ + 6) + 1) (by wr_omega : 2 * (σ + 6) + 1 < 2 * h)
      have hv1_in : (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts[a + t]'(hrv_eq ▸ ht1Z) ∈
          (B.layerCycle (4 + i.1)).verts := by
        rw [← toDeleteVerts_layerCycle_verts hodd (by wr_omega) B hdisjZ]
        have h1 : (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts[a + t]'(hrv_eq ▸ ht1Z) =
            (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts[a + t]'ht1Z :=
          (List.getElem_of_eq hrv_eq ht1Z).symm
        rw [h1]
        rcases hjoinsZ with ⟨g1, _⟩ | ⟨_, g2⟩ <;> rcases hjoinsL with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
          first | (rw [← g1, f1]; exact List.getElem_mem _) | (rw [← g2, f2]; exact List.getElem_mem _)
      have hv2_in : (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts[a + t + 1]'(hrv_eq ▸ ht2Z) ∈
          (B.layerCycle (4 + i.1)).verts := by
        rw [← toDeleteVerts_layerCycle_verts hodd (by wr_omega) B hdisjZ]
        have h2 : (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts[a + t + 1]'(hrv_eq ▸ ht2Z) =
            (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts[a + t + 1]'ht2Z :=
          (List.getElem_of_eq hrv_eq ht2Z).symm
        rw [h2]
        rcases hjoinsZ with ⟨_, g2⟩ | ⟨g1, _⟩ <;> rcases hjoinsL with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;>
          first | (rw [← g2, f2]; exact List.getElem_mem _) | (rw [← g1, f1]; exact List.getElem_mem _)
      have hsegiB := hposB_seg (4 + i.1) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega) (by wr_omega)
      have hb1 := (hsegiB.1 (a + t) (hrv_eq ▸ ht1Z)).mp hv1_in
      have hb2 := (hsegiB.1 (a + t + 1) (hrv_eq ▸ ht2Z)).mp hv2_in
      have ht_eB : a + t < (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).edges.length := by
        have h1 : (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).edges.length + 1 =
            (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts.length := by rw [hjHi_eq]; exact hQ0B.1.2.2.1
        have h2 := hQ0Z.1.2.2.1
        have hvl : (B_Z.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts.length =
            (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).verts.length := congrArg List.length hrv_eq
        wr_omega
      have heB_in : (B.rowSubpathLeft r (2 * (σ + 6) + 1) 2).edges[a + t]'ht_eB ∈ (B.layerCycle (4 + i.1)).edges :=
        (hsegiB.2 (a + t) ht_eB).mpr ⟨hb1.1, by wr_omega⟩
      have hSab_sp := pathSlice_spec hQin hab_le hb_lt
      have hQ_elen : a + t < Q.edges.length := by have := hQin.2.2.1; have := hSab_sp.2.2.1; wr_omega
      rw [hSab_sp.2.2.2.2.1 t ht, hC_def (4 + i.1) (by wr_omega) (by wr_omega)]
      change (radialRawEs d gToComp r (2 * σ + 13) 2)[a + t]'hQ_elen ∈ layerRawEs d gToComp (4 + i.1)
      obtain ⟨_, _, hEs_C⟩ := layerRaw_eq_layerCycle hσ W₀ a_cand d hdQ hdr hdj hdh hdHV hdHE hdVV hdVE hdbt
        gToComp (le_of_eq hgLen.symm) (by wr_omega : 2 * (4 + i.1) + 2 < h)
      rw [hEs_C, List.getElem_of_eq hqE_comp hQ_elen, List.getElem_map]
      exact List.mem_map.mpr ⟨_, by simpa only [hjHi_eq] using heB_in, rfl⟩
    have hrad := build_single_working_radial_of_slice hσ B hdisjZ hR_cyl hCyl T C_comp hC_spec
      hlab_3 h3_in_e D T_work hNest k Q hQv hQin hQrow a ha_lt ha_tr ha_max b hb_lt hb_tr hb_min hQ_ring_edge
    have hPk_eq : P_work k = liftPathWork D (pathSlice Q a b) := by
      have hSab_sp := pathSlice_spec hQin hab_le hb_lt
      have hP_verts_vs : ∀ t (ht : t < b - a + 1), Q.verts[a + t]'(by wr_omega) ∈ D.vs_work := by
        intro t ht
        have htP : t < (liftPathWork D (pathSlice Q a b)).verts.length := by
          simp only [liftPathWork, List.length_map, hSab_sp.2.1]; exact ht
        obtain ⟨u, _, hu_vs, heq⟩ := hrad.2.2.2.2.2.2.2.1 _ (List.getElem_mem htP)
        have hget : (liftPathWork D (pathSlice Q a b)).verts[t]'htP = D.vs_work.idxOf (Q.verts[a + t]'(by wr_omega)) := by
          simp only [liftPathWork, List.getElem_map, hSab_sp.2.2.2.1 t (by wr_omega)]
        rw [hget] at heq
        exact List.idxOf_lt_length_iff.mp (by rw [heq]; exact List.idxOf_lt_length_iff.mpr hu_vs)
      dsimp only [P_work]; rw [radialTrimmedPath_def]; unfold trimmedRemappedPath liftPathWork; dsimp only
      congr 1
      · apply List.ext_getElem
        · simp [hSab_sp.2.1]; rfl
        · intro t ht1 _
          have ht : t < b - a + 1 := by simpa [a, b] using ht1
          simp only [List.getElem_map, List.getElem_range]
          rw [hSab_sp.2.2.2.1 t (by wr_omega),
              List.getD_eq_getElem (radialRawVs d r (2 * σ + 13) 2) 0 (by change a + t < Q.verts.length; wr_omega)]
          exact hvTW _ (hP_verts_vs t ht)
      · apply List.ext_getElem
        · simp [hSab_sp.2.2.1]; rfl
        · intro t ht1 _
          have ht : t < b - a := by simpa [a, b] using ht1
          simp only [List.getElem_map, List.getElem_range]
          rw [hSab_sp.2.2.2.2.1 t (by wr_omega)]
          have ht_eB : a + t < (B.rowSubpathLeft r (2 * σ + 13) 2).edges.length := by
            have := hQ0B.1.2.2.1; have hqvl : Q.verts.length = (B.rowSubpathLeft r (2 * σ + 13) 2).verts.length :=
              congrArg List.length hqV_eq; wr_omega
          obtain ⟨j, hj, _, hje_G⟩ := hQ_edge_bij ⟨a + t, ht_eB⟩
          have hQe_get : Q.edges[a + t]'(by have := hQin.2.2.1; wr_omega) = j.1 := by
            change (radialRawEs d gToComp r (2 * σ + 13) 2)[a + t]'_ = j.1
            rw [List.getElem_of_eq hqE_comp _, List.getElem_map]; exact hj
          have hlt_m : Q.edges[a + t]'(by have := hQin.2.2.1; wr_omega) < B_Z.compassGraph.m := hQe_get ▸ j.2
          have hfin : (⟨Q.edges[a + t]'(by have := hQin.2.2.1; wr_omega), hlt_m⟩ : Fin B_Z.compassGraph.m) = j :=
            Fin.ext hQe_get
          rw [dite_eq_left hlt_m, hfin, hDam j, ← hctg_eq j, hje_G]
          have hget_id : (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).getD (a + t) 0 =
              (B.rowSubpathLeft r (2 * σ + 13) 2).edges[a + t]'ht_eB := by
            rw [List.getD_eq_getElem _ _ (hqE_eq.symm ▸ ht_eB)]; simp only [hqE_eq]
          rw [hget_id]
          have ht_lw : t < (liftPathWork D (pathSlice Q a b)).edges.length := by
            simp [liftPathWork, hSab_sp.2.2.1]; exact ht
          have het_lt : (liftPathWork D (pathSlice Q a b)).edges[t]'ht_lw < D.S_work.graph.m :=
            (hrad.1.2.2.2.2 ⟨t, ht_lw⟩).1
          have hm_work : D.S_work.graph.m = D.edges_work.length := by
            rw [Graph.m, D.hS_work_edges, List.length_map]
          have hget_lw : (liftPathWork D (pathSlice Q a b)).edges[t]'ht_lw =
              (D.edges_work.map Fin.val).idxOf ((B.rowSubpathLeft r (2 * σ + 13) 2).edges[a + t]'ht_eB) := by
            simp only [liftPathWork, List.getElem_map, hSab_sp.2.2.2.2.1 t (by wr_omega)]
            rw [dite_eq_left hlt_m, hfin, hDam j, ← hctg_eq j, hje_G]
          rw [hget_lw, hm_work] at het_lt
          rcases List.mem_map.mp (List.idxOf_lt_length_iff.mp (by simpa using het_lt)) with ⟨e', he'_mem, he'_eq⟩
          rw [← he'_eq]; exact heTW e' he'_mem
    have hb_le : b ≤ (radialRawEs d (List.range G.m) r (2 * σ + 13) 2).length := by wr_omega
    refine ⟨⟨hRV, hqV_len, hqE_lt_n, hab_le, hb_le, hqV_lt, hqE_lt⟩, Q.verts[a]'ha_lt, ?_⟩
    have htr : ∀ P' : Path, P' = liftPathWork D (pathSlice Q a b) →
        P'.IsPathIn D.S_work.graph {v | v < D.S_work.graph.n} {e | e < D.S_work.graph.m} ∧
        P'.first = D.vs_work.idxOf (Q.verts[a]'ha_lt) ∧
        Q.verts[a]'ha_lt ∈ D.Ω_work ∧
        Q.verts[a]'ha_lt ∈ (B_Z.subdiv.edgePath s(gridVertex (2 * h) r (2 * (σ + 5) + 1),
          gridVertex (2 * h) r (2 * (σ + 5)))).verts ∧
        P'.first ∈ D.S_work.sites ∧
        P'.last ∈ (D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1)).ports ∧
        (∀ v ∈ P'.inner, v ∉ D.S_work.sites) ∧
        (∀ v ∈ P'.verts, ∃ u ∈ B_Z.rowVerts r, u ∈ D.vs_work ∧ v = D.vs_work.idxOf u) ∧
        (∃ (a₀ a₁ : Fin σ → ℕ),
          (∀ i : Fin σ, a₀ i ≤ a₁ i ∧ a₁ i < P'.verts.length ∧
            (∀ t : Fin P'.verts.length, P'.verts[t] ∈ (C_work i).verts ↔ a₀ i ≤ t.1 ∧ t.1 ≤ a₁ i) ∧
            (∀ t : Fin P'.edges.length, P'.edges[t] ∈ (C_work i).edges ↔ a₀ i ≤ t.1 ∧ t.1 < a₁ i)) ∧
          (∀ i j : Fin σ, i < j → a₁ j < a₀ i)) := by rintro _ rfl; exact hrad
    exact htr (P_work k) hPk_eq
  refine ⟨fun k => (hper_k k).1, ?_, ?_, fun k => (hper_k k).2.choose_spec.2.2.2.2.2.1,
    fun k => (hper_k k).2.choose_spec.2.2.2.2.2.2.2.2, ?_⟩
  · intro a1 b1 hab; rw [Set.disjoint_left]; intro v hva hvb
    obtain ⟨ua, hua_row, hua_vs, rfl⟩ := (hper_k a1).2.choose_spec.2.2.2.2.2.2.2.1 v hva
    obtain ⟨ub, hub_row, hub_vs, heq⟩ := (hper_k b1).2.choose_spec.2.2.2.2.2.2.2.1 _ hvb
    exact Set.disjoint_left.mp (wall_rowVerts_disjoint' B_Z (by wr_omega) (by wr_omega) (fun h => hab (Fin.ext (by wr_omega))))
      hua_row ((hrel_inj hua_vs hub_vs heq) ▸ hub_row)
  · intro arcChoice k; have hPk := (hper_k k).2.choose_spec
    refine ⟨⟨hPk.1, hPk.2.2.2.2.1, ?_, hPk.2.2.2.2.2.2.1⟩, fun i => let ⟨a₀, a₁, horth, _⟩ := hPk.2.2.2.2.2.2.2.2; ⟨a₀ i, a₁ i, horth i⟩⟩
    have hport : (P_work k).last ∈ (D.R_work.cells[D.R_work.center]'D.hCyl_work.1).ports :=
      (show D.R_work.cells[D.R_work.center]'D.hCyl_work.1 = D.R_work.cells[0]'(by rw [← D.hcenter_zero]; exact D.hCyl_work.1) by
        congr 1; exact D.hcenter_zero).symm ▸ hPk.2.2.2.2.2.1
    rcases T_work.center_appears D.hCyl_work.1 with ⟨f0, hsf, idx, _, _, hstep⟩
    rcases List.mem_iff_getElem.mp hport with ⟨m, hm, hm_eq⟩
    exact Or.inr ⟨T_work.map.faceStep^[idx ⟨m, hm⟩] f0, hm_eq ▸ hstep ⟨m, hm⟩,
      (Map.sameFace_iff_eqvGen.mp ((T_work.map.sameFace_faceStep_iterate _ _).symm.trans hsf.symm)).mono fun _ _ h => Or.inl h⟩
  · intro a1 b1 hab
    obtain ⟨ua, _, hPa_f, hPa_Ω, hPa_ep, _⟩ := (hper_k a1).2
    obtain ⟨ub, _, hPb_f, hPb_Ω, hPb_ep, _⟩ := (hper_k b1).2
    have hmono_L := layerCycle_left_row_idxOf_mono hodd (by wr_omega : 2 * (σ + 5) + 2 < h)
      (by wr_omega) (by wr_omega) (by wr_omega) B_Z hPa_ep hPb_ep
    have hΩ_eq_cn : D.Ω_work = Rendition.cycleNodes R_cyl (C_comp (σ + 5) (by wr_omega) (by wr_omega)) := by
      have hfm : ∀ (l : List (Fin T.map.F)) (vs : List ℕ), l.map T.map.lab = vs.map some → l.filterMap T.map.lab = vs := by
        intro l; induction l with
        | nil => intro vs h; cases vs <;> simp at h ⊢
        | cons c t ih =>
          intro vs h; cases vs with
          | nil => simp at h
          | cons v vs' => simp only [List.map_cons, List.cons.injEq] at h; simp only [List.filterMap_cons, h.1]; exact congrArg (v :: ·) (ih vs' h.2)
      rw [D.hΩ_work_T]; exact hfm _ _ (T.fullTrace_labs hR_cyl hGw hAvw).1
    have hΩ_sub : D.Ω_work.Sublist (B_Z.layerCycle (σ + 5)).verts := by
      rw [hΩ_eq_cn, ← (hC_spec (σ + 5) (by wr_omega) (by wr_omega)).1]; exact Rendition.cycleNodes_sublist_verts R_cyl _
    have hΩ_vs : ∀ u ∈ D.Ω_work, u ∈ D.vs_work := fun u hu => by
      rcases T_work.outer_appears with ⟨f0, _, idx, _, _, hstep⟩
      rcases List.mem_iff_getElem.mp (D.hS_work_sites.symm ▸ List.mem_map.mpr ⟨u, hu, rfl⟩) with ⟨m, hm, hm_eq⟩
      have hlen := D.hR_work.2.2.1 _ ((T_work.isNode_iff _).mp ⟨_, hm_eq ▸ hstep ⟨m, hm⟩⟩)
      rw [D.hS_work_n] at hlen; exact List.idxOf_lt_length_iff.mp hlen
    have hmap_idxOf : ∀ (l : List ℕ) (x : ℕ), (∀ u ∈ l, u ∈ D.vs_work) → x ∈ l →
        (l.map D.vs_work.idxOf).idxOf (D.vs_work.idxOf x) = l.idxOf x := by
      intro l x hl hx; induction l with
      | nil => exact (List.not_mem_nil hx).elim
      | cons y ys ih =>
        by_cases hxy : y = x
        · subst hxy; simp
        · have hne : D.vs_work.idxOf y ≠ D.vs_work.idxOf x := fun h => hxy (hrel_inj (hl y (List.mem_cons_self ..)) (hl x hx) h)
          simp [hne, hxy, ih (fun u hu => hl u (List.mem_cons_of_mem _ hu)) ((List.mem_cons.mp hx).resolve_left (Ne.symm hxy))]
    rw [hPa_f, hPb_f, D.hS_work_sites, hmap_idxOf D.Ω_work ua hΩ_vs hPa_Ω, hmap_idxOf D.Ω_work ub hΩ_vs hPb_Ω]
    exact idxOf_sublist_mono hΩ_sub (B_Z.layerCycle_spec hodd (by wr_omega)).1.2.2.1 hPa_Ω hPb_Ω hmono_L.2.2

end MinorDecomp.Wall
