module

public import MinorDecomp.Wall.JumpElim
public import MinorDecomp.Wall.BlockSubtrans
import MinorDecomp.Wall.NonFlatRawCross
import MinorDecomp.Wall.NonFlatDetours
import Mathlib.Data.List.GetD
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace MinorDecomp

namespace Wall

public section

/-- **Case 2 of `[GSW, Lemma 7.1]`:**
If a clean block `[sk .. sk + w' + 39]` avoiding `𝒴` (`L = sk + 20`, `Rf = sk + 20 + w' - 1`,
`w' ≥ 2`, `17 ≤ s`) has its inner subtransaction `Q` **isolated** and **not flat** in
`SZ := deleteVertsSociety S Z`, then there exist two vertex-disjoint simple paths `X1, X2 ⊆ CI_{15}`
linking `(pO (L - 3))[xLo 15] ↔ (pO (Rf + 2))[yHi 15]` and
`(pO (Rf + 2))[xLo 15] ↔ (pO (L - 3))[yHi 15]` whose vertices all lie in
`(stripSubgraph SZ Q XQ YQ).verts`, on `D.pO col` (`sk + 2 ≤ col ≤ Rf + 17`), or on the
`[sk + 2 .. Rf + 17]` sub-arcs of `C 1 .. C 15`. -/
theorem OrthTransData.non_flat_isolated_block_cross {S : Society} {R : Rendition} {T : TracedMap S R}
    (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs17 : 17 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsPlanarWithSegments S P X Y)
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {Z : Finset ℕ} {𝒴 : Finset (Fin w)}
    (hZ_CI0 : ∀ z ∈ Z, z ∈ (T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded ⟨0, hs⟩) (hN.avoids_center ⟨0, hs⟩)) (C ⟨0, hs⟩)).verts)
    (hpO_noZ : ∀ i : Fin w, i ∉ 𝒴 → ∀ v ∈ (D.pO i).verts, v ∉ Z)
    {sk w' : ℕ} (hw' : 2 ≤ w') (hsk_hi : sk + w' + 40 ≤ w)
    (hclean : ∀ d : ℕ, d < w' + 40 → ∀ hlt : sk + d < w, (⟨sk + d, hlt⟩ : Fin w) ∉ 𝒴)
    {Q : Transaction}
    (hQ_len : Q.paths.length = w')
    (hQ_props : ∀ t : Fin Q.paths.length,
      Q.paths[t].verts = (D.pO ⟨sk + 20 + t.1, by omega⟩).verts ∧
      Q.paths[t].first = D.xs ⟨sk + 20 + t.1, by omega⟩ ∧
      Q.paths[t].last = D.ys ⟨sk + 20 + t.1, by omega⟩)
    (hQ_planar : IsPlanarWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hnotFlat : ¬ IsFlatTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)) :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
    let colL0 : Fin w := ⟨sk + 17, by omega⟩
    let colR0 : Fin w := ⟨sk + 20 + w' + 1, by omega⟩
    let SZ := deleteVertsSociety S Z
    let XQ := D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    let YQ := D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩
    ∃ X1 X2 : List ℕ,
      IsSimplePath S.graph.adj X1 ∧ (∀ v ∈ X1, v < S.graph.n) ∧ (∀ v ∈ X1, v ∈ CI15.verts) ∧
      IsSimplePath S.graph.adj X2 ∧ (∀ v ∈ X2, v < S.graph.n) ∧ (∀ v ∈ X2, v ∈ CI15.verts) ∧
      (∀ v ∈ X1, v ∉ X2) ∧
      X1.head? = some ((D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega)) ∧
      X1.getLast? = some ((D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2) ∧
      X2.head? = some ((D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega)) ∧
      X2.getLast? = some ((D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2) ∧
      (∀ v, (v ∈ X1 ∨ v ∈ X2) →
        v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
        (∃ col : Fin w, sk + 2 ≤ col.1 ∧ col.1 ≤ sk + w' + 36 ∧ v ∈ (D.pO col).verts) ∨
        (∃ (m : Fin 15),
          let r : Fin s := ⟨m.1 + 1, by omega⟩
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cLo r ⟨sk + 2, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + w' + 36, by omega⟩) ∨
             (D.cLo r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - (sk + 2), by omega⟩)))) := by
  classical
  intro r15 CI15 colL0 colR0 SZ XQ YQ
  let r0 : Fin s := ⟨0, hs⟩
  let r1 : Fin s := ⟨1, by omega⟩
  let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
  let L : Fin w := ⟨sk + 20, by omega⟩
  let Rf : Fin w := ⟨sk + 20 + w' - 1, by omega⟩
  have hSZ_valid : SZ.IsValid := deleteVertsSociety_isValid hS Z
  have hL2 : ∀ r : Fin s, 2 ≤ (D.ringCyc r).verts.length := fun r => by
    have h0 := D.hc_bounds r ⟨0, by have := D.hw_pos; omega⟩
    have h1 := D.hc_bounds r ⟨1, by have := D.hw_pos; omega⟩
    have hs01 := D.hc_strict r (show (⟨0, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨1, by have := D.hw_pos; omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    omega
  -- Five radial columns: `L - 3, L - 2, L - 1, Rf + 1, Rf + 2` (all in `[sk + 17 .. sk + w' + 21]`).
  let radCol : Fin 5 → Fin w := fun i => match i.1 with
    | 0 => colL0
    | 1 => ⟨sk + 18, by omega⟩
    | 2 => ⟨sk + 19, by omega⟩
    | 3 => ⟨sk + 20 + w', by omega⟩
    | _ => colR0
  have hradCol_inj : Function.Injective radCol := by
    intro a b hab
    have hval := congrArg Fin.val hab
    fin_cases a <;> fin_cases b <;> simp [radCol, colL0, colR0] at hval ⊢ <;> omega
  have hradCol_bounds : ∀ i : Fin 5, colL0.1 ≤ (radCol i).1 ∧ (radCol i).1 ≤ colR0.1 := by
    intro i; fin_cases i <;> simp [radCol, colL0, colR0] <;> omega
  let keep : Fin S.graph.m → Bool := fun j =>
    decide (
      (∃ idx : Fin SZ.graph.m, idx.1 ∈ (stripSubgraph SZ Q XQ YQ).edges ∧ S.graph.edge j = SZ.graph.edge idx) ∨
      (∃ m : Fin 16, j.1 ∈ (C ⟨m.1 + 1, by omega⟩).edges) ∨
      (∃ i : Fin 5, j.1 ∈ (truncX1 hs17 D (radCol i)).edges ∨ j.1 ∈ (truncY1 hs17 D (radCol i)).edges))
  obtain ⟨A₀, A₁, hA0p, hA1p, hAdisj, hA0CI, hA1CI, hA0e, hA1e, hA0f, hA0l, hA1f, hA1l⟩ :=
    nonFlat_raw_cross hS hCyl hs17 hP D hw' hsk_hi hQ_planar hnotFlat radCol rfl rfl hradCol_inj keep
      (fun j h => by simp only [keep, decide_eq_true_eq]; exact Or.inl h)
      (fun m j h => by simp only [keep, decide_eq_true_eq]; exact Or.inr (Or.inl ⟨m, h⟩))
      (fun i j h => by simp only [keep, decide_eq_true_eq]; exact Or.inr (Or.inr ⟨i, h⟩))
  -- Step 3: Build the 30 open arcs and 30 detours for `m : Fin 15` (`r = m + 1 ∈ [1..15]`)!
  let ringOf (m : Fin 15) : Fin s := ⟨m.1 + 1, by omega⟩
  let colL (m : Fin 15) : Fin w := ⟨sk + 16 - m.1, by omega⟩
  let colR (m : Fin 15) : Fin w := ⟨sk + 20 + w' + 2 + m.1, by omega⟩
  let OpenArcL (m : Fin 15) : Set ℕ :=
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
      (t < D.cLo r ⟨colL0.1, by omega⟩ ∨ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ < t)}
  let OpenArcR (m : Fin 15) : Set ℕ :=
    let r := ringOf m
    let ov := (D.ringCyc r).verts.rotate (D.rot r)
    {v | ∃ (t : ℕ) (ht : t < ov.length), ov[t]'ht = v ∧
      D.cHi r ⟨colR0.1, by omega⟩ < t ∧ t < D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩}
  let uL (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨colL0.1, by omega⟩]'(by
      rw [List.length_rotate]; have := D.hc_bounds r ⟨colL0.1, by omega⟩; omega)
  let vL (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩]'(by
      rw [List.length_rotate]; exact (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).2)
  let uR (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r ⟨colR0.1, by omega⟩]'(by
      rw [List.length_rotate]; exact (D.hc_bounds r ⟨colR0.1, by omega⟩).2)
  let vR (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩]'(by
      rw [List.length_rotate]; have := D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩; omega)
  obtain ⟨hkeep_edge_OpenL, hkeep_edge_OpenR, hCI_sub_CI15, hCI_disj_C, DetL, DetR,
    hDetL_sp, hDetR_sp, hDetL_disj_DetL, hDetR_disj_DetR, hDetL_disj_DetR⟩ :=
    nonFlat_detour_package hS hCyl hs17 hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean hQ_len hQ_props hQ_planar hIso
  -- Helper: classify every vertex of `A₀.verts ∪ A₁.verts` (every edge satisfies `keep` and `v ∈ CI15`, so `v ∉ C 16`)!
  have hA_len2 : 2 ≤ A₀.verts.length ∧ 2 ≤ A₁.verts.length := by
    have hne0 : A₀.first ≠ A₀.last := by
      rw [hA0f, hA0l]; intro h
      have h1 : (D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega) ∈ (D.pO colL0).verts := List.getElem_mem _
      have h2 : (D.pO colR0).verts[D.yHi colR0 r15]'(D.hxy_ord colR0 r15).2.2.2.2 ∈ (D.pO colR0).verts := List.getElem_mem _
      exact Set.disjoint_left.mp (D.hpO_disj colL0 colR0 (fun he => by have := congrArg Fin.val he; dsimp only [colL0, colR0] at this; omega)) h1 (h ▸ h2)
    have hne1 : A₁.first ≠ A₁.last := by
      rw [hA1f, hA1l]; intro h
      have h1 : (D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega) ∈ (D.pO colR0).verts := List.getElem_mem _
      have h2 : (D.pO colL0).verts[D.yHi colL0 r15]'(D.hxy_ord colL0 r15).2.2.2.2 ∈ (D.pO colL0).verts := List.getElem_mem _
      exact Set.disjoint_left.mp (D.hpO_disj colR0 colL0 (fun he => by have := congrArg Fin.val he; dsimp only [colL0, colR0] at this; omega)) h1 (h ▸ h2)
    have hl : ∀ {P0 : Path}, P0.verts ≠ [] → P0.first ≠ P0.last → 2 ≤ P0.verts.length := by
      intro P0 hne hfl
      have hpos := List.length_pos_of_ne_nil hne
      by_contra hlt; have h1 : P0.verts.length = 1 := by omega
      apply hfl; rw [← path_verts_zero_nf hne, ← path_verts_last_nf hne]; congr 1; omega
    exact ⟨hl hA0p.1 hne0, hl hA1p.1 hne1⟩
  have hA_vert_class : ∀ v, (v ∈ A₀.verts ∨ v ∈ A₁.verts) →
      v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
      (∃ i : Fin 5, v ∈ (D.pO (radCol i)).verts) ∨
      (∃ m : Fin 15, v ∈ (C (ringOf m)).verts) := by
    intro v hv
    have hfrom_A : ∀ {P0 : Path}, P0.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} →
        2 ≤ P0.verts.length → (∀ x ∈ P0.verts, x ∈ CI15.verts) →
        (∀ e ∈ P0.edges, ∃ h : e < S.graph.m, keep ⟨e, h⟩ = true) → v ∈ P0.verts →
        v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
        (∃ i : Fin 5, v ∈ (D.pO (radCol i)).verts) ∨
        (∃ m : Fin 15, v ∈ (C (ringOf m)).verts) := by
      intro P0 hP0 hlen2 hCI hke hvP
      rcases List.mem_iff_getElem.mp hvP with ⟨k, hk, rfl⟩
      have hex_e : ∃ (e : Fin S.graph.m), keep e = true ∧ (P0.verts[k]'hk = (S.graph.edge e).1 ∨ P0.verts[k]'hk = (S.graph.edge e).2) := by
        by_cases hk1 : k + 1 < P0.verts.length
        · have he_lt : k < P0.edges.length := by have := hP0.2.2.1; omega
          obtain ⟨hlt, hkeep_e⟩ := hke _ (List.getElem_mem he_lt)
          obtain ⟨_, _, hjo⟩ := hP0.2.2.2.2 ⟨k, he_lt⟩
          rw [List.getD_eq_getElem P0.verts 0 hk, List.getD_eq_getElem P0.verts 0 hk1] at hjo
          refine ⟨⟨P0.edges[k]'he_lt, hlt⟩, hkeep_e, ?_⟩
          rcases hjo with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact Or.inl ha.symm
          · exact Or.inr hb.symm
        · have hk_pos : 0 < k := by omega
          have he_lt : k - 1 < P0.edges.length := by have := hP0.2.2.1; omega
          obtain ⟨hlt, hkeep_e⟩ := hke _ (List.getElem_mem he_lt)
          obtain ⟨_, _, hjo⟩ := hP0.2.2.2.2 ⟨k - 1, he_lt⟩
          rw [List.getD_eq_getElem P0.verts 0 (n := k - 1) (by omega), List.getD_eq_getElem P0.verts 0 (n := k - 1 + 1) (by omega)] at hjo
          have hidx : k - 1 + 1 = k := by omega
          simp only [hidx] at hjo
          refine ⟨⟨P0.edges[k - 1]'he_lt, hlt⟩, hkeep_e, ?_⟩
          rcases hjo with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact Or.inr hb.symm
          · exact Or.inl ha.symm
      obtain ⟨e, hkeep_e, hend⟩ := hex_e
      simp only [keep, decide_eq_true_eq] at hkeep_e
      rcases hkeep_e with ⟨idx, hidx, heq⟩ | ⟨m, hm⟩ | ⟨i, hi⟩
      · left; obtain ⟨_, h1, h2⟩ := (stripSubgraph_isSubgraphOf hSZ_valid hQ_planar).2 idx.1 hidx
        rw [heq] at hend
        rcases hend with h | h
        · exact h.symm ▸ h1
        · exact h.symm ▸ h2
      · right; right
        rcases List.mem_iff_getElem.mp hm with ⟨j, hj, hgj⟩
        obtain ⟨hlt', hjo'⟩ := (hN.grounded ⟨m.1 + 1, by omega⟩).1.2.2.2.2.2 ⟨j, hj⟩
        have hge : S.graph.edge e = S.graph.edge ⟨(C ⟨m.1 + 1, by omega⟩).edges[j]'hj, hlt'⟩ := by congr 1; exact Fin.ext hgj.symm
        rw [hge] at hend
        have hlen := (hN.grounded ⟨m.1 + 1, by omega⟩).1.2.1
        have hpos := (hN.grounded ⟨m.1 + 1, by omega⟩).1.1
        have hv1 : (C ⟨m.1 + 1, by omega⟩).verts.getD j 0 ∈ (C ⟨m.1 + 1, by omega⟩).verts := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hv2 : (C ⟨m.1 + 1, by omega⟩).verts.getD ((j + 1) % (C ⟨m.1 + 1, by omega⟩).verts.length) 0 ∈ (C ⟨m.1 + 1, by omega⟩).verts := by
          rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ hpos)]; exact List.getElem_mem _
        have hvCm : P0.verts[k]'hk ∈ (C ⟨m.1 + 1, by omega⟩).verts := by
          rcases hend with h | h <;> rcases hjo' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (h.trans ha) ▸ hv1
          · exact (h.trans ha) ▸ hv2
          · exact (h.trans hb) ▸ hv2
          · exact (h.trans hb) ▸ hv1
        have hm15 : m.1 < 15 := by
          by_contra hge15
          have hm_eq : m.1 = 15 := by have := m.2; omega
          have hfeq : (⟨m.1 + 1, by omega⟩ : Fin s) = ⟨16, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfeq] at hvCm
          exact hCI_disj_C (show r15 < ⟨16, by omega⟩ from Fin.mk_lt_mk.mpr (by omega)) _ (hCI _ (List.getElem_mem hk)) hvCm
        exact ⟨⟨m.1, hm15⟩, hvCm⟩
      · right; left; refine ⟨i, ?_⟩
        have hfromP : ∀ {Q0 : Path}, Q0.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} →
            e.1 ∈ Q0.edges → P0.verts[k]'hk ∈ Q0.verts := by
          intro Q0 hQ0 he0
          rcases List.mem_iff_getElem.mp he0 with ⟨j, hj, hgj⟩
          obtain ⟨hlt', _, hjo'⟩ := hQ0.2.2.2.2 ⟨j, hj⟩
          have hge : S.graph.edge e = S.graph.edge ⟨Q0.edges[j]'hj, hlt'⟩ := by congr 1; exact Fin.ext hgj.symm
          rw [hge] at hend
          have hlen := hQ0.2.2.1
          have hv1 : Q0.verts.getD j 0 ∈ Q0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hv2 : Q0.verts.getD (j + 1) 0 ∈ Q0.verts := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          rcases hend with h | h <;> rcases hjo' with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact (h.trans ha) ▸ hv1
          · exact (h.trans ha) ▸ hv2
          · exact (h.trans hb) ▸ hv2
          · exact (h.trans hb) ▸ hv1
        rcases hi with hX | hY
        · rcases (pathSlice_verts_mem _ _ _).mp (hfromP (truncX1_props hs17 D (radCol i)).1 hX) with ⟨_, _, _, hj, heq⟩
          exact heq ▸ List.getElem_mem hj
        · rcases (pathSlice_verts_mem _ _ _).mp (List.mem_reverse.mp (hfromP (truncY1_props hs17 D (radCol i)).1 hY)) with ⟨_, _, _, hj, heq⟩
          exact heq ▸ List.getElem_mem hj
    rcases hv with h0 | h1
    · exact hfrom_A hA0p hA_len2.1 hA0CI hA0e h0
    · exact hfrom_A hA1p hA_len2.2 hA1CI hA1e h1
  -- Endpoints of `A₀, A₁` avoid all 30 open arcs (`colL0, colR0` have indices inside `[cLo colL0, cHi colR0]` and `[cLo (2w-1-colR0), cHi (2w-1-colL0)]`)!
  have hends_not_open : ∀ m : Fin 15,
      A₀.first ∉ OpenArcL m ∧ A₀.last ∉ OpenArcL m ∧ A₁.first ∉ OpenArcL m ∧ A₁.last ∉ OpenArcL m ∧
      A₀.first ∉ OpenArcR m ∧ A₀.last ∉ OpenArcR m ∧ A₁.first ∉ OpenArcR m ∧ A₁.last ∉ OpenArcR m := by
    intro m
    have hpt_not_open : ∀ (col : Fin w), col = colL0 ∨ col = colR0 →
        ∀ v ∈ (D.pO col).verts, v ∉ OpenArcL m ∧ v ∉ OpenArcR m := by
      intro col hcol v hv
      have hi : ∃ i : Fin 5, radCol i = col := by
        rcases hcol with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨4, rfl⟩
      rcases hi with ⟨i, rfl⟩
      have hnd : ((D.ringCyc (ringOf m)).verts.rotate (D.rot (ringOf m))).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf m)).2.2.1
      have hb := hradCol_bounds i
      constructor
      · rintro ⟨t, ht, rfl, hts⟩
        have hvC : ((D.ringCyc (ringOf m)).verts.rotate (D.rot (ringOf m)))[t]'ht ∈ (C (ringOf m)).verts :=
          (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
        rcases List.mem_iff_getElem.mp hv with ⟨k, hk, heq⟩
        rcases (D.hxy_mem_C (radCol i) (ringOf m) k hk).mp (heq ▸ hvC) with hX | hY
        · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_X (ringOf m) (radCol i) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
          have := (hnd.getElem_inj_iff).mp heqt
          have h1 : D.cLo (ringOf m) ⟨colL0.1, by omega⟩ ≤ D.cLo (ringOf m) ⟨(radCol i).1, by omega⟩ := by
            by_cases h : colL0.1 = (radCol i).1
            · have : (⟨colL0.1, by omega⟩ : Fin (2 * w)) = ⟨(radCol i).1, by omega⟩ := Fin.ext h; rw [this]
            · have := D.hc_strict (ringOf m) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨(radCol i).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
              have := (D.hc_bounds (ringOf m) ⟨colL0.1, by omega⟩).1; omega
          have h2 := D.hc_strict (ringOf m) (show (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := (radCol i).2; omega))
          have := (D.hc_bounds (ringOf m) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
        · obtain ⟨t', ht1', ht2', _, heqt⟩ := (D.hc_mem_Y (ringOf m) (radCol i) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
          have := (hnd.getElem_inj_iff).mp heqt
          have h1 := D.hc_strict (ringOf m) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (radCol i).1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := (radCol i).2; omega))
          have h2 : D.cHi (ringOf m) ⟨2 * w - 1 - (radCol i).1, by omega⟩ ≤ D.cHi (ringOf m) ⟨2 * w - 1 - colL0.1, by omega⟩ := by
            by_cases h : colL0.1 = (radCol i).1
            · have : (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨2 * w - 1 - colL0.1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]
            · have := D.hc_strict (ringOf m) (show (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
              have := (D.hc_bounds (ringOf m) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
          have := (D.hc_bounds (ringOf m) ⟨colL0.1, by omega⟩).1; omega
      · rintro ⟨t, ht, rfl, ht1, ht2⟩
        have hvC : ((D.ringCyc (ringOf m)).verts.rotate (D.rot (ringOf m)))[t]'ht ∈ (C (ringOf m)).verts :=
          (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
        rcases List.mem_iff_getElem.mp hv with ⟨k, hk, heq⟩
        rcases (D.hxy_mem_C (radCol i) (ringOf m) k hk).mp (heq ▸ hvC) with hX | hY
        · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X (ringOf m) (radCol i) _).mp ⟨k, hX.1, hX.2, hk, heq⟩
          have := (hnd.getElem_inj_iff).mp heqt
          have hhi : D.cHi (ringOf m) ⟨(radCol i).1, by omega⟩ ≤ D.cHi (ringOf m) ⟨colR0.1, by omega⟩ := by
            by_cases h : (radCol i).1 = colR0.1
            · have : (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨colR0.1, by omega⟩ := Fin.ext h; rw [this]
            · have := D.hc_strict (ringOf m) (show (⟨(radCol i).1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
              have := (D.hc_bounds (ringOf m) ⟨colR0.1, by omega⟩).1; omega
          omega
        · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y (ringOf m) (radCol i) _).mp ⟨k, hY.1, hY.2, hk, heq⟩
          have := (hnd.getElem_inj_iff).mp heqt
          have hlo : D.cLo (ringOf m) ⟨2 * w - 1 - colR0.1, by omega⟩ ≤ D.cLo (ringOf m) ⟨2 * w - 1 - (radCol i).1, by omega⟩ := by
            by_cases h : (radCol i).1 = colR0.1
            · have : (⟨2 * w - 1 - (radCol i).1, by omega⟩ : Fin (2 * w)) = ⟨2 * w - 1 - colR0.1, by omega⟩ := Fin.ext (by dsimp only; omega); rw [this]
            · have := D.hc_strict (ringOf m) (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (radCol i).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
              have := (D.hc_bounds (ringOf m) ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
          omega
    have h1 := hpt_not_open colL0 (Or.inl rfl) ((D.pO colL0).verts[D.xLo colL0 r15]'(by have := D.hxy_ord colL0 r15; omega)) (List.getElem_mem (by have := D.hxy_ord colL0 r15; omega))
    have h2 := hpt_not_open colR0 (Or.inr rfl) ((D.pO colR0).verts[D.yHi colR0 r15]'(by have := D.hxy_ord colR0 r15; omega)) (List.getElem_mem (by have := D.hxy_ord colR0 r15; omega))
    have h3 := hpt_not_open colR0 (Or.inr rfl) ((D.pO colR0).verts[D.xLo colR0 r15]'(by have := D.hxy_ord colR0 r15; omega)) (List.getElem_mem (by have := D.hxy_ord colR0 r15; omega))
    have h4 := hpt_not_open colL0 (Or.inl rfl) ((D.pO colL0).verts[D.yHi colL0 r15]'(by have := D.hxy_ord colL0 r15; omega)) (List.getElem_mem (by have := D.hxy_ord colL0 r15; omega))
    exact ⟨hA0f ▸ h1.1, hA0l ▸ h2.1, hA1f ▸ h3.1, hA1l ▸ h4.1,
           hA0f ▸ h1.2, hA0l ▸ h2.2, hA1f ▸ h3.2, hA1l ▸ h4.2⟩
  -- Induction on `k ≤ 15`: after `k` stages, `B₀, B₁` have replaced `OpenArcL m` and `OpenArcR m` for all `m < k`!
  have hind : ∀ k : ℕ, k ≤ 15 →
      ∃ B₀ B₁ : List ℕ,
        IsSimplePath S.graph.adj B₀ ∧ IsSimplePath S.graph.adj B₁ ∧
        (∀ x ∈ B₀, x ∉ B₁) ∧
        B₀.head? = A₀.verts.head? ∧ B₀.getLast? = A₀.verts.getLast? ∧
        B₁.head? = A₁.verts.head? ∧ B₁.getLast? = A₁.verts.getLast? ∧
        (∀ x ∈ B₀, (x ∈ A₀.verts ∧ ∀ m : Fin 15, m.1 < k → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
          ∃ m : Fin 15, m.1 < k ∧ (x ∈ DetL m ∨ x ∈ DetR m)) ∧
        (∀ x ∈ B₁, (x ∈ A₁.verts ∧ ∀ m : Fin 15, m.1 < k → x ∉ OpenArcL m ∧ x ∉ OpenArcR m) ∨
          ∃ m : Fin 15, m.1 < k ∧ (x ∈ DetL m ∨ x ∈ DetR m)) ∧
        (∀ i (hi : i + 1 < B₀.length),
          (∃ m : Fin 15, m.1 < k ∧ ((B₀[i]'(by omega) ∈ DetL m ∧ B₀[i + 1]'hi ∈ DetL m) ∨ (B₀[i]'(by omega) ∈ DetR m ∧ B₀[i + 1]'hi ∈ DetR m))) ∨
          ∃ (j : ℕ) (hj : j + 1 < A₀.verts.length), B₀[i]'(by omega) = A₀.verts[j]'(by omega) ∧ B₀[i + 1]'hi = A₀.verts[j + 1]'hj) ∧
        (∀ i (hi : i + 1 < B₁.length),
          (∃ m : Fin 15, m.1 < k ∧ ((B₁[i]'(by omega) ∈ DetL m ∧ B₁[i + 1]'hi ∈ DetL m) ∨ (B₁[i]'(by omega) ∈ DetR m ∧ B₁[i + 1]'hi ∈ DetR m))) ∨
          ∃ (j : ℕ) (hj : j + 1 < A₁.verts.length), B₁[i]'(by omega) = A₁.verts[j]'(by omega) ∧ B₁[i + 1]'hi = A₁.verts[j + 1]'hj) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨A₀.verts, A₁.verts, path_isSimplePath_nf hA0p, path_isSimplePath_nf hA1p, hAdisj,
        rfl, rfl, rfl, rfl,
        fun x hx => Or.inl ⟨hx, fun m hm => (Nat.not_lt_zero _ hm).elim⟩,
        fun x hx => Or.inl ⟨hx, fun m hm => (Nat.not_lt_zero _ hm).elim⟩,
        fun i hi => Or.inr ⟨i, hi, rfl, rfl⟩, fun i hi => Or.inr ⟨i, hi, rfl, rfl⟩⟩
    | succ k ih =>
      intro hk15
      obtain ⟨B₀, B₁, hB0p, hB1p, hBdisj, hB0h, hB0t, hB1h, hB1t, hB0m, hB1m, hB0st, hB1st⟩ := ih (by omega)
      let mk : Fin 15 := ⟨k, by omega⟩
      have hDet_old_not_Ck : ∀ (m : Fin 15), m.1 < k → ∀ x, (x ∈ DetL m ∨ x ∈ DetR m) → x ∉ (C (ringOf mk)).verts := by
        intro m hm x hx
        have hlt : ringOf m < ringOf mk := Fin.mk_lt_mk.mpr (by dsimp only [ringOf, mk]; omega)
        rcases hx with hL | hR'
        · exact hCI_disj_C hlt x ((hDetL_sp m).2.2.2.1 x hL).1
        · exact hCI_disj_C hlt x ((hDetR_sp m).2.2.2.1 x hR').1
      have hOpenL_sub_C : ∀ x ∈ OpenArcL mk, x ∈ (C (ringOf mk)).verts := fun x hx => by
        rcases hx with ⟨t, ht, rfl, _⟩; exact (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
      have hOpenR_sub_C : ∀ x ∈ OpenArcR mk, x ∈ (C (ringOf mk)).verts := fun x hx => by
        rcases hx with ⟨t, ht, rfl, _⟩; exact (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
      -- Helper: any step `(x, y)` of `A₀` or `A₁` uses a `keep`-edge of `S.graph`!
      have hA_step_keep : ∀ {P0 : Path}, P0.IsPathIn S.graph {x | x < S.graph.n} {e | e < S.graph.m} →
          (∀ e ∈ P0.edges, ∃ h : e < S.graph.m, keep ⟨e, h⟩ = true) →
          ∀ j (hj : j + 1 < P0.verts.length),
            ∃ e : Fin S.graph.m, keep e = true ∧ Joins (S.graph.edge e) (P0.verts[j]'(by omega)) (P0.verts[j + 1]'hj) := by
        intro P0 hP0 hke j hj
        have hje : j < P0.edges.length := by have := hP0.2.2.1; omega
        obtain ⟨hlt, hkeep_e⟩ := hke _ (List.getElem_mem hje)
        obtain ⟨_, _, hjo⟩ := hP0.2.2.2.2 ⟨j, hje⟩
        rw [List.getD_eq_getElem P0.verts 0 (n := j) (by omega), List.getD_eq_getElem P0.verts 0 (n := j + 1) hj] at hjo
        exact ⟨⟨P0.edges[j]'hje, hlt⟩, hkeep_e, hjo⟩
      -- Stage 1 of step `k`: reroute `OpenArcL mk` via `DetL mk`!
      have hnd_mk : ((D.ringCyc (ringOf mk)).verts.rotate (D.rot (ringOf mk))).Nodup :=
        List.nodup_rotate.mpr (D.hringCyc_isCycle (ringOf mk)).2.2.1
      have huvL : uL mk ≠ vL mk := fun heq => by
        have := (hnd_mk.getElem_inj_iff).mp heq
        have := D.hc_strict (ringOf mk) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
        have := (D.hc_bounds (ringOf mk) ⟨colL0.1, by omega⟩).1; have := (D.hc_bounds (ringOf mk) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
      have huL_nb : uL mk ∉ OpenArcL mk := by
        rintro ⟨t, _, heq, hts⟩; have := (hnd_mk.getElem_inj_iff).mp heq
        have := D.hc_strict (ringOf mk) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
        have := (D.hc_bounds (ringOf mk) ⟨colL0.1, by omega⟩).1; have := (D.hc_bounds (ringOf mk) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
      have hvL_nb : vL mk ∉ OpenArcL mk := by
        rintro ⟨t, _, heq, hts⟩; have := (hnd_mk.getElem_inj_iff).mp heq
        have := D.hc_strict (ringOf mk) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0]; omega))
        have := (D.hc_bounds (ringOf mk) ⟨colL0.1, by omega⟩).1; have := (D.hc_bounds (ringOf mk) ⟨2 * w - 1 - colL0.1, by omega⟩).1; omega
      have hDetL_in_B : ∀ x ∈ pathInner (DetL mk), (x ∈ B₀ → x ∈ OpenArcL mk) ∧ (x ∈ B₁ → x ∈ OpenArcL mk) := by
        intro x hx
        have hpr := (hDetL_sp mk).2.2.2.2.2 x hx
        have hCIk := ((hDetL_sp mk).2.2.2.1 x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).1
        constructor
        · intro hx0
          rcases hB0m x hx0 with ⟨hxA0, hno_old⟩ | ⟨m, hm, hDm⟩
          · rcases hA_vert_class x (Or.inl hxA0) with hSt | ⟨i, hi⟩ | ⟨m', hm'⟩
            · exact (hpr.1 hSt).elim
            · exact (hpr.2.1 i hi).elim
            · have hm'_lt : m'.1 ≤ k := by
                by_contra hgt
                exact hCI_disj_C (show ringOf mk < ringOf m' from Fin.mk_lt_mk.mpr (by dsimp only [ringOf, mk]; omega)) x hCIk hm'
              by_cases he : m'.1 = k
              · exact hpr.2.2 mk (by have : m' = mk := Fin.ext he; exact this ▸ hm')
              · exact ((hno_old m' (by omega)).1 (hpr.2.2 m' hm')).elim
          · rcases hDm with hL | hR'
            · exact (hDetL_disj_DetL mk m (fun h => by have := congrArg Fin.val h; dsimp only [mk] at this; omega) x
                (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hL).elim
            · exact (hDetL_disj_DetR mk m x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hR').elim
        · intro hx1
          rcases hB1m x hx1 with ⟨hxA1, hno_old⟩ | ⟨m, hm, hDm⟩
          · rcases hA_vert_class x (Or.inr hxA1) with hSt | ⟨i, hi⟩ | ⟨m', hm'⟩
            · exact (hpr.1 hSt).elim
            · exact (hpr.2.1 i hi).elim
            · have hm'_lt : m'.1 ≤ k := by
                by_contra hgt
                exact hCI_disj_C (show ringOf mk < ringOf m' from Fin.mk_lt_mk.mpr (by dsimp only [ringOf, mk]; omega)) x hCIk hm'
              by_cases he : m'.1 = k
              · exact hpr.2.2 mk (by have : m' = mk := Fin.ext he; exact this ▸ hm')
              · exact ((hno_old m' (by omega)).1 (hpr.2.2 m' hm')).elim
          · rcases hDm with hL | hR'
            · exact (hDetL_disj_DetL mk m (fun h => by have := congrArg Fin.val h; dsimp only [mk] at this; omega) x
                (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hL).elim
            · exact (hDetL_disj_DetR mk m x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hR').elim
      have hB0_isoL : ∀ i (hi : i + 1 < B₀.length),
          (B₀[i]'(by omega) ∈ OpenArcL mk → B₀[i + 1]'hi ∉ OpenArcL mk → B₀[i + 1]'hi = uL mk ∨ B₀[i + 1]'hi = vL mk) ∧
          (B₀[i]'(by omega) ∉ OpenArcL mk → B₀[i + 1]'hi ∈ OpenArcL mk → B₀[i]'(by omega) = uL mk ∨ B₀[i]'(by omega) = vL mk) := by
        intro i hi
        constructor
        · intro hx hy
          rcases hB0st i hi with ⟨m, hm, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDet_old_not_Ck m hm _ (Or.inl hxD) (hOpenL_sub_C _ hx)).elim
          · exact (hDet_old_not_Ck m hm _ (Or.inr hxD) (hOpenL_sub_C _ hx)).elim
          · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA0p hA0e j hj
            rw [← h1, ← h2] at hjo
            exact hkeep_edge_OpenL mk e hke _ _ hjo hx hy
        · intro hx hy
          rcases hB0st i hi with ⟨m, hm, ⟨_, hyD⟩ | ⟨_, hyD⟩⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDet_old_not_Ck m hm _ (Or.inl hyD) (hOpenL_sub_C _ hy)).elim
          · exact (hDet_old_not_Ck m hm _ (Or.inr hyD) (hOpenL_sub_C _ hy)).elim
          · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA0p hA0e j hj
            rw [← h1, ← h2] at hjo
            exact hkeep_edge_OpenL mk e hke _ _ hjo.symm hy hx
      have hB1_isoL : ∀ i (hi : i + 1 < B₁.length),
          (B₁[i]'(by omega) ∈ OpenArcL mk → B₁[i + 1]'hi ∉ OpenArcL mk → B₁[i + 1]'hi = uL mk ∨ B₁[i + 1]'hi = vL mk) ∧
          (B₁[i]'(by omega) ∉ OpenArcL mk → B₁[i + 1]'hi ∈ OpenArcL mk → B₁[i]'(by omega) = uL mk ∨ B₁[i]'(by omega) = vL mk) := by
        intro i hi
        constructor
        · intro hx hy
          rcases hB1st i hi with ⟨m, hm, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDet_old_not_Ck m hm _ (Or.inl hxD) (hOpenL_sub_C _ hx)).elim
          · exact (hDet_old_not_Ck m hm _ (Or.inr hxD) (hOpenL_sub_C _ hx)).elim
          · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA1p hA1e j hj
            rw [← h1, ← h2] at hjo
            exact hkeep_edge_OpenL mk e hke _ _ hjo hx hy
        · intro hx hy
          rcases hB1st i hi with ⟨m, hm, ⟨_, hyD⟩ | ⟨_, hyD⟩⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDet_old_not_Ck m hm _ (Or.inl hyD) (hOpenL_sub_C _ hy)).elim
          · exact (hDet_old_not_Ck m hm _ (Or.inr hyD) (hOpenL_sub_C _ hy)).elim
          · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA1p hA1e j hj
            rw [← h1, ← h2] at hjo
            exact hkeep_edge_OpenL mk e hke _ _ hjo.symm hy hx
      obtain ⟨C₀, C₁, hC0p, hC1p, hCdisj, hC0h, hC0t, hC1h, hC1t, hC0m, hC1m, hC0st, hC1st⟩ :=
        reroute_one_bad_arc hB0p hB1p hBdisj (hDetL_sp mk).1
          (hDetL_sp mk).2.1 (hDetL_sp mk).2.2.1
          huvL huL_nb hvL_nb
          ⟨fun x hx => by rw [hB0h, path_head_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).1,
           fun x hx => by rw [hB0t, path_getLast_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.1⟩
          ⟨fun x hx => by rw [hB1h, path_head_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.1,
           fun x hx => by rw [hB1t, path_getLast_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.1⟩
          hB0_isoL hB1_isoL hDetL_in_B
      -- Stage 2 of step `k`: reroute `OpenArcR mk` via `DetR mk`!
      have huvR : uR mk ≠ vR mk := fun heq => by
        have := (hnd_mk.getElem_inj_iff).mp heq
        have := D.hc_strict (ringOf mk) (show (⟨colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colR0]; omega))
        omega
      have huR_nb : uR mk ∉ OpenArcR mk := by
        rintro ⟨t, _, heq, ht1, _⟩; have := (hnd_mk.getElem_inj_iff).mp heq; omega
      have hvR_nb : vR mk ∉ OpenArcR mk := by
        rintro ⟨t, _, heq, _, ht2⟩; have := (hnd_mk.getElem_inj_iff).mp heq; omega
      have hDetL_not_OpenR : ∀ x ∈ DetL mk, x ∉ OpenArcR mk := by
        intro x hxL hxR
        rcases hxR with ⟨t, ht, rfl, ht1, ht2⟩
        have hxC : ((D.ringCyc (ringOf mk)).verts.rotate (D.rot (ringOf mk)))[t]'ht ∈ (C (ringOf mk)).verts :=
          (D.hringCyc_verts _ _).mp (List.mem_rotate.mp (List.getElem_mem ht))
        rcases (hDetL_sp mk).2.2.2.2.1 _ hxL with hxPL | ⟨t', _, heqt, htr⟩
        · rcases List.mem_iff_getElem.mp hxPL with ⟨j, hj, heqj⟩
          rcases (D.hxy_mem_C (colL mk) (ringOf mk) j hj).mp (heqj ▸ hxC) with hX | hY
          · obtain ⟨t', _, ht2', _, heqt⟩ := (D.hc_mem_X (ringOf mk) (colL mk) _).mp ⟨j, hX.1, hX.2, hj, heqj⟩
            have := (hnd_mk.getElem_inj_iff).mp heqt
            have := D.hc_strict (ringOf mk) (show (⟨(colL mk).1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colR0]; omega))
            have := (D.hc_bounds (ringOf mk) ⟨colR0.1, by omega⟩).1; omega
          · obtain ⟨t', ht1', _, _, heqt⟩ := (D.hc_mem_Y (ringOf mk) (colL mk) _).mp ⟨j, hY.1, hY.2, hj, heqj⟩
            have := (hnd_mk.getElem_inj_iff).mp heqt
            have := D.hc_strict (ringOf mk) (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colL mk).1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL, colR0]; omega))
            have := (D.hc_bounds (ringOf mk) ⟨2 * w - 1 - colR0.1, by omega⟩).1; omega
        · have := (hnd_mk.getElem_inj_iff).mp heqt
          have h1 := D.hc_strict (ringOf mk) (show (⟨colL0.1, by omega⟩ : Fin (2 * w)) < ⟨colR0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR0]; omega))
          have h2 := D.hc_strict (ringOf mk) (show (⟨2 * w - 1 - colR0.1, by omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - colL0.1, by omega⟩ from Fin.mk_lt_mk.mpr (by dsimp only [colL0, colR0]; omega))
          have := (D.hc_bounds (ringOf mk) ⟨colL0.1, by omega⟩).1; have := (D.hc_bounds (ringOf mk) ⟨colR0.1, by omega⟩).1
          have := (D.hc_bounds (ringOf mk) ⟨2 * w - 1 - colR0.1, by omega⟩).1; have := (D.hc_bounds (ringOf mk) ⟨2 * w - 1 - colL0.1, by omega⟩).1
          dsimp only [ringOf, colL0, colR0] at *
          omega
      have hDetR_in_C : ∀ x ∈ pathInner (DetR mk), (x ∈ C₀ → x ∈ OpenArcR mk) ∧ (x ∈ C₁ → x ∈ OpenArcR mk) := by
        intro x hx
        have hpr := (hDetR_sp mk).2.2.2.2.2 x hx
        have hCIk := ((hDetR_sp mk).2.2.2.1 x (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).1
        have hforB : ∀ {B : List ℕ} (hBm : ∀ y ∈ B, (y ∈ A₀.verts ∨ y ∈ A₁.verts) ∧ (∀ m : Fin 15, m.1 < k → y ∉ OpenArcL m ∧ y ∉ OpenArcR m) ∨
            ∃ m : Fin 15, m.1 < k ∧ (y ∈ DetL m ∨ y ∈ DetR m)),
            x ∈ B → x ∈ OpenArcR mk := by
          intro B hBm hxB
          rcases hBm x hxB with ⟨hxA, hno_old⟩ | ⟨m, hm, hDm⟩
          · rcases hA_vert_class x hxA with hSt | ⟨i, hi⟩ | ⟨m', hm'⟩
            · exact (hpr.1 hSt).elim
            · exact (hpr.2.1 i hi).elim
            · have hm'_le : m'.1 ≤ k := by
                by_contra hgt
                exact hCI_disj_C (show ringOf mk < ringOf m' from Fin.mk_lt_mk.mpr (by dsimp only [ringOf, mk]; omega)) x hCIk hm'
              by_cases he : m'.1 = k
              · exact hpr.2.2 mk (by have : m' = mk := Fin.ext he; exact this ▸ hm')
              · exact ((hno_old m' (by omega)).2 (hpr.2.2 m' hm')).elim
          · rcases hDm with hL | hR'
            · exact (hDetL_disj_DetR m mk x hL (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).elim
            · exact (hDetR_disj_DetR mk m (fun h => by have := congrArg Fin.val h; dsimp only [mk] at this; omega) x
                (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)) hR').elim
        constructor
        · intro hx0
          rcases hC0m x hx0 with ⟨hxB0, _⟩ | hxDL
          · exact hforB (fun y hy => (hB0m y hy).elim (fun ⟨hA, hno⟩ => Or.inl ⟨Or.inl hA, hno⟩) Or.inr) hxB0
          · exact (hDetL_disj_DetR mk mk x hxDL (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).elim
        · intro hx1
          rcases hC1m x hx1 with ⟨hxB1, _⟩ | hxDL
          · exact hforB (fun y hy => (hB1m y hy).elim (fun ⟨hA, hno⟩ => Or.inl ⟨Or.inr hA, hno⟩) Or.inr) hxB1
          · exact (hDetL_disj_DetR mk mk x hxDL (List.mem_of_mem_tail (List.mem_of_mem_dropLast hx))).elim
      have hC0_isoR : ∀ i (hi : i + 1 < C₀.length),
          (C₀[i]'(by omega) ∈ OpenArcR mk → C₀[i + 1]'hi ∉ OpenArcR mk → C₀[i + 1]'hi = uR mk ∨ C₀[i + 1]'hi = vR mk) ∧
          (C₀[i]'(by omega) ∉ OpenArcR mk → C₀[i + 1]'hi ∈ OpenArcR mk → C₀[i]'(by omega) = uR mk ∨ C₀[i]'(by omega) = vR mk) := by
        intro i hi
        constructor
        · intro hx hy
          rcases hC0st i hi with ⟨hxDL, _⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDetL_not_OpenR _ hxDL hx).elim
          · rcases hB0st j hj with ⟨m, hm, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ | ⟨j', hj', h3, h4⟩
            · exact (hDet_old_not_Ck m hm _ (Or.inl (h1 ▸ hxD)) (hOpenR_sub_C _ hx)).elim
            · exact (hDet_old_not_Ck m hm _ (Or.inr (h1 ▸ hxD)) (hOpenR_sub_C _ hx)).elim
            · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA0p hA0e j' hj'
              rw [← h3, ← h4, ← h1, ← h2] at hjo
              exact hkeep_edge_OpenR mk e hke _ _ hjo hx hy
        · intro hx hy
          rcases hC0st i hi with ⟨_, hyDL⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDetL_not_OpenR _ hyDL hy).elim
          · rcases hB0st j hj with ⟨m, hm, ⟨_, hyD⟩ | ⟨_, hyD⟩⟩ | ⟨j', hj', h3, h4⟩
            · exact (hDet_old_not_Ck m hm _ (Or.inl (h2 ▸ hyD)) (hOpenR_sub_C _ hy)).elim
            · exact (hDet_old_not_Ck m hm _ (Or.inr (h2 ▸ hyD)) (hOpenR_sub_C _ hy)).elim
            · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA0p hA0e j' hj'
              rw [← h3, ← h4, ← h1, ← h2] at hjo
              exact hkeep_edge_OpenR mk e hke _ _ hjo.symm hy hx
      have hC1_isoR : ∀ i (hi : i + 1 < C₁.length),
          (C₁[i]'(by omega) ∈ OpenArcR mk → C₁[i + 1]'hi ∉ OpenArcR mk → C₁[i + 1]'hi = uR mk ∨ C₁[i + 1]'hi = vR mk) ∧
          (C₁[i]'(by omega) ∉ OpenArcR mk → C₁[i + 1]'hi ∈ OpenArcR mk → C₁[i]'(by omega) = uR mk ∨ C₁[i]'(by omega) = vR mk) := by
        intro i hi
        constructor
        · intro hx hy
          rcases hC1st i hi with ⟨hxDL, _⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDetL_not_OpenR _ hxDL hx).elim
          · rcases hB1st j hj with ⟨m, hm, ⟨hxD, _⟩ | ⟨hxD, _⟩⟩ | ⟨j', hj', h3, h4⟩
            · exact (hDet_old_not_Ck m hm _ (Or.inl (h1 ▸ hxD)) (hOpenR_sub_C _ hx)).elim
            · exact (hDet_old_not_Ck m hm _ (Or.inr (h1 ▸ hxD)) (hOpenR_sub_C _ hx)).elim
            · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA1p hA1e j' hj'
              rw [← h3, ← h4, ← h1, ← h2] at hjo
              exact hkeep_edge_OpenR mk e hke _ _ hjo hx hy
        · intro hx hy
          rcases hC1st i hi with ⟨_, hyDL⟩ | ⟨j, hj, h1, h2⟩
          · exact (hDetL_not_OpenR _ hyDL hy).elim
          · rcases hB1st j hj with ⟨m, hm, ⟨_, hyD⟩ | ⟨_, hyD⟩⟩ | ⟨j', hj', h3, h4⟩
            · exact (hDet_old_not_Ck m hm _ (Or.inl (h2 ▸ hyD)) (hOpenR_sub_C _ hy)).elim
            · exact (hDet_old_not_Ck m hm _ (Or.inr (h2 ▸ hyD)) (hOpenR_sub_C _ hy)).elim
            · obtain ⟨e, hke, hjo⟩ := hA_step_keep hA1p hA1e j' hj'
              rw [← h3, ← h4, ← h1, ← h2] at hjo
              exact hkeep_edge_OpenR mk e hke _ _ hjo.symm hy hx
      obtain ⟨D₀, D₁, hD0p, hD1p, hDdisj, hD0h, hD0t, hD1h, hD1t, hD0m, hD1m, hD0st, hD1st⟩ :=
        reroute_one_bad_arc hC0p hC1p hCdisj (hDetR_sp mk).1
          (hDetR_sp mk).2.1 (hDetR_sp mk).2.2.1
          huvR huR_nb hvR_nb
          ⟨fun x hx => by rw [hC0h, hB0h, path_head_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.1,
           fun x hx => by rw [hC0t, hB0t, path_getLast_eq_nf hA0p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.2.1⟩
          ⟨fun x hx => by rw [hC1h, hB1h, path_head_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.2.2.1,
           fun x hx => by rw [hC1t, hB1t, path_getLast_eq_nf hA1p.1] at hx; exact Option.some.inj hx ▸ (hends_not_open mk).2.2.2.2.2.2.2⟩
          hC0_isoR hC1_isoR hDetR_in_C
      refine ⟨D₀, D₁, hD0p, hD1p, hDdisj, hD0h.trans (hC0h.trans hB0h), hD0t.trans (hC0t.trans hB0t),
        hD1h.trans (hC1h.trans hB1h), hD1t.trans (hC1t.trans hB1t), ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases hD0m x hx with ⟨hxC, hx_noR⟩ | hxDR
        · rcases hC0m x hxC with ⟨hxB, hx_noL⟩ | hxDL
          · rcases hB0m x hxB with ⟨hxA, hno_old⟩ | ⟨m, hm, hDm⟩
            · left; refine ⟨hxA, fun m hm => ?_⟩
              by_cases he : m.1 = k
              · have : m = mk := Fin.ext he; exact this ▸ ⟨hx_noL, hx_noR⟩
              · exact hno_old m (by omega)
            · right; exact ⟨m, by omega, hDm⟩
          · right; exact ⟨mk, by dsimp only [mk]; omega, Or.inl hxDL⟩
        · right; exact ⟨mk, by dsimp only [mk]; omega, Or.inr hxDR⟩
      · intro x hx
        rcases hD1m x hx with ⟨hxC, hx_noR⟩ | hxDR
        · rcases hC1m x hxC with ⟨hxB, hx_noL⟩ | hxDL
          · rcases hB1m x hxB with ⟨hxA, hno_old⟩ | ⟨m, hm, hDm⟩
            · left; refine ⟨hxA, fun m hm => ?_⟩
              by_cases he : m.1 = k
              · have : m = mk := Fin.ext he; exact this ▸ ⟨hx_noL, hx_noR⟩
              · exact hno_old m (by omega)
            · right; exact ⟨m, by omega, hDm⟩
          · right; exact ⟨mk, by dsimp only [mk]; omega, Or.inl hxDL⟩
        · right; exact ⟨mk, by dsimp only [mk]; omega, Or.inr hxDR⟩
      · intro i hi
        rcases hD0st i hi with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩
        · left; exact ⟨mk, by dsimp only [mk]; omega, Or.inr ⟨h1, h2⟩⟩
        · rcases hC0st j hj with ⟨h3, h4⟩ | ⟨j', hj', h3, h4⟩
          · left; exact ⟨mk, by dsimp only [mk]; omega, Or.inl ⟨h1.symm ▸ h3, h2.symm ▸ h4⟩⟩
          · rcases hB0st j' hj' with ⟨m, hm, hDm⟩ | ⟨j'', hj'', h5, h6⟩
            · left; exact ⟨m, by omega, hDm.elim
                (fun ⟨a, b⟩ => Or.inl ⟨h1.symm ▸ (h3.symm ▸ a), h2.symm ▸ (h4.symm ▸ b)⟩)
                (fun ⟨a, b⟩ => Or.inr ⟨h1.symm ▸ (h3.symm ▸ a), h2.symm ▸ (h4.symm ▸ b)⟩)⟩
            · right; exact ⟨j'', hj'', h1.trans (h3.trans h5), h2.trans (h4.trans h6)⟩
      · intro i hi
        rcases hD1st i hi with ⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩
        · left; exact ⟨mk, by dsimp only [mk]; omega, Or.inr ⟨h1, h2⟩⟩
        · rcases hC1st j hj with ⟨h3, h4⟩ | ⟨j', hj', h3, h4⟩
          · left; exact ⟨mk, by dsimp only [mk]; omega, Or.inl ⟨h1.symm ▸ h3, h2.symm ▸ h4⟩⟩
          · rcases hB1st j' hj' with ⟨m, hm, hDm⟩ | ⟨j'', hj'', h5, h6⟩
            · left; exact ⟨m, by omega, hDm.elim
                (fun ⟨a, b⟩ => Or.inl ⟨h1.symm ▸ (h3.symm ▸ a), h2.symm ▸ (h4.symm ▸ b)⟩)
                (fun ⟨a, b⟩ => Or.inr ⟨h1.symm ▸ (h3.symm ▸ a), h2.symm ▸ (h4.symm ▸ b)⟩)⟩
            · right; exact ⟨j'', hj'', h1.trans (h3.trans h5), h2.trans (h4.trans h6)⟩
  obtain ⟨X1, X2, hX1p, hX2p, hXdisj, hX1h, hX1t, hX2h, hX2t, hX1m, hX2m, _, _⟩ := hind 15 le_rfl
  -- Verify `< S.graph.n`, `∈ CI15.verts`, and the final vertex-location invariant!
  have hDet_CI15 : ∀ (m : Fin 15) (v : ℕ), (v ∈ DetL m ∨ v ∈ DetR m) → v ∈ CI15.verts ∧ v < S.graph.n := by
    intro m v hv
    rcases hv with hL | hR'
    · have h := (hDetL_sp m).2.2.2.1 v hL
      exact ⟨hCI_sub_CI15 (ringOf m) (by dsimp only [ringOf]; have := m.2; omega) h.1, h.2⟩
    · have h := (hDetR_sp m).2.2.2.1 v hR'
      exact ⟨hCI_sub_CI15 (ringOf m) (by dsimp only [ringOf]; have := m.2; omega) h.1, h.2⟩
  have hloc : ∀ v, (v ∈ X1 ∨ v ∈ X2) →
      v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
      (∃ col : Fin w, sk + 2 ≤ col.1 ∧ col.1 ≤ sk + w' + 36 ∧ v ∈ (D.pO col).verts) ∨
      (∃ (m : Fin 15),
        let r : Fin s := ⟨m.1 + 1, by omega⟩
        ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
          ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
          ((D.cLo r ⟨sk + 2, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + w' + 36, by omega⟩) ∨
           (D.cLo r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨2 * w - 1 - (sk + 2), by omega⟩))) := by
    intro v hv
    have hcase : ((v ∈ A₀.verts ∨ v ∈ A₁.verts) ∧ ∀ m : Fin 15, v ∉ OpenArcL m ∧ v ∉ OpenArcR m) ∨
        ∃ m : Fin 15, v ∈ DetL m ∨ v ∈ DetR m := by
      rcases hv with h1 | h2
      · rcases hX1m v h1 with ⟨hA, hno⟩ | ⟨m, _, hD⟩
        · exact Or.inl ⟨Or.inl hA, fun m => hno m m.2⟩
        · exact Or.inr ⟨m, hD⟩
      · rcases hX2m v h2 with ⟨hA, hno⟩ | ⟨m, _, hD⟩
        · exact Or.inl ⟨Or.inr hA, fun m => hno m m.2⟩
        · exact Or.inr ⟨m, hD⟩
    have hc_mono : ∀ (r : Fin s) (a b : Fin (2 * w)), a.1 ≤ b.1 →
        D.cLo r a ≤ D.cLo r b ∧ D.cHi r a ≤ D.cHi r b := by
      intro r a b hab
      by_cases he : a.1 = b.1
      · have : a = b := Fin.ext he; subst this; exact ⟨le_rfl, le_rfl⟩
      · have := D.hc_strict r (show a < b from Fin.mk_lt_mk.mpr (by omega))
        have := (D.hc_bounds r a).1; have := (D.hc_bounds r b).1; omega
    rcases hcase with ⟨hA, hno⟩ | ⟨m, hDL | hDR⟩
    · rcases hA_vert_class v hA with hSt | ⟨i, hi⟩ | ⟨m, hm⟩
      · exact Or.inl hSt
      · right; left; have hb := hradCol_bounds i
        exact ⟨radCol i, by dsimp only [colL0] at hb; omega, by dsimp only [colR0] at hb; omega, hi⟩
      · right; right; refine ⟨m, ?_⟩
        let r : Fin s := ringOf m
        have hv_rot : v ∈ (D.ringCyc r).verts.rotate (D.rot r) :=
          List.mem_rotate.mpr ((D.hringCyc_verts r v).mpr hm)
        rcases List.mem_iff_getElem.mp hv_rot with ⟨t, ht, rfl⟩
        have hnoL := (hno m).1; have hnoR := (hno m).2
        have ht_ge_L0 : D.cLo r ⟨colL0.1, by omega⟩ ≤ t := by
          by_contra hlt; dsimp only [r] at hlt; exact hnoL ⟨t, ht, rfl, Or.inl (by omega)⟩
        have ht_le_L0 : t ≤ D.cHi r ⟨2 * w - 1 - colL0.1, by omega⟩ := by
          by_contra hgt; dsimp only [r] at hgt; exact hnoL ⟨t, ht, rfl, Or.inr (by omega)⟩
        have ht_notR : t ≤ D.cHi r ⟨colR0.1, by omega⟩ ∨ D.cLo r ⟨2 * w - 1 - colR0.1, by omega⟩ ≤ t := by
          by_contra hmid; push Not at hmid; exact hnoR ⟨t, ht, rfl, hmid.1, hmid.2⟩
        have h1 := (hc_mono r ⟨sk + 2, by omega⟩ ⟨colL0.1, by omega⟩ (by dsimp only [colL0]; omega)).1
        have h2 := (hc_mono r ⟨colR0.1, by omega⟩ ⟨sk + w' + 36, by omega⟩ (by dsimp only [colR0]; omega)).2
        have h3 := (hc_mono r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ⟨2 * w - 1 - colR0.1, by omega⟩ (by dsimp only [colR0]; omega)).1
        have h4 := (hc_mono r ⟨2 * w - 1 - colL0.1, by omega⟩ ⟨2 * w - 1 - (sk + 2), by omega⟩ (by dsimp only [colL0]; omega)).2
        dsimp only [r, ringOf] at h1 h2 h3 h4 ht_ge_L0 ht_le_L0 ht_notR ⊢
        refine ⟨t, ht, rfl, ?_⟩
        rcases ht_notR with h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    · rcases (hDetL_sp m).2.2.2.2.1 v hDL with hvP | ⟨t, ht, rfl, hr⟩
      · right; left; exact ⟨colL m, by dsimp only [colL]; have := m.2; omega, by dsimp only [colL]; omega, hvP⟩
      · right; right; refine ⟨m, t, ht, rfl, ?_⟩
        let r : Fin s := ringOf m
        have h1 := (hc_mono r ⟨sk + 2, by omega⟩ ⟨(colL m).1, by omega⟩ (by dsimp only [colL]; have := m.2; omega)).1
        have h2 := (hc_mono r ⟨colL0.1, by omega⟩ ⟨sk + w' + 36, by omega⟩ (by dsimp only [colL0]; omega)).2
        have h2' := (D.hc_bounds r ⟨colL0.1, by omega⟩).1
        have h3 := (hc_mono r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ⟨2 * w - 1 - colL0.1, by omega⟩ (by dsimp only [colL0]; omega)).1
        have h3' := (D.hc_bounds r ⟨2 * w - 1 - colL0.1, by omega⟩).1
        have h4 := (hc_mono r ⟨2 * w - 1 - (colL m).1, by omega⟩ ⟨2 * w - 1 - (sk + 2), by omega⟩ (by dsimp only [colL]; have := m.2; omega)).2
        dsimp only [r, ringOf, colL, colL0] at h1 h2 h2' h3 h3' h4 hr ⊢
        rcases hr with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
    · rcases (hDetR_sp m).2.2.2.2.1 v hDR with hvP | ⟨t, ht, rfl, hr⟩
      · right; left; exact ⟨colR m, by dsimp only [colR]; omega, by dsimp only [colR]; have := m.2; omega, hvP⟩
      · right; right; refine ⟨m, t, ht, rfl, ?_⟩
        let r : Fin s := ringOf m
        have h1 := (hc_mono r ⟨sk + 2, by omega⟩ ⟨colR0.1, by omega⟩ (by dsimp only [colR0]; omega)).1
        have h1' := (D.hc_bounds r ⟨colR0.1, by omega⟩).1
        have h2 := (hc_mono r ⟨(colR m).1, by omega⟩ ⟨sk + w' + 36, by omega⟩ (by dsimp only [colR]; have := m.2; omega)).2
        have h3 := (hc_mono r ⟨2 * w - 1 - (sk + w' + 36), by omega⟩ ⟨2 * w - 1 - (colR m).1, by omega⟩ (by dsimp only [colR]; have := m.2; omega)).1
        have h4 := (hc_mono r ⟨2 * w - 1 - colR0.1, by omega⟩ ⟨2 * w - 1 - (sk + 2), by omega⟩ (by dsimp only [colR0]; omega)).2
        have h4' := (D.hc_bounds r ⟨2 * w - 1 - colR0.1, by omega⟩).1
        dsimp only [r, ringOf, colR, colR0] at h1 h1' h2 h3 h4 h4' hr ⊢
        rcases hr with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
  refine ⟨X1, X2, hX1p,
    fun v hv => (hX1m v hv).elim (fun ⟨hA, _⟩ => hA0p.2.2.2.1 v hA) (fun ⟨m, _, hD⟩ => (hDet_CI15 m v hD).2),
    fun v hv => (hX1m v hv).elim (fun ⟨hA, _⟩ => hA0CI v hA) (fun ⟨m, _, hD⟩ => (hDet_CI15 m v hD).1),
    hX2p,
    fun v hv => (hX2m v hv).elim (fun ⟨hA, _⟩ => hA1p.2.2.2.1 v hA) (fun ⟨m, _, hD⟩ => (hDet_CI15 m v hD).2),
    fun v hv => (hX2m v hv).elim (fun ⟨hA, _⟩ => hA1CI v hA) (fun ⟨m, _, hD⟩ => (hDet_CI15 m v hD).1),
    hXdisj,
    hX1h.trans ((path_head_eq_nf hA0p.1).trans (congrArg some hA0f)),
    hX1t.trans ((path_getLast_eq_nf hA0p.1).trans (congrArg some hA0l)),
    hX2h.trans ((path_head_eq_nf hA1p.1).trans (congrArg some hA1f)),
    hX2t.trans ((path_getLast_eq_nf hA1p.1).trans (congrArg some hA1l)),
    hloc⟩

end

end Wall

end MinorDecomp
