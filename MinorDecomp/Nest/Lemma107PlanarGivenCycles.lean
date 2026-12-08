module

public import MinorDecomp.Nest.PlanarLayersMixed
public import MinorDecomp.Nest.BandAlgoLetterHandleArcs
public import MinorDecomp.Nest.BandAlgoLayersTraceMath
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Deterministic Level-Cycle Realization for Mixed-Band Planar Cycles (`Lemma107PlanarGivenCycles`)

Strengthens `buildPlanarFaceCycles_mixed` (`Nest/PlanarLayersMixed.lean`) by exposing that the
constructed level cycles `cyc.D1 i` and `cyc.D2 i` (`i < 3n + 2`) are literally equal to the
deterministic cycles spliced from `lastIdxInMask`, `lcCycleArcAvoiding`, `lcMidPath`, and
`spliceCycleDet` in Stage 4 (`planarCyclesDet`).
-/

namespace MinorDecomp

public section

theorem buildPlanarFaceCycles_mixed_det {S : Society} {R : Rendition} (T : TracedMap S R)
    (hS : S.IsValid) (hR : R.IsRendition S) (hCyl : R.IsCylindrical)
    (arcChoice : Fin R.cells.length → Bool)
    {s n : ℕ} (hn : 10 ≤ n) (hs : 0 < s) {C : Fin s → Cycle} (hN : T.IsNest hR C)
    {g : Fin s} (hg_room : g.1 + 3 * n + 3 < s)
    (rc : RingCropData T hR arcChoice hN g)
    (radX radY : Fin (8 * n) → Path)
    (hRadX_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radX k))
    (hRadY_orth : ∀ k : Fin (8 * n), T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radY k))
    (bx by_ : Fin (8 * n) → ℕ)
    (hbx : ∀ k, bx k + 1 < (radX k).verts.length)
    (hby : ∀ k, by_ k + 1 < (radY k).verts.length)
    (hbx_Cg : ∀ k, (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)) ∈ (C g).verts)
    (hby_Cg : ∀ k, (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)) ∈ (C g).verts)
    (E_rect inX' inY' : Set ℕ)
    (hbx_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radX k).subpath 0 (bx k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hby_E : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ ((radY k).subpath 0 (by_ k)).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect)
    (hbx_Ω_inX : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ rc.Ω_g → v ∈ inX')
    (hby_Ω_inY : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ rc.Ω_g → v ∈ inY')
    (railSub : Fin (8 * n) → Path)
    (hrailSub_path : ∀ k, (railSub k).IsPathIn rc.S_g.graph {v | v < rc.S_g.graph.n} {e | e < rc.S_g.graph.m})
    (hrailSub_proper : ∀ k, ∀ v ∈ (railSub k).inner, v ∉ rc.S_g.sites)
    (hrailSub_first : ∀ k, rc.emb.vEmb (railSub k).first = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hrailSub_last : ∀ k, rc.emb.vEmb (railSub k).last = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hrailSub_Erect : ∀ k : Fin (8 * n), 2 ≤ k.1 → k.1 ≤ 8 * n - 3 →
      ∀ e ∈ (rc.emb.pushPath (railSub k)).edges, e ∈ E_rect)
    (hbx_disj_self : ∀ k, ∀ v ∈ ((radX k).subpath 0 (bx k)).verts, v ∈ (rc.emb.pushPath (railSub k)).verts →
      v = (radX k).verts[bx k]'(Nat.lt_of_succ_lt (hbx k)))
    (hby_disj_self : ∀ k, ∀ v ∈ ((radY k).subpath 0 (by_ k)).verts, v ∈ (rc.emb.pushPath (railSub k)).verts →
      v = (radY k).verts[by_ k]'(Nat.lt_of_succ_lt (hby k)))
    (hfull_disj : ∀ k₁ k₂ : Fin (8 * n), k₁ ≠ k₂ →
      let f₁ := (((radX k₁).subpath 0 (bx k₁)).append (rc.emb.pushPath (railSub k₁))).append ((radY k₁).subpath 0 (by_ k₁)).reverse
      let f₂ := (((radX k₂).subpath 0 (bx k₂)).append (rc.emb.pushPath (railSub k₂))).append ((radY k₂).subpath 0 (by_ k₂)).reverse
      Disjoint {v | v ∈ f₁.verts} {v | v ∈ f₂.verts})
    {g1 g2 : ℕ} (radG1 : Fin g1 → Path) (radG2 : Fin g2 → Path)
    (hG1_orth : ∀ j : Fin g1, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG1 j))
    (hG2_orth : ∀ j : Fin g2, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (radG2 j))
    (hAll_disj :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      ∀ a b : Fin all.length, a ≠ b → Disjoint {v | v ∈ all[a].verts} {v | v ∈ all[b].verts})
    (hAll_cyc :
      let all : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
      CyclicSublist (all.map Path.first) S.sites) :
    ∃ cyc : PlanarMixedCyclesOut T hR arcChoice hn hs hN hg_room rc radX radY bx by_ hbx hby
      railSub E_rect inX' inY' radG1 radG2,
      ∀ i : Fin (3 * n + 2),
        let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by wr_omega⟩
        let kL : Fin (8 * n) := ⟨2 + i.1, by wr_omega⟩
        let Ci := C ⟨g.1 + 1 + i.1, by have := i.2; wr_omega⟩
        let ciMask := markListMask S.graph.n Ci.verts
        let axR := lastIdxInMask ciMask (radX kR).verts
        let ayR := lastIdxInMask ciMask (radY kR).verts
        let axL := lastIdxInMask ciMask (radX kL).verts
        let ayL := lastIdxInMask ciMask (radY kL).verts
        let uXR := (radX kR).verts.getD axR 0; let uYR := (radY kR).verts.getD ayR 0
        let uXL := (radX kL).verts.getD axL 0; let uYL := (radY kL).verts.getD ayL 0
        cyc.D1 i = spliceCycleDet
          [lcCycleArcAvoiding Ci uXR uYR [uXL, uYL],
            (lcMidPath (radX kR) axR (bx kR) (rc.emb.pushPath (railSub kR)) (radY kR) ayR (by_ kR)).reverse] ∧
        cyc.D2 i = spliceCycleDet
          [lcCycleArcAvoiding Ci uYL uXL [uXR, uYR],
            lcMidPath (radX kL) axL (bx kL) (rc.emb.pushPath (railSub kL)) (radY kL) ayL (by_ kL)] ∧
        (∀ w : Fin g1 → ℕ,
          (∀ j, w j ∈ ((radG1 j).subpath 0 (cyc.fg1 j)).verts ∧ w j ∈ (cyc.D1 i).verts) →
          (List.ofFn w).Sublist (cyc.D1 i).verts) ∧
        (∀ w : Fin g2 → ℕ,
          (∀ j, w j ∈ ((radG2 j).subpath 0 (cyc.fg2 j)).verts ∧ w j ∈ (cyc.D2 i).verts) →
          (List.ofFn w).Sublist (cyc.D2 i).verts) := by
  obtain ⟨d⟩ := buildPlanarFaceCycles_mixed_detData T hS hR hCyl arcChoice hn hs hN hg_room rc
    radX radY hRadX_orth hRadY_orth bx by_ hbx hby hbx_Cg hby_Cg E_rect inX' inY'
    hbx_E hby_E hbx_Ω_inX hby_Ω_inY railSub hrailSub_path hrailSub_proper
    hrailSub_first hrailSub_last hrailSub_Erect hbx_disj_self hby_disj_self hfull_disj
    radG1 radG2 hG1_orth hG2_orth hAll_disj hAll_cyc
  have ha1_det : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)),
      lastIdxInMask (markListMask S.graph.n (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts)
        (radX k).verts = d.a1 i k := by
    intro i k
    have ha := d.ha1_lt i k; have hbxk := hbx k
    refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
      ((hRadX_orth k).2 ⟨g.1 + 1 + i.1, by have := i.2; omega⟩)
      (hRadX_orth k).1.1.2.2.1 (by omega) (d.ha1_C i k) fun he hC => ?_
    refine d.hPmid_e i k ((radX k).edges[d.a1 i k]'he) ?_ hC
    simp only [Path.append, Path.subpath, List.append_assoc, List.mem_append,
      List.mem_map, List.mem_range]
    exact Or.inl ⟨0, by omega, by rw [Nat.add_zero, List.getD_eq_getElem _ _ he]⟩
  have hb1_det : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)),
      lastIdxInMask (markListMask S.graph.n (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩).verts)
        (radY k).verts = d.b1 i k := by
    intro i k
    have hb := d.hb1_lt i k; have hbyk := hby k
    refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
      ((hRadY_orth k).2 ⟨g.1 + 1 + i.1, by have := i.2; omega⟩)
      (hRadY_orth k).1.1.2.2.1 (by omega) (d.hb1_C i k) fun he hC => ?_
    refine d.hPmid_e i k ((radY k).edges[d.b1 i k]'he) ?_ hC
    simp only [Path.append, Path.subpath, Path.reverse, List.append_assoc, List.mem_append,
      List.mem_map, List.mem_range, List.mem_reverse]
    exact Or.inr (Or.inr ⟨0, by omega, by rw [Nat.add_zero, List.getD_eq_getElem _ _ he]⟩)
  refine ⟨d.out, fun i => ?_⟩
  dsimp only
  let kR : Fin (8 * n) := ⟨8 * n - 3 - i.1, by omega⟩
  let kL : Fin (8 * n) := ⟨2 + i.1, by omega⟩
  rw [ha1_det i kR, hb1_det i kR, ha1_det i kL, hb1_det i kL]
  have huXR : (radX kR).verts.getD (d.a1 i kR) 0 =
      (radX kR).verts[d.a1 i kR]'(Nat.lt_trans (d.ha1_lt i kR) (Nat.lt_of_succ_lt (hbx kR))) :=
    List.getD_eq_getElem _ _ _
  have huYR : (radY kR).verts.getD (d.b1 i kR) 0 =
      (radY kR).verts[d.b1 i kR]'(Nat.lt_trans (d.hb1_lt i kR) (Nat.lt_of_succ_lt (hby kR))) :=
    List.getD_eq_getElem _ _ _
  have huXL : (radX kL).verts.getD (d.a1 i kL) 0 =
      (radX kL).verts[d.a1 i kL]'(Nat.lt_trans (d.ha1_lt i kL) (Nat.lt_of_succ_lt (hbx kL))) :=
    List.getD_eq_getElem _ _ _
  have huYL : (radY kL).verts.getD (d.b1 i kL) 0 =
      (radY kL).verts[d.b1 i kL]'(Nat.lt_trans (d.hb1_lt i kL) (Nat.lt_of_succ_lt (hby kL))) :=
    List.getD_eq_getElem _ _ _
  rw [huXR, huYR, huXL, huYL]
  have harc1_eq : lcCycleArcAvoiding (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩)
      ((radX kR).verts[d.a1 i kR]'(Nat.lt_trans (d.ha1_lt i kR) (Nat.lt_of_succ_lt (hbx kR))))
      ((radY kR).verts[d.b1 i kR]'(Nat.lt_trans (d.hb1_lt i kR) (Nat.lt_of_succ_lt (hby kR))))
      [(radX kL).verts[d.a1 i kL]'(Nat.lt_trans (d.ha1_lt i kL) (Nat.lt_of_succ_lt (hbx kL))),
       (radY kL).verts[d.b1 i kL]'(Nat.lt_trans (d.hb1_lt i kL) (Nat.lt_of_succ_lt (hby kL)))] =
      d.arc1 i := by
    rw [← d.harc1_first i, ← d.harc1_last i]
    refine lcCycleArcAvoiding_eq (hN.grounded _).1 (d.harc1_path i) (d.harc1_inC i) (d.harc1_eC i) ?_
      (w := (radX kL).verts[d.a1 i kL]'(Nat.lt_trans (d.ha1_lt i kL) (Nat.lt_of_succ_lt (hbx kL))))
      (by simp) (d.ha1_C i kL)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact fun hmem => Set.disjoint_left.mp (d.harc1_miss_kL i).1 hmem (List.getElem_mem _)
    · exact fun hmem => Set.disjoint_left.mp (d.harc1_miss_kL i).2 hmem (List.getElem_mem _)
  have harc2_eq : lcCycleArcAvoiding (C ⟨g.1 + 1 + i.1, by have := i.2; omega⟩)
      ((radY kL).verts[d.b1 i kL]'(Nat.lt_trans (d.hb1_lt i kL) (Nat.lt_of_succ_lt (hby kL))))
      ((radX kL).verts[d.a1 i kL]'(Nat.lt_trans (d.ha1_lt i kL) (Nat.lt_of_succ_lt (hbx kL))))
      [(radX kR).verts[d.a1 i kR]'(Nat.lt_trans (d.ha1_lt i kR) (Nat.lt_of_succ_lt (hbx kR))),
       (radY kR).verts[d.b1 i kR]'(Nat.lt_trans (d.hb1_lt i kR) (Nat.lt_of_succ_lt (hby kR)))] =
      d.arc2 i := by
    rw [← d.harc2_first i, ← d.harc2_last i]
    refine lcCycleArcAvoiding_eq (hN.grounded _).1 (d.harc2_path i) (d.harc2_inC i) (d.harc2_eC i) ?_
      (w := (radX kR).verts[d.a1 i kR]'(Nat.lt_trans (d.ha1_lt i kR) (Nat.lt_of_succ_lt (hbx kR))))
      (by simp) (d.ha1_C i kR)
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact fun hmem => Set.disjoint_left.mp (d.harc2_miss_kR i).1 hmem (List.getElem_mem _)
    · exact fun hmem => Set.disjoint_left.mp (d.harc2_miss_kR i).2 hmem (List.getElem_mem _)
  rw [harc1_eq, harc2_eq]
  exact ⟨d.hD1_eq i, d.hD2_eq i, d.hgap_D1 i, d.hgap_D2 i⟩

end

end MinorDecomp
