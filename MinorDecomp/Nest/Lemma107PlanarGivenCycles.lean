module

public import MinorDecomp.Nest.PlanarLayersMixed
public import MinorDecomp.Nest.BandAlgoLetterHandleArcs
public import MinorDecomp.Nest.BandAlgoLayersTraceMath
import all MinorDecomp.Nest.PlanarLayersMixed
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Deterministic Level-Cycle Realization for Mixed-Band Planar Cycles (`Lemma107PlanarGivenCycles`)

Strengthens `buildPlanarFaceCycles_mixed` (`Nest/PlanarLayersMixed.lean`) by exposing that the
constructed level cycles `cyc.D1 i` and `cyc.D2 i` (`i < 3n + 2`) are literally equal to the
deterministic cycles spliced from `lastIdxInMask`, `lcCycleArcAvoiding`, `lcMidPath`, and
`spliceCycleDet` in Stage 4 (`planarCyclesDet`).
-/

namespace MinorDecomp

public section

private lemma first_sublist_glueTwo {P Q : Path}
    (hP : 2 ≤ P.verts.length) (hQ : 2 ≤ Q.verts.length) (hPQ : P.last = Q.first) :
    P.verts.Sublist (gluePathsToCycle [P, Q]).verts := by
  have hPv : P.verts = P.verts.dropLast ++ [P.last] := by
    have hne : P.verts ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
    have hlast : P.last = P.verts.getLast hne := by
      rw [Path.last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
    rw [hlast]
    exact (List.dropLast_append_getLast hne).symm
  have hQv : ∃ xs, Q.verts.dropLast = Q.first :: xs := by
    match hq : Q.verts with
    | [] => simp [hq] at hQ
    | [_] => simp [hq] at hQ
    | a :: b :: rest =>
      refine ⟨(b :: rest).dropLast, ?_⟩
      simp [Path.first, hq, List.dropLast_cons_of_ne_nil]
  obtain ⟨xs, hxs⟩ := hQv
  have hglue : (gluePathsToCycle [P, Q]).verts = P.verts.dropLast ++ Q.verts.dropLast := by
    simp [gluePathsToCycle]
  rw [hglue, hxs, ← hPQ]
  have hcat : P.verts.dropLast ++ (P.last :: xs) = P.verts ++ xs := by
    calc P.verts.dropLast ++ (P.last :: xs)
        = (P.verts.dropLast ++ [P.last]) ++ xs := by rw [List.append_assoc, List.singleton_append]
      _ = P.verts ++ xs := by rw [← hPv]
  rw [hcat]
  exact List.sublist_append_left P.verts xs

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
  classical
  let fullRail (k : Fin (8 * n)) : Path :=
    (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).append ((radY k).subpath 0 (by_ k)).reverse
  let K := 8 * n + g1 + 8 * n + g2
  have hK_pos : 0 < K := by wr_omega
  let idxX (k : Fin (8 * n)) : Fin K := ⟨k.1, by wr_omega⟩
  let idxG1 (j : Fin g1) : Fin K := ⟨8 * n + j.1, by wr_omega⟩
  let idxY (k : Fin (8 * n)) : Fin K := ⟨8 * n + g1 + (8 * n - 1 - k.1), by wr_omega⟩
  let idxG2 (j : Fin g2) : Fin K := ⟨8 * n + g1 + 8 * n + j.1, by wr_omega⟩
  let allList : List Path := List.ofFn radX ++ List.ofFn radG1 ++ (List.ofFn radY).reverse ++ List.ofFn radG2
  have hall_len : allList.length = K := by simp [allList, K]; wr_omega
  let R_all : Fin K → Path := fun t => allList[t.1]'(hall_len.symm ▸ t.2)
  have hR_X : ∀ k : Fin (8 * n), R_all (idxX k) = radX k := fun k => by
    simp only [R_all, allList, idxX]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; wr_omega),
        List.getElem_append_left (by simp only [List.length_ofFn]; exact k.2), List.getElem_ofFn]
  have hR_G1 : ∀ j : Fin g1, R_all (idxG1 j) = radG1 j := fun j => by
    simp only [R_all, allList, idxG1]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega),
        List.getElem_append_left (by simp only [List.length_append, List.length_ofFn]; wr_omega),
        List.getElem_append_right (by simp only [List.length_ofFn]; wr_omega), List.getElem_ofFn]; simp
  have hR_Y : ∀ k : Fin (8 * n), R_all (idxY k) = radY k := fun k => by
    simp only [R_all, allList, idxY]
    rw [List.getElem_append_left (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega),
        List.getElem_append_right (by simp only [List.length_append, List.length_ofFn]; wr_omega),
        List.getElem_reverse, List.getElem_ofFn]
    congr 1; exact Fin.ext (by simp only [List.length_append, List.length_ofFn]; wr_omega)
  have hR_G2 : ∀ j : Fin g2, R_all (idxG2 j) = radG2 j := fun j => by
    simp only [R_all, allList, idxG2]
    rw [List.getElem_append_right (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega),
        List.getElem_ofFn]
    congr 1; exact Fin.ext (by simp only [List.length_append, List.length_ofFn, List.length_reverse]; wr_omega)
  have hR_orth : ∀ t : Fin K, T.IsOrthogonal arcChoice hs
      (fun m => T.fullTrace hR (hN.grounded m) (hN.avoids_center m)) C (R_all t) := by
    intro t
    by_cases h1 : t.1 < 8 * n
    · exact (show t = idxX ⟨t.1, h1⟩ from Fin.ext rfl) ▸ hR_X _ ▸ hRadX_orth _
    · by_cases h2 : t.1 < 8 * n + g1
      · exact (show t = idxG1 ⟨t.1 - 8 * n, by wr_omega⟩ from Fin.ext (by dsimp only [idxG1]; wr_omega)) ▸ hR_G1 _ ▸ hG1_orth _
      · by_cases h3 : t.1 < 8 * n + g1 + 8 * n
        · exact (show t = idxY ⟨8 * n - 1 - (t.1 - (8 * n + g1)), by wr_omega⟩ from Fin.ext (by dsimp only [idxY]; wr_omega)) ▸ hR_Y _ ▸ hRadY_orth _
        · exact (show t = idxG2 ⟨t.1 - (8 * n + g1 + 8 * n), by wr_omega⟩ from Fin.ext (by dsimp only [idxG2]; wr_omega)) ▸ hR_G2 _ ▸ hG2_orth _
  have hR_disj : ∀ a b : Fin K, a ≠ b → Disjoint {v | v ∈ (R_all a).verts} {v | v ∈ (R_all b).verts} := fun a b hab =>
    hAll_disj ⟨a.1, hall_len.symm ▸ a.2⟩ ⟨b.1, hall_len.symm ▸ b.2⟩ (fun h => hab (Fin.ext (Fin.mk.inj h)))
  have hR_cyc : CyclicSublist (List.ofFn fun t : Fin K => (R_all t).first) S.sites := by
    have heq : List.ofFn (fun t : Fin K => (R_all t).first) = allList.map Path.first :=
      List.ext_getElem (by simp [hall_len]) fun i _ _ => by simp [R_all]
    rw [heq]; exact hAll_cyc
  -- Trim gap radial paths at `rc`:
  have htrim1 : ∀ j : Fin g1, ∃ (fg : ℕ) (hfg : fg < (radG1 j).verts.length),
      let Pout := (radG1 j).subpath 0 fg
      (radG1 j).verts[fg]'hfg ∈ rc.Ω_g ∧
      (radG1 j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG1 j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔ (v ∈ (radG1 j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ := trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG1_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht ?_, hPout, fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
    have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
    have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h => hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
    exact ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸ (rc.hΩ_track _).mp hvΩ).1
  choose fg1 hfg1 hfg1_Ω hfg1_Cg hfg1_pre hG1_out hG1_rings using htrim1
  have htrim2 : ∀ j : Fin g2, ∃ (fg : ℕ) (hfg : fg < (radG2 j).verts.length),
      let Pout := (radG2 j).subpath 0 fg
      (radG2 j).verts[fg]'hfg ∈ rc.Ω_g ∧
      (radG2 j).verts[fg]'hfg ∈ (C g).verts ∧
      (∀ t (ht : t < fg), (radG2 j).verts[t]'(Nat.lt_trans ht hfg) ∉ rc.Ω_g) ∧
      Pout.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
      (∀ r : Fin s, g < r → IsOrthogonalToCycle Pout (C r) ∧
        (∀ v, (v ∈ Pout.verts ∧ v ∈ (C r).verts) ↔ (v ∈ (radG2 j).verts ∧ v ∈ (C r).verts))) := fun j => by
    obtain ⟨fg, hfg, hΩ, hCg, hPout, _, _, hnotI, hr⟩ := trimGapRadialAtCrop T hR hCyl arcChoice hs hN rc (hG2_orth j)
    refine ⟨fg, hfg, hΩ, hCg, fun t ht hvΩ => hnotI t ht ?_, hPout, fun r hgr => ⟨(hr r hgr).1, (hr r hgr).2.1⟩⟩
    have hΓg_cyc : T.map.IsCycle rc.Γ_g := rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
    have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h => hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
    exact ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸ (rc.hΩ_track _).mp hvΩ).1
  choose fg2 hfg2 hfg2_Ω hfg2_Cg hfg2_pre hG2_out hG2_rings using htrim2
  -- Ordered contact intervals on cycle `r(i) := g + 1 + i`:
  let ringAt (i : Fin (3 * n + 2)) : Fin s := ⟨g.1 + 1 + i.1, by have := i.2; wr_omega⟩
  have hring_gt : ∀ i : Fin (3 * n + 2), g < ringAt i := fun i => Fin.mk_lt_mk.mpr (by wr_omega)
  let Cori (i : Fin (3 * n + 2)) : Cycle :=
    T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_cyc : ∀ i, (Cori i).IsCycleIn S.graph := fun i =>
    T.orientedCycle_isCycleIn hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))
  have hCori_verts_iff : ∀ i v, v ∈ (Cori i).verts ↔ v ∈ (C (ringAt i)).verts := fun i v => by
    change v ∈ (T.orientedCycle hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i))).verts ↔ _
    rw [T.orientedCycle_verts]; unfold TracedMap.orientedVerts; split_ifs <;> simp
  have hCori_edges_iff : ∀ i e, e ∈ (Cori i).edges ↔ e ∈ (C (ringAt i)).edges := fun i e =>
    T.mem_orientedCycle_edges_iff hR (hN.grounded (ringAt i)) (hN.avoids_center (ringAt i)) e
  have horder_i : ∀ i : Fin (3 * n + 2),
      ∃ (rot : ℕ) (lo hi : Fin K → ℕ),
        (∀ t : Fin K, lo t ≤ hi t ∧ hi t < (Cori i).verts.length) ∧
        (∀ t₁ t₂ : Fin K, t₁ < t₂ → hi t₁ < lo t₂) ∧
        (∀ t : Fin K, ∀ v : ℕ, (v ∈ (R_all t).verts ∧ v ∈ (C (ringAt i)).verts) ↔
          ∃ q, lo t ≤ q ∧ q ≤ hi t ∧ ∃ hq : q < ((Cori i).verts.rotate rot).length,
            ((Cori i).verts.rotate rot)[q]'hq = v) := fun i => by
    obtain ⟨⟨rot, lo, hi, _, hle, hlt, hiff⟩, _⟩ :=
      T.lemma_10_3_part2_order hR hCyl hS.2.1 arcChoice hs hN hK_pos R_all hR_orth hR_disj hR_cyc (ringAt i)
    exact ⟨rot, lo, hi, hle, hlt, hiff⟩
  choose rot lo hi hlo_le hhi_lt hcontact_iff using horder_i
  -- Path middles for every `(i, k)` via `railMiddleAtRing_mixed`:
  let kR (i : Fin (3 * n + 2)) : Fin (8 * n) := ⟨8 * n - 3 - i.1, by wr_omega⟩
  let kL (i : Fin (3 * n + 2)) : Fin (8 * n) := ⟨2 + i.1, by wr_omega⟩
  have hmid := fun (i : Fin (3 * n + 2)) (k : Fin (8 * n)) =>
    railMiddleAtRing_mixed T hR hCyl arcChoice hs hN (hring_gt i) rc Set.univ (hRadX_orth k) (hRadY_orth k)
      (by have := hR_disj (idxX k) (idxY k) (by intro h; have := congrArg Fin.val h; dsimp only [idxX, idxY] at this; wr_omega)
          rwa [hR_X, hR_Y] at this)
      (hbx k) (hby k) (hbx_Cg k) (hby_Cg k) (fun _ _ => Or.inr trivial) (fun _ _ => Or.inr trivial)
      (hrailSub_path k) (hrailSub_first k) (hrailSub_last k) (hbx_disj_self k) (hby_disj_self k)
  choose a1 b1 ha1_lt hb1_lt ha1_C hb1_C hPmid_path hPmid_len2 hPmid_f hPmid_l hPmid_v hPmid_I hPmid_in hPmid_e using hmid
  let Pmid (i : Fin (3 * n + 2)) (k : Fin (8 * n)) : Path :=
    (((radX k).subpath (a1 i k) (bx k)).append (rc.emb.pushPath (railSub k))).append ((radY k).subpath (b1 i k) (by_ k)).reverse
  have hqX_ex : ∀ i k, ∃ q, lo i (idxX k) ≤ q ∧ q ≤ hi i (idxX k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radX k).verts[a1 i k]'(Nat.lt_trans (ha1_lt i k) (Nat.lt_of_succ_lt (hbx k))) := fun i k =>
    (hcontact_iff i (idxX k) _).mp ⟨by rw [hR_X k]; exact List.getElem_mem _, ha1_C i k⟩
  have hqY_ex : ∀ i k, ∃ q, lo i (idxY k) ≤ q ∧ q ≤ hi i (idxY k) ∧
      ∃ hq : q < ((Cori i).verts.rotate (rot i)).length,
        ((Cori i).verts.rotate (rot i))[q]'hq = (radY k).verts[b1 i k]'(Nat.lt_trans (hb1_lt i k) (Nat.lt_of_succ_lt (hby k))) := fun i k =>
    (hcontact_iff i (idxY k) _).mp ⟨by rw [hR_Y k]; exact List.getElem_mem _, hb1_C i k⟩
  choose qX hqX_lo hqX_hi hqX_lt hqX_eq using hqX_ex
  choose qY hqY_lo hqY_hi hqY_lt hqY_eq using hqY_ex
  have hqXY_lt : ∀ i k, qX i k < qY i k := fun i k => by
    have h1 := hhi_lt i (idxX k) (idxY k) (Fin.mk_lt_mk.mpr (by wr_omega))
    have := hqX_hi i k; have := hqY_lo i k; wr_omega
  have hqY_ltL : ∀ i k, qY i k < (Cori i).verts.length := fun i k => by
    have := hqY_lt i k; rwa [List.length_rotate] at this
  let arc1 (i : Fin (3 * n + 2)) : Path :=
    cycleArcPath (Cori i) ((rot i + qX i (kR i)) % (Cori i).verts.length) ((rot i + qY i (kR i)) % (Cori i).verts.length)
  let arc2 (i : Fin (3 * n + 2)) : Path :=
    cycleArcPath (Cori i) ((rot i + qY i (kL i)) % (Cori i).verts.length) ((rot i + qX i (kL i)) % (Cori i).verts.length)
  let D1 (i : Fin (3 * n + 2)) : Cycle := gluePathsToCycle [arc1 i, (Pmid i (kR i)).reverse]
  let D2 (i : Fin (3 * n + 2)) : Cycle := gluePathsToCycle [arc2 i, Pmid i (kL i)]
  have hPmid_C_only : ∀ i k v, v ∈ (Pmid i k).verts → v ∈ (C (ringAt i)).verts →
      v = (Pmid i k).first ∨ v = (Pmid i k).last := fun i k v hv hC => by
    by_cases hf : v = (Pmid i k).first
    · exact Or.inl hf
    · by_cases hl : v = (Pmid i k).last
      · exact Or.inr hl
      · exact ((hPmid_in i k v ((Path.mem_inner_iff (hPmid_path i k).2.1 (hPmid_path i k).1 v).mpr ⟨hv, hf, hl⟩)).1 hC).elim
  -- Full-path containment and `C (ringAt i)` contact:
  have hfull_sub' : ∀ (k : Fin (8 * n)) (v : ℕ), v ∈ (fullRail k).verts →
      v ∈ ((radX k).subpath 0 (bx k)).verts ∨ v ∈ (rc.emb.pushPath (railSub k)).verts ∨
        v ∈ ((radY k).subpath 0 (by_ k)).verts := by
    intro k v hv
    have h1 : ∀ P Q : Path, v ∈ (P.append Q).verts → v ∈ P.verts ∨ v ∈ Q.verts := fun P Q h => by
      simp only [Path.append, List.mem_append] at h
      exact h.elim Or.inl (fun h' => Or.inr ((List.tail_sublist _).subset h'))
    rcases h1 _ _ hv with h12 | h3
    · rcases h1 _ _ h12 with h1' | h2'
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr (List.mem_reverse.mp h3))
  have hPmid_sub_full : ∀ i k v, v ∈ (Pmid i k).verts → v ∈ (fullRail k).verts := by
    intro i k v hv
    have hPa0 : ((radX k).subpath 0 (bx k)).verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.subpath_verts_length] at this
    have hPm0 : (rc.emb.pushPath (railSub k)).verts ≠ [] := by simp [SocietyEmbed.pushPath, (hrailSub_path k).1]
    have hPb0 : ((radY k).subpath 0 (by_ k)).reverse.verts ≠ [] := fun h => by
      have := congrArg List.length h; simp [Path.reverse, Path.subpath_verts_length] at this
    have hPa_l : ((radX k).subpath 0 (bx k)).last = (rc.emb.pushPath (railSub k)).first := by
      rw [Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k))]
      cases hv' : (railSub k).verts with
      | nil => exact ((hrailSub_path k).1 hv').elim
      | cons x xs => simpa [SocietyEmbed.pushPath, Path.first, hv'] using (hrailSub_first k).symm
    have hPm_l : (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).last =
        ((radY k).subpath 0 (by_ k)).reverse.first := by
      rw [Path.append_last hPa0 hPm0 hPa_l, Path.reverse_first (by intro h; have := congrArg List.length h; simp [Path.subpath_verts_length] at this),
          Path.subpath_last (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k))]
      have hpos := List.length_pos_of_ne_nil (hrailSub_path k).1
      have hll : (rc.emb.pushPath (railSub k)).last = rc.emb.vEmb (railSub k).last := by
        rw [path_last_eq_end' (by simp [SocietyEmbed.pushPath]; exact hpos), path_last_eq_end' hpos]
        simp [SocietyEmbed.pushPath]
      exact hll.trans (hrailSub_last k)
    have hPaPm_ne : (((radX k).subpath 0 (bx k)).append (rc.emb.pushPath (railSub k))).verts ≠ [] := fun h => by
      have := congrArg List.length h; simp only [Path.append, List.length_append, List.length_nil] at this
      exact hPa0 (List.eq_nil_of_length_eq_zero (by wr_omega))
    rw [Path.mem_append_verts_iff hPaPm_ne hPb0 hPm_l, Path.mem_append_verts_iff hPa0 hPm0 hPa_l]
    rcases (hPmid_v i k v).mp hv with h1 | h2 | h3
    · left; left
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i k)) (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
    · exact Or.inl (Or.inr h2)
    · right; simp only [Path.reverse, List.mem_reverse]
      obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i k)) (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) _).mpr ⟨q, Nat.zero_le q, hq2, hqlt, rfl⟩
  have hfull_C_iff : ∀ i k v, v ∈ (fullRail k).verts → v ∈ (C (ringAt i)).verts →
      v ∈ (radX k).verts ∨ v ∈ (radY k).verts := by
    intro i k v hv hC
    rcases hfull_sub' k v hv with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact Or.inl (List.getElem_mem hqlt)
    · exfalso
      have hvIg := posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc ((rc.emb.pushPath_isPathIn (hrailSub_path k)).2.2.2.1 v h2)
      exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1 (Or.inl hvIg) (Or.inr hC)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact Or.inr (List.getElem_mem hqlt)
  -- `D1 i` and `D2 i` are valid simple cycles:
  have hD1_props : ∀ i : Fin (3 * n + 2),
      (D1 i).IsCycleIn S.graph ∧
      (∀ v, v ∈ (D1 i).verts ↔ v ∈ (arc1 i).verts ∨ v ∈ (Pmid i (kR i)).verts) ∧
      (∀ e, e ∈ (D1 i).edges ↔ e ∈ (arc1 i).edges ∨ e ∈ (Pmid i (kR i)).edges) := fun i => by
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, ha_v, ha_e⟩ :=
      rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    obtain ⟨hcyc, hv, he⟩ := glueArcMidToCycle_m (V_C := {v | v ∈ (C (ringAt i)).verts})
      ha_path ha_len2 (Path.reverse_isPathIn (hPmid_path i (kR i)))
      (by change 2 ≤ (Pmid i (kR i)).verts.reverse.length; rw [List.length_reverse]; exact hPmid_len2 i (kR i))
      (by rw [ha_l, hqY_eq i (kR i), Path.reverse_first (hPmid_path i (kR i)).1, hPmid_l i (kR i)])
      (by rw [Path.reverse_last (hPmid_path i (kR i)).1, hPmid_f i (kR i), ha_f, hqX_eq i (kR i)])
      (fun v hvA => let ⟨_, _, _, _, hq_eq⟩ := (ha_v v).mp hvA; (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _)))
      (fun v hvM hvC => by
        rw [Path.reverse_first (hPmid_path i (kR i)).1, Path.reverse_last (hPmid_path i (kR i)).1]
        exact (hPmid_C_only i (kR i) v (List.mem_reverse.mp hvM) hvC).symm)
      (Set.disjoint_left.mpr fun e he1 he2 => (hPmid_e i (kR i) e (List.mem_reverse.mp he2)).2.1 ((hCori_edges_iff i e).mp (ha_e e he1)))
    exact ⟨hcyc, fun v => (hv v).trans (or_congr_right List.mem_reverse),
      fun e => (he e).trans (or_congr_right List.mem_reverse)⟩
  have hD2_props : ∀ i : Fin (3 * n + 2),
      (D2 i).IsCycleIn S.graph ∧
      (∀ v, v ∈ (D2 i).verts ↔ v ∈ (arc2 i).verts ∨ v ∈ (Pmid i (kL i)).verts) ∧
      (∀ e, e ∈ (D2 i).edges ↔ e ∈ (arc2 i).edges ∨ e ∈ (Pmid i (kL i)).edges) := fun i => by
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, ha_v, ha_e⟩ :=
      rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    exact glueArcMidToCycle_m (V_C := {v | v ∈ (C (ringAt i)).verts})
      ha_path ha_len2 (hPmid_path i (kL i)) (hPmid_len2 i (kL i))
      (by rw [ha_l, hqX_eq i (kL i), hPmid_f i (kL i)])
      (by rw [hPmid_l i (kL i), ha_f, hqY_eq i (kL i)])
      (fun v hvA => let ⟨_, _, _, hq_eq⟩ := (ha_v v).mp hvA; (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _)))
      (hPmid_C_only i (kL i))
      (Set.disjoint_left.mpr fun e he1 he2 => (hPmid_e i (kL i) e he2).2.1 ((hCori_edges_iff i e).mp (ha_e e he1)))
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  have hCr_edges_Og : ∀ i e, e ∈ (C (ringAt i)).edges → e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges := by
    intro i e he
    obtain ⟨_, _, _, _, _, hE_union, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have helt := ((hN.grounded (ringAt i)).1.2.2.2.2.2 ⟨k, hk⟩).1
    have hu : (C (ringAt i)).edges[k]'hk ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges ∪
        (T.outerSubgraph arcChoice rc.Γ_g).edges := by rw [hE_union]; exact helt
    refine hu.resolve_left fun heI => Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).2 ?_ (Or.inr (List.getElem_mem hk))
    left; rcases heI with ⟨idx, hd, hm⟩
    exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), hm⟩
  have hCr_miss_Ωg : ∀ i v, v ∈ (C (ringAt i)).verts → v ∉ rc.Ω_g := by
    intro i v hvC hvΩ
    have hvIg : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts :=
      posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc
        ((T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep).2.2.1 ▸ (rc.hΩ_track _).mp hvΩ).1
    exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1 (Or.inl hvIg) (Or.inr hvC)
  have hCr_miss_push : ∀ i k v, v ∈ (C (ringAt i)).verts → v ∉ (rc.emb.pushPath (railSub k)).verts := by
    intro i k v hvC hvP
    have hvIg := posTrace_inner_to_fullTrace_inner_m T hR arcChoice hN rc ((rc.emb.pushPath_isPathIn (hrailSub_path k)).2.2.2.1 v hvP)
    exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (hring_gt i)).1 (Or.inl hvIg) (Or.inr hvC)
  have harc1_miss : ∀ (i : Fin (3 * n + 2)) (t : Fin K),
      (t < idxX (kR i) ∨ idxY (kR i) < t) → Disjoint {v | v ∈ (arc1 i).verts} {v | v ∈ (R_all t).verts} := by
    intro i t hrange
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    rw [Set.disjoint_left]; intro v hv_arc hv_R
    obtain ⟨q, hq, hq1, hq2, hq_eq⟩ := (ha_v v).mp hv_arc
    have hvC : v ∈ (C (ringAt i)).verts := (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _))
    obtain ⟨q', hq'_lo, hq'_hi, _, hq'_eq⟩ := (hcontact_iff i t v).mp ⟨hv_R, hvC⟩
    have hqq' : q = q' := (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp (hq_eq.trans hq'_eq.symm)
    rcases hrange with hlt | hgt
    · have := hhi_lt i t (idxX (kR i)) hlt; have := hqX_lo i (kR i); wr_omega
    · have := hhi_lt i (idxY (kR i)) t hgt; have := hqY_hi i (kR i); wr_omega
  have harc2_miss : ∀ (i : Fin (3 * n + 2)) (t : Fin K),
      (idxX (kL i) < t ∧ t < idxY (kL i)) → Disjoint {v | v ∈ (arc2 i).verts} {v | v ∈ (R_all t).verts} := by
    intro i t ⟨hlo_t, hhi_t⟩
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    rw [Set.disjoint_left]; intro v hv_arc hv_R
    obtain ⟨q, _, hcase, hq_eq⟩ := (ha_v v).mp hv_arc
    have hvC : v ∈ (C (ringAt i)).verts := (hCori_verts_iff i v).mp (hq_eq ▸ List.mem_rotate.mp (List.getElem_mem _))
    obtain ⟨q', hq'_lo, hq'_hi, _, hq'_eq⟩ := (hcontact_iff i t v).mp ⟨hv_R, hvC⟩
    have hqq' : q = q' := (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp (hq_eq.trans hq'_eq.symm)
    have h1 := hhi_lt i (idxX (kL i)) t hlo_t; have := hqX_hi i (kL i)
    have h2 := hhi_lt i t (idxY (kL i)) hhi_t; have := hqY_lo i (kL i)
    rcases hcase with hge | hle <;> wr_omega
  have harc1_inC : ∀ i, ∀ v ∈ (arc1 i).verts, v ∈ (C (ringAt i)).verts := fun i v hv => by
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    obtain ⟨_, _, _, _, heq⟩ := (ha_v v).mp hv; exact (hCori_verts_iff i v).mp (heq ▸ List.mem_rotate.mp (List.getElem_mem _))
  have harc2_inC : ∀ i, ∀ v ∈ (arc2 i).verts, v ∈ (C (ringAt i)).verts := fun i v hv => by
    obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    obtain ⟨_, _, _, heq⟩ := (ha_v v).mp hv; exact (hCori_verts_iff i v).mp (heq ▸ List.mem_rotate.mp (List.getElem_mem _))
  have harc1_eC : ∀ i, ∀ e ∈ (arc1 i).edges, e ∈ (Cori i).edges := fun i e he =>
    (rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))).2.2.2.2.2 e he
  have harc2_eC : ∀ i, ∀ e ∈ (arc2 i).edges, e ∈ (Cori i).edges := fun i e he =>
    (rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))).2.2.2.2.2 e he
  have hCr_in_next : ∀ i : Fin (3 * n + 2), ∀ v ∈ (C (ringAt i)).verts,
      v ∈ (T.innerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨g.1 + 2 + i.1, by have := i.2; wr_omega⟩)
          (hN.avoids_center ⟨g.1 + 2 + i.1, by have := i.2; wr_omega⟩))).verts := by
    intro i v hv
    let r_next : Fin s := ⟨g.1 + 2 + i.1, by have := i.2; wr_omega⟩
    let Γn := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hlt : ringAt i < r_next := Fin.mk_lt_mk.mpr (by wr_omega)
    have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt
    have hΓn_cyc := T.fullTrace_isCycle hR (hN.grounded r_next) (hN.avoids_center r_next)
    have hV := (T.inner_outer_partition hR hCyl arcChoice hΓn_cyc (hN.separates r_next)).2.2.2.1
    have hltv : v < S.graph.n := (hN.grounded (ringAt i)).1.2.2.2.2.1 v hv
    have hu : v ∈ (T.innerSubgraph arcChoice Γn).verts ∪ (T.outerSubgraph arcChoice Γn).verts := hV.symm ▸ hltv
    exact hu.resolve_right fun hO => Set.disjoint_left.mp hpart.1 (Or.inr hv) (Or.inl hO)
  have hfull_miss_D1 : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)), k.1 < 8 * n - 3 - i.1 →
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (D1 i).verts} := by
    intro i k hlt; rw [Set.disjoint_left]; intro v hvf hvD
    rcases (hD1_props i).2.1 v |>.mp hvD with ha | hm
    · rcases hfull_C_iff i k v hvf (harc1_inC i v ha) with hX | hY
      · exact Set.disjoint_left.mp (harc1_miss i (idxX k) (Or.inl (Fin.mk_lt_mk.mpr hlt))) ha (hR_X k ▸ hX)
      · exact Set.disjoint_left.mp (harc1_miss i (idxY k) (Or.inr (Fin.mk_lt_mk.mpr (by dsimp [idxY, kR]; wr_omega)))) ha (hR_Y k ▸ hY)
    · exact Set.disjoint_left.mp (hfull_disj k (kR i) (fun h => by have := congrArg Fin.val h; dsimp [kR] at this; wr_omega)) hvf (hPmid_sub_full i (kR i) v hm)
  have hfull_miss_D2 : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)), 2 + i.1 < k.1 →
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (D2 i).verts} := by
    intro i k hlt; rw [Set.disjoint_left]; intro v hvf hvD
    rcases (hD2_props i).2.1 v |>.mp hvD with ha | hm
    · rcases hfull_C_iff i k v hvf (harc2_inC i v ha) with hX | hY
      · exact Set.disjoint_left.mp (harc2_miss i (idxX k) ⟨Fin.mk_lt_mk.mpr hlt, Fin.mk_lt_mk.mpr (by wr_omega)⟩) ha (hR_X k ▸ hX)
      · exact Set.disjoint_left.mp (harc2_miss i (idxY k) ⟨Fin.mk_lt_mk.mpr (by wr_omega), Fin.mk_lt_mk.mpr (by dsimp [idxY, kL]; wr_omega)⟩) ha (hR_Y k ▸ hY)
    · exact Set.disjoint_left.mp (hfull_disj k (kL i) (fun h => by have := congrArg Fin.val h; dsimp [kL] at this; wr_omega)) hvf (hPmid_sub_full i (kL i) v hm)
  have hgap_miss_full : ∀ (k : Fin (8 * n)) (R_g : Path) (fg : ℕ) (hfg : fg < R_g.verts.length)
      (hO : (R_g.subpath 0 fg).IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges)
      (hdX : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radX k).verts})
      (hdY : Disjoint {v | v ∈ R_g.verts} {v | v ∈ (radY k).verts}),
      Disjoint {v | v ∈ (fullRail k).verts} {v | v ∈ (R_g.subpath 0 fg).verts} := by
    intro k R_g fg hfg hO hdX hdY; rw [Set.disjoint_left]; intro v hvf hvG
    have hvRg : v ∈ R_g.verts := by
      obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) hfg v).mp hvG; exact List.getElem_mem hqlt
    rcases hfull_sub' k v hvf with h1 | h2 | h3
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hbx k)) v).mp h1
      exact Set.disjoint_left.mp hdX hvRg (List.getElem_mem hqlt)
    · rcases pushRail_inter_outer_m T hR hCyl arcChoice hN rc (hrailSub_path k) (hrailSub_proper k) h2 (hO.2.2.2.1 v hvG) with h | h
      · exact Set.disjoint_left.mp hdX hvRg ((h.trans (hrailSub_first k)) ▸ List.getElem_mem _)
      · exact Set.disjoint_left.mp hdY hvRg ((h.trans (hrailSub_last k)) ▸ List.getElem_mem _)
    · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (Nat.lt_of_succ_lt (hby k)) v).mp h3
      exact Set.disjoint_left.mp hdY hvRg (List.getElem_mem hqlt)
  -- Two-piece mixed split `(Pout1 i, Pout2 i)` via `planarOuterSplit_mixed`:
  let segX1 (i : Fin (3 * n + 2)) := (radX (kR i)).subpath (a1 i (kR i)) (bx (kR i))
  let segY1 (i : Fin (3 * n + 2)) := (radY (kR i)).subpath (b1 i (kR i)) (by_ (kR i))
  let segX2 (i : Fin (3 * n + 2)) := (radX (kL i)).subpath (a1 i (kL i)) (bx (kL i))
  let segY2 (i : Fin (3 * n + 2)) := (radY (kL i)).subpath (b1 i (kL i)) (by_ (kL i))
  let Pout1 (i : Fin (3 * n + 2)) := (segX1 i).reverse.append ((arc1 i).append (segY1 i))
  let Pout2 (i : Fin (3 * n + 2)) := (segX2 i).reverse.append ((arc2 i).reverse.append (segY2 i))
  have hsub_e : ∀ (P : Path) {a b : ℕ}, a ≤ b → b < P.verts.length → P.edges.length + 1 = P.verts.length →
      ∀ e ∈ (P.subpath a b).edges, e ∈ (P.subpath 0 b).edges := fun P a b hab hb hEL e he => by
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_edges_iff hab (by wr_omega) e).mp he
    exact (Path.mem_subpath_edges_iff (Nat.zero_le _) (by wr_omega) _).mpr ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩
  have hsub_v : ∀ (P : Path) {a b : ℕ}, a ≤ b → b < P.verts.length →
      ∀ v ∈ (P.subpath a b).verts, v ∈ (P.subpath 0 b).verts := fun P a b hab hb v hv => by
    obtain ⟨q, _, hq2, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff hab hb v).mp hv
    exact (Path.mem_subpath_verts_iff (Nat.zero_le _) hb _).mpr ⟨q, Nat.zero_le _, hq2, hqlt, rfl⟩
  have hPout1_spec : ∀ i : Fin (3 * n + 2),
      (Pout1 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      2 ≤ (Pout1 i).verts.length ∧
      (∀ e ∈ (Pout1 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect) ∧
      (Pout1 i).first = (radX (kR i)).verts[bx (kR i)]'(Nat.lt_of_succ_lt (hbx (kR i))) ∧
      (Pout1 i).last = (radY (kR i)).verts[by_ (kR i)]'(Nat.lt_of_succ_lt (hby (kR i))) ∧
      (∀ v, v ∈ (D1 i).verts ↔ v ∈ (Pout1 i).verts ∨ v ∈ (rc.emb.pushPath (railSub (kR i))).verts) ∧
      (∀ e, e ∈ (D1 i).edges ↔ e ∈ (Pout1 i).edges ∨ e ∈ (rc.emb.pushPath (railSub (kR i))).edges) ∧
      (∀ v, v ∈ (Pout1 i).verts → v ∈ (rc.emb.pushPath (railSub (kR i))).verts → v = (Pout1 i).first ∨ v = (Pout1 i).last) ∧
      (arc1 i).verts.Sublist (Pout1 i).verts ∧
      ∃ t_O : Fin (Pout1 i).edges.length,
        (Pout1 i).edges[t_O] ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
        (∀ j, j ≤ t_O.1 → ∀ hj : j < (Pout1 i).verts.length, (Pout1 i).verts[j]'hj ∈ rc.Ω_g → (Pout1 i).verts[j]'hj ∈ inX') ∧
        (∀ j, t_O.1 < j → ∀ hj : j < (Pout1 i).verts.length, (Pout1 i).verts[j]'hj ∈ rc.Ω_g → (Pout1 i).verts[j]'hj ∈ inY') := by
    intro i
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, _, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
    have hX_last := Path.subpath_last (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i)))
    have hY_last := Path.subpath_last (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i)))
    have hXY_s : Disjoint {v | v ∈ (segX1 i).verts} {v | v ∈ (segY1 i).verts} := by
      rw [Set.disjoint_left]; intro v h1 h2
      obtain ⟨q1, _, _, hq1, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) v).mp h1
      obtain ⟨q2, _, _, hq2, hveq⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) _).mp h2
      have hd := hR_disj (idxX (kR i)) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxX, idxY] at this; wr_omega)
      rw [hR_X, hR_Y] at hd; exact Set.disjoint_left.mp hd (List.getElem_mem hq1) (hveq ▸ List.getElem_mem hq2)
    have h := planarOuterSplit_mixed (E_O := (T.outerSubgraph arcChoice rc.Γ_g).edges) (E_R := E_rect)
      (V_C := {v | v ∈ (C (ringAt i)).verts}) (Ω_set := {v | v ∈ rc.Ω_g}) (inX' := inX') (inY' := inY')
      (D := D1 i) (Pmid := Pmid i (kR i)) (segX := segX1 i) (arc := arc1 i) (segY := segY1 i)
      (pushR := rc.emb.pushPath (railSub (kR i)))
      (Path.subpath_isPathIn (hRadX_orth (kR i)).1.1 (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))))
      ha_path
      (Path.subpath_isPathIn (hRadY_orth (kR i)).1.1 (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))))
      ha_len2
      (fun e he => hbx_E (kR i) (by dsimp [kR]; have := i.2; wr_omega) (by dsimp [kR]; wr_omega) e (hsub_e _ (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) (hRadX_orth (kR i)).1.1.2.2.1 e he))
      (fun e he => hCr_edges_Og i e ((hCori_edges_iff i e).mp (harc1_eC i e he)))
      (fun e he => hby_E (kR i) (by dsimp [kR]; have := i.2; wr_omega) (by dsimp [kR]; wr_omega) e (hsub_e _ (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) (hRadY_orth (kR i)).1.1.2.2.1 e he))
      (fun v hv => hbx_Ω_inX (kR i) (by dsimp [kR]; have := i.2; wr_omega) (by dsimp [kR]; wr_omega) v
        (hsub_v _ (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) v hv))
      (fun v hv => hby_Ω_inY (kR i) (by dsimp [kR]; have := i.2; wr_omega) (by dsimp [kR]; wr_omega) v
        (hsub_v _ (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) v hv))
      (fun v hv => hCr_miss_Ωg i v (harc1_inC i v hv))
      ((Path.subpath_first (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i)))).trans (hqX_eq i (kR i)).symm |>.trans ha_f.symm)
      ((Path.subpath_first (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i)))).trans (hqY_eq i (kR i)).symm |>.trans ha_l.symm)
      hXY_s (harc1_inC i)
      ((hPmid_f i (kR i)).trans (hqX_eq i (kR i)).symm |>.trans ha_f.symm)
      ((hPmid_l i (kR i)).trans (hqY_eq i (kR i)).symm |>.trans ha_l.symm)
      (hPmid_v i (kR i)) (fun e => by simp only [Pmid, segX1, segY1, Path.append, Path.reverse, List.mem_append, List.mem_reverse]; exact or_assoc)
      (hPmid_C_only i (kR i)) (hD1_props i).2.1 (hD1_props i).2.2
      (fun v hv1 hv2 => (hbx_disj_self (kR i) v (hsub_v _ (le_of_lt (ha1_lt i (kR i))) (Nat.lt_of_succ_lt (hbx (kR i))) v hv1) hv2).trans hX_last.symm)
      (fun v hv1 hv2 => (hby_disj_self (kR i) v (hsub_v _ (le_of_lt (hb1_lt i (kR i))) (Nat.lt_of_succ_lt (hby (kR i))) v hv1) hv2).trans hY_last.symm)
      (fun v hv => hCr_miss_push i (kR i) v (harc1_inC i v hv))
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h5, h3.trans hX_last, h4.trans hY_last, h6, h7, h8, h9, h10⟩
  have hPout2_spec : ∀ i : Fin (3 * n + 2),
      (Pout2 i).IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} ∧
      2 ≤ (Pout2 i).verts.length ∧
      (∀ e ∈ (Pout2 i).edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ E_rect) ∧
      (Pout2 i).first = (radX (kL i)).verts[bx (kL i)]'(Nat.lt_of_succ_lt (hbx (kL i))) ∧
      (Pout2 i).last = (radY (kL i)).verts[by_ (kL i)]'(Nat.lt_of_succ_lt (hby (kL i))) ∧
      (∀ v, v ∈ (D2 i).verts ↔ v ∈ (Pout2 i).verts ∨ v ∈ (rc.emb.pushPath (railSub (kL i))).verts) ∧
      (∀ e, e ∈ (D2 i).edges ↔ e ∈ (Pout2 i).edges ∨ e ∈ (rc.emb.pushPath (railSub (kL i))).edges) ∧
      (∀ v, v ∈ (Pout2 i).verts → v ∈ (rc.emb.pushPath (railSub (kL i))).verts → v = (Pout2 i).first ∨ v = (Pout2 i).last) ∧
      (arc2 i).reverse.verts.Sublist (Pout2 i).verts ∧
      ∃ t_O : Fin (Pout2 i).edges.length,
        (Pout2 i).edges[t_O] ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∧
        (∀ j, j ≤ t_O.1 → ∀ hj : j < (Pout2 i).verts.length, (Pout2 i).verts[j]'hj ∈ rc.Ω_g → (Pout2 i).verts[j]'hj ∈ inX') ∧
        (∀ j, t_O.1 < j → ∀ hj : j < (Pout2 i).verts.length, (Pout2 i).verts[j]'hj ∈ rc.Ω_g → (Pout2 i).verts[j]'hj ∈ inY') := by
    intro i
    obtain ⟨ha_path, ha_len2, ha_f, ha_l, _, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
    have hX_last := Path.subpath_last (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i)))
    have hY_last := Path.subpath_last (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i)))
    have hXY_s : Disjoint {v | v ∈ (segX2 i).verts} {v | v ∈ (segY2 i).verts} := by
      rw [Set.disjoint_left]; intro v h1 h2
      obtain ⟨q1, _, _, hq1, rfl⟩ := (Path.mem_subpath_verts_iff (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) v).mp h1
      obtain ⟨q2, _, _, hq2, hveq⟩ := (Path.mem_subpath_verts_iff (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) _).mp h2
      have hd := hR_disj (idxX (kL i)) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxX, idxY] at this; wr_omega)
      rw [hR_X, hR_Y] at hd; exact Set.disjoint_left.mp hd (List.getElem_mem hq1) (hveq ▸ List.getElem_mem hq2)
    have h := planarOuterSplit_mixed (E_O := (T.outerSubgraph arcChoice rc.Γ_g).edges) (E_R := E_rect)
      (V_C := {v | v ∈ (C (ringAt i)).verts}) (Ω_set := {v | v ∈ rc.Ω_g}) (inX' := inX') (inY' := inY')
      (D := D2 i) (Pmid := Pmid i (kL i)) (segX := segX2 i) (arc := (arc2 i).reverse) (segY := segY2 i)
      (pushR := rc.emb.pushPath (railSub (kL i)))
      (Path.subpath_isPathIn (hRadX_orth (kL i)).1.1 (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))))
      (Path.reverse_isPathIn ha_path)
      (Path.subpath_isPathIn (hRadY_orth (kL i)).1.1 (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))))
      (by simpa [Path.reverse] using ha_len2)
      (fun e he => hbx_E (kL i) (by dsimp [kL]; wr_omega) (by dsimp [kL]; have := i.2; wr_omega) e (hsub_e _ (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) (hRadX_orth (kL i)).1.1.2.2.1 e he))
      (fun e he => hCr_edges_Og i e ((hCori_edges_iff i e).mp (harc2_eC i e (List.mem_reverse.mp he))))
      (fun e he => hby_E (kL i) (by dsimp [kL]; wr_omega) (by dsimp [kL]; have := i.2; wr_omega) e (hsub_e _ (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) (hRadY_orth (kL i)).1.1.2.2.1 e he))
      (fun v hv => hbx_Ω_inX (kL i) (by dsimp [kL]; wr_omega) (by dsimp [kL]; have := i.2; wr_omega) v
        (hsub_v _ (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) v hv))
      (fun v hv => hby_Ω_inY (kL i) (by dsimp [kL]; wr_omega) (by dsimp [kL]; have := i.2; wr_omega) v
        (hsub_v _ (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) v hv))
      (fun v hv => hCr_miss_Ωg i v (harc2_inC i v (List.mem_reverse.mp hv)))
      ((Path.subpath_first (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i)))).trans (hqX_eq i (kL i)).symm |>.trans ha_l.symm |>.trans (Path.reverse_first ha_path.1).symm)
      ((Path.subpath_first (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i)))).trans (hqY_eq i (kL i)).symm |>.trans ha_f.symm |>.trans (Path.reverse_last ha_path.1).symm)
      hXY_s (fun v hv => harc2_inC i v (List.mem_reverse.mp hv))
      ((hPmid_f i (kL i)).trans (hqX_eq i (kL i)).symm |>.trans ha_l.symm |>.trans (Path.reverse_first ha_path.1).symm)
      ((hPmid_l i (kL i)).trans (hqY_eq i (kL i)).symm |>.trans ha_f.symm |>.trans (Path.reverse_last ha_path.1).symm)
      (hPmid_v i (kL i)) (fun e => by simp only [Pmid, segX2, segY2, Path.append, Path.reverse, List.mem_append, List.mem_reverse]; exact or_assoc)
      (hPmid_C_only i (kL i))
      (fun v => (hD2_props i).2.1 v |>.trans (or_congr_left List.mem_reverse.symm))
      (fun e => (hD2_props i).2.2 e |>.trans (or_congr_left List.mem_reverse.symm))
      (fun v hv1 hv2 => (hbx_disj_self (kL i) v (hsub_v _ (le_of_lt (ha1_lt i (kL i))) (Nat.lt_of_succ_lt (hbx (kL i))) v hv1) hv2).trans hX_last.symm)
      (fun v hv1 hv2 => (hby_disj_self (kL i) v (hsub_v _ (le_of_lt (hb1_lt i (kL i))) (Nat.lt_of_succ_lt (hby (kL i))) v hv1) hv2).trans hY_last.symm)
      (fun v hv => hCr_miss_push i (kL i) v (harc2_inC i v (List.mem_reverse.mp hv)))
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨h1, h2, h5, h3.trans hX_last, h4.trans hY_last, h6, h7, h8, h9, h10⟩
  -- Deterministic equality of `a1`, `b1`, `arc1`, `arc2`, `D1`, `D2`:
  have ha1_det : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)),
      lastIdxInMask (markListMask S.graph.n (C (ringAt i)).verts) (radX k).verts = a1 i k := by
    intro i k
    have ha := ha1_lt i k; have hbxk := hbx k
    refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
      ((hRadX_orth k).2 (ringAt i)) (hRadX_orth k).1.1.2.2.1 (by wr_omega) (ha1_C i k) fun he hC => ?_
    refine (hPmid_e i k ((radX k).edges[a1 i k]'he) ?_).2.1 hC
    simp only [Path.append, Path.subpath, List.append_assoc, List.mem_append,
      List.mem_map, List.mem_range]
    exact Or.inl ⟨0, by wr_omega, by rw [Nat.add_zero, List.getD_eq_getElem _ _ he]⟩
  have hb1_det : ∀ (i : Fin (3 * n + 2)) (k : Fin (8 * n)),
      lastIdxInMask (markListMask S.graph.n (C (ringAt i)).verts) (radY k).verts = b1 i k := by
    intro i k
    have hb := hb1_lt i k; have hbyk := hby k
    refine lastIdxInMask_eq_of_orth (fun v hv => (hN.grounded _).1.2.2.2.2.1 v hv)
      ((hRadY_orth k).2 (ringAt i)) (hRadY_orth k).1.1.2.2.1 (by wr_omega) (hb1_C i k) fun he hC => ?_
    refine (hPmid_e i k ((radY k).edges[b1 i k]'he) ?_).2.1 hC
    simp only [Path.append, Path.subpath, Path.reverse, List.append_assoc, List.mem_append,
      List.mem_map, List.mem_range, List.mem_reverse]
    exact Or.inr (Or.inr ⟨0, by wr_omega, by rw [Nat.add_zero, List.getD_eq_getElem _ _ he]⟩)
  have hD_det : ∀ i : Fin (3 * n + 2),
      let Ci := C (ringAt i)
      let ciMask := markListMask S.graph.n Ci.verts
      let axR := lastIdxInMask ciMask (radX (kR i)).verts
      let ayR := lastIdxInMask ciMask (radY (kR i)).verts
      let axL := lastIdxInMask ciMask (radX (kL i)).verts
      let ayL := lastIdxInMask ciMask (radY (kL i)).verts
      let uXR := (radX (kR i)).verts.getD axR 0; let uYR := (radY (kR i)).verts.getD ayR 0
      let uXL := (radX (kL i)).verts.getD axL 0; let uYL := (radY (kL i)).verts.getD ayL 0
      D1 i = spliceCycleDet
        [lcCycleArcAvoiding Ci uXR uYR [uXL, uYL],
          (lcMidPath (radX (kR i)) axR (bx (kR i)) (rc.emb.pushPath (railSub (kR i))) (radY (kR i)) ayR (by_ (kR i))).reverse] ∧
      D2 i = spliceCycleDet
        [lcCycleArcAvoiding Ci uYL uXL [uXR, uYR],
          lcMidPath (radX (kL i)) axL (bx (kL i)) (rc.emb.pushPath (railSub (kL i))) (radY (kL i)) ayL (by_ (kL i))] := by
    intro i
    dsimp only
    rw [ha1_det i (kR i), hb1_det i (kR i), ha1_det i (kL i), hb1_det i (kL i)]
    have huXR : (radX (kR i)).verts.getD (a1 i (kR i)) 0 =
        (radX (kR i)).verts[a1 i (kR i)]'(Nat.lt_trans (ha1_lt i (kR i)) (Nat.lt_of_succ_lt (hbx (kR i)))) :=
      List.getD_eq_getElem _ _ _
    have huYR : (radY (kR i)).verts.getD (b1 i (kR i)) 0 =
        (radY (kR i)).verts[b1 i (kR i)]'(Nat.lt_trans (hb1_lt i (kR i)) (Nat.lt_of_succ_lt (hby (kR i)))) :=
      List.getD_eq_getElem _ _ _
    have huXL : (radX (kL i)).verts.getD (a1 i (kL i)) 0 =
        (radX (kL i)).verts[a1 i (kL i)]'(Nat.lt_trans (ha1_lt i (kL i)) (Nat.lt_of_succ_lt (hbx (kL i)))) :=
      List.getD_eq_getElem _ _ _
    have huYL : (radY (kL i)).verts.getD (b1 i (kL i)) 0 =
        (radY (kL i)).verts[b1 i (kL i)]'(Nat.lt_trans (hb1_lt i (kL i)) (Nat.lt_of_succ_lt (hby (kL i)))) :=
      List.getD_eq_getElem _ _ _
    rw [huXR, huYR, huXL, huYL]
    have harc1_eq : lcCycleArcAvoiding (C (ringAt i))
        ((radX (kR i)).verts[a1 i (kR i)]'(Nat.lt_trans (ha1_lt i (kR i)) (Nat.lt_of_succ_lt (hbx (kR i)))))
        ((radY (kR i)).verts[b1 i (kR i)]'(Nat.lt_trans (hb1_lt i (kR i)) (Nat.lt_of_succ_lt (hby (kR i)))))
        [(radX (kL i)).verts[a1 i (kL i)]'(Nat.lt_trans (ha1_lt i (kL i)) (Nat.lt_of_succ_lt (hbx (kL i)))),
         (radY (kL i)).verts[b1 i (kL i)]'(Nat.lt_trans (hb1_lt i (kL i)) (Nat.lt_of_succ_lt (hby (kL i))))] =
        arc1 i := by
      obtain ⟨ha_path, _, ha_f, ha_l, _, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
      rw [← hqX_eq i (kR i), ← hqY_eq i (kR i), ← ha_f, ← ha_l]
      refine lcCycleArcAvoiding_eq (hN.grounded (ringAt i)).1 ha_path (harc1_inC i)
        (fun e he => (hCori_edges_iff i e).mp (harc1_eC i e he)) ?_
        (w := (radX (kL i)).verts[a1 i (kL i)]'(Nat.lt_trans (ha1_lt i (kL i)) (Nat.lt_of_succ_lt (hbx (kL i)))))
        (by simp) (ha1_C i (kL i))
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun hmem => Set.disjoint_left.mp
          (harc1_miss i (idxX (kL i)) (Or.inl (Fin.mk_lt_mk.mpr (by dsimp [idxX, kL, kR]; have := i.2; wr_omega))))
          hmem (by rw [hR_X]; exact List.getElem_mem _)
      · exact fun hmem => Set.disjoint_left.mp
          (harc1_miss i (idxY (kL i)) (Or.inr (Fin.mk_lt_mk.mpr (by dsimp [idxY, kL, kR]; have := i.2; wr_omega))))
          hmem (by rw [hR_Y]; exact List.getElem_mem _)
    have harc2_eq : lcCycleArcAvoiding (C (ringAt i))
        ((radY (kL i)).verts[b1 i (kL i)]'(Nat.lt_trans (hb1_lt i (kL i)) (Nat.lt_of_succ_lt (hby (kL i)))))
        ((radX (kL i)).verts[a1 i (kL i)]'(Nat.lt_trans (ha1_lt i (kL i)) (Nat.lt_of_succ_lt (hbx (kL i)))))
        [(radX (kR i)).verts[a1 i (kR i)]'(Nat.lt_trans (ha1_lt i (kR i)) (Nat.lt_of_succ_lt (hbx (kR i)))),
         (radY (kR i)).verts[b1 i (kR i)]'(Nat.lt_trans (hb1_lt i (kR i)) (Nat.lt_of_succ_lt (hby (kR i))))] =
        arc2 i := by
      obtain ⟨ha_path, _, ha_f, ha_l, _, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
      rw [← hqY_eq i (kL i), ← hqX_eq i (kL i), ← ha_f, ← ha_l]
      refine lcCycleArcAvoiding_eq (hN.grounded (ringAt i)).1 ha_path (harc2_inC i)
        (fun e he => (hCori_edges_iff i e).mp (harc2_eC i e he)) ?_
        (w := (radX (kR i)).verts[a1 i (kR i)]'(Nat.lt_trans (ha1_lt i (kR i)) (Nat.lt_of_succ_lt (hbx (kR i)))))
        (by simp) (ha1_C i (kR i))
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun hmem => Set.disjoint_left.mp
          (harc2_miss i (idxX (kR i)) ⟨Fin.mk_lt_mk.mpr (by dsimp [idxX, kL, kR]; have := i.2; wr_omega),
            Fin.mk_lt_mk.mpr (by dsimp [idxX, idxY, kL, kR]; have := i.2; wr_omega)⟩)
          hmem (by rw [hR_X]; exact List.getElem_mem _)
      · exact fun hmem => Set.disjoint_left.mp
          (harc2_miss i (idxY (kR i)) ⟨Fin.mk_lt_mk.mpr (by dsimp [idxX, idxY, kL, kR]; have := i.2; wr_omega),
            Fin.mk_lt_mk.mpr (by dsimp [idxY, kL, kR]; have := i.2; wr_omega)⟩)
          hmem (by rw [hR_Y]; exact List.getElem_mem _)
    rw [harc1_eq, harc2_eq]
    exact ⟨rfl, rfl⟩
  -- Assemble `PlanarMixedCyclesOut`:
  refine ⟨{
    D1 := D1, D2 := D2, fg1 := fg1, fg2 := fg2, hfg1 := hfg1, hfg2 := hfg2
    hD_cyc := fun i => ⟨(hD1_props i).1, (hD2_props i).1⟩
    hD_E := fun i => ⟨fun e he => by
        rcases ((hPout1_spec i).2.2.2.2.2.2.1 e).mp he with h1 | h2
        · exact (hPout1_spec i).2.2.1 e h1
        · exact Or.inr (hrailSub_Erect (kR i) (by dsimp [kR]; have := i.2; wr_omega) (by dsimp [kR]; wr_omega) e h2),
      fun e he => by
        rcases ((hPout2_spec i).2.2.2.2.2.2.1 e).mp he with h1 | h2
        · exact (hPout2_spec i).2.2.1 e h1
        · exact Or.inr (hrailSub_Erect (kL i) (by dsimp [kL]; wr_omega) (by dsimp [kL]; have := i.2; wr_omega) e h2)⟩
    hD_parts := fun i => ⟨fun v hv => ((hD1_props i).2.1 v).mp hv |>.imp (harc1_inC i v) (hPmid_sub_full i (kR i) v),
      fun v hv => ((hD2_props i).2.1 v).mp hv |>.imp (harc2_inC i v) (hPmid_sub_full i (kL i) v)⟩
    hD_enc := fun i => ⟨fun v hv => by
        rcases ((hD1_props i).2.1 v).mp hv with ha | hm
        · exact hCr_in_next i v (harc1_inC i v ha)
        · exact (hN.fullTrace_inner_mono arcChoice (Fin.mk_le_mk.mpr (by wr_omega))).1 (hPmid_I i (kR i) v hm),
      fun v hv => by
        rcases ((hD2_props i).2.1 v).mp hv with ha | hm
        · exact hCr_in_next i v (harc2_inC i v ha)
        · exact (hN.fullTrace_inner_mono arcChoice (Fin.mk_le_mk.mpr (by wr_omega))).1 (hPmid_I i (kL i) v hm)⟩
    hD_disj := fun i j hij => by
      have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hpair : ∀ (a b : Fin (3 * n + 2)), a.1 < b.1 →
          Disjoint {v | v ∈ (D1 a).verts} {v | v ∈ (D1 b).verts} ∧
          Disjoint {v | v ∈ (D2 a).verts} {v | v ∈ (D2 b).verts} := fun a b hab => by
        have hlt_r : ringAt a < ringAt b := Fin.mk_lt_mk.mpr (by wr_omega)
        have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt_r
        refine ⟨Set.disjoint_left.mpr fun v hva hvb => ?_, Set.disjoint_left.mpr fun v hva hvb => ?_⟩
        · rcases ((hD1_props b).2.1 v).mp hvb with hab' | hmb
          · exact Set.disjoint_left.mp hpart.1
              (((hD1_props a).2.1 v).mp hva |>.elim (fun ha => Or.inr (harc1_inC a v ha)) (fun hm => Or.inl (hPmid_I a (kR a) v hm)))
              (Or.inr (harc1_inC b v hab'))
          · exact Set.disjoint_left.mp (hfull_miss_D1 a (kR b) (by dsimp [kR]; wr_omega)) (hPmid_sub_full b (kR b) v hmb) hva
        · rcases ((hD2_props b).2.1 v).mp hvb with hab' | hmb
          · exact Set.disjoint_left.mp hpart.1
              (((hD2_props a).2.1 v).mp hva |>.elim (fun ha => Or.inr (harc2_inC a v ha)) (fun hm => Or.inl (hPmid_I a (kL a) v hm)))
              (Or.inr (harc2_inC b v hab'))
          · exact Set.disjoint_left.mp (hfull_miss_D2 a (kL b) (by dsimp [kL]; wr_omega)) (hPmid_sub_full b (kL b) v hmb) hva
      rcases lt_or_gt_of_ne hne_val with h | h
      · exact hpair i j h
      · exact ⟨(hpair j i h).1.symm, (hpair j i h).2.symm⟩
    hD12_disj := fun i j => by
      rw [Set.disjoint_left]; intro v hv1 hv2
      rcases ((hD1_props i).2.1 v).mp hv1 with ha1 | hm1
      · rcases ((hD2_props j).2.1 v).mp hv2 with ha2 | hm2
        · by_cases hij : i = j
          · subst hij
            obtain ⟨_, _, _, _, h1v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
            obtain ⟨_, _, _, _, h2v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
            obtain ⟨q1, _, h1a, h1b, hq1⟩ := (h1v v).mp ha1
            obtain ⟨q2, _, h2c, hq2⟩ := (h2v v).mp ha2
            have hqeq : q1 = q2 := (List.Nodup.getElem_inj_iff (List.nodup_rotate.mpr (hCori_cyc i).2.2.1)).mp (hq1.trans hq2.symm)
            have hx := hhi_lt i (idxX (kL i)) (idxX (kR i)) (Fin.mk_lt_mk.mpr (by dsimp [idxX, kL, kR]; have := i.2; wr_omega))
            have hy := hhi_lt i (idxY (kR i)) (idxY (kL i)) (Fin.mk_lt_mk.mpr (by dsimp [idxY, kL, kR]; have := i.2; wr_omega))
            have := hqX_hi i (kL i); have := hqX_lo i (kR i); have := hqY_hi i (kR i); have := hqY_lo i (kL i)
            rcases h2c with h2a | h2b <;> wr_omega
          · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
            · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by dsimp [ringAt]; wr_omega : (ringAt i).1 < (ringAt j).1))).1
                (Or.inr (harc1_inC i v ha1)) (Or.inr (harc2_inC j v ha2))
            · exact Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN (Fin.mk_lt_mk.mpr (by dsimp [ringAt]; wr_omega : (ringAt j).1 < (ringAt i).1))).1
                (Or.inr (harc2_inC j v ha2)) (Or.inr (harc1_inC i v ha1))
        · exact Set.disjoint_left.mp (hfull_miss_D1 i (kL j) (by dsimp [kL]; have := i.2; have := j.2; wr_omega))
            (hPmid_sub_full j (kL j) v hm2) hv1
      · exact Set.disjoint_left.mp (hfull_miss_D2 j (kR i) (by dsimp [kR]; have := i.2; have := j.2; wr_omega))
          (hPmid_sub_full i (kR i) v hm1) hv2
    hmid_D := fun m i =>
      ⟨hfull_miss_D1 i ⟨3 * n + 4 + m.1, by wr_omega⟩ (by dsimp only; have := m.2; have := i.2; wr_omega),
       hfull_miss_D2 i ⟨3 * n + 4 + m.1, by wr_omega⟩ (by dsimp only; have := m.2; have := i.2; wr_omega)⟩
    hmid_G := fun m =>
      let km : Fin (8 * n) := ⟨3 * n + 4 + m.1, by wr_omega⟩
      ⟨fun j => hgap_miss_full km (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
        (by have := hR_disj (idxG1 j) (idxX km) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; wr_omega); rwa [hR_G1, hR_X] at this)
        (by have := hR_disj (idxG1 j) (idxY km) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; wr_omega); rwa [hR_G1, hR_Y] at this),
       fun j => hgap_miss_full km (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
        (by have := hR_disj (idxG2 j) (idxX km) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; wr_omega); rwa [hR_G2, hR_X] at this)
        (by have := hR_disj (idxG2 j) (idxY km) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; wr_omega); rwa [hR_G2, hR_Y] at this)⟩
    hG1_trim := fun j => ⟨hfg1_Ω j, hfg1_Cg j, hfg1_pre j, hG1_out j, fun i => by
      have hmiss_R : Disjoint {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts} {v | v ∈ (Pmid i (kR i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kR i) (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
            (by have := hR_disj (idxG1 j) (idxX (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; wr_omega); rwa [hR_G1, hR_X] at this)
            (by have := hR_disj (idxG1 j) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; wr_omega); rwa [hR_G1, hR_Y] at this))
          (hPmid_sub_full i (kR i) v hvM) hvG
      have hmiss_L : Disjoint {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts} {v | v ∈ (Pmid i (kL i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kL i) (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
            (by have := hR_disj (idxG1 j) (idxX (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; wr_omega); rwa [hR_G1, hR_X] at this)
            (by have := hR_disj (idxG1 j) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; wr_omega); rwa [hR_G1, hR_Y] at this))
          (hPmid_sub_full i (kL i) v hvM) hvG
      have hV_iff : ∀ v, (v ∈ ((radG1 j).subpath 0 (fg1 j)).verts ∧ v ∈ (D1 i).verts) ↔
          (v ∈ (radG1 j).verts ∧ v ∈ (C (ringAt i)).verts) := fun v => by
        constructor
        · rintro ⟨hvP, hvD⟩
          rcases ((hD1_props i).2.1 v).mp hvD with ha | hm
          · exact ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, harc1_inC i v ha⟩
          · exact (Set.disjoint_left.mp hmiss_R hvP hm).elim
        · intro hRC
          have hvP := ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
          obtain ⟨q, hq_lo, hq_hi, hq_lt, hq_eq⟩ := (hcontact_iff i (idxG1 j) v).mp ⟨by rw [hR_G1]; exact hRC.1, hRC.2⟩
          obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
          have h1 := hhi_lt i (idxX (kR i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by wr_omega))
          have h2 := hhi_lt i (idxG1 j) (idxY (kR i)) (Fin.mk_lt_mk.mpr (by wr_omega))
          have := hqX_hi i (kR i); have := hqY_lo i (kR i)
          exact ⟨hvP, ((hD1_props i).2.1 v).mpr (Or.inl ((ha_v v).mpr ⟨q, by rwa [List.length_rotate] at hq_lt, by wr_omega, by wr_omega, hq_eq⟩))⟩
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ := rotArc_mod_fwd hL (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
      have horth := gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG1_out j)
        (hG1_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hV_iff v).trans ((hG1_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (fun e heD => by
          rcases ((hD1_props i).2.2 e).mp heD with ha | hm
          · exact Or.inl (harc1_eC i e ha)
          · exact Or.inr fun q heq => disjoint_paths_no_shared_edge (hG1_out j) (hPmid_path i (kR i)) hmiss_R hm q heq)
        (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hD1_props i).2.2 e).mpr (Or.inl he))
        (fun v hvP hvC => by
          have hvR := ((hG1_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
          obtain ⟨qu, hqu_lo, hqu_hi, hqu_lt, hqu_eq⟩ := (hcontact_iff i (idxG1 j) v).mp ⟨hR_G1 j ▸ hvR, hvC⟩
          have h1 := hhi_lt i (idxX (kR i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by wr_omega))
          have h2 := hhi_lt i (idxG1 j) (idxY (kR i)) (Fin.mk_lt_mk.mpr (by wr_omega))
          have := hqX_hi i (kR i); have := hqY_lo i (kR i)
          refine ⟨qu - qX i (kR i), by rw [hsteps_ar]; wr_omega, ?_⟩
          rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
          congr 1; rw [hmod_ar (qu - qX i (kR i)) (by wr_omega), show qX i (kR i) + (qu - qX i (kR i)) = qu by wr_omega])
      have hmiss2 : Disjoint {v | v ∈ ((radG1 j).subpath 0 (fg1 j)).verts} {v | v ∈ (D2 i).verts} :=
        Set.disjoint_left.mpr fun v hvP hvD2 => by
          rcases ((hD2_props i).2.1 v).mp hvD2 with ha2 | hm2
          · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (hfg1 j) v).mp hvP
            exact Set.disjoint_left.mp (harc2_miss i (idxG1 j) ⟨Fin.mk_lt_mk.mpr (by wr_omega), Fin.mk_lt_mk.mpr (by wr_omega)⟩) ha2 (by rw [hR_G1]; exact List.getElem_mem hqlt)
          · exact Set.disjoint_left.mp hmiss_L hvP hm2
      exact ⟨horth, hV_iff, hmiss2⟩⟩
    hG2_trim := fun j => ⟨hfg2_Ω j, hfg2_Cg j, hfg2_pre j, hG2_out j, fun i => by
      have hmiss_R : Disjoint {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts} {v | v ∈ (Pmid i (kR i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kR i) (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
            (by have := hR_disj (idxG2 j) (idxX (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; wr_omega); rwa [hR_G2, hR_X] at this)
            (by have := hR_disj (idxG2 j) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; wr_omega); rwa [hR_G2, hR_Y] at this))
          (hPmid_sub_full i (kR i) v hvM) hvG
      have hmiss_L : Disjoint {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts} {v | v ∈ (Pmid i (kL i)).verts} :=
        Set.disjoint_left.mpr fun v hvG hvM => Set.disjoint_left.mp
          (hgap_miss_full (kL i) (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
            (by have := hR_disj (idxG2 j) (idxX (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; wr_omega); rwa [hR_G2, hR_X] at this)
            (by have := hR_disj (idxG2 j) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; wr_omega); rwa [hR_G2, hR_Y] at this))
          (hPmid_sub_full i (kL i) v hvM) hvG
      have hV_iff : ∀ v, (v ∈ ((radG2 j).subpath 0 (fg2 j)).verts ∧ v ∈ (D2 i).verts) ↔
          (v ∈ (radG2 j).verts ∧ v ∈ (C (ringAt i)).verts) := fun v => by
        constructor
        · rintro ⟨hvP, hvD⟩
          rcases ((hD2_props i).2.1 v).mp hvD with ha | hm
          · exact ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, harc2_inC i v ha⟩
          · exact (Set.disjoint_left.mp hmiss_L hvP hm).elim
        · intro hRC
          have hvP := ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mpr hRC |>.1
          obtain ⟨q, hq_lo, _, hq_lt, hq_eq⟩ := (hcontact_iff i (idxG2 j) v).mp ⟨by rw [hR_G2]; exact hRC.1, hRC.2⟩
          obtain ⟨_, _, _, _, ha_v, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
          have h1 := hhi_lt i (idxY (kL i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by wr_omega))
          have := hqY_hi i (kL i)
          exact ⟨hvP, ((hD2_props i).2.1 v).mpr (Or.inl ((ha_v v).mpr ⟨q, by rwa [List.length_rotate] at hq_lt, Or.inl (by wr_omega), hq_eq⟩))⟩
      have hL := (hCori_cyc i).1
      obtain ⟨hne_ar, hsteps_ar, hmod_ar⟩ := rotArc_mod_wrap hL (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
      have horth := gapRadial_orth_to_arcCycle (hCori_cyc i) (hCori_edges_iff i) (hG2_out j)
        (hG2_rings j (ringAt i) (hring_gt i)).1
        (fun v => (hV_iff v).trans ((hG2_rings j (ringAt i) (hring_gt i)).2 v).symm)
        (fun e heD => by
          rcases ((hD2_props i).2.2 e).mp heD with ha | hm
          · exact Or.inl (harc2_eC i e ha)
          · exact Or.inr fun q heq => disjoint_paths_no_shared_edge (hG2_out j) (hPmid_path i (kL i)) hmiss_L hm q heq)
        (Nat.mod_lt _ hL) (Nat.mod_lt _ hL) hne_ar
        (fun e he => ((hD2_props i).2.2 e).mpr (Or.inl he))
        (fun v hvP hvC => by
          have hvR := ((hG2_rings j (ringAt i) (hring_gt i)).2 v).mp ⟨hvP, hvC⟩ |>.1
          obtain ⟨qu, hqu_lo, _, hqu_lt, hqu_eq⟩ := (hcontact_iff i (idxG2 j) v).mp ⟨hR_G2 j ▸ hvR, hvC⟩
          have hqu_ltL : qu < (Cori i).verts.length := by rwa [List.length_rotate] at hqu_lt
          have h1 := hhi_lt i (idxY (kL i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by wr_omega))
          have := hqY_hi i (kL i)
          refine ⟨qu - qY i (kL i), by rw [hsteps_ar]; wr_omega, ?_⟩
          rw [← hqu_eq, List.getElem_rotate, Nat.add_comm qu (rot i)]
          congr 1; rw [hmod_ar (qu - qY i (kL i)) (by wr_omega), show qY i (kL i) + (qu - qY i (kL i)) = qu by wr_omega, Nat.mod_eq_of_lt hqu_ltL])
      have hmiss1 : Disjoint {v | v ∈ ((radG2 j).subpath 0 (fg2 j)).verts} {v | v ∈ (D1 i).verts} :=
        Set.disjoint_left.mpr fun v hvP hvD1 => by
          rcases ((hD1_props i).2.1 v).mp hvD1 with ha1 | hm1
          · obtain ⟨q, _, _, hqlt, rfl⟩ := (Path.mem_subpath_verts_iff (Nat.zero_le _) (hfg2 j) v).mp hvP
            exact Set.disjoint_left.mp (harc1_miss i (idxG2 j) (Or.inr (Fin.mk_lt_mk.mpr (by wr_omega)))) ha1 (by rw [hR_G2]; exact List.getElem_mem hqlt)
          · exact Set.disjoint_left.mp hmiss_R hvP hm1
      exact ⟨horth, hV_iff, hmiss1⟩⟩
    Pout1 := Pout1, Pout2 := Pout2
    hPout1 := fun i => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hPout1_spec i
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun w hw => ?_, h10⟩
      refine (gap_sublist_arcFwd_m (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i)) R_all (lo i) (hi i)
        (hhi_lt i) (hcontact_iff i) idxG1 (fun _ _ h => Fin.mk_lt_mk.mpr (by wr_omega))
        (fun j => lt_of_le_of_lt (hqX_hi i (kR i)) (hhi_lt i (idxX (kR i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by wr_omega))))
        (fun j => lt_of_lt_of_le (hhi_lt i (idxG1 j) (idxY (kR i)) (Fin.mk_lt_mk.mpr (by wr_omega))) (hqY_lo i (kR i)))
        w (fun j => by
          rcases ((hD1_props i).2.1 (w j)).mp (hw j).2 with ha | hm
          · rw [hR_G1]; exact ((hG1_rings j (ringAt i) (hring_gt i)).2 (w j)).mp ⟨(hw j).1, harc1_inC i _ ha⟩
          · exfalso
            exact Set.disjoint_left.mp (hgap_miss_full (kR i) (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
              (by have := hR_disj (idxG1 j) (idxX (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; wr_omega); rwa [hR_G1, hR_X] at this)
              (by have := hR_disj (idxG1 j) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; wr_omega); rwa [hR_G1, hR_Y] at this))
              (hPmid_sub_full i (kR i) _ hm) (hw j).1)).trans h9
    hPout2 := fun i => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hPout2_spec i
      refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun w hw => ?_, h10⟩
      refine (List.reverse_sublist.mpr (gap_sublist_arcWrap_m (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i)) R_all (lo i) (hi i)
        (hhi_lt i) (hcontact_iff i) idxG2 (fun _ _ h => Fin.mk_lt_mk.mpr (by wr_omega))
        (fun j => lt_of_le_of_lt (hqY_hi i (kL i)) (hhi_lt i (idxY (kL i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by wr_omega))))
        w (fun j => by
          rcases ((hD2_props i).2.1 (w j)).mp (hw j).2 with ha | hm
          · rw [hR_G2]; exact ((hG2_rings j (ringAt i) (hring_gt i)).2 (w j)).mp ⟨(hw j).1, harc2_inC i _ ha⟩
          · exfalso
            exact Set.disjoint_left.mp (hgap_miss_full (kL i) (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
              (by have := hR_disj (idxG2 j) (idxX (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; wr_omega); rwa [hR_G2, hR_X] at this)
              (by have := hR_disj (idxG2 j) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; wr_omega); rwa [hR_G2, hR_Y] at this))
              (hPmid_sub_full i (kL i) _ hm) (hw j).1))).trans h9
    hfull_miss1 := hfull_miss_D1
    hfull_miss2 := hfull_miss_D2
    hD_miss_next := fun i =>
      let r_next : Fin s := ⟨g.1 + 2 + i.1, by have := i.2; wr_omega⟩
      have hlt : ringAt i < r_next := Fin.mk_lt_mk.mpr (by wr_omega)
      have hpart := T.lemma_10_3_part1 hR hCyl arcChoice hN hlt
      ⟨Set.disjoint_left.mpr fun v hvD hvC =>
          Set.disjoint_left.mp hpart.1 (((hD1_props i).2.1 v).mp hvD |>.elim (fun ha => Or.inr (harc1_inC i v ha)) (fun hm => Or.inl (hPmid_I i (kR i) v hm))) (Or.inr hvC),
       Set.disjoint_left.mpr fun v hvD hvC =>
          Set.disjoint_left.mp hpart.1 (((hD2_props i).2.1 v).mp hvD |>.elim (fun ha => Or.inr (harc2_inC i v ha)) (fun hm => Or.inl (hPmid_I i (kL i) v hm))) (Or.inr hvC)⟩ }, fun i => by
    refine ⟨(hD_det i).1, (hD_det i).2, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨_, ha_len2, _, ha_l, _, _⟩ := rotArcFwd_props (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i))
      have hsubD1 : (arc1 i).verts.Sublist (D1 i).verts :=
        first_sublist_glueTwo ha_len2
          (by change 2 ≤ (Pmid i (kR i)).verts.reverse.length; rw [List.length_reverse]; exact hPmid_len2 i (kR i))
          (by rw [ha_l, hqY_eq i (kR i), Path.reverse_first (hPmid_path i (kR i)).1, hPmid_l i (kR i)])
      exact (gap_sublist_arcFwd_m (hCori_cyc i) (rot i) (hqXY_lt i (kR i)) (hqY_ltL i (kR i)) R_all (lo i) (hi i)
        (hhi_lt i) (hcontact_iff i) idxG1 (fun _ _ h => Fin.mk_lt_mk.mpr (by wr_omega))
        (fun j => lt_of_le_of_lt (hqX_hi i (kR i)) (hhi_lt i (idxX (kR i)) (idxG1 j) (Fin.mk_lt_mk.mpr (by wr_omega))))
        (fun j => lt_of_lt_of_le (hhi_lt i (idxG1 j) (idxY (kR i)) (Fin.mk_lt_mk.mpr (by wr_omega))) (hqY_lo i (kR i)))
        w (fun j => by
          rcases ((hD1_props i).2.1 (w j)).mp (hw j).2 with ha | hm
          · rw [hR_G1]; exact ((hG1_rings j (ringAt i) (hring_gt i)).2 (w j)).mp ⟨(hw j).1, harc1_inC i _ ha⟩
          · exfalso
            exact Set.disjoint_left.mp (hgap_miss_full (kR i) (radG1 j) (fg1 j) (hfg1 j) (hG1_out j)
              (by have := hR_disj (idxG1 j) (idxX (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxX] at this; wr_omega); rwa [hR_G1, hR_X] at this)
              (by have := hR_disj (idxG1 j) (idxY (kR i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG1, idxY] at this; wr_omega); rwa [hR_G1, hR_Y] at this))
              (hPmid_sub_full i (kR i) _ hm) (hw j).1)).trans hsubD1
    · obtain ⟨_, ha_len2, _, ha_l, _, _⟩ := rotArcWrap_props (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i))
      have hsubD2 : (arc2 i).verts.Sublist (D2 i).verts :=
        first_sublist_glueTwo ha_len2 (hPmid_len2 i (kL i)) (by rw [ha_l, hqX_eq i (kL i), hPmid_f i (kL i)])
      exact (gap_sublist_arcWrap_m (hCori_cyc i) (rot i) (hqXY_lt i (kL i)) (hqY_ltL i (kL i)) R_all (lo i) (hi i)
        (hhi_lt i) (hcontact_iff i) idxG2 (fun _ _ h => Fin.mk_lt_mk.mpr (by wr_omega))
        (fun j => lt_of_le_of_lt (hqY_hi i (kL i)) (hhi_lt i (idxY (kL i)) (idxG2 j) (Fin.mk_lt_mk.mpr (by wr_omega))))
        w (fun j => by
          rcases ((hD2_props i).2.1 (w j)).mp (hw j).2 with ha | hm
          · rw [hR_G2]; exact ((hG2_rings j (ringAt i) (hring_gt i)).2 (w j)).mp ⟨(hw j).1, harc2_inC i _ ha⟩
          · exfalso
            exact Set.disjoint_left.mp (hgap_miss_full (kL i) (radG2 j) (fg2 j) (hfg2 j) (hG2_out j)
              (by have := hR_disj (idxG2 j) (idxX (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxX] at this; wr_omega); rwa [hR_G2, hR_X] at this)
              (by have := hR_disj (idxG2 j) (idxY (kL i)) (by intro h; have := congrArg Fin.val h; dsimp [idxG2, idxY] at this; wr_omega); rwa [hR_G2, hR_Y] at this))
              (hPmid_sub_full i (kL i) _ hm) (hw j).1)).trans hsubD2⟩

end

end MinorDecomp
