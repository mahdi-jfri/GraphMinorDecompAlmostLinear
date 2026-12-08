module

public import MinorDecomp.Wall.CrosscapJumpElim
public import MinorDecomp.Wall.CrosscapBlockSubtrans
import MinorDecomp.Wall.CrosscapFlipCylinder
import MinorDecomp.Wall.CrosscapNonFlatDetours
import MinorDecomp.Wall.NonFlatRawCross
import Mathlib.Data.List.GetD
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions: non-flat isolated blocks

Combines the flip-cylinder raw crossing pair (`cc_flipCylinder_raw_cross` in
`CrosscapFlipCylinder.lean`) with the 30 pairwise vertex-disjoint detours
(`cc_nonFlat_detour_package` in `CrosscapNonFlatDetours.lean`), applying 30 single-vertex
detour replacements (`reroute_one_bad_arc` in `NonFlatRawCross.lean`) to eliminate the 30
dummy rung vertices `S.graph.n + m` and `S.graph.n + 16 + m` (`m : Fin 15`) and obtain two
vertex-disjoint crossing paths `X1, X2` in `S.graph.adj` staying inside `CI_{15}` and within
columns `[sk + 1 .. sk + w' + 37]`.
-/

namespace MinorDecomp

namespace Wall

public section

/-- **Case 2 of `[GSW, Lemma 7.1]` for crosscap transactions:**
If a clean block `[sk .. sk + w' + 39]` avoiding `𝒴` (`L = sk + 20`, `Rf = sk + 20 + w' - 1`,
`w' ≥ 2`, `18 ≤ s`) has its inner crosscap subtransaction `Q` **isolated** and **not flat** on
`XQ ++ YQ.reverse` in `SZ := deleteVertsSociety S Z`, then there exist two vertex-disjoint simple
paths `X1, X2 ⊆ CI_{15}` in `S.graph.adj` linking `(pO (L - 3))[xLo 15] ↔ (pO (Rf + 2))[yHi 15]`
and `(pO (Rf + 2))[xLo 15] ↔ (pO (L - 3))[yHi 15]` whose vertices all lie in
`(stripSubgraph SZ Q XQ YQ).verts`, on `D.pO col` (`sk + 1 ≤ col ≤ sk + w' + 37`), or on the
`[sk + 1 .. sk + w' + 37]` sub-arcs of `C 1 .. C 15`. -/
theorem CrosscapOrthTransData.non_flat_isolated_block_cross {S : Society} {R : Rendition}
    {T : TracedMap S R} (hS : S.IsValid) {hR : R.IsRendition S} (hCyl : R.IsCylindrical)
    {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} (hs18 : 18 ≤ s) {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (hP : IsCrosscapWithSegments S P X Y)
    (D : CrosscapOrthTransData T hR arcChoice hs hN P X Y w)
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
    (hQ_cc : IsCrosscapWithSegments (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hIso : IsIsolatedTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩))
    (hnotFlat : ¬ IsFlatTransaction (deleteVertsSociety S Z) Q
      (D.subBankX ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩)
      (D.subBankY ⟨sk + 20, by omega⟩ ⟨sk + 20 + w' - 1, by omega⟩).reverse) :
    let r15 : Fin s := ⟨15, by omega⟩
    let CI15 := T.closedInnerSubgraph arcChoice
      (T.fullTrace hR (hN.grounded r15) (hN.avoids_center r15)) (C r15)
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
        (∃ col : Fin w, sk + 1 ≤ col.1 ∧ col.1 ≤ sk + w' + 37 ∧ v ∈ (D.pO col).verts) ∨
        (∃ (m : Fin 15),
          let r : Fin s := ⟨m.1 + 1, by omega⟩
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cLo r ⟨sk + 1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + w' + 37, by omega⟩) ∨
             (D.cLo r ⟨w + (sk + 1), by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + (sk + w' + 37), by omega⟩)))) := by
  classical
  intro r15 CI15 colL0 colR0 SZ XQ YQ
  have hw2 : 2 ≤ w := by omega
  let colCutL : Fin w := ⟨sk + 16, by omega⟩
  let colCutR : Fin w := ⟨sk + 20 + w' + 2, by omega⟩
  let ringOf : Fin 15 → Fin s := fun m => ⟨m.1 + 1, by omega⟩
  let colL : Fin 15 → Fin w := fun m => ⟨sk + 15 - m.1, by omega⟩
  let colR : Fin 15 → Fin w := fun m => ⟨sk + 20 + w' + 3 + m.1, by omega⟩
  let uL (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_X hS hCyl hw2 hP D r colCutL]'(
      (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
  let vL (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[cc_maxNodeIdx_Y hS hCyl hw2 hP D r colCutL]'(
      (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL).2.2.1.choose)
  let uR (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_X hS hCyl hw2 hP D r colCutR]'(
      (cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
  let vR (m : Fin 15) : ℕ :=
    let r := ringOf m
    ((D.ringCyc r).verts.rotate (D.rot r))[cc_minNodeIdx_Y hS hCyl hw2 hP D r colCutR]'(
      (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR).2.2.1.choose)
  let Gc := ccFlipCombGraph S uL vL uR vR
  -- Step 1: Raw crossing pair `(A₀_0, A₁_0)` in `Gc` from the flip-cylinder:
  obtain ⟨A₀_0, A₁_0, hA0_sp, hA1_sp, hA01_disj, hA0_h, hA0_t, hA1_h, hA1_t, hA01_cls⟩ :=
    cc_flipCylinder_raw_cross hS hCyl hs18 hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean
      hQ_len hQ_props hQ_cc hIso hnotFlat
  -- Step 2: 30 pairwise vertex-disjoint detours `DetL 0..14, DetR 0..14` in `S.graph.adj`:
  obtain ⟨hCI_sub15, _, DetL, DetR, hDetL, hDetR, hDetL_disj, hDetR_disj, hDetLR_disj⟩ :=
    cc_nonFlat_detour_package hS hCyl (by omega) hP D hZ_CI0 hpO_noZ hw' hsk_hi hclean
      hQ_len hQ_props hQ_cc hIso
  -- Index the 30 detours and dummy vertices uniformly by `k : Fin 30`:
  let bad (k : Fin 30) : ℕ :=
    if h : k.1 < 15 then S.graph.n + k.1 else S.graph.n + 16 + (k.1 - 15)
  let uEnd (k : Fin 30) : ℕ :=
    if h : k.1 < 15 then uL ⟨k.1, h⟩ else uR ⟨k.1 - 15, by omega⟩
  let vEnd (k : Fin 30) : ℕ :=
    if h : k.1 < 15 then vL ⟨k.1, h⟩ else vR ⟨k.1 - 15, by omega⟩
  let Det (k : Fin 30) : List ℕ :=
    if h : k.1 < 15 then DetL ⟨k.1, h⟩ else DetR ⟨k.1 - 15, by omega⟩
  have hDet_sp_S : ∀ k : Fin 30, IsSimplePath S.graph.adj (Det k) := fun k => by
    dsimp only [Det]; split_ifs with h
    · exact (hDetL ⟨k.1, h⟩).1
    · exact (hDetR ⟨k.1 - 15, by omega⟩).1
  have hDet_sp_Gc : ∀ k : Fin 30, IsSimplePath Gc (Det k) := fun k => by
    have hsp := hDet_sp_S k
    exact ⟨hsp.1, hsp.2.1, fun i hi => Or.inl (hsp.2.2 i hi)⟩
  have hDet_ends : ∀ k : Fin 30, (Det k).head? = some (uEnd k) ∧ (Det k).getLast? = some (vEnd k) := fun k => by
    dsimp only [Det, uEnd, vEnd]; split_ifs with h
    · exact ⟨(hDetL ⟨k.1, h⟩).2.1, (hDetL ⟨k.1, h⟩).2.2.1⟩
    · exact ⟨(hDetR ⟨k.1 - 15, by omega⟩).2.1, (hDetR ⟨k.1 - 15, by omega⟩).2.2.1⟩
  have hDet_CI15_lt : ∀ k : Fin 30, ∀ v ∈ Det k, v ∈ CI15.verts ∧ v < S.graph.n := fun k v hv => by
    dsimp only [Det] at hv; split_ifs at hv with h
    · have h1 := (hDetL ⟨k.1, h⟩).2.2.2.1 v hv
      exact ⟨hCI_sub15 (ringOf ⟨k.1, h⟩) (by dsimp only [ringOf]; omega) h1.1, h1.2⟩
    · have h1 := (hDetR ⟨k.1 - 15, by omega⟩).2.2.2.1 v hv
      exact ⟨hCI_sub15 (ringOf ⟨k.1 - 15, by omega⟩) (by dsimp only [ringOf]; omega) h1.1, h1.2⟩
  have hDet_disj : ∀ k₁ k₂ : Fin 30, k₁ ≠ k₂ → ∀ v ∈ Det k₁, v ∉ Det k₂ := by
    intro k₁ k₂ hne v hv1 hv2
    dsimp only [Det] at hv1 hv2
    by_cases h1 : k₁.1 < 15 <;> by_cases h2 : k₂.1 < 15 <;>
      simp only [h1, h2, ↓reduceDIte] at hv1 hv2
    · exact hDetL_disj ⟨k₁.1, h1⟩ ⟨k₂.1, h2⟩ (fun h => hne (Fin.ext (by have := congrArg Fin.val h; exact this))) v hv1 hv2
    · exact hDetLR_disj ⟨k₁.1, h1⟩ ⟨k₂.1 - 15, by omega⟩ v hv1 hv2
    · exact hDetLR_disj ⟨k₂.1, h2⟩ ⟨k₁.1 - 15, by omega⟩ v hv2 hv1
    · exact hDetR_disj ⟨k₁.1 - 15, by omega⟩ ⟨k₂.1 - 15, by omega⟩
        (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))) v hv1 hv2
  have huEnd_lt : ∀ k : Fin 30, uEnd k < S.graph.n := fun k => by
    have hne := (hDet_sp_S k).1
    have hh := (hDet_ends k).1
    rw [List.head?_eq_some_head hne] at hh
    exact (hDet_CI15_lt k (uEnd k) (Option.some.inj hh ▸ List.head_mem hne)).2
  have hvEnd_lt : ∀ k : Fin 30, vEnd k < S.graph.n := fun k => by
    have hne := (hDet_sp_S k).1
    have ht := (hDet_ends k).2
    rw [List.getLast?_eq_getLast_of_ne_nil hne] at ht
    exact (hDet_CI15_lt k (vEnd k) (Option.some.inj ht ▸ List.getLast_mem hne)).2
  have huv_ne : ∀ k : Fin 30, uEnd k ≠ vEnd k := fun k h => by
    dsimp only [uEnd, vEnd] at h; split_ifs at h with hk
    · let r := ringOf ⟨k.1, hk⟩
      have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
      have h1 := cc_maxNodeIdx_X_spec hS hCyl hw2 hP D r colCutL
      have h2 := cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D r colCutL
      have hst := D.hc_strict r (show (⟨colCutL.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutL.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := colCutL.2; omega))
      have heq := (hnd.getElem_inj_iff).mp h
      dsimp only [r] at h1 h2 hst; omega
    · let r := ringOf ⟨k.1 - 15, by omega⟩
      have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
      have h1 := cc_minNodeIdx_X_spec hS hCyl hw2 hP D r colCutR
      have h2 := cc_minNodeIdx_Y_spec hS hCyl hw2 hP D r colCutR
      have hst := D.hc_strict r (show (⟨colCutR.1, by omega⟩ : Fin (2 * w)) < ⟨w + colCutR.1, by omega⟩ from
        Fin.mk_lt_mk.mpr (by have := colCutR.2; omega))
      have heq := (hnd.getElem_inj_iff).mp h
      dsimp only [r] at h1 h2 hst; omega
  have hbad_ge : ∀ k : Fin 30, S.graph.n ≤ bad k := fun k => by
    dsimp only [bad]; split_ifs <;> omega
  -- In `Gc`, the ONLY neighbors of `bad k` are `uEnd k` and `vEnd k`!
  have hbad_adj : ∀ (k : Fin 30) (y : ℕ), Gc.Adj (bad k) y → y = uEnd k ∨ y = vEnd k := by
    intro k y hadj
    rcases hadj with hS_adj | ⟨_, hrel | hrel⟩
    · rcases hS_adj with ⟨_, e, he, hjo⟩
      have hlt := hS.1 e he
      have hge := hbad_ge k
      rcases hjo with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact absurd (h1 ▸ hlt.1) (by omega); exact absurd (h2 ▸ hlt.2) (by omega)]
    · rcases hrel with ⟨m, ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · have hlt : vL m < S.graph.n := by
          have hne := (hDetL m).1.1; have ht := (hDetL m).2.2.1
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at ht
          have hm : vL m ∈ DetL m := by
            have h1 : (DetL m).getLast hne = vL m := Option.some.inj ht
            rw [← h1]; exact List.getLast_mem hne
          exact ((hDetL m).2.2.2.1 (vL m) hm).2
        have := hbad_ge k; omega
      · dsimp only [bad, uEnd] at ha ⊢
        split_ifs at ha ⊢ with hk
        · have hm : m = ⟨k.1, hk⟩ := Fin.ext (by dsimp only; omega)
          exact Or.inl (hb.trans (congrArg uL hm))
        · have := m.2; omega
      · have hlt : uR m < S.graph.n := by
          have hne := (hDetR m).1.1; have hh := (hDetR m).2.1
          rw [List.head?_eq_some_head hne] at hh
          have hm : uR m ∈ DetR m := by
            have h1 : (DetR m).head hne = uR m := Option.some.inj hh
            rw [← h1]; exact List.head_mem hne
          exact ((hDetR m).2.2.2.1 (uR m) hm).2
        have := hbad_ge k; omega
      · dsimp only [bad, vEnd] at ha ⊢
        split_ifs at ha ⊢ with hk
        · have := m.2; omega
        · have hm : m = ⟨k.1 - 15, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact Or.inr (hb.trans (congrArg vR hm))
    · rcases hrel with ⟨m, ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · dsimp only [bad, vEnd] at hb ⊢
        split_ifs at hb ⊢ with hk
        · have hm : m = ⟨k.1, hk⟩ := Fin.ext (by dsimp only; omega)
          exact Or.inr (ha.trans (congrArg vL hm))
        · have := m.2; omega
      · have hlt : uL m < S.graph.n := by
          have hne := (hDetL m).1.1; have hh := (hDetL m).2.1
          rw [List.head?_eq_some_head hne] at hh
          have hm : uL m ∈ DetL m := by
            have h1 : (DetL m).head hne = uL m := Option.some.inj hh
            rw [← h1]; exact List.head_mem hne
          exact ((hDetL m).2.2.2.1 (uL m) hm).2
        have := hbad_ge k; omega
      · dsimp only [bad, uEnd] at hb ⊢
        split_ifs at hb ⊢ with hk
        · have := m.2; omega
        · have hm : m = ⟨k.1 - 15, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact Or.inl (ha.trans (congrArg uR hm))
      · have hlt : vR m < S.graph.n := by
          have hne := (hDetR m).1.1; have ht := (hDetR m).2.2.1
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at ht
          have hm : vR m ∈ DetR m := by
            have h1 : (DetR m).getLast hne = vR m := Option.some.inj ht
            rw [← h1]; exact List.getLast_mem hne
          exact ((hDetR m).2.2.2.1 (vR m) hm).2
        have := hbad_ge k; omega
  -- `pathInner (Det k)` misses `A₀_0` and `A₁_0`:
  have hDet_in_miss_init : ∀ (k : Fin 30) (x : ℕ), x ∈ pathInner (Det k) → x ∉ A₀_0 ∧ x ∉ A₁_0 := by
    intro k x hx
    have hx_lt : x < S.graph.n := by
      have hsub : pathInner (Det k) ⊆ Det k := fun y hy =>
        List.mem_of_mem_tail (List.mem_of_mem_dropLast hy)
      exact (hDet_CI15_lt k x (hsub hx)).2
    have hmiss : x ∉ (stripSubgraph SZ Q XQ YQ).verts ∧
        (∀ i : Fin 5, x ∉ (D.pO (cc_flipRadCol sk w' hsk_hi i)).verts) ∧
        (∀ (r' : Fin s) (_hr' : 0 < r'.1) (t : ℕ) (ht : t < ((D.ringCyc r').verts.rotate (D.rot r')).length),
          ((D.ringCyc r').verts.rotate (D.rot r'))[t]'ht = x →
          ¬ (cc_maxNodeIdx_X hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_X hS hCyl hw2 hP D r' colCutR) ∧
          ¬ (cc_maxNodeIdx_Y hS hCyl hw2 hP D r' colCutL ≤ t ∧ t ≤ cc_minNodeIdx_Y hS hCyl hw2 hP D r' colCutR)) := by
      dsimp only [Det] at hx; split_ifs at hx with hk
      · exact (hDetL ⟨k.1, hk⟩).2.2.2.2.2 x hx
      · exact (hDetR ⟨k.1 - 15, by omega⟩).2.2.2.2.2 x hx
    have hnot_or : ¬ (x ∈ A₀_0 ∨ x ∈ A₁_0) := fun hor => by
      rcases hA01_cls x hor with ⟨_, _, hst | ⟨i, hrad⟩ | ⟨m, t, ht, hgt, hX | hY⟩⟩ | ⟨m, rfl | rfl⟩
      · exact hmiss.1 hst
      · exact hmiss.2.1 i hrad
      · exact (hmiss.2.2 (ringOf m) (by dsimp only [ringOf]; omega) t ht hgt).1 hX
      · exact (hmiss.2.2 (ringOf m) (by dsimp only [ringOf]; omega) t ht hgt).2 hY
      · omega
      · omega
    exact ⟨fun h => hnot_or (Or.inl h), fun h => hnot_or (Or.inr h)⟩
  -- Step 3: Eliminate `bad 0, ..., bad 29` one by one using `reroute_one_bad_arc`:
  have hElim : ∀ n ≤ 30,
      ∃ A₀ A₁ : List ℕ,
        IsSimplePath Gc A₀ ∧ IsSimplePath Gc A₁ ∧ (∀ v ∈ A₀, v ∉ A₁) ∧
        A₀.head? = A₀_0.head? ∧ A₀.getLast? = A₀_0.getLast? ∧
        A₁.head? = A₁_0.head? ∧ A₁.getLast? = A₁_0.getLast? ∧
        (∀ v, (v ∈ A₀ ∨ v ∈ A₁) →
          ((v ∈ A₀_0 ∨ v ∈ A₁_0) ∧ ∀ j : Fin 30, j.1 < n → v ≠ bad j) ∨
          ∃ j : Fin 30, j.1 < n ∧ v ∈ Det j) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨A₀_0, A₁_0, hA0_sp, hA1_sp, hA01_disj, rfl, rfl, rfl, rfl,
        fun v hv => Or.inl ⟨hv, fun j hj => by omega⟩⟩
    | succ n ih =>
      intro hn30
      obtain ⟨A₀, A₁, h0p, h1p, h01d, h0h, h0t, h1h, h1t, hcls⟩ := ih (by omega)
      let k : Fin 30 := ⟨n, by omega⟩
      have hA0_ends_nb : (∀ x, A₀.head? = some x → x ∉ ({bad k} : Set ℕ)) ∧
          (∀ x, A₀.getLast? = some x → x ∉ ({bad k} : Set ℕ)) := by
        constructor
        · intro x hx hxb
          rw [h0h, hA0_h] at hx
          have hxe := Option.some.inj hx.symm
          have hlt : x < S.graph.n := hxe ▸ (D.hpO_path colL0).1.2.2.2.1 _ (List.getElem_mem _)
          have := hbad_ge k; simp only [Set.mem_singleton_iff] at hxb; omega
        · intro x hx hxb
          rw [h0t, hA0_t] at hx
          have hxe := Option.some.inj hx.symm
          have hlt : x < S.graph.n := hxe ▸ (D.hpO_path colR0).1.2.2.2.1 _ (List.getElem_mem _)
          have := hbad_ge k; simp only [Set.mem_singleton_iff] at hxb; omega
      have hA1_ends_nb : (∀ x, A₁.head? = some x → x ∉ ({bad k} : Set ℕ)) ∧
          (∀ x, A₁.getLast? = some x → x ∉ ({bad k} : Set ℕ)) := by
        constructor
        · intro x hx hxb
          rw [h1h, hA1_h] at hx
          have hxe := Option.some.inj hx.symm
          have hlt : x < S.graph.n := hxe ▸ (D.hpO_path colR0).1.2.2.2.1 _ (List.getElem_mem _)
          have := hbad_ge k; simp only [Set.mem_singleton_iff] at hxb; omega
        · intro x hx hxb
          rw [h1t, hA1_t] at hx
          have hxe := Option.some.inj hx.symm
          have hlt : x < S.graph.n := hxe ▸ (D.hpO_path colL0).1.2.2.2.1 _ (List.getElem_mem _)
          have := hbad_ge k; simp only [Set.mem_singleton_iff] at hxb; omega
      have hiso_path : ∀ (A : List ℕ), IsSimplePath Gc A →
          ∀ i (hi : i + 1 < A.length),
            (A[i]'(by omega) ∈ ({bad k} : Set ℕ) → A[i + 1]'hi ∉ ({bad k} : Set ℕ) →
              A[i + 1]'hi = uEnd k ∨ A[i + 1]'hi = vEnd k) ∧
            (A[i]'(by omega) ∉ ({bad k} : Set ℕ) → A[i + 1]'hi ∈ ({bad k} : Set ℕ) →
              A[i]'(by omega) = uEnd k ∨ A[i]'(by omega) = vEnd k) := fun A hAp i hi => by
        simp only [Set.mem_singleton_iff]
        exact ⟨fun h1 _ => hbad_adj k _ (h1 ▸ hAp.2.2 i hi),
               fun _ h2 => hbad_adj k _ (h2 ▸ (hAp.2.2 i hi).symm)⟩
      have hDet_in_disj : ∀ x ∈ pathInner (Det k),
          (x ∈ A₀ → x ∈ ({bad k} : Set ℕ)) ∧ (x ∈ A₁ → x ∈ ({bad k} : Set ℕ)) := by
        intro x hx
        have hx_sub : x ∈ Det k := List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)
        have hnot_or : ¬ (x ∈ A₀ ∨ x ∈ A₁) := fun hor => by
          rcases hcls x hor with ⟨hor0, _⟩ | ⟨j, hj, hxj⟩
          · rcases hor0 with h0 | h1
            · exact (hDet_in_miss_init k x hx).1 h0
            · exact (hDet_in_miss_init k x hx).2 h1
          · exact hDet_disj k j (fun h => by have := congrArg Fin.val h; dsimp only [k] at this; omega) x hx_sub hxj
        exact ⟨fun h => (hnot_or (Or.inl h)).elim, fun h => (hnot_or (Or.inr h)).elim⟩
      obtain ⟨A₀', A₁', h0'p, h1'p, h01'd, h0'h, h0't, h1'h, h1't, h0'sub, h1'sub, _, _⟩ :=
        reroute_one_bad_arc h0p h1p h01d (hDet_sp_Gc k) (hDet_ends k).1 (hDet_ends k).2
          (huv_ne k) (fun h => by have := huEnd_lt k; have := hbad_ge k; simp only [Set.mem_singleton_iff] at h; omega)
          (fun h => by have := hvEnd_lt k; have := hbad_ge k; simp only [Set.mem_singleton_iff] at h; omega)
          hA0_ends_nb hA1_ends_nb (hiso_path A₀ h0p) (hiso_path A₁ h1p) hDet_in_disj
      refine ⟨A₀', A₁', h0'p, h1'p, h01'd, h0'h.trans h0h, h0't.trans h0t, h1'h.trans h1h, h1't.trans h1t, ?_⟩
      intro v hv
      have hstep : ((v ∈ A₀ ∨ v ∈ A₁) ∧ v ≠ bad k) ∨ v ∈ Det k := by
        rcases hv with h0 | h1
        · rcases h0'sub v h0 with ⟨hv0, hnb⟩ | hdet
          · exact Or.inl ⟨Or.inl hv0, by simpa only [Set.mem_singleton_iff] using hnb⟩
          · exact Or.inr hdet
        · rcases h1'sub v h1 with ⟨hv1, hnb⟩ | hdet
          · exact Or.inl ⟨Or.inr hv1, by simpa only [Set.mem_singleton_iff] using hnb⟩
          · exact Or.inr hdet
      rcases hstep with ⟨hv_old, hne_k⟩ | hdet
      · rcases hcls v hv_old with ⟨hor0, hnb_lt⟩ | ⟨j, hj, hdet_j⟩
        · left; refine ⟨hor0, fun j hj => ?_⟩
          by_cases hjn : j.1 < n
          · exact hnb_lt j hjn
          · have hjk : j = k := Fin.ext (by dsimp only [k]; omega)
            exact hjk ▸ hne_k
        · exact Or.inr ⟨j, by omega, hdet_j⟩
      · exact Or.inr ⟨k, by dsimp only [k]; omega, hdet⟩
  -- Step 4: Extract `X1, X2` at `n = 30`, upgrade to `S.graph.adj`, and classify vertices!
  obtain ⟨X1, X2, hX1_Gc, hX2_Gc, hX12_disj, hX1_h, hX1_t, hX2_h, hX2_t, hX12_cls⟩ := hElim 30 le_rfl
  have hX12_all : ∀ v, (v ∈ X1 ∨ v ∈ X2) →
      v < S.graph.n ∧ v ∈ CI15.verts ∧
      (v ∈ (stripSubgraph SZ Q XQ YQ).verts ∨
        (∃ col : Fin w, sk + 1 ≤ col.1 ∧ col.1 ≤ sk + w' + 37 ∧ v ∈ (D.pO col).verts) ∨
        (∃ (m : Fin 15),
          let r : Fin s := ⟨m.1 + 1, by omega⟩
          ∃ (t : ℕ) (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = v ∧
            ((D.cLo r ⟨sk + 1, by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨sk + w' + 37, by omega⟩) ∨
             (D.cLo r ⟨w + (sk + 1), by omega⟩ ≤ t ∧ t ≤ D.cHi r ⟨w + (sk + w' + 37), by omega⟩)))) := by
    intro v hv
    rcases hX12_cls v hv with ⟨hor0, hno_bad⟩ | ⟨k, _, hdet⟩
    · rcases hA01_cls v hor0 with ⟨hlt, hCI, hst | ⟨i, hrad⟩ | ⟨m, t, ht, hgt, hX | hY⟩⟩ | ⟨m, hL | hR⟩
      · exact ⟨hlt, hCI, Or.inl hst⟩
      · refine ⟨hlt, hCI, Or.inr (Or.inl ⟨cc_flipRadCol sk w' hsk_hi i, ?_, ?_, hrad⟩)⟩
        · have := (cc_flipRadCol_bounds hw' hsk_hi i).1; omega
        · have := (cc_flipRadCol_bounds hw' hsk_hi i).2; omega
      · refine ⟨hlt, hCI, Or.inr (Or.inr ⟨m, t, ht, hgt, Or.inl ⟨?_, ?_⟩⟩)⟩
        · have h1 := (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 16, by omega⟩).1
          have h2 := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨sk + 1, by omega⟩ : Fin (2 * w)) < ⟨sk + 16, by omega⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          have h3 := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨sk + 1, by omega⟩).1
          dsimp only at h1 hX; omega
        · have h1 := (cc_minNodeIdx_X_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩).2.1
          have h2 := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨sk + 20 + w' + 2, by omega⟩ : Fin (2 * w)) < ⟨sk + w' + 37, by omega⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          have h3 := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨sk + w' + 37, by omega⟩).1
          dsimp only at h1 hX; omega
      · refine ⟨hlt, hCI, Or.inr (Or.inr ⟨m, t, ht, hgt, Or.inr ⟨?_, ?_⟩⟩)⟩
        · have h1 := (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 16, by omega⟩).1
          have h2 := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨w + (sk + 1), by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 16), by omega⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          have h3 := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨w + (sk + 1), by omega⟩).1
          dsimp only at h1 hY; omega
        · have h1 := (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩).2.1
          have h2 := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨w + (sk + 20 + w' + 2), by omega⟩ : Fin (2 * w)) < ⟨w + (sk + w' + 37), by omega⟩ from
            Fin.mk_lt_mk.mpr (by omega))
          have h3 := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨w + (sk + w' + 37), by omega⟩).1
          dsimp only at h1 hY; omega
      · exact (hno_bad ⟨m.1, by omega⟩ (by omega) (by dsimp only [bad]; simp only [m.2, ↓reduceDIte]; exact hL)).elim
      · exact (hno_bad ⟨15 + m.1, by omega⟩ (by omega) (by dsimp only [bad]; simp only [show ¬(15 + m.1 < 15) by omega, ↓reduceDIte]; simpa [Nat.add_sub_cancel_left] using hR)).elim
    · have ⟨hCI, hlt⟩ := hDet_CI15_lt k v hdet
      refine ⟨hlt, hCI, ?_⟩
      dsimp only [Det] at hdet; split_ifs at hdet with hk
      · let m : Fin 15 := ⟨k.1, hk⟩
        rcases (hDetL m).2.2.2.2.1 v hdet with hpO | ⟨t, ht, hgt, hX | hY⟩
        · exact Or.inr (Or.inl ⟨colL m, by dsimp only [colL]; omega, by dsimp only [colL]; omega, hpO⟩)
        · refine Or.inr (Or.inr ⟨m, t, ht, hgt, Or.inl ⟨?_, ?_⟩⟩)
          · by_cases heq : sk + 15 - m.1 = sk + 1
            · have hc : (⟨sk + 15 - m.1, by omega⟩ : Fin (2 * w)) = ⟨sk + 1, by omega⟩ := Fin.ext heq
              dsimp only [ringOf, colL] at hX; rw [hc] at hX; exact hX.1
            · have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨sk + 1, by omega⟩ : Fin (2 * w)) < ⟨sk + 15 - m.1, by omega⟩ from
                Fin.mk_lt_mk.mpr (by omega))
              have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨sk + 1, by omega⟩).1
              dsimp only [ringOf, colL] at hX; omega
          · have h1 := (cc_maxNodeIdx_X_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 16, by omega⟩).2.1
            have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨sk + 16, by omega⟩ : Fin (2 * w)) < ⟨sk + w' + 37, by omega⟩ from
              Fin.mk_lt_mk.mpr (by omega))
            have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨sk + w' + 37, by omega⟩).1
            dsimp only [ringOf, colCutL] at h1 hX; omega
        · refine Or.inr (Or.inr ⟨m, t, ht, hgt, Or.inr ⟨?_, ?_⟩⟩)
          · by_cases heq : sk + 15 - m.1 = sk + 1
            · have hc : (⟨w + (sk + 15 - m.1), by omega⟩ : Fin (2 * w)) = ⟨w + (sk + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              dsimp only [ringOf, colL] at hY; rw [hc] at hY; exact hY.1
            · have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨w + (sk + 1), by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 15 - m.1), by omega⟩ from
                Fin.mk_lt_mk.mpr (by omega))
              have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨w + (sk + 1), by omega⟩).1
              dsimp only [ringOf, colL] at hY; omega
          · have h1 := (cc_maxNodeIdx_Y_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 16, by omega⟩).2.1
            have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨w + (sk + 16), by omega⟩ : Fin (2 * w)) < ⟨w + (sk + w' + 37), by omega⟩ from
              Fin.mk_lt_mk.mpr (by omega))
            have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨w + (sk + w' + 37), by omega⟩).1
            dsimp only [ringOf, colCutL] at h1 hY; omega
      · let m : Fin 15 := ⟨k.1 - 15, by omega⟩
        rcases (hDetR m).2.2.2.2.1 v hdet with hpO | ⟨t, ht, hgt, hX | hY⟩
        · exact Or.inr (Or.inl ⟨colR m, by dsimp only [colR]; omega, by dsimp only [colR]; omega, hpO⟩)
        · refine Or.inr (Or.inr ⟨m, t, ht, hgt, Or.inl ⟨?_, ?_⟩⟩)
          · have h1 := (cc_minNodeIdx_X_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩).1
            have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨sk + 1, by omega⟩ : Fin (2 * w)) < ⟨sk + 20 + w' + 2, by omega⟩ from
              Fin.mk_lt_mk.mpr (by omega))
            have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨sk + 1, by omega⟩).1
            dsimp only [ringOf, colCutR] at h1 hX; omega
          · by_cases heq : sk + 20 + w' + 3 + m.1 = sk + w' + 37
            · have hc : (⟨sk + 20 + w' + 3 + m.1, by omega⟩ : Fin (2 * w)) = ⟨sk + w' + 37, by omega⟩ := Fin.ext heq
              dsimp only [ringOf, colR] at hX; rw [hc] at hX; exact hX.2
            · have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨sk + 20 + w' + 3 + m.1, by omega⟩ : Fin (2 * w)) < ⟨sk + w' + 37, by omega⟩ from
                Fin.mk_lt_mk.mpr (by omega))
              have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨sk + w' + 37, by omega⟩).1
              dsimp only [ringOf, colR] at hX; omega
        · refine Or.inr (Or.inr ⟨m, t, ht, hgt, Or.inr ⟨?_, ?_⟩⟩)
          · have h1 := (cc_minNodeIdx_Y_spec hS hCyl hw2 hP D ⟨m.1 + 1, by omega⟩ ⟨sk + 20 + w' + 2, by omega⟩).1
            have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨w + (sk + 1), by omega⟩ : Fin (2 * w)) < ⟨w + (sk + 20 + w' + 2), by omega⟩ from
              Fin.mk_lt_mk.mpr (by omega))
            have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨w + (sk + 1), by omega⟩).1
            dsimp only [ringOf, colCutR] at h1 hY; omega
          · by_cases heq : sk + 20 + w' + 3 + m.1 = sk + w' + 37
            · have hc : (⟨w + (sk + 20 + w' + 3 + m.1), by omega⟩ : Fin (2 * w)) = ⟨w + (sk + w' + 37), by omega⟩ := Fin.ext (by dsimp only; omega)
              dsimp only [ringOf, colR] at hY; rw [hc] at hY; exact hY.2
            · have hst := D.hc_strict ⟨m.1 + 1, by omega⟩ (show (⟨w + (sk + 20 + w' + 3 + m.1), by omega⟩ : Fin (2 * w)) < ⟨w + (sk + w' + 37), by omega⟩ from
                Fin.mk_lt_mk.mpr (by omega))
              have hb := (D.hc_bounds ⟨m.1 + 1, by omega⟩ ⟨w + (sk + w' + 37), by omega⟩).1
              dsimp only [ringOf, colR] at hY; omega
  -- Upgrade `IsSimplePath Gc` to `IsSimplePath S.graph.adj` since every vertex is `< S.graph.n`!
  have hGc_to_S : ∀ {a b : ℕ}, a < S.graph.n → b < S.graph.n → Gc.Adj a b → S.graph.adj.Adj a b := by
    intro a b ha hb hadj
    rcases hadj with hS_adj | ⟨_, hrel | hrel⟩
    · exact hS_adj
    · rcases hrel with ⟨m, ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ <;> omega
    · rcases hrel with ⟨m, ⟨_, rfl⟩ | ⟨rfl, _⟩ | ⟨_, rfl⟩ | ⟨rfl, _⟩⟩ <;> omega
  have hX1_S : IsSimplePath S.graph.adj X1 :=
    ⟨hX1_Gc.1, hX1_Gc.2.1, fun i hi =>
      hGc_to_S (hX12_all _ (Or.inl (List.getElem_mem _))).1 (hX12_all _ (Or.inl (List.getElem_mem _))).1
        (hX1_Gc.2.2 i hi)⟩
  have hX2_S : IsSimplePath S.graph.adj X2 :=
    ⟨hX2_Gc.1, hX2_Gc.2.1, fun i hi =>
      hGc_to_S (hX12_all _ (Or.inr (List.getElem_mem _))).1 (hX12_all _ (Or.inr (List.getElem_mem _))).1
        (hX2_Gc.2.2 i hi)⟩
  exact ⟨X1, X2,
    hX1_S, fun v hv => (hX12_all v (Or.inl hv)).1, fun v hv => (hX12_all v (Or.inl hv)).2.1,
    hX2_S, fun v hv => (hX12_all v (Or.inr hv)).1, fun v hv => (hX12_all v (Or.inr hv)).2.1,
    hX12_disj,
    hX1_h.trans hA0_h, hX1_t.trans hA0_t, hX2_h.trans hA1_h, hX2_t.trans hA1_t,
    fun v hv => (hX12_all v hv).2.2⟩

end

end Wall

end MinorDecomp
