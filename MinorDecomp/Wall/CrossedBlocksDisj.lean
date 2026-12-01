module

public import MinorDecomp.Wall.CrossedBlocksBase
import MinorDecomp.Wall.CrossesClique
import MinorDecomp.Planar.Statement
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range

/-!
# Pairwise disjointness of crossed-grid branch sets (`CrossedBlocksDisj`)

Proves pairwise disjointness of the branch sets `cbM0` defined in `CrossedBlocksBase.lean`.
-/

namespace MinorDecomp

namespace Wall

public section

/-- Pairwise disjointness of the branch sets of `cbM0`. -/
theorem cbM0_disj {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 1 ≤ p) (hrp : r₀ + p < s) (hc : 1 ≤ c)
    (sep : Fin (c + 1) → Fin w) (topL topR botL botR : Fin c → Fin w)
    (hord_top : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < topL k ∧ topL k < topR k ∧ topR k < sep ⟨k.1 + 1, by omega⟩)
    (hord_bot : ∀ k : Fin c,
      sep ⟨k.1, by omega⟩ < botL k ∧ botL k < botR k ∧ botR k < sep ⟨k.1 + 1, by omega⟩)
    (X1 X2 : Fin c → List ℕ)
    (hX1_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X1 k) ∧ ∀ v ∈ X1 k, v < S.graph.n)
    (hX2_p : ∀ k : Fin c, IsSimplePath S.graph.adj (X2 k) ∧ ∀ v ∈ X2 k, v < S.graph.n)
    (hX1_CI : ∀ k : Fin c, ∀ v ∈ X1 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX2_CI : ∀ k : Fin c, ∀ v ∈ X2 k,
      v ∈ (T.closedInnerSubgraph arcChoice
        (T.fullTrace hR (hN.grounded ⟨r₀, by omega⟩) (hN.avoids_center ⟨r₀, by omega⟩))
        (C ⟨r₀, by omega⟩)).verts)
    (hX1_ends : ∀ k : Fin c,
      (X1 k).head? = some ((D.pO (topL k)).verts[D.xLo (topL k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topL k) ⟨r₀, by omega⟩; omega)) ∧
      (X1 k).getLast? = some ((D.pO (botR k)).verts[D.yHi (botR k) ⟨r₀, by omega⟩]'(D.hxy_ord (botR k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX2_ends : ∀ k : Fin c,
      (X2 k).head? = some ((D.pO (topR k)).verts[D.xLo (topR k) ⟨r₀, by omega⟩]'(by have := D.hxy_ord (topR k) ⟨r₀, by omega⟩; omega)) ∧
      (X2 k).getLast? = some ((D.pO (botL k)).verts[D.yHi (botL k) ⟨r₀, by omega⟩]'(D.hxy_ord (botL k) ⟨r₀, by omega⟩).2.2.2.2))
    (hX_disj_self : ∀ k : Fin c, ∀ v ∈ X1 k, v ∉ X2 k)
    (hX_disj_blk : ∀ k₁ k₂ : Fin c, k₁ ≠ k₂ → ∀ v, (v ∈ X1 k₁ ∨ v ∈ X2 k₁) → v ∉ X1 k₂ ∧ v ∉ X2 k₂)
    (hX_disj_sep : ∀ (k : Fin c) (j : Fin (c + 1)) (v : ℕ),
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) :
    let W := 3 * c + 1
    let r0 : Fin s := ⟨r₀, by omega⟩
    let r1 : Fin s := ⟨r₀ + 1, by omega⟩
    let colTop : Fin W → Fin w := cbColTop sep topL topR
    let colBot : Fin W → Fin w := cbColBot sep botL botR
    let rowRing : (y : ℕ) → y < 2 * p → Fin s := cbRowRing hrp
    let M0 := cbM0 D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
    ∀ u₁, u₁ < (crossedGrid c (2 * p)).n → ∀ u₂, u₂ < (crossedGrid c (2 * p)).n → u₁ ≠ u₂ →
      Disjoint (M0.branchSet u₁) (M0.branchSet u₂) := by
  intro W r0 r1 colTop colBot rowRing M0
  let contactList := cbContactList D colTop colBot rowRing
  let hArcList := cbHArcList D colTop colBot rowRing
  let vSegList := cbVSegList D hrp colTop colBot
  let seamList := cbSeamList D r0 r1 sep topL topR botL botR X1 X2
  let branch := cbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
  let CI0 := T.closedInnerSubgraph arcChoice (T.fullTrace hR (hN.grounded r0) (hN.avoids_center r0)) (C r0)
  obtain ⟨hsep_sm, hcolTop_sm, hcolBot_sm, hL2, hM_branch, hov_adj, hmem_contact_X, hmem_contact_Y⟩ :=
    cbM0_basics hCyl D hp hrp hc sep topL topR botL botR hord_top hord_bot X1 X2
      hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep
  change StrictMono colTop at hcolTop_sm
  change StrictMono colBot at hcolBot_sm
  change ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x} at hM_branch
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
    D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
    (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_X
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
    D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
    (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_Y
  have hcontact_mem_C : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ contactList y hy x → v ∈ (C (rowRing y hy)).verts := by
    intro y hy x v hv
    dsimp only [contactList, cbContactList] at hv
    split_ifs at hv <;>
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
  have hhArc_mem_C : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ hArcList y hy x → v ∈ (C (rowRing y hy)).verts := by
    intro y hy x v hv
    dsimp only [hArcList, cbHArcList] at hv
    split_ifs at hv
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨t, _, _, ht, rfl⟩
      exact (D.hringCyc_verts _ _).mp ((List.mem_rotate).mp (List.getElem_mem ht))
    · simp at hv
  have hvSeg_not_ring : ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W) (v : ℕ),
      v ∈ vSegList y hy x →
      (∀ (r : Fin s), v ∉ (C r).verts) ∧
      v ∉ CI0.verts ∧
      (y < p → y + 1 < p ∧ v ∈ (D.pO (colTop x)).verts ∧
        ∃ k, D.xHi (colTop x) ⟨r₀ + p - y, by omega⟩ < k ∧
             k < D.xLo (colTop x) ⟨r₀ + p - (y + 1), by omega⟩ ∧
             ∃ hk : k < (D.pO (colTop x)).verts.length, (D.pO (colTop x)).verts[k]'hk = v) ∧
      (p ≤ y → ∃ hy2 : y + 1 < 2 * p, v ∈ (D.pO (colBot x)).verts ∧
        ∃ k, D.yHi (colBot x) ⟨r₀ + 1 + (y - p), by omega⟩ < k ∧
             k < D.yLo (colBot x) ⟨r₀ + 1 + (y + 1 - p), by omega⟩ ∧
             ∃ hk : k < (D.pO (colBot x)).verts.length, (D.pO (colBot x)).verts[k]'hk = v) := by
    intro y hy x v hv
    dsimp only [vSegList, cbVSegList] at hv
    split_ifs at hv with hy1 hy2
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
      have h0B : r0 < (⟨r₀ + p - (y + 1), by omega⟩ : Fin s) := Fin.mk_lt_mk.mpr (by omega)
      have hord0B := D.hxy_ring_ord (colTop x) h0B
      have hoB := D.hxy_ord (colTop x) ⟨r₀ + p - (y + 1), by omega⟩
      have hoA := D.hxy_ord (colTop x) ⟨r₀ + p - y, by omega⟩
      have hnotC : ∀ r : Fin s, (D.pO (colTop x)).verts[k]'hklt ∉ (C r).verts := by
        intro r hmem
        rcases (D.hxy_mem_C (colTop x) r k hklt).mp hmem with ⟨hl, hh⟩ | ⟨hl, hh⟩
        · by_cases hr1 : r ≤ ⟨r₀ + p - (y + 1), by omega⟩
          · by_cases heq : r = ⟨r₀ + p - (y + 1), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colTop x) (lt_of_le_of_ne hr1 heq)).1; omega
          · have hge : (⟨r₀ + p - y, by omega⟩ : Fin s) ≤ r := Fin.mk_le_mk.mpr (by
              have hnotle : ¬ (r.1 ≤ r₀ + p - (y + 1)) := hr1; omega)
            by_cases heq : r = ⟨r₀ + p - y, by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colTop x) (lt_of_le_of_ne hge (Ne.symm heq))).1; omega
        · have := D.hxy_ord (colTop x) r; omega
      have hnotCI0 : (D.pO (colTop x)).verts[k]'hklt ∉ CI0.verts :=
        D.hxy_not_inner (colTop x) r0 k hklt (Or.inl (by omega))
      exact ⟨hnotC, hnotCI0, fun _ => ⟨hy1, List.getElem_mem hklt, k, by omega, by omega, hklt, rfl⟩, fun h => by omega⟩
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
      have h0A : r0 < (⟨r₀ + 1 + (y - p), by omega⟩ : Fin s) := Fin.mk_lt_mk.mpr (by omega)
      have hord0A := D.hxy_ring_ord (colBot x) h0A
      have hoA := D.hxy_ord (colBot x) ⟨r₀ + 1 + (y - p), by omega⟩
      have hoB := D.hxy_ord (colBot x) ⟨r₀ + 1 + (y + 1 - p), by omega⟩
      have hnotC : ∀ r : Fin s, (D.pO (colBot x)).verts[k]'hklt ∉ (C r).verts := by
        intro r hmem
        rcases (D.hxy_mem_C (colBot x) r k hklt).mp hmem with ⟨hl, hh⟩ | ⟨hl, hh⟩
        · have := D.hxy_ord (colBot x) r; omega
        · by_cases hr1 : r ≤ ⟨r₀ + 1 + (y - p), by omega⟩
          · by_cases heq : r = ⟨r₀ + 1 + (y - p), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colBot x) (lt_of_le_of_ne hr1 heq)).2; omega
          · have hge : (⟨r₀ + 1 + (y + 1 - p), by omega⟩ : Fin s) ≤ r := Fin.mk_le_mk.mpr (by
              have hnotle : ¬ (r.1 ≤ r₀ + 1 + (y - p)) := hr1; omega)
            by_cases heq : r = ⟨r₀ + 1 + (y + 1 - p), by omega⟩
            · rw [heq] at hl hh; omega
            · have := (D.hxy_ring_ord (colBot x) (lt_of_le_of_ne hge (Ne.symm heq))).2; omega
      have hnotCI0 : (D.pO (colBot x)).verts[k]'hklt ∉ CI0.verts :=
        D.hxy_not_inner (colBot x) r0 k hklt (Or.inr (by omega))
      exact ⟨hnotC, hnotCI0, fun h => by omega, fun _ => ⟨hy2.2, List.getElem_mem hklt, k, by omega, by omega, hklt, rfl⟩⟩
    · simp at hv
  -- Every vertex of `seamList x` avoids ALL cycles `C r` (`r ≥ r1`) and lies inside
  -- `I_{r₁} \ C r₁`!
  have hseam_not_outer_ring : ∀ (x : Fin W) (v : ℕ), v ∈ seamList x →
      ∀ (r : Fin s), r1 ≤ r → v ∉ (C r).verts := by
    intro x v hv r hr hCr
    have hdisj_CI0 : ∀ u ∈ CI0.verts, u ∉ (C r).verts := fun u hu hCu =>
      Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
        (show r0 < r from lt_of_lt_of_le (Fin.mk_lt_mk.mpr (by omega)) hr)).1 hu (Or.inr hCu)
    have hnot_on_pO : ∀ (i : Fin w) (k : ℕ) (hk : k < (D.pO i).verts.length),
        D.xHi i r1 < k → k < D.yLo i r1 → (D.pO i).verts[k]'hk ∉ (C r).verts := by
      intro i k hk h1 h2 hmem
      rcases (D.hxy_mem_C i r k hk).mp hmem with ⟨hl, hh⟩ | ⟨hl, hh⟩
      · by_cases heq : r = r1
        · subst heq; omega
        · have := (D.hxy_ring_ord i (lt_of_le_of_ne hr (Ne.symm heq))).1
          have := D.hxy_ord i r1; omega
      · by_cases heq : r = r1
        · subst heq; omega
        · have := (D.hxy_ring_ord i (lt_of_le_of_ne hr (Ne.symm heq))).2
          have := D.hxy_ord i r1; omega
    dsimp only [seamList, cbSeamList, cbSeamList] at hv
    split_ifs at hv with h0 h1
    · rcases (mem_cbSlice_iff _ v).mp hv with ⟨k, hk1, hk2, hklt, rfl⟩
      exact hnot_on_pO _ k hklt (by omega) (by omega) hCr
    · simp only [List.mem_append] at hv
      rcases hv with (hT | hX) | hB
      · rcases (mem_cbSlice_iff _ v).mp hT with ⟨k, hk1, hk2, hklt, rfl⟩
        have ho := D.hxy_ord (topL ⟨x.1 / 3, by omega⟩) r0
        have h01 := D.hxy_ring_ord (topL ⟨x.1 / 3, by omega⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        exact hnot_on_pO _ k hklt (by omega) (by omega) hCr
      · exact hdisj_CI0 v (hX1_CI _ v hX) hCr
      · rcases (mem_cbSlice_iff _ v).mp hB with ⟨k, hk1, hk2, hklt, rfl⟩
        have ho := D.hxy_ord (botR ⟨x.1 / 3, by omega⟩) r0
        have h01 := D.hxy_ring_ord (botR ⟨x.1 / 3, by omega⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        exact hnot_on_pO _ k hklt (by omega) (by omega) hCr
    · simp only [List.mem_append] at hv
      rcases hv with (hT | hX) | hB
      · rcases (mem_cbSlice_iff _ v).mp hT with ⟨k, hk1, hk2, hklt, rfl⟩
        have hdiv : x.1 / 3 < c := by dsimp [W] at *; omega
        have ho := D.hxy_ord (topR ⟨x.1 / 3, hdiv⟩) r0
        have h01 := D.hxy_ring_ord (topR ⟨x.1 / 3, hdiv⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        exact hnot_on_pO _ k hklt (by omega) (by omega) hCr
      · exact hdisj_CI0 v (hX2_CI _ v hX) hCr
      · rcases (mem_cbSlice_iff _ v).mp hB with ⟨k, hk1, hk2, hklt, rfl⟩
        have hdiv : x.1 / 3 < c := by dsimp [W] at *; omega
        have ho := D.hxy_ord (botL ⟨x.1 / 3, hdiv⟩) r0
        have h01 := D.hxy_ring_ord (botL ⟨x.1 / 3, hdiv⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
        exact hnot_on_pO _ k hklt (by omega) (by omega) hCr
  -- Every vertex of `seamList x` is disjoint from every `vSegList y x'`!
  have hseam_disj_vSeg : ∀ (x x' : Fin W) (y : ℕ) (hy : y < 2 * p) (v : ℕ),
      v ∈ seamList x → v ∉ vSegList y hy x' := by
    intro x x' y hy v hvS hvV
    have hV := hvSeg_not_ring y hy x' v hvV
    have hvS_in_I1 : v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1))).verts := by
      have hCI0_sub_I1 : ∀ u ∈ CI0.verts, u ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1))).verts := by
        intro u hu
        have hnotO := Set.disjoint_left.mp (T.lemma_10_3_part1 hR hCyl arcChoice hN
          (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))).1 hu
        have hpart := T.inner_outer_partition hR hCyl arcChoice
          (T.fullTrace_isCycle hR (hN.grounded r1) (hN.avoids_center r1)) (hN.separates r1)
        have hu_lt : u < S.graph.n := by
          rcases hu with hI0 | hC0
          · exact (T.inner_outer_partition hR hCyl arcChoice
              (T.fullTrace_isCycle hR (hN.grounded r0) (hN.avoids_center r0)) (hN.separates r0)).1.1 u hI0
          · exact (hN.grounded r0).1.2.2.2.2.1 u hC0
        have hu_u : u ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1))).verts ∪
            (T.outerSubgraph arcChoice (T.fullTrace hR (hN.grounded r1) (hN.avoids_center r1))).verts := by
          rw [hpart.2.2.2.1]; exact hu_lt
        rcases hu_u with hI1 | hO1
        · exact hI1
        · exact (hnotO (Or.inl hO1)).elim
      dsimp only [seamList, cbSeamList, cbSeamList] at hvS
      split_ifs at hvS with h0 h1
      · rcases (mem_cbSlice_iff _ v).mp hvS with ⟨k, hk1, hk2, hklt, rfl⟩
        exact D.hxy_inner _ r1 k hklt ⟨Nat.le_of_succ_le hk1, le_trans hk2 (Nat.sub_le _ _)⟩
      · simp only [List.mem_append] at hvS
        rcases hvS with (hT | hX) | hB
        · rcases (mem_cbSlice_iff _ v).mp hT with ⟨k, hk1, hk2, hklt, rfl⟩
          have ho0 := D.hxy_ord (topL ⟨x.1 / 3, by omega⟩) r0
          have h01 := D.hxy_ring_ord (topL ⟨x.1 / 3, by omega⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
          have hlt2 : D.xLo (topL ⟨x.1 / 3, by omega⟩) r0 - 1 ≤ D.yLo (topL ⟨x.1 / 3, by omega⟩) r1 :=
            le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt ho0.1 (lt_trans ho0.2.1 (lt_trans ho0.2.2.1 (lt_of_le_of_lt ho0.2.2.2.1 h01.2)))))
          exact D.hxy_inner _ r1 k hklt ⟨Nat.le_of_succ_le hk1, le_trans hk2 hlt2⟩
        · exact hCI0_sub_I1 v (hX1_CI _ v hX)
        · rcases (mem_cbSlice_iff _ v).mp hB with ⟨k, hk1, hk2, hklt, rfl⟩
          have ho0 := D.hxy_ord (botR ⟨x.1 / 3, by omega⟩) r0
          have h01 := D.hxy_ring_ord (botR ⟨x.1 / 3, by omega⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
          have hlt1 : D.xHi (botR ⟨x.1 / 3, by omega⟩) r1 ≤ D.yHi (botR ⟨x.1 / 3, by omega⟩) r0 + 1 :=
            le_of_lt (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h01.1 ho0.1) (lt_trans ho0.2.1 (lt_of_lt_of_le ho0.2.2.1 ho0.2.2.2.1))) (Nat.le_succ _))
          exact D.hxy_inner _ r1 k hklt ⟨le_trans hlt1 hk1, le_trans hk2 (Nat.sub_le _ _)⟩
      · simp only [List.mem_append] at hvS
        have hdiv : x.1 / 3 < c := Nat.div_lt_of_lt_mul (by
          have hx := x.2; dsimp only [W] at hx
          have hmod := Nat.div_add_mod x.1 3
          have hlt3 : x.1 % 3 < 3 := Nat.mod_lt x.1 (by decide)
          have hne0 : x.1 % 3 ≠ 0 := h0
          have hne1 : x.1 % 3 ≠ 1 := h1
          have heq2 : x.1 % 3 = 2 := by omega
          have h3c : 3 * (x.1 / 3) + 2 < 3 * c + 1 := by rw [← heq2, hmod]; exact hx
          omega)
        rcases hvS with (hT | hX) | hB
        · rcases (mem_cbSlice_iff _ v).mp hT with ⟨k, hk1, hk2, hklt, rfl⟩
          have ho0 := D.hxy_ord (topR ⟨x.1 / 3, hdiv⟩) r0
          have h01 := D.hxy_ring_ord (topR ⟨x.1 / 3, hdiv⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
          have hlt2 : D.xLo (topR ⟨x.1 / 3, hdiv⟩) r0 - 1 ≤ D.yLo (topR ⟨x.1 / 3, hdiv⟩) r1 :=
            le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt ho0.1 (lt_trans ho0.2.1 (lt_trans ho0.2.2.1 (lt_of_le_of_lt ho0.2.2.2.1 h01.2)))))
          exact D.hxy_inner _ r1 k hklt ⟨Nat.le_of_succ_le hk1, le_trans hk2 hlt2⟩
        · exact hCI0_sub_I1 v (hX2_CI _ v hX)
        · rcases (mem_cbSlice_iff _ v).mp hB with ⟨k, hk1, hk2, hklt, rfl⟩
          have ho0 := D.hxy_ord (botL ⟨x.1 / 3, hdiv⟩) r0
          have h01 := D.hxy_ring_ord (botL ⟨x.1 / 3, hdiv⟩) (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))
          have hlt1 : D.xHi (botL ⟨x.1 / 3, hdiv⟩) r1 ≤ D.yHi (botL ⟨x.1 / 3, hdiv⟩) r0 + 1 :=
            le_of_lt (lt_of_lt_of_le (lt_trans (lt_of_lt_of_le h01.1 ho0.1) (lt_trans ho0.2.1 (lt_of_lt_of_le ho0.2.2.1 ho0.2.2.2.1))) (Nat.le_succ _))
          exact D.hxy_inner _ r1 k hklt ⟨le_trans hlt1 hk1, le_trans hk2 (Nat.sub_le _ _)⟩
    by_cases hyp : y < p
    · obtain ⟨hy1, _, k, hk1, hk2, hklt, rfl⟩ := hV.2.2.1 hyp
      have hle : r1 ≤ ⟨r₀ + p - (y + 1), by omega⟩ := Fin.le_def.mpr (by dsimp only [r1]; omega)
      have hlt_xLo : k < D.xLo (colTop x') r1 := by
        by_cases heq : r1 = ⟨r₀ + p - (y + 1), by omega⟩
        · rw [heq]; exact hk2
        · have := (D.hxy_ring_ord (colTop x') (lt_of_le_of_ne hle heq)).1
          have := D.hxy_ord (colTop x') ⟨r₀ + p - (y + 1), by omega⟩; omega
      exact D.hxy_not_inner (colTop x') r1 k hklt (Or.inl hlt_xLo) (Or.inl hvS_in_I1)
    · obtain ⟨_, _, k, hk1, hk2, hklt, rfl⟩ := hV.2.2.2 (by omega)
      have hle : r1 ≤ ⟨r₀ + 1 + (y - p), by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      have hgt_yHi : D.yHi (colBot x') r1 < k := by
        by_cases heq : r1 = ⟨r₀ + 1 + (y - p), by omega⟩
        · rw [heq]; exact hk1
        · have := (D.hxy_ring_ord (colBot x') (lt_of_le_of_ne hle heq)).2
          have := D.hxy_ord (colBot x') ⟨r₀ + 1 + (y - p), by omega⟩; omega
      exact D.hxy_not_inner (colBot x') r1 k hklt (Or.inr hgt_yHi) (Or.inl hvS_in_I1)
  -- Distinct `seamList x₁` and `seamList x₂` are pairwise vertex-disjoint!
  have hseam_disj : ∀ x₁ x₂ : Fin W, x₁ ≠ x₂ → ∀ v ∈ seamList x₁, v ∉ seamList x₂ := by
    intro x₁ x₂ hne v hv1 hv2
    -- Split by whether `v ∈ CI0.verts`!
    -- Outside `CI0`: `topS` has index `< xLo r0` (so `k < mid`), `botS` has index `> yHi r0` (so `k > mid`),
    -- and every column of `topS` is `topL/topR` (distinct across `x`!), every column of `botS` is `botR/botL`
    -- (distinct across `x`!), and `sep` is distinct from all `topL/topR/botL/botR`!
    have htop_not_CI0 : ∀ (i : Fin w) (k : ℕ) (hk : k < (D.pO i).verts.length),
        k < D.xLo i r0 → (D.pO i).verts[k]'hk ∉ CI0.verts := fun i k hk h =>
      D.hxy_not_inner i r0 k hk (Or.inl h)
    have hbot_not_CI0 : ∀ (i : Fin w) (k : ℕ) (hk : k < (D.pO i).verts.length),
        D.yHi i r0 < k → (D.pO i).verts[k]'hk ∉ CI0.verts := fun i k hk h =>
      D.hxy_not_inner i r0 k hk (Or.inr h)
    -- Helper: `topL k₁ ≠ topL k₂`, `topL k₁ ≠ topR k₂`, `botR k₁ ≠ botL k₂`, etc.
    have hcol_ne_sep : ∀ (k : Fin c) (j : Fin (c + 1)),
        topL k ≠ sep j ∧ topR k ≠ sep j ∧ botL k ≠ sep j ∧ botR k ≠ sep j := by
      intro k j
      have ht := hord_top k; have hb := hord_bot k
      have hne_of : ∀ z : Fin w, sep ⟨k.1, by omega⟩ < z → z < sep ⟨k.1 + 1, by omega⟩ → z ≠ sep j := by
        intro z h1 h2 heq; subst heq
        by_cases hj : j.1 ≤ k.1
        · have : sep j ≤ sep ⟨k.1, by omega⟩ := by
            by_cases h : j.1 = k.1
            · exact le_of_eq (congrArg sep (Fin.ext h))
            · exact le_of_lt (hsep_sm (Fin.mk_lt_mk.mpr (by omega)))
          exact not_lt_of_ge this h1
        · have : sep ⟨k.1 + 1, by omega⟩ ≤ sep j := by
            by_cases h : k.1 + 1 = j.1
            · exact le_of_eq (congrArg sep (Fin.ext h))
            · exact le_of_lt (hsep_sm (Fin.mk_lt_mk.mpr (by omega)))
          exact not_lt_of_ge this h2
      exact ⟨hne_of _ ht.1 (lt_trans ht.2.1 ht.2.2), hne_of _ (lt_trans ht.1 ht.2.1) ht.2.2,
             hne_of _ hb.1 (lt_trans hb.2.1 hb.2.2), hne_of _ (lt_trans hb.1 hb.2.1) hb.2.2⟩
    have htop_disj_bot : ∀ (i₁ i₂ : Fin w) (k₁ k₂ : ℕ)
        (hk₁ : k₁ < (D.pO i₁).verts.length) (hk₂ : k₂ < (D.pO i₂).verts.length),
        k₁ < D.xLo i₁ r0 → D.yHi i₂ r0 < k₂ → (D.pO i₁).verts[k₁]'hk₁ ≠ (D.pO i₂).verts[k₂]'hk₂ := by
      intro i₁ i₂ k₁ k₂ hk₁ hk₂ h1 h2 heq
      by_cases hi : i₁ = i₂
      · subst hi
        have := ((D.hpO_path i₁).1.2.1.getElem_inj_iff).mp heq
        have := D.hxy_ord i₁ r0; omega
      · exact Set.disjoint_left.mp (D.hpO_disj i₁ i₂ hi) (List.getElem_mem hk₁) (heq ▸ List.getElem_mem hk₂)
    have hblk_col_ne : ∀ (k₁ k₂ : Fin c), k₁ ≠ k₂ →
        topL k₁ ≠ topL k₂ ∧ topL k₁ ≠ topR k₂ ∧ topR k₁ ≠ topL k₂ ∧ topR k₁ ≠ topR k₂ ∧
        botL k₁ ≠ botL k₂ ∧ botL k₁ ≠ botR k₂ ∧ botR k₁ ≠ botL k₂ ∧ botR k₁ ≠ botR k₂ := by
      have hsep_lt : ∀ (a b : Fin c), a < b →
          topL a < topL b ∧ topL a < topR b ∧ topR a < topL b ∧ topR a < topR b ∧
          botL a < botL b ∧ botL a < botR b ∧ botR a < botL b ∧ botR a < botR b := by
        intro a b hab
        have hta := hord_top a; have htb := hord_top b
        have hba := hord_bot a; have hbb := hord_bot b
        have hsep_le : sep ⟨a.1 + 1, by omega⟩ ≤ sep ⟨b.1, by omega⟩ := by
          by_cases he : a.1 + 1 = b.1
          · exact le_of_eq (congrArg sep (Fin.ext he))
          · exact le_of_lt (hsep_sm (Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab; omega)))
        refine ⟨lt_of_lt_of_le (lt_trans hta.2.1 hta.2.2) (le_trans hsep_le (le_of_lt htb.1)),
          lt_of_lt_of_le (lt_trans hta.2.1 hta.2.2) (le_trans hsep_le (le_of_lt (lt_trans htb.1 htb.2.1))),
          lt_of_lt_of_le hta.2.2 (le_trans hsep_le (le_of_lt htb.1)),
          lt_of_lt_of_le hta.2.2 (le_trans hsep_le (le_of_lt (lt_trans htb.1 htb.2.1))),
          lt_of_lt_of_le (lt_trans hba.2.1 hba.2.2) (le_trans hsep_le (le_of_lt hbb.1)),
          lt_of_lt_of_le (lt_trans hba.2.1 hba.2.2) (le_trans hsep_le (le_of_lt (lt_trans hbb.1 hbb.2.1))),
          lt_of_lt_of_le hba.2.2 (le_trans hsep_le (le_of_lt hbb.1)),
          lt_of_lt_of_le hba.2.2 (le_trans hsep_le (le_of_lt (lt_trans hbb.1 hbb.2.1)))⟩
      intro k₁ k₂ hne_k
      rcases lt_or_gt_of_ne hne_k with hlt | hlt
      · have h := hsep_lt k₁ k₂ hlt
        exact ⟨ne_of_lt h.1, ne_of_lt h.2.1, ne_of_lt h.2.2.1, ne_of_lt h.2.2.2.1,
               ne_of_lt h.2.2.2.2.1, ne_of_lt h.2.2.2.2.2.1, ne_of_lt h.2.2.2.2.2.2.1, ne_of_lt h.2.2.2.2.2.2.2⟩
      · have h := hsep_lt k₂ k₁ hlt
        exact ⟨ne_of_gt h.1, ne_of_gt h.2.2.1, ne_of_gt h.2.1, ne_of_gt h.2.2.2.1,
               ne_of_gt h.2.2.2.2.1, ne_of_gt h.2.2.2.2.2.2.1, ne_of_gt h.2.2.2.2.2.1, ne_of_gt h.2.2.2.2.2.2.2⟩
    dsimp only [seamList, cbSeamList, cbSeamList] at hv1 hv2
    split_ifs at hv1 with h10 h11 <;> split_ifs at hv2 with h20 h21
    · -- both `sep`: `x₁ / 3 ≠ x₂ / 3`!
      rcases (mem_cbSlice_iff _ v).mp hv1 with ⟨_, _, _, hk1, rfl⟩
      rcases (mem_cbSlice_iff _ _).mp hv2 with ⟨_, _, _, hk2, heq⟩
      have hne_q : (⟨x₁.1 / 3, by omega⟩ : Fin (c + 1)) ≠ ⟨x₂.1 / 3, by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      exact Set.disjoint_left.mp (D.hpO_disj _ _ (hsep_sm.injective.ne hne_q))
        (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- `sep` vs `mod 3 = 1`
      rcases (mem_cbSlice_iff _ v).mp hv1 with ⟨_, _, _, hk1, rfl⟩
      simp only [List.mem_append] at hv2
      rcases hv2 with (hT | hX) | hB
      · rcases (mem_cbSlice_iff _ _).mp hT with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).1.symm)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · exact hX_disj_sep _ _ _ (Or.inl hX) (List.getElem_mem hk1)
      · rcases (mem_cbSlice_iff _ _).mp hB with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).2.2.2.symm)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- `sep` vs `mod 3 = 2`
      rcases (mem_cbSlice_iff _ v).mp hv1 with ⟨_, _, _, hk1, rfl⟩
      simp only [List.mem_append] at hv2
      rcases hv2 with (hT | hX) | hB
      · rcases (mem_cbSlice_iff _ _).mp hT with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).2.1.symm)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · exact hX_disj_sep _ _ _ (Or.inr hX) (List.getElem_mem hk1)
      · rcases (mem_cbSlice_iff _ _).mp hB with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).2.2.1.symm)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- `mod 3 = 1` vs `sep`
      rcases (mem_cbSlice_iff _ v).mp hv2 with ⟨_, _, _, hk2, rfl⟩
      simp only [List.mem_append] at hv1
      rcases hv1 with (hT | hX) | hB
      · rcases (mem_cbSlice_iff _ _).mp hT with ⟨_, _, _, hk1, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).1)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · exact hX_disj_sep _ _ _ (Or.inl hX) (List.getElem_mem hk2)
      · rcases (mem_cbSlice_iff _ _).mp hB with ⟨_, _, _, hk1, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).2.2.2)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- both `mod 3 = 1`: `x₁ / 3 ≠ x₂ / 3`!
      have hne_k : (⟨x₁.1 / 3, by omega⟩ : Fin c) ≠ ⟨x₂.1 / 3, by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      have htop_ne : topL ⟨x₁.1 / 3, by omega⟩ ≠ topL ⟨x₂.1 / 3, by omega⟩ := (hblk_col_ne _ _ hne_k).1
      have hbot_ne : botR ⟨x₁.1 / 3, by omega⟩ ≠ botR ⟨x₂.1 / 3, by omega⟩ := (hblk_col_ne _ _ hne_k).2.2.2.2.2.2.2
      simp only [List.mem_append] at hv1 hv2
      rcases hv1 with (h1T | h1X) | h1B <;> rcases hv2 with (h2T | h2X) | h2B
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ htop_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k1, _, h12, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨k2, h21, _, hk2, heq⟩
        exact htop_disj_bot _ _ k1 k2 hk1 hk2 (by omega) (by omega) heq.symm
      · rcases (mem_cbSlice_iff _ v).mp h2T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h1X)
      · exact (hX_disj_blk _ _ hne_k v (Or.inl h1X)).1 h2X
      · rcases (mem_cbSlice_iff _ v).mp h2B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h1X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k1, h11, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨k2, _, h22, hk2, heq⟩
        exact htop_disj_bot _ _ k2 k1 hk2 hk1 (by omega) (by omega) heq
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ hbot_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- `mod 3 = 1` vs `mod 3 = 2`
      have htop_ne : topL ⟨x₁.1 / 3, by omega⟩ ≠ topR ⟨x₂.1 / 3, by omega⟩ := by
        by_cases hkq : (⟨x₁.1 / 3, by omega⟩ : Fin c) = ⟨x₂.1 / 3, by omega⟩
        · rw [hkq]; exact ne_of_lt (hord_top _).2.1
        · exact (hblk_col_ne _ _ hkq).2.1
      have hbot_ne : botR ⟨x₁.1 / 3, by omega⟩ ≠ botL ⟨x₂.1 / 3, by omega⟩ := by
        by_cases hkq : (⟨x₁.1 / 3, by omega⟩ : Fin c) = ⟨x₂.1 / 3, by omega⟩
        · rw [hkq]; exact ne_of_gt (hord_bot _).2.1
        · exact (hblk_col_ne _ _ hkq).2.2.2.2.2.2.1
      simp only [List.mem_append] at hv1 hv2
      rcases hv1 with (h1T | h1X) | h1B <;> rcases hv2 with (h2T | h2X) | h2B
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ htop_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k1, _, h12, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨k2, h21, _, hk2, heq⟩
        exact htop_disj_bot _ _ k1 k2 hk1 hk2 (by omega) (by omega) heq.symm
      · rcases (mem_cbSlice_iff _ v).mp h2T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h1X)
      · by_cases hkq : (⟨x₁.1 / 3, by omega⟩ : Fin c) = ⟨x₂.1 / 3, by omega⟩
        · rw [hkq] at h1X; exact hX_disj_self _ v h1X h2X
        · exact (hX_disj_blk _ _ hkq v (Or.inl h1X)).2 h2X
      · rcases (mem_cbSlice_iff _ v).mp h2B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h1X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k1, h11, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨k2, _, h22, hk2, heq⟩
        exact htop_disj_bot _ _ k2 k1 hk2 hk1 (by omega) (by omega) heq
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ hbot_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- `mod 3 = 2` vs `sep`
      rcases (mem_cbSlice_iff _ v).mp hv2 with ⟨_, _, _, hk2, rfl⟩
      simp only [List.mem_append] at hv1
      rcases hv1 with (hT | hX) | hB
      · rcases (mem_cbSlice_iff _ _).mp hT with ⟨_, _, _, hk1, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).2.1)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · exact hX_disj_sep _ _ _ (Or.inr hX) (List.getElem_mem hk2)
      · rcases (mem_cbSlice_iff _ _).mp hB with ⟨_, _, _, hk1, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcol_ne_sep _ _).2.2.1)
          (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- `mod 3 = 2` vs `mod 3 = 1`
      have htop_ne : topR ⟨x₁.1 / 3, by omega⟩ ≠ topL ⟨x₂.1 / 3, by omega⟩ := by
        by_cases hkq : (⟨x₁.1 / 3, by omega⟩ : Fin c) = ⟨x₂.1 / 3, by omega⟩
        · rw [hkq]; exact ne_of_gt (hord_top _).2.1
        · exact (hblk_col_ne _ _ hkq).2.2.1
      have hbot_ne : botL ⟨x₁.1 / 3, by omega⟩ ≠ botR ⟨x₂.1 / 3, by omega⟩ := by
        by_cases hkq : (⟨x₁.1 / 3, by omega⟩ : Fin c) = ⟨x₂.1 / 3, by omega⟩
        · rw [hkq]; exact ne_of_lt (hord_bot _).2.1
        · exact (hblk_col_ne _ _ hkq).2.2.2.2.2.1
      simp only [List.mem_append] at hv1 hv2
      rcases hv1 with (h1T | h1X) | h1B <;> rcases hv2 with (h2T | h2X) | h2B
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ htop_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k1, _, h12, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨k2, h21, _, hk2, heq⟩
        exact htop_disj_bot _ _ k1 k2 hk1 hk2 (by omega) (by omega) heq.symm
      · rcases (mem_cbSlice_iff _ v).mp h2T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h1X)
      · by_cases hkq : (⟨x₁.1 / 3, by omega⟩ : Fin c) = ⟨x₂.1 / 3, by omega⟩
        · rw [hkq] at h1X; exact hX_disj_self _ v h2X h1X
        · exact (hX_disj_blk _ _ hkq v (Or.inr h1X)).1 h2X
      · rcases (mem_cbSlice_iff _ v).mp h2B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h1X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k1, h11, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨k2, _, h22, hk2, heq⟩
        exact htop_disj_bot _ _ k2 k1 hk2 hk1 (by omega) (by omega) heq
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX1_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ hbot_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
    · -- both `mod 3 = 2`: `x₁ / 3 ≠ x₂ / 3`!
      have hne_k : (⟨x₁.1 / 3, by omega⟩ : Fin c) ≠ ⟨x₂.1 / 3, by omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      have htop_ne : topR ⟨x₁.1 / 3, by omega⟩ ≠ topR ⟨x₂.1 / 3, by omega⟩ := (hblk_col_ne _ _ hne_k).2.2.2.1
      have hbot_ne : botL ⟨x₁.1 / 3, by omega⟩ ≠ botL ⟨x₂.1 / 3, by omega⟩ := (hblk_col_ne _ _ hne_k).2.2.2.2.1
      simp only [List.mem_append] at hv1 hv2
      rcases hv1 with (h1T | h1X) | h1B <;> rcases hv2 with (h2T | h2X) | h2B
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ htop_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1T with ⟨k1, _, h12, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨k2, h21, _, hk2, heq⟩
        exact htop_disj_bot _ _ k1 k2 hk1 hk2 (by omega) (by omega) heq.symm
      · rcases (mem_cbSlice_iff _ v).mp h2T with ⟨k, _, hk2, hklt, rfl⟩
        exact htop_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h1X)
      · exact (hX_disj_blk _ _ hne_k v (Or.inr h1X)).2 h2X
      · rcases (mem_cbSlice_iff _ v).mp h2B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h1X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k1, h11, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2T with ⟨k2, _, h22, hk2, heq⟩
        exact htop_disj_bot _ _ k2 k1 hk2 hk1 (by omega) (by omega) heq
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨k, hk1, _, hklt, rfl⟩
        exact hbot_not_CI0 _ k hklt (by omega) (hX2_CI _ _ h2X)
      · rcases (mem_cbSlice_iff _ v).mp h1B with ⟨_, _, _, hk1, rfl⟩
        rcases (mem_cbSlice_iff _ _).mp h2B with ⟨_, _, _, hk2, heq⟩
        exact Set.disjoint_left.mp (D.hpO_disj _ _ hbot_ne) (List.getElem_mem hk1) (heq ▸ List.getElem_mem hk2)
  -- Build the branch sets `M0` (`edge` witnesses are attached after `hedge_adj`)!
  have hring_part_disj : ∀ (y₁ y₂ : ℕ) (hy₁ : y₁ < 2 * p) (hy₂ : y₂ < 2 * p) (x₁ x₂ : Fin W),
      (y₁ ≠ y₂ ∨ x₁ ≠ x₂) → ∀ v,
      (v ∈ contactList y₁ hy₁ x₁ ∨ v ∈ hArcList y₁ hy₁ x₁) →
      v ∉ contactList y₂ hy₂ x₂ ∧ v ∉ hArcList y₂ hy₂ x₂ := by
    intro y₁ y₂ hy₁ hy₂ x₁ x₂ hne v hv1
    have hv1C : v ∈ (C (rowRing y₁ hy₁)).verts := hv1.elim (hcontact_mem_C y₁ hy₁ x₁ v) (hhArc_mem_C y₁ hy₁ x₁ v)
    by_cases hsameR : rowRing y₁ hy₁ = rowRing y₂ hy₂
    · -- Same cycle: either `y₁ = y₂` (and `x₁ ≠ x₂`) or one is `< p` and one is `≥ p`!
      let r := rowRing y₁ hy₁
      have hnd : ((D.ringCyc r).verts.rotate (D.rot r)).Nodup := List.nodup_rotate.mpr (D.hringCyc_isCycle r).2.2.1
      have hidx_range : ∀ (y : ℕ) (hy : y < 2 * p) (hr : rowRing y hy = r) (x : Fin W) (u : ℕ),
          (u ∈ contactList y hy x ∨ u ∈ hArcList y hy x) →
          ∃ t, ∃ ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length,
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht = u ∧
            (y < p → D.cLo r ⟨(colTop x).1, by omega⟩ ≤ t ∧
              (∀ hx : x.1 + 1 < W, t < D.cLo r ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩) ∧
              (¬ x.1 + 1 < W → t ≤ D.cHi r ⟨(colTop x).1, by omega⟩)) ∧
            (¬ y < p →
              (∀ hx : x.1 + 1 < W, D.cHi r ⟨2 * w - 1 - (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩ < t) ∧
              (¬ x.1 + 1 < W → D.cLo r ⟨2 * w - 1 - (colBot x).1, by omega⟩ ≤ t) ∧
              t ≤ D.cHi r ⟨2 * w - 1 - (colBot x).1, by omega⟩) := by
        intro y hy hr x u hu
        have hcong : ∀ {r' : Fin s} (h : r' = r) {t : ℕ} (ht1 : t < ((D.ringCyc r').verts.rotate (D.rot r')).length)
            (ht2 : t < ((D.ringCyc r).verts.rotate (D.rot r)).length),
            ((D.ringCyc r').verts.rotate (D.rot r'))[t]'ht1 = ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht2 := by
          rintro _ rfl _ _ _; rfl
        rcases hu with hC | hH
        · dsimp only [contactList, cbContactList] at hC
          split_ifs at hC with hyp
          · rcases (mem_cbSlice_iff _ u).mp hC with ⟨t, ht1, ht2, htlt, rfl⟩
            refine ⟨t, hr ▸ htlt, (hcong hr _ _).symm, fun _ => ⟨hr ▸ ht1, fun hx => ?_, fun _ => hr ▸ ht2⟩, fun h => (h hyp).elim⟩
            have hlt := D.hc_strict r (show (⟨(colTop x).1, by omega⟩ : Fin (2 * w)) < ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩ from
              Fin.mk_lt_mk.mpr (hcolTop_sm (Fin.mk_lt_mk.mpr (by omega))))
            have ht2' : t ≤ D.cHi r ⟨(colTop x).1, by omega⟩ := hr ▸ ht2; omega
          · rcases (mem_cbSlice_iff _ u).mp hC with ⟨t, ht1, ht2, htlt, rfl⟩
            refine ⟨t, hr ▸ htlt, (hcong hr _ _).symm, fun h => (hyp h).elim, fun _ => ⟨fun hx => ?_, fun _ => hr ▸ ht1, hr ▸ ht2⟩⟩
            have hlt := D.hc_strict r (show (⟨2 * w - 1 - (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩ : Fin (2 * w)) <
                ⟨2 * w - 1 - (colBot x).1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := hcolBot_sm (show x < ⟨x.1 + 1, hx⟩ from Fin.mk_lt_mk.mpr (by omega)); omega))
            have ht1' : D.cLo r ⟨2 * w - 1 - (colBot x).1, by omega⟩ ≤ t := hr ▸ ht1; omega
        · dsimp only [hArcList, cbHArcList] at hH
          split_ifs at hH with hx hyp
          · rcases (mem_cbSlice_iff _ u).mp hH with ⟨t, ht1, ht2, htlt, rfl⟩
            have hb1 := D.hc_bounds r ⟨(colTop x).1, by omega⟩
            have hs12 := D.hc_strict r (show (⟨(colTop x).1, by omega⟩ : Fin (2 * w)) < ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩ from
              Fin.mk_lt_mk.mpr (hcolTop_sm (Fin.mk_lt_mk.mpr (by omega))))
            have ht1' : D.cHi r ⟨(colTop x).1, by omega⟩ + 1 ≤ t := hr ▸ ht1
            have ht2' : t ≤ D.cLo r ⟨(colTop ⟨x.1 + 1, hx⟩).1, by omega⟩ - 1 := hr ▸ ht2
            refine ⟨t, hr ▸ htlt, (hcong hr _ _).symm, fun _ => ⟨by omega, fun _ => by omega, fun hn => (hn hx).elim⟩, fun h => (h hyp).elim⟩
          · rcases (mem_cbSlice_iff _ u).mp hH with ⟨t, ht1, ht2, htlt, rfl⟩
            have hb2 := D.hc_bounds r ⟨2 * w - 1 - (colBot x).1, by omega⟩
            have hs12 := D.hc_strict r (show (⟨2 * w - 1 - (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩ : Fin (2 * w)) <
                ⟨2 * w - 1 - (colBot x).1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := hcolBot_sm (show x < ⟨x.1 + 1, hx⟩ from Fin.mk_lt_mk.mpr (by omega)); omega))
            have ht1' : D.cHi r ⟨2 * w - 1 - (colBot ⟨x.1 + 1, hx⟩).1, by omega⟩ + 1 ≤ t := hr ▸ ht1
            have ht2' : t ≤ D.cLo r ⟨2 * w - 1 - (colBot x).1, by omega⟩ - 1 := hr ▸ ht2
            refine ⟨t, hr ▸ htlt, (hcong hr _ _).symm, fun h => (hyp h).elim, fun _ => ⟨fun _ => by omega, fun hn => (hn hx).elim, by omega⟩⟩
          · simp at hH
      obtain ⟨t1, ht1lt, ht1eq, ht1X, ht1Y⟩ := hidx_range y₁ hy₁ rfl x₁ v hv1
      have hcontra : ∀ (hv2 : v ∈ contactList y₂ hy₂ x₂ ∨ v ∈ hArcList y₂ hy₂ x₂), False := by
        intro hv2
        obtain ⟨t2, ht2lt, ht2eq, ht2X, ht2Y⟩ := hidx_range y₂ hy₂ hsameR.symm x₂ v hv2
        have hteq : t1 = t2 := (hnd.getElem_inj_iff).mp (ht1eq.trans ht2eq.symm)
        subst hteq
        by_cases hp1 : y₁ < p <;> by_cases hp2 : y₂ < p
        · have hy_eq : y₁ = y₂ := by
            have := congrArg Fin.val hsameR; dsimp [rowRing, cbRowRing] at this; rw [ite_eq_left hp1, ite_eq_left hp2] at this; dsimp only at this; omega
          have hx_ne : x₁ ≠ x₂ := hne.resolve_left (not_not.mpr hy_eq)
          have h1 := ht1X hp1; have h2 := ht2X hp2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hx_ne) with hlt | hlt
          · have hx1 : x₁.1 + 1 < W := by omega
            have hle : colTop ⟨x₁.1 + 1, hx1⟩ ≤ colTop x₂ := by
              by_cases heq : x₁.1 + 1 = x₂.1
              · exact le_of_eq (congrArg colTop (Fin.ext heq))
              · exact le_of_lt (hcolTop_sm (Fin.mk_lt_mk.mpr (by omega)))
            have hclo : D.cLo r ⟨(colTop ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ ≤ D.cLo r ⟨(colTop x₂).1, by omega⟩ := by
              by_cases heq : colTop ⟨x₁.1 + 1, hx1⟩ = colTop x₂
              · exact le_of_eq (congrArg (D.cLo r) (Fin.ext (by dsimp only; exact congrArg Fin.val heq)))
              · have := D.hc_strict r (show (⟨(colTop ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ : Fin (2 * w)) < ⟨(colTop x₂).1, by omega⟩ from
                  Fin.mk_lt_mk.mpr (Fin.lt_def.mp (lt_of_le_of_ne hle heq)))
                have := (D.hc_bounds r ⟨(colTop ⟨x₁.1 + 1, hx1⟩).1, by omega⟩).1; omega
            have := h1.2.1 hx1; omega
          · have hx2 : x₂.1 + 1 < W := by omega
            have hle : colTop ⟨x₂.1 + 1, hx2⟩ ≤ colTop x₁ := by
              by_cases heq : x₂.1 + 1 = x₁.1
              · exact le_of_eq (congrArg colTop (Fin.ext heq))
              · exact le_of_lt (hcolTop_sm (Fin.mk_lt_mk.mpr (by omega)))
            have hclo : D.cLo r ⟨(colTop ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ ≤ D.cLo r ⟨(colTop x₁).1, by omega⟩ := by
              by_cases heq : colTop ⟨x₂.1 + 1, hx2⟩ = colTop x₁
              · exact le_of_eq (congrArg (D.cLo r) (Fin.ext (by dsimp only; exact congrArg Fin.val heq)))
              · have := D.hc_strict r (show (⟨(colTop ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ : Fin (2 * w)) < ⟨(colTop x₁).1, by omega⟩ from
                  Fin.mk_lt_mk.mpr (Fin.lt_def.mp (lt_of_le_of_ne hle heq)))
                have := (D.hc_bounds r ⟨(colTop ⟨x₂.1 + 1, hx2⟩).1, by omega⟩).1; omega
            have := h2.2.1 hx2; omega
        · -- `y₁ < p`, `y₂ ≥ p`: `t1 < cLo (2w - 1 - ...)`!
          have h1 := ht1X hp1; have h2 := ht2Y hp2
          have hhi1 : t1 ≤ D.cHi r ⟨w - 1, by have := D.hw_pos; omega⟩ := by
            by_cases hx1 : x₁.1 + 1 < W
            · have hlt1 := h1.2.1 hx1
              have hle : (colTop ⟨x₁.1 + 1, hx1⟩).1 ≤ w - 1 := by omega
              by_cases heq : (colTop ⟨x₁.1 + 1, hx1⟩).1 = w - 1
              · have hbd := (D.hc_bounds r ⟨w - 1, by have := D.hw_pos; omega⟩).1
                have hf : (⟨(colTop ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ : Fin (2 * w)) = ⟨w - 1, by have := D.hw_pos; omega⟩ := Fin.ext heq
                rw [hf] at hlt1; omega
              · have := D.hc_strict r (show (⟨(colTop ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ : Fin (2 * w)) < ⟨w - 1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨(colTop ⟨x₁.1 + 1, hx1⟩).1, by omega⟩).1
                have := (D.hc_bounds r ⟨w - 1, by have := D.hw_pos; omega⟩).1; omega
            · have := h1.2.2 hx1
              by_cases heq : (colTop x₁).1 = w - 1
              · have hf : (⟨(colTop x₁).1, by omega⟩ : Fin (2 * w)) = ⟨w - 1, by have := D.hw_pos; omega⟩ := Fin.ext heq
                rw [hf] at this; exact this
              · have := D.hc_strict r (show (⟨(colTop x₁).1, by omega⟩ : Fin (2 * w)) < ⟨w - 1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨w - 1, by have := D.hw_pos; omega⟩).1; omega
          have hlo2 : D.cLo r ⟨w, by have := D.hw_pos; omega⟩ ≤ t1 := by
            by_cases hx2 : x₂.1 + 1 < W
            · have hlt2 := h2.1 hx2
              have hge : w ≤ 2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1 := by omega
              by_cases heq : w = 2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1
              · have hf : (⟨2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ : Fin (2 * w)) = ⟨w, by have := D.hw_pos; omega⟩ := Fin.ext heq.symm
                have hbd := (D.hc_bounds r ⟨w, by have := D.hw_pos; omega⟩).1
                rw [hf] at hlt2; omega
              · have := D.hc_strict r (show (⟨w, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨w, by have := D.hw_pos; omega⟩).1
                have := (D.hc_bounds r ⟨2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1, by omega⟩).1; omega
            · have := h2.2.1 hx2
              by_cases heq : w = 2 * w - 1 - (colBot x₂).1
              · have hf : (⟨2 * w - 1 - (colBot x₂).1, by omega⟩ : Fin (2 * w)) = ⟨w, by have := D.hw_pos; omega⟩ := Fin.ext heq.symm
                rw [hf] at this; exact this
              · have := D.hc_strict r (show (⟨w, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colBot x₂).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨w, by have := D.hw_pos; omega⟩).1; omega
          have hsep := D.hc_strict r (show (⟨w - 1, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨w, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by have := D.hw_pos; omega))
          omega
        · -- `y₁ ≥ p`, `y₂ < p`: symmetric!
          have h1 := ht1Y hp1; have h2 := ht2X hp2
          have hhi2 : t1 ≤ D.cHi r ⟨w - 1, by have := D.hw_pos; omega⟩ := by
            by_cases hx2 : x₂.1 + 1 < W
            · have hlt2 := h2.2.1 hx2
              by_cases heq : (colTop ⟨x₂.1 + 1, hx2⟩).1 = w - 1
              · have hf : (⟨(colTop ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ : Fin (2 * w)) = ⟨w - 1, by have := D.hw_pos; omega⟩ := Fin.ext heq
                have hbd := (D.hc_bounds r ⟨w - 1, by have := D.hw_pos; omega⟩).1
                rw [hf] at hlt2; omega
              · have := D.hc_strict r (show (⟨(colTop ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ : Fin (2 * w)) < ⟨w - 1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨(colTop ⟨x₂.1 + 1, hx2⟩).1, by omega⟩).1
                have := (D.hc_bounds r ⟨w - 1, by have := D.hw_pos; omega⟩).1; omega
            · have := h2.2.2 hx2
              by_cases heq : (colTop x₂).1 = w - 1
              · have hf : (⟨(colTop x₂).1, by omega⟩ : Fin (2 * w)) = ⟨w - 1, by have := D.hw_pos; omega⟩ := Fin.ext heq
                rw [hf] at this; exact this
              · have := D.hc_strict r (show (⟨(colTop x₂).1, by omega⟩ : Fin (2 * w)) < ⟨w - 1, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨w - 1, by have := D.hw_pos; omega⟩).1; omega
          have hlo1 : D.cLo r ⟨w, by have := D.hw_pos; omega⟩ ≤ t1 := by
            by_cases hx1 : x₁.1 + 1 < W
            · have hlt1 := h1.1 hx1
              by_cases heq : w = 2 * w - 1 - (colBot ⟨x₁.1 + 1, hx1⟩).1
              · have hf : (⟨2 * w - 1 - (colBot ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ : Fin (2 * w)) = ⟨w, by have := D.hw_pos; omega⟩ := Fin.ext heq.symm
                have hbd := (D.hc_bounds r ⟨w, by have := D.hw_pos; omega⟩).1
                rw [hf] at hlt1; omega
              · have := D.hc_strict r (show (⟨w, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colBot ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨w, by have := D.hw_pos; omega⟩).1
                have := (D.hc_bounds r ⟨2 * w - 1 - (colBot ⟨x₁.1 + 1, hx1⟩).1, by omega⟩).1; omega
            · have := h1.2.1 hx1
              by_cases heq : w = 2 * w - 1 - (colBot x₁).1
              · have hf : (⟨2 * w - 1 - (colBot x₁).1, by omega⟩ : Fin (2 * w)) = ⟨w, by have := D.hw_pos; omega⟩ := Fin.ext heq.symm
                rw [hf] at this; exact this
              · have := D.hc_strict r (show (⟨w, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨2 * w - 1 - (colBot x₁).1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
                have := (D.hc_bounds r ⟨w, by have := D.hw_pos; omega⟩).1; omega
          have hsep := D.hc_strict r (show (⟨w - 1, by have := D.hw_pos; omega⟩ : Fin (2 * w)) < ⟨w, by have := D.hw_pos; omega⟩ from Fin.mk_lt_mk.mpr (by have := D.hw_pos; omega))
          omega
        · -- both `≥ p`: `y₁ = y₂` and `x₁ ≠ x₂`!
          have hy_eq : y₁ = y₂ := by
            have := congrArg Fin.val hsameR; dsimp [rowRing, cbRowRing] at this; rw [ite_eq_right hp1, ite_eq_right hp2] at this; dsimp only at this; omega
          have hx_ne : x₁ ≠ x₂ := hne.resolve_left (not_not.mpr hy_eq)
          have h1 := ht1Y hp1; have h2 := ht2Y hp2
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hx_ne) with hlt | hlt
          · have hx1 : x₁.1 + 1 < W := by omega
            have hle : colBot ⟨x₁.1 + 1, hx1⟩ ≤ colBot x₂ := by
              by_cases heq : x₁.1 + 1 = x₂.1
              · exact le_of_eq (congrArg colBot (Fin.ext heq))
              · exact le_of_lt (hcolBot_sm (Fin.mk_lt_mk.mpr (by omega)))
            have hchi : D.cHi r ⟨2 * w - 1 - (colBot x₂).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - (colBot ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ := by
              by_cases heq : colBot ⟨x₁.1 + 1, hx1⟩ = colBot x₂
              · exact le_of_eq (congrArg (D.cHi r) (Fin.ext (by dsimp only; have := congrArg Fin.val heq; omega)))
              · have := D.hc_strict r (show (⟨2 * w - 1 - (colBot x₂).1, by omega⟩ : Fin (2 * w)) <
                    ⟨2 * w - 1 - (colBot ⟨x₁.1 + 1, hx1⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp (lt_of_le_of_ne hle heq); omega))
                have := (D.hc_bounds r ⟨2 * w - 1 - (colBot ⟨x₁.1 + 1, hx1⟩).1, by omega⟩).1; omega
            have := h1.1 hx1; omega
          · have hx2 : x₂.1 + 1 < W := by omega
            have hle : colBot ⟨x₂.1 + 1, hx2⟩ ≤ colBot x₁ := by
              by_cases heq : x₂.1 + 1 = x₁.1
              · exact le_of_eq (congrArg colBot (Fin.ext heq))
              · exact le_of_lt (hcolBot_sm (Fin.mk_lt_mk.mpr (by omega)))
            have hchi : D.cHi r ⟨2 * w - 1 - (colBot x₁).1, by omega⟩ ≤ D.cHi r ⟨2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ := by
              by_cases heq : colBot ⟨x₂.1 + 1, hx2⟩ = colBot x₁
              · exact le_of_eq (congrArg (D.cHi r) (Fin.ext (by dsimp only; have := congrArg Fin.val heq; omega)))
              · have := D.hc_strict r (show (⟨2 * w - 1 - (colBot x₁).1, by omega⟩ : Fin (2 * w)) <
                    ⟨2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1, by omega⟩ from Fin.mk_lt_mk.mpr (by have := Fin.lt_def.mp (lt_of_le_of_ne hle heq); omega))
                have := (D.hc_bounds r ⟨2 * w - 1 - (colBot ⟨x₂.1 + 1, hx2⟩).1, by omega⟩).1; omega
            have := h2.1 hx2; omega
      exact ⟨fun h => hcontra (Or.inl h), fun h => hcontra (Or.inr h)⟩
    · exact ⟨fun h => Set.disjoint_left.mp (hN.disjoint _ _ hsameR) hv1C (hcontact_mem_C y₂ hy₂ x₂ v h),
             fun h => Set.disjoint_left.mp (hN.disjoint _ _ hsameR) hv1C (hhArc_mem_C y₂ hy₂ x₂ v h)⟩
  -- Helper: distinct `vSegList` are pairwise vertex-disjoint!
  have hvSeg_disj : ∀ (y₁ y₂ : ℕ) (hy₁ : y₁ < 2 * p) (hy₂ : y₂ < 2 * p) (x₁ x₂ : Fin W),
      (y₁ ≠ y₂ ∨ x₁ ≠ x₂) → ∀ v ∈ vSegList y₁ hy₁ x₁, v ∉ vSegList y₂ hy₂ x₂ := by
    intro y₁ y₂ hy₁ hy₂ x₁ x₂ hne v hv1 hv2
    have h1 := hvSeg_not_ring y₁ hy₁ x₁ v hv1
    have h2 := hvSeg_not_ring y₂ hy₂ x₂ v hv2
    by_cases hp1 : y₁ < p <;> by_cases hp2 : y₂ < p
    · obtain ⟨_, _, k1, hk1l, hk1h, hk1lt, rfl⟩ := h1.2.2.1 hp1
      obtain ⟨_, _, k2, hk2l, hk2h, hk2lt, heq⟩ := h2.2.2.1 hp2
      by_cases hx : x₁ = x₂
      · subst hx
        have hkeq := ((D.hpO_path (colTop x₁)).1.2.1.getElem_inj_iff).mp heq.symm
        have hy_ne : y₁ ≠ y₂ := hne.resolve_right (not_not.mpr rfl)
        rcases lt_or_gt_of_ne hy_ne with hlt | hlt
        · have hle : (⟨r₀ + p - y₂, by omega⟩ : Fin s) ≤ ⟨r₀ + p - (y₁ + 1), by omega⟩ := Fin.mk_le_mk.mpr (by omega)
          have hord : D.xLo (colTop x₁) ⟨r₀ + p - (y₁ + 1), by omega⟩ ≤ D.xHi (colTop x₁) ⟨r₀ + p - y₂, by omega⟩ := by
            by_cases he : r₀ + p - y₂ = r₀ + p - (y₁ + 1)
            · have hf : (⟨r₀ + p - y₂, by omega⟩ : Fin s) = ⟨r₀ + p - (y₁ + 1), by omega⟩ := Fin.ext he
              rw [hf]; exact (D.hxy_ord (colTop x₁) _).1
            · have := (D.hxy_ring_ord (colTop x₁) (show (⟨r₀ + p - y₂, by omega⟩ : Fin s) < ⟨r₀ + p - (y₁ + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
              have := D.hxy_ord (colTop x₁) ⟨r₀ + p - (y₁ + 1), by omega⟩
              have := D.hxy_ord (colTop x₁) ⟨r₀ + p - y₂, by omega⟩; omega
          omega
        · have hord : D.xLo (colTop x₁) ⟨r₀ + p - (y₂ + 1), by omega⟩ ≤ D.xHi (colTop x₁) ⟨r₀ + p - y₁, by omega⟩ := by
            by_cases he : r₀ + p - y₁ = r₀ + p - (y₂ + 1)
            · have hf : (⟨r₀ + p - y₁, by omega⟩ : Fin s) = ⟨r₀ + p - (y₂ + 1), by omega⟩ := Fin.ext he
              rw [hf]; exact (D.hxy_ord (colTop x₁) _).1
            · have := (D.hxy_ring_ord (colTop x₁) (show (⟨r₀ + p - y₁, by omega⟩ : Fin s) < ⟨r₀ + p - (y₂ + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
              have := D.hxy_ord (colTop x₁) ⟨r₀ + p - (y₂ + 1), by omega⟩
              have := D.hxy_ord (colTop x₁) ⟨r₀ + p - y₁, by omega⟩; omega
          omega
      · exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcolTop_sm.injective.ne hx))
          (List.getElem_mem hk1lt) (heq ▸ List.getElem_mem hk2lt)
    · obtain ⟨hy1, _, k1, _, hk1h, hk1lt, rfl⟩ := h1.2.2.1 hp1
      obtain ⟨_, _, k2, hk2l, _, hk2lt, heq⟩ := h2.2.2.2 (by omega)
      by_cases hi : colTop x₁ = colBot x₂
      · have heq' : (D.pO (colTop x₁)).verts[k1]'hk1lt = (D.pO (colTop x₁)).verts[k2]'(hi ▸ hk2lt) := by
          simpa [hi] using heq.symm
        have hkeq := ((D.hpO_path (colTop x₁)).1.2.1.getElem_inj_iff).mp heq'
        have hr1 := (D.hxy_ring_ord (colTop x₁) (show r0 < ⟨r₀ + p - (y₁ + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
        have hr2 := (D.hxy_ring_ord (colTop x₁) (show r0 < ⟨r₀ + 1 + (y₂ - p), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
        have ho0 := D.hxy_ord (colTop x₁) r0
        have ho1 := D.hxy_ord (colTop x₁) ⟨r₀ + p - (y₁ + 1), by omega⟩
        have ho2 := D.hxy_ord (colBot x₂) ⟨r₀ + 1 + (y₂ - p), by omega⟩
        rw [← hi] at ho2 hk2l; omega
      · exact Set.disjoint_left.mp (D.hpO_disj _ _ hi) (List.getElem_mem hk1lt) (heq ▸ List.getElem_mem hk2lt)
    · obtain ⟨_, _, k1, hk1l, _, hk1lt, rfl⟩ := h1.2.2.2 (by omega)
      obtain ⟨hy2, _, k2, _, hk2h, hk2lt, heq⟩ := h2.2.2.1 hp2
      by_cases hi : colBot x₁ = colTop x₂
      · have heq' : (D.pO (colBot x₁)).verts[k1]'hk1lt = (D.pO (colBot x₁)).verts[k2]'(hi ▸ hk2lt) := by
          simpa [hi] using heq.symm
        have hkeq := ((D.hpO_path (colBot x₁)).1.2.1.getElem_inj_iff).mp heq'
        have hr1 := (D.hxy_ring_ord (colBot x₁) (show r0 < ⟨r₀ + 1 + (y₁ - p), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
        have hr2 := (D.hxy_ring_ord (colBot x₁) (show r0 < ⟨r₀ + p - (y₂ + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).1
        have ho0 := D.hxy_ord (colBot x₁) r0
        have ho1 := D.hxy_ord (colBot x₁) ⟨r₀ + 1 + (y₁ - p), by omega⟩
        have ho2 := D.hxy_ord (colTop x₂) ⟨r₀ + p - (y₂ + 1), by omega⟩
        rw [← hi] at ho2 hk2h; omega
      · exact Set.disjoint_left.mp (D.hpO_disj _ _ hi) (List.getElem_mem hk1lt) (heq ▸ List.getElem_mem hk2lt)
    · obtain ⟨_, _, k1, hk1l, hk1h, hk1lt, rfl⟩ := h1.2.2.2 (by omega)
      obtain ⟨_, _, k2, hk2l, hk2h, hk2lt, heq⟩ := h2.2.2.2 (by omega)
      by_cases hx : x₁ = x₂
      · subst hx
        have hkeq := ((D.hpO_path (colBot x₁)).1.2.1.getElem_inj_iff).mp heq.symm
        have hy_ne : y₁ ≠ y₂ := hne.resolve_right (not_not.mpr rfl)
        rcases lt_or_gt_of_ne hy_ne with hlt | hlt
        · have hord : D.yLo (colBot x₁) ⟨r₀ + 1 + (y₁ + 1 - p), by omega⟩ ≤ D.yHi (colBot x₁) ⟨r₀ + 1 + (y₂ - p), by omega⟩ := by
            by_cases he : r₀ + 1 + (y₁ + 1 - p) = r₀ + 1 + (y₂ - p)
            · have hf : (⟨r₀ + 1 + (y₁ + 1 - p), by omega⟩ : Fin s) = ⟨r₀ + 1 + (y₂ - p), by omega⟩ := Fin.ext he
              rw [hf]; exact (D.hxy_ord (colBot x₁) _).2.2.2.1
            · have := (D.hxy_ring_ord (colBot x₁) (show (⟨r₀ + 1 + (y₁ + 1 - p), by omega⟩ : Fin s) < ⟨r₀ + 1 + (y₂ - p), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
              have := D.hxy_ord (colBot x₁) ⟨r₀ + 1 + (y₁ + 1 - p), by omega⟩
              have := D.hxy_ord (colBot x₁) ⟨r₀ + 1 + (y₂ - p), by omega⟩; omega
          omega
        · have hord : D.yLo (colBot x₁) ⟨r₀ + 1 + (y₂ + 1 - p), by omega⟩ ≤ D.yHi (colBot x₁) ⟨r₀ + 1 + (y₁ - p), by omega⟩ := by
            by_cases he : r₀ + 1 + (y₂ + 1 - p) = r₀ + 1 + (y₁ - p)
            · have hf : (⟨r₀ + 1 + (y₂ + 1 - p), by omega⟩ : Fin s) = ⟨r₀ + 1 + (y₁ - p), by omega⟩ := Fin.ext he
              rw [hf]; exact (D.hxy_ord (colBot x₁) _).2.2.2.1
            · have := (D.hxy_ring_ord (colBot x₁) (show (⟨r₀ + 1 + (y₂ + 1 - p), by omega⟩ : Fin s) < ⟨r₀ + 1 + (y₁ - p), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))).2
              have := D.hxy_ord (colBot x₁) ⟨r₀ + 1 + (y₂ + 1 - p), by omega⟩
              have := D.hxy_ord (colBot x₁) ⟨r₀ + 1 + (y₁ - p), by omega⟩; omega
          omega
      · exact Set.disjoint_left.mp (D.hpO_disj _ _ (hcolBot_sm.injective.ne hx))
          (List.getElem_mem hk1lt) (heq ▸ List.getElem_mem hk2lt)
  -- Helper: every vertex in `branch y hy x` is `< S.graph.n`.
  have hdiv_lt : ∀ u, u < (crossedGrid c (2 * p)).n → u / W < 2 * p := fun u hu => by
    dsimp [crossedGrid] at hu; dsimp only [W]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
  have hu_eq : ∀ u, u = crossedGridVertex c (u / W) (u % W) := fun u => by
    unfold crossedGridVertex gridVertex; dsimp only [W]
    rw [Nat.mul_comm (u / (3 * c + 1)) (3 * c + 1)]; exact (Nat.div_add_mod u (3 * c + 1)).symm
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Set.disjoint_left]
  intro v hv1 hv2
  let y₁ := u₁ / W; let x₁ : Fin W := ⟨u₁ % W, Nat.mod_lt _ (by dsimp [W]; omega)⟩
  let y₂ := u₂ / W; let x₂ : Fin W := ⟨u₂ % W, Nat.mod_lt _ (by dsimp [W]; omega)⟩
  have hy₁ : y₁ < 2 * p := hdiv_lt u₁ hu₁
  have hy₂ : y₂ < 2 * p := hdiv_lt u₂ hu₂
  have hu1_eq : u₁ = crossedGridVertex c y₁ x₁.1 := hu_eq u₁
  have hu2_eq : u₂ = crossedGridVertex c y₂ x₂.1 := hu_eq u₂
  rw [hu1_eq, hM_branch y₁ hy₁ x₁] at hv1
  rw [hu2_eq, hM_branch y₂ hy₂ x₂] at hv2
  have hne_yx : y₁ ≠ y₂ ∨ x₁ ≠ x₂ := by
    by_contra h; push Not at h
    exact hne (hu1_eq.trans (by rw [h.1, h.2]; exact hu2_eq.symm))
  simp only [Set.mem_ofPred_eq, branch, cbBranch, List.mem_append] at hv1 hv2
  have hr_ge1 : ∀ y (hy : y < 2 * p), r1 ≤ rowRing y hy := fun y hy => by
    dsimp [rowRing, cbRowRing, r1]; split_ifs <;> exact Fin.mk_le_mk.mpr (by omega)
  rcases hv1 with ((h1C | h1H) | h1V) | h1S <;> rcases hv2 with ((h2C | h2H) | h2V) | h2S
  · exact (hring_part_disj y₁ y₂ hy₁ hy₂ x₁ x₂ hne_yx v (Or.inl h1C)).1 h2C
  · exact (hring_part_disj y₁ y₂ hy₁ hy₂ x₁ x₂ hne_yx v (Or.inl h1C)).2 h2H
  · exact (hvSeg_not_ring y₂ hy₂ x₂ v h2V).1 _ (hcontact_mem_C y₁ hy₁ x₁ v h1C)
  · split_ifs at h2S with h2p
    · exact hseam_not_outer_ring x₂ v h2S _ (hr_ge1 y₁ hy₁) (hcontact_mem_C y₁ hy₁ x₁ v h1C)
    · simp at h2S
  · exact (hring_part_disj y₁ y₂ hy₁ hy₂ x₁ x₂ hne_yx v (Or.inr h1H)).1 h2C
  · exact (hring_part_disj y₁ y₂ hy₁ hy₂ x₁ x₂ hne_yx v (Or.inr h1H)).2 h2H
  · exact (hvSeg_not_ring y₂ hy₂ x₂ v h2V).1 _ (hhArc_mem_C y₁ hy₁ x₁ v h1H)
  · split_ifs at h2S with h2p
    · exact hseam_not_outer_ring x₂ v h2S _ (hr_ge1 y₁ hy₁) (hhArc_mem_C y₁ hy₁ x₁ v h1H)
    · simp at h2S
  · exact (hvSeg_not_ring y₁ hy₁ x₁ v h1V).1 _ (hcontact_mem_C y₂ hy₂ x₂ v h2C)
  · exact (hvSeg_not_ring y₁ hy₁ x₁ v h1V).1 _ (hhArc_mem_C y₂ hy₂ x₂ v h2H)
  · exact hvSeg_disj y₁ y₂ hy₁ hy₂ x₁ x₂ hne_yx v h1V h2V
  · split_ifs at h2S with h2p
    · exact hseam_disj_vSeg x₂ x₁ y₁ hy₁ v h2S h1V
    · simp at h2S
  · split_ifs at h1S with h1p
    · exact hseam_not_outer_ring x₁ v h1S _ (hr_ge1 y₂ hy₂) (hcontact_mem_C y₂ hy₂ x₂ v h2C)
    · simp at h1S
  · split_ifs at h1S with h1p
    · exact hseam_not_outer_ring x₁ v h1S _ (hr_ge1 y₂ hy₂) (hhArc_mem_C y₂ hy₂ x₂ v h2H)
    · simp at h1S
  · split_ifs at h1S with h1p
    · exact hseam_disj_vSeg x₁ x₂ y₂ hy₂ v h1S h2V
    · simp at h1S
  · split_ifs at h1S with h1p <;> split_ifs at h2S with h2p
    · exact hseam_disj x₁ x₂ (hne_yx.resolve_left (not_not.mpr (h1p.trans h2p.symm))) v h1S h2S
    · simp at h2S
    · simp at h1S
    · simp at h1S

end

end Wall

end MinorDecomp
