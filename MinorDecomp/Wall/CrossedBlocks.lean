module

public import MinorDecomp.Wall.OrthView
import MinorDecomp.Wall.CrossedBlocksBase
import MinorDecomp.Wall.CrossedBlocksDisj
import MinorDecomp.Wall.CrossesClique
import MinorDecomp.Planar.Statement
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Range
import MinorDecomp.Wram.FastArithHook

/-!
# Crossed-grid minors from disjoint crossed seam blocks (`[GSW, Lemma 7.1]`)

Constructs a `MinorModel` of `crossedGrid c (2 * p)` in `S.graph` for any `OrthFullView`
(`revY = true` planar or `revY = false` crosscap) and deduces a contradiction against
`¬ (completeGraph p).HasMinor S.graph` via `kt_from_crosses` (`[GSW, Lemma 4.2]`).
-/

namespace MinorDecomp

namespace Wall

public section

/-- Unified crossed-grid minor construction for `OrthFullView` (`revY = true` planar,
`revY = false` crosscap). -/
theorem OrthFullView.crossedGrid_minor {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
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
    (crossedGrid c (2 * p)).HasMinor S.graph := by
  let W := 3 * c + 1
  let r0 : Fin s := ⟨r₀, by omega⟩
  let r1 : Fin s := ⟨r₀ + 1, by omega⟩
  let colTop : Fin W → Fin w := cbColTop sep topL topR
  let colBot : Fin W → Fin w := cbColBot sep botL botR
  let rowRing : (y : ℕ) → y < 2 * p → Fin s := cbRowRing hrp
  let contactList := cbContactList D colTop colBot rowRing
  let hArcList := cbHArcList D colTop colBot rowRing
  let vSegList := cbVSegList D hrp colTop colBot
  let seamList := cbSeamList D r0 r1 sep topL topR botL botR X1 X2
  let branch := cbBranch D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
  let M0 := cbM0 D hrp r0 r1 colTop colBot rowRing sep topL topR botL botR X1 X2
  obtain ⟨_, hcolTop_sm, hcolBot_sm, _, hM_branch, hov_adj, hmem_contact_X, hmem_contact_Y⟩ :=
    cbM0_basics hCyl D hp hrp hc sep topL topR botL botR hord_top hord_bot X1 X2
  change StrictMono colTop at hcolTop_sm
  change StrictMono colBot at hcolBot_sm
  change ∀ (y : ℕ) (hy : y < 2 * p) (x : Fin W), M0.branchSet (crossedGridVertex c y x.1) = {v | v ∈ branch y hy x} at hM_branch
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colTop x)).verts.length),
    D.xLo (colTop x) (rowRing y hy) ≤ k → k ≤ D.xHi (colTop x) (rowRing y hy) →
    (D.pO (colTop x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_X
  change ∀ (y : ℕ) (hy : y < 2 * p) (_hyp : ¬ y < p) (x : Fin W) (k : ℕ) (hk : k < (D.pO (colBot x)).verts.length),
    D.yLo (colBot x) (rowRing y hy) ≤ k → k ≤ D.yHi (colBot x) (rowRing y hy) →
    (D.pO (colBot x)).verts[k]'hk ∈ contactList y hy x at hmem_contact_Y
  obtain ⟨hbranch_conn, hbranch_lt⟩ :=
    cbM0_conn_lt hCyl D hp hrp hc sep topL topR botL botR hord_top hord_bot X1 X2
      hX1_p hX2_p hX1_ends hX2_ends
  have hM0_disj :=
    cbM0_disj hCyl D hp hrp hc sep topL topR botL botR hord_top hord_bot X1 X2
      hX1_CI hX2_CI hX_disj_self hX_disj_blk hX_disj_sep
  have hedge_adj : ∀ j : Fin (crossedGrid c (2 * p)).m,
      ((crossedGrid c (2 * p)).edge j).1 < (crossedGrid c (2 * p)).n ∧
      ((crossedGrid c (2 * p)).edge j).2 < (crossedGrid c (2 * p)).n ∧
      ∃ a ∈ M0.branchSet ((crossedGrid c (2 * p)).edge j).1,
      ∃ b ∈ M0.branchSet ((crossedGrid c (2 * p)).edge j).2,
        S.graph.adj.Adj a b := by
    intro j
    let e := (crossedGrid c (2 * p)).edge j
    have hj_mem : e ∈ (crossedGrid c (2 * p)).edges := List.getElem_mem j.2
    have hmid : (2 * p) / 2 = p := by omega
    have hcond : 1 ≤ p ∧ p < 2 * p := ⟨hp, by omega⟩
    dsimp only [crossedGrid] at hj_mem
    simp only [hmid, hcond, and_self, ↓reduceIte, List.mem_append] at hj_mem
    change e.1 < (crossedGrid c (2 * p)).n ∧ e.2 < (crossedGrid c (2 * p)).n ∧
      ∃ a ∈ M0.branchSet e.1, ∃ b ∈ M0.branchSet e.2, S.graph.adj.Adj a b
    have hmem_B : ∀ {y : ℕ} {hy : y < 2 * p} {x : Fin W} {v : ℕ}, v ∈ branch y hy x →
        v ∈ M0.branchSet (crossedGridVertex c y x.1) := fun {y hy x _} h => by rw [hM_branch y hy x]; exact h
    rcases hj_mem with ((hhor | hver) | hbr) | hcr
    · -- Horizontal edge `(y, x) — (y, x + 1)`
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hhor
      rcases hhor with ⟨y, hy, x, hx, heq⟩
      rw [← heq]
      let xf : Fin W := ⟨x, by dsimp [W]; omega⟩
      let xf1 : Fin W := ⟨x + 1, by dsimp [W]; omega⟩
      let r := rowRing y hy
      refine ⟨gridVertex_lt hy xf.2, gridVertex_lt hy xf1.2, ?_⟩
      -- Helper for forward-ordered slots `q1 < q2` with `contact xf = q1`, `contact xf1 = q2`, `hArc xf = (cHi q1 .. cLo q2)`
      have hhor_fwd : ∀ (q1 q2 : Fin (2 * w)), q1 < q2 →
          (∀ t (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length), D.cLo r q1 ≤ t → t ≤ D.cHi r q1 →
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ contactList y hy xf) →
          (∀ t (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length), D.cLo r q2 ≤ t → t ≤ D.cHi r q2 →
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ contactList y hy xf1) →
          (∀ t (ht : t < ((D.ringCyc r).verts.rotate (D.rot r)).length), D.cHi r q1 + 1 ≤ t → t ≤ D.cLo r q2 - 1 →
            ((D.ringCyc r).verts.rotate (D.rot r))[t]'ht ∈ hArcList y hy xf) →
          ∃ a ∈ M0.branchSet (crossedGridVertex c y xf.1),
          ∃ b ∈ M0.branchSet (crossedGridVertex c y xf1.1), S.graph.adj.Adj a b := by
        intro q1 q2 hlt hc1 hc2 hh1
        have hs12 := D.hc_strict r hlt; have hb1 := D.hc_bounds r q1; have hb2 := D.hc_bounds r q2
        have hadj := hov_adj r (D.cLo r q2 - 1) (by omega)
        have hidx : D.cLo r q2 - 1 + 1 = D.cLo r q2 := by omega
        have hright := hc2 (D.cLo r q2) (by rw [List.length_rotate]; omega) le_rfl hb2.1
        by_cases hgap : D.cHi r q1 + 1 ≤ D.cLo r q2 - 1
        · have hleft := hh1 (D.cLo r q2 - 1) (by rw [List.length_rotate]; omega) hgap le_rfl
          exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hleft))),
            _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hright))),
            by simpa only [hidx] using hadj⟩
        · have heq_idx : D.cLo r q2 - 1 = D.cHi r q1 := by omega
          have hleft := hc1 (D.cHi r q1) (by rw [List.length_rotate]; omega) hb1.1 le_rfl
          exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hleft))),
            _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hright))),
            by simp only [hidx] at hadj; simpa only [heq_idx] using hadj⟩
      by_cases hyp : y < p
      · exact hhor_fwd ⟨(colTop xf).1, by omega⟩ ⟨(colTop xf1).1, by omega⟩
          (Fin.mk_lt_mk.mpr (hcolTop_sm (show xf < xf1 from Fin.mk_lt_mk.mpr (by omega))))
          (fun t ht h1 h2 => by dsimp only [contactList, cbContactList]; simp only [ite_eq_left hyp]; exact (mem_cbSlice_iff _ _).mpr ⟨t, h1, h2, ht, rfl⟩)
          (fun t ht h1 h2 => by dsimp only [contactList, cbContactList]; simp only [ite_eq_left hyp]; exact (mem_cbSlice_iff _ _).mpr ⟨t, h1, h2, ht, rfl⟩)
          (fun t ht h1 h2 => by dsimp only [hArcList, cbHArcList]; rw [dite_eq_left (by dsimp [xf, W]; omega)]; simp only [ite_eq_left hyp]; exact (mem_cbSlice_iff _ _).mpr ⟨t, h1, h2, ht, rfl⟩)
      · rcases Bool.eq_false_or_eq_true revY with hrev | hrev
        · let q1 := orthYSlot true w (colBot xf1)
          let q2 := orthYSlot true w (colBot xf)
          have hq1 : orthYSlot revY w (colBot xf1) = q1 := by rw [hrev]
          have hq2 : orthYSlot revY w (colBot xf) = q2 := by rw [hrev]
          have hqLo : orthYSlotLo revY w (colBot xf) (colBot xf1) = q1 := by rw [hrev]; rfl
          have hqHi : orthYSlotHi revY w (colBot xf) (colBot xf1) = q2 := by rw [hrev]; rfl
          have hs12 : D.cHi r q1 < D.cLo r q2 := by
            have := D.hc_strict r (orthYSlotLo_lt_Hi true w (hcolBot_sm (show xf < xf1 from Fin.mk_lt_mk.mpr (by omega))))
            simpa only [orthYSlotLo, orthYSlotHi, ↓reduceIte, q1, q2] using this
          have hb1 := D.hc_bounds r q1; have hb2 := D.hc_bounds r q2
          have hadj := (hov_adj r (D.cHi r q1) (by omega)).symm
          have hright : ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r q1]'(by rw [List.length_rotate]; omega) ∈ contactList y hy xf1 := by
            dsimp only [contactList, cbContactList]; simp only [ite_eq_right hyp]
            exact (mem_cbSlice_iff _ _).mpr ⟨_, by rw [hq1]; exact hb1.1, by rw [hq1], by rw [List.length_rotate]; dsimp only [r] at hb1 ⊢; omega, rfl⟩
          by_cases hgap : D.cHi r q1 + 1 ≤ D.cLo r q2 - 1
          · have hleft : ((D.ringCyc r).verts.rotate (D.rot r))[D.cHi r q1 + 1]'(by rw [List.length_rotate]; omega) ∈ hArcList y hy xf := by
              dsimp only [hArcList, cbHArcList]; rw [dite_eq_left (by dsimp [xf, W]; omega)]
              simp only [ite_eq_right hyp]
              have hL' : orthYSlotLo revY w (colBot xf) (colBot ⟨xf.1 + 1, by dsimp [xf, W]; omega⟩) = q1 := hqLo
              have hH' : orthYSlotHi revY w (colBot xf) (colBot ⟨xf.1 + 1, by dsimp [xf, W]; omega⟩) = q2 := hqHi
              exact (mem_cbSlice_iff _ _).mpr ⟨_, by rw [hL'], by rw [hH']; exact hgap, by rw [List.length_rotate]; dsimp only [r] at hb1 hb2 hs12 ⊢; omega, rfl⟩
            exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hleft))),
              _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hright))), hadj⟩
          · have heq_idx : D.cHi r q1 + 1 = D.cLo r q2 := by omega
            have hleft : ((D.ringCyc r).verts.rotate (D.rot r))[D.cLo r q2]'(by rw [List.length_rotate]; omega) ∈ contactList y hy xf := by
              dsimp only [contactList, cbContactList]; simp only [ite_eq_right hyp]
              exact (mem_cbSlice_iff _ _).mpr ⟨_, by rw [hq2], by rw [hq2]; exact hb2.1, by rw [List.length_rotate]; dsimp only [r] at hb2 ⊢; omega, rfl⟩
            exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hleft))),
              _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hright))),
              by simpa only [heq_idx] using hadj⟩
        · have hq1 : orthYSlot revY w (colBot xf) = orthYSlot false w (colBot xf) := by rw [hrev]
          have hq2 : orthYSlot revY w (colBot xf1) = orthYSlot false w (colBot xf1) := by rw [hrev]
          have hqLo : orthYSlotLo revY w (colBot xf) (colBot xf1) = orthYSlot false w (colBot xf) := by rw [hrev]; rfl
          have hqHi : orthYSlotHi revY w (colBot xf) (colBot xf1) = orthYSlot false w (colBot xf1) := by rw [hrev]; rfl
          exact hhor_fwd (orthYSlot false w (colBot xf)) (orthYSlot false w (colBot xf1))
            (by have := orthYSlotLo_lt_Hi false w (hcolBot_sm (show xf < xf1 from Fin.mk_lt_mk.mpr (by omega))); simpa [orthYSlotLo, orthYSlotHi] using this)
            (fun t ht h1 h2 => by dsimp only [contactList, cbContactList]; simp only [ite_eq_right hyp]; exact (mem_cbSlice_iff _ _).mpr ⟨t, by rw [hq1]; exact h1, by rw [hq1]; exact h2, ht, rfl⟩)
            (fun t ht h1 h2 => by dsimp only [contactList, cbContactList]; simp only [ite_eq_right hyp]; exact (mem_cbSlice_iff _ _).mpr ⟨t, by rw [hq2]; exact h1, by rw [hq2]; exact h2, ht, rfl⟩)
            (fun t ht h1 h2 => by
              dsimp only [hArcList, cbHArcList]; rw [dite_eq_left (by dsimp [xf, W]; omega)]
              simp only [ite_eq_right hyp]
              have hL' : orthYSlotLo revY w (colBot xf) (colBot ⟨xf.1 + 1, by dsimp [xf, W]; omega⟩) = orthYSlot false w (colBot xf) := hqLo
              have hH' : orthYSlotHi revY w (colBot xf) (colBot ⟨xf.1 + 1, by dsimp [xf, W]; omega⟩) = orthYSlot false w (colBot xf1) := hqHi
              exact (mem_cbSlice_iff _ _).mpr ⟨t, by rw [hL']; exact h1, by rw [hH']; exact h2, ht, rfl⟩)
    · -- Non-seam vertical edge `(y, x) — (y + 1, x)` (`y + 1 ≠ p`)
      simp only [List.mem_flatMap, List.mem_range] at hver
      rcases hver with ⟨y, hy, hmem⟩
      split_ifs at hmem with hne
      · simp at hmem
      · simp only [List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨x, hx, heq⟩
        rw [← heq]
        let xf : Fin W := ⟨x, hx⟩
        refine ⟨gridVertex_lt (by omega) hx, gridVertex_lt (by omega) hx, ?_⟩
        by_cases hyp1 : y + 1 < p
        · let i := colTop xf
          let rA : Fin s := ⟨r₀ + p - y, by omega⟩
          let rB : Fin s := ⟨r₀ + p - (y + 1), by omega⟩
          have hoA := D.hxy_ord i rA; have hoB := D.hxy_ord i rB
          have hord := (D.hxy_ring_ord i (show rB < rA from Fin.mk_lt_mk.mpr (by omega))).1
          have hrrA : rowRing y (by omega) = rA := by dsimp [rowRing, cbRowRing, rA]; rw [ite_eq_left (by omega)]
          have hrrB : rowRing (y + 1) (by omega) = rB := by dsimp [rowRing, cbRowRing, rB]; rw [ite_eq_left hyp1]
          have hbot : (D.pO i).verts[D.xLo i rB]'(by omega) ∈ contactList (y + 1) (by omega) xf :=
            hmem_contact_X (y + 1) (by omega) hyp1 xf (D.xLo i rB) (by dsimp only [i] at hoB ⊢; omega) (by rw [hrrB]) (by rw [hrrB]; exact hoB.1)
          have hadj := ov_path_adj_step (D.hpO_path i).1 (D.xLo i rB - 1) (by omega)
          have hidx : D.xLo i rB - 1 + 1 = D.xLo i rB := by omega
          by_cases hgap : D.xHi i rA + 1 ≤ D.xLo i rB - 1
          · have htop : (D.pO i).verts[D.xLo i rB - 1]'(by omega) ∈ vSegList y (by omega) xf := by
              dsimp only [vSegList, cbVSegList]; rw [dite_eq_left hyp1]
              exact (mem_cbSlice_iff _ _).mpr ⟨_, hgap, le_rfl, by dsimp only [i, rA, rB] at hoA hoB hord ⊢; omega, rfl⟩
            exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_right _ htop)),
              _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hbot))),
              by simpa only [hidx] using hadj⟩
          · have heq_idx : D.xLo i rB - 1 = D.xHi i rA := by omega
            have htop : (D.pO i).verts[D.xHi i rA]'(by omega) ∈ contactList y (by omega) xf :=
              hmem_contact_X y (by omega) (by omega) xf (D.xHi i rA) (by dsimp only [i] at hoA ⊢; omega) (by rw [hrrA]; exact hoA.1) (by rw [hrrA])
            exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ htop))),
              _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hbot))),
              by simp only [hidx] at hadj; simpa only [heq_idx] using hadj⟩
        · have hy2 : p ≤ y ∧ y + 1 < 2 * p := ⟨by omega, by omega⟩
          let i := colBot xf
          let rA : Fin s := ⟨r₀ + 1 + (y - p), by omega⟩
          let rB : Fin s := ⟨r₀ + 1 + (y + 1 - p), by omega⟩
          have hoA := D.hxy_ord i rA; have hoB := D.hxy_ord i rB
          have hord := (D.hxy_ring_ord i (show rA < rB from Fin.mk_lt_mk.mpr (by omega))).2
          have hrrA : rowRing y (by omega) = rA := by dsimp [rowRing, cbRowRing, rA]; rw [ite_eq_right (by omega)]
          have hrrB : rowRing (y + 1) (by omega) = rB := by dsimp [rowRing, cbRowRing, rB]; rw [ite_eq_right (by omega)]
          have hbot : (D.pO i).verts[D.yLo i rB]'(by omega) ∈ contactList (y + 1) (by omega) xf :=
            hmem_contact_Y (y + 1) (by omega) (by omega) xf (D.yLo i rB) (by dsimp only [i] at hoB ⊢; omega) (by rw [hrrB]) (by rw [hrrB]; exact hoB.2.2.2.1)
          have hadj := ov_path_adj_step (D.hpO_path i).1 (D.yLo i rB - 1) (by omega)
          have hidx : D.yLo i rB - 1 + 1 = D.yLo i rB := by omega
          by_cases hgap : D.yHi i rA + 1 ≤ D.yLo i rB - 1
          · have htop : (D.pO i).verts[D.yLo i rB - 1]'(by omega) ∈ vSegList y (by omega) xf := by
              dsimp only [vSegList, cbVSegList]; rw [dite_eq_right hyp1, dite_eq_left hy2]
              exact (mem_cbSlice_iff _ _).mpr ⟨_, hgap, le_rfl, by dsimp only [i, rA, rB] at hoA hoB hord ⊢; omega, rfl⟩
            exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_right _ htop)),
              _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hbot))),
              by simpa only [hidx] using hadj⟩
          · have heq_idx : D.yLo i rB - 1 = D.yHi i rA := by omega
            have htop : (D.pO i).verts[D.yHi i rA]'(by omega) ∈ contactList y (by omega) xf :=
              hmem_contact_Y y (by omega) (by omega) xf (D.yHi i rA) (by dsimp only [i] at hoA ⊢; omega) (by rw [hrrA]; exact hoA.2.2.2.1) (by rw [hrrA])
            exact ⟨_, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ htop))),
              _, hmem_B (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hbot))),
              by simp only [hidx] at hadj; simpa only [heq_idx] using hadj⟩
    · -- Seam vertical bridge `(p - 1, 3*k) — (p, 3*k)`
      simp only [List.mem_map, List.mem_range] at hbr
      rcases hbr with ⟨k, hk, heq⟩
      rw [← heq]
      let xf : Fin W := ⟨3 * k, by dsimp [W]; omega⟩
      let i := sep ⟨k, hk⟩
      have ho1 := D.hxy_ord i r1
      have hrrB : rowRing p (by omega) = r1 := by dsimp [rowRing, cbRowRing, r1]; rw [ite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega)
      have hcolB : colBot xf = i := by dsimp [colBot, cbColBot, xf, i]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
      have hbot : (D.pO i).verts[D.yLo i r1]'(by omega) ∈ contactList p (by omega) xf := by
        have hm := hmem_contact_Y p (by omega) (by omega) xf (D.yLo (colBot xf) r1) (by have := D.hxy_ord (colBot xf) r1; omega)
          (by rw [hrrB]) (by rw [hrrB]; exact (D.hxy_ord (colBot xf) r1).2.2.2.1)
        simpa only [hcolB] using hm
      have htop : (D.pO i).verts[D.yLo i r1 - 1]'(by omega) ∈ seamList xf := by
        dsimp only [seamList, cbSeamList, xf]; rw [dite_eq_left (by omega)]
        have hfeq : (⟨(3 * k) / 3, by omega⟩ : Fin (c + 1)) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        have hcong : ∀ (a b : Fin (c + 1)), a = b →
            cbSlice (D.pO (sep a)).verts (D.xHi (sep a) r1 + 1) (D.yLo (sep a) r1 - 1) (by have := D.hxy_ord (sep a) r1; omega) =
            cbSlice (D.pO (sep b)).verts (D.xHi (sep b) r1 + 1) (D.yLo (sep b) r1 - 1) (by have := D.hxy_ord (sep b) r1; omega) := by
          rintro _ _ rfl; rfl
        rw [hcong _ ⟨k, hk⟩ hfeq]
        exact (mem_cbSlice_iff _ _).mpr ⟨_, by dsimp only [i] at ho1 ⊢; omega, le_rfl, by dsimp only [i] at ho1 ⊢; omega, rfl⟩
      have hadj := ov_path_adj_step (D.hpO_path i).1 (D.yLo i r1 - 1) (by omega)
      have hidx : D.yLo i r1 - 1 + 1 = D.yLo i r1 := by omega
      exact ⟨gridVertex_lt (by omega) xf.2, gridVertex_lt (by omega) xf.2,
        (D.pO i).verts[D.yLo i r1 - 1]'(by omega), hmem_B (y := p - 1) (hy := by omega) (x := xf) (List.mem_append_right _ (by rw [ite_eq_left rfl]; exact htop)),
        (D.pO i).verts[D.yLo i r1]'(by omega), hmem_B (y := p) (hy := by omega) (x := xf) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hbot))),
        by simpa only [hidx] using hadj⟩
    · -- Crossing seam edges `(p - 1, 3*k + 1) — (p, 3*k + 2)` and `(p - 1, 3*k + 2) — (p, 3*k + 1)`
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hcr
      have hcr_edge : ∀ (xTop xBot : Fin W) (colT colB : Fin w) (Xp : List ℕ),
          colBot xBot = colB →
          seamList xTop =
            cbSlice (D.pO colT).verts (D.xHi colT r1 + 1) (D.xLo colT r0 - 1) (by have := D.hxy_ord colT r0; omega) ++
            Xp ++
            cbSlice (D.pO colB).verts (D.yHi colB r0 + 1) (D.yLo colB r1 - 1) (by have := D.hxy_ord colB r1; omega) →
          Xp.getLast? = some ((D.pO colB).verts[D.yHi colB r0]'(D.hxy_ord colB r0).2.2.2.2) →
          crossedGridVertex c (p - 1) xTop.1 < (crossedGrid c (2 * p)).n ∧
          crossedGridVertex c p xBot.1 < (crossedGrid c (2 * p)).n ∧
          ∃ a ∈ M0.branchSet (crossedGridVertex c (p - 1) xTop.1),
          ∃ b ∈ M0.branchSet (crossedGridVertex c p xBot.1), S.graph.adj.Adj a b := by
        intro xTop xBot colT colB Xp hcolB hseamEq hXt
        have ho0 := D.hxy_ord colB r0; have ho1 := D.hxy_ord colB r1
        have h01 := (D.hxy_ring_ord colB (show r0 < r1 from Fin.mk_lt_mk.mpr (by omega))).2
        have hrrB : rowRing p (by omega) = r1 := by dsimp [rowRing, cbRowRing, r1]; rw [ite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega)
        have hbot : (D.pO colB).verts[D.yLo colB r1]'(by omega) ∈ contactList p (by omega) xBot := by
          have hm := hmem_contact_Y p (by omega) (by omega) xBot (D.yLo (colBot xBot) r1) (by have := D.hxy_ord (colBot xBot) r1; omega)
            (by rw [hrrB]) (by rw [hrrB]; exact (D.hxy_ord (colBot xBot) r1).2.2.2.1)
          simpa only [hcolB] using hm
        have hadj := ov_path_adj_step (D.hpO_path colB).1 (D.yLo colB r1 - 1) (by omega)
        have hidx : D.yLo colB r1 - 1 + 1 = D.yLo colB r1 := by omega
        have htop_mem : (D.pO colB).verts[D.yLo colB r1 - 1]'(by omega) ∈ seamList xTop := by
          rw [hseamEq]
          by_cases hgap : D.yHi colB r0 + 1 ≤ D.yLo colB r1 - 1
          · exact List.mem_append_right _ ((mem_cbSlice_iff _ _).mpr ⟨_, hgap, le_rfl, by omega, rfl⟩)
          · have heq_idx : D.yLo colB r1 - 1 = D.yHi colB r0 := by omega
            have htl : (D.pO colB).verts[D.yHi colB r0]'ho0.2.2.2.2 ∈ Xp := by
              rw [List.getLast?_eq_some_iff] at hXt
              rcases hXt with ⟨l, hl⟩; rw [hl]; exact List.mem_append_right _ List.mem_cons_self
            exact List.mem_append_left _ (List.mem_append_right _ (by simpa only [heq_idx] using htl))
        exact ⟨gridVertex_lt (by omega) xTop.2, gridVertex_lt (by omega) xBot.2,
          (D.pO colB).verts[D.yLo colB r1 - 1]'(by omega), hmem_B (y := p - 1) (hy := by omega) (x := xTop) (List.mem_append_right _ (by rw [ite_eq_left rfl]; exact htop_mem)),
          (D.pO colB).verts[D.yLo colB r1]'(by omega), hmem_B (y := p) (hy := by omega) (x := xBot) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hbot))),
          by simpa only [hidx] using hadj⟩
      rcases hcr with ⟨k, hk, heq | heq⟩
      · rw [heq]
        let x1 : Fin W := ⟨3 * k + 1, by dsimp [W]; omega⟩
        let x2 : Fin W := ⟨3 * k + 2, by dsimp [W]; omega⟩
        let kf : Fin c := ⟨k, hk⟩
        exact hcr_edge x1 x2 (topL kf) (botR kf) (X1 kf)
          (by dsimp [colBot, cbColBot, x2, kf]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega))
          (by dsimp only [seamList, cbSeamList, x1]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              have hkf : (⟨(3 * k + 1) / 3, by omega⟩ : Fin c) = kf := Fin.ext (by dsimp [kf]; omega)
              have hcong : ∀ (a b : Fin c), a = b →
                  cbSlice (D.pO (topL a)).verts (D.xHi (topL a) r1 + 1) (D.xLo (topL a) r0 - 1) (by have := D.hxy_ord (topL a) r0; omega) ++
                  X1 a ++
                  cbSlice (D.pO (botR a)).verts (D.yHi (botR a) r0 + 1) (D.yLo (botR a) r1 - 1) (by have := D.hxy_ord (botR a) r1; omega) =
                  cbSlice (D.pO (topL b)).verts (D.xHi (topL b) r1 + 1) (D.xLo (topL b) r0 - 1) (by have := D.hxy_ord (topL b) r0; omega) ++
                  X1 b ++
                  cbSlice (D.pO (botR b)).verts (D.yHi (botR b) r0 + 1) (D.yLo (botR b) r1 - 1) (by have := D.hxy_ord (botR b) r1; omega) := by
                rintro _ _ rfl; rfl
              exact hcong _ kf hkf)
          (hX1_ends kf).2
      · rw [heq]
        let x2 : Fin W := ⟨3 * k + 2, by dsimp [W]; omega⟩
        let x1 : Fin W := ⟨3 * k + 1, by dsimp [W]; omega⟩
        let kf : Fin c := ⟨k, hk⟩
        exact hcr_edge x2 x1 (topR kf) (botL kf) (X2 kf)
          (by dsimp [colBot, cbColBot, x1, kf]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega))
          (by dsimp only [seamList, cbSeamList, x2]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              have hkf : (⟨(3 * k + 2) / 3, by omega⟩ : Fin c) = kf := Fin.ext (by dsimp [kf]; omega)
              have hcong : ∀ (a b : Fin c), a = b →
                  cbSlice (D.pO (topR a)).verts (D.xHi (topR a) r1 + 1) (D.xLo (topR a) r0 - 1) (by have := D.hxy_ord (topR a) r0; omega) ++
                  X2 a ++
                  cbSlice (D.pO (botL a)).verts (D.yHi (botL a) r0 + 1) (D.yLo (botL a) r1 - 1) (by have := D.hxy_ord (botL a) r1; omega) =
                  cbSlice (D.pO (topR b)).verts (D.xHi (topR b) r1 + 1) (D.xLo (topR b) r0 - 1) (by have := D.hxy_ord (topR b) r0; omega) ++
                  X2 b ++
                  cbSlice (D.pO (botL b)).verts (D.yHi (botL b) r0 + 1) (D.yLo (botL b) r1 - 1) (by have := D.hxy_ord (botL b) r1; omega) := by
                rintro _ _ rfl; rfl
              exact hcong _ kf hkf)
          (hX2_ends kf).2
  have hedge_wit : ∀ j : Fin (crossedGrid c (2 * p)).m,
      ∃ e : Fin S.graph.m,
        ∃ a ∈ M0.branchSet ((crossedGrid c (2 * p)).edge j).1,
        ∃ b ∈ M0.branchSet ((crossedGrid c (2 * p)).edge j).2,
          Joins (S.graph.edge e) a b := by
    intro j
    obtain ⟨_, _, a, ha, b, hb, _, e, he, hjo⟩ := hedge_adj j
    rcases List.mem_iff_getElem.mp he with ⟨idx, hidx, hge⟩
    exact ⟨⟨idx, hidx⟩, a, ha, b, hb, by rw [show S.graph.edge ⟨idx, hidx⟩ = e from hge]; exact hjo⟩
  let M : MinorModel := ⟨M0.branch, List.ofFn fun j : Fin (crossedGrid c (2 * p)).m => (hedge_wit j).choose.1⟩
  have hM_bs : ∀ u, M.branchSet u = M0.branchSet u := fun _ => rfl
  have hdiv_lt : ∀ u, u < (crossedGrid c (2 * p)).n → u / W < 2 * p := fun u hu => by
    dsimp [crossedGrid] at hu; dsimp only [W]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
  have hu_eq : ∀ u, u = crossedGridVertex c (u / W) (u % W) := fun u => by
    unfold crossedGridVertex gridVertex; dsimp only [W]
    rw [Nat.mul_comm (u / (3 * c + 1)) (3 * c + 1)]; exact (Nat.div_add_mod u (3 * c + 1)).symm
  refine ⟨M, ?_, by simp [M], ?_, ?_, ?_, ?_⟩
  · dsimp only [M, M0, cbM0, crossedGrid, W]; simp
  · intro u hu v hv
    rw [hM_bs, hu_eq u, hM_branch (u / W) (hdiv_lt u hu) ⟨u % W, Nat.mod_lt _ (by dsimp [W]; omega)⟩] at hv
    exact hbranch_lt _ _ _ v hv
  · intro u hu
    rw [hM_bs, hu_eq u, hM_branch (u / W) (hdiv_lt u hu) ⟨u % W, Nat.mod_lt _ (by dsimp [W]; omega)⟩]
    exact hbranch_conn _ _ _
  · intro u₁ hu₁ u₂ hu₂ hne
    rw [hM_bs, hM_bs]
    exact hM0_disj u₁ hu₁ u₂ hu₂ hne
  · intro j
    have hget : M.edge.getD j.1 0 = (hedge_wit j).choose.1 := by
      dsimp only [M]
      rw [List.getD_eq_getElem _ 0 (n := j.1) (by simp)]
      simp only [List.getElem_ofFn, Fin.eta]
    refine ⟨hget ▸ (hedge_wit j).choose.2, ?_⟩
    obtain ⟨a, ha, b, hb, hjo⟩ := (hedge_wit j).choose_spec
    refine ⟨a, ha, b, hb, ?_⟩
    have hfe : (⟨M.edge.getD j.1 0, hget ▸ (hedge_wit j).choose.2⟩ : Fin S.graph.m) = (hedge_wit j).choose :=
      Fin.ext hget
    rw [hfe]; exact hjo

/-- Unified corollary: in a `K_p`-minor-free graph (`p ≥ 5`), no `c ≥ (p - 3) * (p - 4) / 2`
disjoint crossed seam blocks can exist (`[GSW, Lemma 4.2]`). -/
theorem OrthFullView.not_crossedGrid_blocks {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C} {w : ℕ} {revY : Bool}
    (D : OrthFullView T hR arcChoice hs hN w revY)
    {r₀ p c : ℕ} (hp : 5 ≤ p) (hrp : r₀ + p < s) (hc : (p - 3) * (p - 4) / 2 ≤ c)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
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
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) : False := by
  have hc1 : 1 ≤ c := by
    have : 2 * 1 ≤ (p - 3) * (p - 4) := Nat.mul_le_mul (by omega) (by omega); omega
  exact hnoKp (Graph.HasMinor.trans (completeGraph_isValid p) (kt_from_crosses hp hc)
    (D.crossedGrid_minor hCyl (by omega) hrp hc1 sep topL topR botL botR hord_top hord_bot
      X1 X2 hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep))

/-- Planar specialization of `OrthFullView.crossedGrid_minor`. -/
theorem OrthTransData.crossedGrid_minor {S : Society} {R : Rendition} {T : TracedMap S R}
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
    (crossedGrid c (2 * p)).HasMinor S.graph :=
  D.toFullView.crossedGrid_minor hCyl hp hrp hc sep topL topR botL botR hord_top hord_bot
    X1 X2 hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep

/-- Planar specialization of `OrthFullView.not_crossedGrid_blocks`. -/
theorem OrthTransData.not_crossedGrid_blocks {S : Society} {R : Rendition} {T : TracedMap S R}
    {hR : R.IsRendition S} (hCyl : R.IsCylindrical) {arcChoice : Fin R.cells.length → Bool}
    {s : ℕ} {hs : 0 < s} {C : Fin s → Cycle} {hN : T.IsNest hR C}
    {P : Transaction} {X Y : List ℕ} {w : ℕ}
    (D : OrthTransData T hR arcChoice hs hN P X Y w)
    {r₀ p c : ℕ} (hp : 5 ≤ p) (hrp : r₀ + p < s) (hc : (p - 3) * (p - 4) / 2 ≤ c)
    (hnoKp : ¬ (completeGraph p).HasMinor S.graph)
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
      (v ∈ X1 k ∨ v ∈ X2 k) → v ∉ (D.pO (sep j)).verts) : False :=
  D.toFullView.not_crossedGrid_blocks hCyl hp hrp hc hnoKp sep topL topR botL botR hord_top hord_bot
    X1 X2 hX1_p hX2_p hX1_CI hX2_CI hX1_ends hX2_ends hX_disj_self hX_disj_blk hX_disj_sep

end

end Wall

end MinorDecomp
