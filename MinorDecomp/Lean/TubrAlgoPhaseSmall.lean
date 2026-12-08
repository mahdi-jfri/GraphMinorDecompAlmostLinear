module

public import MinorDecomp.Lean.TubrAlgoPhaseSweep
public import MinorDecomp.Lean.TubrAlgoPhaseMult
public import MinorDecomp.Lean.TubrAlgoSmall
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.7 — Phase B (`tubrRefineSmall` and `tubrPhaseSmall`)

Instantiates the unified sweep `tubrPhaseSweep` (`MinorDecomp.Lean.TubrAlgoPhaseSweep`) for
Phase B of each iteration `i ∈ {1, …, k}` of **Korhonen, Main Lemma 4.7**
(`the:highlevel:tunbrtounbr`):

- `tubrRefineSmall`: loop-free single-torso refiner allocating a fresh local trivial star via
  `sbdInit` + `tubrPopulateTriv` and removing all `(chipS i, chipH i, i)`-smallchips via
  `tubrSmall` (Korhonen, Lemma 13.7), using slots `1..3` and `9..32` of `tubrWorkAssn`.
- `tubrPhaseSmall_meets`: instantiation of `tubrPhaseSweep_meets` with `tubrRefineSmall`,
  establishing `TubrAfterSmallInv G k i S'` and `TubrSweepPoolPost` in deterministic time
  `tubrPhaseSmallCost |E(G)| i k r = k^{O(k(k + r))} · (|E(G)| + 1)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

@[irreducible] private def rsFrame (A : Assn) : Assn := A

/-! ## Single-torso refiner `tubrRefineSmall` -/

/-- Single-torso Phase B refiner: allocates a local trivial star for torso `t` in the tank and
runs `tubrSmall` (Lemma 13.7) with parameter `i`, using slots `1..3` and `9..32` of
`[sc, sc + 48 * slot)`. -/
wram_def tubrRefineSmall (sbdInitP popTrivP smallP : ℕ)
    (sbdDescP, t, d, sumI, nV, k, i, sI, hI, rEff, hPtr, l2aP, edgeIdsP, sc, slot) {
  cN := 2 * d + 1
  cTE := 2 * d + 1
  cA := 1 + 2 * sumI
  cV := nV + 2 * sumI
  cE := 4 * d
  cI := 1 + 4 * sumI
  stDescP := hPtr
  hPtr := sbdInitP(cN, cTE, cA, cV, cE, cI, nV, stDescP)
  lvBufP := sc + 9 * slot
  u := popTrivP(sbdDescP, stDescP, l2aP, edgeIdsP, lvBufP, d, nV)
  p0 := sc + 32 * slot
  u := smallP(stDescP, d, nV, cV, sI, hI, i, rEff,
    sc + 10 * slot, sc + 11 * slot, sc + 12 * slot, sc + 13 * slot, p0,
    sc + 14 * slot, sc + 2 * slot, p0 + 2, sc + 15 * slot, sc + 1 * slot,
    sc + 16 * slot, p0 + 6,
    sc + 17 * slot, sc + 18 * slot, sc + 19 * slot, sc + 20 * slot, p0 + 7,
    sc + 21 * slot, sc + 22 * slot, sc + 23 * slot, sc + 3 * slot,
    sc + 24 * slot, sc + 25 * slot, sc + 26 * slot, sc + 27 * slot, p0 + 9,
    sc + 28 * slot, sc + 29 * slot, sc + 30 * slot, sc + 31 * slot,
    p0 + 11, p0 + 13, p0 + 15)
  return hPtr
}

/-! ## Cost definitions, torso predicates, and extra preconditions -/

/-- Per-unit torso-size cost coefficient for Phase B (`tubrPhaseSmall`): `k^{O(k(k + r))}`. -/
def tubrPhaseSmallUnit (i k r : ℕ) : ℕ :=
  let rE := max r k
  let B := tubrEnumEdgeBound (chipH i) i
  let T := tubrEnumT (chipH i) rE
  tubrEnumStepCost (chipH i) i rE +
    (150 * B + 600) * (i + 1) + (tubrPackRunStepCost rE T + 90 * i + 400) * B +
    2200 * (rE + 1) + 25000

/-- Explicit deterministic time bound for Phase B:
`k^{O(k(k + r))} · (|E(G)| + 1)`. -/
def tubrPhaseSmallCost (mE i k r : ℕ) : ℕ :=
  tubrPhaseSmallUnit i k r * (3 * (max r k + 1) * mE) + 1200 * mE + 500

/-- Per-torso work bound of `tubrRefineSmall`. -/
def tubrRefineSmallCost (i k r d sumI nV : ℕ) : ℕ :=
  500 + (620 * d + 360 * sumI + 45 * nV + 650) +
    tubrSmallCost d (nV + 2 * sumI) i (max r k) sumI + 260

/-- Extra preconditions required by Phase B (`tubrRefineSmall` / `tubrPhaseSmall`). -/
def TubrSmallExtra (w : ℕ) (G : HGraph ℕ ℕ) (k _i r _sc slot : ℕ) : Prop :=
  let rE := max r k
  let T := tubrEnumT (chipH k) rE
  let B := tubrEnumEdgeBound (chipH k) k
  let iLen := 2 * T + 1
  17 ≤ slot ∧
  iLen ≤ slot ∧
  rE * iLen ≤ slot ∧
  k ≤ slot ∧
  B * (T + 1) ≤ slot ∧
  3 * G.edges.card * B * k ≤ slot ∧
  3 * G.edges.card * B + 1 ≤ slot ∧
  3 * G.edges.card * B * T ≤ slot ∧
  9 * (rE + 1) * G.edges.card + 1 ≤ slot ∧
  chipS k + rE * T ≤ slot ∧
  6 * (rE + 1) * G.edges.card ≤ slot ∧
  iLen + 2 < 2 ^ w ∧
  slot + 2 < 2 ^ w ∧
  chipS k + rE * T + 2 < 2 ^ w ∧
  3 * G.edges.card * B + 2 < 2 ^ w ∧
  3 * G.edges.card * B * k + 2 < 2 ^ w ∧
  3 * G.edges.card * B * T + 2 < 2 ^ w

/-- Torso property established by Phase B (`TubrAfterSmallInv G k i`). -/
def SmallTorsoOK (k i : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (H : HGraph V E) : Prop :=
  H.verts.card ≤ 6 * chipH k ∨
    (H.IsTangleUnbreakable k ∧
      (∀ p, 1 ≤ p → p < i → ∀ D, ¬ H.IsChip (chipS p) (chipH p) p D) ∧
      (∀ D, ¬ H.IsSmallChip (chipS i) (chipH i) i D) ∧
      (∀ A, H.IsMultViolator 3 A → ∀ e ∈ A, (H.inc e).card = i - 1))

lemma multTorsoOK_iso_iff {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) : MultTorsoOK k i H₁ ↔ MultTorsoOK k i H₂ := by
  constructor
  · exact multTorsoOK_iso φ
  · rintro (hle | ⟨ht, hm, hno⟩)
    · exact Or.inl (by rw [← φ.card_verts_eq]; exact hle)
    · exact Or.inr ⟨φ.isTangleUnbreakable_iff.mp ht, by rw [← φ.multiplicity_eq]; exact hm,
        fun p hp1 hpi => φ.no_chip_iff.mp (hno p hp1 hpi)⟩

lemma smallTorsoOK_iso {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) (h : SmallTorsoOK k i H₁) : SmallTorsoOK k i H₂ := by
  rcases h with hle | ⟨htunb, hnoLt, hnoSm, hnoM⟩
  · exact Or.inl (φ.card_verts_eq.symm ▸ hle)
  · refine Or.inr ⟨φ.isTangleUnbreakable_iff.mpr htunb,
      fun p hp1 hpi => φ.no_chip_iff.mpr (hnoLt p hp1 hpi),
      φ.no_smallChip_iff.mpr hnoSm, fun A hA e he => ?_⟩
    obtain ⟨B, hBsub, rfl⟩ := φ.pull_subset hA.1
    have hB3 := (φ.isMultViolator_iff hBsub).mp hA
    obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp he
    rw [φ.card_inc_eq (hBsub haB)]
    exact hnoM B hB3 a haB

/-! ## Block splitting/merging helpers for slots `1..3` and `9..32` -/

private lemma slot_addr_lt {sc slot j n w : ℕ}
    (h48 : sc + 48 * slot < 2 ^ w) (hj : j ≤ 47) (hn : n ≤ slot) : sc + j * slot + n < 2 ^ w := by
  have : j * slot + slot ≤ 48 * slot := by
    calc j * slot + slot = (j + 1) * slot := by ring
      _ ≤ 48 * slot := Nat.mul_le_mul_right slot (by wr_omega)
  wr_omega

private lemma slot_eval_ok {sc slot w : ℕ} (h48 : sc + 48 * slot < 2 ^ w) (h48w : 48 < 2 ^ w)
    {j : ℕ} (hj : j ≤ 47) : j < 2 ^ w ∧ j * slot < 2 ^ w ∧ sc + j * slot < 2 ^ w := by
  have hm : j * slot ≤ 48 * slot := Nat.mul_le_mul_right slot (by wr_omega)
  exact ⟨by wr_omega, by wr_omega, by wr_omega⟩

private lemma slot32_add_ok {sc slot w : ℕ} (h48 : sc + 48 * slot < 2 ^ w) (h17 : 17 ≤ slot)
    (_h48w : 48 < 2 ^ w) {off : ℕ} (ho : off ≤ 17) : off < 2 ^ w ∧ sc + 32 * slot + off < 2 ^ w := by
  have := slot_addr_lt h48 (j := 32) (n := off) (by decide) (by wr_omega)
  exact ⟨by wr_omega, this⟩

private lemma slot32_off_lt {sc slot off k w : ℕ}
    (h48 : sc + 48 * slot < 2 ^ w) (h17 : 17 ≤ slot) (h : off + k ≤ 17) :
    sc + 32 * slot + off + k < 2 ^ w := by
  have := slot_addr_lt h48 (j := 32) (n := off + k) (by decide) (by wr_omega)
  wr_omega

private lemma small_work_split_lv (sc slot mE k : ℕ) :
    tubrWorkAssn sc slot mE k =
      Assn.block (sc + 9 * slot) slot *
      Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) *
      Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) *
      Assn.list (sc + 3 * slot) (List.replicate (3 * mE) 0) *
      Assn.block (sc + 10 * slot) (23 * slot) *
      rsFrame (Assn.block (sc + 33 * slot) (15 * slot)) := by
  unfold tubrWorkAssn rsFrame
  have h1 := tubr_blk_split_slots sc slot 9 1 38
  have h2 := tubr_blk_split_slots sc slot 10 23 15
  simp only [Nat.one_mul] at h1
  rw [show (39 : ℕ) * slot = (1 + 38) * slot from rfl, h1,
      show (38 : ℕ) * slot = (23 + 15) * slot from rfl, h2]
  ac_rfl

private lemma small_slots23_split {sc slot iLen qLen cntLen : ℕ}
    (hiL : iLen ≤ slot) (hqL : qLen ≤ slot) (hcL : cntLen ≤ slot) (h17 : 17 ≤ slot) :
    Assn.block (sc + 10 * slot) (23 * slot) =
      Assn.block (sc + 10 * slot) iLen * Assn.block (sc + 11 * slot) slot *
      Assn.block (sc + 12 * slot) slot * Assn.block (sc + 13 * slot) slot *
      Assn.block (sc + 14 * slot) slot * Assn.block (sc + 15 * slot) qLen *
      Assn.block (sc + 16 * slot) slot * Assn.block (sc + 17 * slot) slot *
      Assn.block (sc + 18 * slot) slot * Assn.block (sc + 19 * slot) slot *
      Assn.block (sc + 20 * slot) slot * Assn.block (sc + 21 * slot) slot *
      Assn.block (sc + 22 * slot) slot * Assn.block (sc + 23 * slot) cntLen *
      Assn.block (sc + 24 * slot) slot * Assn.block (sc + 25 * slot) slot *
      Assn.block (sc + 26 * slot) slot * Assn.block (sc + 27 * slot) slot *
      Assn.block (sc + 28 * slot) slot * Assn.block (sc + 29 * slot) slot *
      Assn.block (sc + 30 * slot) slot * Assn.block (sc + 31 * slot) slot *
      Assn.block (sc + 32 * slot) 2 * Assn.block (sc + 32 * slot + 2) 4 *
      Assn.block (sc + 32 * slot + 6) 1 * Assn.block (sc + 32 * slot + 7) 2 *
      Assn.block (sc + 32 * slot + 9) 2 * Assn.block (sc + 32 * slot + 11) 2 *
      Assn.block (sc + 32 * slot + 13) 2 * Assn.block (sc + 32 * slot + 15) 2 *
      (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
       Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
       Assn.block (sc + 23 * slot + cntLen) (slot - cntLen) *
       Assn.block (sc + 32 * slot + 17) (slot - 17)) := by
  have hs : ∀ j n : ℕ, Assn.block (sc + j * slot) ((n + 1) * slot) =
      Assn.block (sc + j * slot) slot * Assn.block (sc + (j + 1) * slot) (n * slot) := fun j n => by
    have := tubr_blk_split_slots sc slot j 1 n
    simpa [Nat.one_mul, Nat.add_comm] using this
  have h17s : Assn.block (sc + 32 * slot) 17 =
      Assn.block (sc + 32 * slot) 2 * Assn.block (sc + 32 * slot + 2) 4 *
      Assn.block (sc + 32 * slot + 6) 1 * Assn.block (sc + 32 * slot + 7) 2 *
      Assn.block (sc + 32 * slot + 9) 2 * Assn.block (sc + 32 * slot + 11) 2 *
      Assn.block (sc + 32 * slot + 13) 2 * Assn.block (sc + 32 * slot + 15) 2 := by
    rw [show (17 : ℕ) = 2 + (4 + (1 + (2 + (2 + (2 + (2 + 2)))))) from rfl]
    simp only [Assn.block_add]
    simp only [Nat.add_assoc, Nat.reduceAdd]; ac_rfl
  rw [show (23 : ℕ) * slot = (22 + 1) * slot from rfl, hs 10 22,
      show (22 : ℕ) * slot = (21 + 1) * slot from rfl, hs 11 21,
      show (21 : ℕ) * slot = (20 + 1) * slot from rfl, hs 12 20,
      show (20 : ℕ) * slot = (19 + 1) * slot from rfl, hs 13 19,
      show (19 : ℕ) * slot = (18 + 1) * slot from rfl, hs 14 18,
      show (18 : ℕ) * slot = (17 + 1) * slot from rfl, hs 15 17,
      show (17 : ℕ) * slot = (16 + 1) * slot from rfl, hs 16 16,
      show (16 : ℕ) * slot = (15 + 1) * slot from rfl, hs 17 15,
      show (15 : ℕ) * slot = (14 + 1) * slot from rfl, hs 18 14,
      show (14 : ℕ) * slot = (13 + 1) * slot from rfl, hs 19 13,
      show (13 : ℕ) * slot = (12 + 1) * slot from rfl, hs 20 12,
      show (12 : ℕ) * slot = (11 + 1) * slot from rfl, hs 21 11,
      show (11 : ℕ) * slot = (10 + 1) * slot from rfl, hs 22 10,
      show (10 : ℕ) * slot = (9 + 1) * slot from rfl, hs 23 9,
      show (9 : ℕ) * slot = (8 + 1) * slot from rfl, hs 24 8,
      show (8 : ℕ) * slot = (7 + 1) * slot from rfl, hs 25 7,
      show (7 : ℕ) * slot = (6 + 1) * slot from rfl, hs 26 6,
      show (6 : ℕ) * slot = (5 + 1) * slot from rfl, hs 27 5,
      show (5 : ℕ) * slot = (4 + 1) * slot from rfl, hs 28 4,
      show (4 : ℕ) * slot = (3 + 1) * slot from rfl, hs 29 3,
      show (3 : ℕ) * slot = (2 + 1) * slot from rfl, hs 30 2,
      show (2 : ℕ) * slot = (1 + 1) * slot from rfl, hs 31 1, Nat.one_mul]
  simp only [Nat.reduceAdd]
  have h10 : Assn.block (sc + 10 * slot) slot =
      Assn.block (sc + 10 * slot) iLen * Assn.block (sc + 10 * slot + iLen) (slot - iLen) :=
    tubr_blk_split_prefix hiL
  have h15 : Assn.block (sc + 15 * slot) slot =
      Assn.block (sc + 15 * slot) qLen * Assn.block (sc + 15 * slot + qLen) (slot - qLen) :=
    tubr_blk_split_prefix hqL
  have h23 : Assn.block (sc + 23 * slot) slot =
      Assn.block (sc + 23 * slot) cntLen * Assn.block (sc + 23 * slot + cntLen) (slot - cntLen) :=
    tubr_blk_split_prefix hcL
  have h32 : Assn.block (sc + 32 * slot) slot =
      Assn.block (sc + 32 * slot) 2 * Assn.block (sc + 32 * slot + 2) 4 *
      Assn.block (sc + 32 * slot + 6) 1 * Assn.block (sc + 32 * slot + 7) 2 *
      Assn.block (sc + 32 * slot + 9) 2 * Assn.block (sc + 32 * slot + 11) 2 *
      Assn.block (sc + 32 * slot + 13) 2 * Assn.block (sc + 32 * slot + 15) 2 *
      Assn.block (sc + 32 * slot + 17) (slot - 17) := by
    rw [tubr_blk_split_prefix h17, h17s]
  rw [h10, h15, h23, h32]; ac_rfl

private lemma small_slots23_merge {sc slot mE k i d iLen qLen cntLen : ℕ}
    (h4d : 4 * d ≤ 12 * mE) (hhi : chipH i + 2 ≤ chipH k + 2) (hd : d ≤ 3 * mE)
    (hiL : iLen ≤ slot) (hqL : qLen ≤ slot) (hcL : cntLen ≤ slot) (h17 : 17 ≤ slot)
    {iBuf xBuf vOut bdOut cb mb qb out keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges
     nodeOut gBdOut touched mapOut : List ℕ}
    {a0 a1 z m0 m1 n0 n1 b0 b1 c0 c1 d0 d1 : ℕ}
    (hiB : iBuf.length = iLen) (hxB : xBuf.length = slot) (hvO : vOut.length = slot)
    (hbO : bdOut.length = slot) (hcb : cb.length = slot) (hmb : mb.length = 4)
    (hqb : qb.length = qLen) (hout : out.length = slot) (hkeys : keys.length = slot)
    (hpv : pVerts.length = slot) (hpoff : pOff.length = slot) (hpe : pEdges.length = slot)
    (hord : ord.length = slot) (htmp : tmp.length = slot) (hcnt : cnt.length = cntLen)
    (hvl : vList.length = slot) (hacc : accBuf.length = slot) (hoff : off.length = slot)
    (hed : edges.length = slot) (hno : nodeOut.length = slot) (hgbd : gBdOut.length = slot)
    (htc : touched.length = slot) (hmo : mapOut.length = slot) :
    Assn.list (sc + 12 * slot) vOut * Assn.list (sc + 13 * slot) bdOut *
    Assn.list (sc + 26 * slot) off * Assn.list (sc + 27 * slot) edges *
    tubrSmallLcAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 32 * slot) (sc + 14 * slot)
      (sc + 2 * slot) (sc + 32 * slot + 2) (sc + 15 * slot) (sc + 1 * slot)
      (sc + 16 * slot) (sc + 32 * slot + 6) (sc + 32 * slot + 7)
      (4 * d) (chipH i) iBuf xBuf cb mb qb out a0 a1 z m0 m1 *
    tubrSmallTblAssn (sc + 17 * slot) (sc + 18 * slot) (sc + 19 * slot) (sc + 20 * slot)
      keys pVerts pOff pEdges *
    tubrSmallPackOnlyAssn (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 3 * slot)
      (sc + 24 * slot) (sc + 25 * slot) (sc + 32 * slot + 9)
      d ord tmp cnt vList accBuf n0 n1 *
    tubrSmallSfOnlyAssn (sc + 28 * slot) (sc + 29 * slot) (sc + 30 * slot) (sc + 31 * slot)
      (sc + 32 * slot + 11) (sc + 32 * slot + 13) (sc + 32 * slot + 15)
      nodeOut gBdOut touched mapOut b0 b1 c0 c1 d0 d1 *
    (Assn.list (sc + 1 * slot + 4 * d) (List.replicate (12 * mE - 4 * d) 0) *
     Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
     Assn.list (sc + 3 * slot + d) (List.replicate (3 * mE - d) 0) *
     (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
      Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
      Assn.block (sc + 23 * slot + cntLen) (slot - cntLen) *
      Assn.block (sc + 32 * slot + 17) (slot - 17))) ≤
    Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) *
    Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) *
    Assn.list (sc + 3 * slot) (List.replicate (3 * mE) 0) *
    Assn.block (sc + 10 * slot) (23 * slot) := by
  rw [tubr_rep_split h4d, tubr_rep_split hhi, tubr_rep_split hd, small_slots23_split hiL hqL hcL h17]
  have hblk :
      Assn.list (sc + 10 * slot) iBuf * Assn.list (sc + 11 * slot) xBuf *
      Assn.list (sc + 12 * slot) vOut * Assn.list (sc + 13 * slot) bdOut *
      Assn.list (sc + 14 * slot) cb * Assn.list (sc + 15 * slot) qb *
      Assn.list (sc + 16 * slot) out * Assn.list (sc + 17 * slot) keys *
      Assn.list (sc + 18 * slot) pVerts * Assn.list (sc + 19 * slot) pOff *
      Assn.list (sc + 20 * slot) pEdges * Assn.list (sc + 21 * slot) ord *
      Assn.list (sc + 22 * slot) tmp * Assn.list (sc + 23 * slot) cnt *
      Assn.list (sc + 24 * slot) vList * Assn.list (sc + 25 * slot) accBuf *
      Assn.list (sc + 26 * slot) off * Assn.list (sc + 27 * slot) edges *
      Assn.list (sc + 28 * slot) nodeOut * Assn.list (sc + 29 * slot) gBdOut *
      Assn.list (sc + 30 * slot) touched * Assn.list (sc + 31 * slot) mapOut *
      ((sc + 32 * slot ↦ a0) * (sc + 32 * slot + 1 ↦ a1)) *
      Assn.list (sc + 32 * slot + 2) mb *
      (sc + 32 * slot + 6 ↦ z) *
      ((sc + 32 * slot + 7 ↦ m0) * (sc + 32 * slot + 7 + 1 ↦ m1)) *
      ((sc + 32 * slot + 9 ↦ n0) * (sc + 32 * slot + 9 + 1 ↦ n1)) *
      ((sc + 32 * slot + 11 ↦ b0) * (sc + 32 * slot + 11 + 1 ↦ b1)) *
      ((sc + 32 * slot + 13 ↦ c0) * (sc + 32 * slot + 13 + 1 ↦ c1)) *
      ((sc + 32 * slot + 15 ↦ d0) * (sc + 32 * slot + 15 + 1 ↦ d1)) ≤
      Assn.block (sc + 10 * slot) iLen * Assn.block (sc + 11 * slot) slot *
      Assn.block (sc + 12 * slot) slot * Assn.block (sc + 13 * slot) slot *
      Assn.block (sc + 14 * slot) slot * Assn.block (sc + 15 * slot) qLen *
      Assn.block (sc + 16 * slot) slot * Assn.block (sc + 17 * slot) slot *
      Assn.block (sc + 18 * slot) slot * Assn.block (sc + 19 * slot) slot *
      Assn.block (sc + 20 * slot) slot * Assn.block (sc + 21 * slot) slot *
      Assn.block (sc + 22 * slot) slot * Assn.block (sc + 23 * slot) cntLen *
      Assn.block (sc + 24 * slot) slot * Assn.block (sc + 25 * slot) slot *
      Assn.block (sc + 26 * slot) slot * Assn.block (sc + 27 * slot) slot *
      Assn.block (sc + 28 * slot) slot * Assn.block (sc + 29 * slot) slot *
      Assn.block (sc + 30 * slot) slot * Assn.block (sc + 31 * slot) slot *
      Assn.block (sc + 32 * slot) 2 * Assn.block (sc + 32 * slot + 2) 4 *
      Assn.block (sc + 32 * slot + 6) 1 * Assn.block (sc + 32 * slot + 7) 2 *
      Assn.block (sc + 32 * slot + 9) 2 * Assn.block (sc + 32 * slot + 11) 2 *
      Assn.block (sc + 32 * slot + 13) 2 * Assn.block (sc + 32 * slot + 15) 2 := by
    refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le
        (Assn.list_le_block hiB) (Assn.list_le_block hxB)) (Assn.list_le_block hvO))
        (Assn.list_le_block hbO)) (Assn.list_le_block hcb)) (Assn.list_le_block hqb))
        (Assn.list_le_block hout)) (Assn.list_le_block hkeys)) (Assn.list_le_block hpv))
        (Assn.list_le_block hpoff)) (Assn.list_le_block hpe)) (Assn.list_le_block hord))
        (Assn.list_le_block htmp)) (Assn.list_le_block hcnt)) (Assn.list_le_block hvl))
        (Assn.list_le_block hacc)) (Assn.list_le_block hoff)) (Assn.list_le_block hed))
        (Assn.list_le_block hno)) (Assn.list_le_block hgbd)) (Assn.list_le_block htc))
        (Assn.list_le_block hmo)) tubr_pts2_le_block) (Assn.list_le_block hmb))
        tubr_pts1_le_block) tubr_pts2_le_block) tubr_pts2_le_block) tubr_pts2_le_block)
        tubr_pts2_le_block) tubr_pts2_le_block
  have hLHS :
      Assn.list (sc + 12 * slot) vOut * Assn.list (sc + 13 * slot) bdOut *
      Assn.list (sc + 26 * slot) off * Assn.list (sc + 27 * slot) edges *
      tubrSmallLcAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 32 * slot) (sc + 14 * slot)
        (sc + 2 * slot) (sc + 32 * slot + 2) (sc + 15 * slot) (sc + 1 * slot)
        (sc + 16 * slot) (sc + 32 * slot + 6) (sc + 32 * slot + 7)
        (4 * d) (chipH i) iBuf xBuf cb mb qb out a0 a1 z m0 m1 *
      tubrSmallTblAssn (sc + 17 * slot) (sc + 18 * slot) (sc + 19 * slot) (sc + 20 * slot)
        keys pVerts pOff pEdges *
      tubrSmallPackOnlyAssn (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 3 * slot)
        (sc + 24 * slot) (sc + 25 * slot) (sc + 32 * slot + 9)
        d ord tmp cnt vList accBuf n0 n1 *
      tubrSmallSfOnlyAssn (sc + 28 * slot) (sc + 29 * slot) (sc + 30 * slot) (sc + 31 * slot)
        (sc + 32 * slot + 11) (sc + 32 * slot + 13) (sc + 32 * slot + 15)
        nodeOut gBdOut touched mapOut b0 b1 c0 c1 d0 d1 *
      (Assn.list (sc + 1 * slot + 4 * d) (List.replicate (12 * mE - 4 * d) 0) *
       Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
       Assn.list (sc + 3 * slot + d) (List.replicate (3 * mE - d) 0) *
       (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
        Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
        Assn.block (sc + 23 * slot + cntLen) (slot - cntLen) *
        Assn.block (sc + 32 * slot + 17) (slot - 17))) =
      (Assn.list (sc + 10 * slot) iBuf * Assn.list (sc + 11 * slot) xBuf *
       Assn.list (sc + 12 * slot) vOut * Assn.list (sc + 13 * slot) bdOut *
       Assn.list (sc + 14 * slot) cb * Assn.list (sc + 15 * slot) qb *
       Assn.list (sc + 16 * slot) out * Assn.list (sc + 17 * slot) keys *
       Assn.list (sc + 18 * slot) pVerts * Assn.list (sc + 19 * slot) pOff *
       Assn.list (sc + 20 * slot) pEdges * Assn.list (sc + 21 * slot) ord *
       Assn.list (sc + 22 * slot) tmp * Assn.list (sc + 23 * slot) cnt *
       Assn.list (sc + 24 * slot) vList * Assn.list (sc + 25 * slot) accBuf *
       Assn.list (sc + 26 * slot) off * Assn.list (sc + 27 * slot) edges *
       Assn.list (sc + 28 * slot) nodeOut * Assn.list (sc + 29 * slot) gBdOut *
       Assn.list (sc + 30 * slot) touched * Assn.list (sc + 31 * slot) mapOut *
       ((sc + 32 * slot ↦ a0) * (sc + 32 * slot + 1 ↦ a1)) *
       Assn.list (sc + 32 * slot + 2) mb *
       (sc + 32 * slot + 6 ↦ z) *
       ((sc + 32 * slot + 7 ↦ m0) * (sc + 32 * slot + 7 + 1 ↦ m1)) *
       ((sc + 32 * slot + 9 ↦ n0) * (sc + 32 * slot + 9 + 1 ↦ n1)) *
       ((sc + 32 * slot + 11 ↦ b0) * (sc + 32 * slot + 11 + 1 ↦ b1)) *
       ((sc + 32 * slot + 13 ↦ c0) * (sc + 32 * slot + 13 + 1 ↦ c1)) *
       ((sc + 32 * slot + 15 ↦ d0) * (sc + 32 * slot + 15 + 1 ↦ d1))) *
      (Assn.list (sc + 1 * slot) (List.replicate (4 * d) 0) *
       Assn.list (sc + 1 * slot + 4 * d) (List.replicate (12 * mE - 4 * d) 0) *
       Assn.list (sc + 2 * slot) (List.replicate (chipH i + 2) 0) *
       Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
       Assn.list (sc + 3 * slot) (List.replicate d 0) *
       Assn.list (sc + 3 * slot + d) (List.replicate (3 * mE - d) 0) *
       (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
        Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
        Assn.block (sc + 23 * slot + cntLen) (slot - cntLen) *
        Assn.block (sc + 32 * slot + 17) (slot - 17))) := by
    unfold tubrSmallLcAssn tubrSmallTblAssn tubrSmallPackOnlyAssn tubrSmallSfOnlyAssn; ac_rfl
  rw [hLHS]
  exact (Assn.mul_le_mul_of_le hblk le_rfl).trans (le_of_eq (by ac_rfl))

private lemma se_open_small_slots {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {sc slot mE k i d iLen qLen cntLen : ℕ} {Hs : List Assn}
    (hk0 : Hs[0]? = some (Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0)))
    (hk1 : Hs[1]? = some (Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0)))
    (hk2 : Hs[2]? = some (Assn.list (sc + 3 * slot) (List.replicate (3 * mE) 0)))
    (hk3 : Hs[3]? = some (Assn.block (sc + 10 * slot) (23 * slot)))
    (h4d : 4 * d ≤ 12 * mE) (hhi : chipH i + 2 ≤ chipH k + 2) (hd : d ≤ 3 * mE)
    (hiL : iLen ≤ slot) (hqL : qLen ≤ slot) (hcL : cntLen ≤ slot) (h17 : 17 ≤ slot)
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ iBuf xBuf vOut bdOut cb mb qb out keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges
        nodeOut gBdOut touched mapOut : List ℕ,
      ∀ a0 a1 z m0 m1 n0 n1 b0 b1 c0 c1 d0 d1 : ℕ,
      iBuf.length = iLen → xBuf.length = slot → vOut.length = slot → bdOut.length = slot →
      cb.length = slot → mb.length = 4 → qb.length = qLen → out.length = slot →
      keys.length = slot → pVerts.length = slot → pOff.length = slot → pEdges.length = slot →
      ord.length = slot → tmp.length = slot → cnt.length = cntLen → vList.length = slot →
      accBuf.length = slot → off.length = slot → edges.length = slot → nodeOut.length = slot →
      gBdOut.length = slot → touched.length = slot → mapOut.length = slot →
      SE w p names l c
        (Assn.list (sc + 12 * slot) vOut :: Assn.list (sc + 13 * slot) bdOut ::
         Assn.list (sc + 26 * slot) off :: Assn.list (sc + 27 * slot) edges ::
         tubrSmallLcAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 32 * slot) (sc + 14 * slot)
           (sc + 2 * slot) (sc + 32 * slot + 2) (sc + 15 * slot) (sc + 1 * slot)
           (sc + 16 * slot) (sc + 32 * slot + 6) (sc + 32 * slot + 7)
           (4 * d) (chipH i) iBuf xBuf cb mb qb out a0 a1 z m0 m1 ::
         tubrSmallTblAssn (sc + 17 * slot) (sc + 18 * slot) (sc + 19 * slot) (sc + 20 * slot)
           keys pVerts pOff pEdges ::
         tubrSmallPackOnlyAssn (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 3 * slot)
           (sc + 24 * slot) (sc + 25 * slot) (sc + 32 * slot + 9)
           d ord tmp cnt vList accBuf n0 n1 ::
         tubrSmallSfOnlyAssn (sc + 28 * slot) (sc + 29 * slot) (sc + 30 * slot) (sc + 31 * slot)
           (sc + 32 * slot + 11) (sc + 32 * slot + 13) (sc + 32 * slot + 15)
           nodeOut gBdOut touched mapOut b0 b1 c0 c1 d0 d1 ::
         (Assn.list (sc + 1 * slot + 4 * d) (List.replicate (12 * mE - 4 * d) 0) *
          Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
          Assn.list (sc + 3 * slot + d) (List.replicate (3 * mE - d) 0) *
          (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
           Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
           Assn.block (sc + 23 * slot + cntLen) (slot - cntLen) *
           Assn.block (sc + 32 * slot + 17) (slot - 17))) ::
         Hs.drop 4) s Q) :
    SE w p names l c Hs s Q := by
  rcases Hs with _ | ⟨A0, _ | ⟨A1, _ | ⟨A2, _ | ⟨A3, rest⟩⟩⟩⟩
  all_goals simp at hk0 hk1 hk2 hk3
  subst hk0 hk1 hk2 hk3
  have hsplit : SE w p names l c
      (Assn.block (sc + 10 * slot) iLen :: Assn.block (sc + 11 * slot) slot ::
       Assn.block (sc + 12 * slot) slot :: Assn.block (sc + 13 * slot) slot ::
       Assn.block (sc + 14 * slot) slot :: Assn.block (sc + 15 * slot) qLen ::
       Assn.block (sc + 16 * slot) slot :: Assn.block (sc + 17 * slot) slot ::
       Assn.block (sc + 18 * slot) slot :: Assn.block (sc + 19 * slot) slot ::
       Assn.block (sc + 20 * slot) slot :: Assn.block (sc + 21 * slot) slot ::
       Assn.block (sc + 22 * slot) slot :: Assn.block (sc + 23 * slot) cntLen ::
       Assn.block (sc + 24 * slot) slot :: Assn.block (sc + 25 * slot) slot ::
       Assn.block (sc + 26 * slot) slot :: Assn.block (sc + 27 * slot) slot ::
       Assn.block (sc + 28 * slot) slot :: Assn.block (sc + 29 * slot) slot ::
       Assn.block (sc + 30 * slot) slot :: Assn.block (sc + 31 * slot) slot ::
       Assn.block (sc + 32 * slot) 2 :: Assn.block (sc + 32 * slot + 2) 4 ::
       Assn.block (sc + 32 * slot + 6) 1 :: Assn.block (sc + 32 * slot + 7) 2 ::
       Assn.block (sc + 32 * slot + 9) 2 :: Assn.block (sc + 32 * slot + 11) 2 ::
       Assn.block (sc + 32 * slot + 13) 2 :: Assn.block (sc + 32 * slot + 15) 2 ::
       (Assn.list (sc + 1 * slot) (List.replicate (4 * d) 0) *
        Assn.list (sc + 2 * slot) (List.replicate (chipH i + 2) 0) *
        Assn.list (sc + 3 * slot) (List.replicate d 0) *
        (Assn.list (sc + 1 * slot + 4 * d) (List.replicate (12 * mE - 4 * d) 0) *
         Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
         Assn.list (sc + 3 * slot + d) (List.replicate (3 * mE - d) 0) *
         (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
          Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
          Assn.block (sc + 23 * slot + cntLen) (slot - cntLen) *
          Assn.block (sc + 32 * slot + 17) (slot - 17)))) :: rest) s Q →
      SE w p names l c
        (Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) ::
         Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) ::
         Assn.list (sc + 3 * slot) (List.replicate (3 * mE) 0) ::
         Assn.block (sc + 10 * slot) (23 * slot) :: rest) s Q := by
    intro h'; unfold SE at h' ⊢
    refine Tri.mono_pre h' fun ρ => ?_
    simp only [List.prod_cons, tubr_rep_split h4d, tubr_rep_split hhi, tubr_rep_split hd,
      small_slots23_split hiL hqL hcL h17]
    exact le_of_eq (by ac_rfl)
  simp only [Nat.one_mul] at hsplit ⊢
  apply hsplit
  refine se_open_block (pre := []) fun iBuf hiB => ?_
  refine se_open_block (pre := [_]) fun xBuf hxB => ?_
  refine se_open_block (pre := [_, _]) fun vOut hvO => ?_
  refine se_open_block (pre := [_, _, _]) fun bdOut hbO => ?_
  refine se_open_block (pre := [_, _, _, _]) fun cb hcb => ?_
  refine se_open_block (pre := [_, _, _, _, _]) fun qb hqb => ?_
  refine se_open_block (pre := [_, _, _, _, _, _]) fun out hout => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _]) fun keys hkeys => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _]) fun pVerts hpv => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _]) fun pOff hpoff => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _]) fun pEdges hpe => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _]) fun ord hord => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _]) fun tmp htmp => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _]) fun cnt hcnt => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun vList hvl => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun accBuf hacc => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun off hoff => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun edges hed => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun nodeOut hno => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun gBdOut hgbd => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun touched htc => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun mapOut hmo => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lA hlA => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun mb hmb => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lZ hlZ => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lM hlM => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lN hlN => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lB hlB => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lC hlC => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lD hlD => ?_
  rcases lA with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlA
  rcases lZ with _ | ⟨z, _ | _⟩ <;> simp at hlZ
  rcases lM with _ | ⟨m0, _ | ⟨m1, _ | _⟩⟩ <;> simp at hlM
  rcases lN with _ | ⟨n0, _ | ⟨n1, _ | _⟩⟩ <;> simp at hlN
  rcases lB with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlB
  rcases lC with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlC
  rcases lD with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp at hlD
  have hgoal := h iBuf xBuf vOut bdOut cb mb qb out keys pVerts pOff pEdges ord tmp cnt vList accBuf off edges
    nodeOut gBdOut touched mapOut a0 a1 z m0 m1 n0 n1 b0 b1 c0 c1 d0 d1
    hiB hxB hvO hbO hcb hmb hqb hout hkeys hpv hpoff hpe hord htmp hcnt hvl hacc hoff hed hno hgbd htc hmo
  unfold SE at hgoal ⊢
  refine Tri.mono_pre hgoal fun ρ => ?_
  simp only [List.drop_succ_cons, List.drop_zero, List.prod_cons, List.prod_append, List.prod_nil,
    tubrSmallLcAssn, tubrSmallTblAssn, tubrSmallPackOnlyAssn, tubrSmallSfOnlyAssn, Assn.list, mul_one]
  exact le_of_eq (by ac_rfl)

/-! ## Pure arithmetic helpers -/

private lemma phaseSmall_sbdSpace_le {d nV sumI : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) :
    sbdSpace (2 * d + 1) (2 * d + 1) (1 + 2 * sumI) (nV + 2 * sumI) (4 * d) (1 + 4 * sumI) nV ≤
      150 * (d + sumI) := by
  unfold sbdSpace hgSpace; wr_omega

private lemma ps_st0_bounds {d nV sumI w nodeNext teNext adhNext vNext edgeNext numEdges incNext totalInc nSz0
    capN capTE capA capV capE capI : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz4 : 4 * (d + sumI) + 10 < 2 ^ w)
    (hnN : nodeNext = d + 1) (hteN : teNext = d + 1) (haN : adhNext = 1 + sumI)
    (hvN : vNext = nV) (heN : edgeNext = d) (hnum : numEdges = d)
    (hiN : incNext = 1 + sumI) (htot : totalInc = sumI) (hnsz : nSz0 = d + sumI)
    (hcN : capN = 2 * d + 1) (hcTE : capTE = 2 * d + 1) (hcA : capA = 1 + 2 * sumI)
    (hcV : capV = nV + 2 * sumI) (hcE : capE = 4 * d) (hcI : capI = 1 + 4 * sumI) :
    nodeNext + d ≤ capN ∧ teNext + d ≤ capTE ∧ adhNext + totalInc ≤ capA ∧
    vNext + 2 * totalInc ≤ capV ∧ edgeNext + 3 * d ≤ capE ∧ incNext + 3 * totalInc ≤ capI ∧
    nodeNext + d < 2 ^ w ∧ 2 * (teNext + d) < 2 ^ w ∧ adhNext + totalInc < 2 ^ w ∧
    vNext + 2 * totalInc + 1 < 2 ^ w ∧ 2 * totalInc + 1 < 2 ^ w ∧
    numEdges + 2 * d + 4 < 2 ^ w ∧ totalInc + 3 * totalInc < 2 ^ w ∧
    nSz0 + totalInc + 2 < 2 ^ w ∧ d + 2 * totalInc + 2 < 2 ^ w ∧ nV + 2 < 2 ^ w ∧
    capV + 2 < 2 ^ w ∧ d + 2 < 2 ^ w := by
  wr_omega

private lemma phaseSmall_step_cost_arith {d nV sumI sz i k r stVN stAN repW : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz : d + sumI = sz)
    (hVN : stVN ≤ nV + 2 * sumI + 2 * (d * k)) (hAN : stAN ≤ 1 + 2 * sumI + d * k)
    (hRep : repW ≤ 50 * (nV + 2 * sumI + 2 * (d * k)) + 600 * (2 * d + 1) * max r k + 500 * sz + 4200 * d + 3000) :
    (70 * d + 90 * sumI + 160) + tubrRefineSmallCost i k r d sumI nV +
      (60 * stVN + 60 * stAN + 160) + 30 + repW + 350 ≤
    tubrPhaseSmallUnit i k r * sz := by
  wr_set rE := max r k
  wr_set B := tubrEnumEdgeBound (chipH i) i
  wr_set T := tubrEnumT (chipH i) rE
  unfold tubrRefineSmallCost tubrSmallCost tubrSmallPackCost tubrPhaseSmallUnit
  have h1 : tubrEnumStepCost (chipH i) i rE * d ≤ tubrEnumStepCost (chipH i) i rE * sz :=
    Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : (150 * (d * B) + 90 * (nV + 2 * sumI + 1) + 240) * (i + 1) ≤
      (150 * B + 600) * (i + 1) * sz := by
    have ha : 150 * (d * B) + 90 * (nV + 2 * sumI + 1) + 240 ≤ (150 * B + 600) * sz := by
      have hb : 150 * (d * B) ≤ 150 * B * sz := by
        calc 150 * (d * B) = 150 * B * d := by ring
          _ ≤ 150 * B * sz := Nat.mul_le_mul_left _ (by wr_omega)
      have hc : (150 * B + 600) * sz = 150 * B * sz + 600 * sz := by ring
      wr_omega
    calc (150 * (d * B) + 90 * (nV + 2 * sumI + 1) + 240) * (i + 1)
        ≤ (150 * B + 600) * sz * (i + 1) := Nat.mul_le_mul_right (i + 1) ha
      _ = (150 * B + 600) * (i + 1) * sz := by ring
  have h3 : (tubrPackRunStepCost rE T + 90 * i + 400) * (d * B) ≤
      (tubrPackRunStepCost rE T + 90 * i + 400) * B * sz := by
    calc (tubrPackRunStepCost rE T + 90 * i + 400) * (d * B)
        = (tubrPackRunStepCost rE T + 90 * i + 400) * B * d := by ring
      _ ≤ (tubrPackRunStepCost rE T + 90 * i + 400) * B * sz := Nat.mul_le_mul_left _ (by wr_omega)
  have h4 : 600 * (2 * d + 1) * rE + 280 * (d * k) ≤ 2200 * (rE + 1) * sz := by
    have ha : 2 * d + 1 ≤ 3 * sz := by wr_omega
    have hb : 600 * (2 * d + 1) * rE ≤ 1800 * (rE + 1) * sz := by
      calc 600 * (2 * d + 1) * rE
          ≤ 600 * (3 * sz) * (rE + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 600 ha) (Nat.le_succ _)
        _ = 1800 * (rE + 1) * sz := by ring
    have hc : 280 * (d * k) ≤ 400 * (rE + 1) * sz := by
      have hkr : k ≤ rE + 1 := by dsimp [rE]; wr_omega
      calc 280 * (d * k) ≤ 400 * (sz * (rE + 1)) :=
            Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (by wr_omega) hkr)
        _ = 400 * (rE + 1) * sz := by ring
    have hd' : 2200 * (rE + 1) * sz = 1800 * (rE + 1) * sz + 400 * (rE + 1) * sz := by ring
    wr_omega
  have h5 : (tubrEnumStepCost (chipH i) i rE +
      (150 * B + 600) * (i + 1) + (tubrPackRunStepCost rE T + 90 * i + 400) * B +
      2200 * (rE + 1) + 25000) * sz =
      tubrEnumStepCost (chipH i) i rE * sz + (150 * B + 600) * (i + 1) * sz +
      (tubrPackRunStepCost rE T + 90 * i + 400) * B * sz +
      2200 * (rE + 1) * sz + 25000 * sz := by ring
  change _ ≤ (tubrEnumStepCost (chipH i) i rE +
      (150 * B + 600) * (i + 1) + (tubrPackRunStepCost rE T + 90 * i + 400) * B +
      2200 * (rE + 1) + 25000) * sz
  rw [h5]
  wr_linarith

/-! ## Verification of `tubrRefineSmall` and `tubrPhaseSmall` -/

set_option maxHeartbeats 800000 in
/-- Verification of the loop-free single-torso Phase B refiner `tubrRefineSmall`. -/
theorem tubrRefineSmall_meets {w : ℕ} {p : Program} {f sbdInitP popTrivP smallP : ℕ}
    (hp : p.procs[f]? = some (tubrRefineSmall sbdInitP popTrivP smallP))
    (hInit : Meets w p sbdInitP ((sbdInitSpec w).withCost fun _ _ => 500))
    (hPop : Meets w p popTrivP ((tubrPopulateTrivSpec w).withCost fun I _ =>
      620 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 45 * I.nV + 650))
    (hSmall : Meets w p smallP ((tubrSmallSpec w).withCost fun I _ =>
      tubrSmallCost I.d I.St0.hg.capV I.k I.r I.St0.hg.totalInc)) :
    Meets w p f ((tubrRefineOneSpec w MultTorsoOK SmallTorsoOK
      tubrWorkAssn (TubrSmallExtra w) chipS chipH).withCost fun I _ =>
        tubrRefineSmallCost I.i I.k I.r I.d I.sumI I.nV) := by
  sep_enter I with hOk
  obtain ⟨h17_sl, hiLen_sl, hrEiLen_sl, hk_sl, hBT_sl, h3mBk_sl, h3mB1_sl, h3mBT_sl,
    h9m1_sl, hcsT_sl, h6m_sl, hwI, hwO, hwrT, hwM, hwMk, hwP⟩ := hOk.hextra
  wr_set rE := max I.r I.k
  wr_set Tk := tubrEnumT (chipH I.k) rE
  wr_set Bk := tubrEnumEdgeBound (chipH I.k) I.k
  wr_set iLen := 2 * Tk + 1
  wr_set Ti := tubrEnumT (chipH I.i) rE
  wr_set Bi := tubrEnumEdgeBound (chipH I.i) I.i
  have hch_mono : chipH I.i ≤ chipH I.k := chipH_mono hOk.hi1 hOk.hik
  have hcs_mono : chipS I.i ≤ chipS I.k := by
    unfold chipS; simp only [show I.i ≠ 0 by have := hOk.hi1; wr_omega, show I.k ≠ 0 by have := hOk.hk; wr_omega, ↓reduceIte]
    exact (Nat.pow_le_pow_left hOk.hik _).trans (Nat.pow_le_pow_right hOk.hk (by have := hOk.hik; wr_omega))
  have hT_mono : Ti ≤ Tk := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by wr_omega) _)
  have hB_mono : Bi ≤ Bk := by
    dsimp only [Bi, Bk]; unfold tubrEnumEdgeBound
    exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (by wr_omega) _).trans
      (Nat.pow_le_pow_right (by wr_omega) (by have := hOk.hik; wr_omega)))
  have hsz_eq : I.d + I.sumI = I.SC.nSize.getD I.t 0 := by have := hOk.hsum_eq; have := hOk.hsz_ge_d; wr_omega
  have hsz_le_rE : I.d + I.sumI ≤ 3 * (rE + 1) * I.G.edges.card := by
    have := hOk.hsz_le_3m; dsimp only [rE]; wr_omega
  have h3m1_le_sl : 3 * (rE + 1) * I.G.edges.card + 1 ≤ I.slot := by
    have h9 : 9 * (rE + 1) * I.G.edges.card = 3 * (3 * (rE + 1) * I.G.edges.card) := by ring
    wr_omega
  have hsz4_w : 4 * (I.d + I.sumI) + 10 < 2 ^ w := by
    have h2 : 12 * (rE + 1) * I.G.edges.card + 10 < 2 ^ w := hOk.hwSz
    have h4 : 4 * (3 * (rE + 1) * I.G.edges.card) = 12 * (rE + 1) * I.G.edges.card := by ring
    wr_omega
  have hslot_le : I.sc + 48 * I.slot < 2 ^ w := hOk.hwSc
  have hcN_w : 2 * I.d + 1 < 2 ^ w := by wr_omega
  have hcA_w : 1 + 2 * I.sumI < 2 ^ w := by wr_omega
  have hcV_w : I.nV + 2 * I.sumI < 2 ^ w := by have := hOk.hnV_le_sum; wr_omega
  have hcE_w : 4 * I.d < 2 ^ w := by wr_omega
  have hcI_w : 1 + 4 * I.sumI < 2 ^ w := by wr_omega
  have h1W : 1 < 2 ^ w := by have := hOk.hw28; wr_omega
  sep_apply (small_work_split_lv I.sc I.slot I.G.edges.card I.k)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Call `sbdInitP`
  wr_set cV := I.nV + 2 * I.sumI
  wr_set sp := sbdSpace (2 * I.d + 1) (2 * I.d + 1) (1 + 2 * I.sumI) cV (4 * I.d) (1 + 4 * I.sumI) I.nV
  have hsp_le : sp ≤ 150 * (I.d + I.sumI) := phaseSmall_sbdSpace_le hOk.hd3 hOk.hnV_le_sum
  have hsp_rem : sp ≤ I.tankRem := hsp_le.trans (by have := hOk.htank; wr_omega)
  have htank_eq : I.tankRem = sp + (I.tankRem - sp) := by wr_omega
  have hsp_w : I.hPtr + sp < 2 ^ w := by have := hOk.hwTank; wr_omega
  have hw28 := hOk.hw28
  sep_apply (congrArg (Assn.tank I.hPtr) htank_eq)
  sep_step from (2 * I.d + 1, 2 * I.d + 1, 1 + 2 * I.sumI, cV, 4 * I.d, 1 + 4 * I.sumI, I.nV, I.tankRem - sp)
  have hhPtr_eq : hPtr = I.hPtr + sp := by assumption
  subst hhPtr_eq
  wr_set stL := mkSBDLayout I.hPtr (2 * I.d + 1) (2 * I.d + 1) (1 + 2 * I.sumI) cV (4 * I.d) (1 + 4 * I.sumI) I.nV
  have hstAd0 : stL.AddrsOk (emptySBDState (2 * I.d + 1) (2 * I.d + 1) (1 + 2 * I.sumI) cV (4 * I.d) (1 + 4 * I.sumI) I.nV) w :=
    mkSBDLayout_addrsOk hsp_w
  -- `lvBufP := sc + 9 * slot` and open `lvBuf` block (index 3)
  sep_step
  refine se_open_block_at 3 rfl fun lv0 hlv0 => ?_
  dsimp only [List.set]
  -- Call `popTrivP`
  have ⟨hd_card, hsum_d, _⟩ := torso_d_and_sumInc hOk.hVA hOk.ht_deg
  dsimp only at hd_card hsum_d
  have hd_le_sl : I.d ≤ I.slot := by wr_omega
  have heiRem : edgeIdsRemInc (I.SC.torsoHGraph I.t) I.edgeIds 0 I.d = I.sumI := by
    rw [edgeIdsRemInc_zero_eq (by rw [hOk.hei_len]; exact hd_le_sl) hOk.hei_nd hOk.hei_set]
    have := hOk.hd_eq; wr_omega
  have hH_norm : (I.SC.torsoHGraph I.t).IsNormal :=
    ((SBDState.torsoHGraph_iso_toSBD_torso hOk.hVA hOk.ht_deg).isNormal_iff).mp
      (hOk.hVA.valid.toSBD.torso_isNormal hOk.ht_deg)
  let popIn : TubrPopIn := ⟨I.G, I.L, I.SC, I.t, I.vm, I.l2a, I.edgeIds, lv0, I.d, I.nV, stL,
    2 * I.d + 1, 2 * I.d + 1, 1 + 2 * I.sumI, cV, 4 * I.d, 1 + 4 * I.sumI, I.nV⟩
  have hPop_VA : popIn.S.ValidAdh popIn.G := hOk.hVA
  have hPop_cap : popIn.t < popIn.S.capN := hOk.ht_cap
  have hPop_act : popIn.S.nActive.getD popIn.t 0 = 1 := hOk.ht_act
  have hPop_int : popIn.S.nIsLeaf.getD popIn.t 0 = 0 := hOk.ht_int
  have hPop_vm0 : popIn.S.hg.vMark = List.replicate popIn.S.hg.capV 0 := hOk.hvm0
  have hPop_vmL : popIn.vm.length = popIn.S.hg.capV := hOk.hvm_len
  have hPop_comp : VertCompaction (popIn.S.torsoHGraph popIn.t) popIn.nV popIn.l2a popIn.vm := hOk.hcomp
  have hPop_nd : (popIn.edgeIds.take popIn.d).Nodup := hOk.hei_nd
  have hPop_set : (popIn.edgeIds.take popIn.d).toFinset = (popIn.S.torsoHGraph popIn.t).edges := hOk.hei_set
  have hPop_d3 : 3 ≤ popIn.d := hOk.hd3
  have hPop_eiL : popIn.d ≤ popIn.edgeIds.length := by dsimp [popIn]; rw [hOk.hei_len]; exact hd_le_sl
  have hPop_cN : popIn.d + 1 ≤ popIn.capN := by dsimp [popIn]; wr_omega
  have hPop_cTE : popIn.d + 1 ≤ popIn.capTE := by dsimp [popIn]; wr_omega
  have hPop_cA : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capA := by
    dsimp [popIn]; rw [heiRem]; wr_omega
  have hPop_cV : popIn.nV ≤ popIn.capV := by dsimp [popIn, cV]; have := hOk.hnV_le_sum; wr_omega
  have hPop_cVG : popIn.nV ≤ popIn.capVG := by dsimp [popIn]; wr_omega
  have hPop_cE : popIn.d ≤ popIn.capE := by dsimp [popIn]; wr_omega
  have hPop_cI : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capI := by
    dsimp [popIn]; rw [heiRem]; wr_omega
  have hPop_lvL : edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.lvBuf.length := by
    dsimp [popIn]; rw [heiRem, hlv0]; wr_omega
  have hPop_Ad : popIn.L.AddrsOk popIn.S w := hOk.hAd
  have hl2aP_w : I.sc + 5 * I.slot + popIn.l2a.length < 2 ^ w :=
    slot_addr_lt hslot_le (by decide) (by dsimp [popIn]; rw [hOk.hl2a_len])
  have heiP_w : I.sc + 6 * I.slot + popIn.edgeIds.length < 2 ^ w :=
    slot_addr_lt hslot_le (by decide) (by dsimp [popIn]; rw [hOk.hei_len])
  have hlvP_w : I.sc + 9 * I.slot + popIn.lvBuf.length < 2 ^ w :=
    slot_addr_lt hslot_le (by decide) (by dsimp [popIn]; rw [hlv0])
  have hPop_szW : popIn.d + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d + 2 < 2 ^ w := by
    dsimp [popIn]; rw [heiRem]; wr_omega
  have hPop_2dW : 2 * (popIn.d + 1) + 1 < 2 ^ w := by dsimp [popIn]; wr_omega
  have hPop_nVW : popIn.nV + 1 < 2 ^ w := by dsimp [popIn]; have := hOk.hnV_le_sum; wr_omega
  have hPop_sumW : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d < 2 ^ w := by
    dsimp [popIn]; rw [heiRem]; wr_omega
  sep_step from popIn
  dsimp only [popIn]
  wr_set St0 := St; wr_set lv1 := lvBuf'
  have hTriv0 : TrivSBDInv (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)) I.nV (I.edgeIds.take I.d) St0 := by assumption
  have hSt0_capN : St0.capN = 2 * I.d + 1 := by assumption
  have hSt0_capTE : St0.capTE = 2 * I.d + 1 := by assumption
  have hSt0_capA : St0.capA = 1 + 2 * I.sumI := by assumption
  have hSt0_capVG : St0.capVG = I.nV := by assumption
  have hSt0_capV : St0.hg.capV = cV := by assumption
  have hSt0_capE : St0.hg.capE = 4 * I.d := by assumption
  have hSt0_capI : St0.hg.capI = 1 + 4 * I.sumI := by assumption
  have hSt0_aN : St0.adhNext = 1 + I.sumI := by rwa [← heiRem]
  have hSt0_eN : St0.hg.edgeNext = I.d := by assumption
  have hSt0_num : St0.hg.numEdges = I.d := by assumption
  have hSt0_iN : St0.hg.incNext = 1 + I.sumI := by rwa [← heiRem]
  have hSt0_tot : St0.hg.totalInc = I.sumI := by rwa [← heiRem]
  have hSt0_deg : ∀ lv < cV, St0.hg.vDeg.getD lv 0 ≤ I.d := by assumption
  have hlv1_len : lv1.length = I.slot := (by assumption : lv1.length = lv0.length).trans hlv0
  have hSt0_Ad : stL.AddrsOk St0 w := by assumption
  sep_apply (Assn.list_le_block hlv1_len)
  -- `p0 := sc + 32 * slot` and open slots `1..3` + `10..32` in one shot!
  sep_step
  have h4d_le : 4 * I.d ≤ 12 * I.G.edges.card := by have := hOk.hd_le_3m; wr_omega
  have hhi_le : chipH I.i + 2 ≤ chipH I.k + 2 := by wr_omega
  have hqLen_le : Ti + 1 ≤ I.slot := by
    have : Ti + 1 ≤ iLen := by dsimp [iLen]; wr_omega
    wr_omega
  have hcntLen_le : cV + 1 ≤ I.slot := by
    have hcV_le : cV ≤ 9 * (rE + 1) * I.G.edges.card := by
      have h1 : cV ≤ 3 * (I.d + I.sumI) := by dsimp [cV]; have := hOk.hnV_le_sum; wr_omega
      have h2 : 3 * (3 * (rE + 1) * I.G.edges.card) = 9 * (rE + 1) * I.G.edges.card := by ring
      wr_omega
    wr_omega
  refine se_open_small_slots rfl rfl rfl rfl h4d_le hhi_le hOk.hd_le_3m
      hiLen_sl hqLen_le hcntLen_le h17_sl
    fun iB0 xB0 vO0 bdO0 cb0 mb0 qb0 out0 keys0 pv0 poff0 pe0 ord0 tmp0 cnt0 vl0 acc0 off0 ed0
      no0 gbd0 tc0 mo0 a0 a1 z m0 m1 n0 n1 b0 b1 c0 c1 d0 d1
      hiB0 hxB0 hvO0 hbdO0 hcb0 hmb0 hqb0 hout0 hkeys0 hpv0 hpoff0 hpe0 hord0 htmp0 hcnt0
      hvl0 hacc0 hoff0 hed0 hno0 hgbd0 htc0 hmo0 => ?_
  -- Construct `smIn : TubrSmallIn` and call `smallP`
  let Gc := compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)
  let smIn : TubrSmallIn := ⟨Gc, stL, St0, I.edgeIds.take I.d, I.d, I.nV, I.i, rE,
    iB0, xB0, vO0, bdO0, cb0, mb0, qb0, out0,
    keys0, pv0, poff0, pe0, ord0, tmp0, cnt0, vl0, acc0, off0, ed0, no0, gbd0, tc0, mo0⟩
  have hsm_eiL : (I.edgeIds.take I.d).length = I.d := by rw [List.length_take, Nat.min_eq_left hPop_eiL]
  have hSt0_nN : St0.nodeNext = I.d + 1 := by rw [hTriv0.nodeNext_eq, hsm_eiL]
  have hSt0_teN : St0.teNext = I.d + 1 := by rw [hTriv0.teNext_eq, hsm_eiL]
  have hSt0_vN : St0.vNext = I.nV := hTriv0.vNext_eq
  have hSt0_nSz0 : St0.nSize.getD 0 0 = I.d + I.sumI := by
    rw [hTriv0.nSize_root, hsm_eiL]
    have hsumGc : ((List.range I.d).map fun j => (Gc.inc ((I.edgeIds.take I.d).getD j 0)).card).sum = I.sumI := by
      have h1 := hTriv0.structV.hg_valid.totalInc_eq
      rw [hTriv0.hg_edges, hsm_eiL] at h1
      have h2 : ∑ e ∈ Finset.range I.d, (St0.hg.toHGraph.inc e).card =
          ((List.range I.d).map fun j => (Gc.inc ((I.edgeIds.take I.d).getD j 0)).card).sum := by
        rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        exact Finset.sum_congr rfl fun j hj => by
          rw [hTriv0.hg_inc j (by rw [hsm_eiL]; exact Finset.mem_range.mp hj)]
      dsimp only [Gc] at h2 ⊢; wr_omega
    dsimp only [Gc] at hsumGc; wr_omega
  have hGc_iso := hOk.hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hOk.hVA hOk.ht_deg)
  have hPold_Gc : MultTorsoOK I.k I.i Gc := (multTorsoOK_iso_iff hGc_iso).mpr hOk.hP_old
  have hGc_big : 6 * chipH I.k < Gc.verts.card := by
    rw [hOk.hcomp.compact_verts, Finset.card_range]; exact hOk.hVbig
  have ⟨hGc_tubr, hGc_mult3, hGc_noChip⟩ : Gc.IsTangleUnbreakable I.k ∧ Gc.multiplicity ≤ 3 ∧
      ∀ p, 1 ≤ p → p < I.i → ∀ D, ¬ Gc.IsChip (chipS p) (chipH p) p D := by
    rcases hPold_Gc with hle | hok
    · wr_omega
    · exact hok
  have hGc_norm : Gc.IsNormal := hGc_iso.isNormal_iff.mp (hOk.hVA.valid.toSBD.torso_isNormal hOk.ht_deg)
  have hGc_tunb_i : Gc.IsTangleUnbreakable I.i := fun A k₁ k₂ 𝒯₁ 𝒯₂ hd =>
    le_trans hOk.hik (hGc_tubr A k₁ k₂ 𝒯₁ 𝒯₂ hd)
  have hGc_rk : Gc.rank ≤ rE := by
    rw [← hGc_iso.rank_eq]
    exact (torso_rank_le_max hOk.hVA hOk.hrk (fun x y hxy hx hy => (hOk.hseps x y hxy hx hy).1) hOk.ht_deg).1
  have hdB_le : I.d * Bi ≤ 3 * I.G.edges.card * Bk := Nat.mul_le_mul hOk.hd_le_3m hB_mono
  obtain ⟨hs_cN, hs_cTE, hs_cA, hs_cV, hs_cE, hs_cI, hs_wN, hs_w2TE, hs_wA, hs_wV, hs_w2s,
    hs_wNum, hs_wTot, hs_wSz, hs_wDs, hs_wNV, hs_wcV, hs_wd⟩ :=
    ps_st0_bounds hOk.hd3 hOk.hnV_le_sum hsz4_w
      hSt0_nN hSt0_teN hSt0_aN hSt0_vN hSt0_eN hSt0_num hSt0_iN hSt0_tot hSt0_nSz0
      hSt0_capN hSt0_capTE hSt0_capA hSt0_capV hSt0_capE hSt0_capI
  have hSmOk : smIn.Ok w :=
    ⟨hOk.hi1, hsm_eiL, hTriv0, hOk.hcomp.compact_verts, hGc_tunb_i, hGc_mult3, hGc_rk, hGc_noChip,
     hs_cN, hs_cTE, hs_cA, hs_cV, hs_cE, hs_cI,
     by dsimp only [smIn]; rw [hiB0]; dsimp only [iLen]; wr_omega,
     by dsimp only [smIn]; rw [hxB0]; have := hOk.hik; wr_omega,
     by dsimp only [smIn]; rw [hvO0, hiB0]; exact hrEiLen_sl,
     by dsimp only [smIn]; rw [hbdO0, hiB0]; exact hrEiLen_sl,
     by dsimp only [smIn]; rw [hvO0, hSt0_tot]; wr_omega,
     by dsimp only [smIn]; rw [hbdO0, hSt0_tot]; wr_omega,
     by dsimp only [smIn]; rw [hcb0]; exact hqLen_le,
     hmb0,
     hqb0,
     by dsimp only [smIn]; rw [hout0]; exact (Nat.mul_le_mul hB_mono (Nat.add_le_add_right hT_mono 1)).trans hBT_sl,
     by dsimp only [smIn]; rw [hkeys0]; exact (Nat.mul_le_mul hdB_le hOk.hik).trans h3mBk_sl,
     by dsimp only [smIn]; rw [hpv0]; exact hdB_le.trans (by wr_omega),
     by dsimp only [smIn]; rw [hpoff0]; exact (Nat.add_le_add_right hdB_le 1).trans h3mB1_sl,
     by dsimp only [smIn]; rw [hpe0]; exact (Nat.mul_le_mul hdB_le hT_mono).trans h3mBT_sl,
     by dsimp only [smIn]; rw [hord0]; exact hdB_le.trans (by wr_omega),
     by dsimp only [smIn]; rw [htmp0]; exact hdB_le.trans (by wr_omega),
     by dsimp only [smIn]; rw [hcnt0, hSt0_capV],
     by dsimp only [smIn]; rw [hvl0]; exact (Nat.add_le_add hcs_mono (Nat.mul_le_mul_left _ hT_mono)).trans hcsT_sl,
     by dsimp only [smIn]; rw [hacc0]; exact hd_le_sl,
     by dsimp only [smIn]; rw [hoff0]; wr_omega,
     by dsimp only [smIn]; rw [hed0]; exact hd_le_sl,
     by dsimp only [smIn]; rw [hno0]; exact hd_le_sl,
     by dsimp only [smIn]; rw [hgbd0, hSt0_tot]; wr_omega,
     by dsimp only [smIn]; rw [htc0, hSt0_tot]
        have : 2 * (3 * (rE + 1) * I.G.edges.card) = 6 * (rE + 1) * I.G.edges.card := by ring
        wr_omega,
     by dsimp only [smIn]; rw [hmo0]; exact hd_le_sl,
     hSt0_Ad,
     hs_wN, hs_w2TE, hs_wA, hs_wV, hs_w2s, hs_wNum, hs_wTot,
     fun lv hlv => by dsimp only [smIn] at hlv ⊢; have := hSt0_deg lv (hSt0_capV ▸ hlv); wr_omega,
     hs_wSz, hs_wDs,
     by rw [hiB0]; exact hwI,
     by dsimp [smIn]; have := hOk.hik; wr_omega,
     by dsimp [smIn]; have := hOk.hVbig; have := hOk.hnV_le_sum; wr_omega,
     by dsimp [smIn]; have : Ti + 2 ≤ iLen + 2 := by dsimp [iLen]; wr_omega
        wr_omega,
     lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add hcs_mono (Nat.mul_le_mul_left rE hT_mono)) 1)
       (lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt hwrT)),
     by rw [hout0]; exact hwO,
     hs_wNV, hs_wcV, hs_wd,
     lt_of_le_of_lt (Nat.add_le_add_right hdB_le 1) (lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt hwM)),
     lt_of_le_of_lt (Nat.mul_le_mul hdB_le hOk.hik) (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num)) (le_of_lt hwMk)),
     lt_of_le_of_lt (Nat.mul_le_mul hdB_le hT_mono) (lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num)) (le_of_lt hwP)),
     by exact lt_of_lt_of_le (by norm_num) (le_of_lt hw28)⟩
  -- Address bounds via `slot_addr_lt` / `slot32_off_lt` (O(1) proof nodes!)
  have hw_iP : I.sc + 10 * I.slot + iB0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hiB0]; exact hiLen_sl)
  have hw_xP : I.sc + 11 * I.slot + xB0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hxB0])
  have hw_vO : I.sc + 12 * I.slot + vO0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hvO0])
  have hw_bdO : I.sc + 13 * I.slot + bdO0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hbdO0])
  have hw_hdr : I.sc + 32 * I.slot + 2 < 2 ^ w := slot_addr_lt hslot_le (by decide) (by wr_omega)
  have hw_cntLc : I.sc + 2 * I.slot + (chipH I.i + 1 + 1) < 2 ^ w :=
    slot_addr_lt hslot_le (by decide) (by
      have hch_Tk : chipH I.k + 1 ≤ Tk := by
        dsimp [Tk]; unfold tubrEnumT
        have hr1 : 1 ≤ rE := by dsimp [rE]; have := hOk.hk; wr_omega
        calc chipH I.k + 1 = (chipH I.k + 1) ^ 1 := (pow_one _).symm
          _ ≤ (chipH I.k + 1) ^ rE := Nat.pow_le_pow_right (by wr_omega) hr1
          _ ≤ 3 * (chipH I.k + 1) ^ rE := by wr_omega
      dsimp [iLen] at hiLen_sl; wr_omega)
  have hw_qLc : I.sc + 15 * I.slot + (Ti + 1) < 2 ^ w := slot_addr_lt hslot_le (by decide) hqLen_le
  have hw_out : I.sc + 16 * I.slot + out0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hout0])
  have hw_keys : I.sc + 17 * I.slot + keys0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hkeys0])
  have hw_pv : I.sc + 18 * I.slot + pv0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hpv0])
  have hw_poff : I.sc + 19 * I.slot + poff0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hpoff0])
  have hw_pe : I.sc + 20 * I.slot + pe0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hpe0])
  have hw_mPos : I.sc + 32 * I.slot + 7 + 2 < 2 ^ w := slot32_off_lt hslot_le h17_sl (by decide)
  have hw_ord : I.sc + 21 * I.slot + ord0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hord0])
  have hw_tmp : I.sc + 22 * I.slot + tmp0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [htmp0])
  have hw_cnt : I.sc + 23 * I.slot + (St0.hg.capV + 1) < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hSt0_capV]; exact hcntLen_le)
  have hw_used : I.sc + 3 * I.slot + I.d < 2 ^ w := slot_addr_lt hslot_le (by decide) hd_le_sl
  have hw_vl : I.sc + 24 * I.slot + vl0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hvl0])
  have hw_acc : I.sc + 25 * I.slot + acc0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hacc0])
  have hw_off : I.sc + 26 * I.slot + off0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hoff0])
  have hw_ed : I.sc + 27 * I.slot + ed0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hed0])
  have hw_np : I.sc + 32 * I.slot + 9 + 2 < 2 ^ w := slot32_off_lt hslot_le h17_sl (by decide)
  have hw_no : I.sc + 28 * I.slot + no0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hno0])
  have hw_gbd : I.sc + 29 * I.slot + gbd0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hgbd0])
  have hw_tc : I.sc + 30 * I.slot + tc0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [htc0])
  have hw_mo : I.sc + 31 * I.slot + mo0.length < 2 ^ w := slot_addr_lt hslot_le (by decide) (by rw [hmo0])
  have hw_oh : I.sc + 32 * I.slot + 11 + 2 < 2 ^ w := slot32_off_lt hslot_le h17_sl (by decide)
  have hw_o2 : I.sc + 32 * I.slot + 13 + 2 < 2 ^ w := slot32_off_lt hslot_le h17_sl (by decide)
  have hw_om2 : I.sc + 32 * I.slot + 15 + 2 < 2 ^ w := slot32_off_lt hslot_le h17_sl (by decide)
  sep_apply (congrArg (fun ce =>
    tubrSmallLcAssn (I.sc + 10 * I.slot) (I.sc + 11 * I.slot) (I.sc + 32 * I.slot) (I.sc + 14 * I.slot)
      (I.sc + 2 * I.slot) (I.sc + 32 * I.slot + 2) (I.sc + 15 * I.slot) (I.sc + 1 * I.slot)
      (I.sc + 16 * I.slot) (I.sc + 32 * I.slot + 6) (I.sc + 32 * I.slot + 7)
      ce (chipH I.i) iB0 xB0 cb0 mb0 qb0 out0 a0 a1 z m0 m1) hSt0_capE.symm)
  have hsm_capV : cV = smIn.St0.hg.capV := hSt0_capV.symm
  have h48w : 48 < 2 ^ w := by
    have : 48 * I.slot < 2 ^ w := by wr_omega
    have : 1 ≤ I.slot := by wr_omega
    have : 48 ≤ 48 * I.slot := Nat.le_mul_of_pos_right 48 this
    wr_omega
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 1) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 2) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 3) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 10) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 11) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 12) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 13) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 14) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 15) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 16) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 17) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 18) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 19) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 20) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 21) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 22) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 23) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 24) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 25) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 26) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 27) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 28) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 29) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 30) (by decide)
  have ⟨_, _, _⟩ := slot_eval_ok hslot_le h48w (j := 31) (by decide)
  have ⟨_, _⟩ := slot32_add_ok hslot_le h17_sl h48w (off := 2) (by decide)
  have ⟨_, _⟩ := slot32_add_ok hslot_le h17_sl h48w (off := 6) (by decide)
  have ⟨_, _⟩ := slot32_add_ok hslot_le h17_sl h48w (off := 7) (by decide)
  have ⟨_, _⟩ := slot32_add_ok hslot_le h17_sl h48w (off := 9) (by decide)
  have ⟨_, _⟩ := slot32_add_ok hslot_le h17_sl h48w (off := 11) (by decide)
  have ⟨_, _⟩ := slot32_add_ok hslot_le h17_sl h48w (off := 13) (by decide)
  have ⟨_, _⟩ := slot32_add_ok hslot_le h17_sl h48w (off := 15) (by decide)
  clear hPop_VA hPop_cap hPop_act hPop_int hPop_vm0 hPop_vmL hPop_comp hPop_nd hPop_set
    hPop_d3 hPop_eiL hPop_cN hPop_cTE hPop_cA hPop_cV hPop_cVG hPop_cE hPop_cI hPop_lvL
    hPop_Ad hl2aP_w heiP_w hlvP_w hPop_szW hPop_2dW hPop_nVW hPop_sumW hd_card hsum_d hH_norm
    hstAd0 hTriv0 hSt0_capN hSt0_capTE hSt0_capA hSt0_capI hSt0_eN hSt0_num hSt0_iN
    hSt0_deg hlv1_len hSt0_Ad hsm_eiL hSt0_nSz0 hGc_iso hPold_Gc hGc_big hGc_mult3
    hGc_noChip hGc_tunb_i hGc_rk hdB_le hs_cN hs_cTE hs_cA hs_cV hs_cE hs_cI
    hs_wN hs_w2TE hs_wA hs_wV hs_w2s hs_wNum hs_wTot hs_wSz hs_wDs hs_wNV hs_wcV hs_wd
    hrEiLen_sl hk_sl hBT_sl h3mBk_sl h3mB1_sl h3mBT_sl h9m1_sl hcsT_sl h6m_sl
    hwI hwO hwrT hwM hwMk hwP hcN_w hcA_w hcV_w hcE_w hcI_w h1W hsz4_w hsz_eq
    hcs_mono hT_mono hB_mono hsp_rem htank_eq hsp_w hw28 hd_le_sl
  sep_step from smIn
  dsimp only [smIn]
  wr_set St1 := St'
  have hSmP : TubrSmallPost smIn St1 := by assumption
  have hSt1_Ad : stL.AddrsOk St1 w := by assumption
  -- Pack all slots back into `tubrWorkAssn`!
  sep_apply (congrArg (fun ce =>
    tubrSmallLcAssn (I.sc + 10 * I.slot) (I.sc + 11 * I.slot) (I.sc + 32 * I.slot) (I.sc + 14 * I.slot)
      (I.sc + 2 * I.slot) (I.sc + 32 * I.slot + 2) (I.sc + 15 * I.slot) (I.sc + 1 * I.slot)
      (I.sc + 16 * I.slot) (I.sc + 32 * I.slot + 6) (I.sc + 32 * I.slot + 7)
      ce (chipH I.i) iBuf' xBuf' cb' mb' qb' out' a0' a1' z' m0' m1') hSt0_capE)
  sep_apply (small_slots23_merge h4d_le hhi_le hOk.hd_le_3m hiLen_sl hqLen_le hcntLen_le h17_sl
    ((by assumption : iBuf'.length = iB0.length).trans hiB0)
    ((by assumption : xBuf'.length = xB0.length).trans hxB0)
    ((by assumption : vOut'.length = vO0.length).trans hvO0)
    ((by assumption : bdOut'.length = bdO0.length).trans hbdO0)
    ((by assumption : cb'.length = cb0.length).trans hcb0)
    ((by assumption : mb'.length = mb0.length).trans hmb0)
    ((by assumption : qb'.length = qb0.length).trans hqb0)
    ((by assumption : out'.length = out0.length).trans hout0)
    ((by assumption : keys'.length = keys0.length).trans hkeys0)
    ((by assumption : pVerts'.length = pv0.length).trans hpv0)
    ((by assumption : pOff'.length = poff0.length).trans hpoff0)
    ((by assumption : pEdges'.length = pe0.length).trans hpe0)
    ((by assumption : ord'.length = ord0.length).trans hord0)
    ((by assumption : tmp'.length = tmp0.length).trans htmp0)
    ((by assumption : cnt'.length = cnt0.length).trans hcnt0)
    ((by assumption : vList'.length = vl0.length).trans hvl0)
    ((by assumption : accBuf'.length = acc0.length).trans hacc0)
    ((by assumption : off'.length = off0.length).trans hoff0)
    ((by assumption : edges'.length = ed0.length).trans hed0)
    ((by assumption : nodeOut'.length = no0.length).trans hno0)
    ((by assumption : gBdOut'.length = gbd0.length).trans hgbd0)
    ((by assumption : touched'.length = tc0.length).trans htc0)
    ((by assumption : mapOut'.length = mo0.length).trans hmo0))
  sep_apply (small_work_split_lv I.sc I.slot I.G.edges.card I.k).symm
  -- Transfer `TubrSmallPost` into `tubrRefineOneSpec` postcondition!
  have hVA_c : St1.ValidAdh Gc := hSmP.validAdh
  have hseps1 : ∀ x y : St1.ActiveNode, St1.activeTree.Adj x y →
      2 ≤ St1.activeTree.degree x → 2 ≤ St1.activeTree.degree y →
      (hVA_c.valid.toSBD.adh x y).card < I.k ∧ Gc.IsDoublyTriWellLinked (hVA_c.valid.toSBD.edgeSide x y) :=
    fun x y hxy hx hy => ⟨lt_of_lt_of_le (hSmP.seps x y hxy hx hy).1 hOk.hik, (hSmP.seps x y hxy hx hy).2⟩
  have htorsos1 : ∀ z : St1.ActiveNode, 2 ≤ St1.activeTree.degree z →
      SmallTorsoOK I.k I.i (hVA_c.valid.toSBD.torso z) := fun z hz => by
    rcases hSmP.torsos z hz with hle | ⟨_, hnoSm, hnoLt, hnoM⟩
    · exact Or.inl (hle.trans (Nat.mul_le_mul_left 6 hch_mono))
    · have hz_tunb : (hVA_c.valid.toSBD.torso z).IsTangleUnbreakable I.k :=
        SuperbranchDecomp.torso_isTangleUnbreakable_of_dtwl hGc_norm hGc_tubr hVA_c.valid.toSBD
          (fun x y hxy hx hy => (hseps1 x y hxy hx hy).2) hz
      refine Or.inr ⟨hz_tunb, hnoLt, hnoSm, fun A hA e he => ?_⟩
      have hev : (hVA_c.valid.toSBD.torso z).edgeVerts A = (hVA_c.valid.toSBD.torso z).inc e := by
        ext v; simp only [HGraph.mem_edgeVerts]
        exact ⟨fun ⟨e', he', hv⟩ => hA.2.2 e' he' e he ▸ hv, fun hv => ⟨e, he, hv⟩⟩
      rw [← hev]; exact hnoM A hA
  have hSt1_capVG : St1.capVG = I.nV := hSmP.caps.2.2.2.1.trans hSt0_capVG
  have hSt1_nN : St1.nodeNext ≤ 2 * I.d + 1 := by have := hSmP.nodeNext_le; dsimp [smIn] at this; wr_omega
  have hSt1_teN : St1.teNext ≤ 2 * I.d + 1 := by have := hSmP.teNext_le; dsimp [smIn] at this; wr_omega
  have hSt1_aN : St1.adhNext ≤ 1 + 2 * I.sumI + I.d * I.k := by
    have := hSmP.adhNext_le; dsimp [smIn] at this; rw [hSt0_aN, hSt0_tot] at this; wr_omega
  have hSt1_vN : St1.vNext ≤ I.nV + 2 * I.sumI + 2 * (I.d * I.k) := by
    have := hSmP.vNext_le; dsimp [smIn] at this; rw [hSt0_vN, hSt0_tot] at this; wr_omega
  have htank_sub : I.hPtr + sp - I.hPtr = sp := Nat.add_sub_cancel_left _ _
  sep_apply (congrArg (Assn.tank (I.hPtr + sp)) (by rw [htank_sub] : I.tankRem - sp = I.tankRem - (I.hPtr + sp - I.hPtr)))
  sep_apply (Assn.list_le_block hOk.hei_len)
  have hPostEx : ∃ hVA_c : St1.ValidAdh (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)),
      (∀ x y : St1.ActiveNode, St1.activeTree.Adj x y →
        2 ≤ St1.activeTree.degree x → 2 ≤ St1.activeTree.degree y →
        (hVA_c.valid.toSBD.adh x y).card < I.k ∧
          (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)).IsDoublyTriWellLinked
            (hVA_c.valid.toSBD.edgeSide x y)) ∧
      (∀ z : St1.ActiveNode, 2 ≤ St1.activeTree.degree z → SmallTorsoOK I.k I.i (hVA_c.valid.toSBD.torso z)) :=
    ⟨hVA_c, hseps1, htorsos1⟩
  have hHptr_le : I.hPtr + sp ≤ I.hPtr + 150 * (I.d + I.sumI) + 250 * I.k * I.d := by wr_omega
  sep_run
  unfold tubrRefineSmallCost; dsimp only [cV, rE]; rw [heiRem, hSt0_capV, hSt0_tot]; dsimp only [cV, rE]; wr_omega

/-- **Main Lemma 4.7, Phase B (`tubrPhaseSmall`)**: instantiates `tubrPhaseSweep_meets` with
`tubrRefineSmall`, establishing `TubrAfterSmallInv G k i S'` and `TubrSweepPoolPost` in
deterministic time `tubrPhaseSmallCost |E(G)| i k r`. -/
theorem tubrPhaseSmall_meets {w : ℕ} {p : Program}
    {f runBfsP scanTorsoP resetVMP refineSmallP liftVertsP swapGMarkP replaceNodeP : ℕ}
    (hp : p.procs[f]? = some (tubrPhaseSweep runBfsP scanTorsoP resetVMP refineSmallP
      liftVertsP swapGMarkP replaceNodeP))
    (hBfs : Meets w p runBfsP ((tubrRunBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 140))
    (hScan : Meets w p scanTorsoP ((tubrScanTorsoSpec w).withCost fun I _ =>
      70 * (I.S.nodeHalfEdges I.t).length + 90 * torsoRemInc I.S I.t 0 + 160))
    (hRst : Meets w p resetVMP ((tubrResetVMarkSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 60))
    (hRef : Meets w p refineSmallP ((tubrRefineOneSpec w MultTorsoOK SmallTorsoOK
      tubrWorkAssn (TubrSmallExtra w) chipS chipH).withCost fun I _ =>
        tubrRefineSmallCost I.i I.k I.r I.d I.sumI I.nV))
    (hLift : Meets w p liftVertsP ((tubrLiftVertsSafeSpec w).withCost fun I _ =>
      60 * I.St.vNext + 60 * I.St.adhNext + 160))
    (hSwap : Meets w p swapGMarkP ((tubrSwapGMarkSpec w).withCost fun _ _ => 30))
    (hRep : Meets w p replaceNodeP ((sbdReplaceNodeSpec w).withCost fun I _ =>
      replaceNodeWork I.S I.St)) :
    Meets w p f ((tubrPhaseSweepSpec w MultTorsoOK SmallTorsoOK
      tubrWorkAssn (TubrSmallExtra w) chipS chipH).withCost fun I _ =>
        tubrPhaseSmallCost I.G.edges.card I.i I.k I.r) := by
  unfold tubrPhaseSmallCost
  exact tubrPhaseSweep_meets
    (P_old := MultTorsoOK) (P_new := SmallTorsoOK)
    (workAssn := tubrWorkAssn) (extraPre := TubrSmallExtra w)
    (sIVal := chipS) (hIVal := chipH)
    (unitCost := tubrPhaseSmallUnit)
    (refineCost := tubrRefineSmallCost)
    (fun _ _ {_ _ _ _} _ _ _ _ {_ _ _ _} φ => multTorsoOK_iso_iff φ)
    (fun _ _ {_ _ _ _} _ _ _ _ {_ _ _ _} φ h => smallTorsoOK_iso φ h)
    (fun _ _ {_ _} _ _ _ hH => Or.inl hH)
    (fun i k r => by unfold tubrPhaseSmallUnit; dsimp only; wr_omega)
    (fun _ _ _ hd3 hnV hsz hVN hAN hRepW => phaseSmall_step_cost_arith hd3 hnV hsz hVN hAN hRepW)
    hp hBfs hScan hRst hRef hLift hSwap hRep

end MinorDecomp
