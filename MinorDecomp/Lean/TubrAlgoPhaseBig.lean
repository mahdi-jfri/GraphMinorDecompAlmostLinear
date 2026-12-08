module

public import MinorDecomp.Lean.TubrAlgoPhaseSweep
public import MinorDecomp.Lean.TubrAlgoPhaseSmall
public import MinorDecomp.Lean.TubrAlgoBig
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.7 — Phase C (`tubrRefineBig` and `tubrPhaseBig`)

Instantiates the unified sweep `tubrPhaseSweep` (`MinorDecomp.Lean.TubrAlgoPhaseSweep`) for
Phase C of each iteration `i ∈ {1, …, k}` of **Korhonen, Main Lemma 4.7**
(`the:highlevel:tunbrtounbr`):

- `tubrRefineBig`: loop-free single-torso refiner allocating a fresh local trivial star via
  `sbdInit` + `tubrPopulateTriv` plus a fresh shadow hypergraph via `hgInit`, and removing all
  `(chipH i, i)`-bigchips via `tubrBig` (Korhonen, Lemma 13.11), using slots `1..2` and `9..26`
  of `tubrWorkAssn`.
- `tubrPhaseBig_meets`: instantiation of `tubrPhaseSweep_meets` with `tubrRefineBig`,
  establishing `TubrStageInv G k i S'` and `TubrSweepPoolPost` in deterministic time
  `tubrPhaseBigCost |E(G)| i k r = k^{O(k(k + r))} · (|E(G)| + 1)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

@[irreducible] private def rbFrame (A : Assn) : Assn := A

/-! ## Single-torso refiner `tubrRefineBig` -/

/-- Single-torso Phase C refiner: allocates a local trivial star and shadow hypergraph in the
tank and runs `tubrBig` (Lemma 13.11) with parameter `i`, using slots `1..2` and `9..26` of
`[sc, sc + 48 * slot)`. -/
wram_def tubrRefineBig (sbdInitP hgInitP popTrivP bigP : ℕ)
    (sbdDescP, t, d, sumI, nV, k, i, sI, hI, rEff, hPtr, l2aP, edgeIdsP, sc, slot) {
  di := d * i
  cN := 2 * d + 1
  cTE := 2 * d + 1
  cA := 1 + 2 * sumI + di
  cV := nV + 2 * sumI + 2 * di
  cE := 5 * d
  cI := 1 + 4 * sumI + 3 * di
  stDescP := hPtr
  hPtr := sbdInitP(cN, cTE, cA, cV, cE, cI, nV, stDescP)
  h0DescP := hPtr
  h0CapE := 2 * d
  h0CapI := 1 + sumI + di
  hPtr := hgInitP(nV, h0CapE, h0CapI, h0DescP)
  lvBufP := sc + 9 * slot
  u := popTrivP(sbdDescP, stDescP, l2aP, edgeIdsP, lvBufP, d, nV)
  p0 := sc + 26 * slot
  u := bigP(stDescP, h0DescP, d, nV, hI, i, rEff,
    sc + 10 * slot, sc + 11 * slot, sc + 12 * slot, sc + 13 * slot, p0,
    sc + 14 * slot, sc + 2 * slot, p0 + 2, sc + 15 * slot, sc + 1 * slot,
    sc + 16 * slot, p0 + 6, sc + 17 * slot, p0 + 7,
    sc + 18 * slot, sc + 19 * slot, sc + 20 * slot,
    sc + 21 * slot, sc + 22 * slot, sc + 23 * slot, sc + 24 * slot, sc + 25 * slot,
    p0 + 10, p0 + 12, p0 + 14)
  return hPtr
}

/-! ## Cost definitions, torso predicates, and extra preconditions -/

/-- Per-unit torso-size cost coefficient for Phase C (`tubrPhaseBig`): `k^{O(k(k + r))}`. -/
def tubrPhaseBigUnit (i k r : ℕ) : ℕ :=
  3 * tubrBigStepCost i (max r k) + 2500 * k + 1800 * (max r k + 1) + 25000

/-- Explicit deterministic time bound for Phase C:
`k^{O(k(k + r))} · (|E(G)| + 1)`. -/
def tubrPhaseBigCost (mE i k r : ℕ) : ℕ :=
  tubrPhaseBigUnit i k r * (3 * (max r k + 1) * mE) + 1200 * mE + 500

/-- Per-torso work bound of `tubrRefineBig`. -/
def tubrRefineBigCost (i r k d sumI nV : ℕ) : ℕ :=
  500 + 180 + (620 * d + 360 * sumI + 45 * nV + 650) +
    tubrBigCost d i (max r k) sumI + 260

/-- Extra preconditions required by Phase C (`tubrRefineBig` / `tubrPhaseBig`). -/
def TubrBigExtra (w : ℕ) (G : HGraph ℕ ℕ) (k _i r _sc slot : ℕ) : Prop :=
  let rE := max r k
  let T := tubrEnumT (chipH k) rE
  let B := tubrEnumEdgeBound (chipH k) k
  let iLen := 2 * T + 1
  16 ≤ slot ∧
  iLen ≤ slot ∧
  rE * iLen ≤ slot ∧
  k ≤ slot ∧
  B * (T + 1) ≤ slot ∧
  max 2 T ≤ slot ∧
  6 * (rE + 1) * G.edges.card + 6 * G.edges.card * k ≤ slot ∧
  18 * (rE + 1) * G.edges.card + 18 * G.edges.card * k + 20 < 2 ^ w ∧
  iLen + 2 < 2 ^ w ∧
  slot + 2 < 2 ^ w ∧
  rE * T + 2 < 2 ^ w ∧
  max 2 T + 6 * (rE + 1) * G.edges.card + 6 * G.edges.card * k + 10 < 2 ^ w

/-- Torso property established by Phase C (`TubrStageInv G k i`). -/
def BigTorsoOK (k i : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (H : HGraph V E) : Prop :=
  H.verts.card ≤ 6 * chipH k ∨
    (H.IsTangleUnbreakable k ∧
      ∀ p, 1 ≤ p → p ≤ i → ∀ D, ¬ H.IsChip (chipS p) (chipH p) p D)

lemma smallTorsoOK_iso_iff {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) : SmallTorsoOK k i H₁ ↔ SmallTorsoOK k i H₂ := by
  constructor
  · exact smallTorsoOK_iso φ
  · rintro (hle | ⟨htunb, hnoLt, hnoSm, hnoM⟩)
    · exact Or.inl (by rw [← φ.card_verts_eq]; exact hle)
    · refine Or.inr ⟨φ.isTangleUnbreakable_iff.mp htunb,
        fun p hp1 hpi => φ.no_chip_iff.mp (hnoLt p hp1 hpi),
        φ.no_smallChip_iff.mp hnoSm, fun A hA e he => ?_⟩
      have hAim := (φ.isMultViolator_iff hA.1).mpr hA
      rw [← φ.card_inc_eq (hA.1 he)]
      exact hnoM _ hAim _ (Finset.mem_image_of_mem _ he)

lemma bigTorsoOK_iso {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) (h : BigTorsoOK k i H₁) : BigTorsoOK k i H₂ := by
  rcases h with hle | ⟨ht, hno⟩
  · exact Or.inl (by rw [φ.card_verts_eq]; exact hle)
  · exact Or.inr ⟨φ.isTangleUnbreakable_iff.mpr ht, fun p hp1 hpi => φ.no_chip_iff.mpr (hno p hp1 hpi)⟩

/-! ## Block splitting/merging helpers for slots `1..2` and `9..26` -/

private lemma big_work_split_lv (sc slot mE k : ℕ) :
    tubrWorkAssn sc slot mE k =
      Assn.block (sc + 9 * slot) slot *
      Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) *
      Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) *
      Assn.block (sc + 10 * slot) (17 * slot) *
      rbFrame (Assn.list (sc + 3 * slot) (List.replicate (3 * mE) 0) *
        Assn.block (sc + 27 * slot) (21 * slot)) := by
  unfold tubrWorkAssn rbFrame
  have h1 := tubr_blk_split_slots sc slot 9 1 38
  have h2 := tubr_blk_split_slots sc slot 10 17 21
  simp only [Nat.one_mul] at h1
  rw [show (39 : ℕ) * slot = (1 + 38) * slot from rfl, h1,
      show (38 : ℕ) * slot = (17 + 21) * slot from rfl, h2]
  ac_rfl

private lemma big_slots17_split {sc slot iLen qLen : ℕ}
    (hiL : iLen ≤ slot) (hqL : qLen ≤ slot) (h16 : 16 ≤ slot) :
    Assn.block (sc + 10 * slot) (17 * slot) =
      Assn.block (sc + 10 * slot) iLen * Assn.block (sc + 11 * slot) slot *
      Assn.block (sc + 12 * slot) slot * Assn.block (sc + 13 * slot) slot *
      Assn.block (sc + 14 * slot) slot * Assn.block (sc + 15 * slot) qLen *
      Assn.block (sc + 16 * slot) slot * Assn.block (sc + 17 * slot) slot *
      Assn.block (sc + 18 * slot) slot * Assn.block (sc + 19 * slot) slot *
      Assn.block (sc + 20 * slot) slot * Assn.block (sc + 21 * slot) slot *
      Assn.block (sc + 22 * slot) slot * Assn.block (sc + 23 * slot) slot *
      Assn.block (sc + 24 * slot) slot * Assn.block (sc + 25 * slot) slot *
      Assn.block (sc + 26 * slot) 2 * Assn.block (sc + 26 * slot + 2) 4 *
      Assn.block (sc + 26 * slot + 6) 1 * Assn.block (sc + 26 * slot + 7) 3 *
      Assn.block (sc + 26 * slot + 10) 2 * Assn.block (sc + 26 * slot + 12) 2 *
      Assn.block (sc + 26 * slot + 14) 2 *
      (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
       Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
       Assn.block (sc + 26 * slot + 16) (slot - 16)) := by
  have hs : ∀ j n : ℕ, Assn.block (sc + j * slot) ((n + 1) * slot) =
      Assn.block (sc + j * slot) slot * Assn.block (sc + (j + 1) * slot) (n * slot) := fun j n => by
    have := tubr_blk_split_slots sc slot j 1 n
    simpa [Nat.one_mul, Nat.add_comm] using this
  have h16s : Assn.block (sc + 26 * slot) 16 =
      Assn.block (sc + 26 * slot) 2 * Assn.block (sc + 26 * slot + 2) 4 *
      Assn.block (sc + 26 * slot + 6) 1 * Assn.block (sc + 26 * slot + 7) 3 *
      Assn.block (sc + 26 * slot + 10) 2 * Assn.block (sc + 26 * slot + 12) 2 *
      Assn.block (sc + 26 * slot + 14) 2 := by
    rw [show (16 : ℕ) = 2 + (4 + (1 + (3 + (2 + (2 + 2))))) from rfl]
    simp only [Assn.block_add]
    simp only [Nat.add_assoc, Nat.reduceAdd]; ac_rfl
  rw [show (17 : ℕ) * slot = (16 + 1) * slot from rfl, hs 10 16,
      show (16 : ℕ) * slot = (15 + 1) * slot from rfl, hs 11 15,
      show (15 : ℕ) * slot = (14 + 1) * slot from rfl, hs 12 14,
      show (14 : ℕ) * slot = (13 + 1) * slot from rfl, hs 13 13,
      show (13 : ℕ) * slot = (12 + 1) * slot from rfl, hs 14 12,
      show (12 : ℕ) * slot = (11 + 1) * slot from rfl, hs 15 11,
      show (11 : ℕ) * slot = (10 + 1) * slot from rfl, hs 16 10,
      show (10 : ℕ) * slot = (9 + 1) * slot from rfl, hs 17 9,
      show (9 : ℕ) * slot = (8 + 1) * slot from rfl, hs 18 8,
      show (8 : ℕ) * slot = (7 + 1) * slot from rfl, hs 19 7,
      show (7 : ℕ) * slot = (6 + 1) * slot from rfl, hs 20 6,
      show (6 : ℕ) * slot = (5 + 1) * slot from rfl, hs 21 5,
      show (5 : ℕ) * slot = (4 + 1) * slot from rfl, hs 22 4,
      show (4 : ℕ) * slot = (3 + 1) * slot from rfl, hs 23 3,
      show (3 : ℕ) * slot = (2 + 1) * slot from rfl, hs 24 2,
      show (2 : ℕ) * slot = (1 + 1) * slot from rfl, hs 25 1, Nat.one_mul]
  simp only [Nat.reduceAdd]
  have h10 : Assn.block (sc + 10 * slot) slot =
      Assn.block (sc + 10 * slot) iLen * Assn.block (sc + 10 * slot + iLen) (slot - iLen) :=
    tubr_blk_split_prefix hiL
  have h15 : Assn.block (sc + 15 * slot) slot =
      Assn.block (sc + 15 * slot) qLen * Assn.block (sc + 15 * slot + qLen) (slot - qLen) :=
    tubr_blk_split_prefix hqL
  have h26 : Assn.block (sc + 26 * slot) slot =
      Assn.block (sc + 26 * slot) 2 * Assn.block (sc + 26 * slot + 2) 4 *
      Assn.block (sc + 26 * slot + 6) 1 * Assn.block (sc + 26 * slot + 7) 3 *
      Assn.block (sc + 26 * slot + 10) 2 * Assn.block (sc + 26 * slot + 12) 2 *
      Assn.block (sc + 26 * slot + 14) 2 * Assn.block (sc + 26 * slot + 16) (slot - 16) := by
    rw [tubr_blk_split_prefix h16, h16s]
  rw [h10, h15, h26]; ac_rfl

private lemma big_slots17_merge {sc slot mE k i d iLen qLen : ℕ}
    (h2d : 2 * d ≤ 12 * mE) (hhi : chipH i + 2 ≤ chipH k + 2)
    (hiL : iLen ≤ slot) (hqL : qLen ≤ slot) (h16 : 16 ≤ slot)
    {iBuf xBuf vOut bdOut cb mb qb out cBuf h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut : List ℕ}
    {a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ}
    (hiB : iBuf.length = iLen) (hxB : xBuf.length = slot) (hvO : vOut.length = slot)
    (hbO : bdOut.length = slot) (hcb : cb.length = slot) (hmb : mb.length = 4)
    (hqb : qb.length = qLen) (hout : out.length = slot) (hcB : cBuf.length = slot)
    (hh0 : h0ToS.length = slot) (hqA : qArr.length = slot) (hcBS : cBufS.length = slot)
    (hvOS : vOutS.length = slot) (hbOS : bdOutS.length = slot) (hgbd : gBdOut.length = slot)
    (htc : touched.length = slot) (hmo : mapOut.length = slot) :
    tubrBigFindAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 12 * slot) (sc + 13 * slot)
      (sc + 26 * slot) (sc + 14 * slot) (sc + 2 * slot) (sc + 26 * slot + 2)
      (sc + 15 * slot) (sc + 1 * slot) (sc + 16 * slot) (sc + 26 * slot + 6)
      (sc + 17 * slot) (sc + 26 * slot + 7)
      (2 * d) (chipH i) iBuf xBuf vOut bdOut cb mb qb out cBuf a0 a1 z r0 r1 r2 *
    Assn.list (sc + 18 * slot) h0ToS * Assn.list (sc + 19 * slot) qArr *
    Assn.list (sc + 20 * slot) cBufS *
    tubrBigSplitAssn (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 24 * slot)
      (sc + 25 * slot) (sc + 26 * slot + 10) (sc + 26 * slot + 12) (sc + 26 * slot + 14)
      vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1 *
    (Assn.list (sc + 1 * slot + 2 * d) (List.replicate (12 * mE - 2 * d) 0) *
     Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
     (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
      Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
      Assn.block (sc + 26 * slot + 16) (slot - 16))) ≤
    Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) *
    Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) *
    Assn.block (sc + 10 * slot) (17 * slot) := by
  rw [tubr_rep_split h2d, tubr_rep_split hhi, big_slots17_split hiL hqL h16]
  have hblk :
      Assn.list (sc + 10 * slot) iBuf * Assn.list (sc + 11 * slot) xBuf *
      Assn.list (sc + 12 * slot) vOut * Assn.list (sc + 13 * slot) bdOut *
      Assn.list (sc + 14 * slot) cb * Assn.list (sc + 15 * slot) qb *
      Assn.list (sc + 16 * slot) out * Assn.list (sc + 17 * slot) cBuf *
      Assn.list (sc + 18 * slot) h0ToS * Assn.list (sc + 19 * slot) qArr *
      Assn.list (sc + 20 * slot) cBufS * Assn.list (sc + 21 * slot) vOutS *
      Assn.list (sc + 22 * slot) bdOutS * Assn.list (sc + 23 * slot) gBdOut *
      Assn.list (sc + 24 * slot) touched * Assn.list (sc + 25 * slot) mapOut *
      ((sc + 26 * slot ↦ a0) * (sc + 26 * slot + 1 ↦ a1)) *
      Assn.list (sc + 26 * slot + 2) mb *
      (sc + 26 * slot + 6 ↦ z) *
      ((sc + 26 * slot + 7 ↦ r0) * (sc + 26 * slot + 7 + 1 ↦ r1) * (sc + 26 * slot + 7 + 2 ↦ r2)) *
      ((sc + 26 * slot + 10 ↦ b0) * (sc + 26 * slot + 10 + 1 ↦ b1)) *
      ((sc + 26 * slot + 12 ↦ c0) * (sc + 26 * slot + 12 + 1 ↦ c1)) *
      ((sc + 26 * slot + 14 ↦ d0) * (sc + 26 * slot + 14 + 1 ↦ d1)) ≤
      Assn.block (sc + 10 * slot) iLen * Assn.block (sc + 11 * slot) slot *
      Assn.block (sc + 12 * slot) slot * Assn.block (sc + 13 * slot) slot *
      Assn.block (sc + 14 * slot) slot * Assn.block (sc + 15 * slot) qLen *
      Assn.block (sc + 16 * slot) slot * Assn.block (sc + 17 * slot) slot *
      Assn.block (sc + 18 * slot) slot * Assn.block (sc + 19 * slot) slot *
      Assn.block (sc + 20 * slot) slot * Assn.block (sc + 21 * slot) slot *
      Assn.block (sc + 22 * slot) slot * Assn.block (sc + 23 * slot) slot *
      Assn.block (sc + 24 * slot) slot * Assn.block (sc + 25 * slot) slot *
      Assn.block (sc + 26 * slot) 2 * Assn.block (sc + 26 * slot + 2) 4 *
      Assn.block (sc + 26 * slot + 6) 1 * Assn.block (sc + 26 * slot + 7) 3 *
      Assn.block (sc + 26 * slot + 10) 2 * Assn.block (sc + 26 * slot + 12) 2 *
      Assn.block (sc + 26 * slot + 14) 2 := by
    refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.list_le_block hiB) (Assn.list_le_block hxB)) (Assn.list_le_block hvO))
        (Assn.list_le_block hbO)) (Assn.list_le_block hcb)) (Assn.list_le_block hqb))
        (Assn.list_le_block hout)) (Assn.list_le_block hcB)) (Assn.list_le_block hh0))
        (Assn.list_le_block hqA)) (Assn.list_le_block hcBS)) (Assn.list_le_block hvOS))
        (Assn.list_le_block hbOS)) (Assn.list_le_block hgbd)) (Assn.list_le_block htc))
        (Assn.list_le_block hmo)) tubr_pts2_le_block) (Assn.list_le_block hmb))
        tubr_pts1_le_block) tubr_pts3_le_block) tubr_pts2_le_block) tubr_pts2_le_block)
        tubr_pts2_le_block
  have hLHS :
      tubrBigFindAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 12 * slot) (sc + 13 * slot)
        (sc + 26 * slot) (sc + 14 * slot) (sc + 2 * slot) (sc + 26 * slot + 2)
        (sc + 15 * slot) (sc + 1 * slot) (sc + 16 * slot) (sc + 26 * slot + 6)
        (sc + 17 * slot) (sc + 26 * slot + 7)
        (2 * d) (chipH i) iBuf xBuf vOut bdOut cb mb qb out cBuf a0 a1 z r0 r1 r2 *
      Assn.list (sc + 18 * slot) h0ToS * Assn.list (sc + 19 * slot) qArr *
      Assn.list (sc + 20 * slot) cBufS *
      tubrBigSplitAssn (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 24 * slot)
        (sc + 25 * slot) (sc + 26 * slot + 10) (sc + 26 * slot + 12) (sc + 26 * slot + 14)
        vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1 *
      (Assn.list (sc + 1 * slot + 2 * d) (List.replicate (12 * mE - 2 * d) 0) *
       Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
       (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
        Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
        Assn.block (sc + 26 * slot + 16) (slot - 16))) =
      (Assn.list (sc + 10 * slot) iBuf * Assn.list (sc + 11 * slot) xBuf *
       Assn.list (sc + 12 * slot) vOut * Assn.list (sc + 13 * slot) bdOut *
       Assn.list (sc + 14 * slot) cb * Assn.list (sc + 15 * slot) qb *
       Assn.list (sc + 16 * slot) out * Assn.list (sc + 17 * slot) cBuf *
       Assn.list (sc + 18 * slot) h0ToS * Assn.list (sc + 19 * slot) qArr *
       Assn.list (sc + 20 * slot) cBufS * Assn.list (sc + 21 * slot) vOutS *
       Assn.list (sc + 22 * slot) bdOutS * Assn.list (sc + 23 * slot) gBdOut *
       Assn.list (sc + 24 * slot) touched * Assn.list (sc + 25 * slot) mapOut *
       ((sc + 26 * slot ↦ a0) * (sc + 26 * slot + 1 ↦ a1)) *
       Assn.list (sc + 26 * slot + 2) mb *
       (sc + 26 * slot + 6 ↦ z) *
       ((sc + 26 * slot + 7 ↦ r0) * (sc + 26 * slot + 7 + 1 ↦ r1) * (sc + 26 * slot + 7 + 2 ↦ r2)) *
       ((sc + 26 * slot + 10 ↦ b0) * (sc + 26 * slot + 10 + 1 ↦ b1)) *
       ((sc + 26 * slot + 12 ↦ c0) * (sc + 26 * slot + 12 + 1 ↦ c1)) *
       ((sc + 26 * slot + 14 ↦ d0) * (sc + 26 * slot + 14 + 1 ↦ d1))) *
      (Assn.list (sc + 1 * slot) (List.replicate (2 * d) 0) *
       Assn.list (sc + 1 * slot + 2 * d) (List.replicate (12 * mE - 2 * d) 0) *
       Assn.list (sc + 2 * slot) (List.replicate (chipH i + 2) 0) *
       Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
       (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
        Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
        Assn.block (sc + 26 * slot + 16) (slot - 16))) := by
    unfold tubrBigFindAssn tubrBigSplitAssn; ac_rfl
  rw [hLHS]
  exact (Assn.mul_le_mul_of_le hblk le_rfl).trans (le_of_eq (by ac_rfl))

private lemma se_open_big_slots {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {sc slot mE k i d iLen qLen : ℕ} {Hs : List Assn}
    (hk0 : Hs[0]? = some (Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0)))
    (hk1 : Hs[1]? = some (Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0)))
    (hk2 : Hs[2]? = some (Assn.block (sc + 10 * slot) (17 * slot)))
    (h2d : 2 * d ≤ 12 * mE) (hhi : chipH i + 2 ≤ chipH k + 2)
    (hiL : iLen ≤ slot) (hqL : qLen ≤ slot) (h16 : 16 ≤ slot)
    {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ iBuf xBuf vOut bdOut cb mb qb out cBuf h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut : List ℕ,
      ∀ a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1 : ℕ,
      iBuf.length = iLen → xBuf.length = slot → vOut.length = slot → bdOut.length = slot →
      cb.length = slot → mb.length = 4 → qb.length = qLen → out.length = slot →
      cBuf.length = slot → h0ToS.length = slot → qArr.length = slot → cBufS.length = slot →
      vOutS.length = slot → bdOutS.length = slot → gBdOut.length = slot →
      touched.length = slot → mapOut.length = slot →
      SE w p names l c
        (tubrBigFindAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 12 * slot) (sc + 13 * slot)
           (sc + 26 * slot) (sc + 14 * slot) (sc + 2 * slot) (sc + 26 * slot + 2)
           (sc + 15 * slot) (sc + 1 * slot) (sc + 16 * slot) (sc + 26 * slot + 6)
           (sc + 17 * slot) (sc + 26 * slot + 7)
           (2 * d) (chipH i) iBuf xBuf vOut bdOut cb mb qb out cBuf a0 a1 z r0 r1 r2 ::
         Assn.list (sc + 18 * slot) h0ToS :: Assn.list (sc + 19 * slot) qArr ::
         Assn.list (sc + 20 * slot) cBufS ::
         tubrBigSplitAssn (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 24 * slot)
           (sc + 25 * slot) (sc + 26 * slot + 10) (sc + 26 * slot + 12) (sc + 26 * slot + 14)
           vOutS bdOutS gBdOut touched mapOut b0 b1 c0 c1 d0 d1 ::
         (Assn.list (sc + 1 * slot + 2 * d) (List.replicate (12 * mE - 2 * d) 0) *
          Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
          (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
           Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
           Assn.block (sc + 26 * slot + 16) (slot - 16))) ::
         Hs.drop 3) s Q) :
    SE w p names l c Hs s Q := by
  rcases Hs with _ | ⟨A0, _ | ⟨A1, _ | ⟨A2, rest⟩⟩⟩
  all_goals simp at hk0 hk1 hk2
  subst hk0 hk1 hk2
  have hsplit : SE w p names l c
      (Assn.block (sc + 10 * slot) iLen :: Assn.block (sc + 11 * slot) slot ::
       Assn.block (sc + 12 * slot) slot :: Assn.block (sc + 13 * slot) slot ::
       Assn.block (sc + 14 * slot) slot :: Assn.block (sc + 15 * slot) qLen ::
       Assn.block (sc + 16 * slot) slot :: Assn.block (sc + 17 * slot) slot ::
       Assn.block (sc + 18 * slot) slot :: Assn.block (sc + 19 * slot) slot ::
       Assn.block (sc + 20 * slot) slot :: Assn.block (sc + 21 * slot) slot ::
       Assn.block (sc + 22 * slot) slot :: Assn.block (sc + 23 * slot) slot ::
       Assn.block (sc + 24 * slot) slot :: Assn.block (sc + 25 * slot) slot ::
       Assn.block (sc + 26 * slot) 2 :: Assn.block (sc + 26 * slot + 2) 4 ::
       Assn.block (sc + 26 * slot + 6) 1 :: Assn.block (sc + 26 * slot + 7) 3 ::
       Assn.block (sc + 26 * slot + 10) 2 :: Assn.block (sc + 26 * slot + 12) 2 ::
       Assn.block (sc + 26 * slot + 14) 2 ::
       (Assn.list (sc + 1 * slot) (List.replicate (2 * d) 0) *
        Assn.list (sc + 2 * slot) (List.replicate (chipH i + 2) 0) *
        (Assn.list (sc + 1 * slot + 2 * d) (List.replicate (12 * mE - 2 * d) 0) *
         Assn.list (sc + 2 * slot + (chipH i + 2)) (List.replicate (chipH k + 2 - (chipH i + 2)) 0) *
         (Assn.block (sc + 10 * slot + iLen) (slot - iLen) *
          Assn.block (sc + 15 * slot + qLen) (slot - qLen) *
          Assn.block (sc + 26 * slot + 16) (slot - 16)))) :: rest) s Q →
      SE w p names l c
        (Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) ::
         Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) ::
         Assn.block (sc + 10 * slot) (17 * slot) :: rest) s Q := by
    intro h'; unfold SE at h' ⊢
    refine Tri.mono_pre h' fun ρ => ?_
    simp only [List.prod_cons, tubr_rep_split h2d, tubr_rep_split hhi, big_slots17_split hiL hqL h16]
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
  refine se_open_block (pre := [_, _, _, _, _, _, _]) fun cBuf hcB => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _]) fun h0ToS hh0 => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _]) fun qArr hqA => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _]) fun cBufS hcBS => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _]) fun vOutS hvOS => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _]) fun bdOutS hbOS => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _]) fun gBdOut hgbd => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun touched htc => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun mapOut hmo => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lA hlA => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun mb hmb => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lZ hlZ => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lR hlR => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lB hlB => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lC hlC => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lD hlD => ?_
  rcases lA with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlA
  rcases lZ with _ | ⟨z, _ | _⟩ <;> simp at hlZ
  rcases lR with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩⟩ <;> simp at hlR
  rcases lB with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlB
  rcases lC with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlC
  rcases lD with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp at hlD
  have hgoal := h iBuf xBuf vOut bdOut cb mb qb out cBuf h0ToS qArr cBufS vOutS bdOutS gBdOut touched mapOut
    a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1
    hiB hxB hvO hbO hcb hmb hqb hout hcB hh0 hqA hcBS hvOS hbOS hgbd htc hmo
  unfold SE at hgoal ⊢
  refine Tri.mono_pre hgoal fun ρ => ?_
  simp only [List.drop_succ_cons, List.drop_zero, List.prod_cons, List.prod_append, List.prod_nil,
    tubrBigFindAssn, tubrBigSplitAssn, Assn.list, mul_one,
    show sc + 26 * slot + 7 + 1 + 1 = sc + 26 * slot + 7 + 2 from by omega]
  exact le_of_eq (by ac_rfl)

/-! ## Pure arithmetic helpers -/

private lemma phaseBig_space_le {d nV sumI i k : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hik : i ≤ k) :
    sbdSpace (2 * d + 1) (2 * d + 1) (1 + 2 * sumI + d * i) (nV + 2 * sumI + 2 * (d * i))
      (5 * d) (1 + 4 * sumI + 3 * (d * i)) nV +
    hgSpace nV (2 * d) (1 + sumI + d * i) ≤ 150 * (d + sumI) + 250 * k * d := by
  unfold sbdSpace hgSpace
  have h1 : 30 * (d * i) ≤ 250 * k * d := by
    calc 30 * (d * i) = 30 * i * d := by ring
      _ ≤ 250 * k * d := Nat.mul_le_mul_right d (by wr_omega)
  wr_omega

private lemma pb_st0_bounds {d nV sumI ii w nodeNext teNext adhNext vNext edgeNext numEdges incNext totalInc
    capN capTE capA capV capE capI : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz6 : 6 * (d + sumI) + 6 * (d * ii) + 20 < 2 ^ w)
    (hnN : nodeNext = d + 1) (hteN : teNext = d + 1) (haN : adhNext = 1 + sumI)
    (hvN : vNext = nV) (heN : edgeNext = d) (hnum : numEdges = d)
    (hiN : incNext = 1 + sumI) (htot : totalInc = sumI)
    (hcN : capN = 2 * d + 1) (hcTE : capTE = 2 * d + 1) (hcA : capA = 1 + 2 * sumI + d * ii)
    (hcV : capV = nV + 2 * sumI + 2 * (d * ii)) (hcE : capE = 5 * d) (hcI : capI = 1 + 4 * sumI + 3 * (d * ii)) :
    nodeNext + d ≤ capN ∧ teNext + d ≤ capTE ∧ adhNext + (totalInc + d * ii) ≤ capA ∧
    vNext + 2 * (totalInc + d * ii) ≤ capV ∧ edgeNext + 4 * d ≤ capE ∧ incNext + 3 * (totalInc + d * ii) ≤ capI ∧
    nodeNext + d < 2 ^ w ∧ 2 * (teNext + d) < 2 ^ w ∧ adhNext + (totalInc + d * ii) < 2 ^ w ∧
    vNext + 2 * (totalInc + d * ii) + 1 < 2 ^ w ∧ 2 * (totalInc + d * ii) + 1 < 2 ^ w ∧
    numEdges + 2 * d + 4 < 2 ^ w ∧ totalInc + 2 * d * ii + 3 * (totalInc + d * ii) < 2 ^ w ∧
    d + 2 * (totalInc + d * ii) + 4 < 2 ^ w ∧ nV + 2 < 2 ^ w ∧ 2 * d + 2 < 2 ^ w := by
  have h2di : 2 * d * ii = 2 * (d * ii) := by ring
  wr_omega

private lemma phaseBig_step_cost_arith {d nV sumI sz i k r stVN stAN repW : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz : d + sumI = sz) (hik : i ≤ k)
    (hVN : stVN ≤ nV + 2 * sumI + 2 * (d * k)) (hAN : stAN ≤ 1 + 2 * sumI + d * k)
    (hRep : repW ≤ 50 * (nV + 2 * sumI + 2 * (d * k)) + 600 * (2 * d + 1) * max r k + 500 * sz + 4200 * d + 3000) :
    (70 * d + 90 * sumI + 160) + tubrRefineBigCost i r k d sumI nV +
      (60 * stVN + 60 * stAN + 160) + 30 + repW + 350 ≤
    tubrPhaseBigUnit i k r * sz := by
  wr_set rE := max r k
  unfold tubrRefineBigCost tubrBigCost tubrPhaseBigUnit
  have h1 : 3 * d * tubrBigStepCost i rE ≤ 3 * tubrBigStepCost i rE * sz := by
    calc 3 * d * tubrBigStepCost i rE = 3 * tubrBigStepCost i rE * d := by ring
      _ ≤ 3 * tubrBigStepCost i rE * sz := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : 2000 * d * i + 280 * (d * k) ≤ 2500 * k * sz := by
    have hdi : 2000 * d * i ≤ 2000 * k * d := by
      calc 2000 * d * i = 2000 * i * d := by ring
        _ ≤ 2000 * k * d := Nat.mul_le_mul_right d (by wr_omega)
    have hdk : 280 * (d * k) = 280 * k * d := by ring
    have hsum : 2000 * k * d + 280 * k * d = 2280 * k * d := by ring
    have hle : 2280 * k * d ≤ 2500 * k * sz := Nat.mul_le_mul (by wr_omega) (by wr_omega)
    wr_omega
  have h3 : 600 * (2 * d + 1) * rE ≤ 1800 * (rE + 1) * sz := by
    have ha : 2 * d + 1 ≤ 3 * sz := by wr_omega
    calc 600 * (2 * d + 1) * rE
        ≤ 600 * (3 * sz) * (rE + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 600 ha) (Nat.le_succ _)
      _ = 1800 * (rE + 1) * sz := by ring
  have h4 : (3 * tubrBigStepCost i rE + 2500 * k + 1800 * (rE + 1) + 25000) * sz =
      3 * tubrBigStepCost i rE * sz + 2500 * k * sz + 1800 * (rE + 1) * sz + 25000 * sz := by ring
  change _ ≤ (3 * tubrBigStepCost i rE + 2500 * k + 1800 * (rE + 1) + 25000) * sz
  rw [h4]
  wr_linarith

/-! ## Verification of `tubrRefineBig` and `tubrPhaseBig` -/

set_option maxHeartbeats 800000 in
/-- Verification of the loop-free single-torso Phase C refiner `tubrRefineBig`. -/
theorem tubrRefineBig_meets {w : ℕ} {p : Program} {f sbdInitP hgInitP popTrivP bigP : ℕ}
    (hp : p.procs[f]? = some (tubrRefineBig sbdInitP hgInitP popTrivP bigP))
    (hInit : Meets w p sbdInitP ((sbdInitSpec w).withCost fun _ _ => 500))
    (hHgInit : Meets w p hgInitP ((hgInitSpec w).withCost fun _ _ => 180))
    (hPop : Meets w p popTrivP ((tubrPopulateTrivSpec w).withCost fun I _ =>
      620 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 45 * I.nV + 650))
    (hBig : Meets w p bigP ((tubrBigSpec w).withCost fun I _ =>
      tubrBigCost I.d I.k I.r I.St0.hg.totalInc)) :
    Meets w p f ((tubrRefineOneSpec w SmallTorsoOK BigTorsoOK
      tubrWorkAssn (TubrBigExtra w) (fun _ => 0) chipH).withCost fun I _ =>
        tubrRefineBigCost I.i I.r I.k I.d I.sumI I.nV) := by
  sep_enter I with hOk
  obtain ⟨h16_sl, hiLen_sl, hrEiLen_sl, hk_sl, hBT_sl, hmax2T_sl, h6m6k_sl,
    hwSZ6, hwI, hwO, hwrT, hwDS⟩ := hOk.hextra
  wr_set rE := max I.r I.k
  wr_set Tk := tubrEnumT (chipH I.k) rE
  wr_set Bk := tubrEnumEdgeBound (chipH I.k) I.k
  wr_set iLen := 2 * Tk + 1
  wr_set Ti := tubrEnumT (chipH I.i) rE
  wr_set Bi := tubrEnumEdgeBound (chipH I.i) I.i
  have hch_mono : chipH I.i ≤ chipH I.k := chipH_mono hOk.hi1 hOk.hik
  have hT_mono : Ti ≤ Tk := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by wr_omega) _)
  have hB_mono : Bi ≤ Bk := by
    dsimp only [Bi, Bk]; unfold tubrEnumEdgeBound
    exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (by wr_omega) _).trans
      (Nat.pow_le_pow_right (by wr_omega) (by have := hOk.hik; wr_omega)))
  have hsz_eq : I.d + I.sumI = I.SC.nSize.getD I.t 0 := by have := hOk.hsum_eq; have := hOk.hsz_ge_d; wr_omega
  have hsz_le_rE : I.d + I.sumI ≤ 3 * (rE + 1) * I.G.edges.card := by
    have := hOk.hsz_le_3m; dsimp only [rE]; wr_omega
  have hdi_le : I.d * I.i ≤ 3 * I.G.edges.card * I.k := Nat.mul_le_mul hOk.hd_le_3m hOk.hik
  have hsz6_w : 6 * (I.d + I.sumI) + 6 * (I.d * I.i) + 20 < 2 ^ w := by
    have h6s : 6 * (3 * (rE + 1) * I.G.edges.card) = 18 * (rE + 1) * I.G.edges.card := by ring
    have h6k : 6 * (3 * I.G.edges.card * I.k) = 18 * I.G.edges.card * I.k := by ring
    wr_omega
  have hslot_le : I.sc + 48 * I.slot < 2 ^ w := hOk.hwSc
  have hdi_w : I.d * I.i < 2 ^ w := by wr_omega
  have hcN_w : 2 * I.d + 1 < 2 ^ w := by wr_omega
  have hcA_w : 1 + 2 * I.sumI + I.d * I.i < 2 ^ w := by wr_omega
  have hcV_w : I.nV + 2 * I.sumI + 2 * (I.d * I.i) < 2 ^ w := by have := hOk.hnV_le_sum; wr_omega
  have hcE_w : 5 * I.d < 2 ^ w := by wr_omega
  have hcI_w : 1 + 4 * I.sumI + 3 * (I.d * I.i) < 2 ^ w := by wr_omega
  have h1W : 1 < 2 ^ w := by have := hOk.hw28; wr_omega
  sep_apply (big_work_split_lv I.sc I.slot I.G.edges.card I.k)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  wr_set cA := 1 + 2 * I.sumI + I.d * I.i
  wr_set cV := I.nV + 2 * I.sumI + 2 * (I.d * I.i)
  wr_set cI := 1 + 4 * I.sumI + 3 * (I.d * I.i)
  wr_set sp := sbdSpace (2 * I.d + 1) (2 * I.d + 1) cA cV (5 * I.d) cI I.nV
  wr_set spH0 := hgSpace I.nV (2 * I.d) (1 + I.sumI + I.d * I.i)
  have hsp_sum_le : sp + spH0 ≤ 150 * (I.d + I.sumI) + 250 * I.k * I.d :=
    phaseBig_space_le hOk.hd3 hOk.hnV_le_sum hOk.hik
  have hsp_rem : sp + spH0 ≤ I.tankRem := hsp_sum_le.trans hOk.htank
  -- Call `sbdInitP`
  have htank1 : I.tankRem = sp + (I.tankRem - sp) := by wr_omega
  have hsp_w : I.hPtr + sp < 2 ^ w := by have := hOk.hwTank; wr_omega
  have hw28 := hOk.hw28
  sep_apply (congrArg (Assn.tank I.hPtr) htank1)
  sep_step from (2 * I.d + 1, 2 * I.d + 1, cA, cV, 5 * I.d, cI, I.nV, I.tankRem - sp)
  have hhPtr1_eq : hPtr = I.hPtr + sp := by assumption
  subst hhPtr1_eq
  wr_set stL := mkSBDLayout I.hPtr (2 * I.d + 1) (2 * I.d + 1) cA cV (5 * I.d) cI I.nV
  have hstAd0 : stL.AddrsOk (emptySBDState (2 * I.d + 1) (2 * I.d + 1) cA cV (5 * I.d) cI I.nV) w :=
    mkSBDLayout_addrsOk hsp_w
  -- Call `hgInitP` for shadow `H0`
  have hh0E_w : 2 * I.d < 2 ^ w := by wr_omega
  have hh0I_w : 1 + I.sumI + I.d * I.i < 2 ^ w := by wr_omega
  sep_step; sep_step; sep_step
  subst hh0DescP
  have htank2 : I.tankRem - sp = spH0 + (I.tankRem - (sp + spH0)) := by wr_omega
  have hspH0_w : (I.hPtr + sp) + spH0 < 2 ^ w := by have := hOk.hwTank; wr_omega
  have hw17 : 17 < 2 ^ w := by wr_omega
  sep_apply (congrArg (Assn.tank (I.hPtr + sp)) htank2)
  sep_step from (I.nV, 2 * I.d, 1 + I.sumI + I.d * I.i, I.tankRem - (sp + spH0))
  have hhPtr2_eq : hPtr = I.hPtr + sp + spH0 := by assumption
  subst hhPtr2_eq
  wr_set h0L := mkHGLayout (I.hPtr + sp) I.nV (2 * I.d) (1 + I.sumI + I.d * I.i)
  have hh0Ad := mkHGLayout_addrs_lt hspH0_w
  -- `lvBufP := sc + 9 * slot` and open `lvBuf` block (index 3)
  sep_step
  refine se_open_block_at 3 rfl fun lv0 hlv0 => ?_
  dsimp only [List.set]
  -- Call `popTrivP`
  have ⟨hd_card, hsum_d, _⟩ := torso_d_and_sumInc hOk.hVA hOk.ht_deg
  dsimp only at hd_card hsum_d
  have hd_le_sl : I.d ≤ I.slot := by
    have : 3 * (rE + 1) * I.G.edges.card ≤ 6 * (rE + 1) * I.G.edges.card := by
      have : 6 * (rE + 1) * I.G.edges.card = 2 * (3 * (rE + 1) * I.G.edges.card) := by ring
      wr_omega
    wr_omega
  have heiRem : edgeIdsRemInc (I.SC.torsoHGraph I.t) I.edgeIds 0 I.d = I.sumI := by
    rw [edgeIdsRemInc_zero_eq (by rw [hOk.hei_len]; exact hd_le_sl) hOk.hei_nd hOk.hei_set]
    have := hOk.hd_eq; wr_omega
  have hH_norm : (I.SC.torsoHGraph I.t).IsNormal :=
    ((SBDState.torsoHGraph_iso_toSBD_torso hOk.hVA hOk.ht_deg).isNormal_iff).mp
      (hOk.hVA.valid.toSBD.torso_isNormal hOk.ht_deg)
  let popIn : TubrPopIn := ⟨I.G, I.L, I.SC, I.t, I.vm, I.l2a, I.edgeIds, lv0, I.d, I.nV, stL,
    2 * I.d + 1, 2 * I.d + 1, cA, cV, 5 * I.d, cI, I.nV⟩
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
    dsimp [popIn, cA]; rw [heiRem]; wr_omega
  have hPop_cV : popIn.nV ≤ popIn.capV := by dsimp [popIn, cV]; wr_omega
  have hPop_cVG : popIn.nV ≤ popIn.capVG := by dsimp [popIn]; wr_omega
  have hPop_cE : popIn.d ≤ popIn.capE := by dsimp [popIn]; wr_omega
  have hPop_cI : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capI := by
    dsimp [popIn, cI]; rw [heiRem]; wr_omega
  have hPop_lvL : edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.lvBuf.length := by
    dsimp [popIn]; rw [heiRem, hlv0]
    have : 3 * (rE + 1) * I.G.edges.card ≤ 6 * (rE + 1) * I.G.edges.card := by
      have : 6 * (rE + 1) * I.G.edges.card = 2 * (3 * (rE + 1) * I.G.edges.card) := by ring
      wr_omega
    wr_omega
  have hPop_Ad : popIn.L.AddrsOk popIn.S w := hOk.hAd
  have hl2aP_w : I.sc + 5 * I.slot + popIn.l2a.length < 2 ^ w :=
    tubr_slot_addr_lt hslot_le (by decide) (by dsimp [popIn]; rw [hOk.hl2a_len])
  have heiP_w : I.sc + 6 * I.slot + popIn.edgeIds.length < 2 ^ w :=
    tubr_slot_addr_lt hslot_le (by decide) (by dsimp [popIn]; rw [hOk.hei_len])
  have hlvP_w : I.sc + 9 * I.slot + popIn.lvBuf.length < 2 ^ w :=
    tubr_slot_addr_lt hslot_le (by decide) (by dsimp [popIn]; rw [hlv0])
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
  have hSt0_capA : St0.capA = cA := by assumption
  have hSt0_capVG : St0.capVG = I.nV := by assumption
  have hSt0_capV : St0.hg.capV = cV := by assumption
  have hSt0_capE : St0.hg.capE = 5 * I.d := by assumption
  have hSt0_capI : St0.hg.capI = cI := by assumption
  have hSt0_aN : St0.adhNext = 1 + I.sumI := by rwa [← heiRem]
  have hSt0_eN : St0.hg.edgeNext = I.d := by assumption
  have hSt0_num : St0.hg.numEdges = I.d := by assumption
  have hSt0_iN : St0.hg.incNext = 1 + I.sumI := by rwa [← heiRem]
  have hSt0_tot : St0.hg.totalInc = I.sumI := by rwa [← heiRem]
  have hSt0_deg : ∀ lv < cV, St0.hg.vDeg.getD lv 0 ≤ I.d := by assumption
  have hlv1_len : lv1.length = I.slot := (by assumption : lv1.length = lv0.length).trans hlv0
  have hSt0_Ad : stL.AddrsOk St0 w := by assumption
  sep_apply (Assn.list_le_block hlv1_len)
  -- `p0 := sc + 26 * slot` and open slots `1..2` + `10..26` in one shot!
  sep_step
  have h2d_le : 2 * I.d ≤ 12 * I.G.edges.card := by have := hOk.hd_le_3m; wr_omega
  have hhi_le : chipH I.i + 2 ≤ chipH I.k + 2 := by wr_omega
  have hqLen_le : Ti + 1 ≤ I.slot := by
    have : Ti + 1 ≤ iLen := by dsimp [iLen]; wr_omega
    wr_omega
  refine se_open_big_slots rfl rfl rfl h2d_le hhi_le hiLen_sl hqLen_le h16_sl
    fun iB0 xB0 vO0 bdO0 cb0 mb0 qb0 out0 cB0 h0ToS0 qArr0 cBS0 vOS0 bdOS0 gbd0 tc0 mo0
      a0 a1 z r0 r1 r2 b0 b1 c0 c1 d0 d1
      hiB0 hxB0 hvO0 hbdO0 hcb0 hmb0 hqb0 hout0 hcB0 hh0ToS0 hqArr0 hcBS0
      hvOS0 hbdOS0 hgbd0 htc0 hmo0 => ?_
  -- Construct `bgIn : TubrBigIn` and call `bigP`
  let Gc := compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)
  let bgIn : TubrBigIn := ⟨Gc, stL, St0, h0L, I.nV, 2 * I.d, 1 + I.sumI + I.d * I.i,
    I.edgeIds.take I.d, I.d, I.nV, I.i, rE,
    iB0, xB0, vO0, bdO0, cb0, mb0, qb0, out0, cB0, h0ToS0, qArr0, cBS0, vOS0, bdOS0, gbd0, tc0, mo0⟩
  have hbg_eiL : (I.edgeIds.take I.d).length = I.d := by rw [List.length_take, Nat.min_eq_left hPop_eiL]
  have hSt0_nN : St0.nodeNext = I.d + 1 := by rw [hTriv0.nodeNext_eq, hbg_eiL]
  have hSt0_teN : St0.teNext = I.d + 1 := by rw [hTriv0.teNext_eq, hbg_eiL]
  have hSt0_vN : St0.vNext = I.nV := hTriv0.vNext_eq
  have hGc_iso := hOk.hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hOk.hVA hOk.ht_deg)
  have hPold_Gc : SmallTorsoOK I.k I.i Gc := (smallTorsoOK_iso_iff hGc_iso).mpr hOk.hP_old
  have hGc_big : 6 * chipH I.k < Gc.verts.card := by
    rw [hOk.hcomp.compact_verts, Finset.card_range]; exact hOk.hVbig
  have ⟨hGc_tubr, hGc_noLt, hGc_noSm, hGc_noM⟩ : Gc.IsTangleUnbreakable I.k ∧
      (∀ p, 1 ≤ p → p < I.i → ∀ D, ¬ Gc.IsChip (chipS p) (chipH p) p D) ∧
      (∀ D, ¬ Gc.IsSmallChip (chipS I.i) (chipH I.i) I.i D) ∧
      (∀ A, Gc.IsMultViolator 3 A → ∀ e ∈ A, (Gc.inc e).card = I.i - 1) := by
    rcases hPold_Gc with hle | hok
    · wr_omega
    · exact hok
  have hGc_norm : Gc.IsNormal := hGc_iso.isNormal_iff.mp (hOk.hVA.valid.toSBD.torso_isNormal hOk.ht_deg)
  have hGc_tunb_i : Gc.IsTangleUnbreakable I.i := fun A k₁ k₂ 𝒯₁ 𝒯₂ hd =>
    le_trans hOk.hik (hGc_tubr A k₁ k₂ 𝒯₁ 𝒯₂ hd)
  have hGc_rk : Gc.rank ≤ rE := by
    rw [← hGc_iso.rank_eq]
    exact (torso_rank_le_max hOk.hVA hOk.hrk (fun x y hxy hx hy => (hOk.hseps x y hxy hx hy).1) hOk.ht_deg).1
  obtain ⟨hb_cN, hb_cTE, hb_cA, hb_cV, hb_cE, hb_cI, hb_wN, hb_w2TE, hb_wA, hb_wV, hb_w2s,
    hb_wNum, hb_wTot, hb_wDs, hb_wNV, hb_w2d⟩ :=
    pb_st0_bounds hOk.hd3 hOk.hnV_le_sum hsz6_w
      hSt0_nN hSt0_teN hSt0_aN hSt0_vN hSt0_eN hSt0_num hSt0_iN hSt0_tot
      hSt0_capN hSt0_capTE hSt0_capA hSt0_capV hSt0_capE hSt0_capI
  have h2sum_le : 2 * (I.sumI + I.d * I.i) ≤ 6 * (rE + 1) * I.G.edges.card + 6 * I.G.edges.card * I.k := by
    have h6s : 2 * (3 * (rE + 1) * I.G.edges.card) = 6 * (rE + 1) * I.G.edges.card := by ring
    have h6k : 2 * (3 * I.G.edges.card * I.k) = 6 * I.G.edges.card * I.k := by ring
    wr_omega
  have h2d_sl : 2 * I.d ≤ I.slot := by
    have : 2 * (3 * (rE + 1) * I.G.edges.card) = 6 * (rE + 1) * I.G.edges.card := by ring
    wr_omega
  have hBgOk : bgIn.Ok w :=
    ⟨hOk.hi1, hbg_eiL, hTriv0, hOk.hcomp.compact_verts, hGc_tunb_i, hGc_rk,
     hGc_noLt, hGc_noSm, hGc_noM,
     hb_cN, hb_cTE, hb_cA, hb_cV, hb_cE, hb_cI,
     le_rfl, le_rfl, by dsimp [bgIn]; rw [hSt0_tot],
     by dsimp [bgIn]; rw [hiB0]; dsimp [iLen]; wr_omega,
     by dsimp [bgIn]; rw [hxB0]; have := hOk.hik; wr_omega,
     by dsimp [bgIn]; rw [hvO0, hiB0]; exact hrEiLen_sl,
     by dsimp [bgIn]; rw [hbdO0, hiB0]; exact hrEiLen_sl,
     by dsimp [bgIn]; rw [hcb0]; exact hqLen_le,
     hmb0,
     hqb0,
     by dsimp [bgIn]; rw [hout0]; exact (Nat.mul_le_mul hB_mono (Nat.add_le_add_right hT_mono 1)).trans hBT_sl,
     by dsimp [bgIn]; rw [hcB0]; exact (max_le_max_left 2 hT_mono).trans hmax2T_sl,
     by dsimp [bgIn]; rw [hcBS0]; exact (max_le_max_left 2 hT_mono).trans hmax2T_sl,
     by dsimp [bgIn]; rw [hh0ToS0]; exact h2d_sl,
     by dsimp [bgIn]; rw [hqArr0]; exact h2d_sl,
     by dsimp [bgIn]; rw [hvOS0, hSt0_tot]; wr_omega,
     by dsimp [bgIn]; rw [hbdOS0, hSt0_tot]; wr_omega,
     by dsimp [bgIn]; rw [hgbd0, hSt0_tot]; wr_omega,
     by dsimp [bgIn]; rw [htc0, hSt0_tot]; wr_omega,
     by dsimp [bgIn]; rw [hmo0]; exact (max_le_max_left 2 hT_mono).trans hmax2T_sl,
     hSt0_Ad,
     hh0Ad.1, hh0Ad.2.1, hh0Ad.2.2.1, hh0Ad.2.2.2.1, hh0Ad.2.2.2.2.1,
     hh0Ad.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.1,
     hh0Ad.2.2.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.2.2.2.1,
     hh0Ad.2.2.2.2.2.2.2.2.2.2.2.2.1, hh0Ad.2.2.2.2.2.2.2.2.2.2.2.2.2,
     hb_wN, hb_w2TE, hb_wA, hb_wV, hb_w2s, hb_wNum, hb_wTot,
     fun lv hlv => by dsimp only [bgIn] at hlv ⊢; have := hSt0_deg lv (hSt0_capV ▸ hlv); wr_omega,
     hb_wDs,
     lt_of_le_of_lt (by
       have h1 : max 2 Ti ≤ max 2 Tk := max_le_max_left 2 hT_mono
       dsimp only [bgIn]; rw [hSt0_tot]; wr_linarith) hwDS,
     by dsimp [bgIn]; rw [hiB0]; exact hwI,
     by dsimp [bgIn]; have := hOk.hik; wr_omega,
     by dsimp [bgIn]; have := hOk.hVbig; have := hOk.hnV_le_sum; wr_omega,
     by dsimp [bgIn]; have : Ti + 2 ≤ iLen + 2 := by dsimp [iLen]; wr_omega
        wr_omega,
     lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left rE hT_mono) 1)
       (lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt hwrT)),
     by dsimp [bgIn]; rw [hout0]; exact hwO,
     hb_wNV, hb_w2d, lt_of_lt_of_le (by norm_num) (le_of_lt hw28)⟩
  -- Address & evaluation bounds via `tubr_slot_addr_lt` / `tubr_slot_eval_ok` / `tubr_slot_off_ok`
  have h48w : 48 < 2 ^ w := by
    have : 48 * I.slot < 2 ^ w := by wr_omega
    have : 48 ≤ 48 * I.slot := Nat.le_mul_of_pos_right 48 (by wr_omega)
    wr_omega
  have hw_iP : I.sc + 10 * I.slot + iB0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hiB0]; exact hiLen_sl)
  have hw_xP : I.sc + 11 * I.slot + xB0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hxB0])
  have hw_vO : I.sc + 12 * I.slot + vO0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hvO0])
  have hw_bdO : I.sc + 13 * I.slot + bdO0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hbdO0])
  have hw_cnt : I.sc + 2 * I.slot + (chipH I.i + 1 + 1) < 2 ^ w :=
    tubr_slot_addr_lt hslot_le (by decide) (by
      have hch_Tk : chipH I.k + 1 ≤ Tk := by
        dsimp [Tk]; unfold tubrEnumT
        have hr1 : 1 ≤ rE := by dsimp [rE]; have := hOk.hk; wr_omega
        calc chipH I.k + 1 = (chipH I.k + 1) ^ 1 := (pow_one _).symm
          _ ≤ (chipH I.k + 1) ^ rE := Nat.pow_le_pow_right (by wr_omega) hr1
          _ ≤ 3 * (chipH I.k + 1) ^ rE := by wr_omega
      dsimp [iLen] at hiLen_sl; wr_omega)
  have hw_qLc : I.sc + 15 * I.slot + (Ti + 1) < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) hqLen_le
  have hw_out : I.sc + 16 * I.slot + out0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hout0])
  have hw_cB : I.sc + 17 * I.slot + cB0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hcB0])
  have hw_h0ToS : I.sc + 18 * I.slot + h0ToS0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hh0ToS0])
  have hw_qArr : I.sc + 19 * I.slot + qArr0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hqArr0])
  have hw_cBS : I.sc + 20 * I.slot + cBS0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hcBS0])
  have hw_vOS : I.sc + 21 * I.slot + vOS0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hvOS0])
  have hw_bdOS : I.sc + 22 * I.slot + bdOS0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hbdOS0])
  have hw_gbd : I.sc + 23 * I.slot + gbd0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hgbd0])
  have hw_tc : I.sc + 24 * I.slot + tc0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [htc0])
  have hw_mo : I.sc + 25 * I.slot + mo0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hmo0])
  have ⟨_, _, hw_hdr0⟩ := tubr_slot_off_ok hslot_le (j := 26) (maxOff := 16) (off := 0) (k := 2) (by decide) h16_sl (by decide)
  have hw_hdr : I.sc + 26 * I.slot + 2 < 2 ^ w := by simpa using hw_hdr0
  have ⟨_, _, hw_m⟩ := tubr_slot_off_ok hslot_le (j := 26) (maxOff := 16) (off := 2) (k := 4) (by decide) h16_sl (by decide)
  have ⟨_, _, _⟩ := tubr_slot_off_ok hslot_le (j := 26) (maxOff := 16) (off := 6) (k := 1) (by decide) h16_sl (by decide)
  have ⟨_, _, hw_res⟩ := tubr_slot_off_ok hslot_le (j := 26) (maxOff := 16) (off := 7) (k := 3) (by decide) h16_sl (by decide)
  have ⟨_, _, hw_oh⟩ := tubr_slot_off_ok hslot_le (j := 26) (maxOff := 16) (off := 10) (k := 2) (by decide) h16_sl (by decide)
  have ⟨_, _, hw_o2⟩ := tubr_slot_off_ok hslot_le (j := 26) (maxOff := 16) (off := 12) (k := 2) (by decide) h16_sl (by decide)
  have ⟨_, _, hw_om2⟩ := tubr_slot_off_ok hslot_le (j := 26) (maxOff := 16) (off := 14) (k := 2) (by decide) h16_sl (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 1) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 2) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 10) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 11) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 12) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 13) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 14) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 15) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 16) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 17) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 18) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 19) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 20) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 21) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 22) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 23) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 24) (by decide)
  have ⟨_, _, _⟩ := tubr_slot_eval_ok hslot_le h48w (j := 25) (by decide)
  clear hPop_VA hPop_cap hPop_act hPop_int hPop_vm0 hPop_vmL hPop_comp hPop_nd hPop_set
    hPop_d3 hPop_eiL hPop_cN hPop_cTE hPop_cA hPop_cV hPop_cVG hPop_cE hPop_cI hPop_lvL
    hPop_Ad hl2aP_w heiP_w hlvP_w hPop_szW hPop_2dW hPop_nVW hPop_sumW hd_card hsum_d hH_norm
    hstAd0 hTriv0 hSt0_capN hSt0_capTE hSt0_capA hSt0_capV hSt0_capE hSt0_capI hSt0_eN hSt0_num hSt0_iN
    hSt0_deg hlv1_len hSt0_Ad hbg_eiL hGc_iso hPold_Gc hGc_big hGc_noLt hGc_noSm hGc_noM
    hGc_tunb_i hGc_rk hb_cN hb_cTE hb_cA hb_cV hb_cE hb_cI hb_wN hb_w2TE hb_wA hb_wV hb_w2s
    hb_wNum hb_wTot hb_wDs hb_wNV hb_w2d h2sum_le hh0Ad hrEiLen_sl hk_sl hBT_sl hmax2T_sl
    h6m6k_sl hwSZ6 hwI hwO hwrT hwDS hdi_w hcN_w hcA_w hcV_w hcE_w hcI_w h1W hsz6_w hsz_eq
    hT_mono hB_mono hsp_rem htank1 htank2 hsp_w hspH0_w hw28 hw17 hh0E_w hh0I_w hd_le_sl hw_hdr0
  sep_step from bgIn
  dsimp only [bgIn]
  wr_set St1 := St'; wr_set H01 := H0'
  have hBgP : TubrBigPost bgIn St1 := by assumption
  have hSt1_Ad : stL.AddrsOk St1 w := by assumption
  -- Discard shadow `H01` into `Assn.gc` and pack all slots back into `tubrWorkAssn`!
  sep_apply (hgAssn_discard h0L H01)
  sep_apply (big_slots17_merge h2d_le hhi_le hiLen_sl hqLen_le h16_sl
    ((by assumption : iBuf'.length = iB0.length).trans hiB0)
    ((by assumption : xBuf'.length = xB0.length).trans hxB0)
    ((by assumption : vOut'.length = vO0.length).trans hvO0)
    ((by assumption : bdOut'.length = bdO0.length).trans hbdO0)
    ((by assumption : cb'.length = cb0.length).trans hcb0)
    ((by assumption : mb'.length = mb0.length).trans hmb0)
    ((by assumption : qb'.length = qb0.length).trans hqb0)
    ((by assumption : out'.length = out0.length).trans hout0)
    ((by assumption : cBuf'.length = cB0.length).trans hcB0)
    ((by assumption : h0ToS'.length = h0ToS0.length).trans hh0ToS0)
    ((by assumption : qArr'.length = qArr0.length).trans hqArr0)
    ((by assumption : cBufS'.length = cBS0.length).trans hcBS0)
    ((by assumption : vOutS'.length = vOS0.length).trans hvOS0)
    ((by assumption : bdOutS'.length = bdOS0.length).trans hbdOS0)
    ((by assumption : gBdOut'.length = gbd0.length).trans hgbd0)
    ((by assumption : touched'.length = tc0.length).trans htc0)
    ((by assumption : mapOut'.length = mo0.length).trans hmo0))
  sep_apply (big_work_split_lv I.sc I.slot I.G.edges.card I.k).symm
  -- Transfer `TubrBigPost` into `tubrRefineOneSpec` postcondition!
  have hVA_c : St1.ValidAdh Gc := hBgP.validAdh
  have hseps1 : ∀ x y : St1.ActiveNode, St1.activeTree.Adj x y →
      2 ≤ St1.activeTree.degree x → 2 ≤ St1.activeTree.degree y →
      (hVA_c.valid.toSBD.adh x y).card < I.k ∧ Gc.IsDoublyTriWellLinked (hVA_c.valid.toSBD.edgeSide x y) :=
    fun x y hxy hx hy => ⟨lt_of_lt_of_le (hBgP.seps x y hxy hx hy).1 hOk.hik, (hBgP.seps x y hxy hx hy).2⟩
  have htorsos1 : ∀ z : St1.ActiveNode, 2 ≤ St1.activeTree.degree z →
      BigTorsoOK I.k I.i (hVA_c.valid.toSBD.torso z) := fun z hz => by
    rcases hBgP.torsos z hz with hle | ⟨_, hno⟩
    · exact Or.inl (hle.trans (Nat.mul_le_mul_left 6 hch_mono))
    · have hz_tunb : (hVA_c.valid.toSBD.torso z).IsTangleUnbreakable I.k :=
        SuperbranchDecomp.torso_isTangleUnbreakable_of_dtwl hGc_norm hGc_tubr hVA_c.valid.toSBD
          (fun x y hxy hx hy => (hseps1 x y hxy hx hy).2) hz
      exact Or.inr ⟨hz_tunb, hno⟩
  have hSt1_capVG : St1.capVG = I.nV := hBgP.caps.2.2.2.1.trans hSt0_capVG
  have hSt1_nN : St1.nodeNext ≤ 2 * I.d + 1 := by have := hBgP.nodeNext_le; dsimp [bgIn] at this; wr_omega
  have hSt1_teN : St1.teNext ≤ 2 * I.d + 1 := by have := hBgP.teNext_le; dsimp [bgIn] at this; wr_omega
  have hdi_dk : I.d * I.i ≤ I.d * I.k := Nat.mul_le_mul_left I.d hOk.hik
  have hSt1_aN : St1.adhNext ≤ 1 + 2 * I.sumI + I.d * I.k := by
    have := hBgP.adhNext_le; dsimp [bgIn] at this; rw [hSt0_aN, hSt0_tot] at this; wr_omega
  have hSt1_vN : St1.vNext ≤ I.nV + 2 * I.sumI + 2 * (I.d * I.k) := by
    have := hBgP.vNext_le; dsimp [bgIn] at this; rw [hSt0_vN, hSt0_tot] at this; wr_omega
  have htank_sub : I.hPtr + sp + spH0 - I.hPtr = sp + spH0 := by
    rw [Nat.add_assoc, Nat.add_sub_cancel_left]
  sep_apply (congrArg (Assn.tank (I.hPtr + sp + spH0))
    (by rw [htank_sub] : I.tankRem - (sp + spH0) = I.tankRem - (I.hPtr + sp + spH0 - I.hPtr)))
  sep_apply (Assn.list_le_block hOk.hei_len)
  have hPostEx : ∃ hVA_c : St1.ValidAdh (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)),
      (∀ x y : St1.ActiveNode, St1.activeTree.Adj x y →
        2 ≤ St1.activeTree.degree x → 2 ≤ St1.activeTree.degree y →
        (hVA_c.valid.toSBD.adh x y).card < I.k ∧
          (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)).IsDoublyTriWellLinked
            (hVA_c.valid.toSBD.edgeSide x y)) ∧
      (∀ z : St1.ActiveNode, 2 ≤ St1.activeTree.degree z → BigTorsoOK I.k I.i (hVA_c.valid.toSBD.torso z)) :=
    ⟨hVA_c, hseps1, htorsos1⟩
  have hHptr_ge : I.hPtr ≤ I.hPtr + sp + spH0 := by wr_omega
  have hHptr_le : I.hPtr + sp + spH0 ≤ I.hPtr + 150 * (I.d + I.sumI) + 250 * I.k * I.d := by wr_omega
  sep_run
  unfold tubrRefineBigCost; dsimp only [rE]; rw [heiRem, hSt0_tot]; wr_omega

/-- **Main Lemma 4.7, Phase C (`tubrPhaseBig`)**: instantiates `tubrPhaseSweep_meets` with
`tubrRefineBig`, establishing `TubrStageInv G k i S'` and `TubrSweepPoolPost` in
deterministic time `tubrPhaseBigCost |E(G)| i k r`. -/
theorem tubrPhaseBig_meets {w : ℕ} {p : Program}
    {f runBfsP scanTorsoP resetVMP refineBigP liftVertsP swapGMarkP replaceNodeP : ℕ}
    (hp : p.procs[f]? = some (tubrPhaseSweep runBfsP scanTorsoP resetVMP refineBigP
      liftVertsP swapGMarkP replaceNodeP))
    (hBfs : Meets w p runBfsP ((tubrRunBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 140))
    (hScan : Meets w p scanTorsoP ((tubrScanTorsoSpec w).withCost fun I _ =>
      70 * (I.S.nodeHalfEdges I.t).length + 90 * torsoRemInc I.S I.t 0 + 160))
    (hRst : Meets w p resetVMP ((tubrResetVMarkSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 60))
    (hRef : Meets w p refineBigP ((tubrRefineOneSpec w SmallTorsoOK BigTorsoOK
      tubrWorkAssn (TubrBigExtra w) (fun _ => 0) chipH).withCost fun I _ =>
        tubrRefineBigCost I.i I.r I.k I.d I.sumI I.nV))
    (hLift : Meets w p liftVertsP ((tubrLiftVertsSafeSpec w).withCost fun I _ =>
      60 * I.St.vNext + 60 * I.St.adhNext + 160))
    (hSwap : Meets w p swapGMarkP ((tubrSwapGMarkSpec w).withCost fun _ _ => 30))
    (hRep : Meets w p replaceNodeP ((sbdReplaceNodeSpec w).withCost fun I _ =>
      replaceNodeWork I.S I.St)) :
    Meets w p f ((tubrPhaseSweepSpec w SmallTorsoOK BigTorsoOK
      tubrWorkAssn (TubrBigExtra w) (fun _ => 0) chipH).withCost fun I _ =>
        tubrPhaseBigCost I.G.edges.card I.i I.k I.r) := by
  unfold tubrPhaseBigCost
  exact tubrPhaseSweep_meets
    (P_old := SmallTorsoOK) (P_new := BigTorsoOK)
    (workAssn := tubrWorkAssn) (extraPre := TubrBigExtra w)
    (sIVal := fun _ => 0) (hIVal := chipH)
    (unitCost := tubrPhaseBigUnit)
    (refineCost := fun i k r d sumI nV => tubrRefineBigCost i r k d sumI nV)
    (fun _ _ {_ _ _ _} _ _ _ _ {_ _ _ _} φ => smallTorsoOK_iso_iff φ)
    (fun _ _ {_ _ _ _} _ _ _ _ {_ _ _ _} φ h => bigTorsoOK_iso φ h)
    (fun _ _ {_ _} _ _ _ hH => Or.inl hH)
    (fun i k r => by unfold tubrPhaseBigUnit; wr_omega)
    (fun _ _ hik hd3 hnV hsz hVN hAN hRepW => phaseBig_step_cost_arith hd3 hnV hsz hik hVN hAN hRepW)
    hp hBfs hScan hRst hRef hLift hSwap hRep

end MinorDecomp
