module

public import MinorDecomp.Lean.TubrAlgoPhaseSweep
public import MinorDecomp.Lean.TubrAlgoMult
import MinorDecomp.Wram.FastArithHook

/-!
# Main Lemma 4.7 — Phase A (`tubrRefineMult` and `tubrPhaseMult`)

Instantiates the unified sweep `tubrPhaseSweep` (`MinorDecomp.Lean.TubrAlgoPhaseSweep`) for
Phase A of each iteration `i ∈ {1, …, k}` of **Korhonen, Main Lemma 4.7**
(`the:highlevel:tunbrtounbr`):

- `tubrRefineMult`: loop-free single-torso refiner allocating a fresh local trivial star via
  `sbdInit` + `tubrPopulateTriv` and decomposing multiplicity-`3`-violators via `tubrMult`
  (Korhonen, Lemma 13.10), using slots `9..23` of `tubrWorkAssn`.
- `tubrPhaseMult_meets`: instantiation of `tubrPhaseSweep_meets` with `tubrRefineMult`,
  establishing `TubrAfterMultInv G k i S'` and `TubrSweepPoolPost` in deterministic time
  `tubrPhaseMultCost |E(G)| k r = O((k² + r) · (k + r) · |E(G)| + 1)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Finset HGraph

@[irreducible] private def rmFrame (A : Assn) : Assn := A
private lemma rmFrame_eq (A : Assn) : rmFrame A = A := by unfold rmFrame; rfl

/-! ## Single-torso refiner `tubrRefineMult` -/

/-- Single-torso Phase A refiner: allocates a local trivial star for torso `t` in the tank and
runs `tubrMult` (Lemma 13.10) using slots `9..23` of `[sc, sc + 48 * slot)`. -/
wram_def tubrRefineMult (sbdInitP popTrivP multP : ℕ)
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
  ohP := sc + 23 * slot
  u := multP(stDescP, d, nV, k,
    sc + 10 * slot, sc + 11 * slot, sc + 12 * slot, sc + 13 * slot,
    sc + 14 * slot, sc + 15 * slot, sc + 16 * slot,
    sc + 17 * slot, sc + 18 * slot, sc + 19 * slot,
    sc + 20 * slot, sc + 21 * slot, sc + 22 * slot,
    ohP, ohP + 2, ohP + 4)
  return hPtr
}

/-! ## Cost definitions, torso predicates, and extra preconditions -/

/-- Per-unit torso-size cost coefficient for Phase A (`tubrPhaseMult`). -/
def tubrPhaseMultUnit (k r : ℕ) : ℕ :=
  60 * k * k + 900 * k + 1800 * (max r k + 1) + 22000

/-- Explicit deterministic time bound for Phase A:
`O((k² + r) · (k + r) · |E(G)| + 1)`. -/
def tubrPhaseMultCost (mE k r : ℕ) : ℕ :=
  tubrPhaseMultUnit k r * (3 * (max r k + 1) * mE) + 1200 * mE + 500

/-- Per-torso work bound of `tubrRefineMult`. -/
def tubrRefineMultCost (k d sumI nV : ℕ) : ℕ :=
  500 + (620 * d + 360 * sumI + 45 * nV + 650) +
    ((60 * k * k + 340 * k + 6300) * d + (90 * k + 90) * nV + 1700 * sumI + 330 * k + 2500) + 160

/-- Extra preconditions required by Phase A (`tubrRefineMult` / `tubrPhaseMult`). -/
def TubrMultExtra (w : ℕ) (G : HGraph ℕ ℕ) (k _i r _sc slot : ℕ) : Prop :=
  6 ≤ slot ∧
  3 * G.edges.card * k ≤ slot ∧
  6 * (max r k + 1) * G.edges.card ≤ slot ∧
  3 * (max r k + 1) * G.edges.card + 1 ≤ slot ∧
  3 * G.edges.card * k + 2 < 2 ^ w

/-- Torso property before Phase A (`TubrStageInv G k (i - 1)`). -/
def StageTorsoOK (k i : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (H : HGraph V E) : Prop :=
  H.verts.card ≤ 6 * chipH k ∨
    (H.IsTangleUnbreakable k ∧
      ∀ p, 1 ≤ p → p < i → ∀ D, ¬ H.IsChip (chipS p) (chipH p) p D)

/-- Torso property established by Phase A (`TubrAfterMultInv G k i`). -/
def MultTorsoOK (k i : ℕ) {V E : Type} [DecidableEq V] [DecidableEq E]
    (H : HGraph V E) : Prop :=
  H.verts.card ≤ 6 * chipH k ∨
    (H.IsTangleUnbreakable k ∧ H.multiplicity ≤ 3 ∧
      ∀ p, 1 ≤ p → p < i → ∀ D, ¬ H.IsChip (chipS p) (chipH p) p D)

lemma stageTorsoOK_iso_iff {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) : StageTorsoOK k i H₁ ↔ StageTorsoOK k i H₂ := by
  constructor
  · rintro (hle | ⟨ht, hno⟩)
    · exact Or.inl (by rw [φ.card_verts_eq]; exact hle)
    · exact Or.inr ⟨φ.isTangleUnbreakable_iff.mpr ht, fun p hp1 hpi =>
        φ.no_chip_iff.mpr (hno p hp1 hpi)⟩
  · rintro (hle | ⟨ht, hno⟩)
    · exact Or.inl (by rw [← φ.card_verts_eq]; exact hle)
    · exact Or.inr ⟨φ.isTangleUnbreakable_iff.mp ht, fun p hp1 hpi =>
        φ.no_chip_iff.mp (hno p hp1 hpi)⟩

lemma multTorsoOK_iso {k i : ℕ}
    {V₁ E₁ V₂ E₂ : Type} [DecidableEq V₁] [DecidableEq E₁] [DecidableEq V₂] [DecidableEq E₂]
    {H₁ : HGraph V₁ E₁} {H₂ : HGraph V₂ E₂} {fV : V₁ → V₂} {fE : E₁ → E₂}
    (φ : HGraphIso H₁ H₂ fV fE) (h : MultTorsoOK k i H₁) : MultTorsoOK k i H₂ := by
  rcases h with hle | ⟨ht, hm, hno⟩
  · exact Or.inl (by rw [φ.card_verts_eq]; exact hle)
  · exact Or.inr ⟨φ.isTangleUnbreakable_iff.mpr ht, by rw [φ.multiplicity_eq]; exact hm,
      fun p hp1 hpi => φ.no_chip_iff.mpr (hno p hp1 hpi)⟩

/-! ## Block splitting/merging helpers for slots `9..23` -/

lemma tubr_slot_addr_lt {sc slot j n w : ℕ}
    (h48 : sc + 48 * slot < 2 ^ w) (hj : j ≤ 47) (hn : n ≤ slot) : sc + j * slot + n < 2 ^ w := by
  have : j * slot + slot ≤ 48 * slot := by
    calc j * slot + slot = (j + 1) * slot := by ring
      _ ≤ 48 * slot := Nat.mul_le_mul_right slot (by wr_omega)
  wr_omega

lemma tubr_slot_eval_ok {sc slot w : ℕ} (h48 : sc + 48 * slot < 2 ^ w) (h48w : 48 < 2 ^ w)
    {j : ℕ} (hj : j ≤ 47) : j < 2 ^ w ∧ j * slot < 2 ^ w ∧ sc + j * slot < 2 ^ w := by
  have hm : j * slot ≤ 48 * slot := Nat.mul_le_mul_right slot (by wr_omega)
  exact ⟨by wr_omega, by wr_omega, by wr_omega⟩

lemma tubr_slot_off_ok {sc slot w j maxOff off k : ℕ} (h48 : sc + 48 * slot < 2 ^ w)
    (hj : j ≤ 47) (hmax : maxOff ≤ slot) (h : off + k ≤ maxOff) :
    off < 2 ^ w ∧ sc + j * slot + off < 2 ^ w ∧ sc + j * slot + off + k < 2 ^ w := by
  have h1 := tubr_slot_addr_lt h48 hj (by wr_omega : off + k ≤ slot)
  exact ⟨by wr_omega, by wr_omega, by wr_omega⟩

private lemma mult_work_split_lv (sc slot mE k : ℕ) :
    tubrWorkAssn sc slot mE k =
      Assn.block (sc + 9 * slot) slot *
      Assn.block (sc + 10 * slot) (14 * slot) *
      rmFrame (Assn.list (sc + 1 * slot) (List.replicate (12 * mE) 0) *
        Assn.list (sc + 2 * slot) (List.replicate (chipH k + 2) 0) *
        Assn.list (sc + 3 * slot) (List.replicate (3 * mE) 0) *
        Assn.block (sc + 24 * slot) (24 * slot)) := by
  unfold tubrWorkAssn rmFrame
  have h1 := tubr_blk_split_slots sc slot 9 1 38
  have h2 := tubr_blk_split_slots sc slot 10 14 24
  simp only [Nat.one_mul] at h1
  rw [show (39 : ℕ) * slot = (1 + 38) * slot from rfl, h1,
      show (38 : ℕ) * slot = (14 + 24) * slot from rfl, h2]
  ac_rfl

private lemma mult_slots14_split {sc slot : ℕ} (h6 : 6 ≤ slot) :
    Assn.block (sc + 10 * slot) (14 * slot) =
      Assn.block (sc + 10 * slot) slot * Assn.block (sc + 11 * slot) slot *
      Assn.block (sc + 12 * slot) slot * Assn.block (sc + 13 * slot) slot *
      Assn.block (sc + 14 * slot) slot * Assn.block (sc + 15 * slot) slot *
      Assn.block (sc + 16 * slot) slot * Assn.block (sc + 17 * slot) slot *
      Assn.block (sc + 18 * slot) slot * Assn.block (sc + 19 * slot) slot *
      Assn.block (sc + 20 * slot) slot * Assn.block (sc + 21 * slot) slot *
      Assn.block (sc + 22 * slot) slot *
      Assn.block (sc + 23 * slot) 2 * Assn.block (sc + 23 * slot + 2) 2 *
      Assn.block (sc + 23 * slot + 4) 2 * Assn.block (sc + 23 * slot + 6) (slot - 6) := by
  have hs : ∀ j n : ℕ, Assn.block (sc + j * slot) ((n + 1) * slot) =
      Assn.block (sc + j * slot) slot * Assn.block (sc + (j + 1) * slot) (n * slot) := fun j n => by
    have := tubr_blk_split_slots sc slot j 1 n
    simpa [Nat.one_mul, Nat.add_comm] using this
  have h6s : Assn.block (sc + 23 * slot) 6 =
      Assn.block (sc + 23 * slot) 2 * Assn.block (sc + 23 * slot + 2) 2 *
      Assn.block (sc + 23 * slot + 4) 2 := by
    rw [show (6 : ℕ) = 2 + 4 from rfl, Assn.block_add,
        show (4 : ℕ) = 2 + 2 from rfl, Assn.block_add, Nat.add_assoc]; ac_rfl
  rw [show (14 : ℕ) * slot = (13 + 1) * slot from rfl, hs 10 13,
      show (13 : ℕ) * slot = (12 + 1) * slot from rfl, hs 11 12,
      show (12 : ℕ) * slot = (11 + 1) * slot from rfl, hs 12 11,
      show (11 : ℕ) * slot = (10 + 1) * slot from rfl, hs 13 10,
      show (10 : ℕ) * slot = (9 + 1) * slot from rfl, hs 14 9,
      show (9 : ℕ) * slot = (8 + 1) * slot from rfl, hs 15 8,
      show (8 : ℕ) * slot = (7 + 1) * slot from rfl, hs 16 7,
      show (7 : ℕ) * slot = (6 + 1) * slot from rfl, hs 17 6,
      show (6 : ℕ) * slot = (5 + 1) * slot from rfl, hs 18 5,
      show (5 : ℕ) * slot = (4 + 1) * slot from rfl, hs 19 4,
      show (4 : ℕ) * slot = (3 + 1) * slot from rfl, hs 20 3,
      show (3 : ℕ) * slot = (2 + 1) * slot from rfl, hs 21 2,
      show (2 : ℕ) * slot = (1 + 1) * slot from rfl, hs 22 1,
      Nat.one_mul]
  have h23 : Assn.block (sc + 23 * slot) slot =
      Assn.block (sc + 23 * slot) 2 * Assn.block (sc + 23 * slot + 2) 2 *
      Assn.block (sc + 23 * slot + 4) 2 * Assn.block (sc + 23 * slot + 6) (slot - 6) := by
    rw [tubr_blk_split_prefix h6, h6s]
  simp only [Nat.reduceAdd]
  rw [h23]; ac_rfl

private lemma mult_slots14_merge {sc slot : ℕ} (h6 : 6 ≤ slot)
    {keys elig ord ordTmp cnt off edges nodeOut vOut bdOut gBdOut touched mapOut : List ℕ}
    {a0 a1 b0 b1 c0 c1 : ℕ}
    (hk : keys.length = slot) (he : elig.length = slot) (ho : ord.length = slot)
    (hot : ordTmp.length = slot) (hc : cnt.length = slot) (hof : off.length = slot)
    (hed : edges.length = slot) (hno : nodeOut.length = slot) (hv : vOut.length = slot)
    (hb : bdOut.length = slot) (hgb : gBdOut.length = slot) (htc : touched.length = slot)
    (hmo : mapOut.length = slot) :
    tubrMultSortAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 12 * slot) (sc + 13 * slot)
      (sc + 14 * slot) (sc + 15 * slot) (sc + 16 * slot)
      keys elig ord ordTmp cnt off edges *
    tubrMultSplitAssn (sc + 17 * slot) (sc + 18 * slot) (sc + 19 * slot) (sc + 20 * slot)
      (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 23 * slot + 2) (sc + 23 * slot + 4)
      nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 *
    Assn.block (sc + 23 * slot + 6) (slot - 6) ≤
    Assn.block (sc + 10 * slot) (14 * slot) := by
  rw [mult_slots14_split h6]
  have hre :
      tubrMultSortAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 12 * slot) (sc + 13 * slot)
        (sc + 14 * slot) (sc + 15 * slot) (sc + 16 * slot)
        keys elig ord ordTmp cnt off edges *
      tubrMultSplitAssn (sc + 17 * slot) (sc + 18 * slot) (sc + 19 * slot) (sc + 20 * slot)
        (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 23 * slot + 2) (sc + 23 * slot + 4)
        nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 *
      Assn.block (sc + 23 * slot + 6) (slot - 6) =
      Assn.list (sc + 10 * slot) keys * Assn.list (sc + 11 * slot) elig *
      Assn.list (sc + 12 * slot) ord * Assn.list (sc + 13 * slot) ordTmp *
      Assn.list (sc + 14 * slot) cnt * Assn.list (sc + 15 * slot) off *
      Assn.list (sc + 16 * slot) edges * Assn.list (sc + 17 * slot) nodeOut *
      Assn.list (sc + 18 * slot) vOut * Assn.list (sc + 19 * slot) bdOut *
      Assn.list (sc + 20 * slot) gBdOut * Assn.list (sc + 21 * slot) touched *
      Assn.list (sc + 22 * slot) mapOut *
      ((sc + 23 * slot ↦ a0) * (sc + 23 * slot + 1 ↦ a1)) *
      ((sc + 23 * slot + 2 ↦ b0) * (sc + 23 * slot + 2 + 1 ↦ b1)) *
      ((sc + 23 * slot + 4 ↦ c0) * (sc + 23 * slot + 4 + 1 ↦ c1)) *
      Assn.block (sc + 23 * slot + 6) (slot - 6) := by
    unfold tubrMultSortAssn tubrMultSplitAssn; ac_rfl
  rw [hre]
  refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.list_le_block hk) (Assn.list_le_block he)) (Assn.list_le_block ho))
      (Assn.list_le_block hot)) (Assn.list_le_block hc)) (Assn.list_le_block hof))
      (Assn.list_le_block hed)) (Assn.list_le_block hno)) (Assn.list_le_block hv))
      (Assn.list_le_block hb)) (Assn.list_le_block hgb)) (Assn.list_le_block htc))
      (Assn.list_le_block hmo)) tubr_pts2_le_block) tubr_pts2_le_block) tubr_pts2_le_block) le_rfl

private lemma se_open_mult_slots {w : ℕ} {p : Program} {names : List String} {l : List ℕ} {c : ℤ}
    {sc slot : ℕ} {Hs : List Assn} (k : ℕ) (hk : Hs[k]? = some (Assn.block (sc + 10 * slot) (14 * slot)))
    (h6 : 6 ≤ slot) {s : Stmt} {Q : Outcome → Regs → Assn}
    (h : ∀ keys elig ord ordTmp cnt off edges nodeOut vOut bdOut gBdOut touched mapOut : List ℕ,
      ∀ a0 a1 b0 b1 c0 c1 : ℕ,
      keys.length = slot → elig.length = slot → ord.length = slot → ordTmp.length = slot →
      cnt.length = slot → off.length = slot → edges.length = slot → nodeOut.length = slot →
      vOut.length = slot → bdOut.length = slot → gBdOut.length = slot → touched.length = slot →
      mapOut.length = slot →
      SE w p names l c (Hs.set k
        (tubrMultSortAssn (sc + 10 * slot) (sc + 11 * slot) (sc + 12 * slot) (sc + 13 * slot)
          (sc + 14 * slot) (sc + 15 * slot) (sc + 16 * slot)
          keys elig ord ordTmp cnt off edges *
         tubrMultSplitAssn (sc + 17 * slot) (sc + 18 * slot) (sc + 19 * slot) (sc + 20 * slot)
          (sc + 21 * slot) (sc + 22 * slot) (sc + 23 * slot) (sc + 23 * slot + 2) (sc + 23 * slot + 4)
          nodeOut vOut bdOut gBdOut touched mapOut a0 a1 b0 b1 c0 c1 *
         Assn.block (sc + 23 * slot + 6) (slot - 6))) s Q) :
    SE w p names l c Hs s Q := by
  obtain ⟨hk_lt, hval⟩ := List.getElem?_eq_some_iff.mp hk
  have hHs : Hs = Hs.take k ++ Assn.block (sc + 10 * slot) (14 * slot) :: Hs.drop (k + 1) := by
    rw [← hval, ← List.drop_eq_getElem_cons hk_lt, List.take_append_drop]
  have hset : ∀ A, Hs.set k A = Hs.take k ++ A :: Hs.drop (k + 1) := fun A => by
    simp [List.set_eq_take_append_cons_drop, hk_lt]
  have hsplit : SE w p names l c (
      Assn.block (sc + 10 * slot) slot :: Assn.block (sc + 11 * slot) slot ::
      Assn.block (sc + 12 * slot) slot :: Assn.block (sc + 13 * slot) slot ::
      Assn.block (sc + 14 * slot) slot :: Assn.block (sc + 15 * slot) slot ::
      Assn.block (sc + 16 * slot) slot :: Assn.block (sc + 17 * slot) slot ::
      Assn.block (sc + 18 * slot) slot :: Assn.block (sc + 19 * slot) slot ::
      Assn.block (sc + 20 * slot) slot :: Assn.block (sc + 21 * slot) slot ::
      Assn.block (sc + 22 * slot) slot ::
      Assn.block (sc + 23 * slot) 2 :: Assn.block (sc + 23 * slot + 2) 2 ::
      Assn.block (sc + 23 * slot + 4) 2 :: Assn.block (sc + 23 * slot + 6) (slot - 6) ::
      (Hs.take k ++ Hs.drop (k + 1))) s Q → SE w p names l c Hs s Q := by
    intro h'
    rw [hHs]; unfold SE at h' ⊢
    refine Tri.mono_pre h' fun ρ => ?_
    simp only [List.prod_append, List.prod_cons, mult_slots14_split h6]
    exact le_of_eq (by ac_rfl)
  apply hsplit
  refine se_open_block (pre := []) fun keys hkeys => ?_
  refine se_open_block (pre := [_]) fun elig helig => ?_
  refine se_open_block (pre := [_, _]) fun ord hord => ?_
  refine se_open_block (pre := [_, _, _]) fun ordTmp hordTmp => ?_
  refine se_open_block (pre := [_, _, _, _]) fun cnt hcnt => ?_
  refine se_open_block (pre := [_, _, _, _, _]) fun off hoff => ?_
  refine se_open_block (pre := [_, _, _, _, _, _]) fun edges hedges => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _]) fun nodeOut hno => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _]) fun vOut hv => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _]) fun bdOut hb => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _]) fun gBdOut hgb => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _]) fun touched htc => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _]) fun mapOut hmo => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _]) fun lA hlA => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lB hlB => ?_
  refine se_open_block (pre := [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]) fun lC hlC => ?_
  rcases lA with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at hlA
  rcases lB with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> simp at hlB
  rcases lC with _ | ⟨c0, _ | ⟨c1, _ | _⟩⟩ <;> simp at hlC
  have hgoal := h keys elig ord ordTmp cnt off edges nodeOut vOut bdOut gBdOut touched mapOut
    a0 a1 b0 b1 c0 c1 hkeys helig hord hordTmp hcnt hoff hedges hno hv hb hgb htc hmo
  rw [hset] at hgoal
  unfold SE at hgoal ⊢
  refine Tri.mono_pre hgoal fun ρ => ?_
  simp only [List.prod_append, List.prod_cons, List.prod_nil, tubrMultSortAssn, tubrMultSplitAssn,
    Assn.list, mul_one]
  exact le_of_eq (by ac_rfl)

/-! ## Pure arithmetic helpers -/

private lemma phaseMult_sbdSpace_le {d nV sumI : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) :
    sbdSpace (2 * d + 1) (2 * d + 1) (1 + 2 * sumI) (nV + 2 * sumI) (4 * d) (1 + 4 * sumI) nV ≤
      150 * (d + sumI) := by
  unfold sbdSpace hgSpace; wr_omega

private lemma pm_st0_bounds {d nV sumI w nodeNext teNext adhNext vNext edgeNext numEdges incNext totalInc nSz0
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
    nSz0 + totalInc + 2 < 2 ^ w ∧ d + 2 * totalInc + 2 < 2 ^ w ∧ nV + 2 < 2 ^ w := by
  wr_omega

private lemma phaseMult_step_cost_arith {d nV sumI sz k r stVN stAN repW : ℕ}
    (hd3 : 3 ≤ d) (hnV : nV ≤ sumI) (hsz : d + sumI = sz)
    (hVN : stVN ≤ nV + 2 * sumI + 2 * (d * k)) (hAN : stAN ≤ 1 + 2 * sumI + d * k)
    (hRep : repW ≤ 50 * (nV + 2 * sumI + 2 * (d * k)) + 600 * (2 * d + 1) * max r k + 500 * sz + 4200 * d + 3000) :
    (70 * d + 90 * sumI + 160) + tubrRefineMultCost k d sumI nV +
      (60 * stVN + 60 * stAN + 160) + 30 + repW + 350 ≤
    tubrPhaseMultUnit k r * sz := by
  unfold tubrRefineMultCost tubrPhaseMultUnit
  have h1 : 60 * k * k * d ≤ 60 * k * k * sz := Nat.mul_le_mul_left _ (by wr_omega)
  have h2 : 340 * k * d + 90 * k * nV + 330 * k + 280 * (d * k) ≤ 900 * k * sz := by
    have ha : 90 * k * nV ≤ 90 * k * sumI := Nat.mul_le_mul_left (90 * k) hnV
    have hb : 330 * k ≤ 110 * k * d := by
      calc 330 * k = 110 * k * 3 := by ring
        _ ≤ 110 * k * d := Nat.mul_le_mul_left _ hd3
    have hc : 730 * k * d + 90 * k * sumI ≤ 900 * k * sz := by
      have : 900 * k * sz = 900 * k * d + 900 * k * sumI := by rw [← hsz, Nat.mul_add]
      have hd' : 730 * k * d ≤ 900 * k * d := Nat.mul_le_mul_right d (by wr_omega)
      have hs' : 90 * k * sumI ≤ 900 * k * sumI := Nat.mul_le_mul_right sumI (by wr_omega)
      wr_omega
    have hmul : 340 * k * d + 110 * k * d + 280 * (d * k) = 730 * k * d := by ring
    wr_omega
  have h3 : 600 * (2 * d + 1) * max r k ≤ 1800 * (max r k + 1) * sz := by
    have ha : 2 * d + 1 ≤ 3 * sz := by wr_omega
    calc 600 * (2 * d + 1) * max r k
        ≤ 600 * (3 * sz) * (max r k + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left 600 ha) (Nat.le_succ _)
      _ = 1800 * (max r k + 1) * sz := by ring
  have h4 : (60 * k * k + 900 * k + 1800 * (max r k + 1) + 22000) * sz =
      60 * k * k * sz + 900 * k * sz + 1800 * (max r k + 1) * sz + 22000 * sz := by ring
  have h5 : (60 * k * k + 340 * k + 6300) * d = 60 * k * k * d + 340 * k * d + 6300 * d := by ring
  have h6 : (90 * k + 90) * nV = 90 * k * nV + 90 * nV := by ring
  wr_omega

/-! ## Verification of `tubrRefineMult` and `tubrPhaseMult` -/

set_option maxHeartbeats 600000 in
/-- Verification of the loop-free single-torso Phase A refiner `tubrRefineMult`. -/
theorem tubrRefineMult_meets {w : ℕ} {p : Program} {f sbdInitP popTrivP multP : ℕ}
    (hp : p.procs[f]? = some (tubrRefineMult sbdInitP popTrivP multP))
    (hInit : Meets w p sbdInitP ((sbdInitSpec w).withCost fun _ _ => 500))
    (hPop : Meets w p popTrivP ((tubrPopulateTrivSpec w).withCost fun I _ =>
      620 * I.d + 360 * edgeIdsRemInc (I.S.torsoHGraph I.t) I.edgeIds 0 I.d + 45 * I.nV + 650))
    (hMult : Meets w p multP ((tubrMultSpec w).withCost fun I _ =>
      (60 * I.k * I.k + 340 * I.k + 6300) * I.d + (90 * I.k + 90) * I.nV +
        1700 * I.St0.hg.totalInc + 330 * I.k + 2500)) :
    Meets w p f ((tubrRefineOneSpec w StageTorsoOK MultTorsoOK
      tubrWorkAssn (TubrMultExtra w) (fun _ => 0) (fun _ => 0)).withCost fun I _ =>
        tubrRefineMultCost I.k I.d I.sumI I.nV) := by
  sep_enter I with hOk
  obtain ⟨h6_sl, hdk_sl, h6m_sl, h3m1_sl, hwDK⟩ := hOk.hextra
  have hsz_eq : I.d + I.sumI = I.SC.nSize.getD I.t 0 := by have := hOk.hsum_eq; have := hOk.hsz_ge_d; wr_omega
  have hsz4_w : 4 * (I.d + I.sumI) + 10 < 2 ^ w := by
    have h1 := hOk.hsz_le_3m; have h2 := hOk.hwSz
    have h4 : 4 * (3 * (max I.r I.k + 1) * I.G.edges.card) = 12 * (max I.r I.k + 1) * I.G.edges.card := by ring
    wr_omega
  have hslot_le : I.sc + 48 * I.slot < 2 ^ w := hOk.hwSc
  have hcN_w : 2 * I.d + 1 < 2 ^ w := by wr_omega
  have hcA_w : 1 + 2 * I.sumI < 2 ^ w := by wr_omega
  have hcV_w : I.nV + 2 * I.sumI < 2 ^ w := by have := hOk.hnV_le_sum; wr_omega
  have hcE_w : 4 * I.d < 2 ^ w := by wr_omega
  have hcI_w : 1 + 4 * I.sumI < 2 ^ w := by wr_omega
  have h1W : 1 < 2 ^ w := by have := hOk.hw28; wr_omega
  sep_apply (mult_work_split_lv I.sc I.slot I.G.edges.card I.k)
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Call `sbdInitP`
  wr_set sp := sbdSpace (2 * I.d + 1) (2 * I.d + 1) (1 + 2 * I.sumI) (I.nV + 2 * I.sumI) (4 * I.d) (1 + 4 * I.sumI) I.nV
  have hsp_le : sp ≤ 150 * (I.d + I.sumI) := phaseMult_sbdSpace_le hOk.hd3 hOk.hnV_le_sum
  have hsp_rem : sp ≤ I.tankRem := hsp_le.trans (by have := hOk.htank; wr_omega)
  have htank_eq : I.tankRem = sp + (I.tankRem - sp) := by wr_omega
  have hsp_w : I.hPtr + sp < 2 ^ w := by have := hOk.hwTank; wr_omega
  have hw28 := hOk.hw28
  sep_apply (congrArg (Assn.tank I.hPtr) htank_eq)
  sep_step from (2 * I.d + 1, 2 * I.d + 1, 1 + 2 * I.sumI, I.nV + 2 * I.sumI, 4 * I.d, 1 + 4 * I.sumI, I.nV, I.tankRem - sp)
  have hhPtr_eq : hPtr = I.hPtr + sp := by assumption
  subst hhPtr_eq
  wr_set stL := mkSBDLayout I.hPtr (2 * I.d + 1) (2 * I.d + 1) (1 + 2 * I.sumI) (I.nV + 2 * I.sumI) (4 * I.d) (1 + 4 * I.sumI) I.nV
  have hstAd0 : stL.AddrsOk (emptySBDState (2 * I.d + 1) (2 * I.d + 1) (1 + 2 * I.sumI) (I.nV + 2 * I.sumI) (4 * I.d) (1 + 4 * I.sumI) I.nV) w :=
    mkSBDLayout_addrsOk hsp_w
  -- `lvBufP := sc + 9 * slot` and open `lvBuf` block
  sep_step
  refine se_open_block_at 3 rfl fun lv0 hlv0 => ?_
  dsimp only [List.set]
  -- Call `popTrivP`
  have ⟨hd_card, hsum_d, _⟩ := torso_d_and_sumInc hOk.hVA hOk.ht_deg
  dsimp only at hd_card hsum_d
  have hd_le_sl : I.d ≤ I.slot := by
    have : I.d ≤ 3 * (max I.r I.k + 1) * I.G.edges.card := by
      have := hOk.hsz_le_3m; wr_omega
    wr_omega
  have heiRem : edgeIdsRemInc (I.SC.torsoHGraph I.t) I.edgeIds 0 I.d = I.sumI := by
    rw [edgeIdsRemInc_zero_eq (by rw [hOk.hei_len]; exact hd_le_sl) hOk.hei_nd hOk.hei_set]
    have := hOk.hd_eq; wr_omega
  have hH_norm : (I.SC.torsoHGraph I.t).IsNormal :=
    ((SBDState.torsoHGraph_iso_toSBD_torso hOk.hVA hOk.ht_deg).isNormal_iff).mp
      (hOk.hVA.valid.toSBD.torso_isNormal hOk.ht_deg)
  let popIn : TubrPopIn := ⟨I.G, I.L, I.SC, I.t, I.vm, I.l2a, I.edgeIds, lv0, I.d, I.nV, stL,
    2 * I.d + 1, 2 * I.d + 1, 1 + 2 * I.sumI, I.nV + 2 * I.sumI, 4 * I.d, 1 + 4 * I.sumI, I.nV⟩
  have hPop_VA : popIn.S.ValidAdh popIn.G := hOk.hVA
  have hPop_cap : popIn.t < popIn.S.capN := hOk.ht_cap
  have hPop_act : popIn.S.nActive.getD popIn.t 0 = 1 := hOk.ht_act
  have hPop_int : popIn.S.nIsLeaf.getD popIn.t 0 = 0 := hOk.ht_int
  have hPop_Ad : popIn.L.AddrsOk popIn.S w := hOk.hAd
  have hPop_vm0 : popIn.S.hg.vMark = List.replicate popIn.S.hg.capV 0 := hOk.hvm0
  have hPop_vmL : popIn.vm.length = popIn.S.hg.capV := hOk.hvm_len
  have hPop_comp : VertCompaction (popIn.S.torsoHGraph popIn.t) popIn.nV popIn.l2a popIn.vm := hOk.hcomp
  have hPop_nd : (popIn.edgeIds.take popIn.d).Nodup := hOk.hei_nd
  have hPop_set : (popIn.edgeIds.take popIn.d).toFinset = (popIn.S.torsoHGraph popIn.t).edges := hOk.hei_set
  have hPop_d3 : 3 ≤ popIn.d := hOk.hd3
  have hPop_nV1 : 1 ≤ popIn.nV := by
    have := (chipH_bounds hOk.hk).1; have := hOk.hVbig; dsimp [popIn]; wr_omega
  have hPop_eiL : popIn.d ≤ popIn.edgeIds.length := by dsimp [popIn]; rw [hOk.hei_len]; exact hd_le_sl
  have hPop_cN : popIn.d + 1 ≤ popIn.capN := by dsimp [popIn]; wr_omega
  have hPop_cTE : popIn.d + 1 ≤ popIn.capTE := by dsimp [popIn]; wr_omega
  have hPop_cA : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capA := by
    dsimp [popIn]; rw [heiRem]; wr_omega
  have hPop_cV : popIn.nV ≤ popIn.capV := by dsimp [popIn]; have := hOk.hnV_le_sum; wr_omega
  have hPop_cVG : popIn.nV ≤ popIn.capVG := by dsimp [popIn]; wr_omega
  have hPop_cE : popIn.d ≤ popIn.capE := by dsimp [popIn]; wr_omega
  have hPop_cI : 1 + edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.capI := by
    dsimp [popIn]; rw [heiRem]; wr_omega
  have hPop_lvL : edgeIdsRemInc (popIn.S.torsoHGraph popIn.t) popIn.edgeIds 0 popIn.d ≤ popIn.lvBuf.length := by
    dsimp [popIn]; rw [heiRem, hlv0]; have := hOk.hsz_le_3m; wr_omega
  have hl2aP_w : I.sc + 5 * I.slot + popIn.l2a.length < 2 ^ w := by dsimp [popIn]; rw [hOk.hl2a_len]; wr_omega
  have heiP_w : I.sc + 6 * I.slot + popIn.edgeIds.length < 2 ^ w := by dsimp [popIn]; rw [hOk.hei_len]; wr_omega
  have hlvP_w : I.sc + 9 * I.slot + popIn.lvBuf.length < 2 ^ w := by dsimp [popIn]; rw [hlv0]; wr_omega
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
  have hSt0_capV : St0.hg.capV = I.nV + 2 * I.sumI := by assumption
  have hSt0_capE : St0.hg.capE = 4 * I.d := by assumption
  have hSt0_capI : St0.hg.capI = 1 + 4 * I.sumI := by assumption
  have hSt0_aN : St0.adhNext = 1 + I.sumI := by rwa [← heiRem]
  have hSt0_eN : St0.hg.edgeNext = I.d := by assumption
  have hSt0_num : St0.hg.numEdges = I.d := by assumption
  have hSt0_iN : St0.hg.incNext = 1 + I.sumI := by rwa [← heiRem]
  have hSt0_tot : St0.hg.totalInc = I.sumI := by rwa [← heiRem]
  have hSt0_deg : ∀ lv < I.nV + 2 * I.sumI, St0.hg.vDeg.getD lv 0 ≤ I.d := by assumption
  have hlv1_len : lv1.length = I.slot := (by assumption : lv1.length = lv0.length).trans hlv0
  have hSt0_Ad : stL.AddrsOk St0 w := by assumption
  sep_apply (Assn.list_le_block hlv1_len)
  -- `ohP := sc + 23 * slot` and open slots `10..23` in one shot!
  sep_step
  refine se_open_mult_slots 0 rfl h6_sl fun keys0 elig0 ord0 ordTmp0 cnt0 off0 edges0
      no0 vO0 bdO0 gbdO0 tc0 mo0 a0 a1 b0 b1 c0 c1
      hkeys0 helig0 hord0 hordTmp0 hcnt0 hoff0 hedges0 hno0 hvO0 hbdO0 hgbdO0 htc0 hmo0 => ?_
  dsimp only [List.set]
  -- Call `multP`
  let Gc := compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)
  let mIn : TubrMultIn := ⟨Gc, stL, St0, I.edgeIds.take I.d, I.d, I.nV, I.k,
    keys0, elig0, ord0, ordTmp0, cnt0, off0, edges0, no0, vO0, bdO0, gbdO0, tc0, mo0⟩
  have hm_eiL : (I.edgeIds.take I.d).length = I.d := by rw [List.length_take, Nat.min_eq_left hPop_eiL]
  have hm_verts : Gc.verts = Finset.range I.nV := hOk.hcomp.compact_verts
  have hm_noGeK : ∀ Y : Finset ℕ, I.k ≤ Y.card → Gc.classCount Y ≤ 1 := by
    apply classCount_le_one_of_no_multViolator_ge_k
    have hnoT := torso_no_multViolator_ge_k hOk.hVA.valid.toSBD hOk.hnorm hOk.hmult
      (fun x y hxy hx hy => (hOk.hseps x y hxy hx hy).1) hOk.ht_deg
    have hIso := hOk.hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hOk.hVA hOk.ht_deg)
    intro A hA e he
    have hAim := (hIso.isMultViolator_iff hA.1).mpr hA
    rw [← hIso.card_inc_eq (hA.1 he)]
    exact hnoT _ hAim _ (Finset.mem_image_of_mem _ he)
  have hSt0_nN : St0.nodeNext = I.d + 1 := by rw [hTriv0.nodeNext_eq, hm_eiL]
  have hSt0_teN : St0.teNext = I.d + 1 := by rw [hTriv0.teNext_eq, hm_eiL]
  have hSt0_vN : St0.vNext = I.nV := hTriv0.vNext_eq
  have hSt0_nSz0 : St0.nSize.getD 0 0 = I.d + I.sumI := by
    rw [hTriv0.nSize_root, hm_eiL]
    have hsumGc : ((List.range I.d).map fun j => (Gc.inc ((I.edgeIds.take I.d).getD j 0)).card).sum = I.sumI := by
      have h1 := hTriv0.structV.hg_valid.totalInc_eq
      rw [hTriv0.hg_edges, hm_eiL] at h1
      have h2 : ∑ e ∈ Finset.range I.d, (St0.hg.toHGraph.inc e).card =
          ((List.range I.d).map fun j => (Gc.inc ((I.edgeIds.take I.d).getD j 0)).card).sum := by
        rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
        exact Finset.sum_congr rfl fun j hj => by
          rw [hTriv0.hg_inc j (by rw [hm_eiL]; exact Finset.mem_range.mp hj)]
      dsimp only [Gc] at h2 ⊢; wr_omega
    dsimp only [Gc] at hsumGc; wr_omega
  have hm_keysL : I.d * I.k ≤ keys0.length := by rw [hkeys0]; exact (Nat.mul_le_mul_right I.k hOk.hd_le_3m).trans hdk_sl
  have hm_eligL : I.d ≤ elig0.length := by rw [helig0]; exact hd_le_sl
  have hm_ordL : I.d ≤ ord0.length := by rw [hord0]; exact hd_le_sl
  have hm_ordTL : I.d ≤ ordTmp0.length := by rw [hordTmp0]; exact hd_le_sl
  have hm_cntL : I.nV + 1 ≤ cnt0.length := by
    rw [hcnt0]; have := hOk.hnV_le_sum; have := hOk.hsz_le_3m; wr_omega
  have hm_offL : I.d + 1 ≤ off0.length := by rw [hoff0]; have := hOk.hsz_le_3m; wr_omega
  have hm_edL : I.d ≤ edges0.length := by rw [hedges0]; exact hd_le_sl
  have hm_noL : I.d ≤ no0.length := by rw [hno0]; exact hd_le_sl
  have hm_vOL : St0.hg.totalInc ≤ vO0.length := by rw [hSt0_tot, hvO0]; have := hOk.hsz_le_3m; wr_omega
  have hm_bdOL : St0.hg.totalInc ≤ bdO0.length := by rw [hSt0_tot, hbdO0]; have := hOk.hsz_le_3m; wr_omega
  have hm_gbdL : St0.hg.totalInc ≤ gbdO0.length := by rw [hSt0_tot, hgbdO0]; have := hOk.hsz_le_3m; wr_omega
  have hm_tcL : 2 * St0.hg.totalInc ≤ tc0.length := by
    rw [hSt0_tot, htc0]
    have h2s : 2 * I.sumI ≤ 6 * (max I.r I.k + 1) * I.G.edges.card := by
      have : 2 * (3 * (max I.r I.k + 1) * I.G.edges.card) = 6 * (max I.r I.k + 1) * I.G.edges.card := by ring
      have := hOk.hsz_le_3m; wr_omega
    wr_omega
  have hm_moL : I.d ≤ mo0.length := by rw [hmo0]; exact hd_le_sl
  have hm_dkW : I.d * I.k + 1 < 2 ^ w := by have := Nat.mul_le_mul_right I.k hOk.hd_le_3m; wr_omega
  have hm_kW : I.k + 1 < 2 ^ w := by
    have : I.k ≤ I.d * I.k := Nat.le_mul_of_pos_left I.k (by have := hOk.hd3; wr_omega); wr_omega
  have hm_degW : ∀ lv < St0.hg.capV, St0.hg.vDeg.getD lv 0 + 3 * I.d + 3 < 2 ^ w := fun lv hlv => by
    have := hSt0_deg lv (hSt0_capV ▸ hlv); wr_omega
  have hm_4W : 4 < 2 ^ w := by wr_omega
  have hm_hk : 1 ≤ I.k := hOk.hk
  obtain ⟨hm_cN, hm_cTE, hm_cA, hm_cV, hm_cE, hm_cI, hm_wN, hm_w2TE, hm_wA, hm_wV, hm_w2s,
    hm_wNum, hm_wTot, hm_wSz, hm_wDs, hm_wNV⟩ :=
    pm_st0_bounds hOk.hd3 hOk.hnV_le_sum hsz4_w
      hSt0_nN hSt0_teN hSt0_aN hSt0_vN hSt0_eN hSt0_num hSt0_iN hSt0_tot hSt0_nSz0
      hSt0_capN hSt0_capTE hSt0_capA hSt0_capV hSt0_capE hSt0_capI
  have h48w : 48 < 2 ^ w := by
    have : 48 * I.slot < 2 ^ w := by wr_omega
    have : 48 ≤ 48 * I.slot := Nat.le_mul_of_pos_right 48 (by wr_omega)
    wr_omega
  have hm_w10 : I.sc + 10 * I.slot + keys0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hkeys0])
  have hm_w11 : I.sc + 11 * I.slot + elig0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [helig0])
  have hm_w12 : I.sc + 12 * I.slot + ord0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hord0])
  have hm_w13 : I.sc + 13 * I.slot + ordTmp0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hordTmp0])
  have hm_w14 : I.sc + 14 * I.slot + cnt0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hcnt0])
  have hm_w15 : I.sc + 15 * I.slot + off0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hoff0])
  have hm_w16 : I.sc + 16 * I.slot + edges0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hedges0])
  have hm_w17 : I.sc + 17 * I.slot + no0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hno0])
  have hm_w18 : I.sc + 18 * I.slot + vO0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hvO0])
  have hm_w19 : I.sc + 19 * I.slot + bdO0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hbdO0])
  have hm_w20 : I.sc + 20 * I.slot + gbdO0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hgbdO0])
  have hm_w21 : I.sc + 21 * I.slot + tc0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [htc0])
  have hm_w22 : I.sc + 22 * I.slot + mo0.length < 2 ^ w := tubr_slot_addr_lt hslot_le (by decide) (by rw [hmo0])
  have ⟨_, _, hm_woh⟩ := tubr_slot_off_ok hslot_le (j := 23) (maxOff := 6) (off := 0) (k := 2) (by decide) h6_sl (by decide)
  have ⟨_, _, hm_wo2⟩ := tubr_slot_off_ok hslot_le (j := 23) (maxOff := 6) (off := 2) (k := 2) (by decide) h6_sl (by decide)
  have ⟨_, _, hm_wom2⟩ := tubr_slot_off_ok hslot_le (j := 23) (maxOff := 6) (off := 4) (k := 2) (by decide) h6_sl (by decide)
  have hm_woh' : I.sc + 23 * I.slot + 2 < 2 ^ w := by simpa using hm_woh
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
  sep_step from mIn
  dsimp only [mIn]
  wr_set St1 := St'
  have hMultP : TubrMultPost mIn St1 := by assumption
  have hSt1_Ad : stL.AddrsOk St1 w := by assumption
  -- Pack all 14 slots + lvBuf back into `tubrWorkAssn`!
  sep_apply (mult_slots14_merge h6_sl
    ((by assumption : keys'.length = keys0.length).trans hkeys0)
    ((by assumption : elig'.length = elig0.length).trans helig0)
    ((by assumption : ord'.length = ord0.length).trans hord0)
    ((by assumption : ordTmp'.length = ordTmp0.length).trans hordTmp0)
    ((by assumption : cnt'.length = cnt0.length).trans hcnt0)
    ((by assumption : off'.length = off0.length).trans hoff0)
    ((by assumption : edges'.length = edges0.length).trans hedges0)
    ((by assumption : nodeOut'.length = no0.length).trans hno0)
    ((by assumption : vOut'.length = vO0.length).trans hvO0)
    ((by assumption : bdOut'.length = bdO0.length).trans hbdO0)
    ((by assumption : gBdOut'.length = gbdO0.length).trans hgbdO0)
    ((by assumption : touched'.length = tc0.length).trans htc0)
    ((by assumption : mapOut'.length = mo0.length).trans hmo0))
  sep_apply (mult_work_split_lv I.sc I.slot I.G.edges.card I.k).symm
  -- Transfer `TubrMultPost` into `tubrRefineOneSpec` postcondition!
  have hIsoGc := hOk.hcomp.compactHGraph_iso.trans (SBDState.torsoHGraph_iso_toSBD_torso hOk.hVA hOk.ht_deg)
  have hPold_Gc : StageTorsoOK I.k I.i Gc := (stageTorsoOK_iso_iff hIsoGc).mpr hOk.hP_old
  have hGc_big : 6 * chipH I.k < Gc.verts.card := by
    rw [hm_verts, Finset.card_range]; exact hOk.hVbig
  have ⟨hGc_tubr, hGc_noChip⟩ : Gc.IsTangleUnbreakable I.k ∧
      ∀ p, 1 ≤ p → p < I.i → ∀ D, ¬ Gc.IsChip (chipS p) (chipH p) p D := by
    rcases hPold_Gc with hle | hok
    · wr_omega
    · exact hok
  have hVA_c : St1.ValidAdh Gc := hMultP.validAdh
  have hseps1 : ∀ x y : St1.ActiveNode, St1.activeTree.Adj x y →
      2 ≤ St1.activeTree.degree x → 2 ≤ St1.activeTree.degree y →
      (hVA_c.valid.toSBD.adh x y).card < I.k ∧ Gc.IsDoublyTriWellLinked (hVA_c.valid.toSBD.edgeSide x y) :=
    hMultP.seps
  have htorsos1 : ∀ z : St1.ActiveNode, 2 ≤ St1.activeTree.degree z →
      MultTorsoOK I.k I.i (hVA_c.valid.toSBD.torso z) := fun z hz => by
    rcases hMultP.torsos z hz with hlt | ⟨hm, hsm, hbg, htubr⟩
    · left; dsimp only [mIn] at hlt; have := (chipH_bounds hOk.hk).2; wr_omega
    · right
      refine ⟨htubr hGc_tubr, hm, fun p hp1 hpi D hD => ?_⟩
      rcases hD with hDsm | hDbg
      · exact hsm p hp1 (fun E hE => hGc_noChip p hp1 hpi E (Or.inl hE)) D hDsm
      · exact hbg p hp1 (fun E hE => hGc_noChip p hp1 hpi E (Or.inr hE)) D hDbg
  have hSt1_capVG : St1.capVG = I.nV := hMultP.caps.2.2.2.1.trans hSt0_capVG
  have hSt1_nN : St1.nodeNext ≤ 2 * I.d + 1 := by have := hMultP.nodeNext_le; dsimp [mIn] at this; wr_omega
  have hSt1_teN : St1.teNext ≤ 2 * I.d + 1 := by have := hMultP.teNext_le; dsimp [mIn] at this; wr_omega
  have hSt1_aN : St1.adhNext ≤ 1 + 2 * I.sumI + I.d * I.k := by
    have := hMultP.adhNext_le; dsimp [mIn] at this; rw [hSt0_aN, hSt0_tot] at this; wr_omega
  have hSt1_vN : St1.vNext ≤ I.nV + 2 * I.sumI + 2 * (I.d * I.k) := by
    have := hMultP.vNext_le; dsimp [mIn] at this; rw [hSt0_vN, hSt0_tot] at this; wr_omega
  have htank_sub : I.hPtr + sp - I.hPtr = sp := Nat.add_sub_cancel_left _ _
  sep_apply (congrArg (Assn.tank (I.hPtr + sp)) (by rw [htank_sub] : I.tankRem - sp = I.tankRem - (I.hPtr + sp - I.hPtr)))
  sep_apply (Assn.list_le_block hOk.hei_len)
  have hPostEx : ∃ hVA_c : St1.ValidAdh (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)),
      (∀ x y : St1.ActiveNode, St1.activeTree.Adj x y →
        2 ≤ St1.activeTree.degree x → 2 ≤ St1.activeTree.degree y →
        (hVA_c.valid.toSBD.adh x y).card < I.k ∧
          (compactHGraph (I.SC.torsoHGraph I.t) (fun av => I.vm.getD av 0 - 1)).IsDoublyTriWellLinked
            (hVA_c.valid.toSBD.edgeSide x y)) ∧
      (∀ z : St1.ActiveNode, 2 ≤ St1.activeTree.degree z → MultTorsoOK I.k I.i (hVA_c.valid.toSBD.torso z)) :=
    ⟨hVA_c, hseps1, htorsos1⟩
  have hHptr_le : I.hPtr + sp ≤ I.hPtr + 150 * (I.d + I.sumI) + 250 * I.k * I.d := by wr_omega
  sep_run
  unfold tubrRefineMultCost; rw [heiRem, hSt0_tot]; wr_omega

/-- **Main Lemma 4.7, Phase A (`tubrPhaseMult`)**: instantiates `tubrPhaseSweep_meets` with
`tubrRefineMult`, establishing `TubrAfterMultInv G k i S'` and `TubrSweepPoolPost` in
deterministic time `tubrPhaseMultCost |E(G)| k r`. -/
theorem tubrPhaseMult_meets {w : ℕ} {p : Program}
    {f runBfsP scanTorsoP resetVMP refineMultP liftVertsP swapGMarkP replaceNodeP : ℕ}
    (hp : p.procs[f]? = some (tubrPhaseSweep runBfsP scanTorsoP resetVMP refineMultP
      liftVertsP swapGMarkP replaceNodeP))
    (hBfs : Meets w p runBfsP ((tubrRunBfsSpec w).withCost fun x _ => 100 * x.2.2.1.bfsWork [] + 140))
    (hScan : Meets w p scanTorsoP ((tubrScanTorsoSpec w).withCost fun I _ =>
      70 * (I.S.nodeHalfEdges I.t).length + 90 * torsoRemInc I.S I.t 0 + 160))
    (hRst : Meets w p resetVMP ((tubrResetVMarkSpec w).withCost fun x _ => 40 * x.2.2.2.2.1 + 60))
    (hRef : Meets w p refineMultP ((tubrRefineOneSpec w StageTorsoOK MultTorsoOK
      tubrWorkAssn (TubrMultExtra w) (fun _ => 0) (fun _ => 0)).withCost fun I _ =>
        tubrRefineMultCost I.k I.d I.sumI I.nV))
    (hLift : Meets w p liftVertsP ((tubrLiftVertsSafeSpec w).withCost fun I _ =>
      60 * I.St.vNext + 60 * I.St.adhNext + 160))
    (hSwap : Meets w p swapGMarkP ((tubrSwapGMarkSpec w).withCost fun _ _ => 30))
    (hRep : Meets w p replaceNodeP ((sbdReplaceNodeSpec w).withCost fun I _ =>
      replaceNodeWork I.S I.St)) :
    Meets w p f ((tubrPhaseSweepSpec w StageTorsoOK MultTorsoOK
      tubrWorkAssn (TubrMultExtra w) (fun _ => 0) (fun _ => 0)).withCost fun I _ =>
        tubrPhaseMultCost I.G.edges.card I.k I.r) := by
  unfold tubrPhaseMultCost
  exact tubrPhaseSweep_meets
    (P_old := StageTorsoOK) (P_new := MultTorsoOK)
    (workAssn := tubrWorkAssn) (extraPre := TubrMultExtra w)
    (sIVal := fun _ => 0) (hIVal := fun _ => 0)
    (unitCost := fun _ k r => tubrPhaseMultUnit k r)
    (refineCost := fun _ k _ d sumI nV => tubrRefineMultCost k d sumI nV)
    (fun _ _ {_ _ _ _} _ _ _ _ {_ _ _ _} φ => stageTorsoOK_iso_iff φ)
    (fun _ _ {_ _ _ _} _ _ _ _ {_ _ _ _} φ h => multTorsoOK_iso φ h)
    (fun _ _ {_ _} _ _ _ hH => Or.inl hH)
    (fun _ k r => by unfold tubrPhaseMultUnit; wr_omega)
    (fun _ _ _ hd3 hnV hsz hVN hAN hRepW => phaseMult_step_cost_arith hd3 hnV hsz hVN hAN hRepW)
    hp hBfs hScan hRst hRef hLift hSwap hRep

end MinorDecomp
