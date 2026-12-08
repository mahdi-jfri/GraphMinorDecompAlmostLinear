module

public import MinorDecomp.Drivers.SplitSmallBranch
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Large-bag branch for Lemma 5.1 (`SplitBranches`)

Assembles the large centroid bag branch (`|B| > R`) of Lemma 5.1 from its verified stages:
1. `splitLargeStage2AB`: chains `splitLargeStage2A` and `splitLargeStage2B`, using
   `sm_Y_card_le` (`lemma_5_1_Y_card_le`) so `degB ≤ 6σ + 6 + 6R` is independent of `J`.
2. `splitLargeBranch`: chains `splitLargeStage1` and `splitLargeStage2AB`, merging all
   intermediate scratch into one contiguous block.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. `splitLargeStage2AB` and `splitLargeBranch`: large centroid bag branch (`|B| > R`) -/

/-- Stage 2A + Stage 2B wrapper: calls `splitLargeStage2A`, reads the 5-word `infoPtr` struct,
and calls `splitLargeStage2B`, merging all intermediate Stage 2A/2B scratch into one block. -/
wram_def splitLargeStage2AB (stage2AP stage2BP : ℕ)
    (jPtr, srPtr, srLen, σ, wtPtr, bPtr, bLen, xPtr, xLen, infoPtr, resPtr, surfEnd) {
  s2aEnd := stage2AP(jPtr, srPtr, srLen, σ, wtPtr, bPtr, bLen, xPtr, xLen, infoPtr, surfEnd)
  e0Len := mem[infoPtr]
  kPtr := mem[infoPtr + 1]
  kLen := mem[infoPtr + 2]
  dPtr := mem[infoPtr + 3]
  dLen := mem[infoPtr + 4]
  outEnd := stage2BP(jPtr, srPtr, σ, xPtr, xLen, surfEnd, e0Len, kPtr, kLen, dPtr, dLen, resPtr, s2aEnd)
  return outEnd
}

/-- Input bundle for `splitLargeStage2AB`. -/
structure SplitLargeStage2ABInput where
  H : Graph
  J : Graph
  X : List ℕ
  weights : List ℕ
  σ0 : ℕ
  q0 : ℕ
  R0 : ℕ
  D_lean : TreeDecomp
  owner : ℕ → Fin D_lean.k
  t₀ : Fin D_lean.k
  B : List ℕ
  W : LabelledWall
  A : List ℕ
  R_surf : SurfaceRendition
  s1SpMax : ℕ
  r : ℕ

/-- Upper bound on Stage 2A + 2B space for `splitLargeStage2AB`. -/
def splitS2ABSpaceMax (σ0 R0 s1SpMax N : ℕ) : ℕ :=
  let sp41Max := lemma61Space σ0 N s1SpMax s1SpMax s1SpMax
  let s2aSp := sp41Max + N + (6 * R0 + N) + 2 + splitHeavyCompSpace N N
  let degBMax := 6 * σ0 + 6 + 6 * R0
  let e0Max := lemma61E0Cap σ0 N s1SpMax s1SpMax
  let s2bSp := splitLargeStage2BSpace N N degBMax (6 * R0) e0Max N
  s2aSp + s2bSp

/-- Upper bound on Stage 2A + 2B cost for `splitLargeStage2AB`. -/
def splitS2ABCostMax (K41 Khc K51 σ0 R0 s1SpMax N : ℕ) : ℕ :=
  let sp41Max := lemma61Space σ0 N s1SpMax s1SpMax s1SpMax
  let l61CostMax := (σ0 + 1) * (σ0 + 1) * (N + s1SpMax + 1) * (Nat.log 2 (N + 1) + 1)
  let s2aCost := K41 * l61CostMax + Khc * (N + 6 * R0 + 1) + sp41Max +
    splitHeavyCompSpace N N + 25 * (Nat.clog 2 N + 1) + 700
  let degBMax := 6 * σ0 + 6 + 6 * R0
  let e0Max := lemma61E0Cap σ0 N s1SpMax s1SpMax
  let mCap2B := torsoCandCap N degBMax (6 * R0)
  let s2bCost := K51 * ((degBMax + 1) * (N + 1) + (6 * R0) * (6 * R0) + e0Max + s1SpMax +
      (6 * R0 + 3 * σ0 + 3) + 1) + lemma71Space N N degBMax (6 * R0) e0Max +
    34 * mCap2B + 34 * N + 17 * e0Max + 400
  s2aCost + s2bCost + 300

/-- Specification of `splitLargeStage2AB`. -/
def splitLargeStage2ABSpec (w : ℕ) : Spec SplitLargeStage2ABInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ) (infoPtr : ℕ) (resPtr : ℕ) (surfEnd : ℕ),
      let bud2 := splitS2ABSpaceMax s.σ0 s.R0 s.s1SpMax s.J.size
      ⌜args = [jPtr, srPtr, (surfaceWords s.A s.R_surf).length, s.σ0, wtPtr, bPtr, s.B.length,
          xPtr, s.X.length, infoPtr, resPtr, surfEnd] ∧
        s.R0 = splitR s.σ0 s.q0 ∧ s.J.IsValid ∧ 1 ≤ s.J.n ∧
        10 ≤ s.σ0 ∧ 3 * s.σ0 + 5 ≤ s.q0 ∧
        s.X.toFinset ⊆ Finset.range s.J.n ∧ s.X.length ≤ 6 * s.R0 ∧
        s.weights.length = s.J.n ∧ s.weights.sum < 2 ^ w ∧
        s.D_lean.IsLean s.J (splitH s.σ0 s.q0) ∧
        s.D_lean.IsWeightOwner s.J s.owner ∧
        s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
        s.B.Nodup ∧ s.B.toFinset = s.D_lean.bag s.t₀ ∧
        s.W.Q = s.q0 ∧
        (∀ i₁ < s.q0, ∀ i₂ < s.q0, i₁ ≠ i₂ → ∀ v, v ∈ s.W.rowVerts i₁ → v ∉ s.W.rowVerts i₂) ∧
        (∀ i < s.q0, s.J.IsConnectedSet (s.W.rowVerts i)) ∧
        (∃ Col : Fin (2 * s.q0 - 2) → Finset ℕ,
          (∀ j : Fin (2 * s.q0 - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
          (∀ j₁ j₂ : Fin (2 * s.q0 - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
          (∀ j : Fin (2 * s.q0 - 2), ∃ z ∈ s.D_lean.bag s.t₀, z ∈ Col j) ∧
          (∀ j : Fin (2 * s.q0 - 2), ∀ i < s.q0, ∃ v ∈ Col j, v ∈ s.W.rowVerts i)) ∧
        SurfaceResult s.H s.J s.W s.σ0 s.A s.R_surf ∧
        (surfaceWords s.A s.R_surf).length ≤ s.s1SpMax ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        srPtr + (surfaceWords s.A s.R_surf).length < 2 ^ w ∧
        wtPtr + s.J.n < 2 ^ w ∧ bPtr + s.B.length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧ infoPtr + 5 < 2 ^ w ∧ resPtr + 2 < 2 ^ w ∧
        6 * s.σ0 + 6 + 6 * s.R0 < 2 ^ w ∧
        surfEnd + bud2 + s.r < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.list xPtr s.X *
      Assn.block infoPtr 5 *
      Assn.block resPtr 2 *
      Assn.free surfEnd (bud2 + s.r)
  post := fun s args outEnd =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ) (infoPtr : ℕ) (resPtr : ℕ) (surfEnd : ℕ)
      (outPtr : ℕ) (K : List ℕ) (edges : List (ℕ × ℕ)) (E' : AlmostEmbedding),
      let bud2 := splitS2ABSpaceMax s.σ0 s.R0 s.s1SpMax s.J.size
      let out := splitWords K edges (some E')
      ⌜args = [jPtr, srPtr, (surfaceWords s.A s.R_surf).length, s.σ0, wtPtr, bPtr, s.B.length,
          xPtr, s.X.length, infoPtr, resPtr, surfEnd] ∧
        surfEnd ≤ outPtr ∧ outEnd = outPtr + out.length ∧ outEnd ≤ surfEnd + bud2 ∧
        SplitResult s.H s.J s.X s.weights (splitR s.σ0 s.q0) (splitBeta s.σ0 s.q0) K edges (some E') ∧
        E'.encode.length ≤
          splitLinFactor s.σ0 s.q0 * ((K.toFinset ∪ s.X.toFinset).card + edges.length + 1)⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.list xPtr s.X *
      Assn.block infoPtr 5 *
      (resPtr ↦ outPtr) * (resPtr + 1 ↦ out.length) *
      Assn.block surfEnd (outPtr - surfEnd) *
      Assn.list outPtr out *
      Assn.free outEnd s.r

private lemma sm_s2ab_merge
    {infoPtr surfEnd outKPtr outDPtr s2aEnd outPtr n e0Len kLen dLen : ℕ}
    {k0Mark e0Enc K D : List ℕ}
    (hk0L : k0Mark.length = n) (he0L : e0Enc.length = e0Len)
    (hKL : K.length = kLen) (hDL : D.length = dLen)
    (h3 : surfEnd + n + e0Len ≤ outKPtr) (h4 : outKPtr + kLen ≤ outDPtr)
    (h5 : outDPtr + dLen ≤ s2aEnd) (h6 : s2aEnd ≤ outPtr) :
    (infoPtr ↦ e0Len) * (infoPtr + 1 ↦ outKPtr) * (infoPtr + 2 ↦ kLen) *
      (infoPtr + 3 ↦ outDPtr) * (infoPtr + 4 ↦ dLen) *
    Assn.list surfEnd k0Mark *
    Assn.list (surfEnd + n) e0Enc *
    Assn.block (surfEnd + n + e0Len) (outKPtr - (surfEnd + n + e0Len)) *
    Assn.list outKPtr K *
    Assn.block (outKPtr + kLen) (outDPtr - (outKPtr + kLen)) *
    Assn.list outDPtr D *
    Assn.block (outDPtr + dLen) (s2aEnd - (outDPtr + dLen)) *
    Assn.block s2aEnd (outPtr - s2aEnd) ≤
    Assn.block infoPtr 5 * Assn.block surfEnd (outPtr - surfEnd) := by
  have hi : (infoPtr ↦ e0Len) * (infoPtr + 1 ↦ outKPtr) * (infoPtr + 2 ↦ kLen) *
      (infoPtr + 3 ↦ outDPtr) * (infoPtr + 4 ↦ dLen) ≤ Assn.block infoPtr 5 := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.mul_le_mul_of_le (sh_pt_le_block _ _) (sh_pt_le_block _ _)) (sh_pt_le_block _ _))
      (sh_pt_le_block _ _)) (sh_pt_le_block _ _)) (le_of_eq ?_)
    repeat' rw [sh_block_add_eq (by wr_omega)]
  have hb2 : Assn.list surfEnd k0Mark * Assn.list (surfEnd + n) e0Enc *
      Assn.block (surfEnd + n + e0Len) (outKPtr - (surfEnd + n + e0Len)) ≤
      Assn.block surfEnd (outKPtr - surfEnd) := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.list_le_block hk0L)
      (Assn.list_le_block he0L)) le_rfl) (le_of_eq ?_)
    rw [sh_block_add_eq rfl, sh_block_add_eq (by wr_omega)]; congr 1; wr_omega
  have hb3 : Assn.list outKPtr K * Assn.block (outKPtr + kLen) (outDPtr - (outKPtr + kLen)) *
      Assn.list outDPtr D * Assn.block (outDPtr + dLen) (s2aEnd - (outDPtr + dLen)) ≤
      Assn.block outKPtr (s2aEnd - outKPtr) := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.list_le_block hKL) le_rfl) (Assn.list_le_block hDL)) le_rfl) (le_of_eq ?_)
    rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega)]
    congr 1; wr_omega
  have hall : Assn.block surfEnd (outKPtr - surfEnd) * Assn.block outKPtr (s2aEnd - outKPtr) *
      Assn.block s2aEnd (outPtr - s2aEnd) = Assn.block surfEnd (outPtr - surfEnd) := by
    rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega)]; congr 1; wr_omega
  calc _ = ((infoPtr ↦ e0Len) * (infoPtr + 1 ↦ outKPtr) * (infoPtr + 2 ↦ kLen) *
        (infoPtr + 3 ↦ outDPtr) * (infoPtr + 4 ↦ dLen)) *
      ((Assn.list surfEnd k0Mark * Assn.list (surfEnd + n) e0Enc *
        Assn.block (surfEnd + n + e0Len) (outKPtr - (surfEnd + n + e0Len))) *
      (Assn.list outKPtr K * Assn.block (outKPtr + kLen) (outDPtr - (outKPtr + kLen)) *
        Assn.list outDPtr D * Assn.block (outDPtr + dLen) (s2aEnd - (outDPtr + dLen))) *
      Assn.block s2aEnd (outPtr - s2aEnd)) := by simp only [mul_assoc]
    _ ≤ Assn.block infoPtr 5 *
        (Assn.block surfEnd (outKPtr - surfEnd) * Assn.block outKPtr (s2aEnd - outKPtr) *
        Assn.block s2aEnd (outPtr - s2aEnd)) :=
      Assn.mul_le_mul_of_le hi (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hb2 hb3) le_rfl)
    _ = Assn.block infoPtr 5 * Assn.block surfEnd (outPtr - surfEnd) := by rw [hall]

private lemma sm_large_s2a_cost_le {K41 Khc : ℕ} {J : Graph} {A : List ℕ}
    {R_surf : SurfaceRendition} {σ0 R0 s1SpMax r : ℕ} {weights B X : List ℕ}
    (hXlen : X.length ≤ 6 * R0)
    (hsw_le : (surfaceWords A R_surf).length ≤ s1SpMax) :
    splitLargeStage2ACost K41 Khc ⟨J, A, R_surf, σ0, weights, B, X, r⟩ ≤
      K41 * ((σ0 + 1) * (σ0 + 1) * (J.size + s1SpMax + 1) * (Nat.log 2 (J.size + 1) + 1)) +
      Khc * (J.size + 6 * R0 + 1) +
      lemma61Space σ0 J.size s1SpMax s1SpMax s1SpMax +
      splitHeavyCompSpace J.size J.size + 25 * (Nat.clog 2 J.size + 1) + 700 := by
  have ⟨_, hRencL, hF0L, hcCntL, hRA_le⟩ := surfaceWords_parts_le A R_surf
  have hn_le : J.n ≤ J.size := by simp [Graph.size]
  have hm_le : J.m ≤ J.size := by simp [Graph.size]
  have h41c : lemma61CostShape ⟨J, A, R_surf, σ0, 0⟩ ≤
      (σ0 + 1) * (σ0 + 1) * (J.size + s1SpMax + 1) * (Nat.log 2 (J.size + 1) + 1) := by
    unfold lemma61CostShape; dsimp only
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by wr_omega))
      (Nat.add_le_add_right (Nat.log_mono_right (by wr_omega)) 1)
  have h41s := lemma61Space_mono (σ := σ0) hn_le (hF0L.trans hsw_le) (hcCntL.trans hsw_le)
    (hRencL.trans hsw_le)
  have hhc : splitHeavyCompSpace J.n J.m ≤ splitHeavyCompSpace J.size J.size := by
    rw [splitHeavyCompSpace_simplified, splitHeavyCompSpace_simplified]; wr_omega
  have hcl : Nat.clog 2 J.n ≤ Nat.clog 2 J.size := Nat.clog_mono_right 2 hn_le
  have h1 := Nat.mul_le_mul_left K41 h41c
  have h2 := Nat.mul_le_mul_left Khc (by wr_omega : J.size + X.length + 1 ≤ J.size + 6 * R0 + 1)
  unfold splitLargeStage2ACost; dsimp only; wr_omega

private lemma sm_large_s2b_cost_le {K51 : ℕ} {s : SplitLargeStage2BInput}
    {s1SpMax : ℕ}
    (hXlen : s.X.length ≤ 6 * s.R0)
    (hAL : s.A.length ≤ s1SpMax)
    (hDlen : s.D.length ≤ 6 * s.R0 + 3 * s.σ + 3)
    (he0_le_max : s.E₀.encode.length ≤ lemma61E0Cap s.σ s.J.size s1SpMax s1SpMax) :
    splitLargeStage2BCost K51 s ≤
      K51 * ((6 * s.σ + 6 + 6 * s.R0 + 1) * (s.J.size + 1) + (6 * s.R0) * (6 * s.R0) +
          lemma61E0Cap s.σ s.J.size s1SpMax s1SpMax + s1SpMax + (6 * s.R0 + 3 * s.σ + 3) + 1) +
      lemma71Space s.J.size s.J.size (6 * s.σ + 6 + 6 * s.R0) (6 * s.R0)
        (lemma61E0Cap s.σ s.J.size s1SpMax s1SpMax) +
      34 * torsoCandCap s.J.size (6 * s.σ + 6 + 6 * s.R0) (6 * s.R0) +
      34 * s.J.size + 17 * lemma61E0Cap s.σ s.J.size s1SpMax s1SpMax + 400 := by
  have hn_le : s.J.n ≤ s.J.size := by simp [Graph.size]
  have hm_le : s.J.m ≤ s.J.size := by simp [Graph.size]
  have hdegB_le : 3 * s.σ + 3 + s.D.length ≤ 6 * s.σ + 6 + 6 * s.R0 := by wr_omega
  have hmc := torsoCandCap_mono hm_le hdegB_le hXlen
  have h51 := lemma71Space_mono hn_le hm_le hdegB_le hXlen he0_le_max
  have hXsq : s.X.length * s.X.length ≤ (6 * s.R0) * (6 * s.R0) := Nat.mul_le_mul hXlen hXlen
  have hd1 : (3 * s.σ + 3 + s.D.length + 1) * (s.J.size + 1) ≤
      (6 * s.σ + 6 + 6 * s.R0 + 1) * (s.J.size + 1) :=
    Nat.mul_le_mul_right _ (by wr_omega)
  have hK51 := Nat.mul_le_mul_left K51 (by wr_omega :
    (3 * s.σ + 3 + s.D.length + 1) * (s.J.size + 1) + s.X.length * s.X.length +
      s.E₀.encode.length + s.A.length + s.D.length + 1 ≤
    (6 * s.σ + 6 + 6 * s.R0 + 1) * (s.J.size + 1) + (6 * s.R0) * (6 * s.R0) +
      lemma61E0Cap s.σ s.J.size s1SpMax s1SpMax + s1SpMax + (6 * s.R0 + 3 * s.σ + 3) + 1)
  unfold splitLargeStage2BCost; dsimp only; wr_omega

/-- Verification of `splitLargeStage2AB`. -/
theorem splitLargeStage2AB_meets {w : ℕ} {p : Program}
    {f stage2AP stage2BP K41 Khc K51 : ℕ}
    (hp : p.procs[f]? = some (splitLargeStage2AB stage2AP stage2BP))
    (h2a : Meets w p stage2AP ((splitLargeStage2ASpec w).withCost fun s _ =>
      splitLargeStage2ACost K41 Khc s))
    (h2b : Meets w p stage2BP ((splitLargeStage2BSpec w).withCost fun s _ =>
      splitLargeStage2BCost K51 s)) :
    Meets w p f ((splitLargeStage2ABSpec w).withCost fun s _ =>
      splitS2ABCostMax K41 Khc K51 s.σ0 s.R0 s.s1SpMax s.J.size) := by
  sep_enter s with hR0 hJ hn1 hσ10 hQge hXsub hXlen hwtL hwtSum hlean hown hcent hBnd hBeq
    hWQ hrows_disj hrow_conn hCol_ex hSurf hsw_le hjFit hsrFit hwtFit hbFit hxFit hinfoFit hresFit
    hdegMaxFit hbud2Fit
  wr_set bud2 := splitS2ABSpaceMax s.σ0 s.R0 s.s1SpMax s.J.size
  have ⟨hAL, hRencL, hF0L, hcCntL, _⟩ := surfaceWords_parts_le s.A s.R_surf
  wr_set sp2A := splitLargeStage2ASpace s.σ0 s.J.n s.J.m s.X.length s.R_surf.map.F s.R_surf.cells.length
    s.R_surf.encode.length
  have hsp2A_le : sp2A ≤ lemma61Space s.σ0 s.J.size s.s1SpMax s.s1SpMax s.s1SpMax + s.J.size +
      (6 * s.R0 + s.J.size) + 2 + splitHeavyCompSpace s.J.size s.J.size := by
    have hn_le : s.J.n ≤ s.J.size := by simp [Graph.size]
    have hm_le : s.J.m ≤ s.J.size := by simp [Graph.size]
    have h41 := lemma61Space_mono (σ := s.σ0) hn_le (hF0L.trans hsw_le) (hcCntL.trans hsw_le)
      (hRencL.trans hsw_le)
    have hhc : splitHeavyCompSpace s.J.n s.J.m ≤ splitHeavyCompSpace s.J.size s.J.size := by
      rw [splitHeavyCompSpace_simplified, splitHeavyCompSpace_simplified]; wr_omega
    clear * - h41 hhc hn_le hXlen; unfold sp2A splitLargeStage2ASpace; wr_omega
  have hsp2A_rem : sp2A ≤ bud2 := by
    clear * - hsp2A_le; unfold bud2 splitS2ABSpaceMax; dsimp only; wr_omega
  have hBlt : ∀ v ∈ s.B, v < s.J.n := fun v hv =>
    hlean.1.2.2.2.2.1 s.t₀ v (hBeq ▸ List.mem_toFinset.mpr hv)
  have h2a_fit : surfEnd + sp2A + ((bud2 - sp2A) + s.r) < 2 ^ w := by
    clear * - hbud2Fit hsp2A_rem; wr_omega
  have hmath1 := And.intro hR0 (And.intro hσ10 (And.intro hQge (And.intro hlean
    (And.intro hown (And.intro hcent (And.intro hWQ (And.intro hrows_disj
      (And.intro hrow_conn (And.intro hCol_ex hSurf)))))))))
  have hs2aCost_le := sm_large_s2a_cost_le (K41 := K41) (Khc := Khc) (J := s.J) (A := s.A)
    (R_surf := s.R_surf) (σ0 := s.σ0) (R0 := s.R0) (s1SpMax := s.s1SpMax)
    (r := (bud2 - sp2A) + s.r) (weights := s.weights) (B := s.B) (X := s.X) hXlen hsw_le
  sep_apply (show Assn.free surfEnd (bud2 + s.r) =
      Assn.free surfEnd (sp2A + ((bud2 - sp2A) + s.r)) by congr 1; clear * - hsp2A_rem; wr_omega)
  have ⟨hSA1, hSA2, hSA3, hSA4, hSA5, hSA6⟩ : s.A.toFinset ⊆ Finset.range s.J.n ∧
      s.A.toFinset.card ≤ s.σ0 ∧ s.R_surf.IsRenditionOff s.J s.A.toFinset ∧
      s.R_surf.DepthAtMost s.J s.σ0 ∧ s.R_surf.breadth ≤ s.σ0 ∧ s.R_surf.DisjointVortexDisks :=
    ⟨hSurf.2.1, hSurf.2.2.1, hSurf.2.2.2.1, hSurf.2.2.2.2.1, hSurf.2.2.2.2.2.1, hSurf.2.2.2.2.2.2.2.1⟩
  clear hR0 hσ10 hQge hlean hown hcent hWQ hrows_disj hrow_conn hCol_ex hSurf
  sep_step from (⟨s.J, s.A, s.R_surf, s.σ0, s.weights, s.B, s.X, (bud2 - sp2A) + s.r⟩ : SplitLargeStage2AInput)
    with houtK_eq houtD_eq he0_le_sp41 he0Cap_le hk0L hk0Iff hL61 hK_nd hK_le hK_eq
      hD_eq hD_len hD_le hY_sub hY_spec
  subst hs2aEnd
  sep_step; subst he0Len
  sep_step; sep_step; sep_step; sep_step
  obtain ⟨hR0, hσ10, hQge, hlean, hown, hcent, hWQ, hrows_disj, hrow_conn, hCol_ex, hSurf⟩ := hmath1
  obtain ⟨Col, hCol_conn, hCol_disj, hCol_B, hCol_row⟩ := hCol_ex
  have hY_spec_bag :
      (∃ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ K₀),
        s.weights.sum < 2 * ∑ u ∈ s.J.compOff K₀ w₀ hw₀, s.weights.getD u 0 ∧
        Y = s.D_lean.bag s.t₀ ∩ s.J.compOff K₀ w₀ hw₀) ∨
      ((∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ K₀),
        2 * ∑ u ∈ s.J.compOff K₀ w₀ hw₀, s.weights.getD u 0 ≤ s.weights.sum) ∧ Y = ∅) := by
    simpa [hBeq] using hY_spec
  have hY_card : Y.card ≤ 3 * s.σ0 + 3 :=
    sm_Y_card_le hJ hQge hlean s.t₀ hWQ hrows_disj hrow_conn hCol_conn hCol_disj
      hCol_B hCol_row hSurf hL61 hY_spec_bag
  have hD_le_max : D.length ≤ 6 * s.R0 + 3 * s.σ0 + 3 := by clear * - hD_len hXlen hY_card; wr_omega
  have hdegB_le : 3 * s.σ0 + 3 + D.length ≤ 6 * s.σ0 + 6 + 6 * s.R0 := by clear * - hD_le_max; wr_omega
  have he0_le_max : E₀.encode.length ≤ lemma61E0Cap s.σ0 s.J.size s.s1SpMax s.s1SpMax :=
    he0Cap_le.trans (lemma61E0Cap_mono (by simp [Graph.size]) (hF0L.trans hsw_le) (hcCntL.trans hsw_le))
  wr_set degB := 3 * s.σ0 + 3 + D.length
  wr_set sp2B := splitLargeStage2BSpace s.J.n s.J.m degB s.X.length E₀.encode.length K.length
  have hsp2B_le : sp2B ≤ splitLargeStage2BSpace s.J.size s.J.size (6 * s.σ0 + 6 + 6 * s.R0)
      (6 * s.R0) (lemma61E0Cap s.σ0 s.J.size s.s1SpMax s.s1SpMax) s.J.size :=
    splitLargeStage2BSpace_mono (by simp [Graph.size]) (by simp [Graph.size]) hdegB_le
      hXlen he0_le_max (hK_le.trans (by simp [Graph.size]))
  have hsp2B_rem : sp2B ≤ bud2 - sp2A := by
    clear * - hsp2A_le hsp2B_le; unfold bud2 splitS2ABSpaceMax; dsimp only; wr_omega
  wr_set remTail := bud2 - sp2A - sp2B
  let s2bIn : SplitLargeStage2BInput :=
    ⟨s.H, s.J, s.X, s.weights, s.σ0, s.q0, s.R0, s.D_lean, s.owner, s.t₀, s.W, s.A, s.R_surf,
      K₀, k0Mark, E₀, K, D, Y, s.r + remTail⟩
  have hs2bCost_le := sm_large_s2b_cost_le (K51 := K51) (s := s2bIn) (s1SpMax := s.s1SpMax)
    hXlen (hAL.trans hsw_le) hD_le_max he0_le_max
  have h2b_fit : surfEnd + sp2A + sp2B + (s.r + remTail) < 2 ^ w := by
    clear * - h2a_fit hsp2B_rem; wr_omega
  have hdegB_fit : 3 * s.σ0 + 3 + D.length < 2 ^ w := by clear * - hdegB_le hdegMaxFit; wr_omega
  have h3_m : surfEnd + s.J.n + E₀.encode.length ≤ outKPtr := by clear * - houtK_eq he0_le_sp41; wr_omega
  have h4_m : outKPtr + K.length ≤ outDPtr := by clear * - houtD_eq hK_le; wr_omega
  have h5_m : outDPtr + D.length ≤ surfEnd + sp2A := by
    clear * - houtK_eq houtD_eq hD_le; dsimp [sp2A, splitLargeStage2ASpace]; wr_omega
  have hk0_fit : surfEnd + s.J.n + E₀.encode.length < 2 ^ w := by clear * - h3_m h4_m h5_m h2b_fit; wr_omega
  have hk_fit : outKPtr + K.length < 2 ^ w := by clear * - h4_m h5_m h2b_fit; wr_omega
  have hd_fit : outDPtr + D.length < 2 ^ w := by clear * - h5_m h2b_fit; wr_omega
  have hCol_post : ∃ Col : Fin (2 * s.q0 - 2) → Finset ℕ,
      (∀ j : Fin (2 * s.q0 - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
      (∀ j₁ j₂ : Fin (2 * s.q0 - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
      (∀ j : Fin (2 * s.q0 - 2), ∃ z ∈ s.D_lean.bag s.t₀, z ∈ Col j) ∧
      (∀ j : Fin (2 * s.q0 - 2), ∀ i < s.q0, ∃ v ∈ Col j, v ∈ s.W.rowVerts i) :=
    ⟨Col, hCol_conn, hCol_disj, hCol_B, hCol_row⟩
  have hY_sub_bag : Y ⊆ s.D_lean.bag s.t₀ := hBeq ▸ hY_sub
  sep_apply (show Assn.free (surfEnd + sp2A) ((bud2 - sp2A) + s.r) =
      Assn.free (surfEnd + sp2A) (sp2B + (s.r + remTail)) by congr 1; clear * - hsp2B_rem; wr_omega)
  clear hn1 hwtSum hBnd hBeq hwtFit hbFit hinfoFit hdegMaxFit hAL hRencL hF0L hcCntL hsw_le
    hsp2A_le hBlt hSA1 hSA2 hSA3 hSA4 hSA5 hSA6 houtK_eq houtD_eq he0_le_sp41 he0Cap_le hD_len
    hD_le hY_sub hY_spec Col hCol_conn hCol_disj hCol_B hCol_row hY_card hD_le_max hdegB_le
    he0_le_max hsp2B_le h2a_fit
  sep_step from s2bIn with houtP_ge hSplitRes hLinRes houtEnd_le
  subst houtEnd
  sep_apply sm_s2ab_merge hk0L rfl rfl rfl h3_m h4_m h5_m houtP_ge
  sep_apply s2_free_split (outPtr + (splitWords K edges (some E')).length) s.r remTail
  sep_apply sh_free_le_gc (outPtr + (splitWords K edges (some E')).length + s.r) remTail
  have houtP_ge_s : surfEnd ≤ outPtr := by clear * - h3_m h4_m h5_m houtP_ge; wr_omega
  have houtEnd_le_bud2 : outPtr + (splitWords K edges (some E')).length ≤ surfEnd + bud2 := by
    dsimp only [s2bIn] at houtEnd_le; dsimp only [sp2B, degB] at hsp2B_rem
    clear * - houtEnd_le hsp2A_rem hsp2B_rem; wr_omega
  have hcost_tot : splitLargeStage2ACost K41 Khc
        ⟨s.J, s.A, s.R_surf, s.σ0, s.weights, s.B, s.X, (bud2 - sp2A) + s.r⟩ +
      splitLargeStage2BCost K51 s2bIn + 300 ≤
      splitS2ABCostMax K41 Khc K51 s.σ0 s.R0 s.s1SpMax s.J.size := by
    dsimp only [splitS2ABCostMax, s2bIn] at hs2aCost_le hs2bCost_le ⊢
    clear * - hs2aCost_le hs2bCost_le; wr_omega
  clear hJ hR0 hXsub hXlen hwtL hσ10 hQge hlean hown hcent hWQ hrows_disj hrow_conn hCol_post
    hSurf hk0L hk0Iff hL61 hK_nd hK_le hK_eq hD_eq hY_sub_bag hY_spec_bag hjFit hsrFit hxFit
    hresFit hbud2Fit hsp2A_rem hsp2B_rem h2b_fit hdegB_fit h3_m h4_m h5_m hk0_fit hk_fit hd_fit
    houtP_ge houtEnd_le hs2aCost_le hs2bCost_le
  sep_step

/-- Large-bag branch wrapper: chains `splitLargeStage1` and `splitLargeStage2AB`, writing
`(outPtr, outLen)` to `(resPtr, resPtr + 1)` and returning `outEnd = outPtr + outLen`. -/
wram_def splitLargeBranch (stage1P stage2ABP : ℕ)
    (aPtr, hLen, jPtr, jLen, xPtr, xLen, wtPtr, bPtr, bLen, σ, Q, R, resPtr, h) {
  stPtr := h
  infoPtr := h + 2
  work1 := h + 7
  surfEnd := stage1P(aPtr, hLen, jPtr, jLen, bPtr, R, Q, stPtr, work1)
  srPtr := mem[stPtr]
  srLen := mem[stPtr + 1]
  outEnd := stage2ABP(jPtr, srPtr, srLen, σ, wtPtr, bPtr, bLen, xPtr, xLen, infoPtr, resPtr, surfEnd)
  return outEnd
}

/-- Input bundle for `splitLargeBranch`. -/
structure SplitLargeBranchInput where
  H : Graph
  J : Graph
  X : List ℕ
  weights : List ℕ
  R0 : ℕ
  D_lean : TreeDecomp
  owner : ℕ → Fin D_lean.k
  t₀ : Fin D_lean.k
  B : List ℕ
  r : ℕ

/-- Specification of `splitLargeBranch`. -/
def splitLargeBranchSpec (w : ℕ) (P : SplitBudgetParams) : Spec SplitLargeBranchInput where
  pre := fun s args =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (xPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ),
      let σ0 := P.σ s.H.encode
      let q0 := P.Q s.H.encode
      let bud := splitLargeSpaceMax P s.H.encode s.J.size
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, xPtr, s.X.length,
          wtPtr, bPtr, s.B.length, σ0, q0, s.R0, resPtr, h] ∧
        s.R0 = splitR σ0 q0 ∧
        s.H.IsSimple ∧ ¬ s.H.EmbedsIn 2 True ∧ s.J.IsSimple ∧ ¬ s.H.HasMinor s.J ∧
        10 ≤ σ0 ∧ 3 * σ0 + 5 ≤ q0 ∧ 1 ≤ s.J.n ∧
        s.X.toFinset ⊆ Finset.range s.J.n ∧ s.X.length ≤ 6 * s.R0 ∧
        s.weights.length = s.J.n ∧ s.weights.sum < 2 ^ w ∧
        s.D_lean.IsLean s.J (splitH σ0 q0) ∧
        s.D_lean.IsWeightOwner s.J s.owner ∧
        s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
        s.B.Nodup ∧ s.B.toFinset = s.D_lean.bag s.t₀ ∧ s.R0 < s.B.length ∧
        aPtr + s.H.encode.length < 2 ^ w ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧
        wtPtr + s.J.n < 2 ^ w ∧
        bPtr + s.B.length < 2 ^ w ∧
        resPtr + 2 < 2 ^ w ∧
        6 * σ0 + 6 + 6 * s.R0 < 2 ^ w ∧
        h + bud + s.r < 2 ^ w⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list xPtr s.X *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.block resPtr 2 *
      Assn.free h (bud + s.r)
  post := fun s args outEnd =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (xPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ)
      (outPtr : ℕ) (K : List ℕ) (edges : List (ℕ × ℕ)) (E' : AlmostEmbedding),
      let σ0 := P.σ s.H.encode
      let q0 := P.Q s.H.encode
      let bud := splitLargeSpaceMax P s.H.encode s.J.size
      let out := splitWords K edges (some E')
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, xPtr, s.X.length,
          wtPtr, bPtr, s.B.length, σ0, q0, s.R0, resPtr, h] ∧
        h ≤ outPtr ∧ outEnd = outPtr + out.length ∧ outEnd ≤ h + bud ∧
        SplitResult s.H s.J s.X s.weights (splitR σ0 q0) (splitBeta σ0 q0) K edges (some E') ∧
        E'.encode.length ≤
          splitLinFactor σ0 q0 * ((K.toFinset ∪ s.X.toFinset).card + edges.length + 1)⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list xPtr s.X *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      (resPtr ↦ outPtr) * (resPtr + 1 ↦ out.length) *
      Assn.block h (outPtr - h) *
      Assn.list outPtr out *
      Assn.free outEnd s.r

private lemma sm_large_s1_le {P : SplitBudgetParams} {H J : Graph} {R0 : ℕ}
    (hR0 : R0 = splitR (P.σ H.encode) (P.Q H.encode)) :
    splitLargeStage1SpaceOf P.T_rm P.T_s R0 (P.Q H.encode) H J ≤
      splitS1SpaceMax P H.encode J.size ∧
    splitLargeStage1CostOf P.K_we P.T_rm P.T_s R0 (P.Q H.encode) H J ≤
      splitS1CostMax P H.encode J.size := by
  subst hR0
  have hn : J.n ≤ J.size := by simp [Graph.size]
  have hw1 : wallOutCap J.n (P.Q H.encode) ≤ wallOutCap J.size (P.Q H.encode) := by
    unfold wallOutCap; wr_omega
  have hw2 : wallExtractSpace J.n (P.Q H.encode) ≤ wallExtractSpace J.size (P.Q H.encode) := by
    unfold wallExtractSpace; wr_omega
  have hkwe : P.K_we * (J.n + P.Q H.encode * P.Q H.encode + 1) ≤
      P.K_we * (J.size + P.Q H.encode * P.Q H.encode + 1) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  constructor
  · unfold splitLargeStage1SpaceOf splitS1SpaceMax splitRmBudOf splitG; dsimp only; wr_omega
  · unfold splitLargeStage1CostOf splitS1CostMax splitRmBudOf splitG; dsimp only; wr_omega

private lemma sm_large_outer_merge
    {h srPtr surfEnd outPtr srLen : ℕ} {sw : List ℕ}
    (hswL : sw.length = srLen)
    (h1 : h + 7 ≤ srPtr) (h2 : srPtr + srLen ≤ surfEnd) (h3 : surfEnd ≤ outPtr) :
    (h ↦ srPtr) * (h + 1 ↦ srLen) * Assn.block (h + 2) 5 *
    Assn.block (h + 7) (srPtr - (h + 7)) * Assn.list srPtr sw *
    Assn.block (srPtr + srLen) (surfEnd - (srPtr + srLen)) *
    Assn.block surfEnd (outPtr - surfEnd) ≤
    Assn.block h (outPtr - h) := by
  have hb0 : (h ↦ srPtr) * (h + 1 ↦ srLen) * Assn.block (h + 2) 5 ≤ Assn.block h 7 := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (sh_pt_le_block _ _) (sh_pt_le_block _ _)) le_rfl) (le_of_eq ?_)
    rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega)]
  have hb1 : Assn.block (h + 7) (srPtr - (h + 7)) * Assn.list srPtr sw *
      Assn.block (srPtr + srLen) (surfEnd - (srPtr + srLen)) ≤
      Assn.block (h + 7) (surfEnd - (h + 7)) := by
    refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl (Assn.list_le_block hswL))
      le_rfl) (le_of_eq ?_)
    rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega)]; congr 1; wr_omega
  calc _ = ((h ↦ srPtr) * (h + 1 ↦ srLen) * Assn.block (h + 2) 5) *
        (Assn.block (h + 7) (srPtr - (h + 7)) * Assn.list srPtr sw *
          Assn.block (srPtr + srLen) (surfEnd - (srPtr + srLen))) *
        Assn.block surfEnd (outPtr - surfEnd) := by simp only [mul_assoc]
    _ ≤ Assn.block h 7 * Assn.block (h + 7) (surfEnd - (h + 7)) *
        Assn.block surfEnd (outPtr - surfEnd) :=
      Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hb0 hb1) le_rfl
    _ = Assn.block h (outPtr - h) := by
      rw [sh_block_add_eq rfl, sh_block_add_eq (by wr_omega)]; congr 1; wr_omega

/-- Verification of `splitLargeBranch`. -/
theorem splitLargeBranch_meets {w : ℕ} {p : Program}
    {f stage1P stage2ABP : ℕ} {P : SplitBudgetParams}
    (hp : p.procs[f]? = some (splitLargeBranch stage1P stage2ABP))
    (h1 : Meets w p stage1P ((splitLargeStage1Spec w P.σ P.Q P.T_rm P.T_s).withCost fun s _ =>
      splitLargeStage1CostOf P.K_we P.T_rm P.T_s s.R0 (P.Q s.H.encode) s.H s.J))
    (h2ab : Meets w p stage2ABP ((splitLargeStage2ABSpec w).withCost fun s _ =>
      splitS2ABCostMax P.K_41 P.K_hc P.K_51 s.σ0 s.R0 s.s1SpMax s.J.size)) :
    Meets w p f ((splitLargeBranchSpec w P).withCost fun s _ =>
      splitLargeCostMax P s.H.encode s.J.size) := by
  sep_enter s with hR0 hH hHnp hJ hHnm hσ10 hQge hn1 hXsub hXlen hwtL hwtSum
    hlean hown hcent hBnd hBeq hRlt haFit hjFit hxFit hwtFit hbFit hresFit hdegMaxFit hbudFit
  wr_set σ0 := P.σ s.H.encode
  wr_set q0 := P.Q s.H.encode
  wr_set bud := splitLargeSpaceMax P s.H.encode s.J.size
  wr_set s1SpMax := splitS1SpaceMax P s.H.encode s.J.size
  wr_set sp1 := splitLargeStage1SpaceOf P.T_rm P.T_s s.R0 (P.Q s.H.encode) s.H s.J
  wr_set bud2 := splitS2ABSpaceMax σ0 s.R0 s1SpMax s.J.size
  have ⟨hs1Sp_le, hs1Cost_le⟩ := sm_large_s1_le (P := P) (H := s.H) (J := s.J) hR0
  have hs1Sp_le' : sp1 ≤ s1SpMax := hs1Sp_le
  have hbud_eq_sum : bud = 7 + s1SpMax + bud2 := by
    unfold bud splitLargeSpaceMax bud2 splitS2ABSpaceMax
    rw [hR0]; dsimp only [σ0, q0, s1SpMax]; wr_omega
  have hbud_split : bud + s.r = 2 + (5 + (sp1 + (bud2 + (s.r + (s1SpMax - sp1))))) := by
    clear * - hbud_eq_sum hs1Sp_le'; wr_omega
  have hs1_fit : h + 7 + sp1 + (bud2 + (s.r + (s1SpMax - sp1))) < 2 ^ w := by
    clear * - hbud_eq_sum hbudFit hs1Sp_le'; wr_omega
  sep_apply (show Assn.free h (bud + s.r) =
      Assn.free h (2 + (5 + (sp1 + (bud2 + (s.r + (s1SpMax - sp1)))))) by rw [hbud_split])
  sep_apply s2_free_split h 2 _
  sep_apply s2_free_le_block h 2
  sep_apply s2_free_split (h + 2) 5 _
  sep_apply s2_free_le_block (h + 2) 5
  sep_step; sep_step; sep_step
  sep_step from (⟨s.H, s.J, s.D_lean, s.t₀, s.B, s.R0, bud2 + (s.r + (s1SpMax - sp1))⟩ :
      SplitLargeStage1Input)
    with hsr_lo hsr_mid hsurf_hi hW_wall hrows_disj hrow_conn hCol_ex hSurf
  have hsurf_hi' : surfEnd ≤ h + 7 + sp1 := hsurf_hi
  sep_step
  sep_step; subst hsrLen
  have hsw_le : (surfaceWords A R_surf).length ≤ s1SpMax := by
    clear * - hsr_lo hsr_mid hsurf_hi' hs1Sp_le'; wr_omega
  have hsurf_bud2_fit : surfEnd + bud2 + (s.r + (s1SpMax - sp1)) < 2 ^ w := by
    clear * - hsurf_hi' hbud_eq_sum hbudFit hs1Sp_le'; wr_omega
  have hsr_fit : srPtr + (surfaceWords A R_surf).length < 2 ^ w := by
    clear * - hsr_mid hsurf_bud2_fit; wr_omega
  have hinfo_fit : h + 2 + 5 < 2 ^ w := by clear * - hbud_eq_sum hbudFit; wr_omega
  have hWQ : W.Q = q0 := hW_wall.1
  have hJval : s.J.IsValid := hJ.1
  sep_step from (⟨s.H, s.J, s.X, s.weights, σ0, q0, s.R0, s.D_lean, s.owner, s.t₀, s.B, W, A,
      R_surf, s1SpMax, s.r + (s1SpMax - sp1)⟩ : SplitLargeStage2ABInput)
    with houtP_ge hSplitRes hLinRes houtEnd_le
  subst houtEnd
  sep_apply sm_large_outer_merge rfl hsr_lo hsr_mid houtP_ge
  sep_apply s2_free_split (outPtr + (splitWords K edges (some E')).length) s.r (s1SpMax - sp1)
  sep_apply sh_free_le_gc (outPtr + (splitWords K edges (some E')).length + s.r) (s1SpMax - sp1)
  have houtP_ge_h : h ≤ outPtr := by clear * - hsr_lo hsr_mid houtP_ge; wr_omega
  have houtEnd_le_bud : outPtr + (splitWords K edges (some E')).length ≤ h + bud := by
    clear * - houtEnd_le hsurf_hi' hbud_eq_sum hs1Sp_le'; wr_omega
  clear hH hHnp hJ hJval hHnm hσ10 hQge hn1 hXsub hXlen hwtL hwtSum hlean hown hcent hBnd hBeq hRlt
    haFit hjFit hxFit hwtFit hbFit hresFit hdegMaxFit hbudFit hs1Sp_le hs1Sp_le' hbud_eq_sum
    hbud_split hs1_fit hsr_lo hsr_mid hsurf_hi hsurf_hi' hW_wall hWQ hrows_disj hrow_conn hCol_ex hSurf
    hsw_le hsurf_bud2_fit hsr_fit hinfo_fit houtP_ge houtEnd_le
  sep_step
  dsimp only [splitLargeCostMax, splitS2ABCostMax, σ0, q0, s1SpMax] at hs1Cost_le ⊢
  rw [hR0] at hs1Cost_le ⊢; dsimp only [σ0, q0] at hs1Cost_le ⊢
  clear * - hs1Cost_le
  push_cast at hs1Cost_le ⊢
  wr_omega

end MinorDecomp
