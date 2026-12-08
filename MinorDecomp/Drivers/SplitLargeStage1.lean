module

public import MinorDecomp.Drivers.SplitAllowedAlgo
public import MinorDecomp.Drivers.SplitWallExtractAlgo
public import MinorDecomp.Drivers.SplitSmallBag
public import MinorDecomp.Torso.Lemma51
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Large-bag Stage 1 for Lemma 5.1 (`SplitLargeStage1`)

Implements and verifies `splitLargeStage1B` and `splitLargeStage1`, the first half of the large
centroid bag branch (`|B| > R`) in Lemma 5.1:

1. `splitLargeStage1`: generates `encodeConcreteRows (topRowGridAllowed (2 * Q) R)` via
   `genTopRowAllowed`, queries `RootedMinor` (`rmQueryP`) with named set `Z = B.take R` and detail
   `g^2 - g` (ruling out a miss via `exists_topRowGridAllowed_hit` + `RowWitness.toRowModel`),
   and hands the returned `(R_row, W_row)` witness to `splitLargeStage1B`.
2. `splitLargeStage1B`: skips past `R_row.encode` via `splitSkipConcreteRow`, extracts a labelled
   height-`Q` wall `W` with `2 * Q - 2` connected columns meeting `Z` via `extractWall`, and invokes
   `Surface` (`surfP`) on `(H, J, W)` to obtain `(A, R_surf)` satisfying `SurfaceResult`, storing
   `(srPtr, srLen)` at `(stPtr, stPtr + 1)` and merging all prior scratch into
   `Assn.block h (srPtr - h)`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram

/-! ## 1. Space and cost functions for Stage 1 -/

/-- `RootedMinor` query budget in Stage 1 on target `H`, graph `J`, and parameters `(R0, q)`. -/
def splitRmBudOf (T_rm : ℕ × ℕ → ℕ → ℕ) (R0 q : ℕ) (J : Graph) : ℕ :=
  let g := 2 * q
  T_rm (R0, g * g - g) (J.size + (encodeConcreteRows (topRowGridAllowed g R0)).length)

/-- Total scratch space (in words) required by `splitLargeStage1` for parameters `(R0, q)`. -/
def splitLargeStage1SpaceOf (T_rm : ℕ × ℕ → ℕ → ℕ) (T_s : List ℕ → ℕ → ℕ)
    (R0 q : ℕ) (H J : Graph) : ℕ :=
  let g := 2 * q
  topRowAllowedCap g R0 + topRowAllowedSpace g R0 +
  splitRmBudOf T_rm R0 q J +
  wallOutCap J.n q + wallExtractSpace J.n q + T_s H.encode J.size

/-- Total time budget for `splitLargeStage1` for parameters `(R0, q)`. -/
def splitLargeStage1CostOf (Kwe : ℕ) (T_rm : ℕ × ℕ → ℕ → ℕ) (T_s : List ℕ → ℕ → ℕ)
    (R0 q : ℕ) (H J : Graph) : ℕ :=
  let g := 2 * q
  (g * g + 1) ^ R0 * (90 * (g * g * R0) + 210 * (g * g) + 90 * R0 + 300) +
  splitRmBudOf T_rm R0 q J +
  Kwe * (J.n + q * q + 1) +
  T_s H.encode J.size +
  2000 * (q * q) + 250 * R0 + 1000

/-! ## 2. Helper lemmas -/

private lemma s1_free_split (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  rw [Assn.free, Assn.free, Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

private lemma s1_free_le_block (p a : ℕ) :
    Assn.free p a ≤ Assn.block p a :=
  Assn.list_le_block List.length_replicate

private lemma s1_list_take_drop (p : ℕ) (B : List ℕ) (k : ℕ) (hk : k ≤ B.length) :
    Assn.list p B = Assn.list p (B.take k) * Assn.list (p + k) (B.drop k) := by
  conv_lhs => rw [← List.take_append_drop k B]
  rw [Assn.list_append, List.length_take_of_le hk]

private lemma s1_block_one (a : ℕ) :
    Assn.block a 1 ≤ ⨆ v : ℕ, (a ↦ v) :=
  Assn.block_le_iff.mpr fun l hl => by
    cases l with
    | nil => simp at hl
    | cons v t =>
      cases t with
      | nil => exact Assn.le_iSup_of v (by rw [Assn.list_singleton])
      | cons _ _ => simp at hl

/-! ## 3. Back half `splitLargeStage1B`: skip row, extract wall, call `Surface` -/

/-- Back half of Stage 1: advances past `R_row.encode`, runs `extractWall` and `Surface`, stores
`(srPtr, srLen)` at `(stPtr, stPtr + 1)`, and returns `surfEnd`. -/
wram_def splitLargeStage1B (skipRowP extractWallP surfP : ℕ)
    (aPtr, hLen, jPtr, jLen, Q, rmOutPtr, rmEnd, stPtr) {
  n := mem[jPtr]
  wrPtr := skipRowP(rmOutPtr)
  wOutP := rmEnd
  wCap := 6 * n + 8 * Q * Q + 4
  weWork := wOutP + wCap
  weSp := 23 * n + 47 * Q * Q + 4
  surfHp := weWork + weSp
  wLen := extractWallP(jPtr, Q, wrPtr, wOutP, weWork)
  surfEnd := surfP(aPtr, hLen, jPtr, jLen, wOutP, wLen, surfHp)
  srPtr := mem[surfHp]
  srLen := mem[surfHp + 1]
  mem[stPtr] := srPtr
  mem[stPtr + 1] := srLen
  return surfEnd
}

/-- Input bundle for `splitLargeStage1B`. -/
structure SplitLargeStage1BInput where
  H : Graph
  J : Graph
  Z : List ℕ
  R_row : ConcreteRow
  W_row : RowWitness
  r : ℕ

/-- Specification of `splitLargeStage1B`. -/
def splitLargeStage1BSpec (w : ℕ) (σ Q : List ℕ → ℕ) (T_s : List ℕ → ℕ → ℕ) :
    Spec SplitLargeStage1BInput where
  pre := fun s args =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (rmOutPtr : ℕ) (rmEnd : ℕ) (stPtr : ℕ),
      let q := Q s.H.encode
      let spB := wallOutCap s.J.n q + wallExtractSpace s.J.n q + T_s s.H.encode s.J.size
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, q, rmOutPtr, rmEnd, stPtr] ∧
        s.H.IsSimple ∧ ¬ s.H.EmbedsIn 2 True ∧ s.J.IsSimple ∧ ¬ s.H.HasMinor s.J ∧
        2 ≤ q ∧ s.R_row.graph = grid (2 * q) (2 * q) ∧
        (∀ c < 2 * q, s.R_row.labels.getD c [] ≠ []) ∧
        s.W_row.IsValid s.J s.Z s.R_row ∧
        aPtr + s.H.encode.length < 2 ^ w ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        rmOutPtr + s.R_row.encode.length + s.W_row.encode.length < 2 ^ w ∧
        stPtr + 2 < 2 ^ w ∧
        rmEnd + spB + s.r < 2 ^ w⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list rmOutPtr s.R_row.encode *
      Assn.list (rmOutPtr + s.R_row.encode.length) s.W_row.encode *
      Assn.block stPtr 2 *
      Assn.free rmEnd (spB + s.r)
  post := fun s args surfEnd =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (rmOutPtr : ℕ) (rmEnd : ℕ) (stPtr : ℕ)
      (srPtr : ℕ) (W : LabelledWall) (A : List ℕ) (R_surf : SurfaceRendition),
      let q := Q s.H.encode
      let spB := wallOutCap s.J.n q + wallExtractSpace s.J.n q + T_s s.H.encode s.J.size
      let out := surfaceWords A R_surf
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, q, rmOutPtr, rmEnd, stPtr] ∧
        rmEnd ≤ srPtr ∧ srPtr + out.length ≤ surfEnd ∧ surfEnd ≤ rmEnd + spB ∧
        W.IsWall s.J q ∧
        (∀ i₁ < q, ∀ i₂ < q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂) ∧
        (∀ i < q, s.J.IsConnectedSet (W.rowVerts i)) ∧
        (∃ Col : Fin (2 * q - 2) → Finset ℕ,
          (∀ j : Fin (2 * q - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
          (∀ j₁ j₂ : Fin (2 * q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
          (∀ j : Fin (2 * q - 2), ∃ z ∈ s.Z.toFinset, z ∈ Col j) ∧
          (∀ j : Fin (2 * q - 2), ∀ i < q, ∃ v ∈ Col j, v ∈ W.rowVerts i)) ∧
        SurfaceResult s.H s.J W (σ s.H.encode) A R_surf⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list rmOutPtr s.R_row.encode *
      Assn.list (rmOutPtr + s.R_row.encode.length) s.W_row.encode *
      (stPtr ↦ srPtr) * (stPtr + 1 ↦ out.length) *
      Assn.block rmEnd (srPtr - rmEnd) *
      Assn.list srPtr out *
      Assn.block (srPtr + out.length) (surfEnd - (srPtr + out.length)) *
      Assn.free surfEnd s.r

theorem splitLargeStage1B_meets {w : ℕ} {p : Program}
    {f skipRowP extractWallP surfP Kwe : ℕ}
    {σ Q : List ℕ → ℕ} {T_s : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (splitLargeStage1B skipRowP extractWallP surfP))
    (hskip : Meets w p skipRowP ((splitSkipConcreteRowSpec w).withCost fun R _ => 40 * R.encode.length + 50))
    (hwall : Meets w p extractWallP ((extractWallSpec w).withCost fun s _ => Kwe * (s.J.n + s.Q * s.Q + 1)))
    (hsurf : Meets w p surfP (surfaceSpec w Q σ T_s)) :
    Meets w p f ((splitLargeStage1BSpec w σ Q T_s).withCost fun s _ =>
      Kwe * (s.J.n + Q s.H.encode * Q s.H.encode + 1) +
      T_s s.H.encode s.J.size + 40 * s.R_row.encode.length + 250) := by
  sep_enter s with hH hHnp hJ hHnm hq2 hRg hRtop hW haFit hjFit hwrFit hstFit hspFit
  wr_set q := Q s.H.encode
  wr_set wCap := wallOutCap s.J.n q
  wr_set weSp := wallExtractSpace s.J.n q
  wr_set surfBud := T_s s.H.encode s.J.size
  wr_set spB := wCap + weSp + surfBud
  have hw4 : 4 < 2 ^ w := by
    have : 4 ≤ weSp := by unfold weSp wallExtractSpace; wr_omega
    wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have h8q2 : 8 * q * q = 8 * (q * q) := by ring
  have h47q2 : 47 * q * q = 47 * (q * q) := by ring
  have hq_le_q2 : q ≤ q * q := Nat.le_mul_self q
  have h47q : 47 * q ≤ 47 * (q * q) := Nat.mul_le_mul_left 47 hq_le_q2
  have h8q : 8 * q ≤ 8 * (q * q) := Nat.mul_le_mul_left 8 hq_le_q2
  have hwCap_eq : 6 * s.J.n + 8 * q * q + 4 = wCap := rfl
  have hweSp_eq : 23 * s.J.n + 47 * q * q + 4 = weSp := rfl
  have hwCap_fit : 6 * s.J.n + 8 * q * q + 4 < 2 ^ w := by wr_omega
  have hweSp_fit : 23 * s.J.n + 47 * q * q + 4 < 2 ^ w := by wr_omega
  -- Read `n`, call `skipRowP`, compute `wOutP, wCap, weWork, weSp, surfHp`
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step -- n := mem[jPtr]
  subst hn
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_step from s.R_row with hwr_eq
  subst hwr_eq
  sep_step -- wOutP := rmEnd
  sep_step -- wCap := 6 * n + 8 * Q * Q + 4
  rw [hwCap_eq] at hwCap_1; subst hwCap_1
  sep_step -- weWork := wOutP + wCap
  sep_step -- weSp := 23 * n + 47 * Q * Q + 4
  rw [hweSp_eq] at hweSp_1; subst hweSp_1
  sep_step -- surfHp := weWork + weSp
  subst hsurfHp
  -- Split `Assn.free rmEnd (spB + s.r)` for `extractWallP` and `surfP`
  rw [show spB + s.r = wCap + (weSp + (surfBud + s.r)) by dsimp [spB]; wr_omega]
  sep_apply s1_free_split rmEnd wCap (weSp + (surfBud + s.r))
  sep_apply s1_free_le_block rmEnd wCap
  sep_step from (⟨s.J, s.Z, s.R_row, s.W_row, q, surfBud + s.r⟩ : ExtractWallInput)
    with hwLen_le hCol_ex hwLen_eq
  subst hwLen_eq
  obtain ⟨Col, hW_wall, hrows_disj, hrow_conn, hCol_sub, hCol_disj, hCol_Z, hCol_row⟩ := hCol_ex
  sep_step from (s.H, s.J, W, s.r) with hsr_lo hsr_mid hsurf_hi hSurf_res
  sep_step -- srPtr := mem[surfHp]
  sep_step -- srLen := mem[surfHp + 1]
  try subst hsrLen
  sep_apply (sh_block_split stPtr 1 1)
  sep_apply s1_block_one stPtr
  sep_apply s1_block_one (stPtr + 1)
  sep_step -- mem[stPtr] := srPtr
  sep_step -- mem[stPtr + 1] := srLen
  -- Merge `[rmEnd, p_1)` into `Assn.block rmEnd (p_1 - rmEnd)`
  sep_apply Assn.list_le_block (a := rmEnd) (rfl : W.encode.length = W.encode.length)
  sep_apply sh_pt_le_block (rmEnd + wCap + weSp) p_1
  sep_apply sh_pt_le_block (rmEnd + wCap + weSp + 1) (surfaceWords A R).length
  have hmerge_w : Assn.block rmEnd W.encode.length *
      Assn.block (rmEnd + W.encode.length) (wCap - W.encode.length) =
      Assn.block rmEnd wCap := by
    rw [sh_block_add_eq rfl]; congr 1; wr_omega
  have hmerge_s : Assn.block (rmEnd + wCap + weSp) 1 * Assn.block (rmEnd + wCap + weSp + 1) 1 *
      Assn.block (rmEnd + wCap + weSp + 2) (p_1 - (rmEnd + wCap + weSp + 2)) =
      Assn.block (rmEnd + wCap + weSp) (p_1 - (rmEnd + wCap + weSp)) := by
    rw [sh_block_add_eq rfl, sh_block_add_eq (by wr_omega)]; congr 1; wr_omega
  have hmerge_all : Assn.block rmEnd wCap * Assn.block (rmEnd + wCap) weSp *
      Assn.block (rmEnd + wCap + weSp) (p_1 - (rmEnd + wCap + weSp)) =
      Assn.block rmEnd (p_1 - rmEnd) := by
    rw [sh_block_add_eq rfl, sh_block_add_eq (by wr_omega)]; congr 1; wr_omega
  sep_apply hmerge_w
  sep_apply hmerge_s
  sep_apply hmerge_all
  have hCol_post : ∃ Col : Fin (2 * q - 2) → Finset ℕ,
      (∀ j : Fin (2 * q - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
      (∀ j₁ j₂ : Fin (2 * q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
      (∀ j : Fin (2 * q - 2), ∃ z ∈ s.Z.toFinset, z ∈ Col j) ∧
      (∀ j : Fin (2 * q - 2), ∀ i < q, ∃ v ∈ Col j, v ∈ W.rowVerts i) :=
    ⟨Col, fun j => (hCol_sub j).2, hCol_disj, hCol_Z, hCol_row⟩
  sep_run
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of aPtr (Assn.le_iSup_of jPtr (Assn.le_iSup_of rmOutPtr (Assn.le_iSup_of rmEnd
      (Assn.le_iSup_of stPtr (Assn.le_iSup_of p_1 (Assn.le_iSup_of W (Assn.le_iSup_of A
        (Assn.le_iSup_of R le_rfl))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, by wr_omega, hsr_mid,
    by dsimp only [wCap, weSp, q] at hsurf_hi; wr_omega,
    hW_wall, hrows_disj, hrow_conn, hCol_post, hSurf_res⟩, one_mul]
  sep_entail

/-! ## 4. Front half / top-level `splitLargeStage1` -/

/-- Stage 1 of the large-bag branch of Lemma 5.1: runs `genTopRowAllowed`, `rmQueryP`, and
`splitLargeStage1B`, returning `surfEnd`. -/
wram_def splitLargeStage1 (powP genAllowedP rmQueryP stage1BP : ℕ)
    (aPtr, hLen, jPtr, jLen, bPtr, R, Q, stPtr, h) {
  g := Q + Q
  g2 := g * g
  det := g2 - g
  base := g2 + 1
  tot := powP(1, base, R)
  alBuf := h
  alCap := 1 + tot * (5 * g2 + R + 3)
  alWork := alBuf + alCap
  alSp := 2 + 4 * g2 + R + g
  rmHp := alWork + alSp
  alLen := genAllowedP(g, R, alBuf, alWork)
  rmEnd := rmQueryP(det, jPtr, bPtr, R, alBuf, rmHp)
  rmOutPtr := mem[rmHp]
  surfEnd := stage1BP(aPtr, hLen, jPtr, jLen, Q, rmOutPtr, rmEnd, stPtr)
  return surfEnd
}

/-- Input bundle for `splitLargeStage1` (carrying `R0` as an opaque parameter so `whnf` never
unfolds `planarForcingBound` during symbolic execution). -/
structure SplitLargeStage1Input where
  H : Graph
  J : Graph
  D_lean : TreeDecomp
  t₀ : Fin D_lean.k
  B : List ℕ
  R0 : ℕ
  r : ℕ

/-- Specification of `splitLargeStage1`. -/
def splitLargeStage1Spec (w : ℕ) (σ Q : List ℕ → ℕ)
    (T_rm : ℕ × ℕ → ℕ → ℕ) (T_s : List ℕ → ℕ → ℕ) :
    Spec SplitLargeStage1Input where
  pre := fun s args =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (bPtr : ℕ) (stPtr : ℕ) (h : ℕ),
      let q := Q s.H.encode
      let sp1 := splitLargeStage1SpaceOf T_rm T_s s.R0 q s.H s.J
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, bPtr, s.R0, q, stPtr, h] ∧
        s.R0 = splitR (σ s.H.encode) q ∧
        s.H.IsSimple ∧ ¬ s.H.EmbedsIn 2 True ∧ s.J.IsSimple ∧ ¬ s.H.HasMinor s.J ∧
        10 ≤ σ s.H.encode ∧ 3 * σ s.H.encode + 5 ≤ q ∧
        s.D_lean.IsLean s.J (splitH (σ s.H.encode) q) ∧
        s.B.Nodup ∧ s.B.toFinset = s.D_lean.bag s.t₀ ∧ s.R0 < s.B.length ∧
        aPtr + s.H.encode.length < 2 ^ w ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        bPtr + s.B.length < 2 ^ w ∧
        stPtr + 2 < 2 ^ w ∧
        h + sp1 + s.r < 2 ^ w⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list bPtr s.B *
      Assn.block stPtr 2 *
      Assn.free h (sp1 + s.r)
  post := fun s args surfEnd =>
    ⨆ (aPtr : ℕ) (jPtr : ℕ) (bPtr : ℕ) (stPtr : ℕ) (h : ℕ)
      (srPtr : ℕ) (W : LabelledWall) (A : List ℕ) (R_surf : SurfaceRendition),
      let q := Q s.H.encode
      let sp1 := splitLargeStage1SpaceOf T_rm T_s s.R0 q s.H s.J
      let out := surfaceWords A R_surf
      ⌜args = [aPtr, s.H.encode.length, jPtr, s.J.encode.length, bPtr, s.R0, q, stPtr, h] ∧
        h ≤ srPtr ∧ srPtr + out.length ≤ surfEnd ∧ surfEnd ≤ h + sp1 ∧
        W.IsWall s.J q ∧
        (∀ i₁ < q, ∀ i₂ < q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂) ∧
        (∀ i < q, s.J.IsConnectedSet (W.rowVerts i)) ∧
        (∃ Col : Fin (2 * q - 2) → Finset ℕ,
          (∀ j : Fin (2 * q - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
          (∀ j₁ j₂ : Fin (2 * q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
          (∀ j : Fin (2 * q - 2), ∃ z ∈ s.D_lean.bag s.t₀, z ∈ Col j) ∧
          (∀ j : Fin (2 * q - 2), ∀ i < q, ∃ v ∈ Col j, v ∈ W.rowVerts i)) ∧
        SurfaceResult s.H s.J W (σ s.H.encode) A R_surf⌝ *
      Assn.list aPtr s.H.encode *
      Assn.list jPtr s.J.encode *
      Assn.list bPtr s.B *
      (stPtr ↦ srPtr) * (stPtr + 1 ↦ out.length) *
      Assn.block h (srPtr - h) *
      Assn.list srPtr out *
      Assn.block (srPtr + out.length) (surfEnd - (srPtr + out.length)) *
      Assn.free surfEnd s.r

/-- Helper: `1 ≤ splitR s q`. -/
private lemma splitR_pos (s q : ℕ) : 1 ≤ splitR s q := by
  unfold splitR splitH splitRho; wr_omega

/-- Full verification of `splitLargeStage1`. -/
theorem splitLargeStage1_meets {w : ℕ} {p : Program}
    {f powP genAllowedP rmQueryP stage1BP Kwe : ℕ}
    {σ Q : List ℕ → ℕ} {T_rm : ℕ × ℕ → ℕ → ℕ} {T_s : List ℕ → ℕ → ℕ}
    (hp : p.procs[f]? = some (splitLargeStage1 powP genAllowedP rmQueryP stage1BP))
    (hpow : Meets w p powP ((splitMulPowSpec w).withCost fun x _ => 40 * x.2.2 + 20))
    (hgen : Meets w p genAllowedP ((genTopRowAllowedSpec w).withCost fun (g, a, _) _ =>
      (g * g + 1) ^ a * (90 * (g * g * a) + 210 * (g * g) + 90 * a + 300) +
      200 * (g * g) + 60 * a + 300))
    (hrm : Meets w p rmQueryP (rootedQuerySpec w T_rm))
    (h1b : Meets w p stage1BP ((splitLargeStage1BSpec w σ Q T_s).withCost fun s _ =>
      Kwe * (s.J.n + Q s.H.encode * Q s.H.encode + 1) +
      T_s s.H.encode s.J.size + 40 * s.R_row.encode.length + 250)) :
    Meets w p f ((splitLargeStage1Spec w σ Q T_rm T_s).withCost fun s _ =>
      splitLargeStage1CostOf Kwe T_rm T_s s.R0 (Q s.H.encode) s.H s.J) := by
  sep_enter s with hR0 hH hHnp hJ hHnm hσ10 hQge hlean hBnd hBbag hRlt haFit hjFit hbFit hstFit hspFit
  wr_set R0 := s.R0
  wr_set q := Q s.H.encode
  wr_set g := 2 * q
  wr_set g2 := g * g
  wr_set det := g2 - g
  wr_set base := g2 + 1
  wr_set tot := base ^ R0
  wr_set alCap := topRowAllowedCap g R0
  wr_set alSp := topRowAllowedSpace g R0
  wr_set rmBud := splitRmBudOf T_rm R0 q s.J
  wr_set spB := wallOutCap s.J.n q + wallExtractSpace s.J.n q + T_s s.H.encode s.J.size
  wr_set sp1 := splitLargeStage1SpaceOf T_rm T_s R0 q s.H s.J
  have hsp1_eq : sp1 = alCap + alSp + rmBud + spB := by
    unfold sp1 splitLargeStage1SpaceOf spB alCap alSp; dsimp only [g]; wr_omega
  have hR0_pos : 1 ≤ R0 := hR0 ▸ splitR_pos (σ s.H.encode) q
  have hg_ge : 2 ≤ g := by dsimp [g]; wr_omega
  have hg_le_g2 : g ≤ g2 := Nat.le_mul_self g
  have hbase_le_tot : base ≤ tot := Nat.le_self_pow (by wr_omega) base
  have htot_le_alCap : tot ≤ alCap := by
    unfold alCap topRowAllowedCap
    have hmul : tot ≤ tot * (5 * g * g + R0 + 3) := Nat.le_mul_of_pos_right tot (by wr_omega)
    change tot ≤ 1 + tot * (5 * g * g + R0 + 3); wr_omega
  have h5g2_le_alCap : 5 * g2 + R0 + 3 ≤ alCap := by
    unfold alCap topRowAllowedCap
    have h1 : 1 ≤ tot := Nat.one_le_pow R0 base (by wr_omega)
    have h2 : 5 * g * g = 5 * g2 := by dsimp [g2]; ring
    have h3 : 5 * g2 + R0 + 3 ≤ tot * (5 * g2 + R0 + 3) := Nat.le_mul_of_pos_left _ h1
    change 5 * g2 + R0 + 3 ≤ 1 + tot * (5 * g * g + R0 + 3)
    rw [h2]; wr_omega
  have hw4 : 4 < 2 ^ w := by
    have : 4 ≤ wallExtractSpace s.J.n q := by unfold wallExtractSpace; wr_omega
    dsimp [spB] at hsp1_eq; wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have htot_fit : tot < 2 ^ w := by wr_omega
  have hbase_fit : base < 2 ^ w := by wr_omega
  have hR0_fit : R0 < 2 ^ w := by
    have : R0 ≤ alSp := by unfold alSp topRowAllowedSpace; wr_omega
    wr_omega
  have hg_eq : q + q = g := by dsimp [g]; wr_omega
  have hJ_val : s.J.IsValid := hJ.1
  have halCap_eq : 1 + tot * (5 * g2 + R0 + 3) = alCap := by
    unfold alCap topRowAllowedCap; dsimp [tot, base, g2]; ring
  have halCap_fit : 1 + base ^ R0 * (5 * (g * g) + R0 + 3) < 2 ^ w := by
    change 1 + tot * (5 * g2 + R0 + 3) < 2 ^ w; rw [halCap_eq]; wr_omega
  have hprod_fit : base ^ R0 * (5 * (g * g) + R0 + 3) < 2 ^ w := by wr_omega
  have halSp_eq : 2 + 4 * g2 + R0 + g = alSp := by
    unfold alSp topRowAllowedSpace; dsimp [g2]; ring
  -- Step 1: compute sizes & addresses
  sep_step -- g := Q + Q
  rw [hg_eq]
  sep_step -- g2 := g * g
  sep_step -- det := g2 - g
  subst hdet_1
  sep_step -- base := g2 + 1
  subst hbase_1
  sep_step from (1, base, R0) with htot_s
  rw [Nat.one_mul] at htot_s; subst htot_s
  sep_step -- alBuf := h
  sep_step -- alCap := 1 + tot * (5 * g2 + R + 3)
  rw [halCap_eq] at halCap_1; subst halCap_1
  sep_step -- alWork := h + alCap
  sep_step -- alSp := 2 + 4 * g2 + R + g
  rw [halSp_eq] at halSp_1; subst halSp_1
  sep_step -- rmHp := alWork + alSp
  subst hrmHp
  -- Step 2: split `Assn.free h (sp1 + s.r)` for `genAllowedP` and `rmQueryP`
  sep_apply (show Assn.free h (sp1 + s.r) = Assn.free h (alCap + (alSp + (rmBud + (spB + s.r)))) by
    congr 1; wr_omega)
  sep_apply s1_free_split h alCap (alSp + (rmBud + (spB + s.r)))
  sep_apply s1_free_le_block h alCap
  sep_apply s1_free_split (h + alCap) alSp (rmBud + (spB + s.r))
  sep_apply sh_free_to_tank (h + alCap) alSp
  -- Step 3: `genAllowedP`
  sep_apply (show Assn.tank (h + alCap) alSp = Assn.tank (h + alCap) (alSp + 0) by simp)
  sep_step from (g, R0, 0) with halLen_le halLen_eq
  subst halLen_eq
  sep_apply (show Assn.tank (h + alCap + alSp) 0 = 1 by simp [Assn.tank, Assn.free])
  -- Step 4: `rmQueryP` on `Z = s.B.take R0`
  wr_set Z := s.B.take R0
  have hZ_len : Z.length = R0 := List.length_take_of_le (by wr_omega)
  have hZ_nd : Z.Nodup := hBnd.take
  have hZ_sub_bag : Z.toFinset ⊆ s.D_lean.bag s.t₀ := fun v hv => by
    rw [← hBbag]; exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hv))
  have hZ_lt : ∀ v ∈ Z, v < s.J.n := fun v hv =>
    hlean.1.2.2.2.2.1 s.t₀ v (hZ_sub_bag (List.mem_toFinset.mpr hv))
  have hrows_valid : ∀ R ∈ topRowGridAllowed g R0, R.IsValid Z.length ∧ R.detail ≤ det := by
    intro R hR
    rw [hZ_len]
    have hv := topRowGridAllowed_valid (by wr_omega : 1 ≤ g) hR
    exact ⟨hv.1, hv.2.1⟩
  have hrmBud_eq : T_rm (Z.length, det) (s.J.size + (encodeConcreteRows (topRowGridAllowed g R0)).length) = rmBud := by
    rw [hZ_len]; rfl
  sep_apply s1_list_take_drop bPtr s.B R0 (by wr_omega)
  sep_step from (det, s.J, Z, topRowGridAllowed g R0, spB + s.r)
    with _ hrm_lo hrm_mid hrm_hi hrm_res
  -- Rule out `res = none` using `exists_topRowGridAllowed_hit` + `RowWitness.toRowModel`!
  obtain ⟨hZ_nd', hres⟩ := hrm_res
  cases res with
  | none =>
    exfalso
    have hhit : ∃ (R : ConcreteRow) (_ : R ∈ topRowGridAllowed (splitG q) Z.length)
        (W : RowWitness), W.IsValid s.J Z R :=
      exists_topRowGridAllowed_hit hJ.1 (by wr_omega) hlean s.t₀ hZ_nd' hZ_sub_bag (hZ_len.trans hR0)
    obtain ⟨R_hit, hR_hit_mem, W_hit, hW_hit⟩ := hhit
    have hR_hit_mem' : R_hit ∈ topRowGridAllowed g R0 := by rwa [hZ_len] at hR_hit_mem
    have hR_hit_val : R_hit.IsValid Z.length := (hrows_valid R_hit hR_hit_mem').1
    exact hres R_hit hR_hit_mem' hR_hit_val ⟨W_hit.toRowModel hZ_nd' hR_hit_val hW_hit⟩
  | some rwPair =>
    rcases rwPair with ⟨R_row, W_row⟩
    obtain ⟨hR_mem, hW_val⟩ := hres
    dsimp only [rootedQueryWords] at hrm_mid ⊢
    rw [hrmBud_eq] at hrm_hi
    sep_apply (s1_list_take_drop bPtr s.B R0 (by wr_omega)).symm
    sep_apply Assn.list_append outPtr R_row.encode W_row.encode
    sep_step -- rmOutPtr := mem[rmHp]
    -- Step 5: call `stage1BP`
    have hR_val := topRowGridAllowed_valid (by wr_omega : 1 ≤ g) hR_mem
    have hR_gr : R_row.graph = grid (2 * Q s.H.encode) (2 * Q s.H.encode) := hR_val.2.2.1
    have hR_top : ∀ c < 2 * Q s.H.encode, R_row.labels.getD c [] ≠ [] := hR_val.2.2.2
    have hR_len_le : R_row.encode.length ≤ 20 * (q * q) + R0 + 3 := by
      rcases List.mem_map.mp (List.mem_filter.mp hR_mem).1 with ⟨code, _, rfl⟩
      have h1 := gridRowOfCode_encode_length_le g R0 code
      have h2 : 5 * g * g = 20 * (q * q) := by dsimp [g]; ring
      wr_omega
    have hwr_fit : outPtr + R_row.encode.length + W_row.encode.length < 2 ^ w := by
      rw [List.length_append] at hrm_mid; wr_omega
    have hrmEnd_spB : rmEnd + (wallOutCap s.J.n (Q s.H.encode) + wallExtractSpace s.J.n (Q s.H.encode) +
        T_s s.H.encode s.J.size) + s.r < 2 ^ w := by
      change rmEnd + spB + s.r < 2 ^ w; wr_omega
    sep_step from (⟨s.H, s.J, Z, R_row, W_row, s.r⟩ : SplitLargeStage1BInput)
      with hsr_lo hsr_mid hsurf_hi hW_wall hrows_disj hrow_conn hCol_ex hSurf_res
    change surfEnd ≤ rmEnd + spB at hsurf_hi
    have hsurf_sp1 : surfEnd ≤ h + sp1 := by wr_omega
    -- Step 6: merge `[h, srPtr)` into `Assn.block h (srPtr - h)` in one shot
    have hmerge_pre :
        Assn.list h (encodeConcreteRows (topRowGridAllowed g R0)) *
        Assn.block (h + (encodeConcreteRows (topRowGridAllowed g R0)).length)
          (alCap - (encodeConcreteRows (topRowGridAllowed g R0)).length) *
        Assn.block (h + alCap) alSp *
        (h + alCap + alSp ↦ outPtr) *
        (h + alCap + alSp + 1 ↦ (R_row.encode ++ W_row.encode).length) *
        Assn.block (h + alCap + alSp + 2) (outPtr - (h + alCap + alSp + 2)) *
        Assn.list outPtr R_row.encode *
        Assn.list (outPtr + R_row.encode.length) W_row.encode *
        Assn.block (outPtr + (R_row.encode ++ W_row.encode).length)
          (rmEnd - (outPtr + (R_row.encode ++ W_row.encode).length)) *
        Assn.block rmEnd (srPtr - rmEnd) ≤
        Assn.block h (srPtr - h) := by
      have h1 := Assn.list_le_block (a := h) (rfl : (encodeConcreteRows (topRowGridAllowed g R0)).length = _)
      have h2 := sh_pt_le_block (h + alCap + alSp) outPtr
      have h3 := sh_pt_le_block (h + alCap + alSp + 1) (R_row.encode ++ W_row.encode).length
      have h4 := Assn.list_le_block (a := outPtr) (rfl : R_row.encode.length = R_row.encode.length)
      have h5 := Assn.list_le_block (a := outPtr + R_row.encode.length)
        (rfl : W_row.encode.length = W_row.encode.length)
      refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
        (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
          (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le h1 le_rfl) le_rfl)
            h2) h3) le_rfl) h4) h5) le_rfl) le_rfl) (le_of_eq ?_)
      rw [sh_block_add_eq rfl, show (encodeConcreteRows (topRowGridAllowed g R0)).length +
          (alCap - (encodeConcreteRows (topRowGridAllowed g R0)).length) = alCap by wr_omega,
        sh_block_add_eq rfl, sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega),
        sh_block_add_eq (by wr_omega),
        show alCap + alSp + 1 + 1 + (outPtr - (h + alCap + alSp + 2)) = outPtr - h by wr_omega,
        sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega),
        show outPtr - h + R_row.encode.length + W_row.encode.length =
          outPtr + (R_row.encode ++ W_row.encode).length - h by rw [List.length_append]; wr_omega,
        sh_block_add_eq (by wr_omega),
        show outPtr + (R_row.encode ++ W_row.encode).length - h +
          (rmEnd - (outPtr + (R_row.encode ++ W_row.encode).length)) = rmEnd - h by wr_omega,
        sh_block_add_eq (by wr_omega)]
      congr 1; wr_omega
    sep_apply hmerge_pre
    obtain ⟨Col, hCol_conn, hCol_disj, hCol_Z, hCol_row⟩ := hCol_ex
    have hCol_B : ∀ j : Fin (2 * q - 2), ∃ z ∈ s.D_lean.bag s.t₀, z ∈ Col j := by
      intro j
      obtain ⟨z, hzZ, hzCol⟩ := hCol_Z j
      exact ⟨z, hZ_sub_bag hzZ, hzCol⟩
    have hCol_post : ∃ Col : Fin (2 * q - 2) → Finset ℕ,
        (∀ j : Fin (2 * q - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
        (∀ j₁ j₂ : Fin (2 * q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
        (∀ j : Fin (2 * q - 2), ∃ z ∈ s.D_lean.bag s.t₀, z ∈ Col j) ∧
        (∀ j : Fin (2 * q - 2), ∀ i < q, ∃ v ∈ Col j, v ∈ W.rowVerts i) :=
      ⟨Col, hCol_conn, hCol_disj, hCol_B, hCol_row⟩
    have hhal : h ≤ srPtr := by wr_omega
    clear hR0 hlean hCol_B hCol_conn hCol_disj hCol_Z hCol_row hR_val hW_val
      hZ_nd' hZ_nd hZ_sub_bag hZ_lt hrows_valid hmerge_pre
    sep_step
    refine le_trans ?_ (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of aPtr (Assn.le_iSup_of jPtr (Assn.le_iSup_of bPtr (Assn.le_iSup_of stPtr
        (Assn.le_iSup_of h (Assn.le_iSup_of srPtr (Assn.le_iSup_of W (Assn.le_iSup_of A
          (Assn.le_iSup_of R_surf le_rfl))))))))) le_rfl)
    rw [Assn.pure_of_holds ⟨rfl, hhal, hsr_mid, hsurf_sp1,
      hW_wall, hrows_disj, hrow_conn, hCol_post, hSurf_res⟩, one_mul]
    sep_entail
    have halSp_le : alSp ≤ 18 * (q * q) + R0 + 10 := by
      unfold alSp topRowAllowedSpace
      have h1 : 4 * g * g = 16 * (q * q) := by dsimp [g]; ring
      have h2 : g ≤ 2 * (q * q) := by dsimp [g]; wr_nlinarith only [hQge, hσ10]
      wr_omega
    have h200g2 : 200 * (g * g) = 800 * (q * q) := by dsimp [g]; ring
    unfold splitLargeStage1CostOf
    rw [hrmBud_eq]
    have h1 : (g * g + 1) ^ R0 * (90 * (g * g * R0) + 210 * (g * g) + 90 * R0 + 300) =
        (2 * Q s.H.encode * (2 * Q s.H.encode) + 1) ^ R0 *
        (90 * (2 * Q s.H.encode * (2 * Q s.H.encode) * R0) +
         210 * (2 * Q s.H.encode * (2 * Q s.H.encode)) + 90 * R0 + 300) := rfl
    dsimp only [g, g2, det, base, tot, rmBud, q] at h200g2 halSp_le hR_len_le h1 ⊢
    clear * - h200g2 halSp_le hR_len_le
    push_cast at h200g2 halSp_le hR_len_le ⊢
    wr_linarith

end MinorDecomp
