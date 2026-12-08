module

public import MinorDecomp.Drivers.SplitHelpers
public import MinorDecomp.Torso.Lemma61Algo
public import MinorDecomp.Torso.Lemma71Algo
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Large-bag Stage 2A for Lemma 5.1 (`SplitLargeStage2A`)

Implements and verifies the first half of Stage 2 in the large centroid bag branch (`|B| > R`) of
Lemma 5.1:

1. `splitComputeL61Space`: evaluates `lemma61Space σ n F0 cCnt rEncLen` at runtime using
   `splitClog2`.
2. `splitLargeStage2A`: runs `lemma61Main` on `(J, srPtr, σ)` to obtain `(k0Mark, E₀)` and then
   `splitFindHeavyComp` to extract `K` (`K.toFinset = K₀ ∪ Y`) and `D = X ++ Y`, recording
   `(e0Len, outKPtr, kLen, outDPtr, dLen)` in `outInfoPtr[0..4]`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. Shared Stage 2 helper lemmas & space formulas -/

lemma s2_free_split (p a b : ℕ) :
    Assn.free p (a + b) = Assn.free p a * Assn.free (p + a) b := by
  rw [Assn.free, Assn.free, Assn.free, List.replicate_add, Assn.list_append, List.length_replicate]

lemma s2_free_le_block (p a : ℕ) :
    Assn.free p a ≤ Assn.block p a :=
  Assn.list_le_block List.length_replicate

lemma s2_block_one (a : ℕ) :
    Assn.block a 1 ≤ ⨆ v : ℕ, (a ↦ v) :=
  Assn.block_le_iff.mpr fun l hl => by
    cases l with
    | nil => simp at hl
    | cons v t =>
      cases t with
      | nil => exact Assn.le_iSup_of v (by rw [Assn.list_singleton])
      | cons _ _ => simp at hl

lemma s2_graph_encode_split_encPairs (p : ℕ) (G : Graph) :
    Assn.list p G.encode = (p ↦ G.n) * Assn.list (p + 1) (encPairs G.edges) := by
  have h : G.encode = G.n :: encPairs G.edges := by
    simp [Graph.encode, encPairs]
  rw [h, Assn.list_cons]

lemma s2_surfaceWords_split_hdr (srPtr : ℕ) (A : List ℕ) (R : SurfaceRendition) :
    let body := (List.ofFn fun x : Fin R.map.F => (R.map.t0 x).1) ++
      (List.ofFn fun x : Fin R.map.F => (R.map.t1 x).1) ++
      (List.ofFn fun x : Fin R.map.F => (R.map.t2 x).1) ++
      (List.ofFn fun x : Fin R.map.F => labCode (R.map.lab x))
    Assn.list srPtr (surfaceWords A R) =
      (srPtr ↦ A.length) * Assn.list (srPtr + 1) A *
      (srPtr + 1 + A.length ↦ R.map.F) *
      Assn.list (srPtr + 1 + A.length + 1) body *
      (srPtr + 1 + A.length + 1 + 4 * R.map.F ↦ R.cells.length) *
      Assn.list (srPtr + 1 + A.length + 1 + 4 * R.map.F + 1) (R.cells.flatMap Cell.encode) := by
  intro body
  have h1 : surfaceWords A R = (A.length :: A) ++ R.encode := rfl
  have h2 : R.encode = (R.map.F :: body) ++ (R.cells.length :: R.cells.flatMap Cell.encode) := by
    simp [body, SurfaceRendition.encode, NodeMap.encode, Map.encode, List.append_assoc]
  have hlen : body.length = 4 * R.map.F := by
    simp [body, List.length_append, List.length_ofFn]; wr_omega
  rw [h1, h2, Assn.list_append, Assn.list_cons, List.length_cons,
    Assn.list_append, Assn.list_cons, List.length_cons, hlen, Assn.list_cons]
  simp only [mul_assoc]
  have ha1 : srPtr + (A.length + 1) = srPtr + 1 + A.length := by wr_omega
  have ha2 : srPtr + 1 + A.length + (4 * R.map.F + 1) =
      srPtr + 1 + A.length + 1 + 4 * R.map.F := by wr_omega
  rw [ha1, ha2]

lemma lemma71Space_simplified (n m degB xLen e0Len : ℕ) :
    lemma71Space n m degB xLen e0Len =
      20 * n + 6 * m + 17 * torsoCandCap m degB xLen + 61 * e0Len + 28 := by
  unfold lemma71Space mapCompressSpace torsoBuildSpace markQuerySpace
  dsimp only; wr_omega

lemma splitHeavyCompSpace_simplified (n m : ℕ) :
    splitHeavyCompSpace n m = 6 * n + 6 * m + 3 := by
  unfold splitHeavyCompSpace; wr_omega

/-- Total scratch space (in words) of `splitLargeStage2A`. -/
def splitLargeStage2ASpace (σ n m xLen F0 cCnt rEncLen : ℕ) : ℕ :=
  lemma61Space σ n F0 cCnt rEncLen + n + (xLen + n) + 2 + splitHeavyCompSpace n m

/-- Total scratch + output space (in words) of `splitLargeStage2B`. -/
def splitLargeStage2BSpace (n m degB xLen e0Len kLen : ℕ) : ℕ :=
  let mCap := torsoCandCap m degB xLen
  (2 + 2 * mCap) + (n + e0Len) + lemma71Space n m degB xLen e0Len +
    ((1 + kLen) + (1 + 2 * mCap) + (1 + n + e0Len))

/-! ## 2. `splitComputeL61Space`: runtime evaluator of `lemma61Space` -/

/-- Compute `lemma61Space σ n F0 cCnt rEncLen` using `splitClog2`. -/
wram_def splitComputeL61Space (clog2P : ℕ) (n, σ, F0, cCnt, rEncLen) {
  w1 := 2 * σ + 1
  w1sq := w1 * w1
  coef := 2 * w1sq + 2 * σ + 4
  Fcap := F0 + 12 * cCnt
  e0Cap := 3 + 5 * Fcap + 5 * cCnt + coef * n
  spCh := 5 * Fcap + 2 * n + 30 * cCnt + 10
  cl := clog2P(n)
  lin := (σ + 2) * n + rEncLen
  vTerm := 40 * lin * (cl + 1)
  spV := 2 * rEncLen + vTerm + 86 * n + 10 * cCnt
  return n + e0Cap + n + 3 + spCh + spV
}

/-- Specification of `splitComputeL61Space`. -/
def splitComputeL61SpaceSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (n, σ, F0, cCnt, rEncLen) args =>
    ⌜args = [n, σ, F0, cCnt, rEncLen] ∧ 1 ≤ n ∧
      lemma61Space σ n F0 cCnt rEncLen < 2 ^ w ∧ 4 < 2 ^ w⌝
  post := fun (n, σ, F0, cCnt, rEncLen) args res =>
    ⌜args = [n, σ, F0, cCnt, rEncLen] ∧ res = lemma61Space σ n F0 cCnt rEncLen⌝

private lemma s2a_l61sp_bounds {w n σ F0 cCnt rEncLen : ℕ}
    (hn : 1 ≤ n) (hsp : lemma61Space σ n F0 cCnt rEncLen < 2 ^ w) :
    let w1 := 2 * σ + 1
    let w1sq := w1 * w1
    let coef := 2 * w1sq + 2 * σ + 4
    let Fcap := F0 + 12 * cCnt
    let e0Cap := lemma61E0Cap σ n F0 cCnt
    let spCh := ordCellsMapSpace n F0 cCnt
    let lin := (σ + 2) * n + rEncLen
    let cl := Nat.clog 2 n
    let vTerm := 40 * lin * (cl + 1)
    let spV := lemma61VortWorkSpace σ n cCnt rEncLen
    (3 + 5 * Fcap + 5 * cCnt + coef * n = e0Cap) ∧
    (5 * Fcap + 2 * n + 30 * cCnt + 10 = spCh) ∧
    (2 * rEncLen + vTerm + 86 * n + 10 * cCnt = spV) ∧
    (n + e0Cap + n + 3 + spCh + spV = lemma61Space σ n F0 cCnt rEncLen) ∧
    (w1 < 2 ^ w ∧ w1sq < 2 ^ w ∧ coef < 2 ^ w ∧ Fcap < 2 ^ w ∧
     e0Cap < 2 ^ w ∧ spCh < 2 ^ w ∧ 2 * n + 2 < 2 ^ w ∧
     lin < 2 ^ w ∧ vTerm < 2 ^ w ∧ spV < 2 ^ w ∧
     n + e0Cap + n + 3 + spCh + spV < 2 ^ w ∧ 86 < 2 ^ w) := by
  intro w1 w1sq coef Fcap e0Cap spCh lin cl vTerm spV
  have hsp_eq : n + e0Cap + n + 3 + spCh + spV = lemma61Space σ n F0 cCnt rEncLen := rfl
  have he0_eq : 3 + 5 * Fcap + 5 * cCnt + coef * n = e0Cap := by
    unfold e0Cap lemma61E0Cap; dsimp [coef, w1sq, w1, Fcap]; rw [sq]; wr_omega
  have hspCh_eq : 5 * Fcap + 2 * n + 30 * cCnt + 10 = spCh := rfl
  have hspV_eq : 2 * rEncLen + vTerm + 86 * n + 10 * cCnt = spV := rfl
  have hcoef_le : coef ≤ coef * n := Nat.le_mul_of_pos_right _ hn
  have hw1_le : w1 ≤ w1sq := Nat.le_mul_self w1
  have h40lin_le : 40 * lin ≤ vTerm := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h86 : 86 ≤ 86 * n := Nat.le_mul_of_pos_right 86 hn
  refine ⟨he0_eq, hspCh_eq, hspV_eq, hsp_eq, ?_⟩
  refine ⟨by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega,
    by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

theorem splitComputeL61Space_meets {w : ℕ} {p : Program} {f clog2P : ℕ}
    (hp : p.procs[f]? = some (splitComputeL61Space clog2P))
    (hclog : Meets w p clog2P ((splitClog2Spec w).withCost fun n _ => 25 * (Nat.clog 2 n + 1) + 20)) :
    Meets w p f ((splitComputeL61SpaceSpec w).withCost fun (n, _, _, _, _) _ =>
      25 * (Nat.clog 2 n + 1) + 180) := by
  sep_enter ⟨n, σ, F0, cCnt, rEncLen⟩ with hn hspFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  obtain ⟨he0_eq, hspCh_eq, hspV_eq, hsp_eq,
    hw1_lt, hw1sq_lt, hcoef_lt, hFcap_lt, he0_lt, hspCh_lt, h2n_lt,
    hlin_lt, hvTerm_lt, hspV_lt, htot_lt, h86_lt⟩ := s2a_l61sp_bounds hn hspFit
  clear hspFit
  generalize he0_g : lemma61E0Cap σ n F0 cCnt = e0Cap at *
  generalize hspCh_g : ordCellsMapSpace n F0 cCnt = spCh at *
  generalize hspV_g : lemma61VortWorkSpace σ n cCnt rEncLen = spV at *
  clear he0_g hspCh_g hspV_g
  sep_step; subst hw1_1 -- w1
  sep_step; try subst hw1sq -- w1sq
  sep_step; subst hcoef -- coef
  sep_step; subst hFcap -- Fcap
  have h5F_lt : 3 + 5 * (F0 + 12 * cCnt) + 5 * cCnt + (2 * ((2 * σ + 1) * (2 * σ + 1)) + 2 * σ + 4) * n < 2 ^ w := by
    wr_omega
  sep_step with he0_s; rw [he0_eq] at he0_s; subst he0_s -- e0Cap
  have hch_lt : 5 * (F0 + 12 * cCnt) + 2 * n + 30 * cCnt + 10 < 2 ^ w := by wr_omega
  sep_step with hch_s; rw [hspCh_eq] at hch_s; subst hch_s -- spCh
  sep_step from n -- cl
  have hcl_lt : Nat.clog 2 n + 1 < 2 ^ w := by
    have : 1 ≤ (σ + 2) * n + rEncLen := by
      have : 2 * n ≤ (σ + 2) * n := Nat.mul_le_mul_right n (by wr_omega)
      wr_omega
    have : Nat.clog 2 n + 1 ≤ 40 * ((σ + 2) * n + rEncLen) * (Nat.clog 2 n + 1) :=
      Nat.le_mul_of_pos_left _ (by wr_omega)
    wr_omega
  sep_step; try subst hlin -- lin
  have h40l_lt : 40 * ((σ + 2) * n + rEncLen) < 2 ^ w := by
    have : 40 * ((σ + 2) * n + rEncLen) ≤ 40 * ((σ + 2) * n + rEncLen) * (Nat.clog 2 n + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    wr_omega
  sep_step; try subst hvTerm -- vTerm
  have hsv_lt : 2 * rEncLen + 40 * ((σ + 2) * n + rEncLen) * (Nat.clog 2 n + 1) + 86 * n + 10 * cCnt < 2 ^ w := by
    wr_omega
  sep_step with hsv_s; rw [hspV_eq] at hsv_s; subst hsv_s -- spV
  sep_step -- ret

/-! ## 3. `splitLargeStage2AHc` and `splitLargeStage2A`: Lemma 6.1 + `splitFindHeavyComp` -/

/-- Back half of Stage 2A: calls `splitFindHeavyComp` to extract `K` and `D = X ++ Y`, writes
`(e0Len, outKPtr, kLen, outDPtr, dLen)` to `outInfoPtr[0..4]`, and returns the end of used space. -/
wram_def splitLargeStage2AHc (heavyCompP : ℕ)
    (jPtr, h, sp41, wtPtr, bPtr, bLen, xPtr, xLen, e0Len, outInfoPtr) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  outKPtr := h + sp41
  outDPtr := outKPtr + n
  hcInfo := outDPtr + xLen + n
  hcWork := hcInfo + 2
  spHC := 6 * n + 6 * m + 3
  tmp := heavyCompP(jPtr, h, wtPtr, bPtr, bLen, xPtr, xLen, outKPtr, outDPtr, hcInfo, hcWork)
  kLen := mem[hcInfo]
  dLen := mem[hcInfo + 1]
  mem[outInfoPtr] := e0Len
  mem[outInfoPtr + 1] := outKPtr
  mem[outInfoPtr + 2] := kLen
  mem[outInfoPtr + 3] := outDPtr
  mem[outInfoPtr + 4] := dLen
  return hcWork + spHC
}

/-- Input bundle for `splitLargeStage2AHc`. -/
structure SplitStage2AHcInput where
  J : Graph
  K₀ : Finset ℕ
  k0Mark : List ℕ
  weights : List ℕ
  B : List ℕ
  X : List ℕ
  sp41 : ℕ
  e0Len : ℕ
  r : ℕ

/-- Specification of `splitLargeStage2AHc`. -/
def splitLargeStage2AHcSpec (w : ℕ) : Spec SplitStage2AHcInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (h : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ) (outInfoPtr : ℕ),
      let n := s.J.n
      let spHC := splitHeavyCompSpace n s.J.m
      let tailSp := n + (s.X.length + n) + 2 + spHC
      ⌜args = [jPtr, h, s.sp41, wtPtr, bPtr, s.B.length, xPtr, s.X.length, s.e0Len, outInfoPtr] ∧
        s.J.IsValid ∧ s.K₀ ⊆ Finset.range n ∧ s.k0Mark.length = n ∧
        (∀ u < n, s.k0Mark.getD u 0 ≠ 0 ↔ u ∈ s.K₀) ∧
        s.weights.length = n ∧ s.weights.sum < 2 ^ w ∧
        s.B.Nodup ∧ (∀ v ∈ s.B, v < n) ∧
        s.X.toFinset ⊆ Finset.range n ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        wtPtr + n < 2 ^ w ∧ bPtr + s.B.length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧ outInfoPtr + 5 < 2 ^ w ∧
        s.e0Len < 2 ^ w ∧
        h + s.sp41 + tailSp + s.r < 2 ^ w ∧ 6 < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list h s.k0Mark *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.list xPtr s.X *
      Assn.block outInfoPtr 5 *
      Assn.free (h + s.sp41) (tailSp + s.r)
  post := fun s args retEnd =>
    ⨆ (jPtr : ℕ) (h : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ) (outInfoPtr : ℕ)
      (K : List ℕ) (D : List ℕ) (Y : Finset ℕ),
      let n := s.J.n
      let spHC := splitHeavyCompSpace n s.J.m
      let outKPtr := h + s.sp41
      let outDPtr := outKPtr + n
      ⌜args = [jPtr, h, s.sp41, wtPtr, bPtr, s.B.length, xPtr, s.X.length, s.e0Len, outInfoPtr] ∧
        retEnd = h + s.sp41 + n + (s.X.length + n) + 2 + spHC ∧
        K.Nodup ∧ K.length ≤ n ∧ K.toFinset = s.K₀ ∪ Y ∧
        D.toFinset = s.X.toFinset ∪ Y ∧ D.length = s.X.length + Y.card ∧
        D.length ≤ s.X.length + n ∧ Y ⊆ s.B.toFinset ∧
        ((∃ (w₀ : ℕ) (hw₀ : w₀ < n ∧ w₀ ∉ s.K₀),
            s.weights.sum < 2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ∧
            Y = s.B.toFinset ∩ s.J.compOff s.K₀ w₀ hw₀) ∨
          ((∀ (w₀ : ℕ) (hw₀ : w₀ < n ∧ w₀ ∉ s.K₀),
            2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ≤ s.weights.sum) ∧ Y = ∅))⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list h s.k0Mark *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.list xPtr s.X *
      (outInfoPtr ↦ s.e0Len) *
      (outInfoPtr + 1 ↦ outKPtr) *
      (outInfoPtr + 2 ↦ K.length) *
      (outInfoPtr + 3 ↦ outDPtr) *
      (outInfoPtr + 4 ↦ D.length) *
      Assn.list outKPtr K *
      Assn.block (outKPtr + K.length) (outDPtr - (outKPtr + K.length)) *
      Assn.list outDPtr D *
      Assn.block (outDPtr + D.length) (retEnd - (outDPtr + D.length)) *
      Assn.free retEnd s.r

private lemma s2a_block_five (p : ℕ) :
    Assn.block p 5 ≤
      ⨆ (v0 : ℕ) (v1 : ℕ) (v2 : ℕ) (v3 : ℕ) (v4 : ℕ),
        (p ↦ v0) * (p + 1 ↦ v1) * (p + 2 ↦ v2) * (p + 3 ↦ v3) * (p + 4 ↦ v4) :=
  Assn.block_le_iff.mpr fun l hl => by
    rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;> try (simp at hl)
    refine Assn.le_iSup_of v0 (Assn.le_iSup_of v1 (Assn.le_iSup_of v2
      (Assn.le_iSup_of v3 (Assn.le_iSup_of v4 ?_))))
    simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc, mul_assoc]

private lemma s2ahc_split_free (p n xLen spHC r : ℕ) :
    Assn.free p ((n + (xLen + n) + 2 + spHC) + r) ≤
      Assn.block p n *
      Assn.block (p + n) (xLen + n) *
      Assn.block (p + n + (xLen + n)) 2 *
      Assn.tank (p + n + (xLen + n) + 2) (spHC + 0) * $ (-(spHC : ℤ)) *
      Assn.free (p + n + (xLen + n) + 2 + spHC) r := by
  have h1 : (n + (xLen + n) + 2 + spHC) + r = n + ((xLen + n) + (2 + (spHC + r))) := by wr_omega
  rw [h1,
    s2_free_split p n _,
    s2_free_split (p + n) (xLen + n) _,
    s2_free_split (p + n + (xLen + n)) 2 _,
    s2_free_split (p + n + (xLen + n) + 2) spHC r]
  rw [show spHC + 0 = spHC by wr_omega]
  have hle := Assn.mul_le_mul_of_le (s2_free_le_block p n)
    (Assn.mul_le_mul_of_le (s2_free_le_block (p + n) (xLen + n))
      (Assn.mul_le_mul_of_le (s2_free_le_block (p + n + (xLen + n)) 2)
        (Assn.mul_le_mul_of_le (sh_free_to_tank (p + n + (xLen + n) + 2) spHC)
          (le_rfl : Assn.free (p + n + (xLen + n) + 2 + spHC) r ≤ _))))
  simpa only [mul_assoc] using hle

private lemma s2a_merge_tail {p n xLen spHC kLen dLen : ℕ} (hdLe : dLen ≤ xLen + n) :
    Assn.block (p + n + dLen) (xLen + n - dLen) *
    (p + n + (xLen + n) ↦ kLen) *
    (p + n + (xLen + n) + 1 ↦ dLen) *
    Assn.block (p + n + (xLen + n) + 2) spHC ≤
    Assn.block (p + n + dLen)
      (p + n + (xLen + n) + 2 + spHC - (p + n + dLen)) := by
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl
    (sh_pt_le_block _ _)) (sh_pt_le_block _ _)) le_rfl) (le_of_eq ?_)
  rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega), sh_block_add_eq (by wr_omega)]
  congr 1; wr_omega

theorem splitLargeStage2AHc_meets {w : ℕ} {p : Program} {f heavyCompP Khc : ℕ}
    (hp : p.procs[f]? = some (splitLargeStage2AHc heavyCompP))
    (hhc : Meets w p heavyCompP ((splitFindHeavyCompSpec w).withCost fun s _ =>
      Khc * (s.J.size + s.X.length + 1))) :
    Meets w p f ((splitLargeStage2AHcSpec w).withCost fun s _ =>
      Khc * (s.J.size + s.X.length + 1) + splitHeavyCompSpace s.J.n s.J.m + 250) := by
  sep_enter s with hJ hK₀V hk0L hk0Iff hwtL hwtSum hBnd hBlt hXsub
    hjFit hwtFit hbFit hxFit hinfoFit he0Fit hspFit hw6
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set spHC := splitHeavyCompSpace n m
  have hspHC_eq : 6 * n + 6 * m + 3 = spHC := (splitHeavyCompSpace_simplified n m).symm
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step; try subst hn_1
  sep_step; try subst hm_1
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_step; subst houtKPtr
  sep_step; subst houtDPtr
  sep_step; subst hhcInfo
  sep_step; subst hhcWork
  sep_step; rw [hspHC_eq] at hspHC_1; subst hspHC_1
  sep_apply s2ahc_split_free (h + s.sp41) n s.X.length spHC s.r
  have haddr_hcInfo : h + s.sp41 + n + s.X.length + n = h + s.sp41 + n + (s.X.length + n) := by wr_omega
  rw [haddr_hcInfo]
  have hhc_fit : h + s.sp41 + n + (s.X.length + n) + 2 + splitHeavyCompSpace s.J.n s.J.m + 0 < 2 ^ w := by
    dsimp [n, m, spHC] at hspFit ⊢; wr_omega
  sep_step from (⟨s.J, s.K₀, s.k0Mark, s.weights, s.B, s.X, 0⟩ : SplitHeavyCompInput)
    with hK_nd hK_le hK_eq hD_eq hD_len hD_le hY_sub hY_spec
  sep_apply (show Assn.tank (h + s.sp41 + n + (s.X.length + n) + 2 + spHC) 0 = 1 by
    simp [Assn.tank, Assn.free])
  sep_step
  sep_step
  sep_apply s2a_block_five outInfoPtr
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply s2a_merge_tail (p := h + s.sp41) (spHC := spHC) (kLen := K.length) hD_le
  have hK_sub : n - K.length = h + s.sp41 + n - (h + s.sp41 + K.length) := by wr_omega
  rw [hK_sub]
  have hret_fit : h + s.sp41 + n + (s.X.length + n) + 2 + spHC < 2 ^ w := by wr_omega
  clear hJ hK₀V hk0Iff hwtSum hBnd hBlt hXsub hspHC_eq
  sep_step
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of jPtr (Assn.le_iSup_of h (Assn.le_iSup_of wtPtr (Assn.le_iSup_of bPtr
      (Assn.le_iSup_of xPtr (Assn.le_iSup_of outInfoPtr
        (Assn.le_iSup_of K (Assn.le_iSup_of D (Assn.le_iSup_of Y le_rfl))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, rfl, hK_nd, hK_le, hK_eq, hD_eq, hD_len, hD_le, hY_sub, hY_spec⟩,
    one_mul]
  clear hK_nd hK_le hK_eq hD_eq hD_len hD_le hY_sub hY_spec hk0L hwtL hjFit hwtFit hbFit hxFit
    hinfoFit he0Fit hspFit hret_fit hw6 hw4 hw1 hK_sub haddr_hcInfo
  sep_entail

/-- Stage 2A of the large-bag branch: computes `lemma61Space`, calls `lemma61Main` to build
`(k0Mark, E₀)`, calls `splitLargeStage2AHc` to extract `K` and `D = X ++ Y`, stores
`(e0Len, outKPtr, kLen, outDPtr, dLen)` in `outInfoPtr[0..4]`, and returns the end of used space. -/
wram_def splitLargeStage2A (computeL61SpP lemma61P stage2AHcP : ℕ)
    (jPtr, srPtr, srLen, σ, wtPtr, bPtr, bLen, xPtr, xLen, outInfoPtr, h) {
  n := mem[jPtr]
  aLen := mem[srPtr]
  rPtr := srPtr + 1 + aLen
  F0 := mem[rPtr]
  cCnt := mem[rPtr + 1 + 4 * F0]
  rEncLen := srLen - (1 + aLen)
  sp41 := computeL61SpP(n, σ, F0, cCnt, rEncLen)
  e0Len := lemma61P(jPtr, srPtr, σ, h)
  retEnd := stage2AHcP(jPtr, h, sp41, wtPtr, bPtr, bLen, xPtr, xLen, e0Len, outInfoPtr)
  return retEnd
}

/-- Input bundle for `splitLargeStage2A`. -/
structure SplitLargeStage2AInput where
  J : Graph
  A : List ℕ
  R_surf : SurfaceRendition
  σ : ℕ
  weights : List ℕ
  B : List ℕ
  X : List ℕ
  r : ℕ

/-- Cost of `splitLargeStage2A`. -/
def splitLargeStage2ACost (K41 Khc : ℕ) (s : SplitLargeStage2AInput) : ℕ :=
  K41 * lemma61CostShape ⟨s.J, s.A, s.R_surf, s.σ, 0⟩ +
  Khc * (s.J.size + s.X.length + 1) +
  lemma61Space s.σ s.J.n s.R_surf.map.F s.R_surf.cells.length s.R_surf.encode.length +
  splitHeavyCompSpace s.J.n s.J.m +
  25 * (Nat.clog 2 s.J.n + 1) + 700

/-- Specification of `splitLargeStage2A`. -/
def splitLargeStage2ASpec (w : ℕ) : Spec SplitLargeStage2AInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ) (outInfoPtr : ℕ) (h : ℕ),
      let sp2A := splitLargeStage2ASpace s.σ s.J.n s.J.m s.X.length
        s.R_surf.map.F s.R_surf.cells.length s.R_surf.encode.length
      ⌜args = [jPtr, srPtr, (surfaceWords s.A s.R_surf).length, s.σ,
          wtPtr, bPtr, s.B.length, xPtr, s.X.length, outInfoPtr, h] ∧
        s.J.IsValid ∧ 1 ≤ s.J.n ∧
        s.A.toFinset ⊆ Finset.range s.J.n ∧ s.A.toFinset.card ≤ s.σ ∧
        s.R_surf.IsRenditionOff s.J s.A.toFinset ∧
        s.R_surf.DepthAtMost s.J s.σ ∧ s.R_surf.breadth ≤ s.σ ∧ s.R_surf.DisjointVortexDisks ∧
        s.weights.length = s.J.n ∧ s.weights.sum < 2 ^ w ∧
        s.B.Nodup ∧ (∀ v ∈ s.B, v < s.J.n) ∧
        s.X.toFinset ⊆ Finset.range s.J.n ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        srPtr + (surfaceWords s.A s.R_surf).length < 2 ^ w ∧
        wtPtr + s.J.n < 2 ^ w ∧ bPtr + s.B.length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧ outInfoPtr + 5 < 2 ^ w ∧
        h + sp2A + s.r < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.list xPtr s.X *
      Assn.block outInfoPtr 5 *
      Assn.free h (sp2A + s.r)
  post := fun s args retEnd =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (wtPtr : ℕ) (bPtr : ℕ) (xPtr : ℕ) (outInfoPtr : ℕ) (h : ℕ)
      (k0Mark : List ℕ) (K₀ : Finset ℕ) (E₀ : AlmostEmbedding)
      (outKPtr : ℕ) (outDPtr : ℕ) (K : List ℕ) (D : List ℕ) (Y : Finset ℕ),
      let sp41 := lemma61Space s.σ s.J.n s.R_surf.map.F s.R_surf.cells.length s.R_surf.encode.length
      let sp2A := splitLargeStage2ASpace s.σ s.J.n s.J.m s.X.length
        s.R_surf.map.F s.R_surf.cells.length s.R_surf.encode.length
      ⌜args = [jPtr, srPtr, (surfaceWords s.A s.R_surf).length, s.σ,
          wtPtr, bPtr, s.B.length, xPtr, s.X.length, outInfoPtr, h] ∧
        retEnd = h + sp2A ∧ outKPtr = h + sp41 ∧ outDPtr = outKPtr + s.J.n ∧
        s.J.n + E₀.encode.length ≤ sp41 ∧
        E₀.encode.length ≤ lemma61E0Cap s.σ s.J.n s.R_surf.map.F s.R_surf.cells.length ∧
        k0Mark.length = s.J.n ∧
        (∀ u < s.J.n, k0Mark.getD u 0 ≠ 0 ↔ u ∈ K₀) ∧
        Lemma61Result s.J s.A s.R_surf s.σ K₀ E₀ ∧
        K.Nodup ∧ K.length ≤ s.J.n ∧ K.toFinset = K₀ ∪ Y ∧
        D.toFinset = s.X.toFinset ∪ Y ∧ D.length = s.X.length + Y.card ∧
        D.length ≤ s.X.length + s.J.n ∧ Y ⊆ s.B.toFinset ∧
        ((∃ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ K₀),
            s.weights.sum < 2 * ∑ u ∈ s.J.compOff K₀ w₀ hw₀, s.weights.getD u 0 ∧
            Y = s.B.toFinset ∩ s.J.compOff K₀ w₀ hw₀) ∨
          ((∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ K₀),
            2 * ∑ u ∈ s.J.compOff K₀ w₀ hw₀, s.weights.getD u 0 ≤ s.weights.sum) ∧ Y = ∅))⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list wtPtr s.weights *
      Assn.list bPtr s.B *
      Assn.list xPtr s.X *
      (outInfoPtr ↦ E₀.encode.length) *
      (outInfoPtr + 1 ↦ outKPtr) *
      (outInfoPtr + 2 ↦ K.length) *
      (outInfoPtr + 3 ↦ outDPtr) *
      (outInfoPtr + 4 ↦ D.length) *
      Assn.list h k0Mark *
      Assn.list (h + s.J.n) E₀.encode *
      Assn.block (h + s.J.n + E₀.encode.length) (outKPtr - (h + s.J.n + E₀.encode.length)) *
      Assn.list outKPtr K *
      Assn.block (outKPtr + K.length) (outDPtr - (outKPtr + K.length)) *
      Assn.list outDPtr D *
      Assn.block (outDPtr + D.length) (retEnd - (outDPtr + D.length)) *
      Assn.free retEnd s.r

theorem splitLargeStage2A_meets {w : ℕ} {p : Program}
    {f computeL61SpP lemma61P stage2AHcP K41 Khc : ℕ}
    (hp : p.procs[f]? = some (splitLargeStage2A computeL61SpP lemma61P stage2AHcP))
    (hsp41 : Meets w p computeL61SpP ((splitComputeL61SpaceSpec w).withCost fun (n, _, _, _, _) _ =>
      25 * (Nat.clog 2 n + 1) + 180))
    (hl61 : Meets w p lemma61P ((lemma61Spec w).withCost fun s _ => K41 * lemma61CostShape s))
    (hhc : Meets w p stage2AHcP ((splitLargeStage2AHcSpec w).withCost fun s _ =>
      Khc * (s.J.size + s.X.length + 1) + splitHeavyCompSpace s.J.n s.J.m + 250)) :
    Meets w p f ((splitLargeStage2ASpec w).withCost fun s _ => splitLargeStage2ACost K41 Khc s) := by
  sep_enter s with hJ hn1 hAsub hAcard hR hdepth hbreadth hdisj hwtL hwtSum hBnd hBlt hXsub
    hjFit hsrFit hwtFit hbFit hxFit hinfoFit hspFit
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set F0 := s.R_surf.map.F
  wr_set cCnt := s.R_surf.cells.length
  wr_set rEncLen := s.R_surf.encode.length
  wr_set sp41 := lemma61Space s.σ n F0 cCnt rEncLen
  wr_set spHC := splitHeavyCompSpace n m
  wr_set sp2A := splitLargeStage2ASpace s.σ n m s.X.length F0 cCnt rEncLen
  have hsp2A_eq : sp2A = sp41 + (n + (s.X.length + n) + 2 + spHC) := by
    unfold sp2A splitLargeStage2ASpace; wr_omega
  have hw6 : 6 < 2 ^ w := by
    have : 86 * n ≤ lemma61VortWorkSpace s.σ n cCnt rEncLen := by unfold lemma61VortWorkSpace; wr_omega
    have : lemma61VortWorkSpace s.σ n cCnt rEncLen ≤ sp41 := by unfold sp41 lemma61Space; wr_omega
    wr_omega
  have hw4 : 4 < 2 ^ w := by wr_omega
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hsrLen_eq : (surfaceWords s.A s.R_surf).length = 1 + s.A.length + rEncLen := by
    unfold surfaceWords encList; simp [rEncLen]; wr_omega
  have hrEnc_sub : (surfaceWords s.A s.R_surf).length - (1 + s.A.length) = rEncLen := by wr_omega
  have h4F0_lt : srPtr + 1 + s.A.length + 1 + 4 * F0 < 2 ^ w := by
    have hRlen : rEncLen = 1 + 4 * F0 + 1 + (s.R_surf.cells.flatMap Cell.encode).length := by
      unfold rEncLen SurfaceRendition.encode NodeMap.encode Map.encode; simp [F0]; wr_omega
    wr_omega
  have hσQuad : 2 * (2 * s.σ + 1) * (2 * s.σ + 1) + 2 * s.σ + 30 < 2 ^ w := by
    have h1 : 2 * (2 * s.σ + 1) * (2 * s.σ + 1) + 2 * s.σ + 4 ≤
        (2 * (2 * s.σ + 1) ^ 2 + 2 * s.σ + 4) * n := by
      rw [sq, ← Nat.mul_assoc 2]; exact Nat.le_mul_of_pos_right _ hn1
    have h2 : 86 * n ≤ lemma61VortWorkSpace s.σ n cCnt rEncLen := by
      unfold lemma61VortWorkSpace; wr_omega
    have h3 : lemma61E0Cap s.σ n F0 cCnt + lemma61VortWorkSpace s.σ n cCnt rEncLen ≤ sp41 := by
      unfold sp41 lemma61Space; wr_omega
    have h4 : (2 * (2 * s.σ + 1) ^ 2 + 2 * s.σ + 4) * n ≤ lemma61E0Cap s.σ n F0 cCnt := by
      unfold lemma61E0Cap; wr_omega
    wr_omega
  -- Read headers
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step; try subst hn_1
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_apply s2_surfaceWords_split_hdr srPtr s.A s.R_surf
  sep_step; try subst haLen
  sep_step; try subst hrPtr
  sep_step; try subst hF0_1
  sep_step; try subst hcCnt_1
  sep_apply (s2_surfaceWords_split_hdr srPtr s.A s.R_surf).symm
  sep_step; rw [hrEnc_sub] at hrEncLen_1; subst hrEncLen_1
  -- Compute `sp41` and split `Assn.free h (sp2A + s.r)`
  sep_step from (n, s.σ, F0, cCnt, rEncLen) with hsp41_eq
  subst hsp41_eq
  sep_apply (show Assn.free h (sp2A + s.r) =
      Assn.free h (sp41 + ((n + (s.X.length + n) + 2 + spHC) + s.r)) by congr 1; wr_omega)
  sep_apply s2_free_split h sp41 _
  sep_apply sh_free_to_tank h sp41
  sep_apply (show Assn.tank h sp41 = Assn.tank h (sp41 + 0) by simp)
  -- Call `lemma61P`
  have hl61_fit : h + lemma61Space s.σ s.J.n s.R_surf.map.F s.R_surf.cells.length s.R_surf.encode.length + 0 < 2 ^ w := by
    dsimp [n, F0, cCnt, rEncLen, sp41] at hspFit hsp2A_eq ⊢; wr_omega
  sep_step from (⟨s.J, s.A, s.R_surf, s.σ, 0⟩ : Lemma61Input)
    with he0Cap_le hk0L hk0Iff hL61Res he0Len_eq
  subst he0Len_eq
  sep_apply (show Assn.tank (h + sp41) 0 = 1 by simp [Assn.tank, Assn.free])
  -- Call `stage2AHcP`
  have hK₀V : K₀ ⊆ Finset.range n := hL61Res.choose_spec.2.1
  have he0_le_sp41 : n + E₀.encode.length ≤ sp41 := by
    have he0' : E₀.encode.length ≤ lemma61E0Cap s.σ n F0 cCnt := he0Cap_le
    unfold sp41 lemma61Space; wr_omega
  have hhc_fit : h + sp41 + (s.J.n + (s.X.length + s.J.n) + 2 + splitHeavyCompSpace s.J.n s.J.m) + s.r < 2 ^ w := by
    dsimp [n, m, spHC] at hspFit hsp2A_eq ⊢; wr_omega
  sep_step from (⟨s.J, K₀, k0Mark, s.weights, s.B, s.X, sp41, E₀.encode.length, s.r⟩ : SplitStage2AHcInput)
    with hK_nd hK_le hK_eq hD_eq hD_len hD_le hY_sub hY_spec hret_hc
  subst hret_hc
  have hret_eq : h + sp41 + s.J.n + (s.X.length + s.J.n) + 2 + splitHeavyCompSpace s.J.n s.J.m = h + sp2A := by
    dsimp [n, m, spHC] at hsp2A_eq ⊢; wr_omega
  have he0_sub : sp41 - n - E₀.encode.length = h + sp41 - (h + n + E₀.encode.length) := by wr_omega
  rw [he0_sub]
  clear hAcard hR hdepth hbreadth hdisj hwtSum h4F0_lt hσQuad hK₀V hsp2A_eq hsrLen_eq hrEnc_sub
  sep_step
  refine le_trans ?_ (Assn.mul_le_mul_of_le
    (Assn.le_iSup_of jPtr (Assn.le_iSup_of srPtr (Assn.le_iSup_of wtPtr (Assn.le_iSup_of bPtr
      (Assn.le_iSup_of xPtr (Assn.le_iSup_of outInfoPtr (Assn.le_iSup_of h
        (Assn.le_iSup_of k0Mark (Assn.le_iSup_of K₀ (Assn.le_iSup_of E₀
          (Assn.le_iSup_of (h + sp41) (Assn.le_iSup_of (h + sp41 + n)
            (Assn.le_iSup_of K (Assn.le_iSup_of D (Assn.le_iSup_of Y le_rfl))))))))))))))) le_rfl)
  rw [Assn.pure_of_holds ⟨rfl, hret_eq, rfl, rfl, he0_le_sp41, he0Cap_le, hk0L, hk0Iff, hL61Res,
    hK_nd, hK_le, hK_eq, hD_eq, hD_len, hD_le, hY_sub, hY_spec⟩, one_mul]
  clear hJ hAsub hBnd hBlt hXsub hk0Iff hL61Res hK_nd hK_eq hD_eq hY_sub hY_spec
    he0Cap_le hk0L hK_le hD_len hD_le hret_eq he0_le_sp41 he0_sub
    hjFit hsrFit hwtFit hbFit hxFit hinfoFit hspFit hn1 hwtL hw6 hw4 hw1
  sep_entail
  unfold splitLargeStage2ACost
  dsimp only [n, m, F0, cCnt, rEncLen, sp41, spHC]
  clear * -
  push_cast; wr_omega

end MinorDecomp
