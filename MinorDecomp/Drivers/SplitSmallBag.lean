module

public import MinorDecomp.Drivers.SplitBound
public import MinorDecomp.Torso.Lemma71Math
public import MinorDecomp.Torso.TorsoBuildAlgo
public import MinorDecomp.Society.OrderedBagsParts
public import MinorDecomp.Folio.Contract
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Basic helper procedures and small-bag branch for Lemma 5.1 (`SplitSmallBag`)

This file implements and verifies the first group of deterministic helper procedures for
`SplitMain.lean` (Lemma 5.1, Balanced split):

1. `splitLinFactor`: computable linear drawing-size factor `L(H)` for `SplitContract`, together
   with `lemma71LinFactor_mono_a` and `computable_splitLinFactorOf`.
2. Shared `sh_*` array/block lemmas reused by `SplitHeavyCompProcs` and `SplitHelpers`.
3. `splitComputeHR`: evaluates `(splitH σ Q, splitR σ Q)` at runtime using `splitForcingBound`.
4. `splitZeroCase`: emits `splitWords [] [] none = [0, 0, 0]` when `J.n = 0`.
5. `splitSmallBag`: handles the small centroid bag branch (`|B| ≤ R`), calling `buildTorsoEdges`
   with `degBound = 7 * R` and emitting `splitWords B F_graph.edges none`.
6. `splitSkipConcreteRow`: advances past `R_row.encode` inside `R_row.encode ++ W_row.encode`.
7. `splitClog2`: computes `Nat.clog 2 n` in `O(log(n + 1))` steps.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. Linear drawing-size factor `splitLinFactor` -/

/-- Linear encoding-size factor for the almost embedding returned by Lemma 5.1:
`E'.encode.length ≤ splitLinFactor σ Q * ((K.toFinset ∪ X.toFinset).card + edges.length + 1)`. -/
def splitLinFactor (s q : ℕ) : ℕ :=
  lemma71LinFactor (4 * s + 3 + 6 * splitR s q) s (2 * s + 1) s

/-- Target-indexed linear drawing-size factor `L(H) = splitLinFactor (σ H) (Q H)`. -/
def splitLinFactorOf (σ Q : List ℕ → ℕ) (target : List ℕ) : ℕ :=
  splitLinFactor (σ target) (Q target)

theorem lemma71LinFactor_mono_a {a₁ a₂ b w σ : ℕ} (h : a₁ ≤ a₂) :
    lemma71LinFactor a₁ b w σ ≤ lemma71LinFactor a₂ b w σ := by
  unfold lemma71LinFactor
  have h1 : (a₁ + 3 * b) * w ≤ (a₂ + 3 * b) * w := Nat.mul_le_mul_right w (by wr_omega)
  have h2 : (a₁ + 1) * w ≤ (a₂ + 1) * w := Nat.mul_le_mul_right w (by wr_omega)
  wr_omega

theorem computable_splitLinFactorOf {σ Q : List ℕ → ℕ} (hσ : Computable σ) (hQ : Computable Q) :
    Computable (splitLinFactorOf σ Q) := by
  unfold splitLinFactorOf splitLinFactor lemma71LinFactor
  have hR := computable_splitROf hσ hQ
  have ha : Computable (fun t => 4 * σ t + 3 + 6 * splitR (σ t) (Q t)) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 4) hσ) (Computable.const 3))
      (Primrec.nat_mul.to_comp.comp (Computable.const 6) hR)
  have hw : Computable (fun t => 2 * σ t + 1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hσ) (Computable.const 1)
  have ht1 : Computable (fun t => (4 * σ t + 3 + 6 * splitR (σ t) (Q t) + 3 * σ t) * (2 * σ t + 1)) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp ha (Primrec.nat_mul.to_comp.comp (Computable.const 3) hσ)) hw
  have ht2 : Computable (fun t => (4 * σ t + 3 + 6 * splitR (σ t) (Q t) + 1) * (2 * σ t + 1)) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp ha (Computable.const 1)) hw
  have ht3 : Computable (fun t => 5 * σ t) := Primrec.nat_mul.to_comp.comp (Computable.const 5) hσ
  have ht4 : Computable (fun t => 40 * σ t) := Primrec.nat_mul.to_comp.comp (Computable.const 40) hσ
  exact Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_add.to_comp.comp ha ht1) ht2) ht3) ht4)
    (Computable.const 50)

/-! ## 2. Shared array / block helpers -/

lemma sh_getD_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i]'hi := List.getD_eq_getElem l 0 hi

lemma sh_getD_set {l : List ℕ} {i j v : ℕ} (hi : i < l.length) :
    (l.set i v).getD j 0 = if j = i then v else l.getD j 0 := by
  by_cases hj : j < l.length
  · rw [sh_getD_lt (by simpa using hj), sh_getD_lt hj, List.getElem_set]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : i ≠ j := Ne.symm hji; simp [hji, hne]
  · have hne : j ≠ i := by wr_omega
    rw [List.getD_eq_default _ _ (by simp; wr_omega), List.getD_eq_default _ _ (by wr_omega)]
    simp [hne]

lemma sh_block_split (a k m : ℕ) :
    Assn.block a (k + m) = Assn.block a k * Assn.block (a + k) m :=
  Assn.block_add a k m

lemma sh_block_add_eq {a b k m : ℕ} (h : b = a + k) :
    Assn.block a k * Assn.block b m = Assn.block a (k + m) := by
  subst h; exact (Assn.block_add a k m).symm

lemma sh_list_of_block (a n : ℕ) :
    Assn.block a n ≤ ⨆ l : List ℕ, ⌜l.length = n⌝ * Assn.list a l :=
  Assn.block_le_iff.mpr fun l hl => by
    refine Assn.le_iSup_of l ?_; rw [Assn.pure_of_holds hl, one_mul]

lemma sh_pt_le_block (a v : ℕ) : (a ↦ v) ≤ Assn.block a 1 := by
  rw [← Assn.list_singleton]; exact Assn.list_le_block rfl

lemma sh_free_to_tank (p k : ℕ) :
    Assn.free p k ≤ Assn.tank p k * $ (-(k : ℤ)) := by
  rw [Assn.tank, mul_assoc, ← Assn.credits_add]; simp

lemma sh_free_le_gc (a k : ℕ) : Assn.free a k ≤ Assn.gc := by
  rw [Assn.free]; exact (Assn.noDebt_list a (List.replicate k 0)).le_gc

lemma sh_incAssn_le_block (a : ℕ) {G : Graph} (hG : G.IsValid) :
    incAssn a (a + G.n + 1) (a + G.n + 1 + (G.m + G.m)) G ≤
      Assn.block a (G.n + 1 + (G.m + G.m) + (G.m + G.m)) := by
  rw [Wram.incAssn_eq, ← adj_eq]
  have h1 := Assn.list_le_block (a := a) (length_offsets G.n (incNbrList G))
  have h2 : Assn.list (a + G.n + 1) (targets G.n (incNbrList G)) ≤
      Assn.block (a + (G.n + 1)) (G.m + G.m) := by
    rw [show a + (G.n + 1) = a + G.n + 1 by wr_omega]
    exact Assn.list_le_block (by rw [length_targets, Wram.start_incNbrList_eq hG])
  have h3 : Assn.list (a + G.n + 1 + (G.m + G.m)) (targets G.n (incEidList G)) ≤
      Assn.block (a + (G.n + 1 + (G.m + G.m))) (G.m + G.m) := by
    rw [show a + (G.n + 1 + (G.m + G.m)) = a + G.n + 1 + (G.m + G.m) by wr_omega]
    exact Assn.list_le_block (Wram.length_targets_incEidList hG)
  have h12 := le_trans (Assn.mul_le_mul_of_le h1 h2) (le_of_eq (sh_block_add_eq rfl))
  exact le_trans (Assn.mul_le_mul_of_le h12 h3) (le_of_eq (sh_block_add_eq rfl))

lemma sh_markListRun_getD_ne_zero {ms xs : List ℕ} (hxs : ∀ x ∈ xs, x < ms.length)
    {v : ℕ} (hv : v < ms.length) :
    (markListRun ms xs).getD v 0 ≠ 0 ↔ ms.getD v 0 ≠ 0 ∨ v ∈ xs := by
  induction xs generalizing ms with
  | nil => simp [markListRun]
  | cons x xs' ih =>
    have hx : x < ms.length := hxs x (List.mem_cons_self ..)
    change (markListRun (ms.set x 1) xs').getD v 0 ≠ 0 ↔ ms.getD v 0 ≠ 0 ∨ v ∈ x :: xs'
    rw [ih (fun y hy => by simpa using hxs y (List.mem_cons_of_mem x hy)) (by simpa using hv),
      sh_getD_set hx, List.mem_cons]
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx]

lemma sh_graph_encode_split (p : ℕ) (G : Graph) :
    Assn.list p G.encode = (p ↦ G.n) * (p + 1 ↦ G.m) * Assn.list (p + 2) (edgeCells G.edges) := by
  have h1 : encPairs G.edges = G.m :: edgeCells G.edges := rfl
  simp only [Graph.encode, h1, Assn.list_cons, Nat.add_assoc, mul_assoc]

/-! ## 3. `splitComputeHR`: compute `(splitH s q, splitR s q)` at runtime -/

/-- Compute `h = splitH s q` and `R = splitR s q` using `splitForcingBound` (`forcingP`),
writing `h` at `outHR` and `R` at `outHR + 1`. -/
wram_def splitComputeHR (forcingP : ℕ) (s, q, outHR) {
  g := q + q
  g2 := g * g
  g4 := g2 * g2
  a0 := 6144 * g4
  aSq := a0 * a0
  bpl := forcingP(aSq)
  r1 := s + s + s + 4
  r2 := 30 * bpl + 3
  if r1 < r2 {
    hVal := r2
  } else {
    hVal := r1
  }
  rVal := hVal + hVal + hVal
  mem[outHR] := hVal
  mem[outHR + 1] := rVal
  return 0
}

/-- Specification of `splitComputeHR`. -/
def splitComputeHRSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (s, q) args => ⨆ outHR : ℕ,
    ⌜args = [s, q, outHR] ∧ 10 ≤ s ∧ 3 * s + 5 ≤ q ∧
      splitR s q < 2 ^ w ∧ outHR + 2 < 2 ^ w⌝ *
    Assn.block outHR 2
  post := fun (s, q) args ret => ⨆ outHR : ℕ,
    ⌜args = [s, q, outHR] ∧ ret = 0⌝ *
    (outHR ↦ splitH s q) * (outHR + 1 ↦ splitR s q)

theorem splitComputeHR_meets {w : ℕ} {p : Program} {f forcingP : ℕ}
    (hp : p.procs[f]? = some (splitComputeHR forcingP))
    (hforc : Meets w p forcingP ((splitForcingBoundSpec w).withCost fun n _ => 1000 * n + 80)) :
    Meets w p f ((splitComputeHRSpec w).withCost fun (_s, q) _ =>
      1000 * (splitA q * splitA q) + 220) := by
  sep_enter ⟨s, q⟩ with hs hq hRFit houtFit
  wr_set G := splitG q
  wr_set A0 := splitA q
  wr_set ASq := A0 * A0
  wr_set Bpl := planarForcingBound ASq
  wr_set HVal := splitH s q
  wr_set RVal := splitR s q
  have hch := split_param_chain hs hq
  change 0 < ASq ∧ 15 * ASq < 2 ^ (15 * ASq) ∧ 2 ^ (15 * ASq) ≤ Bpl ∧
    G < A0 ∧ A0 < ASq ∧ 15 * ASq < Bpl ∧ Bpl < HVal ∧ HVal < RVal ∧ RVal < splitBeta s q ∧
    s < q ∧ q < G at hch
  have h6144_lt : 6144 < 2 ^ w := by
    have : 6144 ≤ A0 := by
      unfold A0 splitA
      have : 1 ≤ G ^ 4 := Nat.one_le_pow 4 G (by wr_omega)
      wr_nlinarith
    wr_omega
  have h30bpl_le : 30 * Bpl + 3 ≤ HVal := le_max_right _ _
  have hg4_le_A0 : G ^ 4 ≤ A0 := by unfold A0 splitA; change G ^ 4 ≤ 6144 * G ^ 4; wr_omega
  have hg2_fit : G * G < 2 ^ w := by
    have h1 : G * G ≤ G ^ 4 := by
      have h4 : G ^ 4 = (G * G) * (G * G) := by ring
      have hpos : 1 ≤ G * G := by wr_nlinarith
      wr_nlinarith
    wr_omega
  have hg4_eq : (G * G) * (G * G) = G ^ 4 := by ring
  sep_apply sh_block_split outHR 1 1
  sep_apply sh_list_of_block outHR 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outHR z0
  sep_apply sh_list_of_block (outHR + 1) 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z1, rfl⟩
  sep_apply Assn.list_singleton (outHR + 1) z1
  have hg_eq : q + q = G := by unfold G splitG; wr_omega
  sep_step; rw [hg_eq]
  sep_step
  have hg4_fit : (G * G) * (G * G) < 2 ^ w := by rw [hg4_eq]; wr_omega
  sep_step; rw [hg4_eq] at hg4; subst hg4
  have ha0_eq : 6144 * G ^ 4 = A0 := rfl
  sep_step; rw [ha0_eq] at ha0; subst ha0
  sep_step
  sep_step from ASq
  have hr1_eq : s + s + s + 4 = splitRho s + 1 := by unfold splitRho; wr_omega
  have hr1_fit : s + s + s + 4 < 2 ^ w := by wr_omega
  sep_step; rw [hr1_eq] at hr1; subst hr1
  sep_step; subst hr2
  sep_step
  sep_step
  have hh_eq : 30 * Bpl + 3 = HVal := by
    unfold HVal splitH; dsimp only [Bpl, ASq, A0, G] at hcond ⊢; wr_omega
  rw [hh_eq] at hhVal; subst hhVal
  have hr_eq : HVal + HVal + HVal = RVal := by unfold RVal splitR; wr_omega
  sep_step; rw [hr_eq] at hrVal; subst hrVal
  sep_run

/-! ## 4. `splitZeroCase`: handle the empty graph `J.n = 0` -/

/-- Emit `splitWords [] [] none = [0, 0, 0]` at `h + 2` with header `(h + 2, 3)` at `(h, h + 1)`,
returning `h + 5`. -/
wram_def splitZeroCase (h) {
  mem[h] := h + 2
  mem[h + 1] := 3
  mem[h + 2] := 0
  mem[h + 3] := 0
  mem[h + 4] := 0
  return h + 5
}

/-- Mathematical correctness of the empty split when `J.n = 0`. -/
theorem splitResult_zero {H J : Graph} {X weights : List ℕ} {R β : ℕ}
    (hJ0 : J.n = 0) (hXsub : X.toFinset ⊆ Finset.range J.n) :
    SplitResult H J X weights R β [] [] none := by
  have hX0 : X.toFinset = ∅ := by
    rw [hJ0, Finset.range_zero, Finset.subset_empty] at hXsub; exact hXsub
  refine ⟨List.nodup_nil, by simp, fun v hv => by wr_omega, by simp, fun _ h => by simp at h,
    fun u v => ?_, by simp [hX0]⟩
  constructor
  · intro hadj
    rcases hadj.2 with htor | ⟨huX, _⟩
    · have hu := htor.2.1; simp [hX0] at hu
    · simp [hX0] at huX
  · rintro ⟨_, h, _⟩; simp at h

/-- Specification of `splitZeroCase`. -/
def splitZeroCaseSpec (w : ℕ) : Spec (Graph × Graph × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (_H, J, X, _weights, _R, _β, bud, r) args => ⨆ h : ℕ,
    ⌜args = [h] ∧ J.n = 0 ∧ X.toFinset ⊆ Finset.range J.n ∧
      5 ≤ bud ∧ h + bud + r < 2 ^ w⌝ *
    Assn.free h (bud + r)
  post := fun (H, J, X, weights, R, β, bud, r) args v => ⨆ h : ℕ,
    let out := splitWords [] [] none
    ⌜args = [h] ∧ h + 2 ≤ h + 2 ∧ (h + 2) + out.length ≤ v ∧ v ≤ h + bud ∧
      SplitResult H J X weights R β [] [] none⌝ *
    (h ↦ h + 2) * (h + 1 ↦ out.length) * Assn.block (h + 2) 0 *
    Assn.list (h + 2) out * Assn.block (h + 2 + out.length) (v - (h + 2 + out.length)) *
    Assn.free v r

theorem splitZeroCase_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitZeroCase) :
    Meets w p f ((splitZeroCaseSpec w).withCost fun _ _ => 60) := by
  sep_enter ⟨H, J, X, weights, R, β, bud, r⟩ with hJ0 hXsub h5 hfit
  have hsp : bud + r = 5 + (r + (bud - 5)) := by wr_omega
  rw [hsp]
  sep_apply Assn.free_add h 5 (r + (bud - 5))
  have h5l : Assn.list h (List.replicate 5 0) =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) := by
    simp [List.replicate, Assn.list_cons, Assn.list_nil, mul_assoc]
  sep_apply h5l
  sep_step; sep_step; sep_step; sep_step; sep_step
  have hout : splitWords [] [] none = [0, 0, 0] := rfl
  have hl3 : (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) =
      Assn.list (h + 2) (splitWords [] [] none) := by
    rw [hout]; simp [Assn.list_cons, Assn.list_nil, mul_assoc]
  sep_apply hl3
  sep_apply Assn.free_add' (h + 5) r (bud - 5)
  have hres := splitResult_zero (H := H) (weights := weights) (R := R) (β := β) hJ0 hXsub
  rw [show (3 : ℕ) = (splitWords [] [] none).length by rw [hout]; rfl]
  sep_run
  rw [show (splitWords [] [] none).length = 3 by rw [hout]; rfl, show h + 5 - (h + 2 + 3) = 0 by wr_omega,
    Assn.block_zero, Assn.block_zero, one_mul, one_mul]
  exact le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by wr_omega)) (sh_free_le_gc _ _))
    (by rw [Assn.gc_mul_gc])

/-! ## 5. `splitSmallBag`: small centroid bag branch (`|B| ≤ R`) -/

/-- Scratch space (in words) of `splitSmallBag`. -/
def splitSmallBagSpace (n m R xLen : ℕ) : ℕ :=
  let mCap := torsoCandCap m (7 * R) xLen
  n + (2 + 2 * mCap) + torsoBuildSpace n m (7 * R) xLen

/-- Output capacity (in words) of `splitSmallBag`. -/
def splitSmallBagOutCap (n m R xLen : ℕ) : ℕ :=
  3 + n + 2 * torsoCandCap m (7 * R) xLen

/-- Small-bag branch of Lemma 5.1 (`|B| ≤ R`): builds `F_graph` for
`addClique (J.torso (B ∪ X)) X` via `buildTorsoEdges` with `degBound = 7 * R`, emits
`splitWords B F_graph.edges none` at `outPtr`, and returns its encoded length. -/
wram_def splitSmallBag (fillP markP buildTorsoP copyP : ℕ)
    (jPtr, xPtr, xLen, bPtr, bLen, R, outPtr, h) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  degB := 7 * R
  mCap := m + degB * (m + m) + xLen * xLen
  mPtr := h
  fOutPtr := mPtr + n
  tbWork := fOutPtr + 2 + mCap + mCap
  tmp := fillP(mPtr, n, 0)
  tmp := markP(bPtr, bLen, mPtr)
  tmp := markP(xPtr, xLen, mPtr)
  mOut := buildTorsoP(jPtr, mPtr, xPtr, xLen, degB, fOutPtr, tbWork)
  mem[outPtr] := bLen
  tmp := copyP(bPtr, outPtr + 1, bLen)
  tmp := copyP(fOutPtr + 1, outPtr + 1 + bLen, 1 + mOut + mOut)
  mem[outPtr + 1 + bLen + 1 + mOut + mOut] := 0
  return 3 + bLen + mOut + mOut
}

/-- Input bundle for `splitSmallBag`. -/
structure SplitSmallBagInput where
  H : Graph
  J : Graph
  X : List ℕ
  weights : List ℕ
  σ : ℕ
  Q : ℕ
  D_lean : TreeDecomp
  owner : ℕ → Fin D_lean.k
  t₀ : Fin D_lean.k
  B : List ℕ
  r : ℕ

/-- Specification of `splitSmallBag`. -/
def splitSmallBagSpec (w : ℕ) : Spec SplitSmallBagInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (xPtr : ℕ) (bPtr : ℕ) (outPtr : ℕ) (h : ℕ),
    let R := splitR s.σ s.Q
    let outCap := splitSmallBagOutCap s.J.n s.J.m R s.X.length
    let sp := splitSmallBagSpace s.J.n s.J.m R s.X.length
    ⌜args = [jPtr, xPtr, s.X.length, bPtr, s.B.length, R, outPtr, h] ∧
      s.J.IsValid ∧ s.X.toFinset ⊆ Finset.range s.J.n ∧ s.weights.length = s.J.n ∧
      s.X.length ≤ 6 * R ∧ s.D_lean.IsTreeDecomposition s.J ∧
      s.D_lean.IsWeightOwner s.J s.owner ∧
      s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
      s.B.Nodup ∧ s.B.toFinset = s.D_lean.bag s.t₀ ∧ s.B.length ≤ R ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      outPtr + outCap < 2 ^ w ∧
      h + sp + s.r < 2 ^ w ∧ 4 < 2 ^ w ∧ 7 * R < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list xPtr s.X *
    Assn.list bPtr s.B *
    Assn.block outPtr outCap *
    Assn.tank h (sp + s.r)
  post := fun s args outLen => ⨆ (jPtr : ℕ) (xPtr : ℕ) (bPtr : ℕ) (outPtr : ℕ) (h : ℕ)
      (edges : List (ℕ × ℕ)),
    let R := splitR s.σ s.Q
    let β := splitBeta s.σ s.Q
    let out := splitWords s.B edges none
    let outCap := splitSmallBagOutCap s.J.n s.J.m R s.X.length
    let sp := splitSmallBagSpace s.J.n s.J.m R s.X.length
    ⌜args = [jPtr, xPtr, s.X.length, bPtr, s.B.length, R, outPtr, h] ∧
      outLen = out.length ∧ out.length ≤ outCap ∧
      SplitResult s.H s.J s.X s.weights R β s.B edges none⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list xPtr s.X *
    Assn.list bPtr s.B *
    Assn.list outPtr out *
    Assn.block (outPtr + out.length) (outCap - out.length) *
    Assn.block h sp * Assn.tank (h + sp) s.r

/-- Back half of `splitSmallBag_meets`: writes `splitWords s.B F_graph.edges none` into `outPtr`,
merges scratch blocks into `Assn.block h sp`, and returns `out.length`. -/
private lemma splitSmallBag_emit {w : ℕ} {p : Program} {copyP : ℕ}
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    {s : SplitSmallBagInput} {R0 β0 jPtr xPtr bPtr outPtr h tmp : ℕ} {budget : ℤ}
    {markP : List ℕ} {F_graph : Graph}
    (hBlen_le_n : s.B.length ≤ s.J.n) (hmarkP_len : markP.length = s.J.n)
    (hFm_le : F_graph.m ≤ torsoCandCap s.J.m (7 * R0) s.X.length)
    (hres : SplitResult s.H s.J s.X s.weights R0 β0 s.B F_graph.edges none)
    (houtFit : outPtr + splitSmallBagOutCap s.J.n s.J.m R0 s.X.length < 2 ^ w)
    (hw4 : 4 < 2 ^ w)
    (hbud : ((17 * s.B.length + 10) + (17 * (1 + F_graph.m + F_graph.m) + 10) + 70 : ℤ) ≤ budget) :
    let n0 := s.J.n; let m0 := s.J.m
    let degB0 := 7 * R0; let mCap0 := torsoCandCap m0 degB0 s.X.length
    let spTB := torsoBuildSpace n0 m0 degB0 s.X.length
    let outCap := splitSmallBagOutCap n0 m0 R0 s.X.length
    let sp := splitSmallBagSpace n0 m0 R0 s.X.length
    SE w p ["jPtr", "xPtr", "xLen", "bPtr", "bLen", "R", "outPtr", "h",
            "n", "m", "degB", "mCap", "mPtr", "fOutPtr", "tbWork", "tmp", "mOut"]
      [jPtr, xPtr, s.X.length, bPtr, s.B.length, R0, outPtr, h,
       n0, m0, degB0, mCap0, h, h + n0, h + (n0 + (2 + 2 * mCap0)), tmp, F_graph.m]
      budget
      [Assn.block outPtr outCap, Assn.list bPtr s.B,
       Assn.list jPtr s.J.encode, Assn.list h markP, Assn.list xPtr s.X,
       Assn.list (h + n0) F_graph.encode,
       Assn.block (h + n0 + F_graph.encode.length) (2 + 2 * mCap0 - F_graph.encode.length),
       Assn.block (h + (n0 + (2 + 2 * mCap0))) spTB,
       Assn.tank (h + (n0 + (2 + 2 * mCap0)) + spTB) s.r]
      (Stmt.store (Expr.reg 6) (Expr.reg 4) ;;
       Stmt.call 15 copyP [Expr.reg 3, Expr.bin BinOp.add (Expr.reg 6) (Expr.const 1), Expr.reg 4] ;;
       Stmt.call 15 copyP
         [Expr.bin BinOp.add (Expr.reg 13) (Expr.const 1),
          Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 6) (Expr.const 1)) (Expr.reg 4),
          Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.const 1) (Expr.reg 16)) (Expr.reg 16)] ;;
       Stmt.store
         (Expr.bin BinOp.add
           (Expr.bin BinOp.add
             (Expr.bin BinOp.add
               (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 6) (Expr.const 1)) (Expr.reg 4))
               (Expr.const 1))
             (Expr.reg 16))
           (Expr.reg 16))
         (Expr.const 0) ;;
       Stmt.ret
         (Expr.bin BinOp.add
           (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.const 3) (Expr.reg 4)) (Expr.reg 16))
           (Expr.reg 16)))
      (fun o _ =>
        ⨆ (jPtr' : ℕ) (xPtr' : ℕ) (bPtr' : ℕ) (outPtr' : ℕ) (h' : ℕ) (edges : List (ℕ × ℕ)),
          let out := splitWords s.B edges none
          ⌜[jPtr, xPtr, s.X.length, bPtr, s.B.length, R0, outPtr, h] =
              [jPtr', xPtr', s.X.length, bPtr', s.B.length, R0, outPtr', h'] ∧
            o.value = out.length ∧ out.length ≤ outCap ∧
            SplitResult s.H s.J s.X s.weights R0 β0 s.B edges none⌝ *
          Assn.list jPtr' s.J.encode * Assn.list xPtr' s.X * Assn.list bPtr' s.B *
          Assn.list outPtr' out * Assn.block (outPtr' + out.length) (outCap - out.length) *
          Assn.block h' sp * Assn.tank (h' + sp) s.r) := by
  intro n0 m0 degB0 mCap0 spTB outCap sp
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set out := splitWords s.B F_graph.edges none
  have hout_len : out.length = 3 + s.B.length + F_graph.m + F_graph.m := by
    unfold out splitWords encList encPairs
    simp [Graph.m, List.length_flatMap]; wr_omega
  have hout_le_cap : out.length ≤ outCap := by
    unfold outCap splitSmallBagOutCap; dsimp only [n0, m0] at *; wr_omega
  have hout_fit_out : outPtr + out.length < 2 ^ w := by
    dsimp only [outCap, n0, m0] at houtFit hout_le_cap; wr_omega
  have hout_sp : Assn.block outPtr outCap =
      Assn.block outPtr (1 + (s.B.length + ((1 + F_graph.m + F_graph.m) + (1 + (outCap - out.length))))) := by
    congr 1; wr_omega
  sep_apply hout_sp
  sep_apply sh_block_split outPtr 1 (s.B.length + ((1 + F_graph.m + F_graph.m) + (1 + (outCap - out.length))))
  sep_apply sh_block_split (outPtr + 1) s.B.length ((1 + F_graph.m + F_graph.m) + (1 + (outCap - out.length)))
  sep_apply sh_block_split (outPtr + 1 + s.B.length) (1 + F_graph.m + F_graph.m) (1 + (outCap - out.length))
  sep_apply sh_block_split (outPtr + 1 + s.B.length + (1 + F_graph.m + F_graph.m)) 1 (outCap - out.length)
  sep_apply sh_list_of_block outPtr 1
  rcases List.length_eq_one_iff.mp (by assumption : l.length = 1) with ⟨z0, rfl⟩
  sep_apply Assn.list_singleton outPtr z0
  sep_step -- mem[outPtr] := bLen
  sep_apply sh_list_of_block (outPtr + 1) s.B.length
  have hdstB : l.length = s.B.length := by assumption
  sep_step from (s.B, l) -- copyP B
  sep_apply sh_graph_encode_split (h + n0) F_graph
  have hep_eq : (h + n0 + 1 ↦ F_graph.m) * Assn.list (h + n0 + 2) (edgeCells F_graph.edges) =
      Assn.list (h + n0 + 1) (encPairs F_graph.edges) := by
    have h1 : encPairs F_graph.edges = F_graph.m :: edgeCells F_graph.edges := rfl
    rw [h1, Assn.list_cons, show h + n0 + 1 + 1 = h + n0 + 2 by wr_omega]
  sep_apply hep_eq
  have hep_len : (encPairs F_graph.edges).length = 1 + F_graph.m + F_graph.m := by
    rw [encPairs_length]; unfold Graph.m; wr_omega
  sep_apply sh_list_of_block (outPtr + 1 + s.B.length) (1 + F_graph.m + F_graph.m)
  have hdstE : l_1.length = 1 + F_graph.m + F_graph.m := by assumption
  rw [← hep_len]
  sep_step from (encPairs F_graph.edges, l_1) -- copyP encPairs F_graph.edges
  rw [hep_len]
  sep_apply hep_eq.symm
  sep_apply (sh_graph_encode_split (h + n0) F_graph).symm
  sep_apply sh_list_of_block (outPtr + 1 + s.B.length + (1 + F_graph.m + F_graph.m)) 1
  rcases List.length_eq_one_iff.mp (by assumption : l_2.length = 1) with ⟨z1, rfl⟩
  sep_apply Assn.list_singleton (outPtr + 1 + s.B.length + (1 + F_graph.m + F_graph.m)) z1
  sep_step -- mem[...] := 0
  have hout_join :
      (outPtr ↦ s.B.length) * Assn.list (outPtr + 1) s.B *
      Assn.list (outPtr + 1 + s.B.length) (encPairs F_graph.edges) *
      (outPtr + 1 + s.B.length + (1 + F_graph.m + F_graph.m) ↦ 0) =
      Assn.list outPtr out := by
    have h1 : (outPtr ↦ s.B.length) * Assn.list (outPtr + 1) s.B = Assn.list outPtr (encList s.B) := by
      simp [encList, Assn.list_cons]
    have h2 : (encList s.B).length = 1 + s.B.length := by simp [encList]; wr_omega
    unfold out splitWords
    simp only [Assn.list_append, List.length_append, h2, hep_len, Assn.list_cons, Assn.list_nil, mul_one]
    rw [← h1, show outPtr + (1 + s.B.length) = outPtr + 1 + s.B.length by wr_omega,
      show outPtr + (1 + s.B.length + (1 + F_graph.m + F_graph.m)) =
        outPtr + 1 + s.B.length + (1 + F_graph.m + F_graph.m) by wr_omega]
  sep_apply hout_join
  sep_apply Assn.list_le_block (a := h) hmarkP_len
  sep_apply Assn.list_le_block (a := h + n0) (graph_encode_length F_graph)
  have hmerge_sp :
      Assn.block h n0 *
      Assn.block (h + n0) (2 + 2 * F_graph.m) *
      Assn.block (h + n0 + F_graph.encode.length) (2 + 2 * mCap0 - F_graph.encode.length) *
      Assn.block (h + (n0 + (2 + 2 * mCap0))) spTB = Assn.block h sp := by
    have hFl : F_graph.encode.length = 2 + 2 * F_graph.m := graph_encode_length F_graph
    have hFm' : F_graph.m ≤ mCap0 := by dsimp only [mCap0, degB0, m0]; exact hFm_le
    rw [sh_block_add_eq (by wr_omega), sh_block_add_eq (by rw [hFl]; wr_omega),
      sh_block_add_eq (by rw [hFl]; wr_omega)]
    congr 1; unfold sp splitSmallBagSpace; dsimp only [mCap0, degB0, spTB] at hFm' ⊢; rw [hFl]; wr_omega
  sep_apply hmerge_sp
  have htail_a : outPtr + 1 + s.B.length + (1 + F_graph.m + F_graph.m) + 1 = outPtr + out.length := by wr_omega
  have htk_a : h + (n0 + (2 + 2 * mCap0)) + spTB = h + sp := by
    unfold sp splitSmallBagSpace; dsimp only [mCap0, degB0, spTB]; wr_omega
  rw [htail_a, htk_a]
  have hret_fit : 3 + s.B.length + F_graph.m + F_graph.m < 2 ^ w := by
    dsimp only [outCap, n0, m0] at houtFit hout_le_cap; wr_omega
  sep_step -- ret
  exact hout_len.symm

/-- Middle stage of `splitSmallBag_meets`: runs `buildTorsoP` and hands off to `splitSmallBag_emit`. -/
private lemma splitSmallBag_torso {w : ℕ} {p : Program} {buildTorsoP copyP Ktb : ℕ}
    (htb : Meets w p buildTorsoP ((buildTorsoEdgesSpec w).withCost fun s _ =>
      Ktb * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length)))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10))
    {s : SplitSmallBagInput} {R0 β0 jPtr xPtr bPtr outPtr h tmp : ℕ} {budget : ℤ}
    {markP : List ℕ}
    (hR0 : splitR s.σ s.Q = R0) (hβ0 : splitBeta s.σ s.Q = β0)
    (hJ : s.J.IsValid) (hXsub : s.X.toFinset ⊆ Finset.range s.J.n) (hwtL : s.weights.length = s.J.n)
    (hXlen : s.X.length ≤ 6 * R0) (hTD : s.D_lean.IsTreeDecomposition s.J)
    (hown : s.D_lean.IsWeightOwner s.J s.owner)
    (hcent : s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀)
    (hBnd : s.B.Nodup) (hBeq : s.B.toFinset = s.D_lean.bag s.t₀) (hBle : s.B.length ≤ R0)
    (hBsub : s.B.toFinset ⊆ Finset.range s.J.n) (hBlen_le_n : s.B.length ≤ s.J.n)
    (hmarkP_len : markP.length = s.J.n)
    (hmarkP_iff : ∀ u < s.J.n, markP.getD u 0 ≠ 0 ↔ u ∈ s.B.toFinset ∪ s.X.toFinset)
    (hjFit : jPtr + s.J.encode.length < 2 ^ w)
    (houtFit : outPtr + splitSmallBagOutCap s.J.n s.J.m R0 s.X.length < 2 ^ w)
    (hspFit : h + splitSmallBagSpace s.J.n s.J.m R0 s.X.length + s.r < 2 ^ w)
    (hw4 : 4 < 2 ^ w)
    (hbud : ((Ktb + 220) * ((7 * R0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) : ℤ) ≤ budget) :
    let n0 := s.J.n; let m0 := s.J.m
    let degB0 := 7 * R0; let mCap0 := torsoCandCap m0 degB0 s.X.length
    let spTB := torsoBuildSpace n0 m0 degB0 s.X.length
    let outCap := splitSmallBagOutCap n0 m0 R0 s.X.length
    let sp := splitSmallBagSpace n0 m0 R0 s.X.length
    SE w p ["jPtr", "xPtr", "xLen", "bPtr", "bLen", "R", "outPtr", "h",
            "n", "m", "degB", "mCap", "mPtr", "fOutPtr", "tbWork", "tmp", "mOut"]
      [jPtr, xPtr, s.X.length, bPtr, s.B.length, R0, outPtr, h,
       n0, m0, degB0, mCap0, h, h + n0, h + (n0 + (2 + 2 * mCap0)), tmp, 0]
      budget
      [Assn.list jPtr s.J.encode, Assn.block outPtr outCap,
       Assn.block (h + n0) (2 + 2 * mCap0),
       Assn.tank (h + (n0 + (2 + 2 * mCap0))) (spTB + s.r),
       Assn.list bPtr s.B, Assn.list xPtr s.X, Assn.list h markP]
      (Stmt.call 16 buildTorsoP [Expr.reg 0, Expr.reg 12, Expr.reg 1, Expr.reg 2, Expr.reg 10, Expr.reg 13, Expr.reg 14] ;;
       Stmt.store (Expr.reg 6) (Expr.reg 4) ;;
       Stmt.call 15 copyP [Expr.reg 3, Expr.bin BinOp.add (Expr.reg 6) (Expr.const 1), Expr.reg 4] ;;
       Stmt.call 15 copyP
         [Expr.bin BinOp.add (Expr.reg 13) (Expr.const 1),
          Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 6) (Expr.const 1)) (Expr.reg 4),
          Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.const 1) (Expr.reg 16)) (Expr.reg 16)] ;;
       Stmt.store
         (Expr.bin BinOp.add
           (Expr.bin BinOp.add
             (Expr.bin BinOp.add
               (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.reg 6) (Expr.const 1)) (Expr.reg 4))
               (Expr.const 1))
             (Expr.reg 16))
           (Expr.reg 16))
         (Expr.const 0) ;;
       Stmt.ret
         (Expr.bin BinOp.add
           (Expr.bin BinOp.add (Expr.bin BinOp.add (Expr.const 3) (Expr.reg 4)) (Expr.reg 16))
           (Expr.reg 16)))
      (fun o _ =>
        ⨆ (jPtr' : ℕ) (xPtr' : ℕ) (bPtr' : ℕ) (outPtr' : ℕ) (h' : ℕ) (edges : List (ℕ × ℕ)),
          let out := splitWords s.B edges none
          ⌜[jPtr, xPtr, s.X.length, bPtr, s.B.length, R0, outPtr, h] =
              [jPtr', xPtr', s.X.length, bPtr', s.B.length, R0, outPtr', h'] ∧
            o.value = out.length ∧ out.length ≤ outCap ∧
            SplitResult s.H s.J s.X s.weights R0 β0 s.B edges none⌝ *
          Assn.list jPtr' s.J.encode * Assn.list xPtr' s.X * Assn.list bPtr' s.B *
          Assn.list outPtr' out * Assn.block (outPtr' + out.length) (outCap - out.length) *
          Assn.block h' sp * Assn.tank (h' + sp) s.r) := by
  intro n0 m0 degB0 mCap0 spTB outCap sp
  have hPsub : s.B.toFinset ∪ s.X.toFinset ⊆ Finset.range n0 := Finset.union_subset hBsub hXsub
  have hdeg_ok : ∀ (w₀ : ℕ) (hw₀ : w₀ < n0 ∧ w₀ ∉ s.B.toFinset ∪ s.X.toFinset),
      (s.J.compOffNbr (s.B.toFinset ∪ s.X.toFinset) w₀ hw₀).card ≤ degB0 := fun w₀ hw₀ => by
    have hsub := s.J.compOffNbr_subset hw₀
    calc (s.J.compOffNbr (s.B.toFinset ∪ s.X.toFinset) w₀ hw₀).card
        ≤ (s.B.toFinset ∪ s.X.toFinset).card := Finset.card_le_card hsub
      _ ≤ s.B.toFinset.card + s.X.toFinset.card := Finset.card_union_le _ _
      _ ≤ s.B.length + s.X.length := Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
      _ ≤ degB0 := by dsimp [degB0]; wr_omega
  have hsp_eq : sp + s.r = (n0 + (2 + 2 * mCap0)) + (spTB + s.r) := by
    unfold sp splitSmallBagSpace; dsimp only [mCap0, degB0, spTB]; wr_omega
  have htb_outF : h + n0 + (2 + 2 * torsoCandCap s.J.m degB0 s.X.length) < 2 ^ w := by
    dsimp only [n0, m0, mCap0, sp] at hspFit hsp_eq ⊢; wr_omega
  have htb_workF : h + (n0 + (2 + 2 * mCap0)) + torsoBuildSpace s.J.n s.J.m degB0 s.X.length + s.r < 2 ^ w := by
    dsimp only [n0, m0, spTB, sp] at hspFit hsp_eq ⊢; wr_omega
  sep_step from (⟨s.J, s.B.toFinset ∪ s.X.toFinset, markP, s.X, degB0, s.r⟩ : TorsoBuildInput)
    with hFm_le hFsimp hFn hFnd hFll hFadj
  have hsmall_card : (s.D_lean.bag s.t₀).card ≤ R0 := by
    rw [← hBeq, List.toFinset_card_of_nodup hBnd]; exact hBle
  have hres : SplitResult s.H s.J s.X s.weights R0 β0 s.B F_graph.edges none := by
    subst hR0 hβ0
    exact lemma_5_1_small_bag (H := s.H) hJ hXsub hwtL hXlen hTD hown hcent hsmall_card
      hBnd hBeq hFnd hFll hFadj
  refine splitSmallBag_emit hcopy hBlen_le_n hmarkP_len hFm_le hres houtFit hw4 ?_
  have hsz : s.J.size = n0 + m0 := rfl
  have hFm_b : F_graph.m ≤ 2 * ((degB0 + 1) * (s.J.size + 1)) + s.X.length * s.X.length := by
    have hmc : torsoCandCap s.J.m degB0 s.X.length = m0 + degB0 * (m0 + m0) + s.X.length * s.X.length := rfl
    have h1 : degB0 * (m0 + m0) = 2 * (degB0 * m0) := by ring
    have h2 : degB0 * m0 ≤ degB0 * (s.J.size + 1) := Nat.mul_le_mul_left degB0 (by wr_omega)
    have h3 : (degB0 + 1) * (s.J.size + 1) = degB0 * (s.J.size + 1) + (s.J.size + 1) := by ring
    wr_omega
  have hle1 : n0 ≤ (degB0 + 1) * (s.J.size + 1) :=
    (by wr_omega : n0 ≤ s.J.size + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hpos : 1 ≤ (degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length := by wr_nlinarith only []
  have hnat : Ktb * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
      (17 * s.B.length + 10) + (17 * (1 + F_graph.m + F_graph.m) + 10) + 80 ≤
      (Ktb + 220) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by
    have hdist : (Ktb + 220) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) =
        Ktb * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
        220 * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by ring
    rw [hdist]; wr_omega
  have hZ : ((Ktb * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
      (17 * s.B.length + 10) + (17 * (1 + F_graph.m + F_graph.m) + 10) + 80 : ℕ) : ℤ) ≤
      (((Ktb + 220) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hnat
  dsimp only [degB0] at hZ ⊢
  clear * - hbud hZ; push_cast at hbud hZ ⊢; wr_linarith

theorem splitSmallBag_meets {w : ℕ} {p : Program}
    {f fillP markP buildTorsoP copyP Ktb : ℕ}
    (hp : p.procs[f]? = some (splitSmallBag fillP markP buildTorsoP copyP))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10))
    (hmark : Meets w p markP ((ordMarkListSpec w).withCost fun x _ => 35 * x.1.length + 25))
    (htb : Meets w p buildTorsoP ((buildTorsoEdgesSpec w).withCost fun s _ =>
      Ktb * ((s.degBound + 1) * (s.J.size + 1) + s.X.length * s.X.length)))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((splitSmallBagSpec w).withCost fun s _ =>
      (Ktb + 450) * ((7 * splitR s.σ s.Q + 1) * (s.J.size + 1) + s.X.length * s.X.length)) := by
  sep_enter s with hJ hXsub hwtL hXlen hTD hown hcent hBnd hBeq hBle
    hjFit houtFit hspFit hw4 h7Rfit
  have h7_lt : 7 < 2 ^ w := by
    have : 1 ≤ splitR s.σ s.Q := by unfold splitR splitH; wr_omega
    wr_omega
  dsimp only [Spec.withCost, splitSmallBagSpec]
  generalize hR0 : splitR s.σ s.Q = R0 at *
  generalize hβ0 : splitBeta s.σ s.Q = β0 at *
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set n0 := s.J.n
  wr_set m0 := s.J.m
  wr_set degB0 := 7 * R0
  wr_set mCap0 := torsoCandCap m0 degB0 s.X.length
  wr_set spTB := torsoBuildSpace n0 m0 degB0 s.X.length
  wr_set outCap := splitSmallBagOutCap n0 m0 R0 s.X.length
  wr_set sp := splitSmallBagSpace n0 m0 R0 s.X.length
  have hBsub : s.B.toFinset ⊆ Finset.range n0 := fun v hv =>
    Finset.mem_range.mpr (hTD.2.2.2.2.1 s.t₀ v (hBeq ▸ hv))
  have hB_lt : ∀ v ∈ s.B, v < n0 := fun v hv => Finset.mem_range.mp (hBsub (List.mem_toFinset.mpr hv))
  have hX_lt : ∀ v ∈ s.X, v < n0 := fun v hv => Finset.mem_range.mp (hXsub (List.mem_toFinset.mpr hv))
  have hBlen_le_n : s.B.length ≤ n0 := by
    rw [← List.toFinset_card_of_nodup hBnd]
    exact (Finset.card_le_card hBsub).trans (by simp)
  have hsp_eq : sp + s.r = (n0 + (2 + 2 * mCap0)) + (spTB + s.r) := by
    unfold sp splitSmallBagSpace; dsimp only [mCap0, degB0, spTB]; wr_omega
  rw [hsp_eq]
  sep_apply Assn.tank_take h (n0 + (2 + 2 * mCap0)) (spTB + s.r)
  sep_apply Assn.list_le_block (a := h) (List.length_replicate (n := n0 + (2 + 2 * mCap0)) (a := 0))
  sep_apply sh_block_split h n0 (2 + 2 * mCap0)
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step with hn_s; subst hn_s
  sep_step with hm_s; subst hm_s
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_step -- degB := 7 * R
  have hmCap_def : m0 + degB0 * (m0 + m0) + s.X.length * s.X.length = mCap0 := rfl
  have hmCap_fit : m0 + degB0 * (m0 + m0) + s.X.length * s.X.length < 2 ^ w := by
    rw [hmCap_def]; unfold outCap splitSmallBagOutCap at houtFit; dsimp only [mCap0, degB0] at *; wr_omega
  have hmCap_fit1 : s.J.m + 7 * R0 * (s.J.m + s.J.m) < 2 ^ w := by
    dsimp only [m0, degB0] at hmCap_fit; wr_omega
  have hmCap_fit2 : 7 * R0 * (s.J.m + s.J.m) < 2 ^ w := by wr_omega
  sep_step -- mCap
  have hmCap_eq : mCap = mCap0 := by dsimp only [m0, degB0, mCap0] at *; wr_omega
  subst hmCap_eq
  sep_step -- mPtr := h
  sep_step -- fOutPtr := h + n
  try subst hfOutPtr
  sep_step -- tbWork
  have htb_eq : tbWork = h + n0 + 2 + mCap0 + mCap0 := by wr_omega
  subst htb_eq
  have htb_a : h + n0 + 2 + mCap0 + mCap0 = h + (n0 + (2 + 2 * mCap0)) := by wr_omega
  rw [htb_a]
  sep_apply sh_list_of_block h n0
  have hbuf0L : l.length = n0 := by assumption
  rw [← hbuf0L]
  sep_step from (l, 0) -- fillP
  rw [hbuf0L]
  sep_step from (s.B, List.replicate n0 0) -- markP B
  have hlen1 : (markListRun (List.replicate n0 0) s.B).length = n0 := by
    rw [length_markListRun, List.length_replicate]
  sep_step from (s.X, markListRun (List.replicate n0 0) s.B) -- markP X
  wr_set markP := markListRun (markListRun (List.replicate n0 0) s.B) s.X
  have hmarkP_len : markP.length = n0 := by
    dsimp [markP]; rw [length_markListRun, hlen1]
  have hmarkP_iff : ∀ u < n0, markP.getD u 0 ≠ 0 ↔ u ∈ s.B.toFinset ∪ s.X.toFinset := by
    intro u hu
    dsimp only [markP]
    rw [sh_markListRun_getD_ne_zero (fun v hv => by rw [hlen1]; exact hX_lt v hv) (by wr_omega),
      sh_markListRun_getD_ne_zero (fun v hv => by simp; exact hB_lt v hv) (by simp [hu])]
    have h0 : (List.replicate n0 0).getD u 0 = 0 := by simp [List.getD_eq_getElem?_getD, hu]
    rw [h0]; simp
  refine splitSmallBag_torso htb hcopy hR0 hβ0 hJ hXsub hwtL hXlen hTD hown hcent hBnd hBeq hBle
    hBsub hBlen_le_n hmarkP_len hmarkP_iff hjFit houtFit hspFit hw4 ?_
  have hsz : s.J.size = n0 + m0 := rfl
  have hle1 : n0 ≤ (degB0 + 1) * (s.J.size + 1) :=
    (by wr_omega : n0 ≤ s.J.size + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hX_le : s.X.length ≤ s.X.length * s.X.length := by
    cases s.X.length with
    | zero => wr_omega
    | succ k => wr_nlinarith only []
  have hpos : 1 ≤ (degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length := by wr_nlinarith only []
  have hnat : (14 * n0 + 10) + (35 * s.B.length + 25) + (35 * s.X.length + 25) +
      (Ktb + 220) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) + 100 ≤
      (Ktb + 450) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by
    have hdist : (Ktb + 450) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) =
        (Ktb + 220) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
        230 * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) := by ring
    rw [hdist]; wr_omega
  have hZ : (((14 * n0 + 10) + (35 * s.B.length + 25) + (35 * s.X.length + 25) +
      (Ktb + 220) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) + 100 : ℕ) : ℤ) ≤
      (((Ktb + 450) * ((degB0 + 1) * (s.J.size + 1) + s.X.length * s.X.length) : ℕ) : ℤ) :=
    Int.ofNat_le.mpr hnat
  dsimp only [degB0, n0] at hZ ⊢
  clear * - hZ; push_cast at hZ ⊢; wr_linarith

/-! ## 6. `splitSkipConcreteRow`: skip `R_row.encode` inside `R_row.encode ++ W_row.encode` -/

/-- Advance from `rmOutPtr` (holding `R.encode`) to `rmOutPtr + R.encode.length`. -/
wram_def splitSkipConcreteRow (rmOutPtr) {
  m := mem[rmOutPtr + 1]
  cur := rmOutPtr + 2 + m + m
  k := mem[cur]
  cur := cur + 1
  for i in 0 .. k {
    len := mem[cur]
    cur := cur + 1 + len
    len := 0
  }
  return cur
}

/-- Specification of `splitSkipConcreteRow`. -/
def splitSkipConcreteRowSpec (w : ℕ) : Spec ConcreteRow where
  pre := fun R args => ⨆ rmOutPtr : ℕ,
    ⌜args = [rmOutPtr] ∧ rmOutPtr + R.encode.length < 2 ^ w ∧ 4 < 2 ^ w⌝ *
    Assn.list rmOutPtr R.encode
  post := fun R args wrPtr => ⨆ rmOutPtr : ℕ,
    ⌜args = [rmOutPtr] ∧ wrPtr = rmOutPtr + R.encode.length⌝ *
    Assn.list rmOutPtr R.encode

private lemma sh_encLists_focus (p : ℕ) (ls : List (List ℕ)) {i : ℕ} (hi : i < ls.length) :
    Assn.list p (ls.flatMap encList) =
      Assn.list p ((ls.take i).flatMap encList) *
      (p + ((ls.take i).flatMap encList).length ↦ (ls[i]'hi).length) *
      Assn.list (p + ((ls.take i).flatMap encList).length + 1) (ls[i]'hi) *
      Assn.list (p + ((ls.take i).flatMap encList).length + 1 + (ls[i]'hi).length)
        ((ls.drop (i + 1)).flatMap encList) := by
  have hsplit : ls = ls.take i ++ [ls[i]'hi] ++ ls.drop (i + 1) := by
    calc ls = ls.take i ++ ls[i]'hi :: ls.drop (i + 1) := by
          rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
      _ = ls.take i ++ [ls[i]'hi] ++ ls.drop (i + 1) := by simp
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_singleton, encList, Assn.list_append,
    Assn.list_cons, List.length_append, List.length_cons, Nat.add_assoc, mul_assoc]
  rw [Nat.add_comm (ls[i]'hi).length 1]

theorem splitSkipConcreteRow_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitSkipConcreteRow) :
    Meets w p f ((splitSkipConcreteRowSpec w).withCost fun R _ => 40 * R.encode.length + 50) := by
  sep_enter R with hfit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hGlen : R.graph.encode.length = 2 + 2 * R.graph.m := graph_encode_length R.graph
  have hR_split : Assn.list rmOutPtr R.encode =
      Assn.list rmOutPtr R.graph.encode *
      (rmOutPtr + (2 + 2 * R.graph.m) ↦ R.labels.length) *
      Assn.list (rmOutPtr + (2 + 2 * R.graph.m) + 1) (R.labels.flatMap encList) := by
    unfold ConcreteRow.encode encLists
    rw [Assn.list_append, hGlen, Assn.list_cons, mul_assoc]
  have hRlen : R.encode.length = 2 + 2 * R.graph.m + 1 + (R.labels.flatMap encList).length := by
    unfold ConcreteRow.encode encLists; rw [List.length_append, hGlen, List.length_cons]; wr_omega
  have hk_le : R.labels.length ≤ (R.labels.flatMap encList).length := by
    induction R.labels with
    | nil => simp
    | cons b t ih => simp [encList]; wr_omega
  sep_apply hR_split
  sep_apply sh_graph_encode_split rmOutPtr R.graph
  sep_step with hm_s; subst hm_s
  sep_apply (sh_graph_encode_split rmOutPtr R.graph).symm
  sep_step with hc0; subst hc0
  have hc0_a : rmOutPtr + 2 + R.graph.m + R.graph.m = rmOutPtr + (2 + 2 * R.graph.m) := by wr_omega
  rw [hc0_a]
  sep_step with hk_s; subst hk_s
  sep_step -- cur := cur + 1
  sep_for (fun i =>
      ⟨[rmOutPtr, R.graph.m, rmOutPtr + (2 + 2 * R.graph.m) + 1 + ((R.labels.take i).flatMap encList).length,
        R.labels.length, i, 0],
        i ≤ R.labels.length,
        30 * (R.labels.length - i) + 15,
        [Assn.list rmOutPtr R.graph.encode,
         (rmOutPtr + (2 + 2 * R.graph.m) ↦ R.labels.length),
         Assn.list (rmOutPtr + (2 + 2 * R.graph.m) + 1) (R.labels.flatMap encList)]⟩)
  · sep_apply sh_encLists_focus (rmOutPtr + (2 + 2 * R.graph.m) + 1) R.labels hhi
    sep_step with hlen_s; subst hlen_s
    sep_apply (sh_encLists_focus (rmOutPtr + (2 + 2 * R.graph.m) + 1) R.labels hhi).symm
    have hstep : ((R.labels.take (i + 1)).flatMap encList).length =
        ((R.labels.take i).flatMap encList).length + 1 + (R.labels[i]'hhi).length := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi, Option.toList_some,
        List.flatMap_append, List.flatMap_singleton, List.length_append]
      simp [encList]; wr_omega
    have hfit_step : rmOutPtr + (2 + 2 * R.graph.m) + 1 +
        ((R.labels.take i).flatMap encList).length + 1 + (R.labels[i]'hhi).length < 2 ^ w := by
      have hsub : ((R.labels.take (i + 1)).flatMap encList).length ≤ (R.labels.flatMap encList).length := by
        have hcat := List.take_append_drop (i + 1) R.labels
        conv_rhs => rw [← hcat, List.flatMap_append, List.length_append]
        wr_omega
      wr_omega
    sep_step -- cur := cur + 1 + len
    sep_run
  · sep_apply hR_split.symm
    have htk : R.labels.take R.labels.length = R.labels := List.take_length
    rw [htk]
    sep_run

/-! ## 7. `splitClog2`: compute `Nat.clog 2 n` -/

/-- Compute `Nat.clog 2 n` by repeated doubling. -/
wram_def splitClog2 (n) {
  c := 0
  pw := 1
  while pw < n {
    pw := pw + pw
    c := c + 1
  }
  return c
}

/-- Specification of `splitClog2`. -/
def splitClog2Spec (w : ℕ) : Spec ℕ where
  pre := fun n args =>
    ⌜args = [n] ∧ 2 * n + 2 < 2 ^ w⌝
  post := fun n args res =>
    ⌜args = [n] ∧ res = Nat.clog 2 n⌝

theorem splitClog2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some splitClog2) :
    Meets w p f ((splitClog2Spec w).withCost fun n _ => 25 * (Nat.clog 2 n + 1) + 20) := by
  sep_enter n with hfit
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_step -- c := 0
  sep_step -- pw := 1
  sep_while (fun c : ℕ =>
      ⟨[n, c, 2 ^ c],
        c ≤ Nat.clog 2 n ∧ (c = 0 ∨ 2 ^ (c - 1) < n),
        20 * (Nat.clog 2 n - c) + 12,
        []⟩)
    (fun c => Nat.clog 2 n - c) from 0 with c
  · have hlt : 2 ^ c < n := hcond
    have hlt_clog : c < Nat.clog 2 n := by
      by_contra hge
      have hle : Nat.clog 2 n ≤ c := by wr_omega
      have := (Nat.clog_le_iff_le_pow (by wr_omega : 1 < 2)).mp hle
      wr_omega
    have h2pw_lt : 2 ^ c + 2 ^ c < 2 ^ w := by wr_omega
    have hc_lt : c < 2 ^ c := Nat.lt_two_pow_self
    have hpow : 2 ^ c + 2 ^ c = 2 ^ (c + 1) := by rw [Nat.pow_succ]; wr_omega
    sep_step -- pw := pw + pw
    rw [hpow] at hpw; subst hpw
    sep_step -- c := c + 1
    exact Or.inr hlt
  · have hge : n ≤ 2 ^ c := by wr_omega
    have hclog_le : Nat.clog 2 n ≤ c := (Nat.clog_le_iff_le_pow (by wr_omega : 1 < 2)).mpr hge
    have hc_eq : c = Nat.clog 2 n := by wr_omega
    rw [hc_eq]
    sep_run

end MinorDecomp
