module

public import MinorDecomp.Bridge.MapWord
public import GraphMinor.Surface.Defs
import GraphMinor.Surface.Classification
import GraphMinor.Surface.ModelCriterion
import GraphMinor.Surface.HoleDisc
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import MinorDecomp.Wram.FastArithHook

/-!
# Sphere recognition for `WordSpace W` from `χ = 2`

Given a closed sphere map `M : Map` (`M.IsClosed`, `M.eulerChar = 2`) and its orientable word
family `D : MapWordData M`, this file proves `IsSphere (WordSpace D.W)` (`MapWordData.isSphere`):

1. **Cellular `ZMod 2` coboundary exactness (`exists_potential_of_face_sum_zero`).**
   Over `ZMod 2`, the vertex-edge coboundary `∂₁*` and edge-face coboundary `∂₂*` satisfy
   `im ∂₁* ≤ ker ∂₂*`, `finrank (im ∂₁*) = V - 1` (vertex connectedness), and
   `finrank (ker ∂₂*) = E - (F - 1)` (dual face connectedness via `rank_transpose`). From
   `M.eulerChar = 2`, `finrank (im ∂₁*) = finrank (ker ∂₂*)`, hence `im ∂₁* = ker ∂₂*`.
2. **Vanishing of `KCl (WordSpace D.W) (ZMod 2)` (`cohRel_zero_of_isCoc`).**
   For any `ZMod 2`-valued local cocycle `φ`, take primitives `g_i` on each face disc via
   `exists_prim`. Along every glued edge, `g_i + g_j` is locally constant hence constant on
   `[0, 1]`, giving a 1-cochain `y ∈ ker ∂₂*`. Solving `∂₁* w = y` and shifting each `g_i` to
   agree with `w` at corners makes the primitives match across all pasted sides and descend to a
   global `h : WordSpace D.W → ZMod 2`, giving `CohRel φ 0` by compactness of `Dsk D.W`.
3. **Classification (`MapWordData.isSphere`).**
   By `classification`, `WordSpace D.W ≃ₜ SurfaceModel a b c`. Since `bd (WordSpace D.W) = ∅`,
   `ncard_cuffs` forces `c = 0`. Since `Nat.card (KCl (WordSpace D.W) (ZMod 2)) ≤ 1`,
   `card_kCl` and `card_lam_two` force `2 ^ (2 * a + b) ≤ 1`, hence `a = 0` and `b = 0`.
   Transporting `isSphere_model` yields `IsSphere (WordSpace D.W)`.
-/

namespace MinorDecomp

open Set Topology Metric Filter GraphMinor.Surface
open scoped Matrix

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

private lemma zmod2_neg_eq (x : ZMod 2) : -x = x :=
  CharTwo.neg_eq x

private lemma zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y :=
  (add_eq_zero_iff_eq_neg.mp h).trans (zmod2_neg_eq y)

private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y :=
  CharTwo.sub_eq_add x y

private lemma sum_cycle_diff_zmod2 {L : ℕ} (hL : 0 < L) (a : Fin L → ZMod 2) :
    ∑ p : Fin L, (a p + a ⟨(p.1 + 1) % L, Nat.mod_lt _ hL⟩) = 0 := by
  rw [Finset.sum_add_distrib]
  let e : Fin L ≃ Fin L :=
    { toFun := fun p => ⟨(p.1 + 1) % L, Nat.mod_lt _ hL⟩
      invFun := fun p => ⟨(p.1 + L - 1) % L, Nat.mod_lt _ hL⟩
      left_inv := fun p => Fin.ext (by
        dsimp only
        have hp := p.2
        by_cases h : p.1 + 1 < L
        · rw [Nat.mod_eq_of_lt h, show p.1 + 1 + L - 1 = p.1 + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hp]
        · have heq : p.1 + 1 = L := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
          omega)
      right_inv := fun p => Fin.ext (by
        dsimp only
        have hp := p.2
        by_cases h0 : p.1 = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
              show L - 1 + 1 = L by omega, Nat.mod_self]
        · rw [show p.1 + L - 1 = (p.1 - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : p.1 - 1 < L),
              show p.1 - 1 + 1 = p.1 by omega, Nat.mod_eq_of_lt hp]) }
  have hsum : ∑ p : Fin L, a (e p) = ∑ p : Fin L, a p := Equiv.sum_comp e a
  change (∑ p : Fin L, a p) + ∑ p : Fin L, a (e p) = 0
  rw [hsum, zmod2_add_self]

private lemma finrank_span_const_one {ι : Type} [Nonempty ι] [Fintype ι]
    {S : Submodule (ZMod 2) (ι → ZMod 2)} (h1 : (fun _ => (1 : ZMod 2)) ∈ S)
    (h2 : ∀ w ∈ S, ∀ a b, w a = w b) : Module.finrank (ZMod 2) S = 1 := by
  have h3 : S = Submodule.span (ZMod 2) {(fun _ => (1 : ZMod 2) : ι → ZMod 2)} := by
    refine le_antisymm (fun w hw => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr h1)
    obtain ⟨a⟩ := ‹Nonempty ι›
    refine Submodule.mem_span_singleton.mpr ⟨w a, ?_⟩
    funext b
    simp [h2 w hw b a]
  rw [h3]
  refine finrank_span_singleton fun h => ?_
  obtain ⟨a⟩ := ‹Nonempty ι›
  have := congrFun h a
  simp at this

/-! ## Step 1: Cellular `ZMod 2` coboundary exactness from `M.eulerChar = 2` -/

private theorem exists_potential_of_face_sum_zero {M : Map} (D : MapWordData M)
    (hχ : M.eulerChar = 2) (y : Fin D.numE → ZMod 2)
    (hy : ∀ i : Fin D.numF, ∑ p : Fin (D.fLen i), y (D.eIdx (D.dart i p.1)) = 0) :
    ∃ w : Quot M.vStep → ZMod 2,
      ∀ x : Fin M.F, y (D.eIdx x) = w (Quot.mk M.vStep x) + w (Quot.mk M.vStep (M.t0 x)) := by
  classical
  let numV : ℕ := Nat.card (Quot M.vStep)
  let vEquiv : Fin numV ≃ Quot M.vStep := (Finite.equivFinOfCardEq rfl).symm
  let vIdx : Fin M.F → Fin numV := fun x => vEquiv.symm (Quot.mk M.vStep x)
  have hvIdx_eq : ∀ x y : Fin M.F, M.SameVertex x y → vIdx x = vIdx y := fun x y h => by
    simp only [vIdx]; rw [h]
  have hnumV_pos : 0 < numV := by
    have x₀ : Fin M.F := ⟨0, D.hM.F_pos⟩
    exact Fin.pos (vIdx x₀)
  have : Nonempty (Fin numV) := ⟨⟨0, hnumV_pos⟩⟩
  have : Nonempty (Fin D.numF) := ⟨⟨0, D.numF_pos⟩⟩
  -- Vertex-edge coboundary matrix `N : Matrix (Fin D.numE) (Fin numV) (ZMod 2)`
  let N : Matrix (Fin D.numE) (Fin numV) (ZMod 2) := fun k v =>
    (if vIdx (D.eBase k) = v then (1 : ZMod 2) else 0) +
    (if vIdx (M.t0 (D.eBase k)) = v then (1 : ZMod 2) else 0)
  have hN_mulVec : ∀ (w : Fin numV → ZMod 2) (k : Fin D.numE),
      N.mulVec w k = w (vIdx (D.eBase k)) + w (vIdx (M.t0 (D.eBase k))) := by
    intro w k
    simp only [Matrix.mulVec, dotProduct, N, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Edge-face coboundary matrix `B : Matrix (Fin D.numF) (Fin D.numE) (ZMod 2)`
  let B : Matrix (Fin D.numF) (Fin D.numE) (ZMod 2) := fun i k =>
    ∑ p : Fin (D.fLen i), if D.eIdx (D.dart i p.1) = k then (1 : ZMod 2) else 0
  have hB_mulVec : ∀ (z : Fin D.numE → ZMod 2) (i : Fin D.numF),
      B.mulVec z i = ∑ p : Fin (D.fLen i), z (D.eIdx (D.dart i p.1)) := by
    intro z i
    simp only [Matrix.mulVec, dotProduct, B, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  -- Transpose action `Bᵀ.mulVec f k = f (fIdx (eBase k)) + f (fIdx (rev (eBase k)))`.
  have hBT_mulVec : ∀ (f : Fin D.numF → ZMod 2) (k : Fin D.numE),
      Bᵀ.mulVec f k = f (D.fIdx (D.eBase k)) + f (D.fIdx (D.rev (D.eBase k))) := by
    intro f k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    dsimp only [B]
    simp_rw [Finset.sum_mul]
    rw [← Fintype.sum_sigma (fun s : (i : Fin D.numF) × Fin (D.fLen i) =>
      (if D.eIdx (D.dart s.1 s.2.1) = k then (1 : ZMod 2) else 0) * f s.1)]
    let s₁ : (i : Fin D.numF) × Fin (D.fLen i) :=
      ⟨D.fIdx (D.eBase k), ⟨D.fPos (D.eBase k), D.fPos_lt _⟩⟩
    let s₂ : (i : Fin D.numF) × Fin (D.fLen i) :=
      ⟨D.fIdx (D.rev (D.eBase k)), ⟨D.fPos (D.rev (D.eBase k)), D.fPos_lt _⟩⟩
    have hs_ne : s₁ ≠ s₂ := by
      intro heq
      have h1 : D.dart s₁.1 s₁.2.1 = D.dart s₂.1 s₂.2.1 := by rw [heq]
      dsimp only [s₁, s₂] at h1
      rw [D.dart_fPos_of_col (D.heBase_col k),
          D.dart_fPos_of_col (by rw [D.col_rev, D.heBase_col k])] at h1
      exact D.rev_ne (D.eBase k) h1.symm
    have hmem_iff : ∀ s : (i : Fin D.numF) × Fin (D.fLen i),
        D.eIdx (D.dart s.1 s.2.1) = k ↔ s = s₁ ∨ s = s₂ := by
      intro s
      constructor
      · intro h
        have hse : M.SameEdge (D.eBase k) (D.dart s.1 s.2.1) := by
          have h1 : Quot.mk M.eStep (D.eBase k) = D.eEquiv k := D.heBase_quot k
          have h2 : Quot.mk M.eStep (D.dart s.1 s.2.1) = D.eEquiv k := by
            rw [← h, MapWordData.eIdx, Equiv.apply_symm_apply]
          exact h1.trans h2.symm
        rcases D.eq_or_rev_of_sameEdge hse (by rw [D.heBase_col, D.col_dart]) with hEq | hRev
        · left
          have hi : s.1 = D.fIdx (D.eBase k) := by rw [← hEq, D.fIdx_dart]
          refine Sigma.ext hi ((Fin.heq_ext_iff (congrArg D.fLen hi)).mpr ?_)
          have hp := D.fPos_dart s.1 s.2.2
          rw [hEq] at hp
          exact hp.symm
        · right
          have hi : s.1 = D.fIdx (D.rev (D.eBase k)) := by rw [← hRev, D.fIdx_dart]
          refine Sigma.ext hi ((Fin.heq_ext_iff (congrArg D.fLen hi)).mpr ?_)
          have hp := D.fPos_dart s.1 s.2.2
          rw [hRev] at hp
          exact hp.symm
      · rintro (rfl | rfl)
        · dsimp only [s₁]
          rw [D.dart_fPos_of_col (D.heBase_col k)]
          simp [MapWordData.eIdx, D.heBase_quot]
        · dsimp only [s₂]
          rw [D.dart_fPos_of_col (by rw [D.col_rev, D.heBase_col k]), D.eIdx_rev]
          simp [MapWordData.eIdx, D.heBase_quot]
    have hsub : ({s₁, s₂} : Finset ((i : Fin D.numF) × Fin (D.fLen i))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hs_ne]
      have h1 : D.eIdx (D.dart s₁.1 s₁.2.1) = k := (hmem_iff s₁).mpr (Or.inl rfl)
      have h2 : D.eIdx (D.dart s₂.1 s₂.2.1) = k := (hmem_iff s₂).mpr (Or.inr rfl)
      simp [h1, h2, s₁, s₂]
    · intro s _ hs
      have hne : D.eIdx (D.dart s.1 s.2.1) ≠ k := fun h => by
        rcases (hmem_iff s).mp h with rfl | rfl <;> simp at hs
      simp [hne]
  -- Check `im N ≤ ker B`.
  have hle : LinearMap.range N.mulVecLin ≤ LinearMap.ker B.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    funext i
    change B.mulVec (N.mulVec w) i = 0
    rw [hB_mulVec]
    have hterm : ∀ p : Fin (D.fLen i),
        N.mulVec w (D.eIdx (D.dart i p.1)) =
          w (vIdx (D.dart i p.1)) +
          w (vIdx (D.dart i ((p.1 + 1) % D.fLen i))) := by
      intro p
      rw [hN_mulVec]
      let d := D.dart i p.1
      have hse : M.SameEdge (D.eBase (D.eIdx d)) d := D.sameEdge_eBase_eIdx d
      have hcol : D.col (D.eBase (D.eIdx d)) = D.col d := by rw [D.heBase_col, D.col_dart]
      have hnext : vIdx (M.t0 d) = vIdx (D.dart i ((p.1 + 1) % D.fLen i)) := by
        apply hvIdx_eq
        have hfs : M.SameVertex (M.t0 d) (M.faceStep d) := M.sameVertex_t1 (M.t0 d)
        rw [← D.dart_succ, ← D.dart_mod] at hfs
        exact hfs
      rcases D.eq_or_rev_of_sameEdge hse hcol with hEq | hRev
      · rw [← hEq, hnext]
      · have hrev2 : D.eBase (D.eIdx d) = D.rev d := by
          rw [← D.rev_rev (D.eBase (D.eIdx d)), ← hRev]
        have h1 : vIdx (D.eBase (D.eIdx d)) = vIdx (M.t0 d) := by
          apply hvIdx_eq
          rw [hrev2, MapWordData.rev, D.hM.t0_t2]
          exact (M.sameVertex_t2 _).symm
        have h2 : vIdx (M.t0 (D.eBase (D.eIdx d))) = vIdx d := by
          apply hvIdx_eq
          rw [hrev2, MapWordData.rev, D.hM.t0_t0]
          exact (M.sameVertex_t2 d).symm
        rw [h1, h2, hnext, add_comm]
    simp_rw [hterm]
    exact sum_cycle_diff_zmod2 (D.fLen_pos i) (fun p => w (vIdx (D.dart i p.1)))
  -- Compute `finrank (range N) = numV - 1` from vertex connectedness.
  have hkerN : Module.finrank (ZMod 2) (LinearMap.ker N.mulVecLin) = 1 := by
    refine finrank_span_const_one ?_ ?_
    · rw [LinearMap.mem_ker]
      funext k
      change N.mulVec (fun _ => 1) k = 0
      rw [hN_mulVec, zmod2_add_self]
    · intro w hw a b
      have hstep : ∀ x z : Fin M.F, M.step x z → w (vIdx x) = w (vIdx z) := by
        rintro x _ (rfl | rfl | rfl)
        · have hk := congrFun (LinearMap.mem_ker.mp hw) (D.eIdx x)
          change N.mulVec w (D.eIdx x) = 0 at hk
          rw [hN_mulVec] at hk
          have heq := zmod2_eq_of_add_eq_zero hk
          rcases (M.sameEdge_iff D.hM).mp (D.sameEdge_eBase_eIdx x) with hx | hx | hx | hx
          · rw [hx]; exact heq
          · rw [hx, D.hM.t0_t0]; exact heq.symm
          · rw [hx, hvIdx_eq _ _ (M.sameVertex_t2 _).symm, D.hM.t0_t2,
                hvIdx_eq _ _ (M.sameVertex_t2 _).symm]
            exact heq
          · rw [hx, hvIdx_eq _ _ (by rw [D.hM.t0_t2]; exact (M.sameVertex_t2 _).symm),
                D.hM.t0_t0, hvIdx_eq _ _ (M.sameVertex_t2 _).symm]
            exact heq.symm
        · exact congrArg w (hvIdx_eq _ _ (M.sameVertex_t1 x))
        · exact congrArg w (hvIdx_eq _ _ (M.sameVertex_t2 x))
      obtain ⟨xa, hxa⟩ := Quot.exists_rep (vEquiv a)
      obtain ⟨xb, hxb⟩ := Quot.exists_rep (vEquiv b)
      have ha : vIdx xa = a := by simp [vIdx, hxa]
      have hb : vIdx xb = b := by simp [vIdx, hxb]
      rw [← ha, ← hb]
      exact eqvGen_cls_eq (fun x => w (vIdx x)) hstep (D.hM.connected xa xb)
  have hrankN : Module.finrank (ZMod 2) (LinearMap.range N.mulVecLin) + 1 = numV := by
    have h1 := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hkerN] at h1
    exact h1
  -- Compute `finrank (ker B) + numF = numE + 1` from dual face connectedness.
  have hkerBT : Module.finrank (ZMod 2) (LinearMap.ker Bᵀ.mulVecLin) = 1 := by
    refine finrank_span_const_one ?_ ?_
    · rw [LinearMap.mem_ker]
      funext k
      change Bᵀ.mulVec (fun _ => 1) k = 0
      rw [hBT_mulVec, zmod2_add_self]
    · intro f hf a b
      have hstep : ∀ x z : Fin M.F, M.step x z → f (D.fIdx x) = f (D.fIdx z) := by
        rintro x _ (rfl | rfl | rfl)
        · exact congrArg f ((D.fIdx_eq_iff _ _).mpr (M.sameFace_t0 x))
        · exact congrArg f ((D.fIdx_eq_iff _ _).mpr (M.sameFace_t1 x))
        · let e : Fin M.F := if D.col x then x else M.t0 x
          have hcol_e : D.col e = true := by
            dsimp only [e]; cases hx : D.col x <;> simp [D.col_t0, hx]
          have hfx : D.fIdx e = D.fIdx x := (D.fIdx_eq_iff _ _).mpr (by
            dsimp only [e]; split_ifs
            · exact M.sameFace_refl x
            · exact (M.sameFace_t0 x).symm)
          have hft2 : D.fIdx (D.rev e) = D.fIdx (M.t2 x) := (D.fIdx_eq_iff _ _).mpr (by
            dsimp only [e, MapWordData.rev]; split_ifs
            · exact (M.sameFace_t0 (M.t2 x)).symm
            · rw [D.hM.t0_t2, D.hM.t0_t0]; exact M.sameFace_refl _)
          rw [← hfx, ← hft2]
          have hk := congrFun (LinearMap.mem_ker.mp hf) (D.eIdx e)
          change Bᵀ.mulVec f (D.eIdx e) = 0 at hk
          rw [hBT_mulVec] at hk
          have heq := zmod2_eq_of_add_eq_zero hk
          rcases D.eq_or_rev_of_sameEdge (D.sameEdge_eBase_eIdx e) (by rw [D.heBase_col, hcol_e]) with h1 | h1
          · rw [h1]; exact heq
          · rw [h1, D.rev_rev]; exact heq.symm
      have ha : D.fIdx (D.fBase a) = a := by simp [MapWordData.fIdx, D.hfBase_quot]
      have hb : D.fIdx (D.fBase b) = b := by simp [MapWordData.fIdx, D.hfBase_quot]
      rw [← ha, ← hb]
      exact eqvGen_cls_eq (fun x => f (D.fIdx x)) hstep (D.hM.connected (D.fBase a) (D.fBase b))
  have hrankB : B.rank + 1 = D.numF := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hkerBT] at h1
    rw [← Matrix.rank_transpose, Matrix.rank]
    exact h1
  have hkerB : Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) + D.numF = D.numE + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    rw [Matrix.rank] at hrankB
    omega
  -- Combine with `M.eulerChar = 2` to conclude `range N = ker B`.
  have hnumF_card : D.numF = Nat.card (Quot M.fStep) := by
    rw [Nat.card_congr D.fEquiv.symm, Nat.card_fin]
  have hnumE_card : D.numE = Nat.card (Quot M.eStep) := by
    rw [Nat.card_congr D.eEquiv.symm, Nat.card_fin]
  have heuler : (numV : ℤ) - D.numE + D.numF = 2 := by
    rw [hnumF_card, hnumE_card]
    exact hχ
  have hfinrank_eq : Module.finrank (ZMod 2) (LinearMap.range N.mulVecLin) =
      Module.finrank (ZMod 2) (LinearMap.ker B.mulVecLin) := by
    omega
  have hrange_eq : LinearMap.range N.mulVecLin = LinearMap.ker B.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hfinrank_eq
  have hy_ker : y ∈ LinearMap.ker B.mulVecLin := by
    rw [LinearMap.mem_ker]
    funext i
    change B.mulVec y i = 0
    rw [hB_mulVec]
    exact hy i
  rw [← hrange_eq] at hy_ker
  obtain ⟨w, hw⟩ := hy_ker
  refine ⟨fun q => w (vEquiv.symm q), fun x => ?_⟩
  have hk := congrFun hw (D.eIdx x)
  change N.mulVec w (D.eIdx x) = y (D.eIdx x) at hk
  rw [hN_mulVec] at hk
  have hse := D.sameEdge_eBase_eIdx x
  generalize D.eBase (D.eIdx x) = b at hk hse
  rw [← hk]
  show w (vIdx b) + w (vIdx (M.t0 b)) = w (vIdx x) + w (vIdx (M.t0 x))
  rcases (M.sameEdge_iff D.hM).mp hse with rfl | rfl | rfl | rfl
  · rfl
  · rw [D.hM.t0_t0, add_comm]
  · rw [hvIdx_eq _ _ (M.sameVertex_t2 b).symm, D.hM.t0_t2,
        hvIdx_eq _ _ (M.sameVertex_t2 (M.t0 b)).symm]
  · rw [D.hM.t0_t0, hvIdx_eq _ _ (M.sameVertex_t2 b).symm,
        D.hM.t0_t2 b, hvIdx_eq _ _ (M.sameVertex_t2 (M.t0 b)).symm, add_comm]

/-! ## Step 2: Every `ZMod 2` local cocycle on `WordSpace D.W` is cobounding -/

private theorem cohRel_zero_of_isCoc {M : Map} (D : MapWordData M) (hχ : M.eulerChar = 2)
    {φ : D.Space → D.Space → ZMod 2} (hφ : IsCoc φ) : CohRel φ 0 := by
  classical
  let _ : T2Space D.Space := D.t2Space
  -- Pick a primitive `g i` on each face disc `i : Fin D.numF`.
  have hcont_face : ∀ i : Fin D.numF,
      ContinuousOn (fun z : ℂ => D.toSpace (i.1, z)) (closedBall 0 1) := fun i =>
    D.presents.1.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz => (D.mem_dsk_iff i.1 z).mpr ⟨i.2, by simpa using hz⟩
  have hprim_ex : ∀ i : Fin D.numF,
      ∃ g : ℂ → ZMod 2, IsPrim φ (fun z : ℂ => D.toSpace (i.1, z)) g := fun i =>
    exists_prim hφ (hcont_face i)
  choose g hg using hprim_ex
  -- Along any paired edge `d` (`col d = true`) and `d' = rev d`, `g i (per L_i (p + u)) + g j (per L_j (q + (1 - u)))`
  -- is constant on `[0, 1]`.
  have hedge_const : ∀ (d : Fin M.F), D.col d = true →
      let i := D.fIdx d
      let p := D.fPos d
      let j := D.fIdx (D.rev d)
      let q := D.fPos (D.rev d)
      ∀ u ∈ Icc (0 : ℝ) 1,
        g i (per (D.fLen i) (p + u)) + g j (per (D.fLen j) (q + (1 - u))) =
        g i (per (D.fLen i) p) + g j (per (D.fLen j) (q + 1)) := by
    intro d hcd i p j q
    obtain ⟨ε₁, hε₁, h1⟩ := hg i
    obtain ⟨ε₂, hε₂, h2⟩ := hg j
    have huc₁ : UniformContinuousOn (fun u : ℝ => per (D.fLen i) (p + u)) (Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        ((continuous_per (D.fLen i)).comp (continuous_const.add continuous_id)).continuousOn
    have huc₂ : UniformContinuousOn (fun u : ℝ => per (D.fLen j) (q + (1 - u))) (Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        ((continuous_per (D.fLen j)).comp (continuous_const.add (continuous_const.sub continuous_id))).continuousOn
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.uniformContinuousOn_iff.mp huc₁ ε₁ hε₁
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.uniformContinuousOn_iff.mp huc₂ ε₂ hε₂
    have hstp_u : ∀ u ∈ Icc (0 : ℝ) 1,
        D.toSpace (i.1, per (D.fLen i) (p + u)) = D.toSpace (j.1, per (D.fLen j) (q + (1 - u))) := by
      intro u hu
      have hp1 := D.fPos_lt d
      have hp2 := D.fPos_lt (D.rev d)
      have hw1 : (D.W i.1)[p]? = some ((D.eIdx d).1, D.eSign d) := by
        rw [D.W_getElem?_eq i hp1, D.dart_fPos_of_col hcd]
      have hw2 : (D.W j.1)[q]? = some ((D.eIdx d).1, !D.eSign d) := by
        rw [D.W_getElem?_eq j hp2, D.dart_fPos_of_col (by rw [D.col_rev, hcd]),
            D.eIdx_rev, D.eSign_rev hcd]
      have hne_pair : (i.1, p) ≠ (j.1, q) := by
        intro heq
        obtain ⟨hi_eq, hp_eq⟩ := Prod.mk.inj heq
        have hfin : i = j := Fin.ext hi_eq
        have hd_eq : d = D.rev d := by
          calc d = D.dart i p := (D.dart_fPos_of_col hcd).symm
            _ = D.dart j q := by rw [hfin, hp_eq]
            _ = D.rev d := D.dart_fPos_of_col (by rw [D.col_rev, hcd])
        exact D.rev_ne d hd_eq.symm
      have hflp : flp (D.eSign d) (!D.eSign d) u = 1 - u := by
        cases D.eSign d <;> simp [flp]
      have hstp : Stp D.W (spt D.W i.1 p u) (spt D.W j.1 q (1 - u)) :=
        stp_iff.mpr ⟨_, _, _, _, _, _, _, u, hw1, hw2, hne_pair, hu, rfl, by rw [hflp]⟩
      have heq := presents_eq_of_stp D.presents hstp
      simpa only [spt, D.W_length] using heq
    have hconst := const_of_near (v := fun u =>
        g i (per (D.fLen i) (p + u)) + g j (per (D.fLen j) (q + (1 - u))))
      (lt_min hδ₁ hδ₂) (fun s hs t ht hst => by
        have hdist1 : ‖per (D.fLen i) (p + s) - per (D.fLen i) (p + t)‖ < ε₁ := by
          simpa [Real.dist_eq, Complex.dist_eq] using
            hd₁ s hs t ht (lt_of_lt_of_le hst (min_le_left _ _))
        have hdist2 : ‖per (D.fLen j) (q + (1 - s)) - per (D.fLen j) (q + (1 - t))‖ < ε₂ := by
          simpa [Real.dist_eq, Complex.dist_eq] using
            hd₂ s hs t ht (lt_of_lt_of_le hst (min_le_right _ _))
        have e1 := h1 _ (by simp [norm_per]) _ (by simp [norm_per]) hdist1
        have e2 := h2 _ (by simp [norm_per]) _ (by simp [norm_per]) hdist2
        dsimp only at e1 e2
        rw [hstp_u s hs, hstp_u t ht] at e1
        have e3 := e1.symm.trans e2
        rw [zmod2_neg_eq, zmod2_neg_eq] at e3
        have hsum : (g i (per (D.fLen i) (p + s)) + g j (per (D.fLen j) (q + (1 - s)))) +
            (g i (per (D.fLen i) (p + t)) + g j (per (D.fLen j) (q + (1 - t)))) = 0 := by
          calc _ = (g i (per (D.fLen i) (p + s)) + g i (per (D.fLen i) (p + t))) +
                   (g j (per (D.fLen j) (q + (1 - s))) + g j (per (D.fLen j) (q + (1 - t)))) := by
                    ring
            _ = _ := by rw [e3, zmod2_add_self]
        exact zmod2_eq_of_add_eq_zero hsum)
    intro u hu
    simpa using hconst u hu
  -- Define the edge 1-cochain `y : Fin D.numE → ZMod 2`.
  let y : Fin D.numE → ZMod 2 := fun k =>
    let d := D.eBase k
    let i := D.fIdx d
    let p := D.fPos d
    g i (per (D.fLen i) p) + g i (per (D.fLen i) (p + 1))
  have hy_dart : ∀ (i : Fin D.numF) (p : Fin (D.fLen i)),
      y (D.eIdx (D.dart i p.1)) = g i (per (D.fLen i) p.1) + g i (per (D.fLen i) (p.1 + 1)) := by
    intro i p
    let d := D.dart i p.1
    have hcd : D.col d = true := D.col_dart i p.1
    let k := D.eIdx d
    have hse : M.SameEdge (D.eBase k) d := D.sameEdge_eBase_eIdx d
    rcases D.eq_or_rev_of_sameEdge hse (by rw [D.heBase_col, hcd]) with hEq | hRev
    · have hi : D.fIdx (D.eBase k) = i := by rw [← hEq, D.fIdx_dart]
      have hp : D.fPos (D.eBase k) = p.1 := by rw [← hEq, D.fPos_dart i p.2]
      dsimp only [y]
      rw [hi, hp]
    · have hconst := hedge_const (D.eBase k) (D.heBase_col k) 1 ⟨zero_le_one, le_rfl⟩
      have h11 : (1 : ℝ) - 1 = 0 := by ring
      rw [h11, add_zero] at hconst
      have hi : D.fIdx (D.rev (D.eBase k)) = i := by rw [← hRev, D.fIdx_dart]
      have hp : D.fPos (D.rev (D.eBase k)) = p.1 := by rw [← hRev, D.fPos_dart i p.2]
      rw [hi, hp] at hconst
      have hsum : y k + (g i (per (D.fLen i) p.1) + g i (per (D.fLen i) (p.1 + 1))) = 0 := by
        dsimp only [y]
        calc (g (D.fIdx (D.eBase k)) (per (D.fLen (D.fIdx (D.eBase k))) (D.fPos (D.eBase k))) +
              g (D.fIdx (D.eBase k)) (per (D.fLen (D.fIdx (D.eBase k))) (D.fPos (D.eBase k) + 1))) +
             (g i (per (D.fLen i) p.1) + g i (per (D.fLen i) (p.1 + 1)))
            = (g (D.fIdx (D.eBase k)) (per (D.fLen (D.fIdx (D.eBase k))) (D.fPos (D.eBase k) + 1)) +
               g i (per (D.fLen i) p.1)) +
              (g (D.fIdx (D.eBase k)) (per (D.fLen (D.fIdx (D.eBase k))) (D.fPos (D.eBase k))) +
               g i (per (D.fLen i) (p.1 + 1))) := by ring
          _ = 0 := by rw [hconst, zmod2_add_self]
      exact zmod2_eq_of_add_eq_zero hsum
  -- Around every face `i`, `∑ p, y (eIdx (dart i p)) = 0`.
  have hy_face : ∀ i : Fin D.numF, ∑ p : Fin (D.fLen i), y (D.eIdx (D.dart i p.1)) = 0 := by
    intro i
    have hstep : ∀ p : Fin (D.fLen i),
        per (D.fLen i) ((p.1 : ℝ) + 1) = per (D.fLen i) (((p.1 + 1) % D.fLen i : ℕ) : ℝ) := by
      intro p
      by_cases hlt : p.1 + 1 < D.fLen i
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
      · have heq : p.1 + 1 = D.fLen i := by omega
        rw [heq, Nat.mod_self, Nat.cast_zero]
        have h1 : (p.1 : ℝ) + 1 = (0 : ℝ) + D.fLen i := by rw [zero_add]; exact_mod_cast heq
        rw [h1, per_add_self (D.fLen_pos i).ne']
    simp_rw [hy_dart, hstep]
    exact sum_cycle_diff_zmod2 (D.fLen_pos i) (fun p => g i (per (D.fLen i) p.1))
  -- Solve `∂₁* w = y` using Step 1.
  obtain ⟨w, hw⟩ := exists_potential_of_face_sum_zero D hχ y hy_face
  -- Shift each `g i` to `g' i` matching `w` at every corner of face `i`.
  let c : Fin D.numF → ZMod 2 := fun i => g i (per (D.fLen i) 0) + w (Quot.mk M.vStep (D.fBase i))
  let g' : Fin D.numF → ℂ → ZMod 2 := fun i z => g i z + c i
  have hg'_prim : ∀ i : Fin D.numF, IsPrim φ (fun z : ℂ => D.toSpace (i.1, z)) (g' i) := by
    intro i
    obtain ⟨ε, hε, h1⟩ := hg i
    refine ⟨ε, hε, fun a ha b hb hab => ?_⟩
    rw [h1 a ha b hb hab, zmod2_neg_eq, zmod2_neg_eq]
    dsimp only [g']
    calc g i a + g i b = g i a + g i b + (c i + c i) := by rw [zmod2_add_self, add_zero]
      _ = (g i a + c i) + (g i b + c i) := by ring
  have hg'_corner : ∀ (i : Fin D.numF) (p : ℕ), p ≤ D.fLen i →
      g' i (per (D.fLen i) p) = w (Quot.mk M.vStep (D.dart i p)) := by
    intro i p
    induction p with
    | zero =>
      intro _
      dsimp only [g', c, MapWordData.dart]
      rw [Nat.cast_zero, Function.iterate_zero_apply]
      calc g i (per (D.fLen i) 0) + (g i (per (D.fLen i) 0) + w (Quot.mk M.vStep (D.fBase i)))
          = (g i (per (D.fLen i) 0) + g i (per (D.fLen i) 0)) + w (Quot.mk M.vStep (D.fBase i)) := by ring
        _ = w (Quot.mk M.vStep (D.fBase i)) := by rw [zmod2_add_self, zero_add]
    | succ p ih =>
      intro hp
      have hplt : p < D.fLen i := by omega
      have hprev := ih (by omega)
      have hdiff : g i (per (D.fLen i) p) + g i (per (D.fLen i) (p + 1)) =
          w (Quot.mk M.vStep (D.dart i p)) + w (Quot.mk M.vStep (D.dart i (p + 1))) := by
        rw [← hy_dart i ⟨p, hplt⟩, hw (D.dart i p)]
        congr 1
        have hfs : M.SameVertex (M.t0 (D.dart i p)) (D.dart i (p + 1)) := by
          rw [D.dart_succ]
          exact M.sameVertex_t1 (M.t0 (D.dart i p))
        exact congrArg w hfs
      have hcast : ((p + 1 : ℕ) : ℝ) = (p : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      have hsum : g' i (per (D.fLen i) (p + 1)) + w (Quot.mk M.vStep (D.dart i (p + 1))) = 0 := by
        have hp0 : g i (per (D.fLen i) p) + c i = w (Quot.mk M.vStep (D.dart i p)) := hprev
        calc g' i (per (D.fLen i) (p + 1)) + w (Quot.mk M.vStep (D.dart i (p + 1)))
            = (g i (per (D.fLen i) p) + g i (per (D.fLen i) p)) +
              (g i (per (D.fLen i) (p + 1)) + c i + w (Quot.mk M.vStep (D.dart i (p + 1)))) := by
                dsimp only [g']; rw [zmod2_add_self, zero_add]
          _ = (g i (per (D.fLen i) p) + c i) +
              (g i (per (D.fLen i) p) + g i (per (D.fLen i) (p + 1))) +
              w (Quot.mk M.vStep (D.dart i (p + 1))) := by ring
          _ = w (Quot.mk M.vStep (D.dart i p)) +
              (w (Quot.mk M.vStep (D.dart i p)) + w (Quot.mk M.vStep (D.dart i (p + 1)))) +
              w (Quot.mk M.vStep (D.dart i (p + 1))) := by rw [hp0, hdiff]
          _ = (w (Quot.mk M.vStep (D.dart i p)) + w (Quot.mk M.vStep (D.dart i p))) +
              (w (Quot.mk M.vStep (D.dart i (p + 1))) + w (Quot.mk M.vStep (D.dart i (p + 1)))) := by ring
          _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
      exact zmod2_eq_of_add_eq_zero hsum
  -- Show `g'` is invariant under `Stp D.W`, hence under `PRel D.W`.
  let G : ℕ × ℂ → ZMod 2 := fun a => if hi : a.1 < D.numF then g' ⟨a.1, hi⟩ a.2 else 0
  have hG_eq : ∀ (i : Fin D.numF) (z : ℂ), G (i.1, z) = g' i z := fun i z => by
    simp [G, i.2]
  have hG_stp : ∀ a b, Stp D.W a b → G a = G b := by
    intro a b hstp
    obtain ⟨i, j, p, q, k, e, e', u, h1, h2, hne, hu, rfl, rfl⟩ := stp_iff.mp hstp
    obtain ⟨hi, hp, hj, hq, hrev, he'⟩ := D.partner_of_same_label h1 h2 hne
    have hflp : flp e e' u = 1 - u := by rw [he']; cases e <;> simp [flp]
    rw [hflp]
    let d := D.dart ⟨i, hi⟩ p
    have hcd : D.col d = true := D.col_dart ⟨i, hi⟩ p
    have hfi : D.fIdx d = ⟨i, hi⟩ := D.fIdx_dart ⟨i, hi⟩ p
    have hfp : D.fPos d = p := D.fPos_dart ⟨i, hi⟩ hp
    have hfj : D.fIdx (D.rev d) = ⟨j, hj⟩ := by rw [← hrev, D.fIdx_dart]
    have hfq : D.fPos (D.rev d) = q := by rw [← hrev, D.fPos_dart ⟨j, hj⟩ hq]
    have hconst := hedge_const d hcd u hu
    rw [hfi, hfp, hfj, hfq] at hconst
    have hcorner_eq : g' ⟨i, hi⟩ (per (D.fLen ⟨i, hi⟩) p) =
        g' ⟨j, hj⟩ (per (D.fLen ⟨j, hj⟩) (q + 1)) := by
      have hcast : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; rfl
      rw [← hcast, hg'_corner ⟨i, hi⟩ p hp.le, hg'_corner ⟨j, hj⟩ (q + 1) hq]
      congr 1
      have hfs : M.SameVertex (D.dart ⟨i, hi⟩ p) (D.dart ⟨j, hj⟩ (q + 1)) := by
        rw [D.dart_succ, hrev]
        change M.SameVertex d (M.t1 (M.t0 (M.t0 (M.t2 d))))
        rw [D.hM.t0_t0]
        exact (M.sameVertex_t2 d).trans (M.sameVertex_t1 (M.t2 d))
      exact hfs
    have hG_add : g' ⟨i, hi⟩ (per (D.fLen ⟨i, hi⟩) (p + u)) +
        g' ⟨j, hj⟩ (per (D.fLen ⟨j, hj⟩) (q + (1 - u))) = 0 := by
      calc g' ⟨i, hi⟩ (per (D.fLen ⟨i, hi⟩) (p + u)) +
           g' ⟨j, hj⟩ (per (D.fLen ⟨j, hj⟩) (q + (1 - u)))
          = (g ⟨i, hi⟩ (per (D.fLen ⟨i, hi⟩) (p + u)) +
             g ⟨j, hj⟩ (per (D.fLen ⟨j, hj⟩) (q + (1 - u)))) +
            (c ⟨i, hi⟩ + c ⟨j, hj⟩) := by dsimp only [g']; ring
        _ = (g ⟨i, hi⟩ (per (D.fLen ⟨i, hi⟩) p) +
             g ⟨j, hj⟩ (per (D.fLen ⟨j, hj⟩) (q + 1))) +
            (c ⟨i, hi⟩ + c ⟨j, hj⟩) := by rw [hconst]
        _ = g' ⟨i, hi⟩ (per (D.fLen ⟨i, hi⟩) p) +
            g' ⟨j, hj⟩ (per (D.fLen ⟨j, hj⟩) (q + 1)) := by dsimp only [g']; ring
        _ = 0 := by rw [hcorner_eq, zmod2_add_self]
    have hEq := zmod2_eq_of_add_eq_zero hG_add
    simp only [spt, D.W_length ⟨i, hi⟩, D.W_length ⟨j, hj⟩, hG_eq ⟨i, hi⟩, hG_eq ⟨j, hj⟩]
    exact hEq
  have hG_prel : ∀ a b, PRel D.W a b → G a = G b := by
    intro a b h
    induction h with
    | rel _ _ hs => exact hG_stp _ _ hs
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  -- Descend `G` to a global function `h : D.Space → ZMod 2`.
  have hlift : ∀ p : D.Space, ∃ a ∈ Dsk D.W, D.toSpace a = p := fun p =>
    D.presents.2.1.ge (mem_univ p)
  choose σ hσ1 hσ2 using hlift
  let h : D.Space → ZMod 2 := fun p => G (σ p)
  have hh : ∀ a ∈ Dsk D.W, h (D.toSpace a) = G a := fun a ha =>
    hG_prel (σ (D.toSpace a)) a ((D.presents.2.2 _ (hσ1 _) _ ha).mp (hσ2 _))
  -- Build a neighborhood of the diagonal using compactness of `Dsk D.W`.
  choose ε hε_pos hε_prim using hg'_prim
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ ε
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, D.numF_pos⟩⟩)
  let δ : ℝ := ε i₀
  have hδ_pos : 0 < δ := hε_pos i₀
  have hδ_le : ∀ i : Fin D.numF, δ ≤ ε i := fun i => hi₀_min i (Finset.mem_univ i)
  obtain ⟨M_coc, hM_coc, hcoc⟩ := hφ
  have hlocal : ∀ p : D.Space, ∃ O : Set D.Space, IsOpen O ∧ p ∈ O ∧ O ×ˢ O ⊆ M_coc ∧
      ∀ x ∈ O, ∃ b ∈ Dsk D.W, D.toSpace b = x ∧
        ∃ a ∈ Dsk D.W, D.toSpace a = p ∧ b.1 = a.1 ∧ ‖b.2 - a.2‖ < δ := by
    intro p
    let U : Set (ℕ × ℂ) :=
      ⋃ a ∈ Dsk D.W ∩ D.toSpace ⁻¹' {p}, ({a.1} : Set ℕ) ×ˢ ball a.2 δ
    have hU : IsOpen U := isOpen_biUnion fun _ _ => (isOpen_discrete _).prod isOpen_ball
    have hC : IsClosed (D.toSpace '' (Dsk D.W \ U)) :=
      (((isCompact_Dsk D.finW).diff hU).image_of_continuousOn
        (D.presents.1.mono sdiff_subset)).isClosed
    have hp : p ∉ D.toSpace '' (Dsk D.W \ U) := by
      rintro ⟨a, ha, rfl⟩
      exact ha.2 (mem_biUnion (x := a) ⟨ha.1, rfl⟩ ⟨rfl, mem_ball_self hδ_pos⟩)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (hM_coc p)
    obtain ⟨O₁, hO₁, hO₁o, hpO₁⟩ := mem_nhds_iff.mp (Filter.inter_mem hu hv)
    refine ⟨O₁ ∩ (D.toSpace '' (Dsk D.W \ U))ᶜ, hO₁o.inter hC.isOpen_compl, ⟨hpO₁, hp⟩, ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact huv ⟨(hO₁ hx.1).1, (hO₁ hy.1).2⟩
    · intro x hx
      refine ⟨σ x, hσ1 x, hσ2 x, ?_⟩
      have hmemU : σ x ∈ U := by
        by_contra hc
        exact hx.2 ⟨σ x, ⟨hσ1 x, hc⟩, hσ2 x⟩
      obtain ⟨a, ha, hba⟩ := mem_iUnion₂.mp hmemU
      exact ⟨a, ha.1, ha.2, hba.1, mem_ball_iff_norm.mp hba.2⟩
  choose O hO hpO hOM hOl using hlocal
  have hN : NearDiag (⋃ p : D.Space, O p ×ˢ O p) := fun p =>
    Filter.mem_of_superset (((hO p).prod (hO p)).mem_nhds ⟨hpO p, hpO p⟩)
      (subset_iUnion (fun q => O q ×ˢ O q) p)
  refine ⟨h, ⋃ p : D.Space, O p ×ˢ O p, hN, fun x y hxy => ?_⟩
  obtain ⟨p, hx, hy⟩ := mem_iUnion.mp hxy
  dsimp only at hx hy
  obtain ⟨b, hb, rfl, a, ha, hap, hba1, hba2⟩ := hOl p x hx
  obtain ⟨c', hc', rfl, a', ha', ha'p, hca1, hca2⟩ := hOl p y hy
  have hi : a.1 < D.numF := ((D.mem_dsk_iff _ _).mp ha).1
  have hj : a'.1 < D.numF := ((D.mem_dsk_iff _ _).mp ha').1
  have e1 : φ (D.toSpace b) p = h (D.toSpace b) + h p := by
    rw [← hap]
    have h1 := hε_prim ⟨a.1, hi⟩ b.2 (by simpa using ((D.mem_dsk_iff _ _).mp hb).2)
      a.2 (by simpa using ((D.mem_dsk_iff _ _).mp ha).2) (lt_of_lt_of_le hba2 (hδ_le ⟨a.1, hi⟩))
    dsimp only at h1
    have hb_eq : (a.1, b.2) = b := Prod.ext hba1.symm rfl
    rw [hb_eq, zmod2_neg_eq] at h1
    rw [h1, hh b hb, hh a ha, ← hb_eq, hG_eq ⟨a.1, hi⟩, hG_eq ⟨a.1, hi⟩]
  have e2 : φ p (D.toSpace c') = h p + h (D.toSpace c') := by
    rw [← ha'p]
    have h2 := hε_prim ⟨a'.1, hj⟩ a'.2 (by simpa using ((D.mem_dsk_iff _ _).mp ha').2)
      c'.2 (by simpa using ((D.mem_dsk_iff _ _).mp hc').2)
      (by rw [norm_sub_rev]; exact lt_of_lt_of_le hca2 (hδ_le ⟨a'.1, hj⟩))
    dsimp only at h2
    have hc_eq : (a'.1, c'.2) = c' := Prod.ext hca1.symm rfl
    rw [hc_eq, zmod2_neg_eq] at h2
    rw [h2, hh a' ha', hh c' hc', ← hc_eq, hG_eq ⟨a'.1, hj⟩, hG_eq ⟨a'.1, hj⟩]
  have e3 := hcoc (D.toSpace b) p (D.toSpace c') (hOM p ⟨hx, hpO p⟩) (hOM p ⟨hpO p, hy⟩) (hOM p ⟨hx, hy⟩)
  rw [Pi.zero_apply, Pi.zero_apply, sub_zero, zmod2_sub_eq_add, ← e3, e1, e2]
  calc (h (D.toSpace b) + h p) + (h p + h (D.toSpace c'))
      = h (D.toSpace c') + h (D.toSpace b) + (h p + h p) := by ring
    _ = h (D.toSpace c') + h (D.toSpace b) := by rw [zmod2_add_self, add_zero]

/-! ## Step 3: `IsSphere (WordSpace D.W)` via the surface classification -/

public section

/-- For any orientable word presentation `D : MapWordData M` of a closed sphere map `M`
(`M.eulerChar = 2`), the polygonal quotient surface `WordSpace D.W` is a topological sphere. -/
theorem MapWordData.isSphere {M : Map} (D : MapWordData M) (hχ : M.eulerChar = 2) :
    IsSphere (WordSpace D.W) := by
  let _ : T2Space D.Space := D.t2Space
  have hS : IsSurface D.Space := D.isSurface
  have hconn : ConnectedSpace D.Space := D.connectedSpace
  obtain ⟨a, b, c, ⟨e⟩⟩ := classification.{0} D.Space hS hconn
  obtain ⟨ht, f, hf⟩ := presents_ew a b c
  let _ : T2Space (SurfaceModel a b c) := ht
  -- `c = 0` because `bd D.Space = ∅`.
  have hcuffs_empty : cuffs D.Space = ∅ := by
    unfold cuffs
    rw [D.bd_eq_empty]
    ext C
    simp [componentsIn]
  have hc0 : c = 0 := by
    rw [← ncard_cuffs hf, ← ncard_cuffs_congr e, hcuffs_empty, Set.ncard_empty]
  -- `Nat.card (KCl D.Space (ZMod 2)) ≤ 1` because every cocycle is cobounding.
  have h0_mem : (0 : D.Space → D.Space → ZMod 2) ∈ KSet D.Space (ZMod 2) :=
    ⟨⟨univ, fun _ => univ_mem, fun _ _ _ _ _ _ => by simp⟩,
     ⟨0, univ, fun _ => univ_mem, fun _ _ _ _ _ => by simp⟩⟩
  have hsub : Subsingleton (KCl D.Space (ZMod 2)) := by
    refine ⟨fun q₁ q₂ => ?_⟩
    obtain ⟨φ₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨φ₂, rfl⟩ := Quotient.exists_rep q₂
    have h1 : CohRel φ₁.1 0 := cohRel_zero_of_isCoc D hχ φ₁.2.1
    have h2 : CohRel φ₂.1 0 := cohRel_zero_of_isCoc D hχ φ₂.2.1
    exact Quotient.sound (h1.trans h2.symm)
  have hcard_le : Nat.card (KCl D.Space (ZMod 2)) ≤ 1 :=
    (Nat.card_eq_one_iff_unique.mpr ⟨hsub, ⟨Quotient.mk _ ⟨0, h0_mem⟩⟩⟩).le
  have hpow : 2 ^ (2 * a + b) ≤ 1 := by
    rw [← card_lam_two a b, ← card_kCl (A := ZMod 2) hf, ← card_kCl_congr e]
    exact hcard_le
  have hab0 : 2 * a + b = 0 := by
    by_contra hne
    have hge : 1 ≤ 2 * a + b := Nat.pos_of_ne_zero hne
    have h2le : 2 ≤ 2 ^ (2 * a + b) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (2 * a + b) := Nat.pow_le_pow_right (by norm_num) hge
    omega
  have ha0 : a = 0 := by omega
  have hb0 : b = 0 := by omega
  subst ha0 hb0 hc0
  obtain ⟨e₀⟩ := isSphere_model
  exact ⟨e.trans e₀⟩

end

end MinorDecomp
