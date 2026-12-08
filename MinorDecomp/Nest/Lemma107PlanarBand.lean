module

public import MinorDecomp.Nest.Lemma107PlanarHelpers
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Planar Band Skeleton Specification (`AA^R`, Lemma 10.7)

`PlanarBandSkeletonSpec` packages a planar split band skeleton with the properties of
`planarBandSkeleton_full`, so callers can pass any deterministic skeleton map.
`planarBandSkeletonSpec_exists` gets one from `planarBandSkeleton_full`.
-/

namespace MinorDecomp

section BuildBand

end BuildBand

public section

/-- Specification of a planar split band skeleton `(B, b₁, b₂, f_op1, f_op2)` matching
`planarBandSkeleton_full`, so callers can pass any deterministic skeleton map `B`. -/
structure PlanarBandSkeletonSpec (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ) where
  B : NodeMap
  b₁ : Fin B.F
  b₂ : Fin B.F
  f_op1 : Fin B.F
  f_op2 : Fin B.F
  hB_val : B.IsValid
  hB_chi : B.eulerChar = 2
  hB_ori : B.IsOrientable
  hB_node : ∀ v, B.IsNode v ↔ v ∈ [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL
  hSb₁ : B.IsSimpleFace b₁
  hSb₂ : B.IsSimpleFace b₂
  hSop1 : B.IsSimpleFace f_op1
  hSop2 : B.IsSimpleFace f_op2
  hb12 : ¬ B.SameFace b₁ b₂
  hb1_op1 : ¬ B.SameFace b₁ f_op1
  hb1_op2 : ¬ B.SameFace b₁ f_op2
  hb2_op1 : ¬ B.SameFace b₂ f_op1
  hb2_op2 : ¬ B.SameFace b₂ f_op2
  hop12 : ¬ B.SameFace f_op1 f_op2
  hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂
  hlb1 : B.faceLabs b₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some
  hlb2 : B.faceLabs b₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some
  hlop1 : B.faceLabs f_op1 = ([c1] ++ inR ++ [c2] ++ inG1.reverse).map some
  hlop2 : B.faceLabs f_op2 = ([c3] ++ inL ++ [c0] ++ inG2.reverse).map some
  hB_cover : ∀ z : Fin B.F, B.SameFace b₁ z ∨ B.SameFace b₂ z ∨ B.SameFace f_op1 z ∨ B.SameFace f_op2 z

/-- Existence of a `PlanarBandSkeletonSpec` via `planarBandSkeleton_full`. -/
theorem planarBandSkeletonSpec_exists (c0 c1 c2 c3 : ℕ) (inX inG1 inY inG2 inR inL : List ℕ)
    (hnd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup) :
    Nonempty (PlanarBandSkeletonSpec c0 c1 c2 c3 inX inG1 inY inG2 inR inL) := by
  obtain ⟨B, b₁, b₂, f_op1, f_op2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20⟩ := planarBandSkeleton_full c0 c1 c2 c3 inX inG1 inY inG2 inR inL hnd
  exact ⟨⟨B, b₁, b₂, f_op1, f_op2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20⟩⟩

end

end MinorDecomp
