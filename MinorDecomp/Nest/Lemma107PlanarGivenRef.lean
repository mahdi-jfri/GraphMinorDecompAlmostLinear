module

public import MinorDecomp.Nest.PlanarBandMixed
import all MinorDecomp.Nest.PlanarBandMixed
import all MinorDecomp.Nest.Lemma107PlanarHelpers
import MinorDecomp.Wram.FastArithHook

/-!
# Explicit Refined Planar Band (`Lemma107PlanarGivenRef`)

Bundles the exact double-`pasteSimpleFace` structure of `RefinedPlanarBand` produced by
`mkRefinedPlanarBandMixed_aux` (`Nest/PlanarBandMixed.lean`) for an explicit
`PlanarBandSkeletonSpec`, exposing `M_ref`, `outer_ref`, `f_open₁`, `f_open₂`, `surfCells`, and
every cell refinement's `faceA`, `faceB`, and `chord` flags in terms of `Map.pasteInL` /
`Map.pasteInR`.
-/

namespace MinorDecomp

@[expose] public section

/-- Explicit double-paste description of a `RefinedPlanarBand` built from `(ms_out_sfs, skel, ms_r)`
at rotation `shift`. Exposes `M_ref`, `outer_ref`, `f_open₁`, `f_open₂`, `surfCells`, and the
`faceA`, `faceB`, and `chord` flag indices of every surface cell refinement. -/
structure PlanarBandRefExplicit {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ) (shift : ℕ)
    (ms_out_sfs : MultiCellStepSfs { toNodeMap := rc.M_out, real := fun _ => false } rc.outerCells)
    (ms_r : MultiCellStep { toNodeMap := rectMapLift rc rect, real := fun _ => false } (liftRectCells rc rect))
    (skel : PlanarBandSkeletonSpec (rc.emb.vEmb rect.x1) (rc.emb.vEmb rect.xR)
      (rc.emb.vEmb rect.yR) (rc.emb.vEmb rect.y1)
      (rect.inX.map rc.emb.vEmb) inG1 (rect.inY.map rc.emb.vEmb) inG2
      (rect.inR.map rc.emb.vEmb) (rect.inL.map rc.emb.vEmb))
    (rb : RefinedPlanarBand T hR arcChoice hN g rc hm rect inG1 inG2) where
  h1 : ms_out_sfs.ms.M'.toNodeMap.toMap.IsClosed
  hB : skel.B.toMap.IsClosed
  hL1 : ms_out_sfs.ms.M'.toNodeMap.faceLength
    (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
      ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩) =
    skel.B.faceLength skel.b₁
  hSb1 : skel.B.IsSimpleFace skel.b₁
  hP1 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
    (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
      ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
    skel.b₁ h1 hB hL1 hSb1).toMap.IsClosed
  h2 : ms_r.M'.toNodeMap.toMap.IsClosed
  hL2 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
    (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
      ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
    skel.b₁ h1 hB hL1 hSb1).faceLength
    (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12) =
    ms_r.M'.toNodeMap.faceLength ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩
  hS2 : ms_r.M'.toNodeMap.IsSimpleFace ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩
  h1_o_ne_x : ¬ ms_out_sfs.ms.M'.toNodeMap.SameFace
    (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
      ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
    ⟨rc.outer_out.1, Nat.lt_of_lt_of_le rc.outer_out.2 ms_out_sfs.ms.hF⟩
  hout1_ne_b2 : ¬ (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
    (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
      ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
    skel.b₁ h1 hB hL1 hSb1).SameFace
    (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
    (Map.pasteInL ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1
      ⟨rc.outer_out.1, Nat.lt_of_lt_of_le rc.outer_out.2 ms_out_sfs.ms.hF⟩ h1_o_ne_x)
  hop1_ne_b2 : ¬ (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
    (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
      ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
    skel.b₁ h1 hB hL1 hSb1).SameFace
    (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
    (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1 skel.f_op1 skel.hb1_op1)
  hop2_ne_b2 : ¬ (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
    (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
      ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
    skel.b₁ h1 hB hL1 hSb1).SameFace
    (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
    (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1 skel.f_op2 skel.hb1_op2)
  hsurfCells : rb.surfCells = rc.outerCells ++ liftRectCells rc rect
  hMref : rb.M_ref =
    (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
      (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
        ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
      skel.b₁ h1 hB hL1 hSb1).pasteSimpleFace ms_r.M'.toNodeMap
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
      ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩ hP1 h2 hL2 hS2
  houter : rb.outer_ref.1 =
    (Map.pasteInL
      (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1).toMap ms_r.M'.toNodeMap.toMap
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
      ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩ hP1 h2 hL2 hS2
      (Map.pasteInL ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1
        ⟨rc.outer_out.1, Nat.lt_of_lt_of_le rc.outer_out.2 ms_out_sfs.ms.hF⟩ h1_o_ne_x)
      hout1_ne_b2).1
  hfopen1 : rb.f_open₁.1 =
    (Map.pasteInL
      (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1).toMap ms_r.M'.toNodeMap.toMap
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
      ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩ hP1 h2 hL2 hS2
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1 skel.f_op1 skel.hb1_op1)
      hop1_ne_b2).1
  hfopen2 : rb.f_open₂.1 =
    (Map.pasteInL
      (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1).toMap ms_r.M'.toNodeMap.toMap
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
      ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩ hP1 h2 hL2 hS2
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
        (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift]
          ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
        skel.b₁ h1 hB hL1 hSb1 skel.f_op2 skel.hb1_op2)
      hop2_ne_b2).1
  hrefsL : ∀ (k : Fin rb.surfCells.length) (hk : k.1 < rc.outerCells.length),
    let M₁ := ms_out_sfs.ms.M'.toNodeMap
    let x₁ : Fin M₁.F := M₁.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩
    let P₁ := M₁.pasteSimpleFace skel.B x₁ skel.b₁ h1 hB hL1 hSb1
    let inL1 := Map.pasteInL M₁.toMap skel.B.toMap x₁ skel.b₁ h1 hB hL1 hSb1
    let b₂' := Map.pasteInR M₁.toMap skel.B.toMap x₁ skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12
    let inL2 := Map.pasteInL P₁.toMap ms_r.M'.toNodeMap.toMap b₂'
      ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩ hP1 h2 hL2 hS2
    let r0 := ms_out_sfs.ms.refs ⟨k.1, hk⟩
    (∃ (hA1 : ¬ M₁.SameFace x₁ r0.faceA) (hA2 : ¬ P₁.SameFace b₂' (inL1 r0.faceA hA1)),
      (rb.surfRefs k).faceA.1 = (inL2 (inL1 r0.faceA hA1) hA2).1) ∧
    (∃ (hB1 : ¬ M₁.SameFace x₁ r0.faceB) (hB2 : ¬ P₁.SameFace b₂' (inL1 r0.faceB hB1)),
      (rb.surfRefs k).faceB.1 = (inL2 (inL1 r0.faceB hB1) hB2).1) ∧
    (∀ a ∈ rc.outerCells[k.1]'hk |>.ports, ∀ b ∈ rc.outerCells[k.1]'hk |>.ports, a ≠ b →
      ∃ (hC1 : ¬ M₁.SameFace x₁ (r0.chord a b)) (hC2 : ¬ P₁.SameFace b₂' (inL1 (r0.chord a b) hC1)),
        ((rb.surfRefs k).chord a b).1 = (inL2 (inL1 (r0.chord a b) hC1) hC2).1)
  hrefsR : ∀ (k : Fin rb.surfCells.length) (hk : rc.outerCells.length ≤ k.1),
    let M₁ := ms_out_sfs.ms.M'.toNodeMap
    let x₁ : Fin M₁.F := M₁.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩
    let P₁ := M₁.pasteSimpleFace skel.B x₁ skel.b₁ h1 hB hL1 hSb1
    let b₂' := Map.pasteInR M₁.toMap skel.B.toMap x₁ skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12
    let M₂ := ms_r.M'.toNodeMap
    let x₂ : Fin M₂.F := ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩
    let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1 h2 hL2 hS2
    let hk' : k.1 - rc.outerCells.length < (liftRectCells rc rect).length := by
      have hlen : rb.surfCells.length = rc.outerCells.length + (liftRectCells rc rect).length := by
        rw [hsurfCells, List.length_append]
      have := k.2; omega
    let r0 := ms_r.refs ⟨k.1 - rc.outerCells.length, hk'⟩
    (∃ (hA : ¬ M₂.SameFace x₂ r0.faceA), (rb.surfRefs k).faceA.1 = (inR2 r0.faceA hA).1) ∧
    (∃ (hB : ¬ M₂.SameFace x₂ r0.faceB), (rb.surfRefs k).faceB.1 = (inR2 r0.faceB hB).1) ∧
    (∀ a ∈ (liftRectCells rc rect)[k.1 - rc.outerCells.length]'hk' |>.ports,
     ∀ b ∈ (liftRectCells rc rect)[k.1 - rc.outerCells.length]'hk' |>.ports, a ≠ b →
      ∃ (hC : ¬ M₂.SameFace x₂ (r0.chord a b)), ((rb.surfRefs k).chord a b).1 = (inR2 (r0.chord a b) hC).1)

end

public section

private theorem pasteInL_congr {M₁ M₂ : Map} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    (h1 : M₁.IsClosed) (h2 : M₂.IsClosed) (hL : M₁.faceLength x₁ = M₂.faceLength x₂)
    (hS : M₂.IsSimpleFace x₂) {a b : Fin M₁.F} (hab : a = b)
    (ha : ¬ M₁.SameFace x₁ a) (hb : ¬ M₁.SameFace x₁ b) :
    Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS a ha = Map.pasteInL M₁ M₂ x₁ x₂ h1 h2 hL hS b hb := by
  subst hab; rfl

private theorem planarBand_surfRefs_L {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂) (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    (k : Fin (cs₁ ++ cs₂).length) (hk : k.1 < cs₁.length) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let r := planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
      refs₁ h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off k
    let r0 := refs₁ ⟨k.1, hk⟩
    (∃ (hA1 : ¬ M₁.SameFace x₁ r0.faceA) (hA2 : ¬ P₁.SameFace b₂' (inL1 r0.faceA hA1)),
      r.faceA.1 = (inL2 (inL1 r0.faceA hA1) hA2).1) ∧
    (∃ (hB1 : ¬ M₁.SameFace x₁ r0.faceB) (hB2 : ¬ P₁.SameFace b₂' (inL1 r0.faceB hB1)),
      r.faceB.1 = (inL2 (inL1 r0.faceB hB1) hB2).1) ∧
    (∀ a ∈ cs₁[k.1]'hk |>.ports, ∀ b ∈ cs₁[k.1]'hk |>.ports, a ≠ b →
      ∃ (hC1 : ¬ M₁.SameFace x₁ (r0.chord a b)) (hC2 : ¬ P₁.SameFace b₂' (inL1 (r0.chord a b) hC1)),
        (r.chord a b).1 = (inL2 (inL1 (r0.chord a b) hC1) hC2).1) := by
  have hP1_SFLR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2
  dsimp only [planarBand_surfRefs]
  simp only [hk, ↓reduceDIte]
  refine ⟨⟨(h1_ne_x ⟨k.1, hk⟩).1, fun h => hP1_SFLR _ _ b₂ hb12 h.symm, ?_⟩,
          ⟨(h1_ne_x ⟨k.1, hk⟩).2, fun h => hP1_SFLR _ _ b₂ hb12 h.symm, ?_⟩,
          fun a ha b hb hab => ⟨(h1_ch_off ⟨k.1, hk⟩ a ha b hb hab).1, fun h => hP1_SFLR _ _ b₂ hb12 h.symm, ?_⟩⟩
  · rw [cellRefCast_faceA, CellRefinement.pasteL_faceA]
    exact congrArg Fin.val (pasteInL_congr hP1_val.1 h2_val.1 hL₂ hS₂ (CellRefinement.pasteL_faceA ..) _ _)
  · rw [cellRefCast_faceB, CellRefinement.pasteL_faceB]
    exact congrArg Fin.val (pasteInL_congr hP1_val.1 h2_val.1 hL₂ hS₂ (CellRefinement.pasteL_faceB ..) _ _)
  · rw [cellRefCast_chord]
    have hch1 := CellRefinement.pasteL_chord h1_val hB_val hL₁ hSb₁ (refs₁ ⟨k.1, hk⟩)
      (h1_ne_x ⟨k.1, hk⟩).1 (h1_ne_x ⟨k.1, hk⟩).2 (h1_ch_off ⟨k.1, hk⟩) ha hb hab
    have hch2 := CellRefinement.pasteL_chord hP1_val h2_val hL₂ hS₂
      ((refs₁ ⟨k.1, hk⟩).pasteL h1_val hB_val hL₁ hSb₁ (h1_ne_x ⟨k.1, hk⟩).1 (h1_ne_x ⟨k.1, hk⟩).2 (h1_ch_off ⟨k.1, hk⟩))
      (by rw [CellRefinement.pasteL_faceA]; exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm)
      (by rw [CellRefinement.pasteL_faceB]; exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm)
      (fun a' ha' b' hb' hab' => by
        have hc := CellRefinement.pasteL_chord h1_val hB_val hL₁ hSb₁ (refs₁ ⟨k.1, hk⟩)
          (h1_ne_x ⟨k.1, hk⟩).1 (h1_ne_x ⟨k.1, hk⟩).2 (h1_ch_off ⟨k.1, hk⟩) ha' hb' hab'
        refine ⟨by rw [hc]; exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm, ?_⟩
        rw [hc, Map.pasteFace_t2_L_out h1_val.1 hB_val.1 hL₁ hSb₁ _ _ (h1_ch_off ⟨k.1, hk⟩ a' ha' b' hb' hab').2]
        exact fun h' => hP1_SFLR _ _ b₂ hb12 h'.symm)
      ha hb hab
    rw [hch2]
    exact congrArg Fin.val (pasteInL_congr hP1_val.1 h2_val.1 hL₂ hS₂ hch1 _ _)

private theorem planarBand_surfRefs_R {M₁ B M₂ : NodeMap}
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    {x₁ : Fin M₁.F} {b₁ b₂ : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂) (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    {cs₁ cs₂ : List Cell}
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ne_x : ∀ i : Fin cs₁.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ne_x : ∀ i : Fin cs₂.length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    (k : Fin (cs₁ ++ cs₂).length) (hk : cs₁.length ≤ k.1) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12
    let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let r := planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
      refs₁ h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off k
    let hk' : k.1 - cs₁.length < cs₂.length := by
      have hlen : (cs₁ ++ cs₂).length = cs₁.length + cs₂.length := List.length_append
      have := k.2; omega
    let r0 := refs₂ ⟨k.1 - cs₁.length, hk'⟩
    (∃ (hA : ¬ M₂.SameFace x₂ r0.faceA), r.faceA.1 = (inR2 r0.faceA hA).1) ∧
    (∃ (hB : ¬ M₂.SameFace x₂ r0.faceB), r.faceB.1 = (inR2 r0.faceB hB).1) ∧
    (∀ a ∈ cs₂[k.1 - cs₁.length]'hk' |>.ports, ∀ b ∈ cs₂[k.1 - cs₁.length]'hk' |>.ports, a ≠ b →
      ∃ (hC : ¬ M₂.SameFace x₂ (r0.chord a b)), (r.chord a b).1 = (inR2 (r0.chord a b) hC).1) := by
  have hknot : ¬ k.1 < cs₁.length := Nat.not_lt.mpr hk
  have hk' : k.1 - cs₁.length < cs₂.length := by
    have hlen : (cs₁ ++ cs₂).length = cs₁.length + cs₂.length := List.length_append
    have := k.2; omega
  dsimp only [planarBand_surfRefs]
  simp only [hknot, ↓reduceDIte]
  refine ⟨⟨(h2_ne_x ⟨k.1 - cs₁.length, hk'⟩).1, by rw [cellRefCast_faceA, CellRefinement.pasteR_faceA]⟩,
          ⟨(h2_ne_x ⟨k.1 - cs₁.length, hk'⟩).2, by rw [cellRefCast_faceB, CellRefinement.pasteR_faceB]⟩,
          fun a ha b hb hab => ⟨(h2_ch_off ⟨k.1 - cs₁.length, hk'⟩ a ha b hb hab).1, ?_⟩⟩
  rw [cellRefCast_chord]
  exact congrArg Fin.val (CellRefinement.pasteR_chord hP1_val h2_val hL₂ hS₂
    (refs₂ ⟨k.1 - cs₁.length, hk'⟩) (h2_ne_x ⟨k.1 - cs₁.length, hk'⟩).1 (h2_ne_x ⟨k.1 - cs₁.length, hk'⟩).2
    (h2_ch_off ⟨k.1 - cs₁.length, hk'⟩) ha hb hab)

/-- Explicit variant of `refineAndPastePlanarBandMixed_with_rings_of_skel` exposing
`PlanarBandRefExplicit` (exact `M_ref`, `outer_ref`, `f_open₁`, `f_open₂`, `surfCells`, and
`surfRefs` via `Map.pasteInL`/`Map.pasteInR`). -/
theorem refineAndPastePlanarBandMixed_explicit {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    (hrings : RingCropOuterRings T hR arcChoice hN g rc)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ) (shift : ℕ)
    (hrot : rc.Ω_g.rotate shift =
      [rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2)
    (ms_out_sfs : MultiCellStepSfs { toNodeMap := rc.M_out, real := fun _ => false } rc.outerCells)
    (ms_r : MultiCellStep { toNodeMap := rectMapLift rc rect, real := fun _ => false } (liftRectCells rc rect))
    (skel : PlanarBandSkeletonSpec (rc.emb.vEmb rect.x1) (rc.emb.vEmb rect.xR)
      (rc.emb.vEmb rect.yR) (rc.emb.vEmb rect.y1)
      (rect.inX.map rc.emb.vEmb) inG1 (rect.inY.map rc.emb.vEmb) inG2
      (rect.inR.map rc.emb.vEmb) (rect.inL.map rc.emb.vEmb)) :
    ∃ rbm : RefinedPlanarBandMixed T hR arcChoice hN g rc hm rect inG1 inG2,
      PlanarBandOuterRingEnclose T hR arcChoice hN g rc hm rect inG1 inG2 rbm.rb ∧
      Nonempty (PlanarBandRefExplicit T hR arcChoice hN g rc hm rect inG1 inG2 shift
        ms_out_sfs ms_r skel rbm.rb) := by
  classical
  let c0 := rc.emb.vEmb rect.x1
  let c1 := rc.emb.vEmb rect.xR
  let c2 := rc.emb.vEmb rect.yR
  let c3 := rc.emb.vEmb rect.y1
  let inX := rect.inX.map rc.emb.vEmb
  let inY := rect.inY.map rc.emb.vEmb
  let inR := rect.inR.map rc.emb.vEmb
  let inL := rect.inL.map rc.emb.vEmb
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨_, _, hIO_inter, _, _, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  let BM_out : BaseMap := { toNodeMap := rc.M_out, real := fun _ => false }
  let ms_out := ms_out_sfs.ms
  let M₁ : NodeMap := ms_out.M'.toNodeMap
  have h1_val : M₁.IsValid := ms_out.valid.1
  have h1_chi : M₁.eulerChar = 2 := ms_out.euler.trans rc.hM_out_chi
  have h1_ori : M₁.IsOrientable := ms_out.orient.mpr rc.hM_out_ori
  have h1_node : ∀ v, M₁.IsNode v ↔ rc.M_out.IsNode v := ms_out.isNode_iff
  have hhole_unt : ∀ c ∈ rc.outerCells, ∀ hc : c.face < BM_out.F, ¬ BM_out.SameFace ⟨c.face, hc⟩ rc.hole_out :=
    fun c hc hcf => (rc.houterCells_props c hc).2.2.2.choose_spec.2.2
  have houter_unt : ∀ c ∈ rc.outerCells, ∀ hc : c.face < BM_out.F, ¬ BM_out.SameFace ⟨c.face, hc⟩ rc.outer_out :=
    fun c hc hcf => (rc.houterCells_props c hc).2.2.2.choose_spec.2.1
  let hole₁ : Fin M₁.F := ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out.hF⟩
  let outer₁ : Fin M₁.F := ⟨rc.outer_out.1, Nat.lt_of_lt_of_le rc.outer_out.2 ms_out.hF⟩
  let x₁ : Fin M₁.F := M₁.faceStep^[shift] hole₁
  have hx₁_sf : M₁.SameFace hole₁ x₁ := M₁.toMap.sameFace_faceStep_iterate hole₁ shift
  have hS₁ : M₁.IsSimpleFace x₁ := isSimpleFace_rotate' h1_val (ms_out.untouched_isSimpleFace hhole_unt rc.hM_out_hole_simple) shift
  have h1_labs : M₁.faceLabs x₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some := by
    rw [faceLabs_rotate' h1_val hole₁ shift, ms_out.untouched_faceLabs hhole_unt, rc.hM_out_hole_labs, ← List.map_rotate, hrot]
  have h1_o_app : M₁.AppearsAround outer₁ S.sites := ms_out.untouched_appears rc.outer_out houter_unt S.sites rc.hM_out_outer
  have h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁ := fun h =>
    rc.hM_out_outer_ne_hole (((ms_out.untouched_sameFace rc.hole_out hhole_unt rc.outer_out).mp (hx₁_sf.trans h)).symm)
  let M_r := rectMapLift rc rect
  let cs_r := liftRectCells rc rect
  obtain ⟨hMr_val, hMr_chi, hMr_ori, hMr_simp, hMr_node, hMr_labs, hbdry_nd, hRL_miss, hnode_Ω,
      hcsr_props, _, _, _, _, _, _⟩ := rectMapLift_props rc rect
  let BM_r : BaseMap := { toNodeMap := M_r, real := fun _ => false }
  let M₂ : NodeMap := ms_r.M'.toNodeMap
  have h2_val : M₂.IsValid := ms_r.valid.1
  have h2_chi : M₂.eulerChar = 2 := ms_r.euler.trans hMr_chi
  have h2_ori : M₂.IsOrientable := ms_r.orient.mpr hMr_ori
  have h2_node : ∀ v, M₂.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v := fun v => (ms_r.isNode_iff v).trans (hMr_node v)
  have hfrect_unt : ∀ c ∈ cs_r, ∀ hc : c.face < BM_r.F, ¬ BM_r.SameFace ⟨c.face, hc⟩ rect.f_rect :=
    fun c hc hcf => (hcsr_props c hc).2.2.2.2.choose_spec.2
  let x₂ : Fin M₂.F := ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩
  have hS₂ : M₂.IsSimpleFace x₂ := ms_r.untouched_isSimpleFace hfrect_unt hMr_simp
  have h2_labs : M₂.faceLabs x₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some :=
    (ms_r.untouched_faceLabs hfrect_unt).trans hMr_labs
  have hΩ_rot_nd : ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).Nodup := hrot ▸ List.nodup_rotate.mpr rc.hΩ_nd
  have hmem_Ω_iff : ∀ v, v ∈ rc.Ω_g ↔ v ∈ [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2 := fun v => by
    rw [← hrot, List.mem_rotate]
  have hskel_nd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup := by
    have hperm : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2).Perm
        ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2) := by
      simp only [List.cons_append, List.nil_append, List.append_assoc]
      refine List.Perm.cons c0 ?_
      have h1' : (c1 :: c2 :: c3 :: (inX ++ (inG1 ++ (inY ++ inG2)))).Perm
          (inX ++ (c1 :: c2 :: c3 :: (inG1 ++ (inY ++ inG2)))) := by
        simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [c1, c2, c3]) (l₂ := inX)).append_right (inG1 ++ (inY ++ inG2))
      refine h1'.trans (List.Perm.append_left inX (List.Perm.cons c1 ?_))
      have h2' : (c2 :: c3 :: (inG1 ++ (inY ++ inG2))).Perm (inG1 ++ (c2 :: c3 :: (inY ++ inG2))) := by
        simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [c2, c3]) (l₂ := inG1)).append_right (inY ++ inG2)
      refine h2'.trans (List.Perm.append_left inG1 (List.Perm.cons c2 ?_))
      simpa [List.append_assoc] using (List.perm_append_comm (l₁ := [c3]) (l₂ := inY)).append_right inG2
    have hRL_nd : (inR ++ inL).Nodup :=
      ((List.sublist_append_right ([c0] ++ inX ++ [c1]) inR).append (List.sublist_append_right ([c2] ++ inY ++ [c3]) inL)).nodup
        (by dsimp only [c0, c1, c2, c3, inX, inY, inR, inL]; simpa [List.append_assoc] using hbdry_nd)
    rw [show [c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL =
        ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2) ++ (inR ++ inL) by simp [List.append_assoc], List.nodup_append]
    exact ⟨hperm.nodup_iff.mpr hΩ_rot_nd, hRL_nd, fun a ha b hb hab =>
      hRL_miss a (hab ▸ List.mem_append.mp hb) ((hmem_Ω_iff a).mpr (hperm.subset ha))⟩
  rcases skel with ⟨B, b₁, b₂, f_op1, f_op2, hB_val, hB_chi, hB_ori, hB_node,
      hSb₁, hSb₂, hSop1, hSop2, hb12, hb1_op1, hb1_op2, hb2_op1, hb2_op2, hop12,
      hB_disj12, hlb1, hlb2, hlop1, hlop2, hB_cover⟩
  have hL₁ : M₁.faceLength x₁ = B.faceLength b₁ := by
    have := congrArg List.length (h1_labs.trans hlb1.symm); simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hB_notRL_Ω : ∀ v, B.IsNode v → ¬ (v ∈ inR ∨ v ∈ inL) → v ∈ [c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2 := fun v hvB hnot => by
    have h := (hB_node v).mp hvB
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with ((((((rfl | rfl | rfl | rfl) | h) | h) | h) | h) | h) | h
    · left; left; left; left; left; left; left; rfl
    · left; left; left; left; left; right; rfl
    · left; left; left; right; rfl
    · left; right; rfl
    · left; left; left; left; left; left; right; exact h
    · left; left; left; left; right; exact h
    · left; left; right; exact h
    · right; exact h
    · exact (hnot (Or.inl h)).elim
    · exact (hnot (Or.inr h)).elim
  have hB_in_Ig : ∀ v, B.IsNode v → v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts := fun v hvB => by
    by_cases hRL : v ∈ inR ∨ v ∈ inL
    · obtain ⟨u, hu, rfl⟩ : ∃ u, (u ∈ rect.inR ∨ u ∈ rect.inL) ∧ rc.emb.vEmb u = v := by
        rcases hRL with h | h
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inl hu, rfl⟩
        · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inr hu, rfl⟩
      have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; apply List.mem_map_of_mem; rcases hu with h | h <;> simp [h]
      simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm
      exact (rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u ⟨z, hz⟩))).1, rfl⟩
    · exact Or.inl (Or.inl ((rc.hΩ_track v).mp ((hmem_Ω_iff v).mpr (hB_notRL_Ω v hvB hRL))))
  have hdisj1 : ∀ v, M₁.IsNode v → B.IsNode v → some v ∈ M₁.faceLabs x₁ := fun v hv1 hvB => by
    rw [h1_labs]; apply List.mem_map_of_mem
    refine hB_notRL_Ω v hvB fun hRL => ?_
    obtain ⟨u, hu, rfl⟩ : ∃ u, (u ∈ rect.inR ∨ u ∈ rect.inL) ∧ rc.emb.vEmb u = v := by
      rcases hRL with h | h
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inl hu, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inr hu, rfl⟩
    have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; apply List.mem_map_of_mem; rcases hu with h | h <;> simp [h]
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm
    exact hRL_miss _ hRL ((rc.hΩ_track _).mpr (hIO_inter ▸ ⟨(rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u ⟨z, hz⟩))).1, rfl⟩,
      rc.hM_out_nodes _ ((h1_node _).mp hv1)⟩))
  obtain ⟨hP1_val, hP1_chi, hP1_ori, hP1_node, _, hP1_fR, _, _, _, _, _⟩ :=
    NodeMap.pasteSimpleFace_by_faceLabs h1_val hB_val hS₁ hSb₁ (h1_labs.trans hlb1.symm) hdisj1
  let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let b₂' : Fin P₁.F := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12
  have hSb₂' : P₁.IsSimpleFace b₂' := (hP1_fR b₂ hb12).2 hSb₂
  have hb2'_labs : P₁.faceLabs b₂' = M₂.faceLabs x₂ := ((hP1_fR b₂ hb12).1.trans hlb2).trans h2_labs.symm
  have hL₂ : P₁.faceLength b₂' = M₂.faceLength x₂ := by
    have := congrArg List.length hb2'_labs; simpa [NodeMap.faceLabs, Map.faceFlags] using this
  have hdisj2 : ∀ v, P₁.IsNode v → M₂.IsNode v → some v ∈ P₁.faceLabs b₂' := fun v hv1 hv2 => by
    rw [hb2'_labs, h2_labs]; apply List.mem_map_of_mem
    obtain ⟨u, hu_rect, rfl⟩ := (h2_node v).mp hv2
    have hu_in : rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
      (rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu_rect))).1, rfl⟩
    have hm_of_Ω : rc.emb.vEmb u ∈ rc.Ω_g → rc.emb.vEmb u ∈ [c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL := fun hΩ => by
      have hm := hnode_Ω u hu_rect hΩ; simp only [List.mem_append, List.mem_singleton] at hm ⊢
      rcases hm with ((((h | h) | h) | h) | h) | h
      · left; left; left; left; left; left; left; exact h
      · left; left; left; left; left; left; right; exact h
      · left; left; left; left; left; right; exact h
      · left; left; left; right; exact h
      · left; left; right; exact h
      · left; right; exact h
    rcases (hP1_node _).mp hv1 with hv_out | hv_B
    · exact hm_of_Ω ((rc.hΩ_track _).mpr (hIO_inter ▸ ⟨hu_in, rc.hM_out_nodes _ ((h1_node _).mp hv_out)⟩))
    · by_cases hRL : rc.emb.vEmb u ∈ inR ∨ rc.emb.vEmb u ∈ inL
      · rcases hRL with h | h <;> simp [h]
      · exact hm_of_Ω ((hmem_Ω_iff _).mpr (hB_notRL_Ω _ hv_B hRL))
  obtain ⟨hP2_val, hP2_chi, hP2_ori, hP2_node, hP2_fL, _, _, _, _, _, _⟩ :=
    NodeMap.pasteSimpleFace_by_faceLabs hP1_val h2_val hSb₂' hS₂ hb2'_labs hdisj2
  have hP_nodes_12 : ∀ v, (P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v := fun v => by
    rw [hP2_node v, hP1_node v]
    refine ⟨fun h => ?_, fun h => h.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr⟩
    rcases h with (h | hB) | h2
    · exact Or.inl h
    · by_cases hRL : v ∈ inR ∨ v ∈ inL
      · right
        obtain ⟨u, hu, rfl⟩ : ∃ u, (u ∈ rect.inR ∨ u ∈ rect.inL) ∧ rc.emb.vEmb u = v := by
          rcases hRL with h | h
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inl hu, rfl⟩
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h; exact ⟨u, Or.inr hu, rfl⟩
        have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by rw [rect.hf_labs]; apply List.mem_map_of_mem; rcases hu with h | h <;> simp [h]
        simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact (h2_node _).mpr ⟨u, ⟨z, hz⟩, rfl⟩
      · left
        have hm : some v ∈ rc.M_out.faceLabs rc.hole_out := by rw [rc.hM_out_hole_labs]; exact List.mem_map_of_mem ((hmem_Ω_iff v).mpr (hB_notRL_Ω v hB hRL))
        simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact (h1_node v).mpr ⟨z, hz⟩
    · exact Or.inr h2
  have h1_V_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, M₂.IsNode v → M₁.IsNode v := fun v hvO hv2 => by
    obtain ⟨u, hu, rfl⟩ := (h2_node v).mp hv2
    have hvΩ : rc.emb.vEmb u ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨(rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu))).1, rfl⟩, hvO⟩)
    have hm : some (rc.emb.vEmb u) ∈ rc.M_out.faceLabs rc.hole_out := by rw [rc.hM_out_hole_labs]; exact List.mem_map_of_mem hvΩ
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact (h1_node _).mpr ⟨z, hz⟩
  have h2_V_node : ∀ v ∈ rc.emb.vEmb '' rect.V_rect, M₁.IsNode v → M₂.IsNode v := by
    rintro v ⟨u, huV, rfl⟩ hv1
    have hu_lt : u < rc.S_g.graph.n := (st.hV_sub (rect.hV_sub_st huV)).1
    have hvΩ : rc.emb.vEmb u ∈ rc.Ω_g := (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨(rc.emb.hv_img _).mpr ⟨u, hu_lt, rfl⟩, rc.hM_out_nodes _ ((h1_node _).mp hv1)⟩)
    have hu_site : u ∈ rc.S_g.sites := by
      have hΩ' : rc.emb.vEmb u ∈ rc.S_g.sites.map rc.emb.vEmb := rc.emb.hsites.symm ▸ hvΩ
      obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hΩ'; exact (rc.emb.hv_inj (rc.hS_g.2.2 w hw) hu_lt hweq) ▸ hw
    have hm : some u ∈ rect.M_rect.faceLabs rect.f_rect := by
      rw [rect.hf_labs]; apply List.mem_map_of_mem
      have hu_b := rect.hV_sites u huV hu_site; simp only [List.mem_append, List.mem_singleton] at hu_b ⊢
      rcases hu_b with ((((h | h) | h) | h) | h) | h
      · left; left; left; left; left; left; left; exact h
      · left; left; left; left; left; left; right; exact h
      · left; left; left; left; left; right; exact h
      · left; left; left; right; exact h
      · left; left; right; exact h
      · left; right; exact h
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact (h2_node _).mpr ⟨u, ⟨z, hz⟩, rfl⟩
  have h1_ch_off : ∀ i : Fin rc.outerCells.length, ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((ms_out.refs i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((ms_out.refs i).chord a b)) ∧
      ¬ M₁.SameFace outer₁ ((ms_out.refs i).chord a b) := fun i a ha b hb hab =>
    let h1 := ms_out.chord_off_untouched hhole_unt i ha hb hab
    let h2 := ms_out.chord_off_untouched houter_unt i ha hb hab
    ⟨fun h => h1.1 (hx₁_sf.trans h), fun h => h1.2 (hx₁_sf.trans h), h2.1⟩
  have h2_ch_off : ∀ i : Fin cs_r.length, ∀ a ∈ cs_r[i].ports, ∀ b ∈ cs_r[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((ms_r.refs i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((ms_r.refs i).chord a b)) :=
    fun i a ha b hb hab => ms_r.chord_off_untouched hfrect_unt i ha hb hab
  have h1_ne_x : ∀ i : Fin rc.outerCells.length, ¬ M₁.SameFace x₁ (ms_out.refs i).faceA ∧ ¬ M₁.SameFace x₁ (ms_out.refs i).faceB :=
    fun i => ⟨fun h => (ms_out.refs_ne_untouched i rc.hole_out hhole_unt).1 (hx₁_sf.trans h).symm,
      fun h => (ms_out.refs_ne_untouched i rc.hole_out hhole_unt).2 (hx₁_sf.trans h).symm⟩
  have h2_ne_x : ∀ i : Fin cs_r.length, ¬ M₂.SameFace x₂ (ms_r.refs i).faceA ∧ ¬ M₂.SameFace x₂ (ms_r.refs i).faceB :=
    fun i => ⟨fun h => (ms_r.refs_ne_untouched i rect.f_rect hfrect_unt).1 h.symm,
      fun h => (ms_r.refs_ne_untouched i rect.f_rect hfrect_unt).2 h.symm⟩
  obtain ⟨rbm, hrbm_eq⟩ := mkRefinedPlanarBandMixed_aux T hR hCyl arcChoice hN g rc hm rect inG1 inG2
    M₁ B M₂ h1_val hB_val h2_val h1_chi hB_chi h2_chi h1_ori hB_ori h2_ori
    x₁ outer₁ b₁ b₂ f_op1 f_op2 x₂ hS₁ hSb₁ hSb₂ hS₂ hSop1 hSop2 h1_o_app h1_o_ne_x
    hb12 hb1_op1 hb1_op2 hb2_op1 hb2_op2 hop12 hL₁ hP1_val hP1_chi hP1_ori hL₂ hSb₂' hP2_val hP2_chi hP2_ori hP1_fR hP2_fL
    hskel_nd h1_labs hlb1 hlb2 h2_labs hlop1 hlop2 hB_disj12 hB_cover h1_node h2_node hP_nodes_12 h1_V_node h2_V_node
    ms_out.refs ms_out.faces_disjoint h1_ne_x
    (fun i => ms_out.refs_ne_untouched i rc.outer_out houter_unt)
    ms_out.chords_disjoint h1_ch_off
    ms_r.refs ms_r.faces_disjoint h2_ne_x ms_r.chords_disjoint h2_ch_off
  have hencl := planarBand_outerRingEnclose_aux T hR arcChoice hN g rc hrings hm rect
    ms_out_sfs B M₂ hB_val h2_val x₁ hx₁_sf hhole_unt b₁ b₂ x₂ hSb₁ hS₂ h1_o_ne_x
    hb12 hL₁ hP1_val hL₂ hP2_val hB_in_Ig h2_node h1_ne_x
    (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
    ms_r.refs h2_ne_x h2_ch_off
  have hP1_SFR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.1
  have hP1_SFLR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2
  have hout1_ne_b2 : ¬ P₁.SameFace b₂' (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ outer₁ h1_o_ne_x) :=
    fun h => hP1_SFLR outer₁ h1_o_ne_x b₂ hb12 h.symm
  have hop1_ne_b2 : ¬ P₁.SameFace b₂' (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f_op1 hb1_op1) :=
    fun h => hb2_op1 ((hP1_SFR b₂ hb12 f_op1 hb1_op1).mp h)
  have hop2_ne_b2 : ¬ P₁.SameFace b₂' (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f_op2 hb1_op2) :=
    fun h => hb2_op2 ((hP1_SFR b₂ hb12 f_op2 hb1_op2).mp h)
  refine ⟨rbm, ?_, ⟨?_⟩⟩
  · rw [hrbm_eq]
    intro r_next hg_lt Γ_r Γ f_op _hf_op hΓ_lab hsep
    exact hencl r_next hg_lt Γ f_op hΓ_lab hsep
  · rw [hrbm_eq]
    refine {
      h1 := h1_val.1, hB := hB_val.1, hL1 := hL₁, hSb1 := hSb₁, hP1 := hP1_val.1
      h2 := h2_val.1, hL2 := hL₂, hS2 := hS₂
      h1_o_ne_x := h1_o_ne_x, hout1_ne_b2 := hout1_ne_b2
      hop1_ne_b2 := hop1_ne_b2, hop2_ne_b2 := hop2_ne_b2
      hsurfCells := rfl, hMref := rfl, houter := rfl, hfopen1 := rfl, hfopen2 := rfl
      hrefsL := fun k hk =>
        planarBand_surfRefs_L h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
          ms_out.refs h1_ne_x
          (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
          ms_r.refs h2_ne_x h2_ch_off k hk
      hrefsR := fun k hk =>
        planarBand_surfRefs_R h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
          ms_out.refs h1_ne_x
          (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
          ms_r.refs h2_ne_x h2_ch_off k hk }

end

end MinorDecomp
