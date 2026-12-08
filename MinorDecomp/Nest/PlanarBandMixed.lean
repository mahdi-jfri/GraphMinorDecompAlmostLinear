module

public import MinorDecomp.Nest.Lemma107PlanarBand
public import MinorDecomp.Nest.PlanarMixedTrace
public import MinorDecomp.Nest.InnerCropRing
import MinorDecomp.Nest.PlanarCycleColor
public import MinorDecomp.Nest.OuterRingPreserve
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Refined Planar Band with Mixed-Band Cycle Tracing (`AA^R`, Lemma 10.7)

Extends `RefinedPlanarBand` (`Lemma107PlanarHelpers.lean`) via the additive wrapper
`RefinedPlanarBandMixed`, equipping the exact same `rb : RefinedPlanarBand` with
`traceMixedBandCycle` (powered by `PlanarMixedTrace.traceMixed_abstract_aux` and
`PlanarCycleColor.planarBand_multiPieceColor`) so cycles whose outer piece `P_out` dips into
`E_rect` while crossing an `O(Γ_g)` anchor edge still produce valid simple chord cycles and
separating 2-colorings between `f_open₁` and `f_open₂`.
-/

namespace MinorDecomp

public section

/-- Additive wrapper around `RefinedPlanarBand` providing `traceMixedBandCycle` on `rb.M_ref`
without altering `RefinedPlanarBand`. -/
structure RefinedPlanarBandMixed {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ) where
  rb : RefinedPlanarBand T hR arcChoice hN g rc hm rect inG1 inG2
  traceMixedBandCycle :
    ∀ {P_out P_rect : Path} (pX : Fin rect.inX.length) (pY : Fin rect.inY.length),
      let uX := rc.emb.vEmb (rect.inX[pX.1]'pX.2)
      let uY := rc.emb.vEmb (rect.inY[pY.1]'pY.2)
      P_out.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      2 ≤ P_out.verts.length →
      (∀ e ∈ P_out.edges, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges ∨ e ∈ rc.emb.eEmb '' rect.E_rect) →
      P_out.first = uX → P_out.last = uY →
      ∀ (t_O : Fin P_out.edges.length), P_out.edges[t_O] ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges →
      (∀ (t : Fin P_out.verts.length), t.1 ≤ t_O.1 → P_out.verts[t] ∈ rc.Ω_g → P_out.verts[t] ∈ rect.inX.map rc.emb.vEmb) →
      (∀ (t : Fin P_out.verts.length), t_O.1 < t.1 → P_out.verts[t] ∈ rc.Ω_g → P_out.verts[t] ∈ rect.inY.map rc.emb.vEmb) →
      P_rect.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m} →
      2 ≤ P_rect.verts.length →
      (∀ e ∈ P_rect.edges, e ∈ rc.emb.eEmb '' rect.E_rect) →
      P_rect.first = uX → P_rect.last = uY →
      (∀ v, v ∈ P_out.verts → v ∈ P_rect.verts → v = uX ∨ v = uY) →
      ∃ (Γ : List (Fin rb.M_ref.F)) (col : Fin rb.M_ref.F → Bool),
        rb.M_ref.IsCycle Γ ∧
        (∀ c ∈ Γ, ¬ rb.M_ref.SameFace rb.outer_ref c ∧ ¬ rb.M_ref.SameFace rb.f_open₁ c ∧ ¬ rb.M_ref.SameFace rb.f_open₂ c) ∧
        (∀ c ∈ Γ, (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ rb.M_ref.lab c = some v) ∧
          (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ rb.M_ref.lab (rb.M_ref.t0 c) = some v)) ∧
        (∀ v, (∃ c ∈ Γ, rb.M_ref.lab c = some v) ↔ (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ rb.M_ref.IsNode v) ∧
        col rb.f_open₁ = true ∧ col rb.f_open₂ = false ∧
        (∀ a b : Fin rb.M_ref.F, rb.M_ref.SameFaceSide Γ a b → col a = col b) ∧
        (∃ nds₁ : List ℕ, nds₁.Sublist P_out.verts ∧ (∀ v, v ∈ nds₁ ↔ v ∈ P_out.verts ∧ rb.M_ref.IsNode v) ∧
          nds₁.Sublist (Γ.map fun c => (rb.M_ref.lab c).getD 0)) ∧
        (∀ (p q : ℕ) (hp : p < q) (hq : q < P_out.verts.length) (he : p < P_out.edges.length),
          rb.M_ref.IsNode (P_out.verts[p]'(Nat.lt_trans hp hq)) → rb.M_ref.IsNode (P_out.verts[q]'hq) →
          (∀ t (_ht : p < t) (htq : t < q), ¬ rb.M_ref.IsNode (P_out.verts[t]'(Nat.lt_trans htq hq))) →
          ∀ (k : Fin rb.surfCells.length), P_out.edges[p]'he ∈ rb.surfCells[k].edges →
            rb.M_ref.OnCycle Γ ((rb.surfRefs k).chord (P_out.verts[p]'(Nat.lt_trans hp hq)) (P_out.verts[q]'hq))) ∧
        (∀ (p q : ℕ) (hp : p < q) (hq : q < P_rect.verts.length) (he : p < P_rect.edges.length),
          rb.M_ref.IsNode (P_rect.verts[p]'(Nat.lt_trans hp hq)) → rb.M_ref.IsNode (P_rect.verts[q]'hq) →
          (∀ t (_ht : p < t) (htq : t < q), ¬ rb.M_ref.IsNode (P_rect.verts[t]'(Nat.lt_trans htq hq))) →
          ∀ (k : Fin rb.surfCells.length), P_rect.edges[p]'he ∈ rb.surfCells[k].edges →
            rb.M_ref.OnCycle Γ ((rb.surfRefs k).chord (P_rect.verts[p]'(Nat.lt_trans hp hq)) (P_rect.verts[q]'hq)))

end

section Helpers

/-- Intermediate two-piece trace bundle keeping `M_ref` opaque during chord matching. -/
private structure TwoPieceFillStep (M₁ M₂ M_ref : NodeMap)
    (x₁ : Fin M₁.F) (x₂ : Fin M₂.F) (outer_ref f_open₁ f_open₂ : Fin M_ref.F)
    (inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F)
    (inF2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F)
    (cs₁ cs₂ : List Cell)
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (P_out P_rect : Path)
    (hPout_el : P_out.edges.length + 1 = P_out.verts.length)
    (hPrect_el : P_rect.edges.length + 1 = P_rect.verts.length) where
  Γ : List (Fin M_ref.F)
  colP : Fin M_ref.F → Bool
  Φ₁ : List (Fin M₁.F)
  Φ₂ : List (Fin M₂.F)
  nds₁ : List ℕ
  nds₂ : List ℕ
  hΦ₁_off : ∀ c ∈ Φ₁, ¬ M₁.SameFace x₁ c
  hΦ₂_off : ∀ c ∈ Φ₂, ¬ M₂.SameFace x₂ c
  hnds₁_iff : ∀ v, v ∈ nds₁ ↔ v ∈ P_out.verts ∧ M₁.IsNode v
  hnds₂_iff : ∀ v, v ∈ nds₂ ↔ v ∈ P_rect.verts ∧ M₂.IsNode v
  hnds₁_sub : nds₁.Sublist P_out.verts
  hnds₁_sub_Γ : nds₁.Sublist (Γ.map fun c => (M_ref.lab c).getD 0)
  hΓ_cyc : M_ref.IsCycle Γ
  hΓ_off : ∀ c ∈ Γ, ¬ M_ref.SameFace outer_ref c ∧ ¬ M_ref.SameFace f_open₁ c ∧ ¬ M_ref.SameFace f_open₂ c
  hΓ_ends : ∀ c ∈ Γ, (∃ v, (v ∈ nds₁ ∨ v ∈ nds₂) ∧ M_ref.lab c = some v) ∧
    (∃ v, (v ∈ nds₁ ∨ v ∈ nds₂) ∧ M_ref.lab (M_ref.t0 c) = some v)
  hΓ_labs : ∀ v, (∃ c ∈ Γ, M_ref.lab c = some v) ↔ v ∈ nds₁ ∨ v ∈ nds₂
  hΓ_on1 : ∀ k : Fin Φ₁.length, M_ref.OnCycle Γ (inF1 Φ₁[k] (hΦ₁_off _ (List.getElem_mem k.2)))
  hΓ_on2 : ∀ k : Fin Φ₂.length, M_ref.OnCycle Γ (inF2 Φ₂[k] (hΦ₂_off _ (List.getElem_mem k.2)))
  hcol_op1 : colP f_open₁ = true
  hcol_op2 : colP f_open₂ = false
  hcolP_sfs : ∀ a b : Fin M_ref.F, M_ref.SameFaceSide Γ a b → colP a = colP b
  hseg₁ : ∀ (p q : ℕ) (hp : p < q) (hq : q < P_out.verts.length) (he : p < P_out.edges.length),
    M₁.IsNode (P_out.verts[p]'(Nat.lt_trans hp hq)) → M₁.IsNode (P_out.verts[q]'hq) →
    (∀ t (_ht : p < t) (htq : t < q), ¬ M₁.IsNode (P_out.verts[t]'(Nat.lt_trans htq hq))) →
    ∀ (i : Fin cs₁.length), P_out.edges[p]'he ∈ cs₁[i].edges →
      P_out.verts[p]'(Nat.lt_trans hp hq) ∈ cs₁[i].ports ∧ P_out.verts[q]'hq ∈ cs₁[i].ports ∧
      ∃ k : Fin Φ₁.length, Φ₁[k] = (refs₁ i).chord (P_out.verts[p]'(Nat.lt_trans hp hq)) (P_out.verts[q]'hq)
  hseg₂ : ∀ (p q : ℕ) (hp : p < q) (hq : q < P_rect.verts.length) (he : p < P_rect.edges.length),
    M₂.IsNode (P_rect.verts[p]'(Nat.lt_trans hp hq)) → M₂.IsNode (P_rect.verts[q]'hq) →
    (∀ t (_ht : p < t) (htq : t < q), ¬ M₂.IsNode (P_rect.verts[t]'(Nat.lt_trans htq hq))) →
    ∀ (i : Fin cs₂.length), P_rect.edges[p]'he ∈ cs₂[i].edges →
      P_rect.verts[p]'(Nat.lt_trans hp hq) ∈ cs₂[i].ports ∧ P_rect.verts[q]'hq ∈ cs₂[i].ports ∧
      ∃ k : Fin Φ₂.length, Φ₂[k] = (refs₂ i).chord (P_rect.verts[p]'(Nat.lt_trans hp hq)) (P_rect.verts[q]'hq)

private theorem planarBand_twoPiece_step1 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ)
    (M₁ B M₂ : NodeMap)
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    (h1_chi : M₁.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    (x₁ outer₁ : Fin M₁.F) (b₁ b₂ f_op1 f_op2 : Fin B.F) (x₂ : Fin M₂.F)
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hSb₂ : B.IsSimpleFace b₂) (hS₂ : M₂.IsSimpleFace x₂)
    (h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hb2_op1 : ¬ B.SameFace b₂ f_op1) (hb2_op2 : ¬ B.SameFace b₂ f_op2) (hop12 : ¬ B.SameFace f_op1 f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hSb₂' : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12))
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsValid)
    (hout1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ outer₁ h1_o_ne_x))
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f_op2 hb1_op2))
    (hskel_nd : ([rc.emb.vEmb rect.x1, rc.emb.vEmb rect.xR, rc.emb.vEmb rect.yR, rc.emb.vEmb rect.y1] ++
      rect.inX.map rc.emb.vEmb ++ inG1 ++ rect.inY.map rc.emb.vEmb ++ inG2 ++
      rect.inR.map rc.emb.vEmb ++ rect.inL.map rc.emb.vEmb).Nodup)
    (h1_labs : M₁.faceLabs x₁ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2).map some)
    (hlb1 : B.faceLabs b₁ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2).map some)
    (hlb2 : B.faceLabs b₂ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some)
    (h2_labs : M₂.faceLabs x₂ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some)
    (hlop1 : B.faceLabs f_op1 = ([rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ inG1.reverse).map some)
    (hlop2 : B.faceLabs f_op2 = ([rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ inG2.reverse).map some)
    (hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂)
    (hB_cover : ∀ z : Fin B.F, B.SameFace b₁ z ∨ B.SameFace b₂ z ∨ B.SameFace f_op1 z ∨ B.SameFace f_op2 z)
    (h1_node : ∀ v, M₁.IsNode v ↔ rc.M_out.IsNode v)
    (h2_node : ∀ v, M₂.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v)
    (refs₁ : ∀ i : Fin rc.outerCells.length, CellRefinement M₁ rc.outerCells[i])
    (h1_cd : ∀ i j : Fin rc.outerCells.length, i ≠ j → ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ∀ a' ∈ rc.outerCells[j].ports, ∀ b' ∈ rc.outerCells[j].ports, a' ≠ b' → ¬ M₁.SameEdge ((refs₁ i).chord a b) ((refs₁ j).chord a' b'))
    (h1_ch_off : ∀ i : Fin rc.outerCells.length, ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)) ∧
      ¬ M₁.SameFace outer₁ ((refs₁ i).chord a b))
    (refs₂ : ∀ i : Fin (liftRectCells rc rect).length, CellRefinement M₂ (liftRectCells rc rect)[i])
    (h2_cd : ∀ i j : Fin (liftRectCells rc rect).length, i ≠ j →
      ∀ a ∈ (liftRectCells rc rect)[i].ports, ∀ b ∈ (liftRectCells rc rect)[i].ports, a ≠ b →
      ∀ a' ∈ (liftRectCells rc rect)[j].ports, ∀ b' ∈ (liftRectCells rc rect)[j].ports, a' ≠ b' →
        ¬ M₂.SameEdge ((refs₂ i).chord a b) ((refs₂ j).chord a' b'))
    (h2_ch_off : ∀ i : Fin (liftRectCells rc rect).length,
      ∀ a ∈ (liftRectCells rc rect)[i].ports, ∀ b ∈ (liftRectCells rc rect)[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    {P_out P_rect : Path} (pX : Fin rect.inX.length) (pY : Fin rect.inY.length)
    (hPout : P_out.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges)
    (hPout_len : 2 ≤ P_out.verts.length)
    (hPout_f : P_out.first = rc.emb.vEmb (rect.inX[pX.1]'pX.2))
    (hPout_l : P_out.last = rc.emb.vEmb (rect.inY[pY.1]'pY.2))
    (hPrect : P_rect.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hPrect_len : 2 ≤ P_rect.verts.length)
    (hPrect_E : ∀ e ∈ P_rect.edges, e ∈ rc.emb.eEmb '' rect.E_rect)
    (hPrect_f : P_rect.first = rc.emb.vEmb (rect.inX[pX.1]'pX.2))
    (hPrect_l : P_rect.last = rc.emb.vEmb (rect.inY[pY.1]'pY.2))
    (hinter : ∀ v, v ∈ P_out.verts → v ∈ P_rect.verts →
      v = rc.emb.vEmb (rect.inX[pX.1]'pX.2) ∨ v = rc.emb.vEmb (rect.inY[pY.1]'pY.2)) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let outer_ref := inL2 (inL1 outer₁ h1_o_ne_x) hout1_ne_b2
    let f_open₁ := inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2
    let f_open₂ := inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2
    let inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F := fun z hz =>
      inL2 (inL1 z hz) (fun h => (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2 _ _ b₂ hb12 h.symm)
    Nonempty (TwoPieceFillStep M₁ M₂ M_ref x₁ x₂ outer_ref f_open₁ f_open₂ inF1 inR2
      rc.outerCells (liftRectCells rc rect) refs₁ refs₂ P_out P_rect hPout.2.2.1 hPrect.2.2.1) := by
  classical
  intro P₁ inL1 inR1 b₂' M_ref inL2 inR2 outer_ref f_open₁ f_open₂ inF1
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨_, _, _, hV_u, _, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  let cs_r := liftRectCells rc rect
  obtain ⟨_, _, _, _, hMr_node, _, _, _, _, _, _, hcsr_edges, hcsr_cov, _, hcsr_np, hcsr_sh⟩ :=
    rectMapLift_props rc rect
  let inX := rect.inX.map rc.emb.vEmb
  let inY := rect.inY.map rc.emb.vEmb
  let pX' : Fin inX.length := ⟨pX.1, by simp [inX, pX.2]⟩
  let pY' : Fin inY.length := ⟨pY.1, by simp [inY, pY.2]⟩
  have huX_eq : inX[pX'.1]'pX'.2 = rc.emb.vEmb (rect.inX[pX.1]'pX.2) := by simp [inX, pX']
  have huY_eq : inY[pY'.1]'pY'.2 = rc.emb.vEmb (rect.inY[pY.1]'pY.2) := by simp [inY, pY']
  have huXY : inX[pX'.1]'pX'.2 ≠ inY[pY'.1]'pY'.2 := by
    have h1' : ([rc.emb.vEmb rect.x1, rc.emb.vEmb rect.xR, rc.emb.vEmb rect.yR, rc.emb.vEmb rect.y1] ++
        (inX ++ (inG1 ++ (inY ++ (inG2 ++ (rect.inR.map rc.emb.vEmb ++ rect.inL.map rc.emb.vEmb)))))).Nodup := by
      simpa [inX, inY, List.append_assoc] using hskel_nd
    rw [List.nodup_append] at h1'; have h1'' := h1'.2.1; rw [List.nodup_append] at h1''
    exact fun h => h1''.2.2 _ (List.getElem_mem pX'.2) _ (List.mem_append_right _ (List.mem_append_left _ (List.getElem_mem pY'.2))) h
  have h1_uX_node : M₁.IsNode (inX[pX'.1]'pX'.2) := by
    have hm : some (inX[pX'.1]'pX'.2) ∈ M₁.faceLabs x₁ := by
      rw [h1_labs]; exact List.mem_map_of_mem (by
        have h := List.getElem_mem pX'.2; simp only [List.mem_append]; left; left; left; left; left; left; right; exact h)
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
  have h1_uY_node : M₁.IsNode (inY[pY'.1]'pY'.2) := by
    have hm : some (inY[pY'.1]'pY'.2) ∈ M₁.faceLabs x₁ := by
      rw [h1_labs]; exact List.mem_map_of_mem (by
        have h := List.getElem_mem pY'.2; simp only [List.mem_append]; left; left; right; exact h)
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
  have h2_uX_node : M₂.IsNode (inX[pX'.1]'pX'.2) := by
    have hm : some (inX[pX'.1]'pX'.2) ∈ M₂.faceLabs x₂ := by
      rw [h2_labs]; exact List.mem_map_of_mem (by
        have h := List.getElem_mem pX'.2; simp only [List.mem_append]; left; left; left; left; left; left; right; exact h)
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
  have h2_uY_node : M₂.IsNode (inY[pY'.1]'pY'.2) := by
    have hm : some (inY[pY'.1]'pY'.2) ∈ M₂.faceLabs x₂ := by
      rw [h2_labs]; exact List.mem_map_of_mem (by
        have h := List.getElem_mem pY'.2; simp only [List.mem_append]; left; left; right; exact h)
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
  obtain ⟨Φ₁, nds₁, hΦ₁_pos, hnds₁_len, hnds₁_nd, hnds₁_0, hnds₁_l, hnds₁_iff,
      hΦ₁_spec, hΦ₁_vnd, hΦ₁_vlast, hΦ₁_edg, hΦ₁_link, hnds₁_sub, hseg₁⟩ :=
    traceOnePiecePath_aux h1_val refs₁
      (fun c hc e he => let ⟨hlt, _, h1, h2⟩ := rc.houterCells_edges c hc e he; ⟨hlt, h1, h2⟩)
      (fun e ⟨c, hc, hec⟩ => rc.houterCells_cov e (rc.houterCells_edges c hc e hec).2.1)
      (fun e he => let ⟨i, hi, _⟩ := rc.houterCells_cov e he; ⟨rc.outerCells[i], List.getElem_mem i.2, hi⟩)
      (fun c hc v hv hn => rc.houterCells_node_port c hc v hv ((h1_node v).mp hn))
      (fun i j hij v hvi hvj => (h1_node v).mpr (rc.houterCells_shared i j hij v hvi hvj))
      h1_cd (fun v hv => by have : v ∈ {w | w < S.graph.n} := hV_u ▸ Or.inr hv; exact this)
      (fun e he => let ⟨i, hi, _⟩ := rc.houterCells_cov e he; (rc.houterCells_edges _ (List.getElem_mem i.2) e hi).1)
      hPout hPout_len (hPout_f.trans huX_eq.symm) (hPout_l.trans huY_eq.symm) h1_uX_node h1_uY_node
  have hPrect_in : P_rect.IsPathIn S.graph {v | v < S.graph.n} (rc.emb.eEmb '' rect.E_rect) :=
    ⟨hPrect.1, hPrect.2.1, hPrect.2.2.1, hPrect.2.2.2.1, fun q =>
      ⟨(hPrect.2.2.2.2 q).1, hPrect_E _ (List.getElem_mem q.2), (hPrect.2.2.2.2 q).2.2⟩⟩
  obtain ⟨Φ₂, nds₂, hΦ₂_pos, hnds₂_len, hnds₂_nd, hnds₂_0, hnds₂_l, hnds₂_iff,
      hΦ₂_spec, hΦ₂_vnd, hΦ₂_vlast, hΦ₂_edg, hΦ₂_link, _, hseg₂⟩ :=
    traceOnePiecePath_aux h2_val refs₂
      (fun c hc e he => let ⟨hlt, _, h1, h2⟩ := hcsr_edges c hc e he; ⟨hlt, h1, h2⟩)
      (fun e ⟨c, hc, hec⟩ => hcsr_cov e (hcsr_edges c hc e hec).2.1)
      (fun e he => let ⟨i, hi, _⟩ := hcsr_cov e he; ⟨cs_r[i], List.getElem_mem i.2, hi⟩)
      (fun c hc v hv hn => hcsr_np c hc v hv ((hMr_node v).mpr ((h2_node v).mp hn)))
      (fun i j hij v hvi hvj => (h2_node v).mpr ((hMr_node v).mp (hcsr_sh i j hij v hvi hvj)))
      h2_cd (fun _ h => h)
      (fun e he => let ⟨i, hi, _⟩ := hcsr_cov e he; (hcsr_edges _ (List.getElem_mem i.2) e hi).1)
      hPrect_in hPrect_len (hPrect_f.trans huX_eq.symm) (hPrect_l.trans huY_eq.symm) h2_uX_node h2_uY_node
  have hΦ₁_off_all : ∀ c ∈ Φ₁, ¬ M₁.SameFace x₁ c ∧ ¬ M₁.SameFace x₁ (M₁.t2 c) ∧ ¬ M₁.SameFace outer₁ c := by
    intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, _, i, ha, hb, hch⟩ := hΦ₁_spec ⟨k, hk⟩
    have hne : nds₁[k]'(by omega) ≠ nds₁[k + 1]'(by omega) := fun h => by have := (List.Nodup.getElem_inj_iff hnds₁_nd).mp h; omega
    rw [show Φ₁[k]'hk = (refs₁ i).chord _ _ from hch]; exact h1_ch_off i _ ha _ hb hne
  have hΦ₂_off : ∀ c ∈ Φ₂, ¬ M₂.SameFace x₂ c ∧ ¬ M₂.SameFace x₂ (M₂.t2 c) := by
    intro c hc; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨_, _, i, ha, hb, hch⟩ := hΦ₂_spec ⟨k, hk⟩
    have hne : nds₂[k]'(by omega) ≠ nds₂[k + 1]'(by omega) := fun h => by have := (List.Nodup.getElem_inj_iff hnds₂_nd).mp h; omega
    rw [show Φ₂[k]'hk = (refs₂ i).chord _ _ from hch]; exact h2_ch_off i _ ha _ hb hne
  have hΦ₁_off : ∀ c ∈ Φ₁, ¬ M₁.SameFace x₁ c ∧ ¬ M₁.SameFace x₁ (M₁.t2 c) := fun c hc => ⟨(hΦ₁_off_all c hc).1, (hΦ₁_off_all c hc).2.1⟩
  let Γ := twoPieceCycleFlags h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ Φ₁ (fun c hc => (hΦ₁_off c hc).1) Φ₂ (fun c hc => (hΦ₂_off c hc).1)
  obtain ⟨hΓ_cyc, hΓ_ends, hΓ_labs, hnds₁_sub_Γ, hΓ_on1, hΓ_on2⟩ := glueTwoPieceCycle_aux h1_val hB_val h2_val hS₁ hSb₁ hSb₂ hS₂ hb12 hL₁ hP1_val hL₂ hP2_val
    huXY hΦ₁_pos hnds₁_len hnds₁_nd hnds₁_0 hnds₁_l (fun k => ⟨(hΦ₁_spec k).1, (hΦ₁_spec k).2.1⟩) hΦ₁_off hΦ₁_edg
    hΦ₂_pos hnds₂_len hnds₂_nd hnds₂_0 hnds₂_l (fun k => ⟨(hΦ₂_spec k).1, (hΦ₂_spec k).2.1⟩) hΦ₂_off hΦ₂_edg
    (fun v hv1 hv2 => by rw [huX_eq, huY_eq]; exact hinter v ((hnds₁_iff v).mp hv1).1 ((hnds₂_iff v).mp hv2).1)
  have hΓ_off := twoPieceCycleFlags_off_spec h1_val hB_val h2_val hSb₁ hS₂ h1_o_ne_x hb12 hb1_op1 hb1_op2 hL₁ hP1_val hL₂
    hout1_ne_b2 hop1_ne_b2 hop2_ne_b2 (fun c hc => (hΦ₁_off c hc).1) (fun c hc => (hΦ₁_off_all c hc).2.2) (fun c hc => (hΦ₂_off c hc).1)
  obtain ⟨colP, hcol_op1, hcol_op2, hcolP_sfs⟩ := planarBand_twoPieceColor_aux h1_val hB_val h2_val h1_chi h2_chi
    hS₁ hSb₁ hSb₂ hS₂ hb12 hb1_op1 hb1_op2 hb2_op1 hb2_op2 hop12 hL₁ hP1_val hL₂ hSb₂'
    hskel_nd h1_labs hlb1 hlb2 h2_labs hlop1 hlop2 hB_disj12 hB_cover pX' pY'
    hΦ₁_pos hΦ₁_off hΦ₁_edg hΦ₁_vnd hΦ₁_vlast hΦ₁_link
    ((hΦ₁_spec ⟨0, hΦ₁_pos⟩).1.trans (congrArg some hnds₁_0))
    ((hΦ₁_spec ⟨Φ₁.length - 1, by omega⟩).2.1.trans (congrArg some ((show nds₁[Φ₁.length - 1 + 1]'(by omega) = nds₁[Φ₁.length]'(by omega) by congr 1; omega).trans hnds₁_l)))
    hΦ₂_pos hΦ₂_off hΦ₂_edg hΦ₂_vnd hΦ₂_vlast hΦ₂_link
    ((hΦ₂_spec ⟨0, hΦ₂_pos⟩).1.trans (congrArg some hnds₂_0))
    ((hΦ₂_spec ⟨Φ₂.length - 1, by omega⟩).2.1.trans (congrArg some ((show nds₂[Φ₂.length - 1 + 1]'(by omega) = nds₂[Φ₂.length]'(by omega) by congr 1; omega).trans hnds₂_l)))
    hop1_ne_b2 hop2_ne_b2
  exact ⟨{
    Γ := Γ, colP := colP, Φ₁ := Φ₁, Φ₂ := Φ₂, nds₁ := nds₁, nds₂ := nds₂
    hΦ₁_off := fun c hc => (hΦ₁_off c hc).1, hΦ₂_off := fun c hc => (hΦ₂_off c hc).1
    hnds₁_iff := hnds₁_iff, hnds₂_iff := hnds₂_iff, hnds₁_sub := hnds₁_sub, hnds₁_sub_Γ := hnds₁_sub_Γ
    hΓ_cyc := hΓ_cyc, hΓ_off := hΓ_off, hΓ_ends := hΓ_ends, hΓ_labs := hΓ_labs
    hΓ_on1 := hΓ_on1, hΓ_on2 := hΓ_on2
    hcol_op1 := hcol_op1, hcol_op2 := hcol_op2, hcolP_sfs := hcolP_sfs
    hseg₁ := fun p q hp hq _he => hseg₁ p q hp hq, hseg₂ := fun p q hp hq _he => hseg₂ p q hp hq }⟩

private theorem planarBand_twoPiece_step2 {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    {M₁ M₂ M_ref : NodeMap} {x₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    {outer_ref f_open₁ f_open₂ : Fin M_ref.F}
    {inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F}
    {inF2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F}
    {refs₁ : ∀ i : Fin rc.outerCells.length, CellRefinement M₁ rc.outerCells[i]}
    {refs₂ : ∀ i : Fin (liftRectCells rc rect).length, CellRefinement M₂ (liftRectCells rc rect)[i]}
    {P_out P_rect : Path}
    (hPout : P_out.IsPathIn S.graph (T.outerSubgraph arcChoice rc.Γ_g).verts (T.outerSubgraph arcChoice rc.Γ_g).edges)
    (hPrect : P_rect.IsPathIn S.graph {v | v < S.graph.n} {e | e < S.graph.m})
    (hPrect_len : 2 ≤ P_rect.verts.length)
    (hPrect_E : ∀ e ∈ P_rect.edges, e ∈ rc.emb.eEmb '' rect.E_rect)
    (hP_nodes_12 : ∀ v, M_ref.IsNode v ↔ M₁.IsNode v ∨ M₂.IsNode v)
    (h1_V_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, M₂.IsNode v → M₁.IsNode v)
    (h2_V_node : ∀ v ∈ rc.emb.vEmb '' rect.V_rect, M₁.IsNode v → M₂.IsNode v)
    (surfRefs : ∀ k : Fin (rc.outerCells ++ liftRectCells rc rect).length,
      CellRefinement M_ref (rc.outerCells ++ liftRectCells rc rect)[k])
    (hsurf_L : ∀ (k : Fin (rc.outerCells ++ liftRectCells rc rect).length) (hk : k.1 < rc.outerCells.length),
      ∀ a ∈ rc.outerCells[k.1].ports, ∀ b ∈ rc.outerCells[k.1].ports, a ≠ b →
        ∃ h : ¬ M₁.SameFace x₁ ((refs₁ ⟨k.1, hk⟩).chord a b),
          (surfRefs k).chord a b = inF1 ((refs₁ ⟨k.1, hk⟩).chord a b) h)
    (hsurf_R : ∀ (k : Fin (rc.outerCells ++ liftRectCells rc rect).length) (_hk : ¬ k.1 < rc.outerCells.length)
      (hk' : k.1 - rc.outerCells.length < (liftRectCells rc rect).length),
      ∀ a ∈ (liftRectCells rc rect)[k.1 - rc.outerCells.length].ports,
      ∀ b ∈ (liftRectCells rc rect)[k.1 - rc.outerCells.length].ports, a ≠ b →
        ∃ h : ¬ M₂.SameFace x₂ ((refs₂ ⟨k.1 - rc.outerCells.length, hk'⟩).chord a b),
          (surfRefs k).chord a b = inF2 ((refs₂ ⟨k.1 - rc.outerCells.length, hk'⟩).chord a b) h)
    (tr : TwoPieceFillStep M₁ M₂ M_ref x₁ x₂ outer_ref f_open₁ f_open₂ inF1 inF2
      rc.outerCells (liftRectCells rc rect) refs₁ refs₂ P_out P_rect hPout.2.2.1 hPrect.2.2.1) :
    ∃ (Γ : List (Fin M_ref.F)) (col : Fin M_ref.F → Bool),
      M_ref.IsCycle Γ ∧
      (∀ c ∈ Γ, ¬ M_ref.SameFace outer_ref c ∧ ¬ M_ref.SameFace f_open₁ c ∧ ¬ M_ref.SameFace f_open₂ c) ∧
      (∀ c ∈ Γ, (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab c = some v) ∧
        (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab (M_ref.t0 c) = some v)) ∧
      (∀ v, (∃ c ∈ Γ, M_ref.lab c = some v) ↔ (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.IsNode v) ∧
      col f_open₁ = true ∧ col f_open₂ = false ∧
      (∀ a b : Fin M_ref.F, M_ref.SameFaceSide Γ a b → col a = col b) ∧
      (∃ nds₁ : List ℕ, nds₁.Sublist P_out.verts ∧ (∀ v, v ∈ nds₁ ↔ v ∈ P_out.verts ∧ M_ref.IsNode v) ∧
        nds₁.Sublist (Γ.map fun c => (M_ref.lab c).getD 0)) ∧
      (∀ (p q : ℕ) (hp : p < q) (hq : q < P_out.verts.length) (he : p < P_out.edges.length),
        M_ref.IsNode (P_out.verts[p]'(Nat.lt_trans hp hq)) → M_ref.IsNode (P_out.verts[q]'hq) →
        (∀ t (_ht : p < t) (htq : t < q), ¬ M_ref.IsNode (P_out.verts[t]'(Nat.lt_trans htq hq))) →
        ∀ (k : Fin (rc.outerCells ++ liftRectCells rc rect).length), P_out.edges[p]'he ∈ (rc.outerCells ++ liftRectCells rc rect)[k].edges →
          M_ref.OnCycle Γ ((surfRefs k).chord (P_out.verts[p]'(Nat.lt_trans hp hq)) (P_out.verts[q]'hq))) ∧
      (∀ (p q : ℕ) (hp : p < q) (hq : q < P_rect.verts.length) (he : p < P_rect.edges.length),
        M_ref.IsNode (P_rect.verts[p]'(Nat.lt_trans hp hq)) → M_ref.IsNode (P_rect.verts[q]'hq) →
        (∀ t (_ht : p < t) (htq : t < q), ¬ M_ref.IsNode (P_rect.verts[t]'(Nat.lt_trans htq hq))) →
        ∀ (k : Fin (rc.outerCells ++ liftRectCells rc rect).length), P_rect.edges[p]'he ∈ (rc.outerCells ++ liftRectCells rc rect)[k].edges →
          M_ref.OnCycle Γ ((surfRefs k).chord (P_rect.verts[p]'(Nat.lt_trans hp hq)) (P_rect.verts[q]'hq))) := by
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨_, _, _, _, hIO_edisj, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  let cs_r := liftRectCells rc rect
  obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, hcsr_edges, hcsr_cov, _, _, _⟩ := rectMapLift_props rc rect
  have hPout_niff : ∀ v ∈ P_out.verts, M_ref.IsNode v ↔ M₁.IsNode v := fun v hv =>
    ⟨fun hn => ((hP_nodes_12 v).mp hn).elim id (h1_V_node v (hPout.2.2.2.1 v hv)), fun h => (hP_nodes_12 v).mpr (Or.inl h)⟩
  have hPrect_niff : ∀ v ∈ P_rect.verts, M_ref.IsNode v ↔ M₂.IsNode v := fun v hv => by
    rw [hP_nodes_12 v]; refine ⟨fun hn => hn.elim (fun h1n => ?_) id, Or.inr⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hv
    have hEL := hPrect.2.2.1
    have hex : ∃ j : Fin P_rect.edges.length, P_rect.verts[q]'hq = (S.graph.edge ⟨P_rect.edges[j], (hPrect.2.2.2.2 j).1⟩).1 ∨
        P_rect.verts[q]'hq = (S.graph.edge ⟨P_rect.edges[j], (hPrect.2.2.2.2 j).1⟩).2 := by
      by_cases hql : q < P_rect.edges.length
      · have hJ := (hPrect.2.2.2.2 ⟨q, hql⟩).2.2
        rw [List.getD_eq_getElem _ _ hq] at hJ
        exact ⟨⟨q, hql⟩, hJ.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.2.symm)⟩
      · have hq1 : q - 1 < P_rect.edges.length := by omega
        have hJ := (hPrect.2.2.2.2 ⟨q - 1, hq1⟩).2.2
        have heq : q - 1 + 1 = q := by omega
        rw [heq, List.getD_eq_getElem _ _ hq] at hJ
        exact ⟨⟨q - 1, hq1⟩, hJ.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.1.symm)⟩
    obtain ⟨j, hj⟩ := hex
    obtain ⟨i, hi, _⟩ := hcsr_cov _ (hPrect_E _ (List.getElem_mem j.2))
    obtain ⟨hlt, _, hv1, hv2⟩ := hcsr_edges _ (List.getElem_mem i.2) _ hi
    have hge : S.graph.edge ⟨P_rect.edges[j], hlt⟩ = S.graph.edge ⟨P_rect.edges[j], (hPrect.2.2.2.2 j).1⟩ := rfl
    have hvc : P_rect.verts[q]'hq ∈ cs_r[i].verts := by rcases hj with h | h <;> rw [h, ← hge]; exact hv1; exact hv2
    exact h2_V_node _ ((hcsr_props _ (List.getElem_mem i.2)).2.2.2.1 _ hvc) h1n
  have hE_disj : Disjoint (T.outerSubgraph arcChoice rc.Γ_g).edges (rc.emb.eEmb '' rect.E_rect) := by
    rw [Set.disjoint_left]; rintro e heO ⟨e0, he0, rfl⟩
    exact Set.disjoint_left.mp hIO_edisj ((rc.emb.he_img _).mpr ⟨e0, (st.hE_sub (rect.hE_sub_st he0)).1, rfl⟩) heO
  refine ⟨tr.Γ, tr.colP, tr.hΓ_cyc, tr.hΓ_off,
    fun c hc => ⟨let ⟨v, hv, hl⟩ := (tr.hΓ_ends c hc).1; ⟨v, hv.imp (fun h => ((tr.hnds₁_iff _).mp h).1) (fun h => ((tr.hnds₂_iff _).mp h).1), hl⟩,
                 let ⟨v, hv, hl⟩ := (tr.hΓ_ends c hc).2; ⟨v, hv.imp (fun h => ((tr.hnds₁_iff _).mp h).1) (fun h => ((tr.hnds₂_iff _).mp h).1), hl⟩⟩,
    fun v => (tr.hΓ_labs v).trans (by
      rw [tr.hnds₁_iff v, tr.hnds₂_iff v]
      exact ⟨fun h => h.elim (fun ⟨hp, hn⟩ => ⟨Or.inl hp, (hPout_niff v hp).mpr hn⟩) (fun ⟨hp, hn⟩ => ⟨Or.inr hp, (hPrect_niff v hp).mpr hn⟩),
             fun ⟨hp, hn⟩ => hp.imp (fun h => ⟨h, (hPout_niff v h).mp hn⟩) (fun h => ⟨h, (hPrect_niff v h).mp hn⟩)⟩),
    tr.hcol_op1, tr.hcol_op2, tr.hcolP_sfs,
    ⟨tr.nds₁, tr.hnds₁_sub, fun v => (tr.hnds₁_iff v).trans (and_congr_right fun hv => (hPout_niff v hv).symm), tr.hnds₁_sub_Γ⟩,
    fun p q hp hq he hnp hnq hno k hpe => by
      have hk1 : k.1 < rc.outerCells.length := by
        by_contra hge
        have hk2 : k.1 - rc.outerCells.length < cs_r.length := by have := k.2; simp only [cs_r, List.length_append] at this ⊢; omega
        have hget : (rc.outerCells ++ cs_r)[k] = cs_r[k.1 - rc.outerCells.length]'hk2 := by
          simp only [Fin.getElem_fin]; exact List.getElem_append_right (Nat.not_lt.mp hge)
        exact Set.disjoint_left.mp hE_disj (hPout.2.2.2.2 ⟨p, he⟩).2.1 (hcsr_edges _ (List.getElem_mem hk2) _ (hget ▸ hpe)).2.1
      have hget : (rc.outerCells ++ cs_r)[k] = rc.outerCells[k.1]'hk1 := by simp only [Fin.getElem_fin]; exact List.getElem_append_left hk1
      have hne : P_out.verts[p]'(Nat.lt_trans hp hq) ≠ P_out.verts[q]'hq := fun h => by have := (List.Nodup.getElem_inj_iff hPout.2.1).mp h; omega
      obtain ⟨ha, hb, idx, hch⟩ := tr.hseg₁ p q hp hq he ((hPout_niff _ (List.getElem_mem _)).mp hnp) ((hPout_niff _ (List.getElem_mem _)).mp hnq)
        (fun t ht1 ht2 hn => hno t ht1 ht2 ((hPout_niff _ (List.getElem_mem _)).mpr hn)) ⟨k.1, hk1⟩ (hget ▸ hpe)
      obtain ⟨hw, hch_eq⟩ := hsurf_L k hk1 _ ha _ hb hne
      have hinF1_eq : ∀ {a b : Fin M₁.F} (ha' : ¬ M₁.SameFace x₁ a) (hb' : ¬ M₁.SameFace x₁ b), a = b → inF1 a ha' = inF1 b hb' := by
        rintro a _ ha' hb' rfl; rfl
      rw [hch_eq, hinF1_eq hw (tr.hΦ₁_off _ (List.getElem_mem idx.2)) hch.symm]; exact tr.hΓ_on1 idx,
    fun p q hp hq he hnp hnq hno k hpe => by
      have hk2 : ¬ k.1 < rc.outerCells.length := fun hlt => by
        have hget : (rc.outerCells ++ cs_r)[k] = rc.outerCells[k.1]'hlt := by simp only [Fin.getElem_fin]; exact List.getElem_append_left hlt
        exact Set.disjoint_left.mp hE_disj (rc.houterCells_edges _ (List.getElem_mem hlt) _ (hget ▸ hpe)).2.1 (hPrect_E _ (List.getElem_mem he))
      have hk2' : k.1 - rc.outerCells.length < cs_r.length := by have := k.2; simp only [cs_r, List.length_append] at this ⊢; omega
      have hget : (rc.outerCells ++ cs_r)[k] = cs_r[k.1 - rc.outerCells.length]'hk2' := by
        simp only [Fin.getElem_fin]; exact List.getElem_append_right (Nat.not_lt.mp hk2)
      have hne : P_rect.verts[p]'(Nat.lt_trans hp hq) ≠ P_rect.verts[q]'hq := fun h => by have := (List.Nodup.getElem_inj_iff hPrect.2.1).mp h; omega
      obtain ⟨ha, hb, idx, hch⟩ := tr.hseg₂ p q hp hq he ((hPrect_niff _ (List.getElem_mem _)).mp hnp) ((hPrect_niff _ (List.getElem_mem _)).mp hnq)
        (fun t ht1 ht2 hn => hno t ht1 ht2 ((hPrect_niff _ (List.getElem_mem _)).mpr hn)) ⟨k.1 - rc.outerCells.length, hk2'⟩ (hget ▸ hpe)
      obtain ⟨hw, hch_eq⟩ := hsurf_R k hk2 hk2' _ ha _ hb hne
      have hinF2_eq : ∀ {a b : Fin M₂.F} (ha' : ¬ M₂.SameFace x₂ a) (hb' : ¬ M₂.SameFace x₂ b), a = b → inF2 a ha' = inF2 b hb' := by
        rintro a _ ha' hb' rfl; rfl
      rw [hch_eq, hinF2_eq hw (tr.hΦ₂_off _ (List.getElem_mem idx.2)) hch.symm]; exact tr.hΓ_on2 idx⟩

/-- Pure opaque wrapper calling `traceMixed_abstract_aux` with opaque `M_ref, cs₁, cs₂, surfRefs`
so `liftRectCells` and `pasteSimpleFace` are never unfolded during elaboration. -/
private theorem planarBand_mixed_step1
    {G : Graph} {M₁ M₂ M_ref : NodeMap}
    {x₁ outer₁ : Fin M₁.F} {x₂ : Fin M₂.F}
    {outer_ref f_open₁ f_open₂ : Fin M_ref.F}
    {inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F}
    {inR2 : ∀ z : Fin M₂.F, ¬ M₂.SameFace x₂ z → Fin M_ref.F}
    {E_O E_R Ω_set : Set ℕ} {inX inY : List ℕ} {cs₁ cs₂ : List Cell}
    (maps : MixedSideMaps M₁ M₂ M_ref x₁ outer₁ x₂ outer_ref f_open₁ f_open₂ inF1 inR2 Ω_set inX inY)
    (hOE_disj : ∀ e, e ∈ E_O → e ∉ E_R)
    (hcs1_E : ∀ c ∈ cs₁, ∀ e ∈ c.edges, e ∈ E_O)
    (hcs2_E : ∀ c ∈ cs₂, ∀ e ∈ c.edges, e ∈ E_R)
    (refs₁ : ∀ i : Fin cs₁.length, CellRefinement M₁ cs₁[i])
    (h1_ch_off : ∀ i : Fin cs₁.length, ∀ a ∈ cs₁[i].ports, ∀ b ∈ cs₁[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)) ∧
      ¬ M₁.SameFace outer₁ ((refs₁ i).chord a b))
    (refs₂ : ∀ i : Fin cs₂.length, CellRefinement M₂ cs₂[i])
    (h2_ch_off : ∀ i : Fin cs₂.length, ∀ a ∈ cs₂[i].ports, ∀ b ∈ cs₂[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b)))
    (surfRefs : ∀ k : Fin (cs₁ ++ cs₂).length, CellRefinement M_ref (cs₁ ++ cs₂)[k])
    (hsurf_L : ∀ (k : Fin (cs₁ ++ cs₂).length) (hk1 : k.1 < cs₁.length)
      (a : ℕ) (_ha : a ∈ (cs₁[k.1]'hk1).ports) (b : ℕ) (_hb : b ∈ (cs₁[k.1]'hk1).ports) (_hab : a ≠ b),
      ∃ h_off : ¬ M₁.SameFace x₁ ((refs₁ ⟨k.1, hk1⟩).chord a b),
        (surfRefs k).chord a b = inF1 ((refs₁ ⟨k.1, hk1⟩).chord a b) h_off)
    (hsurf_R : ∀ (k : Fin (cs₁ ++ cs₂).length) (_hk2 : ¬ k.1 < cs₁.length)
      (hk2' : k.1 - cs₁.length < cs₂.length)
      (a : ℕ) (_ha : a ∈ (cs₂[k.1 - cs₁.length]'hk2').ports)
      (b : ℕ) (_hb : b ∈ (cs₂[k.1 - cs₁.length]'hk2').ports) (_hab : a ≠ b),
      ∃ h_off : ¬ M₂.SameFace x₂ ((refs₂ ⟨k.1 - cs₁.length, hk2'⟩).chord a b),
        (surfRefs k).chord a b = inR2 ((refs₂ ⟨k.1 - cs₁.length, hk2'⟩).chord a b) h_off)
    (hc_edg : ∀ c ∈ cs₁ ++ cs₂, ∀ e ∈ c.edges,
      ∃ h : e < G.m, (e ∈ E_O ∨ e ∈ E_R) ∧ (G.edge ⟨e, h⟩).1 ∈ c.verts ∧ (G.edge ⟨e, h⟩).2 ∈ c.verts)
    (hc_cov : ∀ e, (e ∈ E_O ∨ e ∈ E_R) →
      ∃ i : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i].edges ∧
        ∀ i' : Fin (cs₁ ++ cs₂).length, e ∈ (cs₁ ++ cs₂)[i'].edges → i' = i)
    (hc_np : ∀ c ∈ cs₁ ++ cs₂, ∀ v ∈ c.verts, M_ref.IsNode v → v ∈ c.ports)
    (hc_sh : ∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
      ∀ v ∈ (cs₁ ++ cs₂)[i].verts, v ∈ (cs₁ ++ cs₂)[j].verts → M_ref.IsNode v)
    (hr_cd : ∀ i j : Fin (cs₁ ++ cs₂).length, i ≠ j →
      ∀ a ∈ (cs₁ ++ cs₂)[i].ports, ∀ b ∈ (cs₁ ++ cs₂)[i].ports, a ≠ b →
      ∀ a' ∈ (cs₁ ++ cs₂)[j].ports, ∀ b' ∈ (cs₁ ++ cs₂)[j].ports, a' ≠ b' →
        ¬ M_ref.SameEdge ((surfRefs i).chord a b) ((surfRefs j).chord a' b'))
    {P_out P_rect : Path} {uX uY : ℕ}
    (huX_inX : uX ∈ inX) (huY_inY : uY ∈ inY) (huX_node : M_ref.IsNode uX) (huY_node : M_ref.IsNode uY)
    (hPout : P_out.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hPout_len : 2 ≤ P_out.verts.length)
    (hPout_E : ∀ e ∈ P_out.edges, e ∈ E_O ∨ e ∈ E_R)
    (hPout_f : P_out.first = uX) (hPout_l : P_out.last = uY)
    (t_O : Fin P_out.edges.length) (htO_E : P_out.edges[t_O] ∈ E_O)
    (hPout_pre : ∀ t : Fin P_out.verts.length, t.1 ≤ t_O.1 → P_out.verts[t] ∈ Ω_set → P_out.verts[t] ∈ inX)
    (hPout_post : ∀ t : Fin P_out.verts.length, t_O.1 < t.1 → P_out.verts[t] ∈ Ω_set → P_out.verts[t] ∈ inY)
    (hPrect : P_rect.IsPathIn G {v | v < G.n} {e | e < G.m})
    (hPrect_len : 2 ≤ P_rect.verts.length)
    (hPrect_E : ∀ e ∈ P_rect.edges, e ∈ E_R)
    (hPrect_f : P_rect.first = uX) (hPrect_l : P_rect.last = uY)
    (hinter : ∀ v, v ∈ P_out.verts → v ∈ P_rect.verts → v = uX ∨ v = uY) :
    Nonempty (MixedTraceOut M₁ M₂ M_ref x₁ x₂ outer_ref f_open₁ f_open₂ inF1 inR2
      inX inY (cs₁ ++ cs₂) surfRefs P_out P_rect) :=
  traceMixed_abstract_aux maps
    { hOE_disj := hOE_disj, hcs1_E := hcs1_E, hcs2_E := hcs2_E
      refs₁ := refs₁, h1_ch_off := h1_ch_off, refs₂ := refs₂, h2_ch_off := h2_ch_off
      hsurf_L := hsurf_L, hsurf_R := hsurf_R
      hcells_edges := hc_edg, hcells_cov := hc_cov, hcells_node_port := hc_np,
      hcells_shared := hc_sh, hchords_disj := hr_cd }
    huX_inX huY_inY huX_node huY_node
    hPout hPout_len hPout_E hPout_f hPout_l t_O htO_E hPout_pre hPout_post
    hPrect hPrect_len hPrect_E hPrect_f hPrect_l hinter

/-- Pure map-level builder for `MixedSideMaps` on a double-pasted planar band. -/
private theorem planarBand_mixedSideMaps_ex
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    {x₁ outer₁ : Fin M₁.F} {b₁ b₂ f_op1 f_op2 : Fin B.F} {x₂ : Fin M₂.F}
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).IsValid)
    (hout1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ outer₁ h1_o_ne_x))
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op2 hb1_op2))
    (Ω_set : Set ℕ) (inX inY : List ℕ)
    (h12_Ω : ∀ v, M₁.IsNode v → M₂.IsNode v → v ∈ Ω_set)
    (hXY_disj : ∀ v, v ∈ inX → v ∉ inY) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F := fun z hz =>
      inL2 (inL1 z hz) (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 z hz b₂ hb12 h.symm)
    Nonempty (MixedSideMaps M₁ M₂ M_ref x₁ outer₁ x₂
      (inL2 (inL1 outer₁ h1_o_ne_x) hout1_ne_b2)
      (inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2)
      (inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2)
      inF1 inR2 Ω_set inX inY) := by
  intro P₁ inL1 inR1 b₂' M_ref inL2 inR2 inF1
  obtain ⟨hP1_SFL, _, hP1_SFLR⟩ := pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁
  obtain ⟨hP2_SFL, _, hP2_SFLR⟩ := pasteFace_sameFace_characterization hP1_val.1 h2.1 hL₂ hS₂
  have hinL2_eq : ∀ {u v : Fin P₁.F} (hu : ¬ P₁.SameFace b₂' u) (hv : ¬ P₁.SameFace b₂' v),
      u = v → inL2 u hu = inL2 v hv := by rintro u _ hu hv rfl; rfl
  have hlab_F1 : ∀ (z : Fin M₁.F) (hz : ¬ M₁.SameFace x₁ z), M_ref.lab (inF1 z hz) = M₁.lab z := fun z hz => by
    have hL1 : P₁.lab (inL1 z hz) = M₁.lab z := by
      dsimp only [inL1, P₁, NodeMap.pasteSimpleFace]; rw [Map.pasteInL_eq]; simp
    have hL2 : M_ref.lab (inF1 z hz) = P₁.lab (inL1 z hz) := by
      dsimp only [inF1, inL2, M_ref, NodeMap.pasteSimpleFace]; rw [Map.pasteInL_eq]; simp
    exact hL2.trans hL1
  have hlab_R2 : ∀ (z : Fin M₂.F) (hz : ¬ M₂.SameFace x₂ z), M_ref.lab (inR2 z hz) = M₂.lab z := fun z hz => by
    dsimp only [inR2, M_ref, NodeMap.pasteSimpleFace]; rw [Map.pasteInR_eq]; simp
  exact ⟨{
    h2_val := h2, hM_val := hP2_val
    hin_disj := fun c₁ h1o c₂ h2o heq => by
      have hsf : M_ref.SameFace (inF1 c₁ h1o) (inR2 c₂ h2o) := heq ▸ M_ref.toMap.sameFace_refl (inF1 c₁ h1o)
      exact hP2_SFLR _ _ c₂ h2o hsf
    hlab_F1 := hlab_F1
    hlab_F1_t0 := fun z hz => by
      have hzt0 : ¬ M₁.SameFace x₁ (M₁.t0 z) := fun h => hz (h.trans (M₁.toMap.sameFace_t0 z).symm)
      have ht1 : P₁.t0 (inL1 z hz) = inL1 (M₁.t0 z) hzt0 := Map.pasteFace_t0_L h1.1 hB.1 hL₁ hSb₁ z hz
      have ht2 : M_ref.t0 (inF1 z hz) = inF1 (M₁.t0 z) hzt0 := by
        dsimp only [inF1]; rw [Map.pasteFace_t0_L hP1_val.1 h2.1 hL₂ hS₂]; exact hinL2_eq _ _ ht1
      rw [ht2, hlab_F1]
    hlab_R2 := hlab_R2
    hlab_R2_t0 := fun z hz => by rw [Map.pasteFace_t0_R hP1_val.1 h2.1 hL₂ hS₂ z hz, hlab_R2]
    ht0_R2 := fun z hz => Map.pasteFace_t0_R hP1_val.1 h2.1 hL₂ hS₂ z hz
    hoff_F1 := fun c₁ h1o hno =>
      ⟨fun h => hno ((hP1_SFL outer₁ h1_o_ne_x c₁ h1o).mp ((hP2_SFL _ hout1_ne_b2 _ _).mp h)),
       fun h => hP1_SFLR c₁ h1o f_op1 hb1_op1 ((hP2_SFL _ hop1_ne_b2 _ _).mp h).symm,
       fun h => hP1_SFLR c₁ h1o f_op2 hb1_op2 ((hP2_SFL _ hop2_ne_b2 _ _).mp h).symm⟩
    hoff_R2 := fun c₂ h2o =>
      ⟨fun h => hP2_SFLR _ hout1_ne_b2 c₂ h2o h,
       fun h => hP2_SFLR _ hop1_ne_b2 c₂ h2o h,
       fun h => hP2_SFLR _ hop2_ne_b2 c₂ h2o h⟩
    h12_Ω := h12_Ω, hXY_disj := hXY_disj }⟩

/-- Pure map-level coloring finisher calling `planarBand_multiPieceColor` on `MixedTraceOut`. -/
private theorem planarBand_mixed_color_finish
    {M₁ B M₂ : NodeMap} (h1 : M₁.IsValid) (hB : B.IsValid) (h2 : M₂.IsValid)
    (h1_chi : M₁.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    {x₁ outer₁ : Fin M₁.F} {b₁ b₂ f_op1 f_op2 : Fin B.F} {x₂ : Fin M₂.F}
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hSb₂ : B.IsSimpleFace b₂) (hS₂ : M₂.IsSimpleFace x₂)
    (h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hop12 : ¬ B.SameFace f_op1 f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsValid)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hSb₂' : (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12))
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂).IsValid)
    (hout1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ outer₁ h1_o_ne_x))
    (hop1_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op1 hb1_op1))
    (hop2_ne_b2 : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).SameFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12)
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op2 hb1_op2))
    {c0 c1 c2 c3 : ℕ} {inX inG1 inY inG2 inR inL : List ℕ}
    (hskel_nd : ([c0, c1, c2, c3] ++ inX ++ inG1 ++ inY ++ inG2 ++ inR ++ inL).Nodup)
    (hl1 : M₁.faceLabs x₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some)
    (hlb1 : B.faceLabs b₁ = ([c0] ++ inX ++ [c1] ++ inG1 ++ [c2] ++ inY ++ [c3] ++ inG2).map some)
    (hlb2 : B.faceLabs b₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some)
    (hl2 : M₂.faceLabs x₂ = ([c0] ++ inX ++ [c1] ++ inR ++ [c2] ++ inY ++ [c3] ++ inL).map some)
    (hlop1 : B.faceLabs f_op1 = ([c1] ++ inR ++ [c2] ++ inG1.reverse).map some)
    (hlop2 : B.faceLabs f_op2 = ([c3] ++ inL ++ [c0] ++ inG2.reverse).map some)
    (hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂)
    (hB_cover : ∀ z : Fin B.F, B.SameFace b₁ z ∨ B.SameFace b₂ z ∨ B.SameFace f_op1 z ∨ B.SameFace f_op2 z)
    {surfCells : List Cell}
    {surfRefs : ∀ k : Fin surfCells.length,
      CellRefinement ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂) surfCells[k]}
    {P_out P_rect : Path}
    (out : MixedTraceOut M₁ M₂
      ((M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).pasteSimpleFace M₂
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂)
      x₁ x₂
      (Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂
        (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ outer₁ h1_o_ne_x) hout1_ne_b2)
      (Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op1 hb1_op1) hop1_ne_b2)
      (Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ f_op2 hb1_op2) hop2_ne_b2)
      (fun z hz => Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂
        (Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ z hz)
        (fun h => (pasteFace_sameFace_characterization h1.1 hB.1 hL₁ hSb₁).2.2 z hz b₂ hb12 h.symm))
      (Map.pasteInR (M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁).toMap M₂.toMap
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2.1 hL₂ hS₂)
      inX inY surfCells surfRefs P_out P_rect) :
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1.1 hB.1 hL₁ hSb₁
    let b₂' := inR1 b₂ hb12
    let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2.1 hL₂ hS₂
    let outer_ref := inL2 (inL1 outer₁ h1_o_ne_x) hout1_ne_b2
    let f_open₁ := inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2
    let f_open₂ := inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2
    ∃ (Γ : List (Fin M_ref.F)) (col : Fin M_ref.F → Bool),
      M_ref.IsCycle Γ ∧
      (∀ c ∈ Γ, ¬ M_ref.SameFace outer_ref c ∧ ¬ M_ref.SameFace f_open₁ c ∧ ¬ M_ref.SameFace f_open₂ c) ∧
      (∀ c ∈ Γ, (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab c = some v) ∧
        (∃ v, (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.lab (M_ref.t0 c) = some v)) ∧
      (∀ v, (∃ c ∈ Γ, M_ref.lab c = some v) ↔ (v ∈ P_out.verts ∨ v ∈ P_rect.verts) ∧ M_ref.IsNode v) ∧
      col f_open₁ = true ∧ col f_open₂ = false ∧
      (∀ a b : Fin M_ref.F, M_ref.SameFaceSide Γ a b → col a = col b) ∧
      (∃ nds₁ : List ℕ, nds₁.Sublist P_out.verts ∧ (∀ v, v ∈ nds₁ ↔ v ∈ P_out.verts ∧ M_ref.IsNode v) ∧
        nds₁.Sublist (Γ.map fun c => (M_ref.lab c).getD 0)) ∧
      (∀ (p q : ℕ) (hp : p < q) (hq : q < P_out.verts.length) (he : p < P_out.edges.length),
        M_ref.IsNode (P_out.verts[p]'(Nat.lt_trans hp hq)) → M_ref.IsNode (P_out.verts[q]'hq) →
        (∀ t (_ht : p < t) (htq : t < q), ¬ M_ref.IsNode (P_out.verts[t]'(Nat.lt_trans htq hq))) →
        ∀ (k : Fin surfCells.length), P_out.edges[p]'he ∈ surfCells[k].edges →
          M_ref.OnCycle Γ ((surfRefs k).chord (P_out.verts[p]'(Nat.lt_trans hp hq)) (P_out.verts[q]'hq))) ∧
      (∀ (p q : ℕ) (hp : p < q) (hq : q < P_rect.verts.length) (he : p < P_rect.edges.length),
        M_ref.IsNode (P_rect.verts[p]'(Nat.lt_trans hp hq)) → M_ref.IsNode (P_rect.verts[q]'hq) →
        (∀ t (_ht : p < t) (htq : t < q), ¬ M_ref.IsNode (P_rect.verts[t]'(Nat.lt_trans htq hq))) →
        ∀ (k : Fin surfCells.length), P_rect.edges[p]'he ∈ surfCells[k].edges →
          M_ref.OnCycle Γ ((surfRefs k).chord (P_rect.verts[p]'(Nat.lt_trans hp hq)) (P_rect.verts[q]'hq))) := by
  obtain ⟨col, hcol1, hcol2, hcol_sfs⟩ := planarBand_multiPieceColor h1 hB h2 h1_chi h2_chi
    hS₁ hSb₁ hSb₂ hS₂ hb12 hb1_op1 hb1_op2 hop12 hL₁ hP1_val hL₂ hSb₂' hP2_val
    hskel_nd hl1 hlb1 hlb2 hl2 hlop1 hlop2 hB_disj12 hB_cover hop1_ne_b2 hop2_ne_b2
    out.hΓ_cyc out.side out.hT_ex out.hF_ex out.hsplit_L out.hsplit_R
    (fun c hc => let ⟨v, _, hl⟩ := (out.hΓ_ends c hc).1; ⟨v, hl⟩) out.hsw_mem out.hsw_X_odd
  exact ⟨out.Γ, col, out.hΓ_cyc, out.hΓ_off, out.hΓ_ends, out.hΓ_labs,
    hcol1, hcol2, hcol_sfs, out.hndsA, out.hsegA, out.hsegB⟩

/-- Builds the `RefinedPlanarBand` core used with `traceMixedBandCycle`. -/
private noncomputable def mkPlanarBandRB_aux {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ)
    (M₁ B M₂ : NodeMap)
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    (h1_chi : M₁.eulerChar = 2) (hB_chi : B.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    (h1_ori : M₁.IsOrientable) (hB_ori : B.IsOrientable) (h2_ori : M₂.IsOrientable)
    (x₁ outer₁ : Fin M₁.F) (b₁ b₂ f_op1 f_op2 : Fin B.F) (x₂ : Fin M₂.F)
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hSb₂ : B.IsSimpleFace b₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hSop1 : B.IsSimpleFace f_op1) (hSop2 : B.IsSimpleFace f_op2)
    (h1_o_app : M₁.AppearsAround outer₁ S.sites) (h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hb2_op1 : ¬ B.SameFace b₂ f_op1) (hb2_op2 : ¬ B.SameFace b₂ f_op2) (hop12 : ¬ B.SameFace f_op1 f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hP1_chi : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).eulerChar = M₁.eulerChar + B.eulerChar - 2)
    (hP1_ori : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsOrientable ↔ M₁.IsOrientable ∧ B.IsOrientable)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hSb₂' : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12))
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsValid)
    (hP2_chi : ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).eulerChar =
      (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).eulerChar + M₂.eulerChar - 2)
    (hP2_ori : ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsOrientable ↔
      (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsOrientable ∧ M₂.IsOrientable)
    (hP1_fR : ∀ f (hf : ¬ B.SameFace b₁ f),
      (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLabs (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f hf) = B.faceLabs f ∧
      (B.IsSimpleFace f → (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsSimpleFace (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f hf)))
    (hP2_fL : ∀ f (hf : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) f),
      ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).faceLabs
        (Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).toMap M₂.toMap
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂ f hf) =
        (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLabs f ∧
      ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsSimpleFace f →
        ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsSimpleFace
          (Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).toMap M₂.toMap
            (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂ f hf)))
    (hskel_nd : ([rc.emb.vEmb rect.x1, rc.emb.vEmb rect.xR, rc.emb.vEmb rect.yR, rc.emb.vEmb rect.y1] ++
      rect.inX.map rc.emb.vEmb ++ inG1 ++ rect.inY.map rc.emb.vEmb ++ inG2 ++
      rect.inR.map rc.emb.vEmb ++ rect.inL.map rc.emb.vEmb).Nodup)
    (h1_labs : M₁.faceLabs x₁ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2).map some)
    (hlb1 : B.faceLabs b₁ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2).map some)
    (hlb2 : B.faceLabs b₂ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some)
    (h2_labs : M₂.faceLabs x₂ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some)
    (hlop1 : B.faceLabs f_op1 = ([rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ inG1.reverse).map some)
    (hlop2 : B.faceLabs f_op2 = ([rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ inG2.reverse).map some)
    (hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂)
    (hB_cover : ∀ z : Fin B.F, B.SameFace b₁ z ∨ B.SameFace b₂ z ∨ B.SameFace f_op1 z ∨ B.SameFace f_op2 z)
    (h1_node : ∀ v, M₁.IsNode v ↔ rc.M_out.IsNode v)
    (h2_node : ∀ v, M₂.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v)
    (hP_nodes_12 : ∀ v, ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsNode v ↔
      M₁.IsNode v ∨ M₂.IsNode v)
    (h1_V_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, M₂.IsNode v → M₁.IsNode v)
    (h2_V_node : ∀ v ∈ rc.emb.vEmb '' rect.V_rect, M₁.IsNode v → M₂.IsNode v)
    (refs₁ : ∀ i : Fin rc.outerCells.length, CellRefinement M₁ rc.outerCells[i])
    (h1_fd : ∀ i j : Fin rc.outerCells.length, i ≠ j →
      ¬ M₁.SameFace (refs₁ i).faceA (refs₁ j).faceA ∧ ¬ M₁.SameFace (refs₁ i).faceA (refs₁ j).faceB ∧
      ¬ M₁.SameFace (refs₁ i).faceB (refs₁ j).faceA ∧ ¬ M₁.SameFace (refs₁ i).faceB (refs₁ j).faceB)
    (h1_ne_x : ∀ i : Fin rc.outerCells.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ne_o : ∀ i : Fin rc.outerCells.length, ¬ M₁.SameFace (refs₁ i).faceA outer₁ ∧ ¬ M₁.SameFace (refs₁ i).faceB outer₁)
    (h1_cd : ∀ i j : Fin rc.outerCells.length, i ≠ j → ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ∀ a' ∈ rc.outerCells[j].ports, ∀ b' ∈ rc.outerCells[j].ports, a' ≠ b' → ¬ M₁.SameEdge ((refs₁ i).chord a b) ((refs₁ j).chord a' b'))
    (h1_ch_off : ∀ i : Fin rc.outerCells.length, ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)) ∧
      ¬ M₁.SameFace outer₁ ((refs₁ i).chord a b))
    (refs₂ : ∀ i : Fin (liftRectCells rc rect).length, CellRefinement M₂ (liftRectCells rc rect)[i])
    (h2_fd : ∀ i j : Fin (liftRectCells rc rect).length, i ≠ j →
      ¬ M₂.SameFace (refs₂ i).faceA (refs₂ j).faceA ∧ ¬ M₂.SameFace (refs₂ i).faceA (refs₂ j).faceB ∧
      ¬ M₂.SameFace (refs₂ i).faceB (refs₂ j).faceA ∧ ¬ M₂.SameFace (refs₂ i).faceB (refs₂ j).faceB)
    (h2_ne_x : ∀ i : Fin (liftRectCells rc rect).length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_cd : ∀ i j : Fin (liftRectCells rc rect).length, i ≠ j →
      ∀ a ∈ (liftRectCells rc rect)[i].ports, ∀ b ∈ (liftRectCells rc rect)[i].ports, a ≠ b →
      ∀ a' ∈ (liftRectCells rc rect)[j].ports, ∀ b' ∈ (liftRectCells rc rect)[j].ports, a' ≠ b' →
        ¬ M₂.SameEdge ((refs₂ i).chord a b) ((refs₂ j).chord a' b'))
    (h2_ch_off : ∀ i : Fin (liftRectCells rc rect).length,
      ∀ a ∈ (liftRectCells rc rect)[i].ports, ∀ b ∈ (liftRectCells rc rect)[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b))) :
    RefinedPlanarBand T hR arcChoice hN g rc hm rect inG1 inG2 :=
  let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let b₂' := inR1 b₂ hb12
  let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  let hP1_SFR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.1
  let hP1_SFLR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2
  let hP2_SFL := (pasteFace_sameFace_characterization hP1_val.1 h2_val.1 hL₂ hS₂).1
  let hout1_ne_b2 : ¬ P₁.SameFace b₂' (inL1 outer₁ h1_o_ne_x) := fun h => hP1_SFLR outer₁ h1_o_ne_x b₂ hb12 h.symm
  let hop1_ne_b2 : ¬ P₁.SameFace b₂' (inR1 f_op1 hb1_op1) := fun h => hb2_op1 ((hP1_SFR b₂ hb12 f_op1 hb1_op1).mp h)
  let hop2_ne_b2 : ¬ P₁.SameFace b₂' (inR1 f_op2 hb1_op2) := fun h => hb2_op2 ((hP1_SFR b₂ hb12 f_op2 hb1_op2).mp h)
  let hnodes_M : ∀ v, M_ref.IsNode v ↔ rc.M_out.IsNode v ∨ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v :=
    fun v => (hP_nodes_12 v).trans (or_congr (h1_node v) (h2_node v))
  let hcells := planarBand_cells_aux T hR hCyl arcChoice hN g rc hm rect M_ref hnodes_M
    (fun v hv hu => (h1_node v).mp (h1_V_node v hv ((h2_node v).mpr hu)))
    (fun v hv h1 => (h2_node v).mp (h2_V_node v hv ((h1_node v).mpr h1)))
  let surfRefs := planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x
    (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩) refs₂ h2_ne_x h2_ch_off
  let hrf := planarBand_refs_faces_aux h1_val hB_val h2_val hSb₁ hS₂ h1_o_ne_x hb12 hb1_op1 hb1_op2 hL₁ hP1_val hL₂
    hout1_ne_b2 hop1_ne_b2 hop2_ne_b2 refs₁ h1_fd h1_ne_x h1_ne_o
    (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
    refs₂ h2_fd h2_ne_x h2_ch_off
  let hr_cd := planarBand_refs_chords_aux h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x h1_cd
    (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
    refs₂ h2_ne_x h2_cd h2_ch_off
  let hP1_op1 := hP1_fR f_op1 hb1_op1
  let hP1_op2 := hP1_fR f_op2 hb1_op2
  let hP2_op1 := hP2_fL _ hop1_ne_b2
  let hP2_op2 := hP2_fL _ hop2_ne_b2
  { M_ref := M_ref
    outer_ref := inL2 (inL1 outer₁ h1_o_ne_x) hout1_ne_b2
    f_open₁ := inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2
    f_open₂ := inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2
    surfCells := rc.outerCells ++ liftRectCells rc rect
    surfRefs := surfRefs
    hvalid := hP2_val
    hchi := by rw [hP2_chi, hP1_chi, h1_chi, hB_chi, h2_chi]; omega
    hori := hP2_ori.mpr ⟨hP1_ori.mpr ⟨h1_ori, hB_ori⟩, h2_ori⟩
    houter := pasteSimpleFace_appearsAround_L_aux hP1_val h2_val hS₂ hL₂ hout1_ne_b2
      (pasteSimpleFace_appearsAround_L_aux h1_val hB_val hSb₁ hL₁ h1_o_ne_x h1_o_app)
    hsop1 := hP2_op1.2 (hP1_op1.2 hSop1)
    hsop2 := hP2_op2.2 (hP1_op2.2 hSop2)
    hne_o1 := fun h => hP1_SFLR _ h1_o_ne_x _ hb1_op1 ((hP2_SFL _ hout1_ne_b2 _ hop1_ne_b2).mp h)
    hne_o2 := fun h => hP1_SFLR _ h1_o_ne_x _ hb1_op2 ((hP2_SFL _ hout1_ne_b2 _ hop2_ne_b2).mp h)
    hne_12 := fun h => hop12 ((hP1_SFR _ hb1_op1 _ hb1_op2).mp ((hP2_SFL _ hop1_ne_b2 _ hop2_ne_b2).mp h))
    hdisj12 := doublePaste_openings_disj_aux h1_val hB_val h2_val hS₁ hSb₁ hS₂ hb12 hb1_op1 hb1_op2
      hL₁ hP1_val hL₂ hSb₂' hop1_ne_b2 hop2_ne_b2 hB_disj12
    hlop1 := hP2_op1.1.trans (hP1_op1.1.trans hlop1)
    hlop2 := hP2_op2.1.trans (hP1_op2.1.trans hlop2)
    hnodes := hnodes_M
    hcells_ord := hcells.1, hcells_nd := hcells.2.1, hcells_edges := hcells.2.2.1, hcells_cov := hcells.2.2.2.1
    hcells_verts := hcells.2.2.2.2.1, hcells_verts_sub := hcells.2.2.2.2.2.1,
    hcells_node_port := hcells.2.2.2.2.2.2.1, hcells_shared := hcells.2.2.2.2.2.2.2
    hrefs_faces_disj := hrf.1, hrefs_ne_spec := hrf.2, hchords_disj := hr_cd
    traceTwoPieceCycle := fun pX pY hPout hPout_len hPout_f hPout_l hPrect hPrect_len hPrect_E hPrect_f hPrect_l hinter => by
      obtain ⟨tr⟩ := planarBand_twoPiece_step1 T hR hCyl arcChoice hN g rc hm rect inG1 inG2
        M₁ B M₂ h1_val hB_val h2_val h1_chi h2_chi x₁ outer₁ b₁ b₂ f_op1 f_op2 x₂
        hS₁ hSb₁ hSb₂ hS₂ h1_o_ne_x hb12 hb1_op1 hb1_op2 hb2_op1 hb2_op2 hop12
        hL₁ hP1_val hL₂ hSb₂' hP2_val hout1_ne_b2 hop1_ne_b2 hop2_ne_b2
        hskel_nd h1_labs hlb1 hlb2 h2_labs hlop1 hlop2 hB_disj12 hB_cover
        h1_node h2_node refs₁ h1_cd h1_ch_off refs₂ h2_cd h2_ch_off
        pX pY hPout hPout_len hPout_f hPout_l hPrect hPrect_len hPrect_E hPrect_f hPrect_l hinter
      exact planarBand_twoPiece_step2 T hR hCyl arcChoice hN g rc hm rect hPout hPrect hPrect_len hPrect_E
        hP_nodes_12 h1_V_node h2_V_node surfRefs
        (fun k hk1 a ha b hb hab => ⟨(h1_ch_off ⟨k.1, hk1⟩ a ha b hb hab).1,
          planarBand_surfRefs_chord_L h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
            refs₁ h1_ne_x (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
            refs₂ h2_ne_x h2_ch_off k hk1 ha hb hab⟩)
        (fun k hk2 hk2' a ha b hb hab => ⟨(h2_ch_off ⟨k.1 - rc.outerCells.length, hk2'⟩ a ha b hb hab).1,
          planarBand_surfRefs_chord_R h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
            refs₁ h1_ne_x (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
            refs₂ h2_ne_x h2_ch_off k hk2 hk2' ha hb hab⟩)
        tr }

/-- Assembles `RefinedPlanarBandMixed` from opaque refined maps `M₁, B, M₂` and their cell
refinements `refs₁, refs₂`, keeping `ms_out.M'` / `ms_r.M'` opaque to prevent elaborator blowup. -/
private theorem mkRefinedPlanarBandMixed_aux {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (hCyl : R.IsCylindrical) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ)
    (M₁ B M₂ : NodeMap)
    (h1_val : M₁.IsValid) (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    (h1_chi : M₁.eulerChar = 2) (hB_chi : B.eulerChar = 2) (h2_chi : M₂.eulerChar = 2)
    (h1_ori : M₁.IsOrientable) (hB_ori : B.IsOrientable) (h2_ori : M₂.IsOrientable)
    (x₁ outer₁ : Fin M₁.F) (b₁ b₂ f_op1 f_op2 : Fin B.F) (x₂ : Fin M₂.F)
    (hS₁ : M₁.IsSimpleFace x₁) (hSb₁ : B.IsSimpleFace b₁) (hSb₂ : B.IsSimpleFace b₂) (hS₂ : M₂.IsSimpleFace x₂)
    (hSop1 : B.IsSimpleFace f_op1) (hSop2 : B.IsSimpleFace f_op2)
    (h1_o_app : M₁.AppearsAround outer₁ S.sites) (h1_o_ne_x : ¬ M₁.SameFace x₁ outer₁)
    (hb12 : ¬ B.SameFace b₁ b₂) (hb1_op1 : ¬ B.SameFace b₁ f_op1) (hb1_op2 : ¬ B.SameFace b₁ f_op2)
    (hb2_op1 : ¬ B.SameFace b₂ f_op1) (hb2_op2 : ¬ B.SameFace b₂ f_op2) (hop12 : ¬ B.SameFace f_op1 f_op2)
    (hL₁ : M₁.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hP1_chi : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).eulerChar = M₁.eulerChar + B.eulerChar - 2)
    (hP1_ori : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsOrientable ↔ M₁.IsOrientable ∧ B.IsOrientable)
    (hL₂ : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hSb₂' : (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsSimpleFace
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12))
    (hP2_val : ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsValid)
    (hP2_chi : ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).eulerChar =
      (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).eulerChar + M₂.eulerChar - 2)
    (hP2_ori : ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsOrientable ↔
      (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsOrientable ∧ M₂.IsOrientable)
    (hP1_fR : ∀ f (hf : ¬ B.SameFace b₁ f),
      (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLabs (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f hf) = B.faceLabs f ∧
      (B.IsSimpleFace f → (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsSimpleFace (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ f hf)))
    (hP2_fL : ∀ f (hf : ¬ (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).SameFace
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) f),
      ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
        (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).faceLabs
        (Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).toMap M₂.toMap
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂ f hf) =
        (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).faceLabs f ∧
      ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).IsSimpleFace f →
        ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
          (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsSimpleFace
          (Map.pasteInL (M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).toMap M₂.toMap
            (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂ f hf)))
    (hskel_nd : ([rc.emb.vEmb rect.x1, rc.emb.vEmb rect.xR, rc.emb.vEmb rect.yR, rc.emb.vEmb rect.y1] ++
      rect.inX.map rc.emb.vEmb ++ inG1 ++ rect.inY.map rc.emb.vEmb ++ inG2 ++
      rect.inR.map rc.emb.vEmb ++ rect.inL.map rc.emb.vEmb).Nodup)
    (h1_labs : M₁.faceLabs x₁ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2).map some)
    (hlb1 : B.faceLabs b₁ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ inG1 ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ inG2).map some)
    (hlb2 : B.faceLabs b₂ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some)
    (h2_labs : M₂.faceLabs x₂ = ([rc.emb.vEmb rect.x1] ++ rect.inX.map rc.emb.vEmb ++ [rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++
      [rc.emb.vEmb rect.yR] ++ rect.inY.map rc.emb.vEmb ++ [rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb).map some)
    (hlop1 : B.faceLabs f_op1 = ([rc.emb.vEmb rect.xR] ++ rect.inR.map rc.emb.vEmb ++ [rc.emb.vEmb rect.yR] ++ inG1.reverse).map some)
    (hlop2 : B.faceLabs f_op2 = ([rc.emb.vEmb rect.y1] ++ rect.inL.map rc.emb.vEmb ++ [rc.emb.vEmb rect.x1] ++ inG2.reverse).map some)
    (hB_disj12 : ∀ z₁ z₂, B.SameFace f_op1 z₁ → B.SameFace f_op2 z₂ → ¬ B.SameVertex z₁ z₂)
    (hB_cover : ∀ z : Fin B.F, B.SameFace b₁ z ∨ B.SameFace b₂ z ∨ B.SameFace f_op1 z ∨ B.SameFace f_op2 z)
    (h1_node : ∀ v, M₁.IsNode v ↔ rc.M_out.IsNode v)
    (h2_node : ∀ v, M₂.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v)
    (hP_nodes_12 : ∀ v, ((M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsNode v ↔
      M₁.IsNode v ∨ M₂.IsNode v)
    (h1_V_node : ∀ v ∈ (T.outerSubgraph arcChoice rc.Γ_g).verts, M₂.IsNode v → M₁.IsNode v)
    (h2_V_node : ∀ v ∈ rc.emb.vEmb '' rect.V_rect, M₁.IsNode v → M₂.IsNode v)
    (refs₁ : ∀ i : Fin rc.outerCells.length, CellRefinement M₁ rc.outerCells[i])
    (h1_fd : ∀ i j : Fin rc.outerCells.length, i ≠ j →
      ¬ M₁.SameFace (refs₁ i).faceA (refs₁ j).faceA ∧ ¬ M₁.SameFace (refs₁ i).faceA (refs₁ j).faceB ∧
      ¬ M₁.SameFace (refs₁ i).faceB (refs₁ j).faceA ∧ ¬ M₁.SameFace (refs₁ i).faceB (refs₁ j).faceB)
    (h1_ne_x : ∀ i : Fin rc.outerCells.length, ¬ M₁.SameFace x₁ (refs₁ i).faceA ∧ ¬ M₁.SameFace x₁ (refs₁ i).faceB)
    (h1_ne_o : ∀ i : Fin rc.outerCells.length, ¬ M₁.SameFace (refs₁ i).faceA outer₁ ∧ ¬ M₁.SameFace (refs₁ i).faceB outer₁)
    (h1_cd : ∀ i j : Fin rc.outerCells.length, i ≠ j → ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ∀ a' ∈ rc.outerCells[j].ports, ∀ b' ∈ rc.outerCells[j].ports, a' ≠ b' → ¬ M₁.SameEdge ((refs₁ i).chord a b) ((refs₁ j).chord a' b'))
    (h1_ch_off : ∀ i : Fin rc.outerCells.length, ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ¬ M₁.SameFace x₁ ((refs₁ i).chord a b) ∧ ¬ M₁.SameFace x₁ (M₁.t2 ((refs₁ i).chord a b)) ∧
      ¬ M₁.SameFace outer₁ ((refs₁ i).chord a b))
    (refs₂ : ∀ i : Fin (liftRectCells rc rect).length, CellRefinement M₂ (liftRectCells rc rect)[i])
    (h2_fd : ∀ i j : Fin (liftRectCells rc rect).length, i ≠ j →
      ¬ M₂.SameFace (refs₂ i).faceA (refs₂ j).faceA ∧ ¬ M₂.SameFace (refs₂ i).faceA (refs₂ j).faceB ∧
      ¬ M₂.SameFace (refs₂ i).faceB (refs₂ j).faceA ∧ ¬ M₂.SameFace (refs₂ i).faceB (refs₂ j).faceB)
    (h2_ne_x : ∀ i : Fin (liftRectCells rc rect).length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_cd : ∀ i j : Fin (liftRectCells rc rect).length, i ≠ j →
      ∀ a ∈ (liftRectCells rc rect)[i].ports, ∀ b ∈ (liftRectCells rc rect)[i].ports, a ≠ b →
      ∀ a' ∈ (liftRectCells rc rect)[j].ports, ∀ b' ∈ (liftRectCells rc rect)[j].ports, a' ≠ b' →
        ¬ M₂.SameEdge ((refs₂ i).chord a b) ((refs₂ j).chord a' b'))
    (h2_ch_off : ∀ i : Fin (liftRectCells rc rect).length,
      ∀ a ∈ (liftRectCells rc rect)[i].ports, ∀ b ∈ (liftRectCells rc rect)[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b))) :
    ∃ rbm : RefinedPlanarBandMixed T hR arcChoice hN g rc hm rect inG1 inG2,
      rbm.rb = mkPlanarBandRB_aux T hR hCyl arcChoice hN g rc hm rect inG1 inG2
        M₁ B M₂ h1_val hB_val h2_val h1_chi hB_chi h2_chi h1_ori hB_ori h2_ori
        x₁ outer₁ b₁ b₂ f_op1 f_op2 x₂ hS₁ hSb₁ hSb₂ hS₂ hSop1 hSop2 h1_o_app h1_o_ne_x
        hb12 hb1_op1 hb1_op2 hb2_op1 hb2_op2 hop12 hL₁ hP1_val hP1_chi hP1_ori hL₂ hSb₂' hP2_val hP2_chi hP2_ori hP1_fR hP2_fL
        hskel_nd h1_labs hlb1 hlb2 h2_labs hlop1 hlop2 hB_disj12 hB_cover h1_node h2_node hP_nodes_12 h1_V_node h2_V_node
        refs₁ h1_fd h1_ne_x h1_ne_o h1_cd h1_ch_off refs₂ h2_fd h2_ne_x h2_cd h2_ch_off := by
  let P₁ := M₁.pasteSimpleFace B x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let inR1 := Map.pasteInR M₁.toMap B.toMap x₁ b₁ h1_val.1 hB_val.1 hL₁ hSb₁
  let b₂' := inR1 b₂ hb12
  let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  obtain ⟨_, hP1_SFR, hP1_SFLR⟩ := pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁
  obtain ⟨hP2_SFL, _, _⟩ := pasteFace_sameFace_characterization hP1_val.1 h2_val.1 hL₂ hS₂
  have hout1_ne_b2 : ¬ P₁.SameFace b₂' (inL1 outer₁ h1_o_ne_x) := fun h => hP1_SFLR outer₁ h1_o_ne_x b₂ hb12 h.symm
  have hop1_ne_b2 : ¬ P₁.SameFace b₂' (inR1 f_op1 hb1_op1) := fun h => hb2_op1 ((hP1_SFR b₂ hb12 f_op1 hb1_op1).mp h)
  have hop2_ne_b2 : ¬ P₁.SameFace b₂' (inR1 f_op2 hb1_op2) := fun h => hb2_op2 ((hP1_SFR b₂ hb12 f_op2 hb1_op2).mp h)
  have hnodes_M : ∀ v, M_ref.IsNode v ↔ rc.M_out.IsNode v ∨ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v :=
    fun v => (hP_nodes_12 v).trans (or_congr (h1_node v) (h2_node v))
  obtain ⟨_, _, hc_edg, hc_cov, _, _, hc_np, hc_sh⟩ :=
    planarBand_cells_aux T hR hCyl arcChoice hN g rc hm rect M_ref hnodes_M
      (fun v hv hu => (h1_node v).mp (h1_V_node v hv ((h2_node v).mpr hu)))
      (fun v hv h1 => (h2_node v).mp (h2_V_node v hv ((h1_node v).mpr h1)))
  let surfRefs := planarBand_surfRefs h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x
    (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩) refs₂ h2_ne_x h2_ch_off
  have hr_cd :=
    planarBand_refs_chords_aux h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂ refs₁ h1_ne_x h1_cd
      (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
      refs₂ h2_ne_x h2_cd h2_ch_off
  let inR2 := Map.pasteInR P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
  let inF1 : ∀ z : Fin M₁.F, ¬ M₁.SameFace x₁ z → Fin M_ref.F := fun z hz =>
    inL2 (inL1 z hz) (fun h => (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2 z hz b₂ hb12 h.symm)
  have hsurf_L := fun k hk1 a ha b hb hab => (⟨(h1_ch_off ⟨k.1, hk1⟩ a ha b hb hab).1,
      planarBand_surfRefs_chord_L h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
        refs₁ h1_ne_x (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
        refs₂ h2_ne_x h2_ch_off k hk1 ha hb hab⟩ :
      ∃ h_off : ¬ M₁.SameFace x₁ ((refs₁ ⟨k.1, hk1⟩).chord a b),
        (surfRefs k).chord a b = inF1 ((refs₁ ⟨k.1, hk1⟩).chord a b) h_off)
  have hsurf_R := fun k hk2 hk2' a ha b hb hab => (⟨(h2_ch_off ⟨k.1 - rc.outerCells.length, hk2'⟩ a ha b hb hab).1,
      planarBand_surfRefs_chord_R h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
        refs₁ h1_ne_x (fun i a ha b hb hab => ⟨(h1_ch_off i a ha b hb hab).1, (h1_ch_off i a ha b hb hab).2.1⟩)
        refs₂ h2_ne_x h2_ch_off k hk2 hk2' ha hb hab⟩ :
      ∃ h_off : ¬ M₂.SameFace x₂ ((refs₂ ⟨k.1 - rc.outerCells.length, hk2'⟩).chord a b),
        (surfRefs k).chord a b = inR2 ((refs₂ ⟨k.1 - rc.outerCells.length, hk2'⟩).chord a b) h_off)
  have hΓg_cyc : T.map.IsCycle rc.Γ_g :=
    rc.hΓ_eq ▸ T.posTrace_isCycle (T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g))
  have hΓg_sep : T.SeparatesCenter rc.Γ_g := fun h =>
    hN.separates g ((T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ h))
  obtain ⟨_, _, hIO_inter, _, hIO_edisj, _, _, _, _⟩ := T.inner_outer_partition hR hCyl arcChoice hΓg_cyc hΓg_sep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcsr_edges, _, _, _, _⟩ := rectMapLift_props rc rect
  let inX := rect.inX.map rc.emb.vEmb
  let inY := rect.inY.map rc.emb.vEmb
  have hOE_disj : ∀ e, e ∈ (T.outerSubgraph arcChoice rc.Γ_g).edges → e ∉ rc.emb.eEmb '' rect.E_rect := by
    rintro e heO ⟨e0, he0, rfl⟩
    exact Set.disjoint_left.mp hIO_edisj ((rc.emb.he_img _).mpr ⟨e0, (st.hE_sub (rect.hE_sub_st he0)).1, rfl⟩) heO
  have h12_Ω : ∀ v, M₁.IsNode v → M₂.IsNode v → v ∈ rc.Ω_g := fun v h1n h2n => by
    obtain ⟨u, hu, rfl⟩ := (h2_node v).mp h2n
    have hvI : rc.emb.vEmb u ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts :=
      (rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu))).1, rfl⟩
    exact (rc.hΩ_track _).mpr (hIO_inter ▸ ⟨hvI, rc.hM_out_nodes _ ((h1_node _).mp h1n)⟩)
  have hXY_disj : ∀ v, v ∈ inX → v ∉ inY := by
    have h1' : ([rc.emb.vEmb rect.x1, rc.emb.vEmb rect.xR, rc.emb.vEmb rect.yR, rc.emb.vEmb rect.y1] ++
        (inX ++ (inG1 ++ (inY ++ (inG2 ++ (rect.inR.map rc.emb.vEmb ++ rect.inL.map rc.emb.vEmb)))))).Nodup := by
      simpa only [inX, inY, List.append_assoc] using hskel_nd
    rw [List.nodup_append] at h1'; have h1'' := h1'.2.1; rw [List.nodup_append] at h1''
    exact fun v hvX hvY => h1''.2.2 v hvX v (List.mem_append_right _ (List.mem_append_left _ hvY)) rfl
  obtain ⟨maps⟩ : Nonempty (MixedSideMaps M₁ M₂ M_ref x₁ outer₁ x₂
      (inL2 (inL1 outer₁ h1_o_ne_x) hout1_ne_b2)
      (inL2 (inR1 f_op1 hb1_op1) hop1_ne_b2)
      (inL2 (inR1 f_op2 hb1_op2) hop2_ne_b2)
      inF1 inR2 {v | v ∈ rc.Ω_g} (rect.inX.map rc.emb.vEmb) (rect.inY.map rc.emb.vEmb)) :=
    planarBand_mixedSideMaps_ex h1_val hB_val h2_val hSb₁ hS₂ h1_o_ne_x hb12 hb1_op1 hb1_op2
      hL₁ hP1_val hL₂ hP2_val hout1_ne_b2 hop1_ne_b2 hop2_ne_b2 {v | v ∈ rc.Ω_g} inX inY h12_Ω hXY_disj
  have h1_labs_inX : ∀ u ∈ inX, M_ref.IsNode u := fun u hu => by
    rw [hP_nodes_12]; left
    have hm : some u ∈ M₁.faceLabs x₁ := by
      rw [h1_labs]; exact List.mem_map_of_mem (by simp only [List.mem_append]; left; left; left; left; left; left; right; exact hu)
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
  have h1_labs_inY : ∀ u ∈ inY, M_ref.IsNode u := fun u hu => by
    rw [hP_nodes_12]; left
    have hm : some u ∈ M₁.faceLabs x₁ := by
      rw [h1_labs]; exact List.mem_map_of_mem (by simp only [List.mem_append]; left; left; right; exact hu)
    simp only [NodeMap.faceLabs, List.mem_map] at hm; obtain ⟨z, _, hz⟩ := hm; exact ⟨z, hz⟩
  let rb := mkPlanarBandRB_aux T hR hCyl arcChoice hN g rc hm rect inG1 inG2
    M₁ B M₂ h1_val hB_val h2_val h1_chi hB_chi h2_chi h1_ori hB_ori h2_ori
    x₁ outer₁ b₁ b₂ f_op1 f_op2 x₂ hS₁ hSb₁ hSb₂ hS₂ hSop1 hSop2 h1_o_app h1_o_ne_x
    hb12 hb1_op1 hb1_op2 hb2_op1 hb2_op2 hop12 hL₁ hP1_val hP1_chi hP1_ori hL₂ hSb₂' hP2_val hP2_chi hP2_ori hP1_fR hP2_fL
    hskel_nd h1_labs hlb1 hlb2 h2_labs hlop1 hlop2 hB_disj12 hB_cover h1_node h2_node hP_nodes_12 h1_V_node h2_V_node
    refs₁ h1_fd h1_ne_x h1_ne_o h1_cd h1_ch_off refs₂ h2_fd h2_ne_x h2_cd h2_ch_off
  exact ⟨{
    rb := rb
    traceMixedBandCycle := fun pX pY hPout hPout_len hPout_E hPout_f hPout_l t_O htO_E hPout_pre hPout_post
        hPrect hPrect_len hPrect_E hPrect_f hPrect_l hinter => by
      have huX_inX : rc.emb.vEmb (rect.inX[pX.1]'pX.2) ∈ inX := List.mem_map_of_mem (List.getElem_mem pX.2)
      have huY_inY : rc.emb.vEmb (rect.inY[pY.1]'pY.2) ∈ inY := List.mem_map_of_mem (List.getElem_mem pY.2)
      obtain ⟨out⟩ := planarBand_mixed_step1 maps hOE_disj
        (fun c hc e he => (rc.houterCells_edges c hc e he).2.1)
        (fun c hc e he => (hcsr_edges c hc e he).2.1)
        refs₁ h1_ch_off refs₂ h2_ch_off surfRefs hsurf_L hsurf_R hc_edg hc_cov hc_np hc_sh hr_cd
        huX_inX huY_inY (h1_labs_inX _ huX_inX) (h1_labs_inY _ huY_inY)
        hPout hPout_len hPout_E hPout_f hPout_l t_O htO_E hPout_pre hPout_post
        hPrect hPrect_len hPrect_E hPrect_f hPrect_l hinter
      exact planarBand_mixed_color_finish h1_val hB_val h2_val h1_chi h2_chi
        hS₁ hSb₁ hSb₂ hS₂ h1_o_ne_x hb12 hb1_op1 hb1_op2 hop12 hL₁ hP1_val hL₂ hSb₂' hP2_val
        hout1_ne_b2 hop1_ne_b2 hop2_ne_b2 hskel_nd h1_labs hlb1 hlb2 h2_labs hlop1 hlop2 hB_disj12 hB_cover out }, rfl⟩

end Helpers

public section

/-- Outer-cycle enclosure predicate on `rb.M_ref`: for every nest cycle `r_next > g` and every flag
list `Γ` whose edge endpoints all miss `O(Γ_{r_next}).verts` and separates `f_op ∈ {f_open₁, f_open₂}`
from `rb.outer_ref`, every flag and surface cell on the `f_op`-side of `Γ` lies in `I(Γ_{r_next})`. -/
@[expose] def PlanarBandOuterRingEnclose {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (inG1 inG2 : List ℕ)
    (rb : RefinedPlanarBand T hR arcChoice hN g rc hm rect inG1 inG2) : Prop :=
  ∀ (r_next : Fin s), g < r_next →
    let Γ_r := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
    ∀ (Γ : List (Fin rb.M_ref.F)) (f_op : Fin rb.M_ref.F),
      (f_op = rb.f_open₁ ∨ f_op = rb.f_open₂) →
      (∀ c ∈ Γ,
        (∃ v ∉ (T.outerSubgraph arcChoice Γ_r).verts, rb.M_ref.lab c = some v) ∧
        (∃ v ∉ (T.outerSubgraph arcChoice Γ_r).verts, rb.M_ref.lab (rb.M_ref.t0 c) = some v)) →
      ¬ rb.M_ref.SameFaceSide Γ f_op rb.outer_ref →
      (∀ z : Fin rb.M_ref.F, rb.M_ref.SameFaceSide Γ z f_op →
        ∀ v, rb.M_ref.lab z = some v → v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
      (∀ k : Fin rb.surfCells.length, rb.M_ref.SameFaceSide Γ (rb.surfRefs k).faceA f_op →
        (∀ v ∈ rb.surfCells[k].verts, v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
        (∀ e ∈ rb.surfCells[k].edges, e ∈ (T.innerSubgraph arcChoice Γ_r).edges))

end

private theorem planarBand_outerRingEnclose_aux {S : Society} {R : Rendition} (T : TracedMap S R)
    (hR : R.IsRendition S) (arcChoice : Fin R.cells.length → Bool)
    {s : ℕ} {C : Fin s → Cycle} (hN : T.IsNest hR C) (g : Fin s)
    (rc : RingCropData T hR arcChoice hN g)
    (hrings : RingCropOuterRings T hR arcChoice hN g rc)
    {Z_g : Finset ℕ} {m : ℕ} (hm : 4 ≤ m)
    {st : DrawnIsolatedStrip rc.S_g Z_g m (by omega)}
    (rect : RetainedRectData rc.S_g Z_g m hm st)
    (ms_out_sfs : MultiCellStepSfs { toNodeMap := rc.M_out, real := fun _ => false } rc.outerCells)
    (B M₂ : NodeMap)
    (hB_val : B.IsValid) (h2_val : M₂.IsValid)
    (x₁ : Fin ms_out_sfs.ms.M'.toNodeMap.F)
    (hx₁_sf : ms_out_sfs.ms.M'.toNodeMap.SameFace ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩ x₁)
    (hhole_unt : ∀ c ∈ rc.outerCells, ∀ hc : c.face < rc.M_out.F, ¬ rc.M_out.SameFace ⟨c.face, hc⟩ rc.hole_out)
    (b₁ b₂ : Fin B.F) (x₂ : Fin M₂.F)
    (hSb₁ : B.IsSimpleFace b₁) (hS₂ : M₂.IsSimpleFace x₂)
    (h1_o_ne_x : ¬ ms_out_sfs.ms.M'.toNodeMap.SameFace x₁ ⟨rc.outer_out.1, Nat.lt_of_lt_of_le rc.outer_out.2 ms_out_sfs.ms.hF⟩)
    (hb12 : ¬ B.SameFace b₁ b₂)
    (hL₁ : ms_out_sfs.ms.M'.toNodeMap.faceLength x₁ = B.faceLength b₁)
    (hP1_val : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace B x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁).IsValid)
    (hL₂ : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace B x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁).faceLength
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap B.toMap x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁ b₂ hb12) = M₂.faceLength x₂)
    (hP2_val : ((ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace B x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁).pasteSimpleFace M₂
      (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap B.toMap x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁ b₂ hb12) x₂ hP1_val.1 h2_val.1 hL₂ hS₂).IsValid)
    (hB_in_Ig : ∀ v, B.IsNode v → v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts)
    (h2_node : ∀ v, M₂.IsNode v ↔ ∃ u, rect.M_rect.IsNode u ∧ rc.emb.vEmb u = v)
    (h1_ne_x : ∀ i : Fin rc.outerCells.length, ¬ ms_out_sfs.ms.M'.toNodeMap.SameFace x₁ (ms_out_sfs.ms.refs i).faceA ∧
      ¬ ms_out_sfs.ms.M'.toNodeMap.SameFace x₁ (ms_out_sfs.ms.refs i).faceB)
    (h1_ch_off : ∀ i : Fin rc.outerCells.length, ∀ a ∈ rc.outerCells[i].ports, ∀ b ∈ rc.outerCells[i].ports, a ≠ b →
      ¬ ms_out_sfs.ms.M'.toNodeMap.SameFace x₁ ((ms_out_sfs.ms.refs i).chord a b) ∧
      ¬ ms_out_sfs.ms.M'.toNodeMap.SameFace x₁ (ms_out_sfs.ms.M'.toNodeMap.t2 ((ms_out_sfs.ms.refs i).chord a b)))
    (refs₂ : ∀ i : Fin (liftRectCells rc rect).length, CellRefinement M₂ (liftRectCells rc rect)[i])
    (h2_ne_x : ∀ i : Fin (liftRectCells rc rect).length, ¬ M₂.SameFace x₂ (refs₂ i).faceA ∧ ¬ M₂.SameFace x₂ (refs₂ i).faceB)
    (h2_ch_off : ∀ i : Fin (liftRectCells rc rect).length,
      ∀ a ∈ (liftRectCells rc rect)[i].ports, ∀ b ∈ (liftRectCells rc rect)[i].ports, a ≠ b →
      ¬ M₂.SameFace x₂ ((refs₂ i).chord a b) ∧ ¬ M₂.SameFace x₂ (M₂.t2 ((refs₂ i).chord a b))) :
    let M₁ := ms_out_sfs.ms.M'.toNodeMap
    let outer₁ : Fin M₁.F := ⟨rc.outer_out.1, Nat.lt_of_lt_of_le rc.outer_out.2 ms_out_sfs.ms.hF⟩
    let P₁ := M₁.pasteSimpleFace B x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁
    let inL1 := Map.pasteInL M₁.toMap B.toMap x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁
    let b₂' := Map.pasteInR M₁.toMap B.toMap x₁ b₁ ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁ b₂ hb12
    let M_ref := P₁.pasteSimpleFace M₂ b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let inL2 := Map.pasteInL P₁.toMap M₂.toMap b₂' x₂ hP1_val.1 h2_val.1 hL₂ hS₂
    let outer_ref : Fin M_ref.F := inL2 (inL1 outer₁ h1_o_ne_x)
      (fun h => (pasteFace_sameFace_characterization ms_out_sfs.ms.valid.1.1 hB_val.1 hL₁ hSb₁).2.2 outer₁ h1_o_ne_x b₂ hb12 h.symm)
    let surfRefs := planarBand_surfRefs ms_out_sfs.ms.valid.1 hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
      ms_out_sfs.ms.refs h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off
    ∀ (r_next : Fin s), g < r_next →
      let Γ_r := T.fullTrace hR (hN.grounded r_next) (hN.avoids_center r_next)
      ∀ (Γ : List (Fin M_ref.F)) (f_op : Fin M_ref.F),
        (∀ c ∈ Γ,
          (∃ v ∉ (T.outerSubgraph arcChoice Γ_r).verts, M_ref.lab c = some v) ∧
          (∃ v ∉ (T.outerSubgraph arcChoice Γ_r).verts, M_ref.lab (M_ref.t0 c) = some v)) →
        ¬ M_ref.SameFaceSide Γ f_op outer_ref →
        (∀ z : Fin M_ref.F, M_ref.SameFaceSide Γ z f_op →
          ∀ v, M_ref.lab z = some v → v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
        (∀ k : Fin (rc.outerCells ++ liftRectCells rc rect).length, M_ref.SameFaceSide Γ (surfRefs k).faceA f_op →
          (∀ v ∈ (rc.outerCells ++ liftRectCells rc rect)[k].verts, v ∈ (T.innerSubgraph arcChoice Γ_r).verts) ∧
          (∀ e ∈ (rc.outerCells ++ liftRectCells rc rect)[k].edges, e ∈ (T.innerSubgraph arcChoice Γ_r).edges)) := by
  classical
  intro M₁ outer₁ P₁ inL1 b₂' M_ref inL2 outer_ref surfRefs
  let ms_out := ms_out_sfs.ms
  have h1_val : M₁.IsValid := ms_out.valid.1
  let hole₁ : Fin M₁.F := ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out.hF⟩
  have hP1_SFLR := (pasteFace_sameFace_characterization h1_val.1 hB_val.1 hL₁ hSb₁).2.2
  have hIg_sub_Fg : ∀ v ∈ (T.innerSubgraph arcChoice rc.Γ_g).verts,
      v ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).verts := by
    intro v hv
    rw [rc.hΓ_eq] at hv
    rcases hv with (⟨c, hc, hlc⟩ | ⟨idx, hd, hv'⟩) | ⟨z, hlz, hd⟩
    · obtain ⟨d, hd, hse⟩ := (T.posTrace_onCycle_iff _ c).mp ⟨c, hc, T.map.toMap.sameEdge_refl c⟩
      have hF := T.fullTrace_isCycle hR (hN.grounded g) (hN.avoids_center g)
      left; left
      rcases (T.map.toMap.sameEdge_iff T.valid.1).mp hse with h | h | h | h
      · exact ⟨d, hd, h ▸ hlc⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
        exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans (h ▸ hlc)⟩
      · exact ⟨d, hd, (T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 d)).trans (h ▸ hlc)⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hd
        have h1 : T.map.lab (T.map.t0 (T.map.t2 _)) = some v := h ▸ hlc
        rw [T.valid.1.t0_t2] at h1
        exact ⟨_, List.getElem_mem _, (T.valid.lab_eq_of_sameVertex (hF.2.2.2 ⟨q, hq⟩)).symm.trans
          ((T.valid.lab_eq_of_sameVertex (T.map.toMap.sameVertex_t2 _)).trans h1)⟩
    · exact Or.inl (Or.inr ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp hd, hv'⟩)
    · exact Or.inr ⟨z, hlz, (T.posTrace_sameFaceSide_iff _ _ _).mp hd⟩
  have hIg_E_sub_Fg : ∀ e ∈ (T.innerSubgraph arcChoice rc.Γ_g).edges,
      e ∈ (T.innerSubgraph arcChoice (T.fullTrace hR (hN.grounded g) (hN.avoids_center g))).edges := by
    rintro e ⟨idx, hd, he⟩
    exact ⟨idx, (T.posTrace_sameFaceSide_iff _ _ _).mp (rc.hΓ_eq ▸ hd), he⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hcsr_props, _, hcsr_edges, _, _, _, _⟩ := rectMapLift_props rc rect
  intro r_next hg_lt Γ_r Γ f_op hΓ_lab hsep
  have hIg_sub_r := hN.fullTrace_inner_mono arcChoice (le_of_lt hg_lt)
  obtain ⟨Γ_r_out, hΓ_off_out, hsep_out, htrue_lab_out, hfalse_lab_out, hfalse_cell_out⟩ := hrings r_next hg_lt
  let Γ₁ : List (Fin M₁.F) := Γ_r_out.map fun z => ⟨z.1, Nat.lt_of_lt_of_le z.2 ms_out.hF⟩
  have hΓ₁_off : ∀ c ∈ Γ₁, ¬ M₁.SameFace x₁ c ∧ ¬ M₁.SameFace x₁ (M₁.t2 c) := by
    intro c hc
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    refine ⟨fun h => (hΓ_off_out c0 hc0).1 ((ms_out.untouched_sameFace rc.hole_out hhole_unt c0).mp (hx₁_sf.trans h)), fun h => ?_⟩
    have ht2 : M₁.t2 ⟨c0.1, Nat.lt_of_lt_of_le c0.2 ms_out.hF⟩ = ⟨(rc.M_out.t2 c0).1, Nat.lt_of_lt_of_le (rc.M_out.t2 c0).2 ms_out.hF⟩ :=
      ms_out.t2_old c0
    rw [ht2] at h
    exact (hΓ_off_out c0 hc0).2 ((ms_out.untouched_sameFace rc.hole_out hhole_unt (rc.M_out.t2 c0)).mp (hx₁_sf.trans h))
  let col₁ : Fin M₁.F → Bool := fun z => decide (M₁.SameFaceSide Γ₁ z outer₁)
  have hcol₁_outer : col₁ outer₁ = true := decide_eq_true (Relation.EqvGen.refl _)
  have hcol₁_x₁ : col₁ x₁ = false := by
    rw [decide_eq_false_iff_not]; intro h
    have hh : M₁.SameFaceSide Γ₁ hole₁ outer₁ :=
      Relation.EqvGen.trans _ x₁ _ ((Map.sameFace_iff_eqvGen.mp hx₁_sf).mono fun _ _ hf => Or.inl hf) h
    exact hsep_out ((ms_out_sfs.sfs_old_iff Γ_r_out rc.hole_out rc.outer_out).mp hh)
  have hcol₁_sfs : ∀ a b : Fin M₁.F, M₁.SameFaceSide Γ₁ a b → col₁ a = col₁ b := fun a b hab =>
    decide_eq_decide.mpr ⟨fun h => Relation.EqvGen.trans _ a _ hab.symm h, fun h => Relation.EqvGen.trans _ b _ hab h⟩
  have hcol₁_true_sfs : ∀ w : Fin M₁.F, col₁ w = true → M₁.SameFaceSide Γ₁ w outer₁ := fun w hw => of_decide_eq_true hw
  obtain ⟨colP1, hcolP1_L, hcolP1_R, hcolP1_sfs, hcolP1_true_sfs, hcolP1_true_inv, hcolP1_false_inv⟩ :=
    pasteSimpleFace_sfs_color h1_val hB_val hL₁ hSb₁ hΓ₁_off col₁ hcol₁_outer hcol₁_x₁ hcol₁_sfs hcol₁_true_sfs
  let Γ_P1 : List (Fin P₁.F) := Γ₁.pmap (fun c hc => inL1 c (hΓ₁_off c hc).1) (fun _ h => h)
  have hΓ_P1_off : ∀ c ∈ Γ_P1, ¬ P₁.SameFace b₂' c ∧ ¬ P₁.SameFace b₂' (P₁.t2 c) := by
    intro c hc
    rcases List.mem_pmap.mp hc with ⟨c1, hc1, rfl⟩
    refine ⟨fun h => hP1_SFLR c1 (hΓ₁_off c1 hc1).1 b₂ hb12 h.symm, fun h => ?_⟩
    have ht2 := Map.pasteFace_t2_L_out h1_val.1 hB_val.1 hL₁ hSb₁ c1 (hΓ₁_off c1 hc1).1 (hΓ₁_off c1 hc1).2
    rw [show P₁.t2 (inL1 c1 (hΓ₁_off c1 hc1).1) = inL1 (M₁.t2 c1) (hΓ₁_off c1 hc1).2 from ht2] at h
    exact hP1_SFLR (M₁.t2 c1) (hΓ₁_off c1 hc1).2 b₂ hb12 h.symm
  have hcolP1_outer : colP1 (inL1 outer₁ h1_o_ne_x) = true := (hcolP1_L outer₁ h1_o_ne_x).trans hcol₁_outer
  have hcolP1_b2 : colP1 b₂' = false := hcolP1_R b₂ hb12
  obtain ⟨col₂, hcol₂_L, _, hcol₂_sfs, hcol₂_true_sfs, hcol₂_true_inv, hcol₂_false_inv⟩ :=
    pasteSimpleFace_sfs_color hP1_val h2_val hL₂ hS₂ hΓ_P1_off colP1 hcolP1_outer hcolP1_b2 hcolP1_sfs hcolP1_true_sfs
  have hcol₂_true_lab : ∀ z : Fin M_ref.F, col₂ z = true → ∀ v, M_ref.lab z = some v →
      v ∈ (T.outerSubgraph arcChoice Γ_r).verts := by
    intro z hz v hlv
    obtain ⟨w1, hw1, rfl, hcw1, hlab1⟩ := hcol₂_true_inv z hz
    obtain ⟨w0, hw0, rfl, hcw0, hlab0⟩ := hcolP1_true_inv w1 hcw1
    have hlab_w0 : M₁.lab w0 = some v := hlab0.symm.trans (hlab1.symm.trans hlv)
    obtain ⟨u, hwu, hlu⟩ := ms_out_sfs.sfs_flag_to_old Γ_r_out w0
    have hu_out : rc.M_out.SameFaceSide Γ_r_out u rc.outer_out :=
      (ms_out_sfs.sfs_old_iff Γ_r_out u rc.outer_out).mp
        (Relation.EqvGen.trans _ w0 _ hwu.symm (of_decide_eq_true hcw0))
    exact htrue_lab_out u hu_out v (hlu.symm.trans hlab_w0)
  have sfs_trans : ∀ {a b c : Fin M₁.F}, M₁.SameFaceSide Γ₁ a b → M₁.SameFaceSide Γ₁ b c → M₁.SameFaceSide Γ₁ a c :=
    fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2
  have hcol₂_false_lab : ∀ z : Fin M_ref.F, col₂ z = false → ∀ v, M_ref.lab z = some v →
      v ∈ (T.innerSubgraph arcChoice Γ_r).verts := by
    intro z hz v hlv
    rcases hcol₂_false_inv z hz with ⟨w1, hw1, rfl, hcw1, hlab1⟩ | ⟨w2, hw2, rfl, hlab2⟩
    · rcases hcolP1_false_inv w1 hcw1 with ⟨w0, hw0, rfl, hcw0, hlab0⟩ | ⟨wB, hwB, rfl, hlabB⟩
      · have hlab_w0 : M₁.lab w0 = some v := hlab0.symm.trans (hlab1.symm.trans hlv)
        obtain ⟨u, hwu, hlu⟩ := ms_out_sfs.sfs_flag_to_old Γ_r_out w0
        have hu_not : ¬ rc.M_out.SameFaceSide Γ_r_out u rc.outer_out := fun huo =>
          (decide_eq_false_iff_not.mp hcw0)
            (sfs_trans hwu ((ms_out_sfs.sfs_old_iff Γ_r_out u rc.outer_out).mpr huo))
        exact hfalse_lab_out u hu_not v (hlu.symm.trans hlab_w0)
      · exact hIg_sub_r.1 (hIg_sub_Fg v (hB_in_Ig v ⟨wB, hlabB.symm.trans (hlab1.symm.trans hlv)⟩))
    · obtain ⟨u, hu, rfl⟩ := (h2_node v).mp ⟨w2, hlab2.symm.trans hlv⟩
      exact hIg_sub_r.1 (hIg_sub_Fg _ ((rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st (rect.hnodes_sub u hu))).1, rfl⟩))
  have hcol₂_false_all : ∀ z : Fin M_ref.F, M_ref.SameFaceSide Γ z f_op → col₂ z = false :=
    ringColor_false_of_onDiskSide hP2_val col₂ hcol₂_sfs hcol₂_true_sfs hcol₂_true_lab hΓ_lab hsep
  refine ⟨fun z hzf v hlv => hcol₂_false_lab z (hcol₂_false_all z hzf) v hlv, fun k hkf => ?_⟩
  have hcol_k : col₂ (surfRefs k).faceA = false := hcol₂_false_all _ hkf
  by_cases hk : k.1 < rc.outerCells.length
  · have hfaceA_eq := planarBand_surfRefs_faceA_L h1_val hB_val h2_val hSb₁ hS₂ hb12 hL₁ hP1_val hL₂
      ms_out.refs h1_ne_x h1_ch_off refs₂ h2_ne_x h2_ch_off k hk
    change col₂ (surfRefs k).faceA = false at hcol_k
    rw [hfaceA_eq, hcol₂_L, hcolP1_L, decide_eq_false_iff_not] at hcol_k
    have hf_lt : rc.outerCells[k.1].face < rc.M_out.F := (rc.houterCells_props _ (List.getElem_mem hk)).2.2.2.choose
    have hsfs_fA : M₁.SameFaceSide Γ₁ (ms_out.refs ⟨k.1, hk⟩).faceA ⟨rc.outerCells[k.1].face, Nat.lt_of_lt_of_le hf_lt ms_out.hF⟩ :=
      ms_out_sfs.sfs_ref_faceA Γ_r_out ⟨k.1, hk⟩ hf_lt
    have hnot_out : ¬ rc.M_out.SameFaceSide Γ_r_out ⟨rc.outerCells[k.1].face, hf_lt⟩ rc.outer_out := fun ho =>
      hcol_k (sfs_trans hsfs_fA ((ms_out_sfs.sfs_old_iff Γ_r_out ⟨rc.outerCells[k.1].face, hf_lt⟩ rc.outer_out).mpr ho))
    have hcell_eq : (rc.outerCells ++ liftRectCells rc rect)[k] = rc.outerCells[k.1]'hk :=
      List.getElem_append_left hk
    have hres := hfalse_cell_out ⟨k.1, hk⟩ hf_lt hnot_out
    exact ⟨fun v hv => hres.1 v (hcell_eq ▸ hv), fun e he => hres.2 e (hcell_eq ▸ he)⟩
  · have h' : k.1 - rc.outerCells.length < (liftRectCells rc rect).length := by
      have := k.2; simp only [List.length_append] at this; omega
    have hcell_eq : (rc.outerCells ++ liftRectCells rc rect)[k] = (liftRectCells rc rect)[k.1 - rc.outerCells.length]'h' :=
      List.getElem_append_right (Nat.not_lt.mp hk)
    refine ⟨fun v hv => ?_, fun e he => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := (hcsr_props _ (List.getElem_mem h')).2.2.2.1 v (hcell_eq ▸ hv)
      exact hIg_sub_r.1 (hIg_sub_Fg _ ((rc.emb.hv_img _).mpr ⟨u, (st.hV_sub (rect.hV_sub_st hu)).1, rfl⟩))
    · obtain ⟨_, ⟨e0, he0, rfl⟩, _, _⟩ := hcsr_edges _ (List.getElem_mem h') e (hcell_eq ▸ he)
      exact hIg_sub_r.2 (hIg_E_sub_Fg _ ((rc.emb.he_img _).mpr ⟨e0, (st.hE_sub (rect.hE_sub_st he0)).1, rfl⟩))

public section

/-- **The refined mixed planar band with its cycles**, from explicit cell refinements
`ms_out_sfs`, `ms_r` and band skeleton `skel`. The resulting `rbm.rb.M_ref` is literally the double
paste of `ms_out_sfs.ms.M'.toNodeMap`, `skel.B`, and `ms_r.M'.toNodeMap`. -/
theorem refineAndPastePlanarBandMixed_with_rings_of_skel {S : Society} {R : Rendition} (T : TracedMap S R)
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
      rbm.rb.surfCells = rc.outerCells ++ liftRectCells rc rect ∧
      ∃ (h1 : ms_out_sfs.ms.M'.toNodeMap.toMap.IsClosed) (hB : skel.B.toMap.IsClosed)
        (hL1 : ms_out_sfs.ms.M'.toNodeMap.faceLength
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩) =
          skel.B.faceLength skel.b₁)
        (hSb1 : skel.B.IsSimpleFace skel.b₁)
        (hP1 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
          skel.b₁ h1 hB hL1 hSb1).toMap.IsClosed)
        (h2 : ms_r.M'.toNodeMap.toMap.IsClosed)
        (hL2 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
          skel.b₁ h1 hB hL1 hSb1).faceLength
          (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
            (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
            skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12) =
          ms_r.M'.toNodeMap.faceLength ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩)
        (hS2 : ms_r.M'.toNodeMap.IsSimpleFace ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩),
        rbm.rb.M_ref =
          (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
            (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
            skel.b₁ h1 hB hL1 hSb1).pasteSimpleFace ms_r.M'.toNodeMap
            (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
              (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
              skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
            ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩
            hP1 h2 hL2 hS2 := by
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
  refine ⟨rbm, ?_, by rw [hrbm_eq]; rfl, h1_val.1, hB_val.1, hL₁, hSb₁, hP1_val.1, h2_val.1, hL₂, hS₂,
    by rw [hrbm_eq]; rfl⟩
  rw [hrbm_eq]
  intro r_next hg_lt Γ_r Γ f_op _hf_op hΓ_lab hsep
  exact hencl r_next hg_lt Γ f_op hΓ_lab hsep

/-- **The refined mixed planar band with its cycles**, from explicit cell refinements `ms_out_sfs`
and `ms_r`. -/
theorem refineAndPastePlanarBandMixed_with_rings_of {S : Society} {R : Rendition} (T : TracedMap S R)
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
    (ms_r : MultiCellStep { toNodeMap := rectMapLift rc rect, real := fun _ => false } (liftRectCells rc rect)) :
    ∃ rbm : RefinedPlanarBandMixed T hR arcChoice hN g rc hm rect inG1 inG2,
      PlanarBandOuterRingEnclose T hR arcChoice hN g rc hm rect inG1 inG2 rbm.rb ∧
      rbm.rb.surfCells = rc.outerCells ++ liftRectCells rc rect ∧
      ∃ (skel : PlanarBandSkeletonSpec (rc.emb.vEmb rect.x1) (rc.emb.vEmb rect.xR)
          (rc.emb.vEmb rect.yR) (rc.emb.vEmb rect.y1)
          (rect.inX.map rc.emb.vEmb) inG1 (rect.inY.map rc.emb.vEmb) inG2
          (rect.inR.map rc.emb.vEmb) (rect.inL.map rc.emb.vEmb))
        (h1 : ms_out_sfs.ms.M'.toNodeMap.toMap.IsClosed) (hB : skel.B.toMap.IsClosed)
        (hL1 : ms_out_sfs.ms.M'.toNodeMap.faceLength
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩) =
          skel.B.faceLength skel.b₁)
        (hSb1 : skel.B.IsSimpleFace skel.b₁)
        (hP1 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
          skel.b₁ h1 hB hL1 hSb1).toMap.IsClosed)
        (h2 : ms_r.M'.toNodeMap.toMap.IsClosed)
        (hL2 : (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
          (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
          skel.b₁ h1 hB hL1 hSb1).faceLength
          (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
            (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
            skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12) =
          ms_r.M'.toNodeMap.faceLength ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩)
        (hS2 : ms_r.M'.toNodeMap.IsSimpleFace ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩),
        rbm.rb.M_ref =
          (ms_out_sfs.ms.M'.toNodeMap.pasteSimpleFace skel.B
            (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
            skel.b₁ h1 hB hL1 hSb1).pasteSimpleFace ms_r.M'.toNodeMap
            (Map.pasteInR ms_out_sfs.ms.M'.toNodeMap.toMap skel.B.toMap
              (ms_out_sfs.ms.M'.toNodeMap.faceStep^[shift] ⟨rc.hole_out.1, Nat.lt_of_lt_of_le rc.hole_out.2 ms_out_sfs.ms.hF⟩)
              skel.b₁ h1 hB hL1 hSb1 skel.b₂ skel.hb12)
            ⟨rect.f_rect.1, Nat.lt_of_lt_of_le rect.f_rect.2 ms_r.hF⟩
            hP1 h2 hL2 hS2 := by
  let c0 := rc.emb.vEmb rect.x1
  let c1 := rc.emb.vEmb rect.xR
  let c2 := rc.emb.vEmb rect.yR
  let c3 := rc.emb.vEmb rect.y1
  let inX := rect.inX.map rc.emb.vEmb
  let inY := rect.inY.map rc.emb.vEmb
  let inR := rect.inR.map rc.emb.vEmb
  let inL := rect.inL.map rc.emb.vEmb
  obtain ⟨_, _, _, _, _, _, hbdry_nd, hRL_miss, _, _, _, _, _, _, _, _⟩ := rectMapLift_props rc rect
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
  obtain ⟨skel⟩ := planarBandSkeletonSpec_exists c0 c1 c2 c3 inX inG1 inY inG2 inR inL hskel_nd
  obtain ⟨rbm, hencl, hcells, h1, hB, hL1, hSb1, hP1, h2, hL2, hS2, hMref⟩ :=
    refineAndPastePlanarBandMixed_with_rings_of_skel T hR hCyl arcChoice hN g rc hrings hm rect inG1 inG2 shift hrot ms_out_sfs ms_r skel
  exact ⟨rbm, hencl, hcells, skel, h1, hB, hL1, hSb1, hP1, h2, hL2, hS2, hMref⟩

end

end MinorDecomp
