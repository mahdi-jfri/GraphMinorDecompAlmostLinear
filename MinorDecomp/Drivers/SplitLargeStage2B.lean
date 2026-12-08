module

public import MinorDecomp.Drivers.SplitLargeStage2A
public import MinorDecomp.Torso.Lemma51
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# Large-bag Stage 2B for Lemma 5.1 (`SplitLargeStage2B`)

Implements and verifies the second half of Stage 2 in the large centroid bag branch (`|B| > R`) of
Lemma 5.1:

1. `s2b_post_math`: pure mathematical bridge combining `lemma_5_1_Y_card_le`, `lemma_5_1_large_bag`,
   and `lemma71LinFactor_mono_a`.
2. `splitLargeStage2BEmit`: writes `splitWords K F_graph.edges (some E')` at `outPtr`, records
   `(outPtr, outLen)` in `(resPtr, resPtr + 1)`, and returns `outPtr + outLen`.
3. `splitLargeStage2B`: runs `lemma71Main` with `degBound = 3 * σ + 3 + dLen` (valid by
   `compOffNbr_union_le`), calls `splitLargeStage2BEmit`, and establishes `SplitResult` together
   with the linear drawing size bound `splitLinFactor σ Q`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. Pure mathematical postcondition helper for Stage 2B -/

/-- Combines `lemma_5_1_Y_card_le`, `lemma_5_1_large_bag`, and `lemma71LinFactor_mono_a` into a
single pure lemma called outside `SE` so `whnf` never unfolds `splitR`/`splitBeta`/`splitLinFactor`. -/
lemma s2b_post_math {H J : Graph} (hJ : J.IsValid)
    {X weights : List ℕ} (hX_sub : X.toFinset ⊆ Finset.range J.n)
    (hwt_len : weights.length = J.n)
    {σ Q R0 : ℕ} (hσ : 10 ≤ σ) (hQ : 3 * σ + 5 ≤ Q) (hR0 : R0 = splitR σ Q)
    (hX_len : X.length ≤ 6 * R0)
    {D_lean : TreeDecomp} (hlean : D_lean.IsLean J (splitH σ Q))
    {owner : ℕ → Fin D_lean.k} (hown : D_lean.IsWeightOwner J owner)
    {t₀ : Fin D_lean.k} (hcent : D_lean.IsCentroid J owner (fun u => weights.getD u 0) t₀)
    {W : LabelledWall} (hWQ : W.Q = Q)
    (hrows_disj : ∀ i₁ < Q, ∀ i₂ < Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂)
    (hrow_conn : ∀ i < Q, J.IsConnectedSet (W.rowVerts i))
    {Col : Fin (2 * Q - 2) → Finset ℕ}
    (hCol_conn : ∀ j : Fin (2 * Q - 2), J.IsConnectedSet (Col j : Set ℕ))
    (hCol_disj : ∀ j₁ j₂ : Fin (2 * Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂))
    (hCol_B : ∀ j : Fin (2 * Q - 2), ∃ z ∈ D_lean.bag t₀, z ∈ Col j)
    (hCol_row : ∀ j : Fin (2 * Q - 2), ∀ i < Q, ∃ v ∈ Col j, v ∈ W.rowVerts i)
    {A : List ℕ} {R_surf : SurfaceRendition}
    (hSurf : SurfaceResult H J W σ A R_surf)
    {K₀ : Finset ℕ} {E₀ : AlmostEmbedding} (hL61 : Lemma61Result J A R_surf σ K₀ E₀)
    {Y : Finset ℕ}
    (hY_spec :
      (∃ (w₀ : ℕ) (hw₀ : w₀ < J.n ∧ w₀ ∉ K₀),
        weights.sum < 2 * ∑ u ∈ J.compOff K₀ w₀ hw₀, weights.getD u 0 ∧
        Y = D_lean.bag t₀ ∩ J.compOff K₀ w₀ hw₀) ∨
      ((∀ (w₀ : ℕ) (hw₀ : w₀ < J.n ∧ w₀ ∉ K₀),
        2 * ∑ u ∈ J.compOff K₀ w₀ hw₀, weights.getD u 0 ≤ weights.sum) ∧ Y = ∅))
    {K D : List ℕ} (hK_nd : K.Nodup) (hK_eq : K.toFinset = K₀ ∪ Y)
    (hD_eq : D.toFinset = X.toFinset ∪ Y)
    {F_graph : Graph}
    (hF_nd : (F_graph.edges.map fun e => s(e.1, e.2)).Nodup)
    (hF_ll : ∀ e ∈ F_graph.edges, e.1 ≠ e.2)
    (hF_adj : ∀ u v, (addClique (J.torso (K₀ ∪ D.toFinset)) X.toFinset).Adj u v ↔
      ∃ e ∈ F_graph.edges, Joins e u v)
    {E' : AlmostEmbedding}
    (hE'_ae : E'.IsAlmostEmbedding (addClique (J.torso (K₀ ∪ D.toFinset)) X.toFinset)
      (K₀ ∪ D.toFinset))
    (hE'_chi : E'.map.eulerChar = E₀.map.eulerChar)
    (hE'_ori : E'.map.IsOrientable ↔ E₀.map.IsOrientable)
    (hE'_apex : E'.apex.toFinset.card ≤
      (A.toFinset ∪ D.toFinset).card + ((A.toFinset ∪ D.toFinset).card + 3 * σ) * (2 * σ + 1))
    (hE'_vort : E'.vortices.length ≤ σ)
    (hE'_bag : ∀ Wv ∈ E'.vortices, ∀ bag ∈ Wv.bags,
      bag.toFinset.card ≤ ((A.toFinset ∪ D.toFinset).card + 1) * (2 * σ + 1))
    (hE'_lin : E'.encode.length ≤
      lemma71LinFactor (A.toFinset ∪ D.toFinset).card σ (2 * σ + 1) σ *
        ((K₀ ∪ D.toFinset).card + F_graph.m + 1)) :
    SplitResult H J X weights (splitR σ Q) (splitBeta σ Q) K F_graph.edges (some E') ∧
    E'.encode.length ≤
      splitLinFactor σ Q * ((K.toFinset ∪ X.toFinset).card + F_graph.edges.length + 1) := by
  obtain ⟨_, hAK₀, hK₀V, hK₀_nodes, hK₀_nbr, _, _, _, hE₀_chi, hE₀_ori, _, _⟩ := hL61
  have hP_eq : K₀ ∪ D.toFinset = K.toFinset ∪ X.toFinset := by
    rw [hD_eq, hK_eq]; ext u; simp only [Finset.mem_union]; tauto
  have hX_len' : X.length ≤ 6 * splitR σ Q := hR0 ▸ hX_len
  have hF_adj' : ∀ u v, (addClique (J.torso (K.toFinset ∪ X.toFinset)) X.toFinset).Adj u v ↔
      ∃ e ∈ F_graph.edges, Joins e u v := by simpa [hP_eq] using hF_adj
  have hE'_ae' : E'.IsAlmostEmbedding (addClique (J.torso (K.toFinset ∪ X.toFinset)) X.toFinset)
      (K.toFinset ∪ X.toFinset) := by simpa [hP_eq] using hE'_ae
  have hSR : SplitResult H J X weights (splitR σ Q) (splitBeta σ Q) K F_graph.edges (some E') :=
    lemma_5_1_large_bag hJ hX_sub hwt_len hσ hQ hX_len' hlean hown hcent hrows_disj hrow_conn
      hCol_conn hCol_disj hCol_B hCol_row hSurf hWQ hAK₀ hK₀V hK₀_nodes hK₀_nbr hY_spec
      hK_nd hK_eq hF_nd hF_ll hF_adj' hE'_ae' (hE'_chi.trans hE₀_chi) (hE'_ori.trans hE₀_ori)
      (by simpa [hD_eq] using hE'_apex) hE'_vort (by simpa [hD_eq] using hE'_bag)
  have hK₀_rows : ∃ S : Finset ℕ, S ⊆ Finset.range Q ∧ 3 * σ + 3 < S.card ∧
      ∀ i ∈ S, ∃ v ∈ K₀, v ∈ W.rowVerts i := by
    obtain ⟨S, hSr, hSc, hSh⟩ := hSurf.2.2.2.2.2.2.2.2.2
    refine ⟨S, hWQ ▸ hSr, hSc, fun i hi => ?_⟩
    obtain ⟨c, hc_ord, v, hv_port, hv_row⟩ := hSh i hi
    exact ⟨v, hK₀_nodes v (hSurf.2.2.2.1.port_isNode (List.mem_filter.mp hc_ord).1 hv_port), hv_row⟩
  have hY_card : Y.card ≤ 3 * σ + 3 := by
    rcases hY_spec with ⟨w₀, hw₀, _, rfl⟩ | ⟨_, rfl⟩
    · have hT_le : (J.openNbr (J.compOff K₀ w₀ hw₀)).card ≤ 3 * σ + 3 := by
        rw [← J.compOffNbr_eq_openNbr_compOff hJ hw₀]; exact hK₀_nbr w₀ hw₀
      exact (lemma_5_1_Y_card_le hJ hQ hlean t₀ hWQ hrows_disj hrow_conn hCol_conn hCol_disj
        hCol_B hCol_row hK₀_rows hw₀ hT_le).trans hT_le
    · simp
  have ha_le : (A.toFinset ∪ D.toFinset).card ≤ 4 * σ + 3 + 6 * splitR σ Q := by
    have h1 := Finset.card_union_le A.toFinset D.toFinset
    have h2 : D.toFinset.card ≤ X.toFinset.card + Y.card := by
      rw [hD_eq]; exact Finset.card_union_le _ _
    have h3 : X.toFinset.card ≤ X.length := List.toFinset_card_le X
    have h4 : A.toFinset.card ≤ σ := hSurf.2.2.1
    wr_omega
  have hlin : E'.encode.length ≤
      splitLinFactor σ Q * ((K.toFinset ∪ X.toFinset).card + F_graph.edges.length + 1) := by
    rw [hP_eq] at hE'_lin
    exact hE'_lin.trans (Nat.mul_le_mul_right _ (lemma71LinFactor_mono_a ha_le))
  exact ⟨hSR, hlin⟩

/-! ## 2. `splitLargeStage2BEmit`: emit `splitWords K F_graph.edges (some E')` -/

/-- Emit `splitWords K F_graph.edges (some E')` at `outPtr`, write `(outPtr, outLen)` to
`(resPtr, resPtr + 1)`, and return `outPtr + outLen`. -/
wram_def splitLargeStage2BEmit (copyP : ℕ)
    (kPtr, kLen, fOutPtr, eOutPtr, eOutLen, outPtr, resPtr) {
  mem[outPtr] := kLen
  tmp := copyP(kPtr, outPtr + 1, kLen)
  mF := mem[fOutPtr + 1]
  ePairLen := 1 + mF + mF
  tmp := copyP(fOutPtr + 1, outPtr + 1 + kLen, ePairLen)
  tagPtr := outPtr + 1 + kLen + ePairLen
  mem[tagPtr] := 1
  tmp := copyP(eOutPtr, tagPtr + 1, eOutLen)
  outEnd := tagPtr + 1 + eOutLen
  mem[resPtr] := outPtr
  mem[resPtr + 1] := outEnd - outPtr
  return outEnd
}

/-- Input bundle for `splitLargeStage2BEmit`. -/
structure SplitStage2BEmitInput where
  K : List ℕ
  F_graph : Graph
  E' : AlmostEmbedding
  outCap : ℕ
  r : ℕ

/-- Specification of `splitLargeStage2BEmit`. -/
def splitLargeStage2BEmitSpec (w : ℕ) : Spec SplitStage2BEmitInput where
  pre := fun s args =>
    ⨆ (kPtr : ℕ) (fOutPtr : ℕ) (eOutPtr : ℕ) (outPtr : ℕ) (resPtr : ℕ),
      let out := splitWords s.K s.F_graph.edges (some s.E')
      ⌜args = [kPtr, s.K.length, fOutPtr, eOutPtr, s.E'.encode.length, outPtr, resPtr] ∧
        out.length ≤ s.outCap ∧
        kPtr + s.K.length < 2 ^ w ∧
        fOutPtr + s.F_graph.encode.length < 2 ^ w ∧
        eOutPtr + s.E'.encode.length < 2 ^ w ∧
        outPtr + s.outCap + s.r < 2 ^ w ∧
        resPtr + 2 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list kPtr s.K *
      Assn.list fOutPtr s.F_graph.encode *
      Assn.list eOutPtr s.E'.encode *
      Assn.free outPtr (s.outCap + s.r) *
      Assn.block resPtr 2
  post := fun s args outEnd =>
    ⨆ (kPtr : ℕ) (fOutPtr : ℕ) (eOutPtr : ℕ) (outPtr : ℕ) (resPtr : ℕ),
      let out := splitWords s.K s.F_graph.edges (some s.E')
      ⌜args = [kPtr, s.K.length, fOutPtr, eOutPtr, s.E'.encode.length, outPtr, resPtr] ∧
        outEnd = outPtr + out.length⌝ *
      Assn.list kPtr s.K *
      Assn.list fOutPtr s.F_graph.encode *
      Assn.list eOutPtr s.E'.encode *
      Assn.list outPtr out *
      Assn.free outEnd s.r *
      (resPtr ↦ outPtr) * (resPtr + 1 ↦ out.length)

theorem splitLargeStage2BEmit_meets {w : ℕ} {p : Program} {f copyP : ℕ}
    (hp : p.procs[f]? = some (splitLargeStage2BEmit copyP))
    (hcopy : Meets w p copyP ((copySpec w).withCost fun x _ => 17 * x.1.length + 10)) :
    Meets w p f ((splitLargeStage2BEmitSpec w).withCost fun s _ =>
      17 * s.K.length + 34 * s.F_graph.m + 17 * s.E'.encode.length + 180) := by
  sep_enter s with houtLe hkFit hfFit heFit houtFit hresFit hw4
  have hw1 : 1 < 2 ^ w := by wr_omega
  wr_set outWords := splitWords s.K s.F_graph.edges (some s.E')
  have hencP_len : (encPairs s.F_graph.edges).length = 1 + 2 * s.F_graph.m := by
    rw [encPairs_length]; rfl
  have houtLen_eq : outWords.length = 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1 + s.E'.encode.length := by
    simp [outWords, splitWords, encList, encPairs_length, Graph.m]; wr_omega
  sep_apply (show Assn.free outPtr (s.outCap + s.r) =
      Assn.free outPtr (1 + (s.K.length + ((1 + 2 * s.F_graph.m) + (1 + (s.E'.encode.length +
        (s.r + (s.outCap - outWords.length))))))) by congr 1; wr_omega)
  sep_apply s2_free_split outPtr 1 _
  sep_apply s2_free_le_block outPtr 1
  sep_apply s2_block_one outPtr
  sep_step -- mem[outPtr] := kLen
  sep_apply s2_free_split (outPtr + 1) s.K.length _
  sep_apply (show Assn.free (outPtr + 1) s.K.length =
      Assn.list (outPtr + 1) (List.replicate s.K.length 0) by rfl)
  sep_step from (s.K, List.replicate s.K.length 0) -- copyP K
  sep_apply s2_graph_encode_split_encPairs fOutPtr s.F_graph
  have hF_enc_split : Assn.list (fOutPtr + 1) (encPairs s.F_graph.edges) =
      (fOutPtr + 1 ↦ s.F_graph.m) * Assn.list (fOutPtr + 2) (edgeCells s.F_graph.edges) := by
    simp [encPairs, Graph.m, Assn.list_cons, edgeCells]
  sep_apply hF_enc_split
  sep_step; subst hmF -- mF := mem[fOutPtr + 1]
  sep_apply hF_enc_split.symm
  sep_step -- ePairLen := 1 + mF + mF
  subst hePairLen
  have hePL_eq : 1 + s.F_graph.m + s.F_graph.m = (encPairs s.F_graph.edges).length := by wr_omega
  sep_apply s2_free_split (outPtr + 1 + s.K.length) (1 + 2 * s.F_graph.m) _
  sep_apply (show Assn.free (outPtr + 1 + s.K.length) (1 + 2 * s.F_graph.m) =
      Assn.list (outPtr + 1 + s.K.length) (List.replicate (encPairs s.F_graph.edges).length 0) by
    rw [Assn.free, hencP_len])
  rw [hePL_eq]
  sep_step from (encPairs s.F_graph.edges, List.replicate (encPairs s.F_graph.edges).length 0)
  rw [hencP_len]
  sep_apply (s2_graph_encode_split_encPairs fOutPtr s.F_graph).symm
  sep_step; subst htagPtr
  sep_apply s2_free_split (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m)) 1 _
  sep_apply s2_free_le_block (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m)) 1
  sep_apply s2_block_one (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m))
  sep_step -- mem[tagPtr] := 1
  sep_apply s2_free_split (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1) s.E'.encode.length _
  sep_apply (show Assn.free (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1) s.E'.encode.length =
      Assn.list (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1)
        (List.replicate s.E'.encode.length 0) by rfl)
  sep_step from (s.E'.encode, List.replicate s.E'.encode.length 0)
  sep_step; subst houtEnd
  sep_apply (sh_block_split resPtr 1 1)
  sep_apply s2_block_one resPtr
  sep_apply s2_block_one (resPtr + 1)
  sep_step -- mem[resPtr] := outPtr
  sep_step -- mem[resPtr + 1] := outEnd - outPtr
  have hout_join :
      (outPtr ↦ s.K.length) * Assn.list (outPtr + 1) s.K *
      Assn.list (outPtr + 1 + s.K.length) (encPairs s.F_graph.edges) *
      (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) ↦ 1) *
      Assn.list (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1) s.E'.encode =
      Assn.list outPtr outWords := by
    simp only [outWords, splitWords, encList, Assn.list_append, Assn.list_cons,
      List.length_append, List.length_cons, hencP_len, mul_assoc]
    have ha1 : outPtr + (s.K.length + 1) = outPtr + 1 + s.K.length := by wr_omega
    have ha2 : outPtr + (s.K.length + 1 + (1 + 2 * s.F_graph.m)) =
        outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) := by wr_omega
    rw [ha1, ha2]
  sep_apply hout_join
  sep_apply s2_free_split (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1 + s.E'.encode.length)
    s.r (s.outCap - outWords.length)
  sep_apply sh_free_le_gc (outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1 + s.E'.encode.length + s.r)
    (s.outCap - outWords.length)
  have houtEnd_eq : outPtr + 1 + s.K.length + (1 + 2 * s.F_graph.m) + 1 + s.E'.encode.length =
      outPtr + outWords.length := by wr_omega
  have houtLen_sub : outPtr + outWords.length - outPtr = outWords.length := by wr_omega
  rw [houtEnd_eq, houtLen_sub]
  sep_run

/-! ## 3. `splitLargeStage2BCall` and `splitLargeStage2B`: Lemma 7.1 + `splitLargeStage2BEmit` -/

/-- Core call body of Stage 2B given precomputed `(degB, fOutCap, eOutCap, sp51)`: runs
`lemma71Main` and `splitLargeStage2BEmit` and returns `outEnd`. -/
wram_def splitLargeStage2BCall (lemma71P emitP : ℕ)
    (jPtr, srPtr, degB, xPtr, xLen, k0Ptr, e0Len, kPtr, kLen, dPtr, dLen, resPtr, h,
     fOutCap, eOutCap, sp51) {
  n := mem[jPtr]
  aLen := mem[srPtr]
  aPtr := srPtr + 1
  e0Ptr := k0Ptr + n
  eOutPtr := h + fOutCap
  l71Work := eOutPtr + eOutCap
  outPtr := l71Work + sp51
  eOutLen := lemma71P(jPtr, aPtr, aLen, k0Ptr, e0Ptr, e0Len, dPtr, dLen, xPtr, xLen, degB,
    h, eOutPtr, l71Work)
  outEnd := emitP(kPtr, kLen, h, eOutPtr, eOutLen, outPtr, resPtr)
  return outEnd
}

/-- Stage 2B of the large-bag branch: computes `(degB, fOutCap, eOutCap, sp51)`, calls
`splitLargeStage2BCall` to run `lemma71Main` and emit `splitWords K F_graph.edges (some E')`
at `outPtr`, and returns `outEnd = outPtr + outLen`. -/
wram_def splitLargeStage2B (callP : ℕ)
    (jPtr, srPtr, σ, xPtr, xLen, k0Ptr, e0Len, kPtr, kLen, dPtr, dLen, resPtr, h) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  degB := 3 * σ + 3 + dLen
  mCap := m + degB * (m + m) + xLen * xLen
  fOutCap := 2 + 2 * mCap
  eOutCap := n + e0Len
  sp51 := 20 * n + 6 * m + 17 * mCap + 61 * e0Len + 28
  outEnd := callP(jPtr, srPtr, degB, xPtr, xLen, k0Ptr, e0Len, kPtr, kLen, dPtr, dLen,
    resPtr, h, fOutCap, eOutCap, sp51)
  return outEnd
}

/-- Input bundle for `splitLargeStage2B`. -/
structure SplitLargeStage2BInput where
  H : Graph
  J : Graph
  X : List ℕ
  weights : List ℕ
  σ : ℕ
  Q : ℕ
  R0 : ℕ
  D_lean : TreeDecomp
  owner : ℕ → Fin D_lean.k
  t₀ : Fin D_lean.k
  W : LabelledWall
  A : List ℕ
  R_surf : SurfaceRendition
  K₀ : Finset ℕ
  k0Mark : List ℕ
  E₀ : AlmostEmbedding
  K : List ℕ
  D : List ℕ
  Y : Finset ℕ
  r : ℕ

/-- Cost of `splitLargeStage2B`. -/
def splitLargeStage2BCost (K51 : ℕ) (s : SplitLargeStage2BInput) : ℕ :=
  let degB := 3 * s.σ + 3 + s.D.length
  let mCap := torsoCandCap s.J.m degB s.X.length
  K51 * ((degB + 1) * (s.J.size + 1) + s.X.length * s.X.length +
      s.E₀.encode.length + s.A.length + s.D.length + 1) +
  lemma71Space s.J.n s.J.m degB s.X.length s.E₀.encode.length +
  34 * mCap + 34 * s.J.n + 17 * s.E₀.encode.length + 400

/-- Specification of `splitLargeStage2B`. -/
def splitLargeStage2BSpec (w : ℕ) : Spec SplitLargeStage2BInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (xPtr : ℕ) (k0Ptr : ℕ) (kPtr : ℕ) (dPtr : ℕ) (resPtr : ℕ) (h : ℕ),
      let degB := 3 * s.σ + 3 + s.D.length
      let sp2B := splitLargeStage2BSpace s.J.n s.J.m degB s.X.length s.E₀.encode.length s.K.length
      ⌜args = [jPtr, srPtr, s.σ, xPtr, s.X.length, k0Ptr, s.E₀.encode.length,
          kPtr, s.K.length, dPtr, s.D.length, resPtr, h] ∧
        s.J.IsValid ∧ s.X.toFinset ⊆ Finset.range s.J.n ∧
        s.weights.length = s.J.n ∧
        10 ≤ s.σ ∧ 3 * s.σ + 5 ≤ s.Q ∧ s.R0 = splitR s.σ s.Q ∧ s.X.length ≤ 6 * s.R0 ∧
        s.D_lean.IsLean s.J (splitH s.σ s.Q) ∧
        s.D_lean.IsWeightOwner s.J s.owner ∧
        s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
        s.W.Q = s.Q ∧
        (∀ i₁ < s.Q, ∀ i₂ < s.Q, i₁ ≠ i₂ → ∀ v, v ∈ s.W.rowVerts i₁ → v ∉ s.W.rowVerts i₂) ∧
        (∀ i < s.Q, s.J.IsConnectedSet (s.W.rowVerts i)) ∧
        (∃ Col : Fin (2 * s.Q - 2) → Finset ℕ,
          (∀ j : Fin (2 * s.Q - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
          (∀ j₁ j₂ : Fin (2 * s.Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
          (∀ j : Fin (2 * s.Q - 2), ∃ z ∈ s.D_lean.bag s.t₀, z ∈ Col j) ∧
          (∀ j : Fin (2 * s.Q - 2), ∀ i < s.Q, ∃ v ∈ Col j, v ∈ s.W.rowVerts i)) ∧
        SurfaceResult s.H s.J s.W s.σ s.A s.R_surf ∧
        s.k0Mark.length = s.J.n ∧
        (∀ u < s.J.n, s.k0Mark.getD u 0 ≠ 0 ↔ u ∈ s.K₀) ∧
        Lemma61Result s.J s.A s.R_surf s.σ s.K₀ s.E₀ ∧
        s.K.Nodup ∧ s.K.length ≤ s.J.n ∧ s.K.toFinset = s.K₀ ∪ s.Y ∧
        s.D.toFinset = s.X.toFinset ∪ s.Y ∧ s.Y ⊆ s.D_lean.bag s.t₀ ∧
        ((∃ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀),
            s.weights.sum < 2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ∧
            s.Y = s.D_lean.bag s.t₀ ∩ s.J.compOff s.K₀ w₀ hw₀) ∨
          ((∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀),
            2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ≤ s.weights.sum) ∧ s.Y = ∅)) ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        srPtr + (surfaceWords s.A s.R_surf).length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧
        k0Ptr + s.J.n + s.E₀.encode.length < 2 ^ w ∧
        kPtr + s.K.length < 2 ^ w ∧
        dPtr + s.D.length < 2 ^ w ∧
        3 * s.σ + 3 + s.D.length < 2 ^ w ∧
        resPtr + 2 < 2 ^ w ∧
        h + sp2B + s.r < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list xPtr s.X *
      Assn.list k0Ptr s.k0Mark *
      Assn.list (k0Ptr + s.J.n) s.E₀.encode *
      Assn.list kPtr s.K *
      Assn.list dPtr s.D *
      Assn.block resPtr 2 *
      Assn.free h (sp2B + s.r)
  post := fun s args outEnd =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (xPtr : ℕ) (k0Ptr : ℕ) (kPtr : ℕ) (dPtr : ℕ) (resPtr : ℕ) (h : ℕ)
      (outPtr : ℕ) (edges : List (ℕ × ℕ)) (E' : AlmostEmbedding),
      let degB := 3 * s.σ + 3 + s.D.length
      let sp2B := splitLargeStage2BSpace s.J.n s.J.m degB s.X.length s.E₀.encode.length s.K.length
      let out := splitWords s.K edges (some E')
      ⌜args = [jPtr, srPtr, s.σ, xPtr, s.X.length, k0Ptr, s.E₀.encode.length,
          kPtr, s.K.length, dPtr, s.D.length, resPtr, h] ∧
        h ≤ outPtr ∧ outEnd = outPtr + out.length ∧ outEnd ≤ h + sp2B ∧
        SplitResult s.H s.J s.X s.weights (splitR s.σ s.Q) (splitBeta s.σ s.Q) s.K edges (some E') ∧
        E'.encode.length ≤
          splitLinFactor s.σ s.Q * ((s.K.toFinset ∪ s.X.toFinset).card + edges.length + 1)⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list xPtr s.X *
      Assn.list k0Ptr s.k0Mark *
      Assn.list (k0Ptr + s.J.n) s.E₀.encode *
      Assn.list kPtr s.K *
      Assn.list dPtr s.D *
      (resPtr ↦ outPtr) * (resPtr + 1 ↦ out.length) *
      Assn.block h (outPtr - h) *
      Assn.list outPtr out *
      Assn.free outEnd s.r

private lemma s2b_split_free (h fOutCap eOutCap sp51 outCap r : ℕ) :
    Assn.free h ((fOutCap + eOutCap + sp51 + outCap) + r) ≤
      Assn.block h fOutCap *
      Assn.block (h + fOutCap) eOutCap *
      Assn.tank (h + fOutCap + eOutCap) (sp51 + 0) * $ (-(sp51 : ℤ)) *
      Assn.free (h + fOutCap + eOutCap + sp51) (outCap + r) := by
  have h1 : (fOutCap + eOutCap + sp51 + outCap) + r =
      fOutCap + (eOutCap + (sp51 + (outCap + r))) := by wr_omega
  rw [h1,
    s2_free_split h fOutCap _,
    s2_free_split (h + fOutCap) eOutCap _,
    s2_free_split (h + fOutCap + eOutCap) sp51 _,
    show sp51 + 0 = sp51 by wr_omega]
  have hle := Assn.mul_le_mul_of_le (s2_free_le_block h fOutCap)
    (Assn.mul_le_mul_of_le (s2_free_le_block (h + fOutCap) eOutCap)
      (Assn.mul_le_mul_of_le (sh_free_to_tank (h + fOutCap + eOutCap) sp51)
        (le_rfl : Assn.free (h + fOutCap + eOutCap + sp51) (outCap + r) ≤ _)))
  simpa only [mul_assoc] using hle

private lemma s2b_merge_scr {h fOutCap eOutCap sp51 : ℕ} {F_graph : Graph} {E' : AlmostEmbedding}
    (hFl : F_graph.encode.length ≤ fOutCap) (hEl : E'.encode.length ≤ eOutCap) :
    Assn.list h F_graph.encode *
    Assn.block (h + F_graph.encode.length) (fOutCap - F_graph.encode.length) *
    Assn.list (h + fOutCap) E'.encode *
    Assn.block (h + fOutCap + E'.encode.length) (eOutCap - E'.encode.length) *
    Assn.block (h + fOutCap + eOutCap) sp51 ≤
    Assn.block h (h + fOutCap + eOutCap + sp51 - h) := by
  refine le_trans (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
    (Assn.mul_le_mul_of_le (Assn.list_le_block rfl) le_rfl) (Assn.list_le_block rfl))
    le_rfl) le_rfl) (le_of_eq ?_)
  rw [sh_block_add_eq rfl,
    show F_graph.encode.length + (fOutCap - F_graph.encode.length) = fOutCap by wr_omega,
    sh_block_add_eq rfl, sh_block_add_eq (by wr_omega),
    show fOutCap + E'.encode.length + (eOutCap - E'.encode.length) = fOutCap + eOutCap by wr_omega,
    sh_block_add_eq (by wr_omega)]
  congr 1; wr_omega

private lemma s2b_sw_split (srPtr : ℕ) (A : List ℕ) (R : SurfaceRendition) :
    Assn.list srPtr (surfaceWords A R) =
      (srPtr ↦ A.length) * Assn.list (srPtr + 1) A *
      Assn.list (srPtr + 1 + A.length) R.encode := by
  unfold surfaceWords encList
  rw [Assn.list_append, Assn.list_cons, List.length_cons,
    show srPtr + (A.length + 1) = srPtr + 1 + A.length by wr_omega, mul_assoc]

private lemma s2b_arith_bounds {w h n m degB xLen e0Len kLen r : ℕ}
    (he0_pos : 1 ≤ e0Len)
    (hsp : h + splitLargeStage2BSpace n m degB xLen e0Len kLen + r < 2 ^ w) :
    let mCap := torsoCandCap m degB xLen
    let fOutCap := 2 + 2 * mCap
    let eOutCap := n + e0Len
    let sp51 := lemma71Space n m degB xLen e0Len
    let outCap := (1 + kLen) + (1 + 2 * mCap) + (1 + n + e0Len)
    (m + degB * (m + m) + xLen * xLen = mCap) ∧
    (20 * n + 6 * m + 17 * mCap + 61 * e0Len + 28 = sp51) ∧
    (fOutCap + eOutCap + sp51 + outCap = splitLargeStage2BSpace n m degB xLen e0Len kLen) ∧
    (h + (fOutCap + eOutCap + sp51 + outCap) + r < 2 ^ w) ∧
    (mCap < 2 ^ w ∧ 61 < 2 ^ w ∧ 4 < 2 ^ w ∧ 1 < 2 ^ w) := by
  intro mCap fOutCap eOutCap sp51 outCap
  have hsp51 : 20 * n + 6 * m + 17 * mCap + 61 * e0Len + 28 = sp51 :=
    (lemma71Space_simplified n m degB xLen e0Len).symm
  have htot : fOutCap + eOutCap + sp51 + outCap = splitLargeStage2BSpace n m degB xLen e0Len kLen := rfl
  refine ⟨rfl, hsp51, htot, by wr_omega, by wr_omega, by wr_omega, by wr_omega, by wr_omega⟩

/-- Specification of `splitLargeStage2BCall`. -/
def splitLargeStage2BCallSpec (w : ℕ) : Spec SplitLargeStage2BInput where
  pre := fun s args =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (xPtr : ℕ) (k0Ptr : ℕ) (kPtr : ℕ) (dPtr : ℕ) (resPtr : ℕ) (h : ℕ),
      let degB := 3 * s.σ + 3 + s.D.length
      let mCap := torsoCandCap s.J.m degB s.X.length
      let fOutCap := 2 + 2 * mCap
      let eOutCap := s.J.n + s.E₀.encode.length
      let sp51 := lemma71Space s.J.n s.J.m degB s.X.length s.E₀.encode.length
      let sp2B := splitLargeStage2BSpace s.J.n s.J.m degB s.X.length s.E₀.encode.length s.K.length
      ⌜args = [jPtr, srPtr, degB, xPtr, s.X.length, k0Ptr, s.E₀.encode.length,
          kPtr, s.K.length, dPtr, s.D.length, resPtr, h, fOutCap, eOutCap, sp51] ∧
        s.J.IsValid ∧ s.X.toFinset ⊆ Finset.range s.J.n ∧
        s.weights.length = s.J.n ∧
        10 ≤ s.σ ∧ 3 * s.σ + 5 ≤ s.Q ∧ s.R0 = splitR s.σ s.Q ∧ s.X.length ≤ 6 * s.R0 ∧
        s.D_lean.IsLean s.J (splitH s.σ s.Q) ∧
        s.D_lean.IsWeightOwner s.J s.owner ∧
        s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
        s.W.Q = s.Q ∧
        (∀ i₁ < s.Q, ∀ i₂ < s.Q, i₁ ≠ i₂ → ∀ v, v ∈ s.W.rowVerts i₁ → v ∉ s.W.rowVerts i₂) ∧
        (∀ i < s.Q, s.J.IsConnectedSet (s.W.rowVerts i)) ∧
        (∃ Col : Fin (2 * s.Q - 2) → Finset ℕ,
          (∀ j : Fin (2 * s.Q - 2), s.J.IsConnectedSet (Col j : Set ℕ)) ∧
          (∀ j₁ j₂ : Fin (2 * s.Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂)) ∧
          (∀ j : Fin (2 * s.Q - 2), ∃ z ∈ s.D_lean.bag s.t₀, z ∈ Col j) ∧
          (∀ j : Fin (2 * s.Q - 2), ∀ i < s.Q, ∃ v ∈ Col j, v ∈ s.W.rowVerts i)) ∧
        SurfaceResult s.H s.J s.W s.σ s.A s.R_surf ∧
        s.k0Mark.length = s.J.n ∧
        (∀ u < s.J.n, s.k0Mark.getD u 0 ≠ 0 ↔ u ∈ s.K₀) ∧
        Lemma61Result s.J s.A s.R_surf s.σ s.K₀ s.E₀ ∧
        s.K.Nodup ∧ s.K.length ≤ s.J.n ∧ s.K.toFinset = s.K₀ ∪ s.Y ∧
        s.D.toFinset = s.X.toFinset ∪ s.Y ∧ s.Y ⊆ s.D_lean.bag s.t₀ ∧
        ((∃ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀),
            s.weights.sum < 2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ∧
            s.Y = s.D_lean.bag s.t₀ ∩ s.J.compOff s.K₀ w₀ hw₀) ∨
          ((∀ (w₀ : ℕ) (hw₀ : w₀ < s.J.n ∧ w₀ ∉ s.K₀),
            2 * ∑ u ∈ s.J.compOff s.K₀ w₀ hw₀, s.weights.getD u 0 ≤ s.weights.sum) ∧ s.Y = ∅)) ∧
        jPtr + s.J.encode.length < 2 ^ w ∧
        srPtr + (surfaceWords s.A s.R_surf).length < 2 ^ w ∧
        xPtr + s.X.length < 2 ^ w ∧
        k0Ptr + s.J.n + s.E₀.encode.length < 2 ^ w ∧
        kPtr + s.K.length < 2 ^ w ∧
        dPtr + s.D.length < 2 ^ w ∧
        degB < 2 ^ w ∧
        resPtr + 2 < 2 ^ w ∧
        h + sp2B + s.r < 2 ^ w⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list xPtr s.X *
      Assn.list k0Ptr s.k0Mark *
      Assn.list (k0Ptr + s.J.n) s.E₀.encode *
      Assn.list kPtr s.K *
      Assn.list dPtr s.D *
      Assn.block resPtr 2 *
      Assn.free h (sp2B + s.r)
  post := fun s args outEnd =>
    ⨆ (jPtr : ℕ) (srPtr : ℕ) (xPtr : ℕ) (k0Ptr : ℕ) (kPtr : ℕ) (dPtr : ℕ) (resPtr : ℕ) (h : ℕ)
      (outPtr : ℕ) (edges : List (ℕ × ℕ)) (E' : AlmostEmbedding),
      let degB := 3 * s.σ + 3 + s.D.length
      let mCap := torsoCandCap s.J.m degB s.X.length
      let fOutCap := 2 + 2 * mCap
      let eOutCap := s.J.n + s.E₀.encode.length
      let sp51 := lemma71Space s.J.n s.J.m degB s.X.length s.E₀.encode.length
      let sp2B := splitLargeStage2BSpace s.J.n s.J.m degB s.X.length s.E₀.encode.length s.K.length
      let out := splitWords s.K edges (some E')
      ⌜args = [jPtr, srPtr, degB, xPtr, s.X.length, k0Ptr, s.E₀.encode.length,
          kPtr, s.K.length, dPtr, s.D.length, resPtr, h, fOutCap, eOutCap, sp51] ∧
        h ≤ outPtr ∧ outEnd = outPtr + out.length ∧ outEnd ≤ h + sp2B ∧
        SplitResult s.H s.J s.X s.weights (splitR s.σ s.Q) (splitBeta s.σ s.Q) s.K edges (some E') ∧
        E'.encode.length ≤
          splitLinFactor s.σ s.Q * ((s.K.toFinset ∪ s.X.toFinset).card + edges.length + 1)⌝ *
      Assn.list jPtr s.J.encode *
      Assn.list srPtr (surfaceWords s.A s.R_surf) *
      Assn.list xPtr s.X *
      Assn.list k0Ptr s.k0Mark *
      Assn.list (k0Ptr + s.J.n) s.E₀.encode *
      Assn.list kPtr s.K *
      Assn.list dPtr s.D *
      (resPtr ↦ outPtr) * (resPtr + 1 ↦ out.length) *
      Assn.block h (outPtr - h) *
      Assn.list outPtr out *
      Assn.free outEnd s.r

/-- Cost of `splitLargeStage2BCall`. -/
def splitLargeStage2BCallCost (K51 : ℕ) (s : SplitLargeStage2BInput) : ℕ :=
  let degB := 3 * s.σ + 3 + s.D.length
  let mCap := torsoCandCap s.J.m degB s.X.length
  K51 * ((degB + 1) * (s.J.size + 1) + s.X.length * s.X.length +
      s.E₀.encode.length + s.A.length + s.D.length + 1) +
  lemma71Space s.J.n s.J.m degB s.X.length s.E₀.encode.length +
  34 * mCap + 34 * s.J.n + 17 * s.E₀.encode.length + 300

theorem splitLargeStage2BCall_meets {w : ℕ} {p : Program}
    {f lemma71P emitP K51 : ℕ}
    (hp : p.procs[f]? = some (splitLargeStage2BCall lemma71P emitP))
    (hl71 : Meets w p lemma71P ((lemma71Spec w).withCost fun s _ => K51 * lemma71CostShape s))
    (hemit : Meets w p emitP ((splitLargeStage2BEmitSpec w).withCost fun s _ =>
      17 * s.K.length + 34 * s.F_graph.m + 17 * s.E'.encode.length + 180)) :
    Meets w p f ((splitLargeStage2BCallSpec w).withCost fun s _ => splitLargeStage2BCallCost K51 s) := by
  sep_enter s with hJ hXsub hwtL hσ10 hQge hR0 hXlen hlean hown hcent hWQ hrows_disj hrow_conn
    hCol_ex hSurf hk0L hk0Iff hL61 hKnd hKle hKeq hDeq hYsub hYspec
    hjFit hsrFit hxFit hk0Fit hkFit hdFit hdegB_fit hresFit hspFit
  have he0_pos : 1 ≤ s.E₀.encode.length := by
    unfold AlmostEmbedding.encode encList; simp
  obtain ⟨_, _, hsp2B_eq, hsp_lt, _, _, hw4, hw1⟩ := s2b_arith_bounds he0_pos hspFit
  clear hspFit
  have hmath_late :=
    And.intro hwtL (And.intro hσ10 (And.intro hQge (And.intro hR0 (And.intro hXlen
      (And.intro hown (And.intro hcent (And.intro hWQ (And.intro hrows_disj
        (And.intro hrow_conn (And.intro hCol_ex (And.intro hKnd (And.intro hKeq hYspec))))))))))))
  clear hwtL hσ10 hQge hR0 hXlen hown hcent hWQ hrows_disj hrow_conn hCol_ex hKnd hKeq hYspec
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set e0Len := s.E₀.encode.length
  wr_set degB := 3 * s.σ + 3 + s.D.length
  wr_set mCap := torsoCandCap m degB s.X.length
  wr_set sp51 := lemma71Space n m degB s.X.length e0Len
  wr_set fOutCap := 2 + 2 * mCap
  wr_set eOutCap := n + e0Len
  wr_set outCap := (1 + s.K.length) + (1 + 2 * mCap) + (1 + n + e0Len)
  have haPtr_fit : srPtr + 1 + s.A.length < 2 ^ w := by
    have : 1 + s.A.length ≤ (surfaceWords s.A s.R_surf).length := by
      unfold surfaceWords encList; simp; wr_omega
    wr_omega
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step; try subst hn_1
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_apply s2b_sw_split srPtr s.A s.R_surf
  sep_step; try subst haLen
  sep_step -- aPtr := srPtr + 1
  sep_step; try subst he0Ptr -- e0Ptr := k0Ptr + n
  sep_step -- eOutPtr := h + fOutCap
  sep_step; try subst hl71Work -- l71Work := eOutPtr + eOutCap
  sep_step; try subst houtPtr -- outPtr := l71Work + sp51
  sep_apply (show Assn.free h (splitLargeStage2BSpace n m degB s.X.length e0Len s.K.length + s.r) =
      Assn.free h ((fOutCap + eOutCap + sp51 + outCap) + s.r) by rw [hsp2B_eq])
  sep_apply s2b_split_free h fOutCap eOutCap sp51 outCap s.r
  have ⟨L, hAK₀, hK₀V, _, hK₀_nbr, htorL, hE₀_ae, hE₀_ap, hE₀_chi, _, hE₀_vort, hE₀_bag⟩ := hL61
  have hDV : s.D.toFinset ⊆ Finset.range n := by
    rw [hDeq]
    exact Finset.union_subset hXsub (hYsub.trans fun v hv =>
      Finset.mem_range.mpr (hlean.1.2.2.2.2.1 s.t₀ v hv))
  have hXD : s.X.toFinset ⊆ s.D.toFinset := by rw [hDeq]; exact Finset.subset_union_left
  have hdeg_ok : ∀ (w₀ : ℕ) (hw₀ : w₀ < n ∧ w₀ ∉ s.K₀ ∪ s.D.toFinset),
      (s.J.compOffNbr (s.K₀ ∪ s.D.toFinset) w₀ hw₀).card ≤ degB := fun w₀ hw₀ =>
    (compOffNbr_union_le hJ hK₀_nbr hw₀).trans (Nat.add_le_add_left (List.toFinset_card_le s.D) _)
  have hgenus : 2 - s.E₀.map.eulerChar ≤ (s.σ : ℤ) := by
    rw [hE₀_chi]; exact hSurf.2.2.2.2.2.2.1
  have hl71_fit : h + fOutCap + eOutCap + sp51 + 0 < 2 ^ w := by wr_omega
  sep_step from (⟨s.J, s.A, s.K₀, s.k0Mark, L, s.E₀, s.D, s.X, s.σ, 2 * s.σ + 1, s.σ, degB, 0⟩ : Lemma71Input)
    with heOut_le hFm_cap hF_simp hF_n hF_nd hF_ll hF_adj hE'_ae hE'_chi hE'_ori hE'_ap
      hE'_vort hE'_bag hE'_lin heOutLen_eq
  subst heOutLen_eq
  sep_apply (show Assn.tank (h + fOutCap + eOutCap + sp51) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply (s2b_sw_split srPtr s.A s.R_surf).symm
  wr_set outP := h + fOutCap + eOutCap + sp51
  wr_set outWords := splitWords s.K F_graph.edges (some E')
  have houtLen_le : outWords.length ≤ outCap := by
    have hlen : outWords.length = 1 + s.K.length + (1 + 2 * F_graph.m) + 1 + E'.encode.length := by
      simp [outWords, splitWords, encList, encPairs_length, Graph.m]; wr_omega
    dsimp [outCap]; change F_graph.m ≤ mCap at hFm_cap; wr_omega
  have hFl : F_graph.encode.length ≤ fOutCap := by
    rw [graph_encode_length]; dsimp [fOutCap]; change F_graph.m ≤ mCap at hFm_cap; wr_omega
  sep_step from (⟨s.K, F_graph, E', outCap, s.r⟩ : SplitStage2BEmitInput) with houtEnd_eq
  subst houtEnd_eq
  sep_apply s2b_merge_scr hFl heOut_le
  obtain ⟨hwtL, hσ10, hQge, hR0, hXlen, hown, hcent, hWQ, hrows_disj, hrow_conn,
    ⟨Col, hCol_conn, hCol_disj, hCol_B, hCol_row⟩, hKnd, hKeq, hYspec⟩ := hmath_late
  obtain ⟨hSplitRes, hLinRes⟩ := s2b_post_math hJ hXsub hwtL hσ10 hQge hR0 hXlen hlean hown hcent
    hWQ hrows_disj hrow_conn hCol_conn hCol_disj hCol_B hCol_row hSurf hL61 hYspec
    hKnd hKeq hDeq hF_nd hF_ll hF_adj hE'_ae hE'_chi hE'_ori hE'_ap hE'_vort hE'_bag hE'_lin
  have houtEnd_le : outP + outWords.length ≤
      h + splitLargeStage2BSpace s.J.n s.J.m degB s.X.length s.E₀.encode.length s.K.length := by
    dsimp [outP]; rw [← hsp2B_eq]; wr_omega
  have houtP_ge : h ≤ outP := by dsimp [outP]; wr_omega
  clear hR0 hlean hown hcent hSurf hL61 hYspec hF_adj hE'_ae hE'_lin hCol_conn hCol_disj
    hCol_B hCol_row hJ hXsub hwtL hσ10 hQge hXlen hWQ hrows_disj hrow_conn hk0L hk0Iff
    hKnd hKeq hDeq hYsub hjFit hsrFit hxFit hk0Fit hkFit hdFit hdegB_fit hresFit
    hDV hXD hdeg_ok hgenus haPtr_fit hl71_fit hF_simp hF_n hF_nd hF_ll
    hE'_chi hE'_ori hE'_ap hE'_vort hE'_bag hAK₀ hK₀V hK₀_nbr htorL hE₀_ae hE₀_ap hE₀_chi
    hE₀_vort hE₀_bag hFl houtLen_le he0_pos hw4 hw1
  sep_step
  unfold splitLargeStage2BCallCost lemma71CostShape
  dsimp only [n, m, e0Len, degB, mCap, sp51] at hFm_cap hKle heOut_le ⊢
  clear * - hFm_cap hKle heOut_le
  push_cast at hFm_cap hKle heOut_le ⊢
  wr_omega

theorem splitLargeStage2B_meets {w : ℕ} {p : Program}
    {f callP K51 : ℕ}
    (hp : p.procs[f]? = some (splitLargeStage2B callP))
    (hcall : Meets w p callP ((splitLargeStage2BCallSpec w).withCost fun s _ =>
      splitLargeStage2BCallCost K51 s)) :
    Meets w p f ((splitLargeStage2BSpec w).withCost fun s _ => splitLargeStage2BCost K51 s) := by
  sep_enter s with hJ hXsub hwtL hσ10 hQge hR0 hXlen hlean hown hcent hWQ hrows_disj hrow_conn
    hCol_ex hSurf hk0L hk0Iff hL61 hKnd hKle hKeq hDeq hYsub hYspec
    hjFit hsrFit hxFit hk0Fit hkFit hdFit hdegB_fit hresFit hspFit
  have he0_pos : 1 ≤ s.E₀.encode.length := by
    unfold AlmostEmbedding.encode encList; simp
  obtain ⟨hmCap_eq, hsp51_eq, hsp2B_eq, hsp_lt, hmCap_lt, h61, hw4, hw1⟩ :=
    s2b_arith_bounds he0_pos hspFit
  have hmath_late :=
    And.intro hJ (And.intro hXsub (And.intro hwtL (And.intro hσ10 (And.intro hQge
      (And.intro hR0 (And.intro hXlen (And.intro hlean (And.intro hown (And.intro hcent
        (And.intro hWQ (And.intro hrows_disj (And.intro hrow_conn (And.intro hCol_ex
          (And.intro hSurf (And.intro hk0L (And.intro hk0Iff (And.intro hL61
            (And.intro hKnd (And.intro hKle (And.intro hKeq (And.intro hDeq
              (And.intro hYsub hYspec))))))))))))))))))))))
  clear hJ hXsub hwtL hσ10 hQge hR0 hXlen hlean hown hcent hWQ hrows_disj hrow_conn
    hCol_ex hSurf hk0L hk0Iff hL61 hKnd hKle hKeq hDeq hYsub hYspec
  wr_set n := s.J.n
  wr_set m := s.J.m
  wr_set e0Len := s.E₀.encode.length
  wr_set degB := 3 * s.σ + 3 + s.D.length
  generalize hmCap_g : torsoCandCap m degB s.X.length = mCap at *
  generalize hsp51_g : lemma71Space n m degB s.X.length e0Len = sp51 at *
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step; try subst hn_1
  sep_step; try subst hm_1
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_step; try subst hdegB_1
  have hmCap_fit1 : (3 * s.σ + 3 + s.D.length) * (s.J.m + s.J.m) < 2 ^ w := by
    change degB * (m + m) < 2 ^ w; wr_omega
  have hmCap_fit2 : s.J.m + (3 * s.σ + 3 + s.D.length) * (s.J.m + s.J.m) < 2 ^ w := by
    change m + degB * (m + m) < 2 ^ w; wr_omega
  have hmCap_fit : m + degB * (m + m) + s.X.length * s.X.length < 2 ^ w := by wr_omega
  sep_step with hmCap_s; rw [hmCap_eq] at hmCap_s; rcases hmCap_s.symm with rfl
  sep_step; try subst hfOutCap
  sep_step; try subst heOutCap
  have hsp51_fit : 20 * n + 6 * m + 17 * mCap + 61 * e0Len + 28 < 2 ^ w := by wr_omega
  sep_step with hsp51_s; rw [hsp51_eq] at hsp51_s; rcases hsp51_s.symm with rfl
  obtain ⟨hJ, hXsub, hwtL, hσ10, hQge, hR0, hXlen, hlean, hown, hcent, hWQ, hrows_disj,
    hrow_conn, hCol_ex, hSurf, hk0L, hk0Iff, hL61, hKnd, hKle, hKeq, hDeq, hYsub, hYspec⟩ := hmath_late
  rw [← hmCap_g, ← hsp51_g]
  sep_step from s with houtP_ge houtEnd_eq houtEnd_le hSplitRes hLinRes
  clear hJ hXsub hwtL hσ10 hQge hR0 hXlen hlean hown hcent hWQ hrows_disj hrow_conn
    hCol_ex hSurf hk0L hk0Iff hL61 hKnd hKle hKeq hDeq hYsub hYspec
    hjFit hsrFit hxFit hk0Fit hkFit hdFit hdegB_fit hresFit hspFit
    he0_pos hmCap_eq hsp51_eq hsp2B_eq hsp_lt hmCap_lt h61 hw4 hw1 hmCap_fit hsp51_fit
    hmCap_g hsp51_g
  sep_step
  unfold splitLargeStage2BCost splitLargeStage2BCallCost
  clear * -
  push_cast; wr_omega

end MinorDecomp
