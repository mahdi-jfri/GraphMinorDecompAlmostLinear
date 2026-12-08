module

public import MinorDecomp.Dyn.WramZetaHelpers
public import MinorDecomp.Dyn.WramBKEval
public import MinorDecomp.Dyn.ClosureQuery

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Shared Per-Candidate Transition Evaluators for `zetaDP` and `zetaTraceback`

Implements and verifies the four straight-line deterministic Word-RAM candidate evaluators shared by
both the bottom-up `zetaDP` computation and the zero-backpointer top-down `zetaTraceback`
(`[Dyn2023, Lemma 4.23, App. A.3]`):

* `zetaCopySubAdj`: copies the `k × k` active prefix of a row-major `Msrc × Msrc` adjacency matrix
  on `V` into a `k × k` adjacency matrix on `V`, optionally removing pairs with both endpoints in
  `Forb` (`O(k² + 1)`, zero pointer aliasing).
* `zetaEvalAppOne`: given an appendix representative `H_p` at an appendix node `x` with adhesion `X`,
  computes `W_out = H_p.edges ∩ pairFinset X` and the `bkEval(arity = 0)` BK-state list representing
  `(bkAutomatonDet tw W).init (appendixLeafBG ...)`.
* `zetaEvalLeaf`: given a prefix leaf `(B_u, E_u, X)`, sets `W_out = ∅` and computes the
  `bkEval(arity = 0)` BK-state list representing `(bkAutomatonDet tw W).init (prefixLeafBG ...)`.
* `zetaEvalOneCand`: given a 1-child prefix node `(B_u, E_u, X, Y)` and child entry `(W_y, q_y)`,
  computes `W_out = W_y ∩ pairFinset X` and `bkEval(arity = 1)` for `J = E_u ∪ (W_y \ pairFinset X)`.
* `zetaEvalTwoCand`: given a 2-child prefix node `(B_u, E_u, X, Y, Z)` and child entries
  `(W_y, q_y), (W_z, q_z)`, computes `W_out = (W_y ∪ W_z) ∩ pairFinset X` and `bkEval(arity = 2)`
  for `J = E_u ∪ ((W_y ∪ W_z) \ pairFinset X)`.
* Composed deterministic module `zetaEvalMod` (`zetaEvalMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

/-! ## Section 1: Pure Matrix-Projection Bridges and Scratch Size -/

section ZetaEvalMath

/-- Uniform scratch-buffer size (words) used by all four `zetaEval*` candidate evaluators:
`(W + 1)²` for `pJ`, `3 * (W + 1)` for `pSubX/pSubY/pSubZ`, plus `bkEvalScrWords tw W`. -/
def zetaEvalScrWords (tw W : ℕ) : ℕ :=
  (W + 1) * (W + 1) + 3 * (W + 1) + bkEvalScrWords tw W

/-- Canonical edge-membership boolean relation on sorted vertex set `V` for edge set `E`. -/
noncomputable def edgeRel (V : Finset ℕ) (E : Finset (Sym2 ℕ)) (i j : ℕ) : Bool :=
  decide (i < V.card ∧ j < V.card ∧ i ≠ j ∧
    s((V.sort (· ≤ ·)).getD i 0, (V.sort (· ≤ ·)).getD j 0) ∈ E)

lemma edgeRel_empty (V : Finset ℕ) : edgeRel V ∅ = fun _ _ => false := by
  funext i j; simp [edgeRel]

lemma encodeClAdj_eq_edgeRel {M : ℕ} {H : FinGraph} (hcard : H.verts.card ≤ M) :
    encodeClAdj M H = encodeBoolMat M (edgeRel H.verts H.edges) := by
  rw [encodeClAdj_eq_encodeBoolMat hcard]
  apply encodeBoolMat_congr
  intro i _ j _
  unfold edgeRel
  congr 1; apply propext
  constructor
  · rintro ⟨hi, hj, hadj⟩
    have hne : i ≠ j := fun h => hadj.1 (by rw [h])
    exact ⟨hi, hj, hne, hadj.2.2.2⟩
  · rintro ⟨hi, hj, hne, he⟩
    have hlen : (H.verts.sort (· ≤ ·)).length = H.verts.card := Finset.length_sort _
    have hi' : i < (H.verts.sort (· ≤ ·)).length := by wr_omega
    have hj' : j < (H.verts.sort (· ≤ ·)).length := by wr_omega
    have hu : (H.verts.sort (· ≤ ·)).getD i 0 ∈ H.verts := by
      rw [List.getD_eq_getElem _ _ hi']
      exact (Finset.mem_sort _).mp (List.getElem_mem hi')
    have hv : (H.verts.sort (· ≤ ·)).getD j 0 ∈ H.verts := by
      rw [List.getD_eq_getElem _ _ hj']
      exact (Finset.mem_sort _).mp (List.getElem_mem hj')
    have hne_v : (H.verts.sort (· ≤ ·)).getD i 0 ≠ (H.verts.sort (· ≤ ·)).getD j 0 := by
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj']
      intro heq
      exact hne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).mp heq)
    exact ⟨hi, hj, ⟨hne_v, hu, hv, he⟩⟩

lemma encodeBndAdj_eq_edgeRel (B : Finset ℕ) (J : Finset (Sym2 ℕ)) :
    encodeBndAdj B J = encodeBoolMat B.card (edgeRel B J) :=
  encodeBndAdj_eq_encodeBoolMat B J

lemma subIndicator_empty (W : ℕ) (B : Finset ℕ) :
    subIndicator W B ∅ = List.replicate (W + 1) 0 := by
  apply List.ext_getElem
  · simp [subIndicator_length]
  · intro i h1 _
    have hi : i < W + 1 := by simpa [subIndicator_length] using h1
    rw [subIndicator_getElem W B ∅ hi]
    simp [encodeBnd]

lemma subIndicator_forb_ok {W : ℕ} {B X : Finset ℕ} (hBW : B.card ≤ W + 1) :
    B.card ≤ (subIndicator W B X).length ∧
    ∀ i < B.card, (subIndicator W B X).getD i 0 =
      if (B.sort (· ≤ ·)).getD i 0 ∈ X then 1 else 0 := by
  refine ⟨by rw [subIndicator_length]; exact hBW, fun i hi => ?_⟩
  have hiW : i < W + 1 := by wr_omega
  have hlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
  rw [List.getD_eq_getElem _ _ (by rw [subIndicator_length]; exact hiW),
      subIndicator_getElem W B X hiW, List.getD_eq_getElem _ _ (by wr_omega)]
  simp only [encodeBnd, Finset.mem_filter, Finset.mem_univ, true_and, hlen, hi, exists_true_left]

lemma edgeRel_src_ok (Vsrc : Finset ℕ) (Esrc : Finset (Sym2 ℕ)) :
    ∀ i < Vsrc.card, ∀ j < Vsrc.card, i ≠ j →
      (edgeRel Vsrc Esrc i j = true ↔
        s((Vsrc.sort (· ≤ ·)).getD i 0, (Vsrc.sort (· ≤ ·)).getD j 0) ∈ Esrc) := by
  intro i hi j hj hne
  simp [edgeRel, hi, hj, hne]

lemma addAdjMatRel_edgeRel_eq {Vsrc Vdst Forb : Finset ℕ} {Esrc E0 : Finset (Sym2 ℕ)}
    (hEsrc : Esrc ⊆ pairFinset Vsrc) (useForb : Bool) (Mdst : ℕ) :
    encodeBoolMat Mdst (addAdjMatRel Vsrc Vdst Forb Esrc useForb (edgeRel Vdst E0) Vsrc.card) =
      encodeBoolMat Mdst (edgeRel Vdst
        (E0 ∪ if useForb then (Esrc ∩ pairFinset Vdst) \ pairFinset Forb
              else Esrc ∩ pairFinset Vdst)) := by
  apply encodeBoolMat_congr
  intro i _ j _
  by_cases hij : i < Vdst.card ∧ j < Vdst.card
  · rw [addAdjMatRel_full_iff useForb (edgeRel Vdst E0) hij.1 hij.2]
    unfold edgeRel
    simp only [hij.1, hij.2, true_and]
    rw [← Bool.decide_or, decide_eq_decide]
    have hvd_len : (Vdst.sort (· ≤ ·)).length = Vdst.card := Finset.length_sort _
    have hvi : (Vdst.sort (· ≤ ·)).getD i 0 ∈ Vdst := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact (Finset.mem_sort _).mp (List.getElem_mem (by wr_omega))
    have hvj : (Vdst.sort (· ≤ ·)).getD j 0 ∈ Vdst := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]
      exact (Finset.mem_sort _).mp (List.getElem_mem (by wr_omega))
    have hne_iff : i ≠ j ↔ (Vdst.sort (· ≤ ·)).getD i 0 ≠ (Vdst.sort (· ≤ ·)).getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
      exact not_congr (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).symm
    cases useForb
    · simp only [Bool.false_eq_true, ↓reduceIte, true_or, and_true, Finset.mem_union,
        Finset.mem_inter, mem_pairFinset_iff]
      constructor
      · rintro (⟨hne, h0⟩ | ⟨hne, _, _, he⟩)
        · exact ⟨hne, Or.inl h0⟩
        · exact ⟨hne, Or.inr ⟨he, hne_iff.mp hne, hvi, hvj⟩⟩
      · rintro ⟨hne, h0 | ⟨he, _, _, _⟩⟩
        · exact Or.inl ⟨hne, h0⟩
        · have hpr := mem_pairFinset_iff.mp (hEsrc he)
          exact Or.inr ⟨hne, hpr.2.1, hpr.2.2, he⟩
    · simp only [↓reduceIte, Bool.true_eq_false, false_or, Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_inter, mem_pairFinset_iff]
      constructor
      · rintro (⟨hne, h0⟩ | ⟨hne, _, _, he, hnf⟩)
        · exact ⟨hne, Or.inl h0⟩
        · exact ⟨hne, Or.inr ⟨⟨he, hne_iff.mp hne, hvi, hvj⟩, fun h => hnf h.2⟩⟩
      · rintro ⟨hne, h0 | ⟨⟨he, _, _, _⟩, hnf⟩⟩
        · exact Or.inl ⟨hne, h0⟩
        · have hpr := mem_pairFinset_iff.mp (hEsrc he)
          exact Or.inr ⟨hne, hpr.2.1, hpr.2.2, he, fun h => hnf ⟨hne_iff.mp hne, h.1, h.2⟩⟩
  · have h1 : addAdjMatRel Vsrc Vdst Forb Esrc useForb (edgeRel Vdst E0) Vsrc.card i j = false := by
      unfold addAdjMatRel edgeRel
      have hlen : (Vdst.sort (· ≤ ·)).length = Vdst.card := Finset.length_sort _
      simp only [hlen, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_and, not_exists]
      refine ⟨fun hi hj => absurd ⟨hi, hj⟩ hij, fun _ _ _ _ _ _ hi hj => absurd ⟨hi, hj⟩ hij⟩
    have h2 : edgeRel Vdst (E0 ∪ if useForb then (Esrc ∩ pairFinset Vdst) \ pairFinset Forb
        else Esrc ∩ pairFinset Vdst) i j = false := by
      unfold edgeRel
      simp only [decide_eq_false_iff_not, not_and]
      exact fun hi hj => absurd ⟨hi, hj⟩ hij
    rw [h1, h2]

lemma bkStateSetRep_singleton {tw W : ℕ} (q : BKState tw W) :
    BKStateSetRep [q] ({q} : Finset (BKState tw W)) := by
  refine ⟨fun q' h => ?_, fun q' h => ?_, by simp⟩
  · simp only [List.mem_singleton] at h; subst q'; exact ⟨q, Finset.mem_singleton_self q, bkCharIso_refl q⟩
  · simp only [Finset.mem_singleton] at h; subst q'; exact ⟨q, List.mem_singleton_self q, bkCharIso_refl q⟩

lemma finGraph_edges_sub_pairFinset {H : FinGraph} (hcan : H.IsCanonical) :
    H.edges ⊆ pairFinset H.verts := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hnd, hend⟩ := hcan s(u, v) he
    rw [mem_pairFinset_iff]
    exact ⟨by simpa [Sym2.mk_isDiag_iff] using hnd, hend u (by simp), hend v (by simp)⟩

/-- Boundaried graph induced on `(V, E)` with boundary `X` and `X`-edges removed. -/
def mkLeafBG (V X : Finset ℕ) (E : Finset (Sym2 ℕ)) (hXV : X ⊆ V) : BoundariedGraph where
  G :=
    { Adj := fun u v => u ≠ v ∧ u ∈ V ∧ v ∈ V ∧ ¬ (u ∈ X ∧ v ∈ X) ∧ s(u, v) ∈ E
      symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1.symm, h3, h2, fun ⟨hv, hu⟩ => h4 ⟨hu, hv⟩, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩ }
  verts := V
  bnd := X
  bnd_sub := hXV
  no_bnd_edges := fun _ hu _ hv h => h.2.2.2.1 ⟨hu, hv⟩

lemma bgEdgeFinset_mkLeafBG {V X : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hXV : X ⊆ V) (hE : E ⊆ pairFinset V) :
    bgEdgeFinset (mkLeafBG V X E hXV) = E \ pairFinset X := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u ∈ V ∧ v ∈ V
    · rw [mem_bgEdgeFinset_iff huv.1 huv.2, Finset.mem_sdiff, mem_pairFinset_iff]
      simp only [mkLeafBG, huv.1, huv.2, true_and]
      constructor
      · rintro ⟨hne, hnf, he⟩
        exact ⟨he, fun h => hnf h.2⟩
      · rintro ⟨he, hnf⟩
        have hpr := mem_pairFinset_iff.mp (hE he)
        exact ⟨hpr.1, fun h => hnf ⟨hpr.1, h.1, h.2⟩, he⟩
    · constructor
      · intro h
        obtain ⟨himg, _⟩ := Finset.mem_filter.mp h
        obtain ⟨⟨a, b⟩, hab, hsym⟩ := Finset.mem_image.mp himg
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd ⟨ha, hb⟩ huv
        · exact absurd ⟨hb, ha⟩ huv
      · intro h
        have hpr := mem_pairFinset_iff.mp (hE (Finset.mem_sdiff.mp h).1)
        exact absurd ⟨hpr.2.1, hpr.2.2⟩ huv

lemma mkLeafBG_eq_appendixLeafBG {V : Type*} [Fintype V] [DecidableEq V]
    (AT : AnnotatedTD V) (x : V) (H : FinGraph) (hsub : AT.adhesion x ⊆ H.verts) :
    mkLeafBG H.verts (AT.adhesion x) H.edges hsub = appendixLeafBG AT x H hsub := by
  cases H with
  | mk verts edges =>
    simp only [mkLeafBG, appendixLeafBG, FinGraph.toSimpleGraph]
    congr 1; ext u v; tauto

lemma mkLeafBG_eq_prefixLeafBG {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD V} (hAT : AT.IsAnnotatedTD G VG) (x : V) :
    mkLeafBG (AT.bag x) (AT.adhesion x) (AT.edges x) (AT.toRootedTD.adhesion_subset_bag x) =
      prefixLeafBG AT x := by
  simp only [mkLeafBG, prefixLeafBG]
  congr 1; ext u v
  constructor
  · rintro ⟨hne, _, _, hnf, he⟩; exact ⟨hne, hnf, he⟩
  · rintro ⟨hne, hnf, he⟩
    obtain ⟨a, _, b, _, ha, hb, hadj, hsym, htop⟩ := (hAT.2 x s(u, v)).mp he
    have hsp := AT.toRootedTD.topEdgeNode_spec hAT.1 ha hb hadj
    rw [htop] at hsp
    have huv : u ∈ AT.bag x ∧ v ∈ AT.bag x := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hsp.1; exact ⟨hsp.1.2, hsp.1.1⟩]
    exact ⟨hne, huv.1, huv.2, hnf, he⟩

lemma split_eval_scr (pScr tw W : ℕ) :
    let w1 := W + 1
    Assn.block pScr (zetaEvalScrWords tw W) =
      Assn.block pScr (w1 * w1) *
      Assn.block (pScr + w1 * w1) w1 *
      Assn.block (pScr + w1 * w1 + w1) w1 *
      Assn.block (pScr + w1 * w1 + w1 + w1) w1 *
      Assn.block (pScr + w1 * w1 + w1 + w1 + w1) (bkEvalScrWords tw W) := by
  dsimp only
  unfold zetaEvalScrWords
  have h1 : (W + 1) * (W + 1) + 3 * (W + 1) + bkEvalScrWords tw W =
      (((W + 1) * (W + 1) + (W + 1)) + (W + 1) + (W + 1)) + bkEvalScrWords tw W := by wr_omega
  rw [h1, Assn.block_add, Assn.block_add, Assn.block_add, Assn.block_add]
  simp only [← Nat.add_assoc]

lemma split_block_sq (p k w1 : ℕ) (h : k ≤ w1) :
    Assn.block p (w1 * w1) = Assn.block p (k * k) * Assn.block (p + k * k) (w1 * w1 - k * k) := by
  have hle : k * k ≤ w1 * w1 := Nat.mul_le_mul h h
  conv_lhs => rw [show w1 * w1 = k * k + (w1 * w1 - k * k) by wr_omega, Assn.block_add]

lemma unpack_eval_scr (pScr tw W k : ℕ) (hk : k ≤ W + 1) :
    let w1 := W + 1
    Assn.block pScr (zetaEvalScrWords tw W) =
      Assn.block pScr (k * k) * Assn.block (pScr + k * k) (w1 * w1 - k * k) *
      Assn.block (pScr + w1 * w1) w1 *
      Assn.block (pScr + w1 * w1 + w1) w1 *
      Assn.block (pScr + w1 * w1 + w1 + w1) w1 *
      (⨆ initB : List ℕ, ⌜initB.length = bkEvalScrWords tw W⌝ *
        Assn.list (pScr + w1 * w1 + w1 + w1 + w1) initB) := by
  dsimp only
  rw [split_eval_scr pScr tw W, split_block_sq pScr k (W + 1) hk]; rfl

lemma repack_eval_scr (pScr tw W k : ℕ) (hk : k ≤ W + 1)
    {lJ lX lY lZ : List ℕ}
    (hJ : lJ.length = k * k) (hX : lX.length = W + 1)
    (hY : lY.length = W + 1) (hZ : lZ.length = W + 1) :
    let w1 := W + 1
    Assn.list pScr lJ * Assn.block (pScr + k * k) (w1 * w1 - k * k) *
      Assn.list (pScr + w1 * w1) lX *
      Assn.list (pScr + w1 * w1 + w1) lY *
      Assn.list (pScr + w1 * w1 + w1 + w1) lZ *
      Assn.block (pScr + w1 * w1 + w1 + w1 + w1) (bkEvalScrWords tw W) ≤
    Assn.block pScr (zetaEvalScrWords tw W) := by
  dsimp only
  rw [split_eval_scr pScr tw W, split_block_sq pScr k (W + 1) hk]
  have h1 := Assn.list_le_block (a := pScr) hJ
  have h2 := Assn.list_le_block (a := pScr + (W + 1) * (W + 1)) hX
  have h3 := Assn.list_le_block (a := pScr + (W + 1) * (W + 1) + (W + 1)) hY
  have h4 := Assn.list_le_block (a := pScr + (W + 1) * (W + 1) + (W + 1) + (W + 1)) hZ
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h1 le_rfl) h2) h3) h4) le_rfl

lemma bkEvalScrWords_pos (tw W : ℕ) : 0 < bkEvalScrWords tw W := by
  unfold bkEvalScrWords bkStateWords; wr_omega

lemma bkEvalCost_mono {tw W b1 b2 l1 l1' l2 l2' : ℕ}
    (hb : b1 ≤ b2) (h1 : l1 ≤ l1') (h2 : l2 ≤ l2') :
    bkEvalCost tw W b1 l1 l2 ≤ bkEvalCost tw W b2 l1' l2' := by
  unfold bkEvalCost bkEnumSizeCost bkEnumStepCost bkCheckCandCost bkCheckYZCost bkCheckZCost bkCheckZStepCost
  dsimp only
  gcongr

/-- Uniform upper bound on the cost of one `zetaEval*` candidate evaluation (`O_{tw,W,ell}(1)`). -/
def zetaEvalCost (tw W ell : ℕ) : ℕ :=
  (ell + 1) * (ell + 1) + (W + 1) * (W + 2) * (W + 2) + bkEvalCost tw W (W + 1) 1 1 + 1

end ZetaEvalMath

/-! ## Section 1b: `zetaCopySubAdj` (Zero-Aliasing Same-Vertex-Set Projection, `O(k² + 1)`) -/

section ZetaCopySubAdj

/-- Pure model of `zetaCopySubAdj`: copies active `k × k` prefix of `Rsrc` into `R0`, skipping
diagonal entries and (when `useForb = true`) pairs where `forbList[r] = 1 ∧ forbList[c] = 1`. -/
def copySubAdjRowRel (Rsrc R0 : ℕ → ℕ → Bool) (forbList : List ℕ) (useForb : Bool) (r lim : ℕ)
    (i j : ℕ) : Bool :=
  if i = r ∧ j < lim ∧ j ≠ r ∧ Rsrc r j = true ∧
      (useForb = false ∨ ¬ (forbList.getD r 0 = 1 ∧ forbList.getD j 0 = 1))
  then true else R0 i j

def copySubAdjMatRel (Rsrc R0 : ℕ → ℕ → Bool) (forbList : List ℕ) (useForb : Bool) (k rLim : ℕ)
    (i j : ℕ) : Bool :=
  if i < rLim ∧ j < k ∧ j ≠ i ∧ Rsrc i j = true ∧
      (useForb = false ∨ ¬ (forbList.getD i 0 = 1 ∧ forbList.getD j 0 = 1))
  then true else R0 i j

lemma copySubAdjMatRel_zero (Rsrc R0 : ℕ → ℕ → Bool) (forbList : List ℕ) (useForb : Bool) (k : ℕ) :
    copySubAdjMatRel Rsrc R0 forbList useForb k 0 = R0 := by
  funext i j; simp [copySubAdjMatRel]

lemma copySubAdjRowRel_zero (Rsrc R0 : ℕ → ℕ → Bool) (forbList : List ℕ) (useForb : Bool) (r : ℕ) :
    copySubAdjRowRel Rsrc R0 forbList useForb r 0 = R0 := by
  funext i j; simp [copySubAdjRowRel]

lemma copySubAdjMatRel_succ (Rsrc R0 : ℕ → ℕ → Bool) (forbList : List ℕ) (useForb : Bool) (k r : ℕ) :
    copySubAdjRowRel Rsrc (copySubAdjMatRel Rsrc R0 forbList useForb k r) forbList useForb r k =
      copySubAdjMatRel Rsrc R0 forbList useForb k (r + 1) := by
  funext i j
  unfold copySubAdjRowRel copySubAdjMatRel
  by_cases hir : i = r
  · subst hir
    simp only [true_and, Nat.lt_irrefl, false_and, ↓reduceIte, show i < i + 1 by wr_omega]
  · have hlt_iff : i < r + 1 ↔ i < r := by wr_omega
    simp [hir, hlt_iff]

lemma copySubAdjMatRel_edgeRel_eq {V Forb : Finset ℕ} {E : Finset (Sym2 ℕ)}
    {forbList : List ℕ} (useForb : Bool)
    (hforb : useForb = true → V.card ≤ forbList.length ∧
      ∀ i < V.card, forbList.getD i 0 = if (V.sort (· ≤ ·)).getD i 0 ∈ Forb then 1 else 0) :
    encodeBoolMat V.card (copySubAdjMatRel (edgeRel V E) (fun _ _ => false) forbList useForb V.card V.card) =
      encodeBndAdj V (if useForb then E \ pairFinset Forb else E) := by
  rw [encodeBndAdj_eq_edgeRel]
  apply encodeBoolMat_congr
  intro i hi j hj
  unfold copySubAdjMatRel edgeRel
  have hvd_len : (V.sort (· ≤ ·)).length = V.card := Finset.length_sort _
  have hne_iff : i ≠ j ↔ (V.sort (· ≤ ·)).getD i 0 ≠ (V.sort (· ≤ ·)).getD j 0 := by
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    exact not_congr (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).symm
  cases useForb
  · simp only [Bool.false_eq_true, ↓reduceIte, hi, hj, true_and, true_or, and_true,
      decide_eq_true_eq, not_and]
    by_cases hne : i ≠ j
    · simp [hne, hne.symm]
    · simp [hne]
  · obtain ⟨_, hfi⟩ := hforb rfl
    simp only [↓reduceIte, Bool.true_eq_false, false_or, hi, hj, true_and,
      Finset.mem_sdiff, mem_pairFinset_iff, hfi i hi, hfi j hj]
    wr_set ui := (V.sort (· ≤ ·)).getD i 0
    wr_set vj := (V.sort (· ≤ ·)).getD j 0
    by_cases hne : i ≠ j
    · by_cases he : s(ui, vj) ∈ E
      · by_cases hfi' : ui ∈ Forb <;> by_cases hfj' : vj ∈ Forb <;>
          simp [hne, hne.symm, he, hfi', hfj', hne_iff.mp hne]
      · simp [hne, hne.symm, he]
    · simp [hne, Ne.symm]

/-- Row helper for `zetaCopySubAdj`: projects row `r` (`c = 0..k-1`) of `pAdjSrc` (stride `Msrc`)
into row `r` of `pAdjDst` (stride `k`), skipping `c = r` and forbidden pairs. -/
wram_def zetaCopySubAdjRow (readForbP : ℕ) (pAdjSrc, Msrc, k, pAdjDst, pForb, useForb, r) {
  fr := readForbP(pForb, useForb, r)
  c := 0
  while c < k {
    if c == r {
      _skip := 0
    } else {
      e := mem[pAdjSrc + r * Msrc + c]
      if e == 1 {
        fc := readForbP(pForb, useForb, c)
        prod := fr * fc
        if prod == 0 {
          mem[pAdjDst + r * k + c] := 1
        }
      }
    }
    c := c + 1
  }
  return 0
}

/-- Copies the `k × k` active prefix of `pAdjSrc` (stride `Msrc`) into `pAdjDst` (stride `k`),
optionally removing forbidden pairs (`O(k² + 1)`, zero aliasing with vertex arrays). -/
wram_def zetaCopySubAdj (rowP : ℕ) (pAdjSrc, Msrc, k, pAdjDst, pForb, useForb) {
  r := 0
  while r < k {
    _x := rowP(pAdjSrc, Msrc, k, pAdjDst, pForb, useForb, r)
    r := r + 1
  }
  return 0
}

structure ZetaCopySubAdjRowIn where
  Msrc : ℕ
  k : ℕ
  useForb : Bool
  forbList : List ℕ
  Rsrc : ℕ → ℕ → Bool
  R0 : ℕ → ℕ → Bool
  r : ℕ

def zetaCopySubAdjRowSpec (ws : ℕ) : Spec ZetaCopySubAdjRowIn where
  pre := fun d args =>
    ⨆ (pAdjSrc : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pAdjSrc, d.Msrc, d.k, pAdjDst, pForb, if d.useForb then 1 else 0, d.r] ∧
        d.k ≤ d.Msrc ∧ d.r < d.k ∧
        (d.useForb = true → d.k ≤ d.forbList.length ∧ ∀ i < d.k, d.forbList.getD i 0 ≤ 1) ∧
        d.Msrc * d.Msrc + d.forbList.length + 64 < 2 ^ ws⌝ *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pAdjDst (encodeBoolMat d.k d.R0) *
      Assn.list pForb d.forbList
  post := fun d args _ =>
    ⨆ (pAdjSrc : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pAdjSrc, d.Msrc, d.k, pAdjDst, pForb, if d.useForb then 1 else 0, d.r]⌝ *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r d.k)) *
      Assn.list pForb d.forbList

theorem zetaCopySubAdjRow_meets {ws : ℕ} {prog : Program} {f readForbP : ℕ}
    (hf : prog.procs[f]? = some (zetaCopySubAdjRow readForbP))
    (hrf : Meets ws prog readForbP ((zetaReadForbSpec ws).withCost fun _ _ => 30)) :
    Meets ws prog f ((zetaCopySubAdjRowSpec ws).withCost fun d _ => d.k * 120 + 80) := by
  sep_enter d with hkM hrk hforb hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hk2_le : d.k * d.k ≤ d.Msrc * d.Msrc := Nat.mul_le_mul hkM hkM
  have hM_le_M2 : d.Msrc ≤ d.Msrc * d.Msrc := Nat.le_mul_self d.Msrc
  have hpSrc_end : pAdjSrc + d.Msrc * d.Msrc ≤ 2 ^ ws := by
    have hpos : 0 < d.Msrc * d.Msrc := Nat.mul_pos (by wr_omega) (by wr_omega)
    have h := hwords (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact hpos))
    rwa [encodeBoolMat_length] at h
  have hpDst_end : pAdjDst + d.k * d.k ≤ 2 ^ ws := by
    have hpos : 0 < d.k * d.k := Nat.mul_pos (by wr_omega) (by wr_omega)
    have h := hwords_2 (List.ne_nil_of_length_pos (by rw [encodeBoolMat_length]; exact hpos))
    rwa [encodeBoolMat_length] at h
  have hfr_le : (if d.useForb then d.forbList.getD d.r 0 else 0) ≤ 1 := by
    cases hu : d.useForb
    · simp
    · simp only [↓reduceIte]; exact (hforb hu).2 d.r hrk
  have hr_forb : d.useForb = true → d.r < d.forbList.length := fun h => lt_of_lt_of_le hrk (hforb h).1
  have hsrc_len : (encodeBoolMat d.Msrc d.Rsrc).length = d.Msrc * d.Msrc := encodeBoolMat_length _ _
  sep_apply (show Assn.list pAdjDst (encodeBoolMat d.k d.R0) =
    Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r 0)) from by
    rw [copySubAdjRowRel_zero])
  sep_step from (d.forbList, d.useForb, d.r) -- readForbP
  subst hfr
  sep_step -- c := 0
  wr_set frV := if d.useForb then d.forbList.getD d.r 0 else 0
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pAdjSrc, d.Msrc, d.k, pAdjDst, pForb, if d.useForb then 1 else 0, d.r,
        frV, st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2],
      st.1 ≤ d.k,
      (d.k - st.1) * 120 + 16,
      [Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc),
       Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r st.1)),
       Assn.list pForb d.forbList]⟩ : SInv))
    (fun st => d.k - st.1)
    from (0, 0, 0, 0, 0) with st
  · rcases st with ⟨c, s0, e0, fc0, p0⟩; dsimp only at hinv hcond ⊢
    have hc_lt : c < d.k := by wr_omega
    have hc_forb : d.useForb = true → c < d.forbList.length := fun h => lt_of_lt_of_le hc_lt (hforb h).1
    have hdst_len : (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c)).length = d.k * d.k :=
      encodeBoolMat_length _ _
    have hstep_split : ((d.k : ℤ) - (c : ℤ)) * 120 = ((d.k : ℤ) - ((c + 1 : ℕ) : ℤ)) * 120 + 120 := by
      push_cast; ring
    have hrM_lt : d.r * d.Msrc + c < d.Msrc * d.Msrc := by
      have : (d.r + 1) * d.Msrc ≤ d.Msrc * d.Msrc := Nat.mul_le_mul_right d.Msrc (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hrk_lt : d.r * d.k + c < d.k * d.k := by
      have : (d.r + 1) * d.k ≤ d.k * d.k := Nat.mul_le_mul_right d.k (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    sep_step -- if c == r
    · have hrel_unch : copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c =
          copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1) := by
        funext i j; unfold copySubAdjRowRel
        by_cases hj : j = c
        · subst hj; simp [hcond_1]
        · have : j < c + 1 ↔ j < c := by wr_omega
          simp [this]
      sep_step -- _skip := 0
      sep_apply (show Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c)) =
        Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1))) from
        congrArg _ (congrArg _ hrel_unch))
      sep_step -- c := c + 1
    · have hcr_ne : c ≠ d.r := hcond_1
      have hsrc_get : (encodeBoolMat d.Msrc d.Rsrc)[d.r * d.Msrc + c]'(by rw [encodeBoolMat_length]; exact hrM_lt) =
          if d.Rsrc d.r c then 1 else 0 := encodeBoolMat_getElem (by wr_omega) (by wr_omega) d.Rsrc
      sep_step -- seq
      sep_step -- e := mem[pAdjSrc + r * Msrc + c]
      rw [hsrc_get] at he; subst he
      sep_step -- if e == 1
      · have hRrc : d.Rsrc d.r c = true := by cases h : d.Rsrc d.r c <;> simp [h] at hcond_2 ⊢
        have hfc_le : (if d.useForb then d.forbList.getD c 0 else 0) ≤ 1 := by
          cases hu : d.useForb
          · simp
          · simp only [↓reduceIte]; exact (hforb hu).2 c hc_lt
        sep_step -- seq
        sep_step from (d.forbList, d.useForb, c) -- readForbP
        subst hfc
        have hprod_ws : frV * (if d.useForb then d.forbList.getD c 0 else 0) < 2 ^ ws := by
          have : frV * (if d.useForb then d.forbList.getD c 0 else 0) ≤ 1 := Nat.mul_le_mul hfr_le hfc_le
          wr_omega
        sep_step -- seq
        sep_step -- prod := fr * fc
        subst hprod
        sep_step -- if prod == 0
        · have hok : d.useForb = false ∨ ¬ (d.forbList.getD d.r 0 = 1 ∧ d.forbList.getD c 0 = 1) := by
            cases hu : d.useForb
            · exact Or.inl rfl
            · right; rintro ⟨h1, h2⟩; dsimp only [frV] at hcond_3; simp only [hu, ↓reduceIte, h1, h2] at hcond_3; wr_omega
          have hset : (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c)).set (d.r * d.k + c) 1 =
              encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1)) := by
            have h1 := encodeBoolMat_set hrk hc_lt (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c) true
            simpa only [↓reduceIte] using h1.trans (encodeBoolMat_congr fun i _ j _ => by
              unfold copySubAdjRowRel
              by_cases hij : i = d.r ∧ j = c
              · rcases hij with ⟨rfl, rfl⟩
                simp only [and_self, true_and, and_true, Nat.lt_succ_self, hRrc, hok, ↓reduceIte]
                exact (ite_eq_left_iff.mpr fun h => absurd hcr_ne h).symm
              · by_cases hi : i = d.r
                · subst hi
                  have hne_jc : j ≠ c := fun h => hij ⟨rfl, h⟩
                  have hlt_iff : j < c + 1 ↔ j < c := by wr_omega
                  simp [hne_jc, hlt_iff]
                · simp [hi])
          sep_step -- mem[pAdjDst + r * k + c] := 1
          sep_apply (show Assn.list pAdjDst ((encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c)).set (d.r * d.k + c) 1) =
            Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1))) from
            congrArg _ hset)
          sep_step -- c := c + 1
        · have hbad : ¬ (d.useForb = false ∨ ¬ (d.forbList.getD d.r 0 = 1 ∧ d.forbList.getD c 0 = 1)) := by
            cases hu : d.useForb
            · dsimp only [frV] at hcond_3; simp [hu] at hcond_3
            · dsimp only [frV] at hcond_3; simp only [hu, ↓reduceIte] at hcond_3
              have h1 : d.forbList.getD d.r 0 ≤ 1 := (hforb hu).2 d.r hrk
              have h2 : d.forbList.getD c 0 ≤ 1 := (hforb hu).2 c hc_lt
              have hne1 : d.forbList.getD d.r 0 ≠ 0 := fun h => hcond_3 (by rw [h]; simp)
              have hne2 : d.forbList.getD c 0 ≠ 0 := fun h => hcond_3 (by rw [h]; simp)
              have h11 : d.forbList.getD d.r 0 = 1 ∧ d.forbList.getD c 0 = 1 := by wr_omega
              rintro (h | h)
              · cases h
              · exact h h11
          have hrel_unch : copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c =
              copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1) := by
            funext i j; unfold copySubAdjRowRel
            by_cases hij : i = d.r ∧ j = c
            · rcases hij with ⟨rfl, rfl⟩
              simp only [Nat.lt_succ_self, hbad, and_false, ↓reduceIte, Nat.lt_irrefl]
            · by_cases hi : i = d.r
              · subst hi
                have hne_jc : j ≠ c := fun h => hij ⟨rfl, h⟩
                have hlt_iff : j < c + 1 ↔ j < c := by wr_omega
                simp [hlt_iff]
              · simp [hi]
          sep_step -- skip
          sep_apply (show Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c)) =
            Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1))) from
            congrArg _ (congrArg _ hrel_unch))
          sep_step -- c := c + 1
      · have hRrc : d.Rsrc d.r c = false := by cases h : d.Rsrc d.r c <;> simp [h] at hcond_2 ⊢
        have hrel_unch : copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c =
            copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1) := by
          funext i j; unfold copySubAdjRowRel
          by_cases hij : i = d.r ∧ j = c
          · rcases hij with ⟨rfl, rfl⟩; simp [hRrc]
          · by_cases hi : i = d.r
            · subst hi
              have hne_jc : j ≠ c := fun h => hij ⟨rfl, h⟩
              have hlt_iff : j < c + 1 ↔ j < c := by wr_omega
              simp [hlt_iff]
            · simp [hi]
        sep_step -- skip
        sep_apply (show Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r c)) =
          Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc d.R0 d.forbList d.useForb d.r (c + 1))) from
          congrArg _ (congrArg _ hrel_unch))
        sep_step -- c := c + 1
  · rcases st with ⟨c, s0, e0, fc0, p0⟩; dsimp only at hinv hcond ⊢
    have hc_eq : c = d.k := by wr_omega
    subst hc_eq
    sep_step -- return 0

structure ZetaCopySubAdjIn where
  Msrc : ℕ
  k : ℕ
  useForb : Bool
  forbList : List ℕ
  Rsrc : ℕ → ℕ → Bool
  R0 : ℕ → ℕ → Bool

def zetaCopySubAdjSpec (ws : ℕ) : Spec ZetaCopySubAdjIn where
  pre := fun d args =>
    ⨆ (pAdjSrc : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pAdjSrc, d.Msrc, d.k, pAdjDst, pForb, if d.useForb then 1 else 0] ∧
        d.k ≤ d.Msrc ∧
        (d.useForb = true → d.k ≤ d.forbList.length ∧ ∀ i < d.k, d.forbList.getD i 0 ≤ 1) ∧
        d.Msrc * d.Msrc + d.forbList.length + 64 < 2 ^ ws⌝ *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pAdjDst (encodeBoolMat d.k d.R0) *
      Assn.list pForb d.forbList
  post := fun d args _ =>
    ⨆ (pAdjSrc : ℕ) (pAdjDst : ℕ) (pForb : ℕ),
      ⌜args = [pAdjSrc, d.Msrc, d.k, pAdjDst, pForb, if d.useForb then 1 else 0]⌝ *
      Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc) *
      Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjMatRel d.Rsrc d.R0 d.forbList d.useForb d.k d.k)) *
      Assn.list pForb d.forbList

theorem zetaCopySubAdj_meets {ws : ℕ} {prog : Program} {f rowP : ℕ}
    (hf : prog.procs[f]? = some (zetaCopySubAdj rowP))
    (hrow : Meets ws prog rowP ((zetaCopySubAdjRowSpec ws).withCost fun d _ => d.k * 120 + 80)) :
    Meets ws prog f ((zetaCopySubAdjSpec ws).withCost fun d _ => d.k * (d.k * 120 + 130) + 40) := by
  sep_enter d with hkM hforb hws
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  sep_apply (show Assn.list pAdjDst (encodeBoolMat d.k d.R0) =
    Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjMatRel d.Rsrc d.R0 d.forbList d.useForb d.k 0)) from by
    rw [copySubAdjMatRel_zero])
  sep_step -- r := 0
  wr_set stepC := d.k * 120 + 130
  sep_while (fun st : ℕ × ℕ =>
    (⟨[pAdjSrc, d.Msrc, d.k, pAdjDst, pForb, if d.useForb then 1 else 0, st.1, st.2],
      st.1 ≤ d.k,
      (d.k - st.1) * stepC + 16,
      [Assn.list pAdjSrc (encodeBoolMat d.Msrc d.Rsrc),
       Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjMatRel d.Rsrc d.R0 d.forbList d.useForb d.k st.1)),
       Assn.list pForb d.forbList]⟩ : SInv))
    (fun st => d.k - st.1)
    from (0, 0) with st
  · rcases st with ⟨r, x0⟩; dsimp only at hinv hcond ⊢
    have hr_lt : r < d.k := by wr_omega
    have hstep_split : ((d.k : ℤ) - (r : ℤ)) * (stepC : ℤ) =
        ((d.k : ℤ) - ((r + 1 : ℕ) : ℤ)) * (stepC : ℤ) + (stepC : ℤ) := by
      push_cast; ring
    have hcr_r : d.k * 120 + 80 + 50 = stepC := rfl
    sep_step from (⟨d.Msrc, d.k, d.useForb, d.forbList, d.Rsrc,
      copySubAdjMatRel d.Rsrc d.R0 d.forbList d.useForb d.k r, r⟩ : ZetaCopySubAdjRowIn)
    sep_apply (show Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjRowRel d.Rsrc
        (copySubAdjMatRel d.Rsrc d.R0 d.forbList d.useForb d.k r) d.forbList d.useForb r d.k)) =
      Assn.list pAdjDst (encodeBoolMat d.k (copySubAdjMatRel d.Rsrc d.R0 d.forbList d.useForb d.k (r + 1))) from by
      rw [copySubAdjMatRel_succ])
    sep_step -- r := r + 1
  · rcases st with ⟨r, x0⟩; dsimp only at hinv hcond ⊢
    have hr_eq : r = d.k := by wr_omega
    subst hr_eq
    sep_step -- return 0

end ZetaCopySubAdj

/-! ## Section 2: `zetaPrepApp` & `zetaEvalAppOne` (Appendix Representative Evaluation) -/

section ZetaEvalAppOne

/-- Matrix & indicator preparation for `zetaEvalAppOne`: populates `pWOut`, `pJ`, `pSubX`, `pSub0`, `pSub1`. -/
wram_def zetaPrepApp (fillP subIndP addAdjP copySubP : ℕ)
    (W, ell, pV, kV, pAdjH, M, pAdhX, kX, pWOut, pJ, pSubX, pSub0, pSub1) {
  B := ell + 1
  w1 := W + 1
  _f0 := fillP(pWOut, B * B, 0)
  _f1 := fillP(pJ, kV * kV, 0)
  _s0 := fillP(pSub0, w1, 0)
  _s1 := fillP(pSub1, w1, 0)
  _sx := subIndP(W, pV, kV, pAdhX, kX, pSubX)
  _aW := addAdjP(pV, kV, pAdjH, M, pAdhX, kX, pWOut, B, pSubX, 0)
  _aJ := copySubP(pAdjH, M, kV, pJ, pSubX, 1)
  return 0
}

structure ZetaPrepAppIn where
  W : ℕ
  ell : ℕ
  M : ℕ
  H : FinGraph
  X : Finset ℕ

noncomputable def zetaPrepAppSpec (ws : ℕ) : Spec ZetaPrepAppIn where
  pre := fun d args =>
    ⨆ (pV : ℕ) (pAdjH : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSub0 : ℕ) (pSub1 : ℕ),
      let B := d.ell + 1
      let w1 := d.W + 1
      ⌜args = [d.W, d.ell, pV, d.H.verts.card, pAdjH, d.M, pAdhX, d.X.card, pWOut, pJ, pSubX, pSub0, pSub1] ∧
        d.H.IsCanonical ∧ d.X ⊆ d.H.verts ∧
        d.H.verts.card ≤ w1 ∧ d.H.verts.card ≤ d.M ∧ d.X.card ≤ B ∧
        w1 * w1 + 3 * w1 + d.M * d.M + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pV (d.H.verts.sort (· ≤ ·)) *
      Assn.list pAdjH (encodeClAdj d.M d.H) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pJ (d.H.verts.card * d.H.verts.card) *
      Assn.block pSubX w1 * Assn.block pSub0 w1 * Assn.block pSub1 w1
  post := fun d args _ =>
    ⨆ (pV : ℕ) (pAdjH : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSub0 : ℕ) (pSub1 : ℕ),
      let B := d.ell + 1
      ⌜args = [d.W, d.ell, pV, d.H.verts.card, pAdjH, d.M, pAdhX, d.X.card, pWOut, pJ, pSubX, pSub0, pSub1]⌝ *
      Assn.list pV (d.H.verts.sort (· ≤ ·)) *
      Assn.list pAdjH (encodeClAdj d.M d.H) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, d.H.edges ∩ pairFinset d.X⟩) *
      Assn.list pJ (encodeBndAdj d.H.verts (d.H.edges \ pairFinset d.X)) *
      Assn.list pSubX (subIndicator d.W d.H.verts d.X) *
      Assn.list pSub0 (subIndicator d.W d.H.verts ∅) *
      Assn.list pSub1 (subIndicator d.W d.H.verts ∅)

theorem zetaPrepApp_meets {ws : ℕ} {prog : Program} {f fillP subIndP addAdjP copySubP : ℕ}
    {Kfill Ksub Kadd : ℕ}
    (hf : prog.procs[f]? = some (zetaPrepApp fillP subIndP addAdjP copySubP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1)))
    (hsub : Meets ws prog subIndP ((zetaSubIndSpec ws).withCost fun (W, B, S) _ =>
      Ksub * (W + B.card * (S.card + 1) + 1)))
    (hadd : Meets ws prog addAdjP ((zetaAddAdjMatSpec ws).withCost fun d _ =>
      Kadd * (d.Vsrc.card * (d.Vsrc.card + 1) * (d.Vdst.card + 1) + 1)))
    (hcpy : Meets ws prog copySubP ((zetaCopySubAdjSpec ws).withCost fun d _ => d.k * (d.k * 120 + 130) + 40)) :
    Meets ws prog f ((zetaPrepAppSpec ws).withCost fun d _ =>
      Kfill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + 2 * (d.W + 1) + 4) +
      Ksub * (d.W + (d.W + 1) * (d.W + 2) + 1) +
      Kadd * ((d.W + 1) * (d.W + 2) * (d.W + 2) + 1) +
      (d.W + 1) * ((d.W + 1) * 120 + 130) + 180) := by
  sep_enter d with hcan hXV hVW hVM hXB hws
  wr_set B := d.ell + 1
  wr_set w1 := d.W + 1
  wr_set kV := d.H.verts.card
  have hEsub : d.H.edges ⊆ pairFinset d.H.verts := finGraph_edges_sub_pairFinset hcan
  sep_apply (show Assn.block pWOut (B * B) = ⨆ initW : List ℕ, ⌜initW.length = B * B⌝ * Assn.list pWOut initW from rfl)
  sep_apply (show Assn.block pJ (kV * kV) = ⨆ initJ : List ℕ, ⌜initJ.length = kV * kV⌝ * Assn.list pJ initJ from rfl)
  sep_apply (show Assn.block pSub0 w1 = ⨆ init0 : List ℕ, ⌜init0.length = w1⌝ * Assn.list pSub0 init0 from rfl)
  sep_apply (show Assn.block pSub1 w1 = ⨆ init1 : List ℕ, ⌜init1.length = w1⌝ * Assn.list pSub1 init1 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hBB_ws : (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by dsimp only [B] at hws; wr_omega
  have hw1_le_w1w1 : w1 ≤ w1 * w1 := Nat.le_mul_self w1
  have hkV2_le : kV * kV ≤ w1 * w1 := Nat.mul_le_mul hVW hVW
  sep_step -- B := ell + 1
  have hB_eq : B_1 = B := hB_1; subst B_1
  sep_step -- w1 := W + 1
  have hw1_eq : w1_1 = w1 := hw1_1; subst w1_1
  sep_step from (initW, 0) -- fillP pWOut
  sep_step from (initJ, 0) -- fillP pJ
  sep_step from (init0, 0) -- fillP pSub0
  sep_step from (init1, 0) -- fillP pSub1
  sep_step from (d.W, d.H.verts, d.X) -- subIndP
  sep_apply (show Assn.list pAdjH (encodeClAdj d.M d.H) =
    Assn.list pAdjH (encodeBoolMat d.M (edgeRel d.H.verts d.H.edges)) from
    congrArg _ (encodeClAdj_eq_edgeRel hVM))
  sep_apply (show Assn.list pWOut (List.replicate initW.length 0) =
    Assn.list pWOut (encodeBoolMat B (edgeRel d.X ∅)) from by
    rw [‹initW.length = B * B›, edgeRel_empty, encodeBoolMat_false])
  sep_apply (show Assn.list pJ (List.replicate initJ.length 0) =
    Assn.list pJ (encodeBoolMat kV (fun _ _ => false)) from by
    rw [‹initJ.length = kV * kV›, encodeBoolMat_false])
  have hpreW : ZetaAddAdjPre ws d.H.verts d.X ∅ d.H.edges d.M B false
      (subIndicator d.W d.H.verts d.X) (edgeRel d.H.verts d.H.edges) := by
    refine ⟨hVM, hXB, edgeRel_src_ok _ _, (fun h => by cases h), ?_⟩
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.H.verts, d.X, ∅, d.H.edges, d.M, B, false,
    subIndicator d.W d.H.verts d.X, edgeRel d.H.verts d.H.edges, edgeRel d.X ∅⟩ : ZetaAddAdjMatIn)
  have hforb_ok : (true = true) → kV ≤ (subIndicator d.W d.H.verts d.X).length ∧
      ∀ i < kV, (subIndicator d.W d.H.verts d.X).getD i 0 ≤ 1 := fun _ => by
    obtain ⟨hl, hg⟩ := subIndicator_forb_ok (X := d.X) hVW
    refine ⟨hl, fun i hi => ?_⟩
    rw [hg i hi]; split_ifs <;> wr_omega
  have hws_cpy : d.M * d.M + (subIndicator d.W d.H.verts d.X).length + 64 < 2 ^ ws := by
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨d.M, kV, true, subIndicator d.W d.H.verts d.X,
    edgeRel d.H.verts d.H.edges, fun _ _ => false⟩ : ZetaCopySubAdjIn)
  sep_apply (show Assn.list pAdjH (encodeBoolMat d.M (edgeRel d.H.verts d.H.edges)) =
    Assn.list pAdjH (encodeClAdj d.M d.H) from (congrArg _ (encodeClAdj_eq_edgeRel hVM)).symm)
  have hW_eq : encodeBoolMat B (addAdjMatRel d.H.verts d.X ∅ d.H.edges false (edgeRel d.X ∅) kV) =
      encodeClAdj B ⟨d.X, d.H.edges ∩ pairFinset d.X⟩ := by
    rw [addAdjMatRel_edgeRel_eq hEsub false B]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.empty_union]
    exact (encodeClAdj_eq_edgeRel (M := B) (H := ⟨d.X, d.H.edges ∩ pairFinset d.X⟩) hXB).symm
  have hJ_eq : encodeBoolMat kV (copySubAdjMatRel (edgeRel d.H.verts d.H.edges) (fun _ _ => false)
        (subIndicator d.W d.H.verts d.X) true kV kV) =
      encodeBndAdj d.H.verts (d.H.edges \ pairFinset d.X) := by
    have := copySubAdjMatRel_edgeRel_eq (V := d.H.verts) (Forb := d.X) (E := d.H.edges)
      (forbList := subIndicator d.W d.H.verts d.X) true (fun _ => subIndicator_forb_ok hVW)
    simpa only [↓reduceIte] using this
  sep_apply (show Assn.list pWOut (encodeBoolMat B (addAdjMatRel d.H.verts d.X ∅ d.H.edges false (edgeRel d.X ∅) kV)) =
    Assn.list pWOut (encodeClAdj B ⟨d.X, d.H.edges ∩ pairFinset d.X⟩) from congrArg _ hW_eq)
  sep_apply (show Assn.list pJ (encodeBoolMat kV (copySubAdjMatRel (edgeRel d.H.verts d.H.edges) (fun _ _ => false)
        (subIndicator d.W d.H.verts d.X) true kV kV)) =
    Assn.list pJ (encodeBndAdj d.H.verts (d.H.edges \ pairFinset d.X)) from congrArg _ hJ_eq)
  sep_apply (show Assn.list pSub0 (List.replicate init0.length 0) =
    Assn.list pSub0 (subIndicator d.W d.H.verts ∅) from by rw [‹init0.length = w1›, subIndicator_empty])
  sep_apply (show Assn.list pSub1 (List.replicate init1.length 0) =
    Assn.list pSub1 (subIndicator d.W d.H.verts ∅) from by rw [‹init1.length = w1›, subIndicator_empty])
  have hcost_ok :
      Kfill * (initW.length + 1) + Kfill * (initJ.length + 1) +
        Kfill * (init0.length + 1) + Kfill * (init1.length + 1) +
        Ksub * (d.W + d.H.verts.card * (d.X.card + 1) + 1) +
        Kadd * (d.H.verts.card * (d.H.verts.card + 1) * (d.X.card + 1) + 1) +
        (kV * (kV * 120 + 130) + 40) ≤
      Kfill * (B * B + w1 * w1 + 2 * w1 + 4) +
        Ksub * (d.W + w1 * (d.W + 2) + 1) +
        Kadd * (w1 * (d.W + 2) * (d.W + 2) + 1) +
        w1 * (w1 * 120 + 130) + 40 := by
    rw [‹initW.length = B * B›, ‹initJ.length = kV * kV›, ‹init0.length = w1›, ‹init1.length = w1›]
    change Kfill * (B * B + 1) + Kfill * (kV * kV + 1) + Kfill * (w1 + 1) + Kfill * (w1 + 1) +
        Ksub * (d.W + kV * (d.X.card + 1) + 1) + Kadd * (kV * (kV + 1) * (d.X.card + 1) + 1) +
        (kV * (kV * 120 + 130) + 40) ≤ _
    have hX_le : d.X.card ≤ kV := Finset.card_le_card hXV
    have hf1 : Kfill * (B * B + 1) + Kfill * (kV * kV + 1) + Kfill * (w1 + 1) + Kfill * (w1 + 1) ≤
        Kfill * (B * B + w1 * w1 + 2 * w1 + 4) := by
      have : (B * B + 1) + (kV * kV + 1) + (w1 + 1) + (w1 + 1) ≤ B * B + w1 * w1 + 2 * w1 + 4 := by wr_omega
      have hmul := Nat.mul_le_mul_left Kfill this
      have hring : Kfill * ((B * B + 1) + (kV * kV + 1) + (w1 + 1) + (w1 + 1)) =
          Kfill * (B * B + 1) + Kfill * (kV * kV + 1) + Kfill * (w1 + 1) + Kfill * (w1 + 1) := by ring
      wr_omega
    have hs1 : Ksub * (d.W + kV * (d.X.card + 1) + 1) ≤ Ksub * (d.W + w1 * (d.W + 2) + 1) :=
      Nat.mul_le_mul_left Ksub (by have := Nat.mul_le_mul hVW (show d.X.card + 1 ≤ d.W + 2 by wr_omega); wr_omega)
    have hkv1 : kV * (kV + 1) ≤ w1 * (d.W + 2) := Nat.mul_le_mul hVW (by wr_omega)
    have ha1 : Kadd * (kV * (kV + 1) * (d.X.card + 1) + 1) ≤ Kadd * (w1 * (d.W + 2) * (d.W + 2) + 1) :=
      Nat.mul_le_mul_left Kadd (Nat.add_le_add_right (Nat.mul_le_mul hkv1 (by wr_omega)) 1)
    have hcp : kV * (kV * 120 + 130) ≤ w1 * (w1 * 120 + 130) :=
      Nat.mul_le_mul hVW (by wr_omega)
    wr_omega
  sep_step -- return 0

/-- Evaluates one appendix representative `(pV, kV, pAdjH)` (stride `M`) at an appendix node with
adhesion `(pAdhX, kX)`: writes `W_out = H.edges ∩ pairFinset X` to `pWOut` (stride `ell + 1`) and
calls `bkEval(arity = 0)` on `mkLeafBG H.verts X H.edges` into `pQOut`, returning `lenQ`. -/
wram_def zetaEvalAppOne (prepP bkEvalP : ℕ)
    (tw, W, ell, pV, kV, pAdjH, M, pAdhX, kX, pWOut, pQOut, pScr) {
  w1 := W + 1
  pJ := pScr
  pSubX := pJ + w1 * w1
  pSub0 := pSubX + w1
  pSub1 := pSub0 + w1
  pBkScr := pSub1 + w1
  _p := prepP(W, ell, pV, kV, pAdjH, M, pAdhX, kX, pWOut, pJ, pSubX, pSub0, pSub1)
  lenQ := bkEvalP(0, tw, W, kV, pJ, pSubX, pSub0, pSub1, 0, 0, 0, 0, pQOut, pBkScr)
  return lenQ
}

structure ZetaEvalAppOneIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  M : ℕ
  H : FinGraph
  X : Finset ℕ
  capOut : ℕ

noncomputable def zetaEvalAppOneSpec (ws : ℕ) : Spec ZetaEvalAppOneIn where
  pre := fun d args =>
    ⨆ (pV : ℕ) (pAdjH : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pV, d.H.verts.card, pAdjH, d.M, pAdhX, d.X.card, pWOut, pQOut, pScr] ∧
        d.H.IsCanonical ∧ d.X ⊆ d.H.verts ∧
        d.H.verts.card ≤ d.W + 1 ∧ d.H.verts.card ≤ d.M ∧ d.X.card ≤ B ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W + d.M * d.M + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pV (d.H.verts.sort (· ≤ ·)) *
      Assn.list pAdjH (encodeClAdj d.M d.H) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)
  post := fun d args lenQ =>
    ⨆ (pV : ℕ) (pAdjH : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ)
      (qsOut : List (BKState d.tw d.W)),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pV, d.H.verts.card, pAdjH, d.M, pAdhX, d.X.card, pWOut, pQOut, pScr] ∧
        lenQ = qsOut.length ∧
        (∀ hsub : d.X ⊆ d.H.verts,
          BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).init (mkLeafBG d.H.verts d.X d.H.edges hsub)))⌝ *
      Assn.list pV (d.H.verts.sort (· ≤ ·)) *
      Assn.list pAdjH (encodeClAdj d.M d.H) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, d.H.edges ∩ pairFinset d.X⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W qsOut) *
      Assn.block (pQOut + qsOut.length * bkStateWords d.tw d.W)
        ((d.capOut - qsOut.length) * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)

theorem zetaEvalAppOne_meets {ws : ℕ} {prog : Program} {f prepP bkEvalP : ℕ}
    {Tprep : ZetaPrepAppIn → ℕ} {Tbk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaEvalAppOne prepP bkEvalP))
    (hprep : Meets ws prog prepP ((zetaPrepAppSpec ws).withCost fun d _ => Tprep d))
    (hbk : Meets ws prog bkEvalP ((bkEvalSpec ws).withCost fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ =>
      Tbk tw W B.card qs1.length qs2.length))
    (hTbk : ∀ tw W b1 b2 l1 l1' l2 l2', b1 ≤ b2 → l1 ≤ l1' → l2 ≤ l2' →
      Tbk tw W b1 l1 l2 ≤ Tbk tw W b2 l1' l2') :
    Meets ws prog f ((zetaEvalAppOneSpec ws).withCost fun d _ =>
      Tprep ⟨d.W, d.ell, d.M, d.H, d.X⟩ + Tbk d.tw d.W (d.W + 1) 1 1 + 80) := by
  sep_enter d with hcan hXV hVW hVM hXB hcap hws
  wr_set w1 := d.W + 1
  wr_set kV := d.H.verts.card
  have hEsub : d.H.edges ⊆ pairFinset d.H.verts := finGraph_edges_sub_pairFinset hcan
  sep_apply (unpack_eval_scr pScr d.tw d.W kV hVW)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hscr_def : zetaEvalScrWords d.tw d.W = (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + bkEvalScrWords d.tw d.W := rfl
  have hbk_pos : 0 < bkEvalScrWords d.tw d.W := bkEvalScrWords_pos d.tw d.W
  have hpScr_end : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) < 2 ^ ws := by
    have hle : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws :=
      ‹initB ≠ [] → pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  have hw1_le_w1w1 : d.W + 1 ≤ (d.W + 1) * (d.W + 1) := Nat.le_mul_self (d.W + 1)
  have hws_prep : (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + d.M * d.M + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
    wr_omega
  sep_apply (Assn.list_le_block (a := pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1))
    (n := bkEvalScrWords d.tw d.W) ‹initB.length = bkEvalScrWords d.tw d.W›)
  sep_step -- w1 := W + 1
  have hw1_eq : w1_1 = d.W + 1 := hw1_1; subst w1_1
  sep_step -- pJ := pScr
  sep_step -- pSubX := pJ + w1 * w1
  subst pSubX
  sep_step -- pSub0 := pSubX + w1
  subst pSub0
  sep_step -- pSub1 := pSub0 + w1
  subst pSub1
  sep_step -- pBkScr := pSub1 + w1
  subst pBkScr
  sep_step from (⟨d.W, d.ell, d.M, d.H, d.X⟩ : ZetaPrepAppIn)
  sep_apply (show Assn.list pScr (encodeBndAdj d.H.verts (d.H.edges \ pairFinset d.X)) =
    Assn.list pScr (encodeBndAdj d.H.verts (bgEdgeFinset (mkLeafBG d.H.verts d.X d.H.edges hXV))) from by
    rw [bgEdgeFinset_mkLeafBG hXV hEsub])
  sep_apply (show Assn.list pV (d.H.verts.sort (· ≤ ·)) =
    Assn.list pV (d.H.verts.sort (· ≤ ·)) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) from by simp only [encodeBKStateList, List.flatMap_nil, Assn.list_nil, mul_one])
  have hrep0 : BKStateSetRep ([] : List (BKState d.tw d.W)) ∅ := bkStateSetRep_empty
  have hempty_sub : (∅ : Finset ℕ) ⊆ d.H.verts := Finset.empty_subset _
  sep_step from (⟨d.tw, d.W, 0, d.H.verts, d.X, ∅, ∅,
    bgEdgeFinset (mkLeafBG d.H.verts d.X d.H.edges hXV), [], ∅, [], ∅, d.capOut⟩ :
    Σ tw W : ℕ, ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W) × ℕ)
  sep_apply (show Assn.list pV (d.H.verts.sort (· ≤ ·)) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) =
    Assn.list pV (d.H.verts.sort (· ≤ ·)) from by simp only [encodeBKStateList, List.flatMap_nil, Assn.list_nil, mul_one])
  sep_apply (repack_eval_scr pScr d.tw d.W kV hVW (encodeBndAdj_length d.H.verts _)
    (subIndicator_length d.W d.H.verts d.X) (subIndicator_length d.W d.H.verts ∅)
    (subIndicator_length d.W d.H.verts ∅))
  have hrep_init : ∀ hsub' : d.X ⊆ d.H.verts,
      BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).init (mkLeafBG d.H.verts d.X d.H.edges hsub')) := fun hsub' =>
    bkEval_init_rep hsub' (‹∀ (hX : d.X ⊆ d.H.verts) (hY : ∅ ⊆ d.H.verts) (hZ : ∅ ⊆ d.H.verts), _›
      hsub' (Finset.empty_subset _) (Finset.empty_subset _))
  have hbk_le : Tbk d.tw d.W d.H.verts.card ([] : List (BKState d.tw d.W)).length ([] : List (BKState d.tw d.W)).length ≤
      Tbk d.tw d.W w1 1 1 :=
    hTbk d.tw d.W kV w1 0 1 0 1 hVW (Nat.zero_le 1) (Nat.zero_le 1)
  sep_step -- return lenQ

end ZetaEvalAppOne

/-! ## Section 3: `zetaPrepLeaf` & `zetaEvalLeaf` (Prefix Leaf Evaluation) -/

section ZetaEvalLeaf

/-- Matrix & indicator preparation for `zetaEvalLeaf`. -/
wram_def zetaPrepLeaf (fillP subIndP copySubP : ℕ)
    (W, ell, pBag, kB, pEdges, pAdhX, kX, pWOut, pJ, pSubX, pSub0, pSub1) {
  B := ell + 1
  w1 := W + 1
  _f0 := fillP(pWOut, B * B, 0)
  _f1 := fillP(pJ, kB * kB, 0)
  _s0 := fillP(pSub0, w1, 0)
  _s1 := fillP(pSub1, w1, 0)
  _sx := subIndP(W, pBag, kB, pAdhX, kX, pSubX)
  _aJ := copySubP(pEdges, B, kB, pJ, pSubX, 1)
  return 0
}

structure ZetaPrepLeafIn where
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ

noncomputable def zetaPrepLeafSpec (ws : ℕ) : Spec ZetaPrepLeafIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSub0 : ℕ) (pSub1 : ℕ),
      let B := d.ell + 1
      let w1 := d.W + 1
      ⌜args = [d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pWOut, pJ, pSubX, pSub0, pSub1] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ w1 ∧
        w1 * w1 + 3 * w1 + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pJ (d.HB.verts.card * d.HB.verts.card) *
      Assn.block pSubX w1 * Assn.block pSub0 w1 * Assn.block pSub1 w1
  post := fun d args _ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pJ : ℕ) (pSubX : ℕ) (pSub0 : ℕ) (pSub1 : ℕ),
      let B := d.ell + 1
      ⌜args = [d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pWOut, pJ, pSubX, pSub0, pSub1]⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, ∅⟩) *
      Assn.list pJ (encodeBndAdj d.HB.verts (d.HB.edges \ pairFinset d.X)) *
      Assn.list pSubX (subIndicator d.W d.HB.verts d.X) *
      Assn.list pSub0 (subIndicator d.W d.HB.verts ∅) *
      Assn.list pSub1 (subIndicator d.W d.HB.verts ∅)

theorem zetaPrepLeaf_meets {ws : ℕ} {prog : Program} {f fillP subIndP copySubP : ℕ}
    {Kfill Ksub : ℕ}
    (hf : prog.procs[f]? = some (zetaPrepLeaf fillP subIndP copySubP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1)))
    (hsub : Meets ws prog subIndP ((zetaSubIndSpec ws).withCost fun (W, B, S) _ =>
      Ksub * (W + B.card * (S.card + 1) + 1)))
    (hcpy : Meets ws prog copySubP ((zetaCopySubAdjSpec ws).withCost fun d _ => d.k * (d.k * 120 + 130) + 40)) :
    Meets ws prog f ((zetaPrepLeafSpec ws).withCost fun d _ =>
      Kfill * ((d.ell + 1) * (d.ell + 1) + (d.W + 1) * (d.W + 1) + 2 * (d.W + 1) + 4) +
      Ksub * (d.W + (d.W + 1) * (d.W + 2) + 1) +
      (d.W + 1) * ((d.W + 1) * 120 + 130) + 180) := by
  sep_enter d with hcan hXB hBB hBW hws
  wr_set B := d.ell + 1
  wr_set w1 := d.W + 1
  wr_set kB := d.HB.verts.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  have hXleB : d.X.card ≤ B := le_trans (Finset.card_le_card hXB) hBB
  sep_apply (show Assn.block pWOut (B * B) = ⨆ initW : List ℕ, ⌜initW.length = B * B⌝ * Assn.list pWOut initW from rfl)
  sep_apply (show Assn.block pJ (kB * kB) = ⨆ initJ : List ℕ, ⌜initJ.length = kB * kB⌝ * Assn.list pJ initJ from rfl)
  sep_apply (show Assn.block pSub0 w1 = ⨆ init0 : List ℕ, ⌜init0.length = w1⌝ * Assn.list pSub0 init0 from rfl)
  sep_apply (show Assn.block pSub1 w1 = ⨆ init1 : List ℕ, ⌜init1.length = w1⌝ * Assn.list pSub1 init1 from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hB_le_BB : B ≤ B * B := Nat.le_mul_self B
  have hBB_ws : (d.ell + 1) * (d.ell + 1) < 2 ^ ws := by dsimp only [B] at hws; wr_omega
  have hw1_le_w1w1 : w1 ≤ w1 * w1 := Nat.le_mul_self w1
  have hkB2_le : kB * kB ≤ w1 * w1 := Nat.mul_le_mul hkBW hkBW
  sep_step -- B := ell + 1
  have hB_eq : B_1 = B := hB_1; subst B_1
  sep_step -- w1 := W + 1
  have hw1_eq : w1_1 = w1 := hw1_1; subst w1_1
  sep_step from (initW, 0) -- fillP pWOut
  sep_step from (initJ, 0) -- fillP pJ
  sep_step from (init0, 0) -- fillP pSub0
  sep_step from (init1, 0) -- fillP pSub1
  sep_step from (d.W, d.HB.verts, d.X) -- subIndP
  sep_apply (show Assn.list pEdges (encodeClAdj B d.HB) =
    Assn.list pEdges (encodeBoolMat B (edgeRel d.HB.verts d.HB.edges)) from
    congrArg _ (encodeClAdj_eq_edgeRel hBB))
  sep_apply (show Assn.list pJ (List.replicate initJ.length 0) =
    Assn.list pJ (encodeBoolMat kB (fun _ _ => false)) from by
    rw [‹initJ.length = kB * kB›, encodeBoolMat_false])
  have hforb_ok : (true = true) → kB ≤ (subIndicator d.W d.HB.verts d.X).length ∧
      ∀ i < kB, (subIndicator d.W d.HB.verts d.X).getD i 0 ≤ 1 := fun _ => by
    obtain ⟨hl, hg⟩ := subIndicator_forb_ok (X := d.X) hkBW
    refine ⟨hl, fun i hi => ?_⟩
    rw [hg i hi]; split_ifs <;> wr_omega
  have hws_cpy : B * B + (subIndicator d.W d.HB.verts d.X).length + 64 < 2 ^ ws := by
    rw [subIndicator_length]; wr_omega
  sep_step from (⟨B, kB, true, subIndicator d.W d.HB.verts d.X,
    edgeRel d.HB.verts d.HB.edges, fun _ _ => false⟩ : ZetaCopySubAdjIn)
  sep_apply (show Assn.list pEdges (encodeBoolMat B (edgeRel d.HB.verts d.HB.edges)) =
    Assn.list pEdges (encodeClAdj B d.HB) from (congrArg _ (encodeClAdj_eq_edgeRel hBB)).symm)
  have hW_eq : List.replicate initW.length 0 = encodeClAdj B ⟨d.X, ∅⟩ := by
    rw [‹initW.length = B * B›, encodeClAdj_eq_edgeRel hXleB, edgeRel_empty, encodeBoolMat_false]
  have hJ_eq : encodeBoolMat kB (copySubAdjMatRel (edgeRel d.HB.verts d.HB.edges) (fun _ _ => false)
        (subIndicator d.W d.HB.verts d.X) true kB kB) =
      encodeBndAdj d.HB.verts (d.HB.edges \ pairFinset d.X) := by
    have := copySubAdjMatRel_edgeRel_eq (V := d.HB.verts) (Forb := d.X) (E := d.HB.edges)
      (forbList := subIndicator d.W d.HB.verts d.X) true (fun _ => subIndicator_forb_ok hkBW)
    simpa only [↓reduceIte] using this
  sep_apply (show Assn.list pWOut (List.replicate initW.length 0) =
    Assn.list pWOut (encodeClAdj B ⟨d.X, ∅⟩) from congrArg _ hW_eq)
  sep_apply (show Assn.list pJ (encodeBoolMat kB (copySubAdjMatRel (edgeRel d.HB.verts d.HB.edges) (fun _ _ => false)
        (subIndicator d.W d.HB.verts d.X) true kB kB)) =
    Assn.list pJ (encodeBndAdj d.HB.verts (d.HB.edges \ pairFinset d.X)) from congrArg _ hJ_eq)
  sep_apply (show Assn.list pSub0 (List.replicate init0.length 0) =
    Assn.list pSub0 (subIndicator d.W d.HB.verts ∅) from by rw [‹init0.length = w1›, subIndicator_empty])
  sep_apply (show Assn.list pSub1 (List.replicate init1.length 0) =
    Assn.list pSub1 (subIndicator d.W d.HB.verts ∅) from by rw [‹init1.length = w1›, subIndicator_empty])
  have hcost_ok :
      Kfill * (initW.length + 1) + Kfill * (initJ.length + 1) +
        Kfill * (init0.length + 1) + Kfill * (init1.length + 1) +
        Ksub * (d.W + d.HB.verts.card * (d.X.card + 1) + 1) +
        (kB * (kB * 120 + 130) + 40) ≤
      Kfill * (B * B + w1 * w1 + 2 * w1 + 4) +
        Ksub * (d.W + w1 * (d.W + 2) + 1) +
        w1 * (w1 * 120 + 130) + 40 := by
    rw [‹initW.length = B * B›, ‹initJ.length = kB * kB›, ‹init0.length = w1›, ‹init1.length = w1›]
    change Kfill * (B * B + 1) + Kfill * (kB * kB + 1) + Kfill * (w1 + 1) + Kfill * (w1 + 1) +
        Ksub * (d.W + kB * (d.X.card + 1) + 1) + (kB * (kB * 120 + 130) + 40) ≤ _
    have hX_le : d.X.card ≤ kB := Finset.card_le_card hXB
    have hf1 : Kfill * (B * B + 1) + Kfill * (kB * kB + 1) + Kfill * (w1 + 1) + Kfill * (w1 + 1) ≤
        Kfill * (B * B + w1 * w1 + 2 * w1 + 4) := by
      have : (B * B + 1) + (kB * kB + 1) + (w1 + 1) + (w1 + 1) ≤ B * B + w1 * w1 + 2 * w1 + 4 := by wr_omega
      have hmul := Nat.mul_le_mul_left Kfill this
      have hring : Kfill * ((B * B + 1) + (kB * kB + 1) + (w1 + 1) + (w1 + 1)) =
          Kfill * (B * B + 1) + Kfill * (kB * kB + 1) + Kfill * (w1 + 1) + Kfill * (w1 + 1) := by ring
      wr_omega
    have hs1 : Ksub * (d.W + kB * (d.X.card + 1) + 1) ≤ Ksub * (d.W + w1 * (d.W + 2) + 1) :=
      Nat.mul_le_mul_left Ksub (by have := Nat.mul_le_mul hkBW (show d.X.card + 1 ≤ d.W + 2 by wr_omega); wr_omega)
    have hcp : kB * (kB * 120 + 130) ≤ w1 * (w1 * 120 + 130) := Nat.mul_le_mul hkBW (by wr_omega)
    wr_omega
  sep_step -- return 0

/-- Evaluates a prefix leaf `(B_u, E_u, X)`: zeroes `pWOut` (`W_out = ∅`) and calls
`bkEval(arity = 0)` on `mkLeafBG B_u X E_u` into `pQOut`, returning `lenQ`. -/
wram_def zetaEvalLeaf (prepP bkEvalP : ℕ)
    (tw, W, ell, pBag, kB, pEdges, pAdhX, kX, pWOut, pQOut, pScr) {
  w1 := W + 1
  pJ := pScr
  pSubX := pJ + w1 * w1
  pSub0 := pSubX + w1
  pSub1 := pSub0 + w1
  pBkScr := pSub1 + w1
  _p := prepP(W, ell, pBag, kB, pEdges, pAdhX, kX, pWOut, pJ, pSubX, pSub0, pSub1)
  lenQ := bkEvalP(0, tw, W, kB, pJ, pSubX, pSub0, pSub1, 0, 0, 0, 0, pQOut, pBkScr)
  return lenQ
}

structure ZetaEvalLeafIn where
  tw : ℕ
  W : ℕ
  ell : ℕ
  HB : FinGraph
  X : Finset ℕ
  capOut : ℕ

noncomputable def zetaEvalLeafSpec (ws : ℕ) : Spec ZetaEvalLeafIn where
  pre := fun d args =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pWOut, pQOut, pScr] ∧
        d.HB.IsCanonical ∧ d.X ⊆ d.HB.verts ∧
        d.HB.verts.card ≤ B ∧ B ≤ d.W + 1 ∧
        bkMaxStates d.tw d.W ≤ d.capOut ∧
        d.capOut * bkStateWords d.tw d.W + zetaEvalScrWords d.tw d.W + B * B + 128 < 2 ^ ws⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.block pWOut (B * B) *
      Assn.block pQOut (d.capOut * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)
  post := fun d args lenQ =>
    ⨆ (pBag : ℕ) (pEdges : ℕ) (pAdhX : ℕ) (pWOut : ℕ) (pQOut : ℕ) (pScr : ℕ)
      (qsOut : List (BKState d.tw d.W)),
      let B := d.ell + 1
      ⌜args = [d.tw, d.W, d.ell, pBag, d.HB.verts.card, pEdges, pAdhX, d.X.card, pWOut, pQOut, pScr] ∧
        lenQ = qsOut.length ∧
        (∀ hsub : d.X ⊆ d.HB.verts,
          BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).init (mkLeafBG d.HB.verts d.X d.HB.edges hsub)))⌝ *
      Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pEdges (encodeClAdj B d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pWOut (encodeClAdj B ⟨d.X, ∅⟩) *
      Assn.list pQOut (encodeBKStateList d.tw d.W qsOut) *
      Assn.block (pQOut + qsOut.length * bkStateWords d.tw d.W)
        ((d.capOut - qsOut.length) * bkStateWords d.tw d.W) *
      Assn.block pScr (zetaEvalScrWords d.tw d.W)

theorem zetaEvalLeaf_meets {ws : ℕ} {prog : Program} {f prepP bkEvalP : ℕ}
    {Tprep : ZetaPrepLeafIn → ℕ} {Tbk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hf : prog.procs[f]? = some (zetaEvalLeaf prepP bkEvalP))
    (hprep : Meets ws prog prepP ((zetaPrepLeafSpec ws).withCost fun d _ => Tprep d))
    (hbk : Meets ws prog bkEvalP ((bkEvalSpec ws).withCost fun ⟨tw, W, _, B, _, _, _, _, qs1, _, qs2, _, _⟩ _ =>
      Tbk tw W B.card qs1.length qs2.length))
    (hTbk : ∀ tw W b1 b2 l1 l1' l2 l2', b1 ≤ b2 → l1 ≤ l1' → l2 ≤ l2' →
      Tbk tw W b1 l1 l2 ≤ Tbk tw W b2 l1' l2') :
    Meets ws prog f ((zetaEvalLeafSpec ws).withCost fun d _ =>
      Tprep ⟨d.W, d.ell, d.HB, d.X⟩ + Tbk d.tw d.W (d.W + 1) 1 1 + 80) := by
  sep_enter d with hcan hXB hBB hBW hcap hws
  wr_set w1 := d.W + 1
  wr_set kB := d.HB.verts.card
  have hkBW : kB ≤ w1 := le_trans hBB hBW
  have hEsub : d.HB.edges ⊆ pairFinset d.HB.verts := finGraph_edges_sub_pairFinset hcan
  sep_apply (unpack_eval_scr pScr d.tw d.W kB hkBW)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hscr_def : zetaEvalScrWords d.tw d.W = (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + bkEvalScrWords d.tw d.W := rfl
  have hbk_pos : 0 < bkEvalScrWords d.tw d.W := bkEvalScrWords_pos d.tw d.W
  have hpScr_end : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) < 2 ^ ws := by
    have hle : pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws :=
      ‹initB ≠ [] → pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1) + initB.length ≤ 2 ^ ws›
        (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  have hw1_le_w1w1 : d.W + 1 ≤ (d.W + 1) * (d.W + 1) := Nat.le_mul_self (d.W + 1)
  have hws_prep : (d.W + 1) * (d.W + 1) + 3 * (d.W + 1) + (d.ell + 1) * (d.ell + 1) + 128 < 2 ^ ws := by
    wr_omega
  sep_apply (Assn.list_le_block (a := pScr + (d.W + 1) * (d.W + 1) + (d.W + 1) + (d.W + 1) + (d.W + 1))
    (n := bkEvalScrWords d.tw d.W) ‹initB.length = bkEvalScrWords d.tw d.W›)
  sep_step -- w1 := W + 1
  have hw1_eq : w1_1 = d.W + 1 := hw1_1; subst w1_1
  sep_step -- pJ := pScr
  sep_step -- pSubX := pJ + w1 * w1
  subst pSubX
  sep_step -- pSub0 := pSubX + w1
  subst pSub0
  sep_step -- pSub1 := pSub0 + w1
  subst pSub1
  sep_step -- pBkScr := pSub1 + w1
  subst pBkScr
  sep_step from (⟨d.W, d.ell, d.HB, d.X⟩ : ZetaPrepLeafIn)
  sep_apply (show Assn.list pScr (encodeBndAdj d.HB.verts (d.HB.edges \ pairFinset d.X)) =
    Assn.list pScr (encodeBndAdj d.HB.verts (bgEdgeFinset (mkLeafBG d.HB.verts d.X d.HB.edges hXB))) from by
    rw [bgEdgeFinset_mkLeafBG hXB hEsub])
  sep_apply (show Assn.list pBag (d.HB.verts.sort (· ≤ ·)) =
    Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) from by simp only [encodeBKStateList, List.flatMap_nil, Assn.list_nil, mul_one])
  have hrep0 : BKStateSetRep ([] : List (BKState d.tw d.W)) ∅ := bkStateSetRep_empty
  have hempty_sub : (∅ : Finset ℕ) ⊆ d.HB.verts := Finset.empty_subset _
  sep_step from (⟨d.tw, d.W, 0, d.HB.verts, d.X, ∅, ∅,
    bgEdgeFinset (mkLeafBG d.HB.verts d.X d.HB.edges hXB), [], ∅, [], ∅, d.capOut⟩ :
    Σ tw W : ℕ, ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset ℕ × Finset (Sym2 ℕ) ×
      List (BKState tw W) × Finset (BKState tw W) ×
      List (BKState tw W) × Finset (BKState tw W) × ℕ)
  sep_apply (show Assn.list pBag (d.HB.verts.sort (· ≤ ·)) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) *
    Assn.list 0 (encodeBKStateList d.tw d.W []) =
    Assn.list pBag (d.HB.verts.sort (· ≤ ·)) from by simp only [encodeBKStateList, List.flatMap_nil, Assn.list_nil, mul_one])
  sep_apply (repack_eval_scr pScr d.tw d.W kB hkBW (encodeBndAdj_length d.HB.verts _)
    (subIndicator_length d.W d.HB.verts d.X) (subIndicator_length d.W d.HB.verts ∅)
    (subIndicator_length d.W d.HB.verts ∅))
  have hrep_init : ∀ hsub' : d.X ⊆ d.HB.verts,
      BKStateSetRep qsOut ((bkAutomatonDet d.tw d.W).init (mkLeafBG d.HB.verts d.X d.HB.edges hsub')) := fun hsub' =>
    bkEval_init_rep hsub' (‹∀ (hX : d.X ⊆ d.HB.verts) (hY : ∅ ⊆ d.HB.verts) (hZ : ∅ ⊆ d.HB.verts), _›
      hsub' (Finset.empty_subset _) (Finset.empty_subset _))
  have hbk_le : Tbk d.tw d.W d.HB.verts.card ([] : List (BKState d.tw d.W)).length ([] : List (BKState d.tw d.W)).length ≤
      Tbk d.tw d.W w1 1 1 :=
    hTbk d.tw d.W kB w1 0 1 0 1 hkBW (Nat.zero_le 1) (Nat.zero_le 1)
  sep_step -- return lenQ

end ZetaEvalLeaf

end MinorDecomp.Dyn
