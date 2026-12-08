module

public import MinorDecomp.Dyn.WramStrengthenReloc
public import MinorDecomp.Dyn.WramShrinkMath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Geometry Agreement & Credit Bounds for `dynStrengthen` (`WramStrengthenGeom`)

Proves the parameter/credit bounds and slot-graph geometry agreement for the strengthening
prep stages (`stBuildPathPrefixBU`, `stInsertVertOnPrefix`, `stRelocateUEdges`, `tdPlaceEdge`):

* `dynStrengthenPrepUnits`, `dynStrengthenScrWords`, `dynStrengthenWordBound`,
  `refRefineScrWords_ge_autScr`: closed-form parameter bounds matching `refRefineScrWords` and
  `dynStrengthenWork`.
* `addVertexOnPrefix_credits_and_prep_le`: tight credit bound
  `Φ(D₁) + refRefineWork M k D₁ W + dynStrengthenPrepUnits M k Q n ≤ Φ(D) + dynStrengthenWork M k Q n`.
* `annSlotFinGraph`, `annotatedTD_card_component_rec`, `stInsSlotFinGraph`, and
  `strengthen_geom_agree`: lifts `stInsertVertOnPrefix` + `stRelocateUEdges` + `tdPlaceEdge(u, v)`
  to exact bag, edge-matrix, `top`, and retired-zero agreement with `strengthenAnnTD`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD MinorDecomp.Mso
open scoped Classical

section StrengthenSizesAndCredits

/-- Prep-stage work units (covering `stBuildPathPrefixBU`, `stInsertVertOnPrefix`,
`stRelocateUEdges`, `tdPlaceEdge`, and both bottom-up automaton rebuilds along `W`),
strictly absorbed inside `dynStrengthenWork`. -/
def dynStrengthenPrepUnits (M k Q n : ℕ) : ℕ :=
  let H := leanHeightLimitLin M k n
  (2 * H + 1) * (clEvalCost (leanSmallClosureC k) (dynEllAut k) +
    witEvalCost (dynEllAut k) Q + (dynBagCap k) ^ 2 + dynEllAut k + 3)

/-- Scratch words needed by `dynStrengthen` after the zero prefix of
`dynScrZeroWords h = 2 (n + cap)` words: `refRefineScrWords M k n` (which also houses the
pre-refinement temporary buffers `pTmp (cap)`, `pTmpBag (B)`, `pTmpMat (B²)`, and automaton
rebuild scratch) plus the `cap`-word prefix buffer `pW` at the end of the scratch arena.
This fits inside `dynInitScrSize M k n`. -/
def dynStrengthenScrWords (M k n : ℕ) : ℕ :=
  refRefineScrWords M k n + dynCap M k n

lemma refRefineScrWords_ge_geomTmp (M k n : ℕ) :
    dynCap M k n + dynBagCap k + (dynBagCap k) ^ 2 ≤ refRefineScrWords M k n := by
  unfold refRefineScrWords refRefineScrFactor
  dsimp only
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set tw := 2 * k + 1
  wr_set W := leanSmallClosureC k + ell
  wr_set inner := zetaMaxEntries tw W ell * zetaEntryWords tw W ell +
    bkMaxStates tw W * bkStateWords tw W +
    zetaEvalScrWords tw W + zetaInsScrWords tw W +
    clAutWrapScrWords (leanSmallClosureC k) ell +
    witEvalScrWords ell + (W + B + 8) ^ 6
  have hB2 : 1 + B + B ^ 2 ≤ (W + B + 8) ^ 6 := by
    have h1 : B ≤ W + B + 8 := by wr_omega
    have h2 : (W + B + 8) ^ 2 ≤ (W + B + 8) ^ 6 := Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have h3 : 1 + B + B ^ 2 ≤ (W + B + 8) ^ 2 := by wr_nlinarith
    wr_omega
  have hinner : 1 + B + B ^ 2 ≤ inner := by wr_omega
  have hfac1 : 1 ≤ (M + 1) * 2 ^ (B + 4) := Nat.mul_pos (Nat.succ_pos M) (Nat.two_pow_pos _)
  have h1 : 1 + B + B ^ 2 ≤ (M + 1) * 2 ^ (B + 4) * inner :=
    le_trans hinner (Nat.le_mul_of_pos_left inner hfac1)
  have h2 : (dynCap M k n + 1) * (1 + B + B ^ 2) ≤
      ((M + 1) * 2 ^ (B + 4) * inner) * (dynCap M k n + n + 1) := by
    calc (dynCap M k n + 1) * (1 + B + B ^ 2)
        = (1 + B + B ^ 2) * (dynCap M k n + 1) := Nat.mul_comm _ _
      _ ≤ ((M + 1) * 2 ^ (B + 4) * inner) * (dynCap M k n + n + 1) :=
          Nat.mul_le_mul h1 (by wr_omega)
  have h3 : dynCap M k n + B + B ^ 2 ≤ (dynCap M k n + 1) * (1 + B + B ^ 2) := by wr_nlinarith
  exact le_trans h3 h2

/-- Word-size bound required by `dynStrengthen` (`O_{M, k, numColors, Q}(n + 1)` plus
`refRefineWordBound`). -/
def dynStrengthenWordBound (M k numColors Q n : ℕ) : ℕ :=
  let ell := dynEllAut k
  let B := dynBagCap k
  let cap := dynCap M k n
  let cCl := leanSmallClosureC k
  refRefineWordBound M k n +
    cap * (B * B + dynScl k + dynSwit k Q + 2 * cCl + 8) +
    treeAlphabetSize ell (2 ^ numColors) 1 * 2 * Q * Q +
    clAutWrapScrWords cCl ell + witEvalScrWords ell +
    2 * n + 256

lemma refRefineScrWords_ge_autScr (M k n : ℕ) :
    3 * dynBagCap k +
      max (clAutWrapScrWords (leanSmallClosureC k) (dynEllAut k)) (witEvalScrWords (dynEllAut k)) ≤
    refRefineScrWords M k n := by
  unfold refRefineScrWords refRefineScrFactor
  dsimp only
  wr_set ell := dynEllAut k
  wr_set B := dynBagCap k
  wr_set tw := 2 * k + 1
  wr_set W := leanSmallClosureC k + ell
  wr_set inner := zetaMaxEntries tw W ell * zetaEntryWords tw W ell +
    bkMaxStates tw W * bkStateWords tw W +
    zetaEvalScrWords tw W + zetaInsScrWords tw W +
    clAutWrapScrWords (leanSmallClosureC k) ell +
    witEvalScrWords ell + (W + B + 8) ^ 6
  have hB3 : 3 * B ≤ (W + B + 8) ^ 6 := by
    have h1 : B ≤ W + B + 8 := by wr_omega
    have h2 : (W + B + 8) ^ 1 ≤ (W + B + 8) ^ 6 :=
      Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    have h3 : 3 ≤ W + B + 8 := by wr_omega
    have h4 : (W + B + 8) * (W + B + 8) ≤ (W + B + 8) ^ 6 := by
      rw [← sq]; exact Nat.pow_le_pow_right (by wr_omega) (by wr_omega)
    wr_nlinarith
  have hmax : max (clAutWrapScrWords (leanSmallClosureC k) ell) (witEvalScrWords ell) ≤
      clAutWrapScrWords (leanSmallClosureC k) ell + witEvalScrWords ell := by wr_omega
  have hinner : 3 * B + max (clAutWrapScrWords (leanSmallClosureC k) ell) (witEvalScrWords ell) ≤ inner := by
    wr_omega
  have hfac1 : 1 ≤ (M + 1) * 2 ^ (B + 4) := Nat.mul_pos (Nat.succ_pos M) (Nat.two_pow_pos _)
  have hfac2 : 1 ≤ dynCap M k n + n + 1 := by wr_omega
  have h1 : inner ≤ (M + 1) * 2 ^ (B + 4) * inner := Nat.le_mul_of_pos_left inner hfac1
  have h2 : (M + 1) * 2 ^ (B + 4) * inner ≤ (M + 1) * 2 ^ (B + 4) * inner * (dynCap M k n + n + 1) :=
    Nat.le_mul_of_pos_right _ hfac2
  wr_omega

/-- Tight credit + prep-work inequality for `dynStrengthen`: both the `refRefine` credit demand
`Φ(D₁) + refRefineWork M k D₁ W` and `dynStrengthenPrepUnits M k Q n` fit simultaneously inside
`Φ(D) + dynStrengthenWork M k Q n`. -/
theorem addVertexOnPrefix_credits_and_prep_le {m M k Q n u : ℕ}
    {D : RootedTD (Fin m)} (hbin : D.tree.IsBinary)
    (hwidth : D.WidthAtMost (leanDynWidth k))
    (hm : m < leanShrinkThreshLin M k n)
    (hh : D.tree.height D.tree.root < leanHeightLimitLin M k n)
    (tu tv : Fin m) :
    let W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    let D₁ := addVertexOnPrefix D W u
    tdPotential (leanDynWidth k) D₁ + refRefineWork M k D₁ W +
      dynStrengthenPrepUnits M k Q n ≤
      tdPotential (leanDynWidth k) D + dynStrengthenWork M k Q n := by
  dsimp only
  wr_set ℓ := leanDynWidth k
  wr_set W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
  wr_set D₁ := addVertexOnPrefix D W u
  wr_set H := leanHeightLimitLin M k n
  wr_set Lg := Nat.log 2 (leanShrinkThreshLin M k n) + 1
  wr_set C_pot := leanRefinePotConst M k (leanSmallClosureC k)
  have hW_pref : D.tree.IsPrefix W := by
    intro x hx p hp
    simp only [W, Finset.mem_union, pathToRoot, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with h1 | h2
    · exact Or.inl (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h1)
    · exact Or.inr (D.tree.ancestor_trans (D.tree.ancestor_of_parent hp) h2)
  have hcard_p : ∀ v : Fin m, (pathToRoot D.tree v).card ≤ D.tree.height D.tree.root := fun v => by
    have hfin : (pathToRoot D.tree v).card ≤ D.tree.depth v + 1 := by
      have hinj : Set.InjOn D.tree.depth (pathToRoot D.tree v : Set (Fin m)) := by
        intro a ha b hb hab
        have h1 : D.tree.Ancestor a v := by simpa [pathToRoot] using ha
        have h2 : D.tree.Ancestor b v := by simpa [pathToRoot] using hb
        rcases D.tree.ancestor_total h1 h2 with h | h
        · exact D.tree.eq_of_ancestor_of_depth_eq h hab
        · exact (D.tree.eq_of_ancestor_of_depth_eq h hab.symm).symm
      have hsub : (pathToRoot D.tree v).image D.tree.depth ⊆ Finset.range (D.tree.depth v + 1) := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (D.tree.depth_le_of_ancestor (by simpa [pathToRoot] using ha)))
      calc (pathToRoot D.tree v).card
          = ((pathToRoot D.tree v).image D.tree.depth).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (D.tree.depth v + 1)).card := Finset.card_le_card hsub
        _ = D.tree.depth v + 1 := Finset.card_range _
    have hdh : D.tree.depth v + 1 ≤ D.tree.height D.tree.root := by
      unfold RootedTree.height
      have h1 := Finset.le_sup (f := fun y => D.tree.depth y - D.tree.depth D.tree.root + 1)
        ((D.tree.mem_subtree_iff).mpr (D.tree.root_ancestor v))
      simpa [D.tree.depth_root] using h1
    wr_omega
  have hW_card : W.card ≤ 2 * D.tree.height D.tree.root := by
    have h1 := hcard_p tu; have h2 := hcard_p tv
    have h3 : W.card ≤ (pathToRoot D.tree tu).card + (pathToRoot D.tree tv).card := Finset.card_union_le _ _
    wr_omega
  have hD₁_w : D₁.WidthAtMost (ℓ + 1) := fun t => by
    dsimp only [D₁, addVertexOnPrefix]; split_ifs
    · have := hwidth t; have := Finset.card_insert_le u (D.bag t); wr_omega
    · have := hwidth t; wr_omega
  have hpot_init : tdPotential ℓ D₁ ≤ tdPotential ℓ D + 2 * gFun ℓ (ℓ + 2) * H ^ 2 := by
    have hH2 : (D.tree.height D.tree.root) ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left (le_of_lt hh) 2
    have h1 : tdPotential ℓ D₁ ≤ tdPotential ℓ D + 2 * gFun ℓ (ℓ + 2) * (D.tree.height D.tree.root) ^ 2 := by
      unfold tdPotential setPotential nodePotential
      have hterm : ∀ t : Fin m, gFun ℓ (D₁.bag t).card * D.tree.height t ≤
          gFun ℓ (D.bag t).card * D.tree.height t +
          if t ∈ W then gFun ℓ (ℓ + 2) * D.tree.height D.tree.root else 0 := fun t => by
        by_cases htW : t ∈ W
        · rw [ite_eq_left htW]
          have hcard : (D₁.bag t).card ≤ ℓ + 2 := hD₁_w t
          have hht : D.tree.height t ≤ D.tree.height D.tree.root :=
            D.tree.height_le_of_ancestor (D.tree.root_ancestor t)
          have hle := Nat.mul_le_mul (gFun_mono (ℓ := ℓ) hcard) hht
          wr_omega
        · rw [ite_eq_right (fun h => absurd h htW), add_zero]
          dsimp only [D₁, addVertexOnPrefix]; rw [ite_eq_right (fun h => absurd h htW)]
      calc ∑ t : Fin m, gFun ℓ (D₁.bag t).card * D.tree.height t
          ≤ ∑ t : Fin m, (gFun ℓ (D.bag t).card * D.tree.height t +
              if t ∈ W then gFun ℓ (ℓ + 2) * D.tree.height D.tree.root else 0) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = (∑ t : Fin m, gFun ℓ (D.bag t).card * D.tree.height t) +
            ∑ t ∈ W, gFun ℓ (ℓ + 2) * D.tree.height D.tree.root := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = (∑ t : Fin m, gFun ℓ (D.bag t).card * D.tree.height t) +
            W.card * (gFun ℓ (ℓ + 2) * D.tree.height D.tree.root) := by simp
        _ ≤ (∑ t : Fin m, gFun ℓ (D.bag t).card * D.tree.height t) +
            (2 * D.tree.height D.tree.root) * (gFun ℓ (ℓ + 2) * D.tree.height D.tree.root) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hW_card) _
        _ = (∑ t : Fin m, gFun ℓ (D.bag t).card * D.tree.height t) +
            2 * gFun ℓ (ℓ + 2) * (D.tree.height D.tree.root) ^ 2 := by ring
    exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hH2) _)
  have hA_le : W.card + ∑ a ∈ D.tree.appendices W, D.tree.height a ≤ 5 * H ^ 2 := by
    have happ_card := D.tree.card_appendices_le hbin hW_pref
    have hsum_app : ∑ a ∈ D.tree.appendices W, D.tree.height a ≤
        (D.tree.appendices W).card * D.tree.height D.tree.root := by
      calc ∑ a ∈ D.tree.appendices W, D.tree.height a
          ≤ ∑ _a ∈ D.tree.appendices W, D.tree.height D.tree.root :=
            Finset.sum_le_sum fun a _ => D.tree.height_le_of_ancestor (D.tree.root_ancestor a)
        _ = (D.tree.appendices W).card * D.tree.height D.tree.root := by simp
    have hH_pos : 1 ≤ D.tree.height D.tree.root := D.tree.one_le_height D.tree.root
    have h2 : (D.tree.appendices W).card * D.tree.height D.tree.root ≤
        (2 * D.tree.height D.tree.root + 1) * D.tree.height D.tree.root :=
      Nat.mul_le_mul_right _ (by wr_omega)
    have h3 : D.tree.height D.tree.root ≤ (D.tree.height D.tree.root) ^ 2 := by
      rw [sq]; exact Nat.le_mul_of_pos_right _ hH_pos
    have h4 : (2 * D.tree.height D.tree.root + 1) * D.tree.height D.tree.root =
        2 * (D.tree.height D.tree.root) ^ 2 + D.tree.height D.tree.root := by ring
    have hH2 : (D.tree.height D.tree.root) ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left (le_of_lt hh) 2
    wr_omega
  have hLg_le : Nat.log 2 m + 1 ≤ Lg :=
    Nat.add_le_add_right (Nat.log_mono_right (le_of_lt hm)) 1
  have hslack : refPotSlack M k D₁ W ≤ 5 * C_pot * H ^ 2 * Lg := by
    unfold refPotSlack; dsimp only [D₁, addVertexOnPrefix]
    calc C_pot * (W.card + ∑ a ∈ D.tree.appendices W, D.tree.height a) * (Nat.log 2 m + 1)
        ≤ C_pot * (5 * H ^ 2) * Lg := Nat.mul_le_mul (Nat.mul_le_mul_left C_pot hA_le) hLg_le
      _ = 5 * C_pot * H ^ 2 * Lg := by ring
  unfold refRefineWork dynStrengthenPrepUnits dynStrengthenWork
  wr_set E := clEvalCost (leanSmallClosureC k) (dynEllAut k) +
    witEvalCost (dynEllAut k) Q + (dynBagCap k) ^ 2 + dynEllAut k
  have hsplit : (2 * H + 1) * (E + 4) = (2 * H + 1) * (E + 3) + (2 * H + 1) := by ring
  have hW_H : W.card + 1 ≤ 2 * H + 1 := by wr_omega
  dsimp only [ℓ, H, Lg, C_pot, E] at hpot_init hslack hsplit hW_H ⊢
  wr_omega

end StrengthenSizesAndCredits

/-! ## Section 2: Geometry Agreement & `RefDynValid` Bridge After Rebuild -/

section StrengthenBridge

/-- Helper: `bagFinGraph (D.bag x) (D.edges x)` equals `⟨D.bag x, D.edges x⟩` on any valid
`AnnotatedTD`. -/
lemma bagFinGraph_eq_mk_of_isAnnotatedTD {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {D : AnnotatedTD V}
    (hD : D.IsAnnotatedTD G VG) (x : V) :
    bagFinGraph (D.bag x) (D.edges x) = ⟨D.bag x, D.edges x⟩ := by
  rcases hD with ⟨hD', hE⟩
  unfold bagFinGraph
  congr 1
  ext e
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro he
  obtain ⟨a, _, b, _, ha, hb, hadj, rfl, htop⟩ := (hE x e).mp he
  have hsp := (D.toRootedTD.topEdgeNode_spec hD' ha hb hadj).1
  rw [htop] at hsp
  refine ⟨by rw [Sym2.mk_isDiag_iff]; exact hadj.ne, fun z hz => ?_⟩
  rw [Sym2.mem_iff] at hz
  rcases hz with rfl | rfl
  · exact hsp.1
  · exact hsp.2

/-- Slot-indexed canonical `FinGraph` map for an `AnnotatedTD (Fin m)` embedded via `nid`. -/
noncomputable def annSlotFinGraph {m : ℕ} (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) (idx : ℕ) :
    FinGraph :=
  if h : ∃ x : Fin m, nid x = idx then
    bagFinGraph (D.bag (Classical.choose h)) (D.edges (Classical.choose h))
  else
    ⟨∅, ∅⟩

lemma annSlotFinGraph_nid {m : ℕ} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hinj : Function.Injective nid) (x : Fin m) :
    annSlotFinGraph D nid (nid x) = bagFinGraph (D.bag x) (D.edges x) := by
  unfold annSlotFinGraph
  have hex : ∃ y : Fin m, nid y = nid x := ⟨x, rfl⟩
  rw [dite_eq_left hex]
  have hch : Classical.choose hex = x := hinj (Classical.choose_spec hex)
  rw [hch]

lemma annSlotFinGraph_isCanonical {m : ℕ} (D : AnnotatedTD (Fin m)) (nid : Fin m → ℕ) (idx : ℕ) :
    (annSlotFinGraph D nid idx).IsCanonical := by
  unfold annSlotFinGraph
  by_cases hex : ∃ x : Fin m, nid x = idx
  · rw [dite_eq_left hex]; exact bagFinGraph_isCanonical _ _
  · rw [dite_eq_right hex]; intro e he; exact absurd he (Finset.notMem_empty _)

lemma annSlotFinGraph_adhesion_eq {m cap : ℕ} {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    {par : List ℕ} (hinj : Function.Injective nid) (hlt : ∀ z : Fin m, nid z < cap)
    (hpar : ∀ z : Fin m, par.getD (nid z) cap =
      match D.tree.parent z with | none => cap | some p => nid p)
    (x : Fin m) :
    (if par.getD (nid x) cap = cap then ∅
     else (annSlotFinGraph D nid (nid x)).verts ∩
          (annSlotFinGraph D nid (par.getD (nid x) cap)).verts) = D.adhesion x := by
  rw [hpar x, annSlotFinGraph_nid hinj x]
  unfold RootedTD.adhesion
  cases hp : D.tree.parent x with
  | none => simp
  | some p =>
    dsimp only
    rw [ite_eq_right (fun h => ne_of_lt (hlt p) h), annSlotFinGraph_nid hinj p]
    rfl

lemma annotatedTD_card_component_rec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph ℕ} {n : ℕ} {D : AnnotatedTD V}
    (hD : D.IsAnnotatedTD G (Finset.range n)) (hbin : D.tree.IsBinary) (x : V) :
    (D.tree.children x = ∅ → (D.component x).card = (D.bag x).card - (D.adhesion x).card) ∧
    (∀ y : V, D.tree.children x = {y} →
      (D.component x).card = (D.component y).card + ((D.bag x).card - (D.adhesion x).card)) ∧
    (∀ y z : V, y ≠ z → D.tree.children x = {y, z} →
      (D.component x).card = (D.component y).card + (D.component z).card +
        ((D.bag x).card - (D.adhesion x).card)) := by
  let BG : BoundariedGraph :=
    ⟨G, Finset.range n, ∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  let BT := BoundariedTD.ofAnnotatedTD D
  have hBT : BT.IsBoundariedTD BG := ⟨hD, Finset.empty_subset _, rfl⟩
  have hrun := (cmpSizeAutomaton 0).run_isRun (cmpSizeAutomaton_isSymmetric 0) BT hBT hbin
  have hcmp : ∀ w : V, (cmpSizeAutomaton 0).run (cmpSizeAutomaton_isSymmetric 0) BT hBT hbin w =
      (D.component w).card := fun w => by
    rw [lemma_A_1_cmpSize 0 BT hBT hbin w]
    rfl
  have hadh : ∀ w : V, BT.bAdhesion w = D.adhesion w := fun w => by
    unfold BoundariedTD.bAdhesion RootedTD.adhesion BT BoundariedTD.ofAnnotatedTD
    cases D.tree.parent w <;> rfl
  have hadh_sub : D.adhesion x ⊆ D.bag x := by
    unfold RootedTD.adhesion; cases D.tree.parent x <;> simp [Finset.inter_subset_left]
  have hdiff : (D.bag x \ D.adhesion x).card = (D.bag x).card - (D.adhesion x).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hadh_sub]
  refine ⟨fun h0 => ?_, fun y h1 => ?_, fun y z hyz h2 => ?_⟩
  · have h := hrun.1 x h0
    rw [hcmp x] at h
    have hsub : D.tree.subtree x = {x} := by
      rw [D.tree.subtree_eq_insert_biUnion_children, h0, Finset.biUnion_empty]; rfl
    rw [h]; simp only [cmpSizeAutomaton, BoundariedTD.inducedBG, hadh x]
    change (D.bags (D.tree.subtree x) \ D.adhesion x).card = (D.bag x).card - (D.adhesion x).card
    rw [RootedTD.bags, hsub, Finset.singleton_biUnion, hdiff]
  · have h := hrun.2.1 x y h1
    rw [hcmp x, hcmp y] at h
    rw [h]; simp only [cmpSizeAutomaton, hadh x, Option.getD_none]
    change (D.component y).card + 0 + (D.bag x \ D.adhesion x).card = _
    rw [hdiff]; wr_omega
  · rcases hrun.2.2 x y z hyz h2 with h | h <;>
    · rw [hcmp x, hcmp y, hcmp z] at h
      rw [h]; simp only [cmpSizeAutomaton, hadh x, Option.getD_some]
      change _ + (D.bag x \ D.adhesion x).card = _
      rw [hdiff]; try wr_omega

/-- Slot-indexed `FinGraph` map right after `stInsertVertOnPrefix` (bags updated on `W`, edges
still those of `D`). -/
noncomputable def stInsSlotFinGraph {numColors m : ℕ} {s : ColoredGraph numColors}
    (D : AnnotatedTD (Fin m)) (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (nid : Fin m → ℕ) (idx : ℕ) : FinGraph :=
  let tu := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hu)
  let tv := D.toRootedTD.topNode hD.1 (Finset.mem_range.mpr hv)
  let W := pathToRoot D.tree tu ∪ pathToRoot D.tree tv
  if h : ∃ x : Fin m, nid x = idx then
    let x := Classical.choose h
    ⟨if x ∈ W then insert u (D.bag x) else D.bag x, D.edges x⟩
  else
    ⟨∅, ∅⟩

lemma stInsSlotFinGraph_nid {numColors m : ℕ} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) {nid : Fin m → ℕ}
    (hinj : Function.Injective nid) (x : Fin m) :
    stInsSlotFinGraph D hD hu hv nid (nid x) =
      ⟨(strengthenAnnTD D hD hu hv).bag x, D.edges x⟩ := by
  unfold stInsSlotFinGraph
  have hex : ∃ y : Fin m, nid y = nid x := ⟨x, rfl⟩
  rw [dite_eq_left hex]
  have hch : Classical.choose hex = x := hinj (Classical.choose_spec hex)
  simp [hch, strengthenAnnTD, addVertexOnPrefix]

lemma stInsSlotFinGraph_isCanonical {numColors m : ℕ} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} (hD : D.IsAnnotatedTD s.adj (Finset.range s.n))
    {u v : ℕ} (hu : u < s.n) (hv : v < s.n) (nid : Fin m → ℕ) (idx : ℕ) :
    (stInsSlotFinGraph D hD hu hv nid idx).IsCanonical := by
  unfold stInsSlotFinGraph
  by_cases hex : ∃ x : Fin m, nid x = idx
  · rw [dite_eq_left hex]
    wr_set x := Classical.choose hex
    have hcan := bagFinGraph_isCanonical (D.bag x) (D.edges x)
    rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD x] at hcan
    intro e he
    have h1 := hcan e he
    refine ⟨h1.1, fun z hz => ?_⟩
    dsimp only
    split_ifs
    · exact Finset.mem_insert_of_mem (h1.2 z hz)
    · exact h1.2 z hz
  · rw [dite_eq_right hex]; intro e he; exact absurd he (Finset.notMem_empty _)

/-- Full geometry agreement after `stInsertVertOnPrefix`, `stRelocateUEdges`, and `tdPlaceEdgeH(u, v)`:
all `bagLen`, `bag`, `edges`, `top`, and retired-slot zero invariants match `strengthenAnnTD`,
using exact `height` values from `DynTDCoreValid` (no `dep` array needed). -/
theorem strengthen_geom_agree {numColors m : ℕ} {M k : ℕ} {φ : MSO2Formula numColors}
    {h : DynHdr} {a : DynTDArrays} {s : ColoredGraph numColors}
    {D : AnnotatedTD (Fin m)} {nid : Fin m → ℕ}
    (hv : DynTDCoreValid M k φ h a s D nid)
    {u v : ℕ} (hu : u < s.n) (hv_lt : v < s.n) (huv : u ≠ v) :
    let tu := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hu)
    let tv := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hv_lt)
    let W_fin := treePathPrefixBU D.tree tu tv
    let W_ids := W_fin.map nid
    let B := dynBagCap k
    let H0 := annSlotFinGraph D nid
    let resIns := insertVertOnPrefixModel B u H0 W_ids a.bagLen a.bag a.edges
    let top1 := a.top.set u h.root
    let H1 := stInsSlotFinGraph D hv.isAnn hu hv_lt nid
    let vs := (H1 (nid tu)).verts.sort (· ≤ ·)
    let resRel := relocModel B (nid tu) u top1 vs H1 resIns.2.2 vs.length
    let D₁ := strengthenAnnTD D hv.isAnn hu hv_lt
    let hD₁ := strengthenAnnTD_isAnnotatedTD D hv.isAnn hu hv_lt huv
    let edgesFinal := flatSetRow resRel.2 (B * B) (nid tv)
      (encodeClAdj B ⟨(resRel.1 (nid tv)).verts, insert s(u, v) (resRel.1 (nid tv)).edges⟩)
    -- 1. Lengths
    resIns.1.length = h.cap ∧ resIns.2.1.length = h.cap * B ∧
    resRel.2.length = h.cap * (B * B) ∧ edgesFinal.length = h.cap * (B * B) ∧
    top1.length = s.n ∧
    -- 2. Reloc precondition on `H1`, `resIns`, `top1`
    (∀ w ∈ (H1 (nid tu)).verts, (H1 (nid tu)).toSimpleGraph.Adj u w →
      w < s.n ∧
      let tw := top1.getD w 0
      tw < h.cap ∧
      (tw ≠ nid tu →
        (H1 tw).verts.card ≤ B ∧
        u ∈ (H1 tw).verts ∧ w ∈ (H1 tw).verts ∧
        (tw = top1.getD u 0 ∨ a.height.getD tw 0 < a.height.getD (top1.getD u 0) 0) ∧
        resIns.1.getD tw 0 = (H1 tw).verts.card ∧
        flatRow resIns.2.1 B tw = encodeBagRow B (H1 tw).verts ∧
        flatRow resIns.2.2 (B * B) tw = encodeClAdj B (H1 tw))) ∧
    -- 3. `tdPlaceEdge` target for `(u, v)` is `nid tv`
    (∀ x : Fin m, resIns.1.getD (nid x) 0 = (D₁.bag x).card ∧
      flatRow resIns.2.1 B (nid x) = encodeBagRow B (D₁.bag x) ∧
      flatRow resRel.2 (B * B) (nid x) = encodeClAdj B (resRel.1 (nid x)) ∧
      flatRow edgesFinal (B * B) (nid x) = encodeClAdj B (bagFinGraph (D₁.bag x) (D₁.edges x))) ∧
    (resRel.1 (nid tv)).IsCanonical ∧
    (resRel.1 (nid tv)).verts = D₁.bag tv ∧
    u ∈ D₁.bag tv ∧ v ∈ D₁.bag tv ∧
    (∀ w (hw : w < s.n), top1.getD w h.cap = nid (D₁.toRootedTD.topNode hD₁.1 (Finset.mem_range.mpr hw))) ∧
    (∀ idx < h.cap, (∀ x : Fin m, nid x ≠ idx) → resIns.1.getD idx 0 = 0) := by
  intro tu tv W_fin W_ids B H0 resIns top1 H1 vs resRel D₁ hD₁ edgesFinal
  have hcl := hv.clRep
  have hws := hcl.wellSized
  have hcap : h.cap = (a.toClFlatTD k s.n h).cap := rfl
  have hbl_l : a.bagLen.length = h.cap := hws.2.2.2.2.1
  have hbag_l : a.bag.length = h.cap * B := hws.2.2.2.2.2.1
  have hedg_l : a.edges.length = h.cap * (B * B) := hws.2.2.2.2.2.2.1
  have htop_l : a.top.length = s.n := hws.2.2.2.2.2.2.2.2.2.2.1
  have hW_fin_ok := treePathPrefixBU_refPrefixOk D tu tv
  have hW_fin_set := treePathPrefixBU_toFinset D.tree tu tv
  have hW_ids_nd : W_ids.Nodup := hW_fin_ok.nodup.map hcl.nid_inj
  have hW_ids_lt : ∀ idx ∈ W_ids, idx < h.cap := by
    intro idx hidx; rcases List.mem_map.mp hidx with ⟨x, _, rfl⟩; exact hcl.nid_lt x
  have hH0_card : ∀ idx ∈ W_ids, (H0 idx).verts.card + 1 ≤ B := by
    intro idx hidx; rcases List.mem_map.mp hidx with ⟨x, _, rfl⟩
    dsimp only [H0]; rw [annSlotFinGraph_nid hcl.nid_inj x]
    change (D.bag x).card + 1 ≤ B
    have := hv.width_le x; unfold B dynBagCap dynEllAut; wr_omega
  have hH0_init : ∀ idx ∈ W_ids,
      a.bagLen.getD idx 0 = (H0 idx).verts.card ∧
      flatRow a.bag B idx = encodeBagRow B (H0 idx).verts ∧
      flatRow a.edges (B * B) idx = encodeClAdj B (H0 idx) := by
    intro idx hidx; rcases List.mem_map.mp hidx with ⟨x, _, rfl⟩
    dsimp only [H0]; rw [annSlotFinGraph_nid hcl.nid_inj x]
    exact ⟨hcl.bagLen_eq x, hcl.bag_eq x, hcl.edgeMat_eq x⟩
  have hins_len := insertVertOnPrefixModel_lengths B u H0 W_ids a.bagLen a.bag a.edges h.cap
    hbl_l hbag_l hedg_l hW_ids_lt hH0_card
  have hins_slots := insertVertOnPrefixModel_slot_eq B u H0 W_ids a.bagLen a.bag a.edges h.cap
    hbl_l hbag_l hedg_l hW_ids_lt hW_ids_nd hH0_card hH0_init
  have hins_at : ∀ x : Fin m,
      resIns.1.getD (nid x) 0 = (H1 (nid x)).verts.card ∧
      flatRow resIns.2.1 B (nid x) = encodeBagRow B (H1 (nid x)).verts ∧
      flatRow resIns.2.2 (B * B) (nid x) = encodeClAdj B (H1 (nid x)) := by
    intro x
    dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj x]
    by_cases hxW : x ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv
    · have hmem_ids : nid x ∈ W_ids := List.mem_map_of_mem (List.mem_toFinset.mp (hW_fin_set.symm ▸ hxW))
      have hs := hins_slots.2 (nid x) hmem_ids
      dsimp only [H0] at hs
      rw [annSlotFinGraph_nid hcl.nid_inj x, bagFinGraph_eq_mk_of_isAnnotatedTD hv.isAnn x] at hs
      have hbag_eq : (D₁.bag x) = insert u (D.bag x) := by
        change (if x ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert u (D.bag x) else D.bag x) = _
        exact ite_eq_left hxW
      rw [hbag_eq]; exact hs
    · have hnot_ids : nid x ∉ W_ids := by
        intro hmem; rcases List.mem_map.mp hmem with ⟨y, hy, hyx⟩
        have := hcl.nid_inj hyx; subst this
        exact hxW (hW_fin_set ▸ List.mem_toFinset.mpr hy)
      have hs := hins_slots.1 (nid x) (hcl.nid_lt x) hnot_ids
      have hbag_eq : D₁.bag x = D.bag x := by
        change (if x ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert u (D.bag x) else D.bag x) = _
        exact ite_eq_right (fun h => absurd h hxW)
      rw [hs.1, hs.2.1, hs.2.2, hbag_eq]
      have he := hcl.edgeMat_eq x
      rw [bagFinGraph_eq_mk_of_isAnnotatedTD hv.isAnn x] at he
      exact ⟨hcl.bagLen_eq x, hcl.bag_eq x, he⟩
  have htop1_len : top1.length = s.n := by simp [top1, htop_l]
  have htop1_u : top1.getD u 0 = nid D.tree.root := by
    have hrt : h.root = nid D.tree.root := hcl.root_eq
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set_self, hrt]
  have htop1_ne : ∀ w (hw : w < s.n), w ≠ u →
      top1.getD w 0 = nid (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hw)) := by
    intro w hw hwu
    have hget : top1.getD w 0 = a.top.getD w 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega), List.getElem_set]
      exact ite_eq_right (fun h => absurd h.symm hwu)
    rw [hget]
    have hte : a.top.getD w h.cap = nid (D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hw)) :=
      hcl.top_eq w hw
    rwa [List.getD_eq_getElem _ _ (by wr_omega), ← List.getD_eq_getElem _ 0 (by wr_omega)] at hte
  have htu_mem_W : tu ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv :=
    Finset.mem_union_left _ (by simp [pathToRoot]; exact D.tree.ancestor_refl _)
  have htv_mem_W : tv ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv :=
    Finset.mem_union_right _ (by simp [pathToRoot]; exact D.tree.ancestor_refl _)
  have htu_verts : (H1 (nid tu)).verts = D.bag tu := by
    dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj tu]
    change (if tu ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert u (D.bag tu) else D.bag tu) = D.bag tu
    rw [ite_eq_left htu_mem_W]
    exact Finset.insert_eq_of_mem (D.toRootedTD.topNode_mem_bag hv.isAnn.1 (Finset.mem_range.mpr hu))
  have htu_edges : (H1 (nid tu)).edges = D.edges tu := by
    dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj tu]
  have hnbr : ∀ w ∈ (H1 (nid tu)).verts, (H1 (nid tu)).toSimpleGraph.Adj u w →
      w < s.n ∧
      let tw := top1.getD w 0
      tw < h.cap ∧
      (tw ≠ nid tu →
        (H1 tw).verts.card ≤ B ∧
        u ∈ (H1 tw).verts ∧ w ∈ (H1 tw).verts ∧
        (tw = top1.getD u 0 ∨ a.height.getD tw 0 < a.height.getD (top1.getD u 0) 0) ∧
        resIns.1.getD tw 0 = (H1 tw).verts.card ∧
        flatRow resIns.2.1 B tw = encodeBagRow B (H1 tw).verts ∧
        flatRow resIns.2.2 (B * B) tw = encodeClAdj B (H1 tw)) := by
    intro w hw_mem hadj
    rw [htu_verts] at hw_mem
    have hw_lt : w < s.n := Finset.mem_range.mp (hv.isAnn.1.1 tu hw_mem)
    have hwu : w ≠ u := hadj.1.symm
    wr_set tw_fin := D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hw_lt)
    have htw_eq : top1.getD w 0 = nid tw_fin := htop1_ne w hw_lt hwu
    refine ⟨hw_lt, by rw [htw_eq]; exact hcl.nid_lt tw_fin, fun hne => ?_⟩
    rw [htw_eq]
    have hanc : D.tree.Ancestor tw_fin tu :=
      D.toRootedTD.topNode_ancestor_of_mem_bag hv.isAnn.1 (Finset.mem_range.mpr hw_lt) hw_mem
    have htw_W : tw_fin ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv :=
      Finset.mem_union_left _ (by simp [pathToRoot]; exact hanc)
    have htw_verts : (H1 (nid tw_fin)).verts = insert u (D.bag tw_fin) := by
      dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj tw_fin]
      change (if tw_fin ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert u (D.bag tw_fin) else D.bag tw_fin) = _
      exact ite_eq_left htw_W
    have hcard : (H1 (nid tw_fin)).verts.card ≤ B := by
      rw [htw_verts]; have := hv.width_le tw_fin; have := Finset.card_insert_le u (D.bag tw_fin)
      unfold B dynBagCap dynEllAut; wr_omega
    have hht_or : nid tw_fin = top1.getD u 0 ∨
        a.height.getD (nid tw_fin) 0 < a.height.getD (top1.getD u 0) 0 := by
      by_cases hrt : tw_fin = D.tree.root
      · left; rw [hrt, htop1_u]
      · right
        rw [htop1_u]
        have hht_tw : a.height.getD (nid tw_fin) 0 = D.tree.height tw_fin := hcl.height_eq tw_fin
        have hht_rt : a.height.getD (nid D.tree.root) 0 = D.tree.height D.tree.root := hcl.height_eq D.tree.root
        rw [hht_tw, hht_rt]
        exact height_lt_of_proper_ancestor (D.tree.root_ancestor tw_fin) (Ne.symm hrt)
    have hslots := hins_at tw_fin
    exact ⟨hcard, by rw [htw_verts]; exact Finset.mem_insert_self _ _,
      by rw [htw_verts]; exact Finset.mem_insert_of_mem (D.toRootedTD.topNode_mem_bag hv.isAnn.1 _),
      hht_or, hslots.1, hslots.2.1, hslots.2.2⟩
  have hhtw : ∀ j < vs.length, (H1 (nid tu)).toSimpleGraph.Adj u (vs.getD j 0) →
      top1.getD (vs.getD j 0) 0 < h.cap := fun j hj hadj => by
    have hm : vs.getD j 0 ∈ (H1 (nid tu)).verts := by
      rw [List.getD_eq_getElem _ _ hj]; exact (Finset.mem_sort _).mp (List.getElem_mem hj)
    exact (hnbr _ hm hadj).2.1
  have hrel_len : resRel.2.length = h.cap * (B * B) :=
    relocModel_edges_len hins_len.2.2 (hcl.nid_lt tu) hhtw vs.length le_rfl
  have hedgF_len : edgesFinal.length = h.cap * (B * B) :=
    flatSetRow_length hrel_len (encodeClAdj_length B _) (hcl.nid_lt tv)
  have hrel_exact := relocModel_edges_exact (B := B) (tu := nid tu) (u := u) (topList := top1)
    (HOf := H1) (edgesFlat := resIns.2.2) (stInsSlotFinGraph_isCanonical hv.isAnn hu hv_lt nid (nid tu))
    vs.length le_rfl
  have hrel_edges_eq : ∀ x : Fin m, (resRel.1 (nid x)).edges =
      if x = tu then
        (D.edges tu).filter (fun e => ¬ ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
          D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hw) ≠ tu ∧ e = s(u, w))
      else
        D.edges x ∪ (D.edges tu).filter (fun e => ∃ w ∈ D.bag tu, ∃ hw : w < s.n,
          D.toRootedTD.topNode hv.isAnn.1 (Finset.mem_range.mpr hw) = x ∧ e = s(u, w)) := by
    intro x
    ext e
    by_cases hxtu : x = tu
    · subst hxtu
      rw [ite_eq_left rfl, Finset.mem_filter, hrel_exact.1 e, htu_edges]
      refine and_congr_right fun he_tu => ?_
      constructor
      · rintro hall ⟨w, hw_bag, hw, htw_ne, rfl⟩
        have hw_vs : w ∈ vs := (Finset.mem_sort _).mpr (htu_verts.symm ▸ hw_bag)
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw_vs
        have hgetD : vs.getD i 0 = w := by rw [List.getD_eq_getElem _ _ hi, hget]
        have hwu : w ≠ u := fun h => by
          subst h; exact (bagFinGraph_isCanonical (D.bag tu) (D.edges tu) s(w, w)
            (by rw [bagFinGraph_eq_mk_of_isAnnotatedTD hv.isAnn tu]; exact he_tu)).1 (Sym2.mk_isDiag_iff.mpr rfl)
        exact hall i hi ⟨by rw [hgetD, htop1_ne w hw hwu]; exact fun h => htw_ne (hcl.nid_inj h), by rw [hgetD]⟩
      · rintro hno i hi ⟨htop_ne, rfl⟩
        have hw_bag : vs.getD i 0 ∈ D.bag tu := by
          rw [← htu_verts, List.getD_eq_getElem _ _ hi]; exact (Finset.mem_sort _).mp (List.getElem_mem hi)
        have hw : vs.getD i 0 < s.n := Finset.mem_range.mp (hv.isAnn.1.1 tu hw_bag)
        have hwu : vs.getD i 0 ≠ u := fun h => by
          have h1 := bagFinGraph_isCanonical (D.bag tu) (D.edges tu) s(u, vs.getD i 0)
            (by rw [bagFinGraph_eq_mk_of_isAnnotatedTD hv.isAnn tu]; exact he_tu)
          exact h1.1 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        rw [htop1_ne _ hw hwu] at htop_ne
        exact hno ⟨vs.getD i 0, hw_bag, hw, fun h => htop_ne (congrArg nid h), rfl⟩
    · rw [ite_eq_right (fun h => absurd h hxtu), Finset.mem_union, Finset.mem_filter,
        hrel_exact.2 (nid x) (fun h => hxtu (hcl.nid_inj h)) e, htu_edges]
      have hx_e : (H1 (nid x)).edges = D.edges x := by
        dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj x]
      rw [hx_e]
      refine or_congr_right (and_congr_right fun he_tu => ?_)
      constructor
      · rintro ⟨i, hi, htop_eq, rfl⟩
        have hw_bag : vs.getD i 0 ∈ D.bag tu := by
          rw [← htu_verts, List.getD_eq_getElem _ _ hi]; exact (Finset.mem_sort _).mp (List.getElem_mem hi)
        have hw : vs.getD i 0 < s.n := Finset.mem_range.mp (hv.isAnn.1.1 tu hw_bag)
        have hwu : vs.getD i 0 ≠ u := fun h => by
          have h1 := bagFinGraph_isCanonical (D.bag tu) (D.edges tu) s(u, vs.getD i 0)
            (by rw [bagFinGraph_eq_mk_of_isAnnotatedTD hv.isAnn tu]; exact he_tu)
          exact h1.1 (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)
        rw [htop1_ne _ hw hwu] at htop_eq
        exact ⟨vs.getD i 0, hw_bag, hw, hcl.nid_inj htop_eq, rfl⟩
      · rintro ⟨w, hw_bag, hw, htw_eq, rfl⟩
        have hw_vs : w ∈ vs := (Finset.mem_sort _).mpr (htu_verts.symm ▸ hw_bag)
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hw_vs
        have hgetD : vs.getD i 0 = w := by rw [List.getD_eq_getElem _ _ hi, hget]
        have hwu : w ≠ u := fun h => by
          subst h; exact (bagFinGraph_isCanonical (D.bag tu) (D.edges tu) s(w, w)
            (by rw [bagFinGraph_eq_mk_of_isAnnotatedTD hv.isAnn tu]; exact he_tu)).1 (Sym2.mk_isDiag_iff.mpr rfl)
        exact ⟨i, hi, by rw [hgetD, htop1_ne w hw hwu, htw_eq], by rw [hgetD]⟩
  have hrel_verts : ∀ x : Fin m, (resRel.1 (nid x)).verts = D₁.bag x := fun x => by
    rw [relocModel_verts]; dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj x]
  have hrel_can_tv : (resRel.1 (nid tv)).IsCanonical :=
    relocModel_isCanonical (stInsSlotFinGraph_isCanonical hv.isAnn hu hv_lt nid)
      (fun j hj hadj hne => by
        have hm : vs.getD j 0 ∈ (H1 (nid tu)).verts := by
          rw [List.getD_eq_getElem _ _ hj]; exact (Finset.mem_sort _).mp (List.getElem_mem hj)
        have h := (hnbr _ hm hadj).2.2 hne
        exact ⟨h.2.1, h.2.2.1⟩) vs.length le_rfl (nid tv)
  have hfinal_at : ∀ x : Fin m,
      resIns.1.getD (nid x) 0 = (D₁.bag x).card ∧
      flatRow resIns.2.1 B (nid x) = encodeBagRow B (D₁.bag x) ∧
      flatRow resRel.2 (B * B) (nid x) = encodeClAdj B (resRel.1 (nid x)) ∧
      flatRow edgesFinal (B * B) (nid x) = encodeClAdj B (bagFinGraph (D₁.bag x) (D₁.edges x)) := by
    intro x
    have hsi := hins_at x
    have hv1 : (H1 (nid x)).verts = D₁.bag x := by
      dsimp only [H1]; rw [stInsSlotFinGraph_nid hv.isAnn hu hv_lt hcl.nid_inj x]
    have hrow_rel : flatRow resRel.2 (B * B) (nid x) = encodeClAdj B (resRel.1 (nid x)) :=
      relocModel_flatRow hins_len.2.2 (hcl.nid_lt tu) hhtw vs.length le_rfl (nid x) (hcl.nid_lt x) hsi.2.2
    refine ⟨hv1 ▸ hsi.1, hv1 ▸ hsi.2.1, hrow_rel, ?_⟩
    rw [bagFinGraph_eq_mk_of_isAnnotatedTD hD₁ x]
    by_cases hxtv : x = tv
    · subst hxtv
      rw [flatRow_flatSetRow_self hrel_len (encodeClAdj_length B _) (hcl.nid_lt tv)]
      congr 1; apply FinGraph.ext
      · exact hrel_verts tv
      · dsimp only [D₁, strengthenAnnTD]; rw [ite_eq_left rfl, hrel_edges_eq tv]
    · rw [flatRow_flatSetRow_ne hrel_len (encodeClAdj_length B _) (hcl.nid_lt tv) (hcl.nid_lt x)
        (fun h => hxtv (hcl.nid_inj h)), hrow_rel]
      congr 1; apply FinGraph.ext
      · exact hrel_verts x
      · dsimp only [D₁, strengthenAnnTD]; rw [ite_eq_right (fun h => absurd h hxtv), hrel_edges_eq x]
  have htop_D₁ : ∀ w (hw : w < s.n),
      top1.getD w h.cap = nid (D₁.toRootedTD.topNode hD₁.1 (Finset.mem_range.mpr hw)) := by
    intro w hw
    have hget : top1.getD w h.cap = top1.getD w 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
    rw [hget]
    by_cases hwu : w = u
    · subst hwu; rw [htop1_u]
      have hroot_W : D.tree.root ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv :=
        Finset.mem_union_left _ (by simp [pathToRoot]; exact D.tree.root_ancestor _)
      have hu_root : w ∈ D₁.bag D.tree.root := by
        change w ∈ if D.tree.root ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert w (D.bag D.tree.root) else _
        rw [ite_eq_left hroot_W]; exact Finset.mem_insert_self _ _
      have htop_eq := D.tree.ancestor_antisymm
        (D₁.toRootedTD.topNode_ancestor_of_mem_bag hD₁.1 (Finset.mem_range.mpr hw) hu_root)
        (D.tree.root_ancestor _)
      rw [htop_eq]
    · rw [htop1_ne w hw hwu]
      have hbag_iff : ∀ t, w ∈ D₁.bag t ↔ w ∈ D.bag t := fun t => by
        change w ∈ (if t ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert u (D.bag t) else D.bag t) ↔ _
        split_ifs <;> simp [hwu]
      have htop_eq := D.tree.ancestor_antisymm
        (D₁.toRootedTD.topNode_ancestor_of_mem_bag hD₁.1 (Finset.mem_range.mpr hw)
          ((hbag_iff _).mpr (D.toRootedTD.topNode_mem_bag hv.isAnn.1 _)))
        (D.toRootedTD.topNode_ancestor_of_mem_bag hv.isAnn.1 (Finset.mem_range.mpr hw)
          ((hbag_iff _).mp (D₁.toRootedTD.topNode_mem_bag hD₁.1 _)))
      rw [htop_eq]
  have hret : ∀ idx < h.cap, (∀ x : Fin m, nid x ≠ idx) → resIns.1.getD idx 0 = 0 := by
    intro idx hidx hno
    have hnot : idx ∉ W_ids := by
      intro hm; rcases List.mem_map.mp hm with ⟨x, _, hx⟩; exact hno x hx
    rw [(hins_slots.1 idx hidx hnot).1]
    exact (hv.retired_zero idx hidx hno).1
  have hu_tv : u ∈ D₁.bag tv := by
    change u ∈ if tv ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert u (D.bag tv) else _
    rw [ite_eq_left htv_mem_W]; exact Finset.mem_insert_self _ _
  have hv_tv : v ∈ D₁.bag tv := by
    change v ∈ if tv ∈ pathToRoot D.tree tu ∪ pathToRoot D.tree tv then insert u (D.bag tv) else _
    rw [ite_eq_left htv_mem_W]
    exact Finset.mem_insert_of_mem (D.toRootedTD.topNode_mem_bag hv.isAnn.1 (Finset.mem_range.mpr hv_lt))
  exact ⟨hins_len.1, hins_len.2.1, hrel_len, hedgF_len, htop1_len, hnbr, hfinal_at,
    hrel_can_tv, hrel_verts tv, hu_tv, hv_tv, htop_D₁, hret⟩


end StrengthenBridge

end MinorDecomp.Dyn
