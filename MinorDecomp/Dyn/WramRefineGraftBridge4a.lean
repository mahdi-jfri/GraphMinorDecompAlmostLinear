module

public import MinorDecomp.Dyn.WramRefineGraftBridge3k
public import MinorDecomp.Dyn.WramRefineGraftInstall2
import MinorDecomp.Wram.FastArithHook

/-!
# Refinement Graft — Phase 4a Semantic Bridge (Global Geometry Installation & Retirement)

This file bridges the first half of Phase 4 (`refGraftPopFreeIds`, 3× `refGraftRemapPtrArr`,
`refGraftFillAppNewPar`, `tdInstallNodes`, `tdReattachApps`, `refGraftRetireExp`) from a
`RefGraftLocalTDOut` (`Bridge3i`/`Bridge3k`) and active TD `RefGraftActiveTD` (`WramRefineGraftMath`)
into the newly installed global geometry `RefGraftPhase4aOut`:
1. `installNodesModel_getD`, `reattachAppsModel_getD`, `refGraftRetireExpModel_getD`: exact
   pointwise lookup and free-stack update lemmas for the Phase 4a pure models.
2. `encodeClAdj_empty`: empty-edge adjacency matrix equals `List.replicate (B * B) 0`.
3. `RefGraftPhase4aOut` & `refGraft_phase4a_spec`: constructs `m'`, `eLoc : Fin m' ≃ RefGraftLocV`,
   `D'_td : RootedTD (Fin m')`, `nid' : Fin m' → ℕ`, proving `RefGraftTDIso` to `refGraftFinal`,
   exact global `par`/`left`/`right`/`bagLen`/`bag`/`edges` (zeroed on new nodes, preserved on kept
   nodes), exact `height0` preservation on kept nodes, exact free-stack partition and `retired_zero`,
   and all Phase 4a WRAM precondition checks.
-/

namespace MinorDecomp.Dyn

open RootedTD
open scoped Classical

/-! ## Section 1: Pointwise Lookup Lemmas for Phase 4a Models -/

section RefGraftPhase4aHelpers

/-- Pointwise lookup for `installNodesModel` on all 6 geometry arrays. -/
public lemma installNodesModel_getD {cap B m : ℕ}
    {nodes nPar nLeft nRight nBL nBag nEdges : List ℕ} {g : TdGeomArrays}
    (hpar : g.parList.length = cap) (hl : g.leftList.length = cap)
    (hr : g.rightList.length = cap) (hbl : g.blList.length = cap)
    (hbag : g.bagFlat.length = cap * B) (hedg : g.edgesFlat.length = cap * (B * B))
    (hnBag : nBag.length = m * B) (hnEdg : nEdges.length = m * (B * B))
    (hnd : (nodes.take m).Nodup) (hnodes_len : m ≤ nodes.length)
    (hx_lt : ∀ i < m, nodes.getD i 0 < cap) :
    ∀ k ≤ m,
      let g' := installNodesModel B nodes nPar nLeft nRight nBL nBag nEdges g k
      (∀ i < k,
        let s := nodes.getD i 0
        g'.parList.getD s cap = nPar.getD i 0 ∧
        g'.leftList.getD s cap = nLeft.getD i 0 ∧
        g'.rightList.getD s cap = nRight.getD i 0 ∧
        g'.blList.getD s 0 = nBL.getD i 0 ∧
        flatRow g'.bagFlat B s = flatRow nBag B i ∧
        flatRow g'.edgesFlat (B * B) s = flatRow nEdges (B * B) i) ∧
      (∀ s < cap, (∀ i < k, nodes.getD i 0 ≠ s) →
        g'.parList.getD s cap = g.parList.getD s cap ∧
        g'.leftList.getD s cap = g.leftList.getD s cap ∧
        g'.rightList.getD s cap = g.rightList.getD s cap ∧
        g'.blList.getD s 0 = g.blList.getD s 0 ∧
        flatRow g'.bagFlat B s = flatRow g.bagFlat B s ∧
        flatRow g'.edgesFlat (B * B) s = flatRow g.edgesFlat (B * B) s) := by
  have hnod_inj : ∀ i1 < m, ∀ i2 < m, nodes.getD i1 0 = nodes.getD i2 0 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    have hg1 : (nodes.take m)[i1]'(by rw [List.length_take]; wr_omega) = nodes.getD i1 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    have hg2 : (nodes.take m)[i2]'(by rw [List.length_take]; wr_omega) = nodes.getD i2 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    exact (List.Nodup.getElem_inj_iff hnd).mp (hg1.trans (heq.trans hg2.symm))
  intro k; induction k with
  | zero => intro _; exact ⟨fun _ h => by wr_omega, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨hprev_in, hprev_out⟩ := ih (by wr_omega)
    obtain ⟨hpL, hlL, hrL, hblL, hbfL, hefL⟩ :=
      installNodesModel_lengths hpar hl hr hbl hbag hedg hnBag hnEdg hx_lt (k := k) (by wr_omega)
    wr_set gK := installNodesModel B nodes nPar nLeft nRight nBL nBag nEdges g k
    wr_set xk := nodes.getD k 0
    have hxk : xk < cap := hx_lt k (by wr_omega)
    have hbag_row_len : (flatRow nBag B k).length = B := flatRow_length hnBag (by wr_omega)
    have hedg_row_len : (flatRow nEdges (B * B) k).length = B * B := flatRow_length hnEdg (by wr_omega)
    have hset_get : ∀ (L : List ℕ) (dflt x v s : ℕ), L.length = cap → x < cap → s < cap →
        (L.set x v).getD s dflt = if s = x then v else L.getD s dflt := fun L dflt x v s hL hx hs => by
      by_cases hsx : s = x
      · subst hsx; simp only [↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hL]; exact hs), List.getElem_set_self]
      · simp only [hsx, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hL]; exact hs),
          List.getElem_set_ne (Ne.symm hsx), ← List.getD_eq_getElem _ _ (by rw [hL]; exact hs)]
    dsimp only [installNodesModel, installOneNode]
    constructor
    · intro i hi
      have hsi : nodes.getD i 0 < cap := hx_lt i (by wr_omega)
      by_cases hik : i = k
      · subst hik
        have hself : nodes.getD i 0 = xk := rfl
        refine ⟨by rw [hset_get _ _ _ _ _ hpL hxk hsi]; simp only [hself, ↓reduceIte],
          by rw [hset_get _ _ _ _ _ hlL hxk hsi]; simp only [hself, ↓reduceIte],
          by rw [hset_get _ _ _ _ _ hrL hxk hsi]; simp only [hself, ↓reduceIte],
          by rw [hset_get _ _ _ _ _ hblL hxk hsi]; simp only [hself, ↓reduceIte],
          flatRow_flatSetRow_self hbfL hbag_row_len hxk,
          flatRow_flatSetRow_self hefL hedg_row_len hxk⟩
      · have hne : nodes.getD i 0 ≠ xk := fun he => hik (hnod_inj i (by wr_omega) k (by wr_omega) he)
        have hp := hprev_in i (by wr_omega)
        refine ⟨by rw [hset_get _ _ _ _ _ hpL hxk hsi]; simp only [hne, ↓reduceIte]; exact hp.1,
          by rw [hset_get _ _ _ _ _ hlL hxk hsi]; simp only [hne, ↓reduceIte]; exact hp.2.1,
          by rw [hset_get _ _ _ _ _ hrL hxk hsi]; simp only [hne, ↓reduceIte]; exact hp.2.2.1,
          by rw [hset_get _ _ _ _ _ hblL hxk hsi]; simp only [hne, ↓reduceIte]; exact hp.2.2.2.1,
          (flatRow_flatSetRow_ne hbfL hbag_row_len hxk hsi hne).trans hp.2.2.2.2.1,
          (flatRow_flatSetRow_ne hefL hedg_row_len hxk hsi hne).trans hp.2.2.2.2.2⟩
    · intro s hs hnot
      have hne : s ≠ xk := Ne.symm (hnot k (Nat.lt_succ_self k))
      have hp := hprev_out s hs (fun i hi => hnot i (Nat.lt_succ_of_lt hi))
      refine ⟨by rw [hset_get _ _ _ _ _ hpL hxk hs]; simp only [hne, ↓reduceIte]; exact hp.1,
        by rw [hset_get _ _ _ _ _ hlL hxk hs]; simp only [hne, ↓reduceIte]; exact hp.2.1,
        by rw [hset_get _ _ _ _ _ hrL hxk hs]; simp only [hne, ↓reduceIte]; exact hp.2.2.1,
        by rw [hset_get _ _ _ _ _ hblL hxk hs]; simp only [hne, ↓reduceIte]; exact hp.2.2.2.1,
        (flatRow_flatSetRow_ne hbfL hbag_row_len hxk hs hne).trans hp.2.2.2.2.1,
        (flatRow_flatSetRow_ne hefL hedg_row_len hxk hs hne).trans hp.2.2.2.2.2⟩

/-- Pointwise lookup for `reattachAppsModel`. -/
public lemma reattachAppsModel_getD {cap m : ℕ} {appNodes appNewPar parList : List ℕ}
    (hpar : parList.length = cap) (hnd : (appNodes.take m).Nodup) (hlen : m ≤ appNodes.length)
    (hlt : ∀ i < m, appNodes.getD i 0 < cap) :
    ∀ k ≤ m,
      let p' := reattachAppsModel appNodes appNewPar parList k
      (∀ i < k, p'.getD (appNodes.getD i 0) cap = appNewPar.getD i 0) ∧
      (∀ s < cap, (∀ i < k, appNodes.getD i 0 ≠ s) → p'.getD s cap = parList.getD s cap) := by
  have hnod_inj : ∀ i1 < m, ∀ i2 < m, appNodes.getD i1 0 = appNodes.getD i2 0 → i1 = i2 := by
    intro i1 h1 i2 h2 heq
    have hg1 : (appNodes.take m)[i1]'(by rw [List.length_take]; wr_omega) = appNodes.getD i1 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    have hg2 : (appNodes.take m)[i2]'(by rw [List.length_take]; wr_omega) = appNodes.getD i2 0 := by
      rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
    exact (List.Nodup.getElem_inj_iff hnd).mp (hg1.trans (heq.trans hg2.symm))
  intro k; induction k with
  | zero => intro _; exact ⟨fun _ h => by wr_omega, fun _ _ _ => rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨hin, hout⟩ := ih (by wr_omega)
    have hpL : (reattachAppsModel appNodes appNewPar parList k).length = cap := by
      rw [reattachAppsModel_length, hpar]
    dsimp only [reattachAppsModel]
    constructor
    · intro i hi
      have hsi : appNodes.getD i 0 < cap := hlt i (by wr_omega)
      by_cases hik : i = k
      · subst hik
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hsi), List.getElem_set_self]
      · have hne : appNodes.getD i 0 ≠ appNodes.getD k 0 := fun he => hik (hnod_inj i (by wr_omega) k (by wr_omega) he)
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hsi),
          List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hpL]; exact hsi)]
        exact hin i (by wr_omega)
    · intro s hs hnot
      have hne : s ≠ appNodes.getD k 0 := Ne.symm (hnot k (Nat.lt_succ_self k))
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hpL]; exact hs),
        List.getElem_set_ne (Ne.symm hne), ← List.getD_eq_getElem _ _ (by rw [hpL]; exact hs)]
      exact hout s hs (fun i hi => hnot i (Nat.lt_succ_of_lt hi))

/-- Pointwise lookup and exact free-stack prefix for `refGraftRetireExpModel`. -/
public lemma refGraftRetireExpModel_spec {nFree0 cap nExp : ℕ}
    {expNodes bl0 par0 left0 right0 free0 : List ℕ}
    (hbl : bl0.length = cap) (hpar : par0.length = cap)
    (hl : left0.length = cap) (hr : right0.length = cap) (hfr : free0.length = cap)
    (hfree_le : nFree0 + nExp ≤ cap) (hexp_len : nExp ≤ expNodes.length)
    (hexp_lt : ∀ i < nExp, expNodes.getD i 0 < cap) :
    ∀ k ≤ nExp,
      let st := refGraftRetireExpModel nFree0 cap expNodes k (bl0, par0, left0, right0, free0)
      (∀ i < k,
        let s := expNodes.getD i 0
        st.1.getD s 0 = 0 ∧ st.2.1.getD s cap = cap ∧
        st.2.2.1.getD s cap = cap ∧ st.2.2.2.1.getD s cap = cap) ∧
      (∀ s < cap, (∀ i < k, expNodes.getD i 0 ≠ s) →
        st.1.getD s 0 = bl0.getD s 0 ∧ st.2.1.getD s cap = par0.getD s cap ∧
        st.2.2.1.getD s cap = left0.getD s cap ∧ st.2.2.2.1.getD s cap = right0.getD s cap) ∧
      st.2.2.2.2.take (nFree0 + k) = free0.take nFree0 ++ expNodes.take k := by
  intro k; induction k with
  | zero =>
    intro _; dsimp only [refGraftRetireExpModel]
    exact ⟨fun _ h => by wr_omega, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
      by simp only [Nat.add_zero, List.take_zero, List.append_nil]⟩
  | succ k ih =>
    intro hk
    obtain ⟨hin, hout, htake⟩ := ih (by wr_omega)
    obtain ⟨hbL, hpL, hlL, hrL, hfL⟩ := refGraftRetireExpModel_lengths nFree0 cap expNodes bl0 par0 left0 right0 free0 k
    rw [hbl] at hbL; rw [hpar] at hpL; rw [hl] at hlL; rw [hr] at hrL; rw [hfr] at hfL
    have htk : expNodes.getD k 0 < cap := hexp_lt k (by wr_omega)
    have hset_get : ∀ (L : List ℕ) (dflt x v s : ℕ), L.length = cap → x < cap → s < cap →
        (L.set x v).getD s dflt = if s = x then v else L.getD s dflt := fun L dflt x v s hL hx hs => by
      by_cases hsx : s = x
      · subst hsx; simp only [↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hL]; exact hs), List.getElem_set_self]
      · simp only [hsx, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hL]; exact hs),
          List.getElem_set_ne (Ne.symm hsx), ← List.getD_eq_getElem _ _ (by rw [hL]; exact hs)]
    dsimp only [refGraftRetireExpModel]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      have hsi := hexp_lt i (by wr_omega)
      by_cases heq : expNodes.getD i 0 = expNodes.getD k 0
      · exact ⟨by rw [hset_get _ _ _ _ _ hbL htk hsi]; simp only [heq, ↓reduceIte],
          by rw [hset_get _ _ _ _ _ hpL htk hsi]; simp only [heq, ↓reduceIte],
          by rw [hset_get _ _ _ _ _ hlL htk hsi]; simp only [heq, ↓reduceIte],
          by rw [hset_get _ _ _ _ _ hrL htk hsi]; simp only [heq, ↓reduceIte]⟩
      · have hik : i ≠ k := fun h => heq (by rw [h])
        have hp := hin i (by wr_omega)
        exact ⟨by rw [hset_get _ _ _ _ _ hbL htk hsi]; simp only [heq, ↓reduceIte]; exact hp.1,
          by rw [hset_get _ _ _ _ _ hpL htk hsi]; simp only [heq, ↓reduceIte]; exact hp.2.1,
          by rw [hset_get _ _ _ _ _ hlL htk hsi]; simp only [heq, ↓reduceIte]; exact hp.2.2.1,
          by rw [hset_get _ _ _ _ _ hrL htk hsi]; simp only [heq, ↓reduceIte]; exact hp.2.2.2⟩
    · intro s hs hnot
      have hne : s ≠ expNodes.getD k 0 := Ne.symm (hnot k (Nat.lt_succ_self k))
      have hp := hout s hs (fun i hi => hnot i (Nat.lt_succ_of_lt hi))
      exact ⟨by rw [hset_get _ _ _ _ _ hbL htk hs]; simp only [hne, ↓reduceIte]; exact hp.1,
        by rw [hset_get _ _ _ _ _ hpL htk hs]; simp only [hne, ↓reduceIte]; exact hp.2.1,
        by rw [hset_get _ _ _ _ _ hlL htk hs]; simp only [hne, ↓reduceIte]; exact hp.2.2.1,
        by rw [hset_get _ _ _ _ _ hrL htk hs]; simp only [hne, ↓reduceIte]; exact hp.2.2.2⟩
    · wr_set frK := (refGraftRetireExpModel nFree0 cap expNodes k (bl0, par0, left0, right0, free0)).2.2.2.2
      apply List.ext_getElem
      · simp only [List.length_take, List.length_set, List.length_append, hfL, hfr]; wr_omega
      · intro j hj1 hj2
        rw [List.getElem_take, List.getElem_set]
        have hj_lt : j < nFree0 + (k + 1) := by rw [List.length_take, List.length_set, hfL] at hj1; wr_omega
        by_cases hjk : j = nFree0 + k
        · subst hjk; simp only [↓reduceIte]
          have hlen1 : (free0.take nFree0).length = nFree0 := by rw [List.length_take, hfr]; wr_omega
          rw [List.getElem_append_right (by wr_omega), List.getElem_take,
            List.getD_eq_getElem _ _ (by wr_omega)]
          congr 1; wr_omega
        · simp only [Ne.symm hjk, ↓reduceIte]
          have hlt : j < nFree0 + k := by wr_omega
          have hget : frK[j]'(by wr_omega) = (free0.take nFree0 ++ expNodes.take k)[j]'(by
              rw [List.length_append, List.length_take, List.length_take, hfr]; wr_omega) := by
            have h1 : frK[j]'(by wr_omega) = (frK.take (nFree0 + k))[j]'(by rw [List.length_take, hfL]; wr_omega) := by
              rw [List.getElem_take]
            rw [h1]; simp only [htake]
          rw [hget]
          have hlen1 : (free0.take nFree0).length = nFree0 := by rw [List.length_take, hfr]; wr_omega
          by_cases hjn : j < nFree0
          · rw [List.getElem_append_left (by wr_omega), List.getElem_append_left (by wr_omega)]
          · rw [List.getElem_append_right (by wr_omega), List.getElem_append_right (by wr_omega),
              List.getElem_take, List.getElem_take]

/-- The adjacency encoding of a `FinGraph` with empty edge set is all zeros. -/
public lemma encodeClAdj_empty (B : ℕ) (S : Finset ℕ) :
    encodeClAdj B ⟨S, ∅⟩ = List.replicate (B * B) 0 := by
  unfold encodeClAdj
  apply List.ext_getElem
  · simp
  · intro idx h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    cases (S.sort (· ≤ ·))[idx / B]? with
    | none => rfl
    | some u =>
      cases (S.sort (· ≤ ·))[idx % B]? with
      | none => rfl
      | some v =>
        simp [FinGraph.toSimpleGraph]

/-- Transporting a `RootedTD W` along an equivalence `e : W' ≃ W` yields an isomorphic `RootedTD W'`. -/
@[expose] public def rootedTDTransport {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (D : RootedTD W) (e : W' ≃ W) : RootedTD W' where
  tree :=
    { root := e.symm D.tree.root
      parent := fun u => (D.tree.parent (e u)).map e.symm
      parent_root := by simp [D.tree.parent_root]
      reaches_root := fun u => by
        obtain ⟨k, hk⟩ := D.tree.reaches_root (e u)
        refine ⟨k, ?_⟩
        have hstep : ∀ n x, (parentStep (fun w => (D.tree.parent (e w)).map e.symm))^[n] (some x) =
            ((parentStep D.tree.parent)^[n] (some (e x))).map e.symm := by
          intro n; induction n with
          | zero => intro x; simp
          | succ n ih =>
            intro x
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            change _ = ((parentStep D.tree.parent)^[n] (D.tree.parent (e x))).map e.symm
            cases hp : D.tree.parent (e x) with
            | none =>
              have hnone : ∀ (f : W → Option W) m, (parentStep f)^[m] none = none := fun f m => by
                induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
              have hnone' : ∀ (f : W' → Option W') m, (parentStep f)^[m] none = none := fun f m => by
                induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
              simp only [parentStep, Option.bind_some, hp, Option.map_none]
              rw [hnone, hnone']; rfl
            | some q =>
              simp only [parentStep, Option.bind_some, hp, Option.map_some]
              rw [ih (e.symm q), e.apply_symm_apply]
        rw [hstep k u, hk]; rfl }
  bag := fun u => D.bag (e u)

@[expose] public def rootedTDTransport_iso {W W' : Type*} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    (D : RootedTD W) (e : W' ≃ W) : RefGraftTDIso (rootedTDTransport D e) D where
  equiv := e
  map_root := e.apply_symm_apply _
  map_parent := fun u => by
    change D.tree.parent (e u) = ((D.tree.parent (e u)).map e.symm).map e
    rw [Option.map_map]
    have hc : e ∘ e.symm = id := funext e.apply_symm_apply
    rw [hc, Option.map_id]; rfl
  map_bag := fun _ => rfl

/-- Composition of two `RefGraftTDIso` isomorphisms (polymorphic in intermediate instances). -/
@[expose] public def refGraftTDIso_trans
    {W₁ W₂ W₃ : Type*} [Fintype W₁] [DecidableEq W₁]
    {i2a : Fintype W₂} {d2a : DecidableEq W₂} {i2b : Fintype W₂} {d2b : DecidableEq W₂}
    [Fintype W₃] [DecidableEq W₃]
    {D₁ : RootedTD W₁} {D₂ : RootedTD W₂} {D₃ : RootedTD W₃}
    (f : @RefGraftTDIso W₁ W₂ _ _ i2a d2a D₁ D₂)
    (g : @RefGraftTDIso W₂ W₃ i2b d2b _ _ D₂ D₃) : RefGraftTDIso D₁ D₃ := by
  have hi : i2a = i2b := Subsingleton.elim _ _
  have hd : d2a = d2b := Subsingleton.elim _ _
  subst hi; subst hd
  exact
    { equiv := f.equiv.trans g.equiv
      map_root := by simp only [Equiv.trans_apply, f.map_root, g.map_root]
      map_parent := fun u => by
        simp only [Equiv.trans_apply, g.map_parent, f.map_parent, Option.map_map]; rfl
      map_bag := fun u => by simp only [Equiv.trans_apply, g.map_bag, f.map_bag] }

end RefGraftPhase4aHelpers

/-! ## Section 2: Phase 4a Semantic Bundle & Theorem (`refGraft_phase4a_spec`) -/

section RefGraftPhase4aSpec

/-- Output bundle of Phase 4a (global geometry installation & exploration retirement), handed to
`WramRefineGraftBridge4b` for BFS ordering, depths, heights, `top`, and edge placement. -/
public structure RefGraftPhase4aOut {m ms capIn capX : ℕ}
    (G : SimpleGraph ℕ) (VG : Finset ℕ) (AT : AnnotatedTD (Fin m))
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (Tpref : Finset (Fin m)) (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {k c : ℕ} (X : Finset ℕ)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (n B BX cap mLive root nFree nTot nBlk S_base localCap : ℕ)
    (nid : Fin m → ℕ) (blkL : List ℕ)
    (D_s : RootedTD (Fin ms))
    (inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (out3b : RefGraftLocalTDOut G VG AT hAT hbin Tpref hpref hne X hmin
      n B BX cap nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a)
    (g2 : TdGeomArrays) (height0 free2 : List ℕ) (nFree' rootG : ℕ) where
  m' : ℕ
  eLoc : Fin m' ≃ RefGraftLocV G VG AT.toRootedTD Tpref X out3b.kNew
  D'_td : RootedTD (Fin m')
  nid' : Fin m' → ℕ
  hm'_eq : m' = m - nTot + out3b.kNew
  hfree_sum : m' + nFree' = cap
  hiso : Nonempty (RefGraftTDIso D'_td
    (refGraftFinal hAT.1 hbin hpref hne hmin (expandedTD hIn hExp hmX_le) hbinX p3a.leafOf p3a.xsOf).toRootedTD)
  hrootG : rootG = nid' D'_td.tree.root
  hrootG_lt : rootG < cap
  hnid'_inj : Function.Injective nid'
  hnid'_lt : ∀ y : Fin m', nid' y < cap
  hpar_len : g2.parList.length = cap
  hleft_len : g2.leftList.length = cap
  hright_len : g2.rightList.length = cap
  hbl_len : g2.blList.length = cap
  hbag_len : g2.bagFlat.length = cap * B
  hedges_len : g2.edgesFlat.length = cap * (B * B)
  hfree_len : free2.length = cap
  hnode : ∀ y : Fin m',
    (D'_td.bag y).card ≤ B ∧
    g2.blList.getD (nid' y) 0 = (D'_td.bag y).card ∧
    flatRow g2.bagFlat B (nid' y) = encodeBagRow B (D'_td.bag y) ∧
    (match D'_td.tree.parent y with
      | none => g2.parList.getD (nid' y) cap = cap
      | some p => g2.parList.getD (nid' y) cap = nid' p) ∧
    g2.leftList.getD (nid' y) cap ≤ cap ∧ g2.rightList.getD (nid' y) cap ≤ cap ∧
    (g2.leftList.getD (nid' y) cap < cap → ∃ c : Fin m', nid' c = g2.leftList.getD (nid' y) cap ∧ D'_td.tree.parent c = some y) ∧
    (g2.rightList.getD (nid' y) cap < cap → ∃ c : Fin m', nid' c = g2.rightList.getD (nid' y) cap ∧ D'_td.tree.parent c = some y) ∧
    (g2.leftList.getD (nid' y) cap < cap → g2.rightList.getD (nid' y) cap < cap →
      g2.leftList.getD (nid' y) cap ≠ g2.rightList.getD (nid' y) cap) ∧
    (∀ c : Fin m', D'_td.tree.parent c = some y →
      nid' c = g2.leftList.getD (nid' y) cap ∨ nid' c = g2.rightList.getD (nid' y) cap)
  hnew_root : ∃ u : Fin out3b.kNew, eLoc D'_td.tree.root = Sum.inl u
  hnew_parent : ∀ c p : Fin m', D'_td.tree.parent c = some p →
    (∃ u, eLoc c = Sum.inl u) → (∃ v, eLoc p = Sum.inl v)
  hnew_edges_zero : ∀ y : Fin m', (∃ u, eLoc y = Sum.inl u) →
    flatRow g2.edgesFlat (B * B) (nid' y) = encodeClAdj B ⟨D'_td.bag y, ∅⟩
  hkept_spec : ∀ (y : Fin m') (x : { x : Fin m // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x }),
    eLoc y = Sum.inr x →
    nid' y = nid x.1 ∧
    D'_td.bag y = AT.bag x.1 ∧
    D'_td.adhesion y = AT.toRootedTD.adhesion x.1 ∧
    flatRow g2.edgesFlat (B * B) (nid' y) = encodeClAdj B (bagFinGraph (AT.bag x.1) (AT.edges x.1)) ∧
    height0.getD (nid' y) 0 = D'_td.tree.height y ∧
    (∀ c' : Fin m', D'_td.tree.parent c' = some y → ∃ c : Fin m, nid c = nid' c' ∧ AT.tree.parent c = some x.1) ∧
    (∀ c : Fin m, AT.tree.parent c = some x.1 → ∃ c' : Fin m', nid' c' = nid c ∧ D'_td.tree.parent c' = some y)
  hkept_blk_iff : ∀ y : Fin m',
    (∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid' y = nid b) ↔
    (∃ p : Fin m', D'_td.tree.parent y = some p ∧ (∃ u, eLoc p = Sum.inl u) ∧ ¬ (∃ v, eLoc y = Sum.inl v))
  hfree_nodup : (free2.take nFree').Nodup
  hfree_sub : ∀ s ∈ free2.take nFree', s < cap ∧ ∀ y : Fin m', nid' y ≠ s
  hfree_part : ∀ s < cap, (∃ y : Fin m', nid' y = s) ∨ s ∈ free2.take nFree'
  hret_zero : ∀ s < cap, (∀ y : Fin m', nid' y ≠ s) → g2.blList.getD s 0 = 0 ∧ g2.parList.getD s cap = cap

/-- Kept-subtree heights are preserved under `rootedTDTransport`. -/
public lemma refGraft_phase4a_kept_height {m ms capIn capX : ℕ}
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD (Fin m)}
    {Tpref : Finset (Fin m)} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap nTot nBlk S_base localCap : ℕ}
    {nid : Fin m → ℕ} {blkL : List ℕ}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hblkL_len : nBlk ≤ blkL.length)
    (hblkL_mem : ∀ s, s ∈ blkL.take nBlk ↔ ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, nid b = s)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (out3b : RefGraftLocalTDOut G VG AT hAT hbin Tpref hpref hne X hmin
      n B BX cap nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a)
    {m' : ℕ} (eLoc : Fin m' ≃ RefGraftLocV G VG AT.toRootedTD Tpref X out3b.kNew)
    (x : { x : Fin m // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x }) :
    (rootedTDTransport out3b.D_loc eLoc).tree.height (eLoc.symm (Sum.inr x)) = AT.tree.height x.1 := by
  let D := AT.toRootedTD
  let D'_td := rootedTDTransport out3b.D_loc eLoc
  let KeptT := { x : Fin m // ∃ b ∈ blockages G VG D Tpref X, AT.tree.Ancestor b x }
  induction h : AT.tree.height x.1 using Nat.strongRecOn generalizing x with
  | ind n ih =>
    have hch_eq : D'_td.tree.children (eLoc.symm (Sum.inr x)) =
        (AT.tree.children x.1).attach.image (fun ⟨c, hc⟩ =>
          eLoc.symm (Sum.inr ⟨c, x.2.choose, x.2.choose_spec.1,
            AT.tree.ancestor_trans x.2.choose_spec.2 (AT.tree.ancestor_of_parent ((AT.tree.mem_children_iff).mp hc))⟩)) := by
      ext w; simp only [D'_td.tree.mem_children_iff, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · intro hpw
        have hpw_loc : out3b.D_loc.tree.parent (eLoc w) = some (Sum.inr x) := by
          have := (rootedTDTransport_iso out3b.D_loc eLoc).map_parent w
          dsimp only [rootedTDTransport_iso] at this
          rw [hpw, Option.map_some, eLoc.apply_symm_apply] at this; exact this
        cases hw : eLoc w with
        | inl u =>
          rw [hw] at hpw_loc
          by_cases hur : u = out3b.rootLoc
          · rw [hur, ← out3b.hroot_eq, out3b.D_loc.tree.parent_root] at hpw_loc; cases hpw_loc
          · obtain ⟨p, _, hp_eq⟩ := out3b.hpar_new_some u hur; rw [hp_eq] at hpw_loc; cases hpw_loc
        | inr z =>
          rw [hw] at hpw_loc
          by_cases hzb : z.1 ∈ blockages G VG D Tpref X
          · have hmem : nid z.1 ∈ blkL.take nBlk := (hblkL_mem (nid z.1)).mpr ⟨z.1, hzb, rfl⟩
            rw [List.mem_iff_getElem] at hmem; obtain ⟨bIdx, hbIdx, hbEq⟩ := hmem
            rw [List.length_take] at hbIdx
            have hbEq' : blkL.getD bIdx 0 = nid z.1 := by
              rw [List.getD_eq_getElem _ _ (by wr_omega)]; rwa [List.getElem_take] at hbEq
            obtain ⟨p, _, hp_eq⟩ := out3b.hpar_blk bIdx (by wr_omega) z.1 hbEq' hzb
            have hz_eq : z = ⟨z.1, z.1, hzb, AT.tree.ancestor_refl z.1⟩ := rfl
            rw [hz_eq, hp_eq] at hpw_loc; cases hpw_loc
          · obtain ⟨q, hqp, hparq⟩ := out3b.hpar_kept_nonblk z hzb
            rw [hparq] at hpw_loc
            have hqx : q = x := Sum.inr.inj (Option.some.inj hpw_loc)
            subst hqx
            refine ⟨⟨z.1, (AT.tree.mem_children_iff).mpr hqp⟩, ?_⟩
            apply eLoc.injective; rw [eLoc.apply_symm_apply, hw]
      · rintro ⟨⟨c, hc⟩, rfl⟩
        have hcp : AT.tree.parent c = some x.1 := (AT.tree.mem_children_iff).mp hc
        have hcb : c ∉ blockages G VG D Tpref X := fun hcB => by
          have hbx := x.2.choose_spec
          have hbc_eq := refGraft_blockages_eq_of_common_desc hpref hne hbx.1 hcB
            (AT.tree.ancestor_trans hbx.2 (AT.tree.ancestor_of_parent hcp)) (AT.tree.ancestor_refl c)
          subst hbc_eq
          have := AT.tree.depth_le_of_ancestor hbx.2
          have := AT.tree.depth_eq_succ_of_parent hcp; wr_omega
        wr_set cz : KeptT := ⟨c, x.2.choose, x.2.choose_spec.1,
          AT.tree.ancestor_trans x.2.choose_spec.2 (AT.tree.ancestor_of_parent hcp)⟩
        obtain ⟨q, hqp, hparq⟩ := out3b.hpar_kept_nonblk cz hcb
        have hqx : q = x := Subtype.ext (Option.some.inj (hqp.symm.trans hcp))
        subst hqx
        change (out3b.D_loc.tree.parent (eLoc (eLoc.symm (Sum.inr cz)))).map eLoc.symm = _
        rw [eLoc.apply_symm_apply, hparq]; rfl
    by_cases hch0 : AT.tree.children x.1 = ∅
    · have hch0' : D'_td.tree.children (eLoc.symm (Sum.inr x)) = ∅ := by
        rw [hch_eq, Finset.image_eq_empty]; ext ⟨c, hc⟩; rw [hch0] at hc; exact absurd hc (Finset.notMem_empty c)
      rw [D'_td.tree.height_leaf hch0', ← h, AT.tree.height_leaf hch0]
    · have hch0_ne : (AT.tree.children x.1).Nonempty := Finset.nonempty_iff_ne_empty.mpr hch0
      have hch0' : (D'_td.tree.children (eLoc.symm (Sum.inr x))).Nonempty := by
        rw [hch_eq]; obtain ⟨c, hc⟩ := hch0_ne
        exact ⟨_, Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩⟩
      rw [D'_td.tree.height_eq_succ_sup_children hch0', ← h,
          AT.tree.height_eq_succ_sup_children hch0_ne, hch_eq]
      congr 1
      rw [Finset.sup_image]
      refine (Finset.sup_congr rfl fun c _ => ?_).trans (Finset.sup_attach (AT.tree.children x.1) AT.tree.height)
      dsimp only [Function.comp_def]
      have hlt : AT.tree.height c.1 < n := by
        rw [← h, AT.tree.height_eq_succ_sup_children hch0_ne]
        have hle : AT.tree.height c.1 ≤ (AT.tree.children x.1).sup AT.tree.height :=
          Finset.le_sup (f := AT.tree.height) c.2
        wr_omega
      exact ih (AT.tree.height c.1) hlt _ rfl

/-- Geometry invariants (`hnode`) for newly allocated nodes `Sum.inl u` after Phase 4a installation. -/
public lemma refGraft_phase4a_hnode_new {m ms capIn capX : ℕ}
    {G : SimpleGraph ℕ} {VG : Finset ℕ} {AT : AnnotatedTD (Fin m)}
    {Tpref : Finset (Fin m)} {k c : ℕ} {X : Finset ℕ}
    {n B BX cap nTot nBlk S_base localCap : ℕ}
    {nid : Fin m → ℕ} {blkL allocIds nPar nLeft nRight : List ℕ}
    {g2 : TdGeomArrays}
    {D_s : RootedTD (Fin ms)}
    {inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase : List ℕ}
    (hAT : AT.IsAnnotatedTD G VG) (hbin : AT.tree.IsBinary)
    (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    (hmin : IsWeightMinimal G VG AT.toRootedTD Tpref k c (fun v => (AT.toRootedTD.depthFun hAT.1 v : ℤ)) X)
    (hblkL_len : nBlk ≤ blkL.length) (hblkL_nd : (blkL.take nBlk).Nodup)
    (hIn : FlatInputTDMatches D_s BX capIn inPar inLeft inRight inBL inBag)
    (hExp : ExpandAllInv ms BX capIn capX inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase ms)
    (hmX_le : expandSubBase inBL ms ms ≤ capX)
    (hbinX : (expandedTD hIn hExp hmX_le).tree.IsBinary)
    (p1 : RefGraftPhase1Out G VG AT Tpref X n B cap nTot nBlk nid blkL)
    (p3a : RefGraftPhase3aOut G VG AT Tpref X n B BX cap nTot nBlk ms capIn capX nid blkL
      D_s inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase hIn hExp hmX_le p1)
    (out3b : RefGraftLocalTDOut G VG AT hAT hbin Tpref hpref hne X hmin
      n B BX cap nTot nBlk S_base localCap nid blkL D_s
      inPar inLeft inRight inBL inBag xPar xLeft xRight xBL xBag subBase
      hIn hExp hmX_le hbinX p1 p3a)
    (hlocalCap : localCap = S_base + nBlk)
    {m' : ℕ} (eLoc : Fin m' ≃ RefGraftLocV G VG AT.toRootedTD Tpref X out3b.kNew)
    (nid' : Fin m' → ℕ)
    (hnid'_inl : ∀ (y : Fin m') (u : Fin out3b.kNew), eLoc y = Sum.inl u → nid' y = allocIds.getD u.1 0)
    (hnid'_inr : ∀ (y : Fin m') (x : { x : Fin m // ∃ b ∈ blockages G VG AT.toRootedTD Tpref X, AT.tree.Ancestor b x }),
      eLoc y = Sum.inr x → nid' y = nid x.1)
    (halloc_lt : ∀ i < out3b.kNew, allocIds.getD i 0 < cap)
    (halloc_inj : ∀ i1 < out3b.kNew, ∀ i2 < out3b.kNew, allocIds.getD i1 0 = allocIds.getD i2 0 → i1 = i2)
    (halloc_ne_nid : ∀ i < out3b.kNew, ∀ x : Fin m, allocIds.getD i 0 ≠ nid x)
    (hblk_lt_cap : ∀ i < nBlk, blkL.getD i 0 < cap)
    (hnPar_def : nPar = (List.range out3b.kNew).map fun i =>
      refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL (out3b.locPar.getD i 0))
    (hnLeft_def : nLeft = (List.range out3b.kNew).map fun i =>
      refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL (out3b.locLeft.getD i 0))
    (hnRight_def : nRight = (List.range out3b.kNew).map fun i =>
      refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL (out3b.locRight.getD i 0))
    (y : Fin m') (u : Fin out3b.kNew) (hy : eLoc y = Sum.inl u)
    (hg2_u : let s := allocIds.getD u.1 0
      g2.parList.getD s cap = nPar.getD u.1 0 ∧ g2.leftList.getD s cap = nLeft.getD u.1 0 ∧
      g2.rightList.getD s cap = nRight.getD u.1 0 ∧ g2.blList.getD s 0 = out3b.locBL.getD u.1 0 ∧
      flatRow g2.bagFlat B s = flatRow out3b.locBag B u.1) :
    let D'_td := rootedTDTransport out3b.D_loc eLoc
    (D'_td.bag y).card ≤ B ∧
    g2.blList.getD (nid' y) 0 = (D'_td.bag y).card ∧
    flatRow g2.bagFlat B (nid' y) = encodeBagRow B (D'_td.bag y) ∧
    (match D'_td.tree.parent y with
      | none => g2.parList.getD (nid' y) cap = cap
      | some p => g2.parList.getD (nid' y) cap = nid' p) ∧
    g2.leftList.getD (nid' y) cap ≤ cap ∧ g2.rightList.getD (nid' y) cap ≤ cap ∧
    (g2.leftList.getD (nid' y) cap < cap → ∃ c : Fin m', nid' c = g2.leftList.getD (nid' y) cap ∧ D'_td.tree.parent c = some y) ∧
    (g2.rightList.getD (nid' y) cap < cap → ∃ c : Fin m', nid' c = g2.rightList.getD (nid' y) cap ∧ D'_td.tree.parent c = some y) ∧
    (g2.leftList.getD (nid' y) cap < cap → g2.rightList.getD (nid' y) cap < cap →
      g2.leftList.getD (nid' y) cap ≠ g2.rightList.getD (nid' y) cap) ∧
    (∀ c : Fin m', D'_td.tree.parent c = some y →
      nid' c = g2.leftList.getD (nid' y) cap ∨ nid' c = g2.rightList.getD (nid' y) cap) := by
  intro D'_td
  have hremap_eval : ∀ x,
      (x = localCap → refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL x = cap) ∧
      (x < out3b.kNew → refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL x = allocIds.getD x 0) ∧
      (∀ bIdx < nBlk, x = S_base + bIdx →
        refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL x = blkL.getD bIdx 0) := by
    intro x; have := out3b.hkNew_le
    refine ⟨fun h => by unfold refGraftRemapOne; simp [h],
      fun h => by unfold refGraftRemapOne; simp [show x ≠ localCap by wr_omega, h],
      fun bIdx hbIdx h => by
        unfold refGraftRemapOne; rw [h]
        simp only [show S_base + bIdx ≠ localCap by wr_omega, show ¬ S_base + bIdx < out3b.kNew by wr_omega,
          ↓reduceIte, Nat.add_sub_cancel_left]⟩
  have hgetD_0_eq : ∀ (L : List ℕ) (i : ℕ), L.length = localCap → i < localCap → L.getD i 0 = L.getD i localCap :=
    fun L i hL hi => by rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)]
  have hny : nid' y = allocIds.getD u.1 0 := hnid'_inl y u hy
  have hbag_y : D'_td.bag y = out3b.D_loc.bag (Sum.inl u) := by dsimp only [D'_td, rootedTDTransport]; rw [hy]
  obtain ⟨hbl_u, hcard_u, hrow_u⟩ := out3b.hbag_new u
  obtain ⟨hp2, hl2, hr2, hbl2, hbf2⟩ := hg2_u
  have hu_loc : u.1 < localCap := by have := out3b.hkNew_le; wr_omega
  have hch_u := out3b.hch_new u
  have hnp_eq : nPar.getD u.1 0 = refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL
      (out3b.locPar.getD u.1 localCap) := by
    rw [hnPar_def, List.getD_eq_getElem _ _ (by simp [u.2]), List.getElem_map, List.getElem_range,
      hgetD_0_eq _ u.1 out3b.hpar_len hu_loc]
  have hnl_eq : nLeft.getD u.1 0 = refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL
      (out3b.locLeft.getD u.1 localCap) := by
    rw [hnLeft_def, List.getD_eq_getElem _ _ (by simp [u.2]), List.getElem_map, List.getElem_range,
      hgetD_0_eq _ u.1 out3b.hleft_len hu_loc]
  have hnr_eq : nRight.getD u.1 0 = refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL
      (out3b.locRight.getD u.1 localCap) := by
    rw [hnRight_def, List.getD_eq_getElem _ _ (by simp [u.2]), List.getElem_map, List.getElem_range,
      hgetD_0_eq _ u.1 out3b.hright_len hu_loc]
  have hremap_ch : ∀ cU, cU = out3b.locLeft.getD u.1 localCap ∨ cU = out3b.locRight.getD u.1 localCap →
      let gU := refGraftRemapOne out3b.kNew localCap S_base cap allocIds blkL cU
      gU ≤ cap ∧ (gU < cap ↔ cU < localCap) ∧
      (cU < localCap → ∃ c : Fin m', nid' c = gU ∧ D'_td.tree.parent c = some y) := by
    intro cU hcU
    have hcU_le : cU ≤ localCap := hcU.elim (fun h => h ▸ hch_u.1) (fun h => h ▸ hch_u.2.1)
    rcases Nat.eq_or_lt_of_le hcU_le with hEq | hlt
    · rw [(hremap_eval cU).1 hEq]
      exact ⟨le_rfl, ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => absurd h (hEq ▸ Nat.lt_irrefl _)⟩,
        fun h => absurd h (hEq ▸ Nat.lt_irrefl _)⟩
    · rcases hch_u.2.2.2.1 cU hlt hcU with ⟨v, rfl, hvp⟩ | ⟨bIdx, hbIdx, b, hbB, rfl, hbEq, hbp⟩
      · rw [(hremap_eval v.1).2.1 v.2]
        refine ⟨le_of_lt (halloc_lt v.1 v.2), ⟨fun _ => hlt, fun _ => halloc_lt v.1 v.2⟩, fun _ => ?_⟩
        refine ⟨eLoc.symm (Sum.inl v), hnid'_inl _ v (eLoc.apply_symm_apply _), ?_⟩
        change (out3b.D_loc.tree.parent (eLoc (eLoc.symm (Sum.inl v)))).map eLoc.symm = some y
        rw [eLoc.apply_symm_apply, hvp, Option.map_some, ← hy, eLoc.symm_apply_apply]
      · rw [(hremap_eval (S_base + bIdx)).2.2 bIdx hbIdx rfl]
        refine ⟨le_of_lt (hblk_lt_cap bIdx hbIdx), ⟨fun _ => hlt, fun _ => hblk_lt_cap bIdx hbIdx⟩, fun _ => ?_⟩
        refine ⟨eLoc.symm (Sum.inr ⟨b, b, hbB, AT.tree.ancestor_refl b⟩),
          (hnid'_inr _ _ (eLoc.apply_symm_apply _)).trans hbEq.symm, ?_⟩
        change (out3b.D_loc.tree.parent (eLoc (eLoc.symm (Sum.inr _)))).map eLoc.symm = some y
        rw [eLoc.apply_symm_apply, hbp, Option.map_some, ← hy, eLoc.symm_apply_apply]
  have hRL := hremap_ch _ (Or.inl rfl)
  have hRR := hremap_ch _ (Or.inr rfl)
  refine ⟨hbag_y ▸ hcard_u, by rw [hny, hbl2, hbag_y]; exact hbl_u, by rw [hny, hbf2, hbag_y]; exact hrow_u,
    ?_, by rw [hny, hl2, hnl_eq]; exact hRL.1, by rw [hny, hr2, hnr_eq]; exact hRR.1,
    fun h => by rw [hny, hl2, hnl_eq] at h ⊢; exact hRL.2.2 (hRL.2.1.mp h),
    fun h => by rw [hny, hr2, hnr_eq] at h ⊢; exact hRR.2.2 (hRR.2.1.mp h), ?_, ?_⟩
  · by_cases hur : u = out3b.rootLoc
    · have hyr : y = D'_td.tree.root := by
        apply eLoc.injective; rw [hy, hur]; dsimp only [D'_td, rootedTDTransport]
        rw [eLoc.apply_symm_apply, out3b.hroot_eq]
      rw [hyr, D'_td.tree.parent_root, ← hyr, hny, hp2, hnp_eq, hur, out3b.hpar_new_none]
      exact (hremap_eval localCap).1 rfl
    · obtain ⟨p, hp_loc, hp_td⟩ := out3b.hpar_new_some u hur
      have hpy : D'_td.tree.parent y = some (eLoc.symm (Sum.inl p)) := by
        change (out3b.D_loc.tree.parent (eLoc y)).map eLoc.symm = _; rw [hy, hp_td]; rfl
      rw [hpy, hny, hp2, hnp_eq, hp_loc, (hremap_eval p.1).2.1 p.2]
      dsimp only; rw [hnid'_inl _ p (eLoc.apply_symm_apply _)]
  · intro h1 h2
    rw [hny, hl2, hnl_eq] at h1 ⊢; rw [hny] at h2; rw [hr2, hnr_eq] at h2 ⊢
    have hl_loc := hRL.2.1.mp h1; have hr_loc := hRR.2.1.mp h2
    have hne_loc := hch_u.2.2.1 hl_loc hr_loc
    rcases hch_u.2.2.2.1 _ hl_loc (Or.inl rfl) with ⟨v1, h1e, _⟩ | ⟨i1, hi1, b1, _, h1e, hb1, _⟩ <;>
      rcases hch_u.2.2.2.1 _ hr_loc (Or.inr rfl) with ⟨v2, h2e, _⟩ | ⟨i2, hi2, b2, _, h2e, hb2, _⟩
    · rw [h1e, h2e, (hremap_eval v1.1).2.1 v1.2, (hremap_eval v2.1).2.1 v2.2]
      intro he; exact hne_loc (by rw [h1e, h2e, halloc_inj v1.1 v1.2 v2.1 v2.2 he])
    · rw [h1e, h2e, (hremap_eval v1.1).2.1 v1.2, (hremap_eval (S_base + i2)).2.2 i2 hi2 rfl, hb2]
      exact halloc_ne_nid v1.1 v1.2 b2
    · rw [h1e, h2e, (hremap_eval (S_base + i1)).2.2 i1 hi1 rfl, hb1, (hremap_eval v2.1).2.1 v2.2]
      exact Ne.symm (halloc_ne_nid v2.1 v2.2 b1)
    · rw [h1e, h2e, (hremap_eval (S_base + i1)).2.2 i1 hi1 rfl, (hremap_eval (S_base + i2)).2.2 i2 hi2 rfl]
      intro he
      have hg1 : (blkL.take nBlk)[i1]'(by rw [List.length_take]; wr_omega) = blkL.getD i1 0 := by
        rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hg2 : (blkL.take nBlk)[i2]'(by rw [List.length_take]; wr_omega) = blkL.getD i2 0 := by
        rw [List.getElem_take, List.getD_eq_getElem _ _ (by wr_omega)]
      have hi_eq := (List.Nodup.getElem_inj_iff hblkL_nd).mp (hg1.trans (he.trans hg2.symm))
      exact hne_loc (by rw [h1e, h2e, hi_eq])
  · intro c hcp
    have hcp_loc : out3b.D_loc.tree.parent (eLoc c) = some (Sum.inl u) := by
      have := (rootedTDTransport_iso out3b.D_loc eLoc).map_parent c
      dsimp only [rootedTDTransport_iso] at this
      rw [hcp, Option.map_some, hy] at this; exact this
    rw [hny, hl2, hnl_eq, hr2, hnr_eq]
    cases hc : eLoc c with
    | inl v =>
      rw [hc] at hcp_loc
      have hnc : nid' c = allocIds.getD v.1 0 := hnid'_inl c v hc
      rcases hch_u.2.2.2.2.1 v hcp_loc with h1 | h2
      · left; rw [← h1, (hremap_eval v.1).2.1 v.2, hnc]
      · right; rw [← h2, (hremap_eval v.1).2.1 v.2, hnc]
    | inr z =>
      rw [hc] at hcp_loc
      have hnc : nid' c = nid z.1 := hnid'_inr c z hc
      obtain ⟨bIdx, hbIdx, hbEq, hlr⟩ := hch_u.2.2.2.2.2 z hcp_loc
      rcases hlr with h1 | h2
      · left; rw [← h1, (hremap_eval (S_base + bIdx)).2.2 bIdx hbIdx rfl, hbEq, hnc]
      · right; rw [← h2, (hremap_eval (S_base + bIdx)).2.2 bIdx hbIdx rfl, hbEq, hnc]

end RefGraftPhase4aSpec

end MinorDecomp.Dyn
