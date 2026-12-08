module

public import MinorDecomp.Dyn.WramLeanShallowRound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Flat Output Array Correspondence for `rcShallowLoop` (`rcLoopInv_final_flatTD`)

When `alive ≤ 1`, the loop invariant `RcLoopInv` (`WramLeanShallowComp.lean`) gives the shallow
binary `RootedTD (Fin (2 * m - 1))` of `(G, VG)` directly on the flat output array indices
`0 .. 2 * m - 2` of `st.out` (`outPar, outLeft, outRight, outBL, outBag`), rooted at
`rootOut = st.outNode[0]`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

section FlatOutCorrespondence

/-- Flat-array layout invariant for a binary `RootedTD (Fin ms)` stored in `RcOutTD` arrays of
capacity `capOut ≥ ms` and bag stride `B3`. -/
def FlatOutTDMatches {ms : ℕ} (D : RootedTD (Fin ms)) (out : RcOutTD) (capOut B3 : ℕ) : Prop :=
  ms ≤ capOut ∧
  out.outPar.length = capOut ∧ out.outLeft.length = capOut ∧ out.outRight.length = capOut ∧
  out.outBL.length = capOut ∧ out.outBag.length = capOut * B3 ∧
  (∀ x : Fin ms,
    out.outBL.getD x.1 0 = (D.bag x).card ∧
    flatRow out.outBag B3 x.1 = encodeBagRow B3 (D.bag x) ∧
    (x ≠ D.tree.root → ∀ p, D.tree.parent x = some p → out.outPar.getD x.1 capOut = p.1) ∧
    (out.outLeft.getD x.1 capOut = capOut ∨
      ∃ h : out.outLeft.getD x.1 capOut < ms,
        D.tree.parent ⟨out.outLeft.getD x.1 capOut, h⟩ = some x ∧
        out.outLeft.getD x.1 capOut ≠ out.outRight.getD x.1 capOut) ∧
    (out.outRight.getD x.1 capOut = capOut ∨
      ∃ h : out.outRight.getD x.1 capOut < ms,
        D.tree.parent ⟨out.outRight.getD x.1 capOut, h⟩ = some x) ∧
    (∀ y : Fin ms, D.tree.parent y = some x →
      out.outLeft.getD x.1 capOut = y.1 ∨ out.outRight.getD x.1 capOut = y.1))

/-- Transport a `RootedTree` along an equivalence `e : V ≃ W`. -/
def RootedTree.mapEquiv {V W : Type*} (T : RootedTree V) (e : V ≃ W) : RootedTree W where
  root := e T.root
  parent w := (T.parent (e.symm w)).map e
  parent_root := by simp [T.parent_root]
  reaches_root w := by
    obtain ⟨k, hk⟩ := T.reaches_root (e.symm w)
    refine ⟨k, ?_⟩
    have hmap : ∀ n (o : Option V),
        (parentStep (fun x => (T.parent (e.symm x)).map e))^[n] (o.map e) =
          ((parentStep T.parent)^[n] o).map e := by
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro o
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
        congr 1
        cases o with
        | none => rfl
        | some v => simp [parentStep]
    have h := hmap k (some (e.symm w))
    simpa [hk] using h

lemma RootedTree.mapEquiv_depth {V W : Type*} (T : RootedTree V) (e : V ≃ W) (v : V) :
    (T.mapEquiv e).depth (e v) = T.depth v := by
  apply (T.mapEquiv e).depth_eq_of_reaches
  have hmap : ∀ n (o : Option V),
      (T.mapEquiv e).step^[n] (o.map e) = (T.step^[n] o).map e := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro o
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      congr 1; cases o <;> simp [RootedTree.step, RootedTree.mapEquiv, parentStep]
  have h := hmap (T.depth v) (some v)
  rw [Option.map_some, T.step_depth v, Option.map_some] at h
  exact h

/-- Transport a `RootedTD` along an equivalence `e : V ≃ W`. -/
def RootedTD.mapEquiv {V W : Type*} (D : RootedTD V) (e : V ≃ W) : RootedTD W where
  tree := D.tree.mapEquiv e
  bag w := D.bag (e.symm w)

lemma RootedTD.mapEquiv_isRootedTD {V W : Type*} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {D : RootedTD V} (hD : D.IsRootedTD G VG) (e : V ≃ W) :
    (D.mapEquiv e).IsRootedTD G VG := by
  refine ⟨fun w => hD.1 (e.symm w),
    fun v hv => by obtain ⟨u, hu⟩ := hD.2.1 v hv; exact ⟨e u, by simpa [RootedTD.mapEquiv] using hu⟩,
    fun u hu v hv huv => by
      obtain ⟨t, h1, h2⟩ := hD.2.2.1 u hu v hv huv
      exact ⟨e t, by simpa [RootedTD.mapEquiv] using h1, by simpa [RootedTD.mapEquiv] using h2⟩,
    fun v hv => ?_⟩
  have hconn := hD.2.2.2 v hv
  have hne : Nonempty {w : W | v ∈ (D.mapEquiv e).bag w} := by
    obtain ⟨u, hu⟩ := hD.2.1 v hv
    exact ⟨⟨e u, by simpa [RootedTD.mapEquiv] using hu⟩⟩
  have hedge : ∀ (a b : V), D.tree.toSimpleGraph.Adj a b →
      (D.tree.mapEquiv e).toSimpleGraph.Adj (e a) (e b) := fun a b h => by
    rcases h with h1 | h2
    · left; simp [RootedTree.mapEquiv, h1]
    · right; simp [RootedTree.mapEquiv, h2]
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_⟩
  obtain ⟨w⟩ := hconn.preconnected ⟨e.symm x, hx⟩ ⟨e.symm y, hy⟩
  have hlift : ∀ (a b : {u : V // v ∈ D.bag u}),
      (D.tree.toSimpleGraph.induce {u : V | v ∈ D.bag u}).Walk a b →
      ((D.tree.mapEquiv e).toSimpleGraph.induce {u : W | v ∈ (D.mapEquiv e).bag u}).Reachable
        ⟨e a.1, by change v ∈ D.bag (e.symm (e a.1)); rw [e.symm_apply_apply]; exact a.2⟩
        ⟨e b.1, by change v ∈ D.bag (e.symm (e b.1)); rw [e.symm_apply_apply]; exact b.2⟩ := by
    intro a b walk
    induction walk with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons p q r hpq _ ih =>
      have hadj : ((D.tree.mapEquiv e).toSimpleGraph.induce {u : W | v ∈ (D.mapEquiv e).bag u}).Adj
          ⟨e p.1, by change v ∈ D.bag (e.symm (e p.1)); rw [e.symm_apply_apply]; exact p.2⟩
          ⟨e q.1, by change v ∈ D.bag (e.symm (e q.1)); rw [e.symm_apply_apply]; exact q.2⟩ :=
        hedge p.1 q.1 hpq
      exact hadj.reachable.trans ih
  have hreach := hlift _ _ w
  have hx_eq : (⟨e (e.symm x), by change v ∈ D.bag (e.symm (e (e.symm x))); rw [e.symm_apply_apply]; exact hx⟩ :
      {u : W // v ∈ (D.mapEquiv e).bag u}) = ⟨x, hx⟩ := Subtype.ext (e.apply_symm_apply x)
  have hy_eq : (⟨e (e.symm y), by change v ∈ D.bag (e.symm (e (e.symm y))); rw [e.symm_apply_apply]; exact hy⟩ :
      {u : W // v ∈ (D.mapEquiv e).bag u}) = ⟨y, hy⟩ := Subtype.ext (e.apply_symm_apply y)
  rwa [hx_eq, hy_eq] at hreach

lemma RootedTree.mapEquiv_isBinary {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {T : RootedTree V} (hbin : T.IsBinary) (e : V ≃ W) : (T.mapEquiv e).IsBinary := by
  intro w
  have hcard : ((T.mapEquiv e).children w).card = (T.children (e.symm w)).card := by
    apply Finset.card_bij (fun (c : W) _ => e.symm c)
    · intro c hc
      rw [RootedTree.mem_children_iff] at hc ⊢
      dsimp only [RootedTree.mapEquiv] at hc
      cases hp : T.parent (e.symm c) with
      | none => rw [hp] at hc; cases hc
      | some p =>
        rw [hp, Option.map_some] at hc
        have hpw : e p = w := Option.some.inj hc
        rw [← hpw, e.symm_apply_apply]
    · intro a _ b _ h; exact e.symm.injective h
    · intro c hc
      rw [RootedTree.mem_children_iff] at hc
      refine ⟨e c, (RootedTree.mem_children_iff _).mpr ?_, e.symm_apply_apply c⟩
      simp [RootedTree.mapEquiv, hc]
  rw [hcard]; exact hbin (e.symm w)

lemma RootedTree.mapEquiv_height {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (T : RootedTree V) (e : V ≃ W) (v : V) :
    (T.mapEquiv e).height (e v) = T.height v := by
  have hstep_map : ∀ n (o : Option V),
      (T.mapEquiv e).step^[n] (o.map e) = (T.step^[n] o).map e := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro o
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      congr 1; cases o <;> simp [RootedTree.step, RootedTree.mapEquiv, parentStep]
  have hanc_iff : ∀ a b : V, (T.mapEquiv e).Ancestor (e a) (e b) ↔ T.Ancestor a b := fun a b => by
    constructor
    · rintro ⟨k, hk⟩
      have h1 := hstep_map k (some b)
      rw [Option.map_some] at h1
      rw [h1] at hk
      cases hs : T.step^[k] (some b) with
      | none => rw [hs] at hk; cases hk
      | some x =>
        rw [hs, Option.map_some] at hk
        exact ⟨k, congrArg some (e.injective (Option.some.inj hk)) ▸ hs⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have h1 := hstep_map k (some b)
      rw [Option.map_some, hk, Option.map_some] at h1
      exact h1
  unfold RootedTree.height
  apply le_antisymm
  · refine Finset.sup_le fun w hw => ?_
    have hanc := (hanc_iff v (e.symm w)).mp (by simpa [RootedTree.mem_subtree_iff] using hw)
    have h1 : (T.mapEquiv e).depth w = T.depth (e.symm w) := by
      have := T.mapEquiv_depth e (e.symm w); simpa using this
    rw [h1, T.mapEquiv_depth e v]
    exact Finset.le_sup (f := fun y => T.depth y - T.depth v + 1) ((T.mem_subtree_iff).mpr hanc)
  · refine Finset.sup_le fun u hu => ?_
    have hanc := (hanc_iff v u).mpr ((T.mem_subtree_iff).mp hu)
    rw [← T.mapEquiv_depth e u, ← T.mapEquiv_depth e v]
    exact Finset.le_sup (f := fun y => (T.mapEquiv e).depth y - (T.mapEquiv e).depth (e v) + 1)
      (((T.mapEquiv e).mem_subtree_iff).mpr hanc)

lemma RootedTD.mapEquiv_tdPotential {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : RootedTD V) (e : V ≃ W) (ℓ : ℕ) :
    tdPotential ℓ (D.mapEquiv e) = tdPotential ℓ D := by
  unfold tdPotential setPotential nodePotential
  refine Fintype.sum_equiv e.symm _ _ fun w => ?_
  have hht : (D.tree.mapEquiv e).height w = D.tree.height (e.symm w) := by
    have := D.tree.mapEquiv_height e (e.symm w); simpa using this
  simp [RootedTD.mapEquiv, hht]

lemma RootedTree.mapEquiv_height_root {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (T : RootedTree V) (e : V ≃ W) :
    (T.mapEquiv e).height (T.mapEquiv e).root = T.height T.root :=
  T.mapEquiv_height e T.root

private lemma parentAt_binary_left (B : Finset ℕ) (l r : BTree) (c p : Fin l.size)
    (hpc : l.parentAt c = some p) :
    (BTree.binary B l r).parentAt ⟨c.1 + 1, by simp [BTree.size]; have := c.2; wr_omega⟩ =
      some ⟨p.1 + 1, by simp [BTree.size]; have := p.2; wr_omega⟩ := by
  have h0 : ¬ (c.1 + 1 = 0) := by wr_omega
  have hl : c.1 + 1 - 1 < l.size := by have := c.2; wr_omega
  have hce : (⟨c.1 + 1 - 1, hl⟩ : Fin l.size) = c := Fin.ext (by dsimp only; wr_omega)
  unfold BTree.parentAt
  simp only [h0, hl, ↓reduceDIte, hce, hpc]

private lemma parentAt_binary_right (B : Finset ℕ) (l r : BTree) (c p : Fin r.size)
    (hpc : r.parentAt c = some p) :
    (BTree.binary B l r).parentAt ⟨c.1 + 1 + l.size, by simp [BTree.size]; have := c.2; wr_omega⟩ =
      some ⟨p.1 + 1 + l.size, by simp [BTree.size]; have := p.2; wr_omega⟩ := by
  have h0 : ¬ (c.1 + 1 + l.size = 0) := by wr_omega
  have hl : ¬ (c.1 + 1 + l.size - 1 < l.size) := by wr_omega
  have hr : c.1 + 1 + l.size - 1 - l.size < r.size := by have := c.2; wr_omega
  have hce : (⟨c.1 + 1 + l.size - 1 - l.size, hr⟩ : Fin r.size) = c := Fin.ext (by dsimp only; wr_omega)
  unfold BTree.parentAt
  simp only [h0, hl, ↓reduceDIte, hce, hpc]

/-- Extract the flat-index bijection `Fin t.size → ℕ` from a `FlatOutSubtree` proof. -/
private lemma flatOutSubtree_bij {out : RcOutTD} {capOut B3 used root : ℕ} {ns : Finset ℕ} {t : BTree}
    (hsub : FlatOutSubtree out capOut B3 used root ns t) :
    ∃ f : Fin t.size → ℕ,
      f ⟨0, t.size_pos⟩ = root ∧
      (∀ i, f i ∈ ns) ∧
      Function.Injective f ∧
      (∀ x ∈ ns, ∃ i, f i = x) ∧
      (∀ i, out.outBL.getD (f i) 0 = (t.bagAt i).card ∧
        flatRow out.outBag B3 (f i) = encodeBagRow B3 (t.bagAt i)) ∧
      (∀ i p, t.parentAt i = some p →
        out.outPar.getD (f i) capOut = f p ∧
        (out.outLeft.getD (f p) capOut = f i ∨ out.outRight.getD (f p) capOut = f i)) ∧
      (∀ i,
        (out.outLeft.getD (f i) capOut = capOut ∨
          ∃ c, f c = out.outLeft.getD (f i) capOut ∧ t.parentAt c = some i ∧
            out.outLeft.getD (f i) capOut ≠ out.outRight.getD (f i) capOut) ∧
        (out.outRight.getD (f i) capOut = capOut ∨
          ∃ c, f c = out.outRight.getD (f i) capOut ∧ t.parentAt c = some i)) := by
  induction hsub with
  | @leaf x B hx hcard hbl hbag hl hr =>
    refine ⟨fun _ => x, rfl, fun _ => Finset.mem_singleton_self x,
      fun a b _ => Fin.ext (by have := a.2; have := b.2; simp [BTree.size] at *; wr_omega),
      fun y hy => ⟨⟨0, by simp [BTree.size]⟩, (Finset.mem_singleton.mp hy).symm⟩,
      fun _ => ⟨hbl, hbag⟩,
      fun _ _ hp => by simp [BTree.parentAt] at hp,
      fun _ => ⟨Or.inl hl, Or.inl hr⟩⟩
  | @binary x lx rx B nl nr l r hx hcard hbl hbag hlx hrx hpl hpr hdisj hxL hxR hsubL hsubR ihL ihR =>
    obtain ⟨fL, hL0, hLmem, hLinj, hLsurj, hLbag, hLpar, hLch⟩ := ihL
    obtain ⟨fR, hR0, hRmem, hRinj, hRsurj, hRbag, hRpar, hRch⟩ := ihR
    have hlx_mem : lx ∈ nl := hsubL.root_mem
    have hrx_mem : rx ∈ nr := hsubR.root_mem
    have hlx_ne_rx : lx ≠ rx := fun heq => Finset.disjoint_left.mp hdisj hlx_mem (heq ▸ hrx_mem)
    let f : Fin (BTree.binary B l r).size → ℕ := fun i =>
      if h0 : i.1 = 0 then x
      else if hl : i.1 - 1 < l.size then fL ⟨i.1 - 1, hl⟩
      else fR ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩
    have hf0 : f ⟨0, (BTree.binary B l r).size_pos⟩ = x := by simp [f]
    have hfL : ∀ j : Fin l.size, f ⟨j.1 + 1, by simp [BTree.size]; wr_omega⟩ = fL j := fun j => by
      simp [f, j.2]
    have hfR : ∀ j : Fin r.size, f ⟨j.1 + 1 + l.size, by simp [BTree.size]; wr_omega⟩ = fR j := fun j => by
      have h1 : j.1 + 1 + l.size ≠ 0 := by wr_omega
      have h2 : ¬ (j.1 + 1 + l.size - 1 < l.size) := by wr_omega
      have h3 : j.1 + 1 + l.size - 1 - l.size = j.1 := by wr_omega
      simp [f, h1, h2, h3]
    refine ⟨f, hf0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [f]
      split_ifs with h0 hl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hLmem _))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hRmem _))
    · intro a b hab; dsimp only [f] at hab
      split_ifs at hab with ha0 hb0 hal hbl_ hal' hbl'
      · exact Fin.ext (by wr_omega)
      · exact absurd (hab ▸ hLmem _) hxL
      · exact absurd (hab ▸ hRmem _) hxR
      · exact absurd (hab.symm ▸ hLmem _) hxL
      · have := congrArg Fin.val (hLinj hab); exact Fin.ext (by dsimp only at this; wr_omega)
      · exact absurd (hab ▸ hLmem _) (Finset.disjoint_left.mp hdisj.symm (hRmem _))
      · exact absurd (hab.symm ▸ hRmem _) hxR
      · exact absurd (hab.symm ▸ hLmem _) (Finset.disjoint_left.mp hdisj.symm (hRmem _))
      · have := congrArg Fin.val (hRinj hab); exact Fin.ext (by dsimp only at this; wr_omega)
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact ⟨⟨0, by simp [BTree.size]⟩, hf0⟩
      · rcases Finset.mem_union.mp hy' with hyL | hyR
        · obtain ⟨j, hj⟩ := hLsurj y hyL
          exact ⟨⟨j.1 + 1, by simp [BTree.size]; wr_omega⟩, (hfL j).trans hj⟩
        · obtain ⟨j, hj⟩ := hRsurj y hyR
          exact ⟨⟨j.1 + 1 + l.size, by simp [BTree.size]; wr_omega⟩, (hfR j).trans hj⟩
    · intro i; dsimp only [f, BTree.bagAt]
      split_ifs with h0 hl
      · exact ⟨hbl, hbag⟩
      · exact hLbag _
      · exact hRbag _
    · intro i p hp
      simp only [BTree.parentAt] at hp
      by_cases h0 : i.1 = 0
      · simp [h0] at hp
      · simp only [h0, ↓reduceDIte] at hp
        by_cases hl : i.1 - 1 < l.size
        · simp only [hl, ↓reduceDIte] at hp
          have hfi : f i = fL ⟨i.1 - 1, hl⟩ := by simp [f, h0, hl]
          cases hpl_i : l.parentAt ⟨i.1 - 1, hl⟩ with
          | none =>
            rw [hpl_i] at hp; have hp0 := Option.some.inj hp; subst hp0
            have hi1 : i.1 - 1 = 0 := (l.parentAt_eq_none_iff _).mp hpl_i
            have hfi_lx : f i = lx := by rw [hfi]; convert hL0 using 2; exact Fin.ext hi1
            rw [hfi_lx, hf0]; exact ⟨hpl, Or.inl hlx⟩
          | some q =>
            rw [hpl_i] at hp; have hpq := Option.some.inj hp; subst hpq
            rw [hfi, hfL q]; exact hLpar _ q hpl_i
        · simp only [hl, ↓reduceDIte] at hp
          have hfi : f i = fR ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩ := by
            simp [f, h0, hl]
          cases hpr_i : r.parentAt ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩ with
          | none =>
            rw [hpr_i] at hp; have hp0 := Option.some.inj hp; subst hp0
            have hi1 : i.1 - 1 - l.size = 0 := (r.parentAt_eq_none_iff _).mp hpr_i
            have hfi_rx : f i = rx := by rw [hfi]; convert hR0 using 2; exact Fin.ext hi1
            rw [hfi_rx, hf0]; exact ⟨hpr, Or.inr hrx⟩
          | some q =>
            rw [hpr_i] at hp; have hpq := Option.some.inj hp; subst hpq
            rw [hfi, hfR q]; exact hRpar _ q hpr_i
    · intro i
      by_cases h0 : i.1 = 0
      · have hi_eq : i = ⟨0, (BTree.binary B l r).size_pos⟩ := Fin.ext h0
        subst hi_eq; rw [hf0, hlx, hrx]
        refine ⟨Or.inr ⟨⟨1, by simp [BTree.size]; have := l.size_pos; wr_omega⟩, ?_, ?_, hlx_ne_rx⟩,
          Or.inr ⟨⟨1 + l.size, by simp [BTree.size]; have := r.size_pos; wr_omega⟩, ?_, ?_⟩⟩
        · simpa using (hfL ⟨0, l.size_pos⟩).trans hL0
        · simp [BTree.parentAt, l.size_pos, l.parentAt_zero]
        · simpa using (hfR ⟨0, r.size_pos⟩).trans hR0
        · simp [BTree.parentAt, r.parentAt_zero]
      · by_cases hl : i.1 - 1 < l.size
        · have hfi : f i = fL ⟨i.1 - 1, hl⟩ := by simp [f, h0, hl]
          rw [hfi]
          obtain ⟨hLc, hRc⟩ := hLch ⟨i.1 - 1, hl⟩
          constructor
          · rcases hLc with hL | ⟨c, hfc, hpc, hne⟩
            · exact Or.inl hL
            · refine Or.inr ⟨⟨c.1 + 1, by simp [BTree.size]; have := c.2; wr_omega⟩, ?_, ?_, hne⟩
              · rw [hfL c]; exact hfc
              · exact (parentAt_binary_left B l r c ⟨i.1 - 1, hl⟩ hpc).trans
                  (congrArg some (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))))
          · rcases hRc with hR | ⟨c, hfc, hpc⟩
            · exact Or.inl hR
            · refine Or.inr ⟨⟨c.1 + 1, by simp [BTree.size]; have := c.2; wr_omega⟩, ?_, ?_⟩
              · rw [hfL c]; exact hfc
              · exact (parentAt_binary_left B l r c ⟨i.1 - 1, hl⟩ hpc).trans
                  (congrArg some (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0))))
        · have hir : i.1 - 1 - l.size < r.size := by have := i.2; simp only [BTree.size] at this; wr_omega
          have hfi : f i = fR ⟨i.1 - 1 - l.size, hir⟩ := by simp [f, h0, hl]
          rw [hfi]
          have hiR_eq : i.1 - 1 - l.size + 1 + l.size = i.1 := by
            rw [Nat.add_right_comm, Nat.sub_add_cancel (Nat.le_of_not_lt hl),
              Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
          obtain ⟨hLc, hRc⟩ := hRch ⟨i.1 - 1 - l.size, hir⟩
          constructor
          · rcases hLc with hL | ⟨c, hfc, hpc, hne⟩
            · exact Or.inl hL
            · refine Or.inr ⟨⟨c.1 + 1 + l.size, by simp [BTree.size]; have := c.2; wr_omega⟩, ?_, ?_, hne⟩
              · rw [hfR c]; exact hfc
              · exact (parentAt_binary_right B l r c ⟨i.1 - 1 - l.size, hir⟩ hpc).trans
                  (congrArg some (Fin.ext hiR_eq))
          · rcases hRc with hR | ⟨c, hfc, hpc⟩
            · exact Or.inl hR
            · refine Or.inr ⟨⟨c.1 + 1 + l.size, by simp [BTree.size]; have := c.2; wr_omega⟩, ?_, ?_⟩
              · rw [hfR c]; exact hfc
              · exact (parentAt_binary_right B l r c ⟨i.1 - 1 - l.size, hir⟩ hpc).trans
                  (congrArg some (Fin.ext hiR_eq))

/-- When `alive ≤ 1`, the loop invariant gives the shallow binary `RootedTD (Fin (2 * m - 1))`
directly indexed by the flat output array slots `0 .. 2 * m - 2`, with root `st.outNode[0]`
and the full `FlatOutTDMatches` correspondence. -/
theorem rcLoopInv_final_flatTD {m capOut B0 alive : ℕ} {G : SimpleGraph ℕ} {VG : Finset ℕ}
    {Dbin : RootedTD (Fin m)} (hD : Dbin.IsRootedTD G VG) (hB0 : 1 ≤ B0)
    {topBL topBag active : List ℕ} {st : RcPassState}
    (hL : RcLoopInv G VG Dbin capOut B0 topBL topBag alive active st)
    (hdone : alive ≤ 1) :
    alive = 1 ∧
    st.nextOut = 2 * m - 1 ∧
    ∃ (D : RootedTD (Fin (2 * m - 1))),
      D.IsRootedTD G VG ∧
      D.tree.IsBinary ∧
      D.WidthAtMost (3 * B0 - 1) ∧
      D.tree.height D.tree.root ≤ 4 * Nat.log 2 m + 4 ∧
      (∀ ℓ : ℕ, tdPotential ℓ D ≤ gFun ℓ (3 * B0) * (9 * m)) ∧
      D.tree.root.1 = st.outNode.getD Dbin.tree.root.1 0 ∧
      FlatOutTDMatches D st.out capOut (3 * B0) := by
  rcases hL with ⟨r, sumLim, hal1, halm, hact_l, hnd, hgeo, hsum_bd, hI⟩
  have hal_eq : alive = 1 := by wr_omega
  subst hal_eq
  wr_set actSet := (active.take 1).toFinset
  have hcard1 : actSet.card = 1 := by
    rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left (by wr_omega)]
  have hnext_eq : st.nextOut = 2 * m - 1 := by have := hI.hnext; have := hI.hm_pos; wr_omega
  have hr_le : r ≤ 4 * Nat.log 2 m + 3 := rc_rounds_le_four_log le_rfl hI.hm_pos hgeo
  wr_set r0 := Dbin.tree.root
  have hr0_a : r0.1 ∈ actSet := hI.hroot_eq.1
  have hact_sing : actSet = {r0.1} := (Finset.card_eq_one.mp hcard1).elim fun a ha => by
    rw [ha, Finset.mem_singleton] at hr0_a; rw [ha, hr0_a]
  have hnoL : st.cLeft.getD r0.1 m = m := by
    have hb := (hI.hTree.bounds r0.1 r0.2).2.1
    by_contra hne
    have hlt : st.cLeft.getD r0.1 m < m := by wr_omega
    have hmem := hI.hTree.left_mem r0.1 hr0_a hlt
    rw [hact_sing, Finset.mem_singleton] at hmem
    exact hI.hTree.par_ne_self hr0_a ((hI.hTree.par_iff_ch r0.1 hr0_a r0.1 hr0_a).mpr (Or.inl hmem))
  have hnoR : st.cRight.getD r0.1 m = m := by
    have hb := (hI.hTree.bounds r0.1 r0.2).2.2
    by_contra hne
    have hlt : st.cRight.getD r0.1 m < m := by wr_omega
    have hmem := hI.hTree.right_mem r0.1 hr0_a hlt
    rw [hact_sing, Finset.mem_singleton] at hmem
    exact hI.hTree.par_ne_self hr0_a ((hI.hTree.par_iff_ch r0.1 hr0_a r0.1 hr0_a).mpr (Or.inr hmem))
  have hcov_univ : rcClusterCov Dbin st.cLeft st.cRight r0 = Finset.univ := by
    ext x; simp only [mem_rcClusterCov_iff, Finset.mem_univ, iff_true]
    exact ⟨Dbin.tree.root_ancestor x, fun hl => by wr_omega, fun hr => by wr_omega⟩
  obtain ⟨bot, outNs, bt, hcl_all, _, hbi_ns, hsum_bt⟩ := hI.hclusters
  have hR0 := hcl_all r0.1 hr0_a
  rcases hR0 with ⟨_, _, _, _, _, hsub0, hconn0, hver0, _, hall0, hex0, hh0⟩
  have hns_range : outNs r0.1 = Finset.range (2 * m - 1) := by
    rw [← hnext_eq, ← hbi_ns, hact_sing, Finset.singleton_biUnion]
  rw [hns_range, hnext_eq] at hsub0
  have hfin_eq : (⟨r0.1, hI.hTree.sub_m r0.1 hr0_a⟩ : Fin m) = r0 := rfl
  rw [hfin_eq, hcov_univ] at hver0 hex0
  wr_set t := bt r0.1
  have hvert : ∀ v ∈ VG, v ∈ t.allVerts := fun v hv => by
    obtain ⟨u, huv⟩ := hD.2.1 v hv
    rw [hver0, Finset.mem_biUnion]; exact ⟨u, Finset.mem_univ u, huv⟩
  have hedge : ∀ u ∈ VG, ∀ v ∈ VG, G.Adj u v → t.ExistsBag (fun S => u ∈ S ∧ v ∈ S) := fun u hu v hv huv => by
    obtain ⟨w, hwu, hwv⟩ := hD.2.2.1 u hu v hv huv
    have hex_w := hex0 w (Finset.mem_univ w)
    clear hsub0 hconn0 hver0 hall0 hh0
    generalize t = T at hex_w ⊢
    induction T with
    | leaf B => exact ⟨hex_w hwu, hex_w hwv⟩
    | unary B c ih => rcases hex_w with h | h; exact Or.inl ⟨h hwu, h hwv⟩; exact Or.inr (ih h)
    | binary B l r ihl ihr =>
      rcases hex_w with h | h | h
      · exact Or.inl ⟨h hwu, h hwv⟩
      · exact Or.inr (Or.inl (ihl h))
      · exact Or.inr (Or.inr (ihr h))
  have hms_cap : 2 * m - 1 ≤ capOut := by have := hI.hcap; wr_omega
  obtain ⟨f, hf0, hfmem, hfinj, hfsurj, hfbag, hfpar, hfch⟩ := flatOutSubtree_bij hsub0
  let fFin : Fin t.size → Fin (2 * m - 1) := fun i => ⟨f i, Finset.mem_range.mp (hfmem i)⟩
  have hfFin_bij : Function.Bijective fFin :=
    ⟨fun a b h => hfinj (congrArg Fin.val h),
     fun y => by obtain ⟨i, hi⟩ := hfsurj y.1 (Finset.mem_range.mpr y.2); exact ⟨i, Fin.ext hi⟩⟩
  let e : Fin t.size ≃ Fin (2 * m - 1) := Equiv.ofBijective fFin hfFin_bij
  have he_val : ∀ i, (e i).1 = f i := fun _ => rfl
  let D0 := t.toRootedTD
  have hD0_td : D0.IsRootedTD G VG :=
    t.toRootedTD_isRootedTD (by
      have hbi : ∀ (T : BTree), T.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG) → T.AllBags (fun S => S ⊆ VG) := by
        intro T; induction T with
        | leaf _ => exact fun h => h.2
        | unary _ _ ih => exact fun ⟨h1, h2⟩ => ⟨h1.2, ih h2⟩
        | binary _ _ _ ihl ihr => exact fun ⟨h1, h2, h3⟩ => ⟨h1.2, ihl h2, ihr h3⟩
      exact hbi t hall0) hvert hedge hconn0
  let D := D0.mapEquiv e
  obtain ⟨_, _, _, _, _, _, hlenOutP, hlenOutL, hlenOutR, hlenOutBL, hlenOutBag, _⟩ := hI.hOk
  refine ⟨rfl, hnext_eq, D, RootedTD.mapEquiv_isRootedTD hD0_td e,
    RootedTree.mapEquiv_isBinary t.toRootedTree_isBinary e,
    fun x => by
      have h1 := (BTree.allBags_bagAt t hall0 (e.symm x)).1
      change (t.bagAt (e.symm x)).card ≤ 3 * B0 - 1 + 1; wr_omega,
    by
      have hh_eq := t.toRootedTree.mapEquiv_height_root e
      have hh_le := t.toRootedTree_height_le
      change (t.toRootedTree.mapEquiv e).height (t.toRootedTree.mapEquiv e).root ≤ 4 * Nat.log 2 m + 4
      wr_omega,
    fun ℓ => by
      have hpot_eq : tdPotential ℓ D = t.potential ℓ :=
        (D0.mapEquiv_tdPotential e ℓ).trans ((BTree.toRootedTree_height_eq t).2 ℓ)
      have hall_card : t.AllBags (fun S => S.card ≤ 3 * B0) := by
        have hbi : ∀ (T : BTree), T.AllBags (fun S => S.card ≤ 3 * B0 ∧ S ⊆ VG) → T.AllBags (fun S => S.card ≤ 3 * B0) := by
          intro T; induction T with
          | leaf _ => exact fun h => h.1
          | unary _ _ ih => exact fun ⟨h1, h2⟩ => ⟨h1.1, ih h2⟩
          | binary _ _ _ ihl ihr => exact fun ⟨h1, h2, h3⟩ => ⟨h1.1, ihl h2, ihr h3⟩
        exact hbi t hall0
      have hsum_t : btreeHeightSum t ≤ 9 * m := by
        have h1 : btreeHeightSum t ≤ sumLim := by
          simpa [hact_sing, t] using hsum_bt
        wr_omega
      calc tdPotential ℓ D = t.potential ℓ := hpot_eq
        _ ≤ gFun ℓ (3 * B0) * btreeHeightSum t := btree_potential_le hall_card
        _ ≤ gFun ℓ (3 * B0) * (9 * m) := Nat.mul_le_mul_left _ hsum_t,
    hf0, hms_cap, hlenOutP, hlenOutL, hlenOutR, hlenOutBL, hlenOutBag, ?_⟩
  intro x
  wr_set i := e.symm x
  have hx_eq : x.1 = f i := by rw [← he_val i]; exact congrArg Fin.val (e.apply_symm_apply x).symm
  refine ⟨by rw [hx_eq]; exact (hfbag i).1, by rw [hx_eq]; exact (hfbag i).2, ?_, ?_, ?_, ?_⟩
  · intro _ p hp
    change (t.parentAt i).map e = some p at hp
    cases hpi : t.parentAt i with
    | none => rw [hpi] at hp; cases hp
    | some q =>
      rw [hpi, Option.map_some] at hp
      have hp_eq : e q = p := Option.some.inj hp
      rw [hx_eq, (hfpar i q hpi).1, ← he_val q, hp_eq]
  · rw [hx_eq]
    exact (hfch i).1.imp id fun ⟨c, hfc, hpc, hne⟩ =>
      ⟨hfc ▸ Finset.mem_range.mp (hfmem c), by
        change (t.parentAt (e.symm ⟨st.out.outLeft.getD (f i) capOut, _⟩)).map e = some x
        have : e.symm ⟨st.out.outLeft.getD (f i) capOut, hfc ▸ Finset.mem_range.mp (hfmem c)⟩ = c := by
          apply e.injective; rw [e.apply_symm_apply]; exact Fin.ext hfc.symm
        rw [this, hpc, Option.map_some]; exact congrArg some (e.apply_symm_apply x), hne⟩
  · rw [hx_eq]
    exact (hfch i).2.imp id fun ⟨c, hfc, hpc⟩ =>
      ⟨hfc ▸ Finset.mem_range.mp (hfmem c), by
        change (t.parentAt (e.symm ⟨st.out.outRight.getD (f i) capOut, _⟩)).map e = some x
        have : e.symm ⟨st.out.outRight.getD (f i) capOut, hfc ▸ Finset.mem_range.mp (hfmem c)⟩ = c := by
          apply e.injective; rw [e.apply_symm_apply]; exact Fin.ext hfc.symm
        rw [this, hpc, Option.map_some]; exact congrArg some (e.apply_symm_apply x)⟩
  · intro y hy
    change (t.parentAt (e.symm y)).map e = some x at hy
    cases hpy : t.parentAt (e.symm y) with
    | none => rw [hpy] at hy; cases hy
    | some q =>
      rw [hpy, Option.map_some] at hy
      have hqi : q = i := e.injective ((Option.some.inj hy).trans (e.apply_symm_apply x).symm)
      subst hqi
      have hy_eq : y.1 = f (e.symm y) := by rw [← he_val]; exact congrArg Fin.val (e.apply_symm_apply y).symm
      rw [hx_eq, hy_eq]; exact (hfpar (e.symm y) i hpy).2

end FlatOutCorrespondence

end MinorDecomp.Dyn
