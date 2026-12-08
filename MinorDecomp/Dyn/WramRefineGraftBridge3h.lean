module

public import MinorDecomp.Dyn.WramRefineGraftBridge3d
public import MinorDecomp.Dyn.WramRefineGraftPot
import MinorDecomp.Wram.FastArithHook

/-!
# Phase 3b-5 Pure Semantic Bridge: Abstract `BTree` Realization & `RefGraftTDIso`

Provides an inductive realization predicate `RefGraftBTreeReal par bag t r p S` asserting that
a subset `S : Finset V` with root `r ∈ S`, parent map `par : V → Option V` (with `par r = p`),
and bag map `bag : V → Finset ℕ` realizes `t : BTree` node-for-node.

Proves three general theorems used to assemble the exact `RefGraftTDIso` between our local
arrays + kept blockage subtrees and `refGraftFinal`:
1. `RefGraftBTreeReal.toRootedTD_iso`: when `p = none` and `S = Finset.univ`, builds a
   `RootedTD V` with `root = r`, `parent = par`, `bag = bag`, together with an explicit
   `RefGraftTDIso D_V t.toRootedTD`.
2. `RefGraftBTreeReal.of_rootedTDToBTree`: realizes `rootedTDToBTree D hbin graft u` for any
   binary `RootedTD W`, embedding `f : W → V`, and leaf graft realizations `graft`.
3. `RefGraftBTreeReal.of_LTreeFlat`: realizes `T.attachDirect B unitBTree` from
   `RefGraftLTreeFlat` on a strictly binary `T : LTree α` (`T.NoUnary`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open scoped Classical

/-! ## Section 1: `RefGraftBTreeReal` & Extraction of `RefGraftTDIso` -/

section RefGraftBTreeRealSec

/-- `RefGraftBTreeReal par bag t r p S` asserts that `S : Finset V` (rooted at `r ∈ S` with
root parent `p`, parent map `par`, and bag map `bag`) realizes `t : BTree` node-for-node. -/
inductive RefGraftBTreeReal {V : Type*} [DecidableEq V]
    (par : V → Option V) (bag : V → Finset ℕ) :
    BTree → V → Option V → Finset V → Prop where
  | leaf (B : Finset ℕ) (r : V) (p : Option V) :
      par r = p → bag r = B →
      RefGraftBTreeReal par bag (BTree.leaf B) r p {r}
  | unary (B : Finset ℕ) (c : BTree) (r rc : V) (p : Option V) (Sc : Finset V) :
      par r = p → bag r = B → r ∉ Sc →
      RefGraftBTreeReal par bag c rc (some r) Sc →
      RefGraftBTreeReal par bag (BTree.unary B c) r p (insert r Sc)
  | binary (B : Finset ℕ) (l rT : BTree) (r rl rr : V) (p : Option V) (Sl Sr : Finset V) :
      par r = p → bag r = B → r ∉ Sl → r ∉ Sr → Disjoint Sl Sr →
      RefGraftBTreeReal par bag l rl (some r) Sl →
      RefGraftBTreeReal par bag rT rr (some r) Sr →
      RefGraftBTreeReal par bag (BTree.binary B l rT) r p (insert r (Sl ∪ Sr))

namespace RefGraftBTreeReal

variable {V : Type*} [DecidableEq V] {par : V → Option V} {bag : V → Finset ℕ}

lemma root_par {t : BTree} {r : V} {p : Option V} {S : Finset V}
    (h : RefGraftBTreeReal par bag t r p S) : par r = p := by
  cases h with
  | leaf _ _ _ hp _ => exact hp
  | unary _ _ _ _ _ _ hp _ _ _ => exact hp
  | binary _ _ _ _ _ _ _ _ _ hp _ _ _ _ _ _ => exact hp

/-- Every `RefGraftBTreeReal` yields a bijection `Fin t.size ≃ { u // u ∈ S }` preserving
root (`0 ↦ r`), bags (`bagAt`), and parents (`parentAt`, mapping `none` to `p`). -/
lemma exists_equiv {t : BTree} {r : V} {p : Option V} {S : Finset V}
    (h : RefGraftBTreeReal par bag t r p S) :
    ∃ e : Fin t.size ≃ { u : V // u ∈ S },
      (e ⟨0, t.size_pos⟩).1 = r ∧
      (∀ i : Fin t.size, bag (e i).1 = t.bagAt i) ∧
      (∀ i : Fin t.size, par (e i).1 =
        match t.parentAt i with
        | none => p
        | some q => some (e q).1) := by
  induction h with
  | leaf B r p hp hb =>
    let e : Fin (BTree.leaf B).size ≃ { u : V // u ∈ ({r} : Finset V) } :=
      { toFun := fun _ => ⟨r, Finset.mem_singleton_self r⟩
        invFun := fun _ => ⟨0, by simp [BTree.size]⟩
        left_inv := fun i => Fin.ext (by have := i.2; simp only [BTree.size] at this; dsimp only; wr_omega)
        right_inv := fun u => Subtype.ext (Finset.mem_singleton.mp u.2).symm }
    refine ⟨e, rfl, fun _ => hb, fun _ => hp⟩
  | unary B c r rc p Sc hp hb hrnot hc ih =>
    obtain ⟨ec, hec0, hecB, hecP⟩ := ih
    let toF : Fin (BTree.unary B c).size → { u : V // u ∈ insert r Sc } := fun i =>
      if h0 : i.1 = 0 then ⟨r, Finset.mem_insert_self r Sc⟩
      else
        let j : Fin c.size := ⟨i.1 - 1, by have := i.2; simp only [BTree.size] at this; wr_omega⟩
        ⟨(ec j).1, Finset.mem_insert_of_mem (ec j).2⟩
    let invF : { u : V // u ∈ insert r Sc } → Fin (BTree.unary B c).size := fun u =>
      if hr : u.1 = r then ⟨0, by simp [BTree.size]⟩
      else
        let j := ec.symm ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hr⟩
        ⟨j.1 + 1, by have := j.2; simp only [BTree.size]; wr_omega⟩
    let e : Fin (BTree.unary B c).size ≃ { u : V // u ∈ insert r Sc } :=
      { toFun := toF
        invFun := invF
        left_inv := fun i => by
          dsimp only [toF, invF]
          by_cases h0 : i.1 = 0
          · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
          · simp only [h0, ↓reduceDIte]
            have hne : (ec ⟨i.1 - 1, by have := i.2; simp only [BTree.size] at this; wr_omega⟩).1 ≠ r :=
              fun he => hrnot (he ▸ (ec _).2)
            simp only [hne, ↓reduceDIte]
            have hsym : ec.symm ⟨(ec ⟨i.1 - 1, by have := i.2; simp only [BTree.size] at this; wr_omega⟩).1,
                (ec ⟨i.1 - 1, by have := i.2; simp only [BTree.size] at this; wr_omega⟩).2⟩ =
                ⟨i.1 - 1, by have := i.2; simp only [BTree.size] at this; wr_omega⟩ := ec.symm_apply_apply _
            exact Fin.ext (by dsimp only; rw [hsym]; dsimp only; wr_omega)
        right_inv := fun u => by
          dsimp only [toF, invF]
          by_cases hr : u.1 = r
          · simp only [hr, ↓reduceDIte]; exact Subtype.ext hr.symm
          · simp only [hr, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel, Fin.eta]
            apply Subtype.ext; dsimp only
            exact congrArg Subtype.val (ec.apply_symm_apply ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left hr⟩) }
    refine ⟨e, by simp [e, toF], ?_, ?_⟩
    · intro i
      dsimp only [e, Equiv.coe_fn_mk, toF, BTree.bagAt]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]; exact hb
      · simp only [h0, ↓reduceDIte]; exact hecB _
    · intro i
      dsimp only [e, Equiv.coe_fn_mk, toF, BTree.parentAt]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]; exact hp
      · simp only [h0, ↓reduceDIte]
        have hpi := hecP ⟨i.1 - 1, by have := i.2; simp only [BTree.size] at this; wr_omega⟩
        cases hq : c.parentAt ⟨i.1 - 1, by have := i.2; simp only [BTree.size] at this; wr_omega⟩ with
        | none => rw [hq] at hpi; exact hpi
        | some q =>
          rw [hq] at hpi
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          exact hpi
  | binary B l rT r rl rr p Sl Sr hp hb hrL hrR hdisj hl hr ihl ihr =>
    obtain ⟨el, hel0, helB, helP⟩ := ihl
    obtain ⟨er, her0, herB, herP⟩ := ihr
    let toF : Fin (BTree.binary B l rT).size → { u : V // u ∈ insert r (Sl ∪ Sr) } := fun i =>
      if h0 : i.1 = 0 then ⟨r, Finset.mem_insert_self r _⟩
      else if hlt : i.1 - 1 < l.size then
        ⟨(el ⟨i.1 - 1, hlt⟩).1, Finset.mem_insert_of_mem (Finset.mem_union_left Sr (el _).2)⟩
      else
        let j : Fin rT.size := ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩
        ⟨(er j).1, Finset.mem_insert_of_mem (Finset.mem_union_right Sl (er j).2)⟩
    let invF : { u : V // u ∈ insert r (Sl ∪ Sr) } → Fin (BTree.binary B l rT).size := fun u =>
      if hr : u.1 = r then ⟨0, by simp [BTree.size]⟩
      else if huL : u.1 ∈ Sl then
        let j := el.symm ⟨u.1, huL⟩
        ⟨j.1 + 1, by have := j.2; simp only [BTree.size]; wr_omega⟩
      else
        have huR : u.1 ∈ Sr := (Finset.mem_union.mp ((Finset.mem_insert.mp u.2).resolve_left hr)).resolve_left huL
        let j := er.symm ⟨u.1, huR⟩
        ⟨j.1 + 1 + l.size, by have := j.2; simp only [BTree.size]; wr_omega⟩
    let e : Fin (BTree.binary B l rT).size ≃ { u : V // u ∈ insert r (Sl ∪ Sr) } :=
      { toFun := toF
        invFun := invF
        left_inv := fun i => by
          dsimp only [toF, invF]
          by_cases h0 : i.1 = 0
          · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
          · simp only [h0, ↓reduceDIte]
            by_cases hlt : i.1 - 1 < l.size
            · simp only [hlt, ↓reduceDIte]
              have hne : (el ⟨i.1 - 1, hlt⟩).1 ≠ r := fun he => hrL (he ▸ (el _).2)
              have hmemL : (el ⟨i.1 - 1, hlt⟩).1 ∈ Sl := (el _).2
              simp only [hne, hmemL, ↓reduceDIte]
              have hsym : el.symm ⟨(el ⟨i.1 - 1, hlt⟩).1, hmemL⟩ = ⟨i.1 - 1, hlt⟩ := el.symm_apply_apply _
              exact Fin.ext (by dsimp only; rw [hsym]; dsimp only; wr_omega)
            · simp only [hlt, ↓reduceDIte]
              have hne : (er ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩).1 ≠ r :=
                fun he => hrR (he ▸ (er _).2)
              have hnotL : (er ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩).1 ∉ Sl :=
                fun hm => Finset.disjoint_left.mp hdisj hm (er _).2
              simp only [hne, hnotL, ↓reduceDIte]
              have hsym : er.symm ⟨(er ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩).1,
                  (er ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩).2⟩ =
                  ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩ := er.symm_apply_apply _
              exact Fin.ext (by dsimp only; rw [hsym]; dsimp only; wr_omega)
        right_inv := fun u => by
          dsimp only [toF, invF]
          by_cases hr : u.1 = r
          · simp only [hr, ↓reduceDIte]; exact Subtype.ext hr.symm
          · simp only [hr, ↓reduceDIte]
            by_cases huL : u.1 ∈ Sl
            · simp only [huL, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel, Fin.is_lt, Fin.eta]
              apply Subtype.ext; dsimp only
              exact congrArg Subtype.val (el.apply_symm_apply ⟨u.1, huL⟩)
            · simp only [huL, ↓reduceDIte]
              wr_set j := er.symm ⟨u.1, (Finset.mem_union.mp ((Finset.mem_insert.mp u.2).resolve_left hr)).resolve_left huL⟩
              have hne0 : j.1 + 1 + l.size ≠ 0 := by wr_omega
              have hnotlt : ¬ (j.1 + 1 + l.size - 1 < l.size) := by wr_omega
              rw [dite_eq_right hne0, dite_eq_right hnotlt]
              have hidx : (⟨j.1 + 1 + l.size - 1 - l.size, by have := j.2; wr_omega⟩ : Fin rT.size) = j :=
                Fin.ext (by dsimp only; wr_omega)
              apply Subtype.ext
              dsimp only
              rw [hidx]
              exact congrArg Subtype.val (er.apply_symm_apply _) }
    refine ⟨e, by simp [e, toF], ?_, ?_⟩
    · intro i
      dsimp only [e, Equiv.coe_fn_mk, toF, BTree.bagAt]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]; exact hb
      · simp only [h0, ↓reduceDIte]
        by_cases hlt : i.1 - 1 < l.size
        · simp only [hlt, ↓reduceDIte]; exact helB _
        · simp only [hlt, ↓reduceDIte]; exact herB _
    · intro i
      dsimp only [e, Equiv.coe_fn_mk, toF, BTree.parentAt]
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte]; exact hp
      · simp only [h0, ↓reduceDIte]
        by_cases hlt : i.1 - 1 < l.size
        · simp only [hlt, ↓reduceDIte]
          have hpi := helP ⟨i.1 - 1, hlt⟩
          cases hq : l.parentAt ⟨i.1 - 1, hlt⟩ with
          | none => rw [hq] at hpi; exact hpi
          | some q =>
            rw [hq] at hpi
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
              Nat.add_sub_cancel, Fin.is_lt]
            exact hpi
        · simp only [hlt, ↓reduceDIte]
          let j : Fin rT.size := ⟨i.1 - 1 - l.size, by have := i.2; simp only [BTree.size] at this; wr_omega⟩
          have hpi := herP j
          cases hq : rT.parentAt j with
          | none => rw [hq] at hpi; exact hpi
          | some q =>
            rw [hq] at hpi
            have hne0 : q.1 + 1 + l.size ≠ 0 := by wr_omega
            have hnotlt : ¬ (q.1 + 1 + l.size - 1 < l.size) := by wr_omega
            simp only [hne0, hnotlt, ↓reduceDIte]
            have hidx : (⟨q.1 + 1 + l.size - 1 - l.size, by have := q.2; wr_omega⟩ : Fin rT.size) = q :=
              Fin.ext (by dsimp only; wr_omega)
            rw [hidx]; exact hpi

/-- When `RefGraftBTreeReal par bag t r none Finset.univ` holds on a finite type `V`, builds
the `RootedTD V` with `root = r`, `parent = par`, `bag = bag` and an explicit `RefGraftTDIso`
to `t.toRootedTD`. -/
noncomputable def toRootedTD_iso [Fintype V] {t : BTree} {r : V}
    (h : RefGraftBTreeReal par bag t r none Finset.univ) :
    { D : RootedTD V // D.tree.root = r ∧ D.tree.parent = par ∧ D.bag = bag ∧
      Nonempty (RefGraftTDIso D t.toRootedTD) } := by
  have heq := h.exists_equiv
  let eSub : Fin t.size ≃ { u : V // u ∈ (Finset.univ : Finset V) } := heq.choose
  have h0 := heq.choose_spec.1
  have hB := heq.choose_spec.2.1
  have hP := heq.choose_spec.2.2
  let e : Fin t.size ≃ V := eSub.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have he0 : e ⟨0, t.size_pos⟩ = r := h0
  have heB : ∀ i, bag (e i) = t.bagAt i := hB
  have heP : ∀ i, par (e i) = (t.parentAt i).map e := fun i => by
    have := hP i; cases hq : t.parentAt i with
    | none => rw [hq] at this; exact this
    | some q => rw [hq] at this; exact this
  have hstep : ∀ k (i : Fin t.size),
      (parentStep par)^[k] (some (e i)) = ((parentStep t.parentAt)^[k] (some i)).map e := by
    intro k; induction k with
    | zero => intro i; rfl
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      change (parentStep par)^[k] (par (e i)) = ((parentStep t.parentAt)^[k] (t.parentAt i)).map e
      rw [heP i]
      cases t.parentAt i with
      | none =>
        simp only [Option.map_none]
        have hnone : ∀ (f : V → Option V) (n : ℕ), (parentStep f)^[n] none = none := by
          intro f n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
        have hnone2 : ∀ (f : Fin t.size → Option (Fin t.size)) (n : ℕ), (parentStep f)^[n] none = none := by
          intro f n; induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply]; exact ihn
        rw [hnone, hnone2]; rfl
      | some q => exact ih q
  let D : RootedTD V :=
    { tree :=
        { root := r
          parent := par
          parent_root := h.root_par
          reaches_root := fun u => by
            obtain ⟨k, hk⟩ := t.toRootedTree.reaches_root (e.symm u)
            change (parentStep t.parentAt)^[k] (some (e.symm u)) = some ⟨0, t.size_pos⟩ at hk
            refine ⟨k, ?_⟩
            have h1 := hstep k (e.symm u)
            rw [e.apply_symm_apply u] at h1
            rw [h1, hk]; simp [he0] }
      bag := bag }
  have hiso : RefGraftTDIso D t.toRootedTD :=
    { equiv := e.symm
      map_root := by
        change e.symm r = ⟨0, t.size_pos⟩
        rw [← he0, e.symm_apply_apply]
      map_parent := fun u => by
        change t.parentAt (e.symm u) = (par u).map e.symm
        have h1 := heP (e.symm u)
        rw [e.apply_symm_apply u] at h1
        rw [h1, Option.map_map]
        have hcomp : (e.symm ∘ e) = id := funext e.symm_apply_apply
        rw [hcomp, Option.map_id]; rfl
      map_bag := fun u => by
        change t.bagAt (e.symm u) = bag u
        have h1 := heB (e.symm u)
        rw [e.apply_symm_apply u] at h1
        exact h1.symm }
  exact ⟨D, rfl, rfl, rfl, ⟨hiso⟩⟩

/-! ## Section 2: Realizing `rootedTDToBTree` -/

/-- General realization of `rootedTDToBTree D hbin graft u` under an embedding `f : W → V`
(restricted to `D.tree.subtree u₀`) and leaf graft realizations `graft`. -/
lemma of_rootedTDToBTree {W : Type*} [Fintype W] [DecidableEq W]
    (D : RootedTD W) (hbin : D.tree.IsBinary)
    (graft : W → Option BTree) (f : W → V)
    (rG : W → V) (SG : W → Finset V) (u₀ : W)
    (hf_inj : ∀ x ∈ D.tree.subtree u₀, ∀ y ∈ D.tree.subtree u₀, f x = f y → x = y)
    (hbag_f : ∀ w ∈ D.tree.subtree u₀, bag (f w) = D.bag w)
    (hpar_f : ∀ w ∈ D.tree.subtree u₀, ∀ pW ∈ D.tree.subtree u₀,
      D.tree.parent w = some pW → par (f w) = some (f pW))
    (hgraft_real : ∀ w ∈ D.tree.subtree u₀, D.tree.children w = ∅ → ∀ g : BTree, graft w = some g →
      RefGraftBTreeReal par bag g (rG w) (some (f w)) (SG w))
    (hgraft_empty : ∀ w ∈ D.tree.subtree u₀, D.tree.children w ≠ ∅ ∨ graft w = none → SG w = ∅)
    (hgraft_disj_f : ∀ w ∈ D.tree.subtree u₀, ∀ x ∈ D.tree.subtree u₀, f x ∉ SG w)
    (hgraft_disj : ∀ w₁ ∈ D.tree.subtree u₀, ∀ w₂ ∈ D.tree.subtree u₀,
      w₁ ≠ w₂ → Disjoint (SG w₁) (SG w₂)) :
    ∀ u ∈ D.tree.subtree u₀, ∀ (pu : Option V), par (f u) = pu →
      RefGraftBTreeReal par bag (rootedTDToBTree D hbin graft u) (f u) pu
        ((D.tree.subtree u).image f ∪ (D.tree.subtree u).biUnion SG) := by
  have hsub_trans : ∀ {a b : W}, a ∈ D.tree.subtree u₀ → b ∈ D.tree.subtree a → b ∈ D.tree.subtree u₀ := by
    intro a b ha hb
    rw [D.tree.mem_subtree_iff] at ha hb ⊢
    exact D.tree.ancestor_trans ha hb
  intro u
  induction hn : D.tree.height u using Nat.strongRecOn generalizing u with
  | ind h ih =>
    intro hu0 pu hpu
    have hsub_self : u ∈ D.tree.subtree u := D.tree.mem_subtree_iff.mpr (D.tree.ancestor_refl u)
    by_cases h0 : D.tree.children u = ∅
    · have hsub_eq : D.tree.subtree u = {u} := by
        rw [D.tree.subtree_eq_insert_biUnion_children, h0]; simp
      cases hgu : graft u with
      | none =>
        have hdef : rootedTDToBTree D hbin graft u = BTree.leaf (D.bag u) := by
          conv_lhs => rw [rootedTDToBTree.eq_def]
          simp only [h0, hgu, ↓reduceDIte]
        have hS : (D.tree.subtree u).image f ∪ (D.tree.subtree u).biUnion SG = {f u} := by
          rw [hsub_eq, Finset.image_singleton, Finset.singleton_biUnion,
            hgraft_empty u hu0 (Or.inr hgu), Finset.union_empty]
        rw [hdef, hS]
        exact RefGraftBTreeReal.leaf (D.bag u) (f u) pu hpu (hbag_f u hu0)
      | some g =>
        have hdef : rootedTDToBTree D hbin graft u = BTree.unary (D.bag u) g := by
          conv_lhs => rw [rootedTDToBTree.eq_def]
          simp only [h0, hgu, ↓reduceDIte]
        have hS : (D.tree.subtree u).image f ∪ (D.tree.subtree u).biUnion SG = insert (f u) (SG u) := by
          rw [hsub_eq, Finset.image_singleton, Finset.singleton_biUnion, Finset.singleton_union]
        rw [hdef, hS]
        exact RefGraftBTreeReal.unary (D.bag u) g (f u) (rG u) pu (SG u) hpu (hbag_f u hu0)
          (hgraft_disj_f u hu0 u hu0) (hgraft_real u hu0 h0 g hgu)
    · by_cases h1 : ∃ c, D.tree.children u = {c}
      · let c := h1.choose
        have hc_eq : D.tree.children u = {c} := h1.choose_spec
        have hc_mem : c ∈ D.tree.children u := hc_eq ▸ Finset.mem_singleton_self c
        have hc_par : D.tree.parent c = some u := (D.tree.mem_children_iff).mp hc_mem
        have hc0 : c ∈ D.tree.subtree u₀ := hsub_trans hu0 (D.tree.mem_subtree_iff.mpr (D.tree.ancestor_of_parent hc_par))
        have hhc_lt : D.tree.height c < h := by
          rw [← hn, D.tree.height_eq_succ_sup_children ⟨c, hc_mem⟩]
          have := Finset.le_sup (f := D.tree.height) hc_mem; wr_omega
        have hdef : rootedTDToBTree D hbin graft u =
            BTree.unary (D.bag u) (rootedTDToBTree D hbin graft c) := by
          conv_lhs => rw [rootedTDToBTree.eq_def]
          simp only [h0, h1, ↓reduceDIte]; rfl
        have hsub_eq : D.tree.subtree u = insert u (D.tree.subtree c) := by
          rw [D.tree.subtree_eq_insert_biUnion_children, hc_eq]; simp
        have hu_not_c : u ∉ D.tree.subtree c := by
          intro hm; have hanc := D.tree.mem_subtree_iff.mp hm
          have hdep_u := D.tree.depth_le_of_ancestor hanc
          have hdep_c := D.tree.depth_eq_succ_of_parent hc_par; wr_omega
        have hS : (D.tree.subtree u).image f ∪ (D.tree.subtree u).biUnion SG =
            insert (f u) ((D.tree.subtree c).image f ∪ (D.tree.subtree c).biUnion SG) := by
          rw [hsub_eq, Finset.image_insert, Finset.biUnion_insert,
            hgraft_empty u hu0 (Or.inl h0), Finset.empty_union, Finset.insert_union]
        have hfu_not : f u ∉ (D.tree.subtree c).image f ∪ (D.tree.subtree c).biUnion SG := by
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
          rintro (⟨x, hx, hfx⟩ | ⟨w, hw, hfw⟩)
          · exact hu_not_c (hf_inj x (hsub_trans hc0 hx) u hu0 hfx ▸ hx)
          · exact hgraft_disj_f w (hsub_trans hc0 hw) u hu0 hfw
        rw [hdef, hS]
        exact RefGraftBTreeReal.unary (D.bag u) _ (f u) (f c) pu _ hpu (hbag_f u hu0) hfu_not
          (ih (D.tree.height c) hhc_lt c rfl hc0 (some (f u)) (hpar_f c hc0 u hu0 hc_par))
      · have h2 : ∃ c₁ c₂, c₁ ≠ c₂ ∧ D.tree.children u = {c₁, c₂} := by
          have hc := hbin u
          rcases Nat.le_iff_lt_or_eq.mp hc with hlt | heq2
          · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hlt) with hz | ho
            · exact absurd (Finset.card_eq_zero.mp (by wr_omega)) h0
            · exact absurd (Finset.card_eq_one.mp ho) h1
          · exact Finset.card_eq_two.mp heq2
        let c₁ := h2.choose
        let c₂ := h2.choose_spec.choose
        have hc12_ne : c₁ ≠ c₂ := h2.choose_spec.choose_spec.1
        have hc12_eq : D.tree.children u = {c₁, c₂} := h2.choose_spec.choose_spec.2
        have hc1_mem : c₁ ∈ D.tree.children u := hc12_eq ▸ Finset.mem_insert_self _ _
        have hc2_mem : c₂ ∈ D.tree.children u := hc12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hc1_par : D.tree.parent c₁ = some u := (D.tree.mem_children_iff).mp hc1_mem
        have hc2_par : D.tree.parent c₂ = some u := (D.tree.mem_children_iff).mp hc2_mem
        have hc10 : c₁ ∈ D.tree.subtree u₀ := hsub_trans hu0 (D.tree.mem_subtree_iff.mpr (D.tree.ancestor_of_parent hc1_par))
        have hc20 : c₂ ∈ D.tree.subtree u₀ := hsub_trans hu0 (D.tree.mem_subtree_iff.mpr (D.tree.ancestor_of_parent hc2_par))
        have hh1_lt : D.tree.height c₁ < h := by
          rw [← hn, D.tree.height_eq_succ_sup_children ⟨c₁, hc1_mem⟩]
          have := Finset.le_sup (f := D.tree.height) hc1_mem; wr_omega
        have hh2_lt : D.tree.height c₂ < h := by
          rw [← hn, D.tree.height_eq_succ_sup_children ⟨c₂, hc2_mem⟩]
          have := Finset.le_sup (f := D.tree.height) hc2_mem; wr_omega
        have hdef : rootedTDToBTree D hbin graft u =
            BTree.binary (D.bag u) (rootedTDToBTree D hbin graft c₁) (rootedTDToBTree D hbin graft c₂) := by
          rw [rootedTDToBTree.eq_def]; simp only [h0, h1, ↓reduceDIte]; rfl
        have hsub_eq : D.tree.subtree u = insert u (D.tree.subtree c₁ ∪ D.tree.subtree c₂) := by
          rw [D.tree.subtree_eq_insert_biUnion_children, hc12_eq]; simp
        have hdisj_sub : Disjoint (D.tree.subtree c₁) (D.tree.subtree c₂) :=
          D.tree.children_subtree_disjoint hc1_mem hc2_mem hc12_ne
        have hu_not_1 : u ∉ D.tree.subtree c₁ := fun hm => by
          have := D.tree.depth_le_of_ancestor (D.tree.mem_subtree_iff.mp hm)
          have := D.tree.depth_eq_succ_of_parent hc1_par; wr_omega
        have hu_not_2 : u ∉ D.tree.subtree c₂ := fun hm => by
          have := D.tree.depth_le_of_ancestor (D.tree.mem_subtree_iff.mp hm)
          have := D.tree.depth_eq_succ_of_parent hc2_par; wr_omega
        have hfu_not1 : f u ∉ (D.tree.subtree c₁).image f ∪ (D.tree.subtree c₁).biUnion SG := by
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
          rintro (⟨x, hx, hfx⟩ | ⟨w, hw, hfw⟩)
          · exact hu_not_1 (hf_inj x (hsub_trans hc10 hx) u hu0 hfx ▸ hx)
          · exact hgraft_disj_f w (hsub_trans hc10 hw) u hu0 hfw
        have hfu_not2 : f u ∉ (D.tree.subtree c₂).image f ∪ (D.tree.subtree c₂).biUnion SG := by
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
          rintro (⟨x, hx, hfx⟩ | ⟨w, hw, hfw⟩)
          · exact hu_not_2 (hf_inj x (hsub_trans hc20 hx) u hu0 hfx ▸ hx)
          · exact hgraft_disj_f w (hsub_trans hc20 hw) u hu0 hfw
        have hdisj_S : Disjoint ((D.tree.subtree c₁).image f ∪ (D.tree.subtree c₁).biUnion SG)
            ((D.tree.subtree c₂).image f ∪ (D.tree.subtree c₂).biUnion SG) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hy1 hy2
          rcases hy1 with ⟨x1, hx1, rfl⟩ | ⟨w1, hw1, hyw1⟩ <;>
            rcases hy2 with ⟨x2, hx2, hfx⟩ | ⟨w2, hw2, hyw2⟩
          · exact Finset.disjoint_left.mp hdisj_sub hx1 (hf_inj x2 (hsub_trans hc20 hx2) x1 (hsub_trans hc10 hx1) hfx ▸ hx2)
          · exact hgraft_disj_f w2 (hsub_trans hc20 hw2) x1 (hsub_trans hc10 hx1) hyw2
          · exact hgraft_disj_f w1 (hsub_trans hc10 hw1) x2 (hsub_trans hc20 hx2) (hfx ▸ hyw1)
          · exact Finset.disjoint_left.mp
              (hgraft_disj w1 (hsub_trans hc10 hw1) w2 (hsub_trans hc20 hw2)
                (fun he => Finset.disjoint_left.mp hdisj_sub hw1 (he ▸ hw2))) hyw1 hyw2
        have hS : (D.tree.subtree u).image f ∪ (D.tree.subtree u).biUnion SG =
            insert (f u) (((D.tree.subtree c₁).image f ∪ (D.tree.subtree c₁).biUnion SG) ∪
              ((D.tree.subtree c₂).image f ∪ (D.tree.subtree c₂).biUnion SG)) := by
          rw [hsub_eq, Finset.image_insert, Finset.biUnion_insert,
            hgraft_empty u hu0 (Or.inl h0), Finset.empty_union, Finset.image_union]
          ext y; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, or_and_right, exists_or]
          constructor
          · rintro ((h | h | h) | h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl (Or.inl h))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl (Or.inr h))
            · exact Or.inr (Or.inr (Or.inr h))
          · rintro (h | (h | h) | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inr (Or.inr h))
            · exact Or.inr (Or.inr h)
        rw [hdef, hS]
        exact RefGraftBTreeReal.binary (D.bag u) _ _ (f u) (f c₁) (f c₂) pu _ _
          hpu (hbag_f u hu0) hfu_not1 hfu_not2 hdisj_S
          (ih (D.tree.height c₁) hh1_lt c₁ rfl hc10 (some (f u)) (hpar_f c₁ hc10 u hu0 hc1_par))
          (ih (D.tree.height c₂) hh2_lt c₂ rfl hc20 (some (f u)) (hpar_f c₂ hc20 u hu0 hc2_par))

/-! ## Section 3: Realizing `LTree.attachDirect` from `RefGraftLTreeFlat` -/

/-- Realizes `T.attachDirect B unitBTree` for any strictly binary `T : LTree α` (`T.NoUnary`)
whose mapped flat topology is realized by `RefGraftLTreeFlat`. -/
lemma of_LTreeFlat {α : Type*} [DecidableEq α] {localCap pTop : ℕ}
    {locPar locLeft locRight : List ℕ}
    {ints0 : Finset ℕ} {leaves0 : Finset α}
    (B : Finset ℕ) (unitBTree : α → BTree) (unitRoot : α → ℕ)
    (nodeOf : ℕ → V) (leafNode : α → V) (leafS : α → Finset V)
    (hnode_inj : ∀ u₁ ∈ ints0, ∀ u₂ ∈ ints0, nodeOf u₁ = nodeOf u₂ → u₁ = u₂)
    (hpar_int : ∀ u ∈ ints0, ∀ p, (p ∈ ints0 ∨ p = pTop) → locPar.getD u localCap = p →
      par (nodeOf u) = some (nodeOf p))
    (hbag_int : ∀ u ∈ ints0, bag (nodeOf u) = B)
    (hleaf_real : ∀ a ∈ leaves0, ∀ p, (p ∈ ints0 ∨ p = pTop) → locPar.getD (unitRoot a) localCap = p →
      RefGraftBTreeReal par bag (unitBTree a) (leafNode a) (some (nodeOf p)) (leafS a))
    (hleaf_disj_int : ∀ a ∈ leaves0, ∀ u ∈ ints0, nodeOf u ∉ leafS a)
    (hleaf_disj : ∀ a₁ ∈ leaves0, ∀ a₂ ∈ leaves0, a₁ ≠ a₂ → Disjoint (leafS a₁) (leafS a₂)) :
    ∀ (T : LTree α) (r p : ℕ) (ints : Finset ℕ),
      T.NoUnary → T.leaves.Nodup →
      (∀ a ∈ T.leaves, a ∈ leaves0) →
      (∀ u ∈ ints, u ∈ ints0) →
      (p ∈ ints0 ∨ p = pTop) →
      RefGraftLTreeFlat localCap locPar locLeft locRight (T.map unitRoot) r p ints →
      RefGraftBTreeReal par bag (T.attachDirect B unitBTree)
        (match T with | LTree.leaf a => leafNode a | _ => nodeOf r)
        (some (nodeOf p))
        (ints.image nodeOf ∪ T.leaves.toFinset.biUnion leafS) := by
  intro T; induction T with
  | leaf a =>
    intro r p ints _ _ hsubL _ hp_mem hflat
    obtain ⟨rfl, _, rfl, hr_par⟩ := hflat
    have hS : (∅ : Finset ℕ).image nodeOf ∪ ([a] : List α).toFinset.biUnion leafS = leafS a := by
      simp
    dsimp only [LTree.attachDirect, LTree.leaves]
    rw [hS]
    exact hleaf_real a (hsubL a (List.mem_singleton_self a)) p hp_mem hr_par
  | unary _ =>
    intro _ _ _ hnu; simp [LTree.NoUnary] at hnu
  | binary l rT ihl ihr =>
    intro r p ints hnu hnd hsubL hsubI hp_mem hflat
    simp only [LTree.NoUnary] at hnu
    simp only [LTree.leaves, List.nodup_append] at hnd
    obtain ⟨rl, rr, intsL, intsR, _, hr_par, _, _, _, hr_notL, hr_notR, hdisj_I, rfl, hflatL, hflatR⟩ := hflat
    have hsubL_l : ∀ a ∈ l.leaves, a ∈ leaves0 := fun a ha =>
      hsubL a (by simp [LTree.leaves, ha])
    have hsubL_r : ∀ a ∈ rT.leaves, a ∈ leaves0 := fun a ha =>
      hsubL a (by simp [LTree.leaves, ha])
    have hsubI_l : ∀ u ∈ intsL, u ∈ ints0 := fun u hu =>
      hsubI u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
    have hsubI_r : ∀ u ∈ intsR, u ∈ ints0 := fun u hu =>
      hsubI u (Finset.mem_insert_of_mem (Finset.mem_union_right _ hu))
    have hr_in0 : r ∈ ints0 := hsubI r (Finset.mem_insert_self r _)
    have hrealL := ihl rl r intsL hnu.1 hnd.1 hsubL_l hsubI_l (Or.inl hr_in0) hflatL
    have hrealR := ihr rr r intsR hnu.2 hnd.2.1 hsubL_r hsubI_r (Or.inl hr_in0) hflatR
    have hr_not_SL : nodeOf r ∉ intsL.image nodeOf ∪ l.leaves.toFinset.biUnion leafS := by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
      rintro (⟨u, hu, heq⟩ | ⟨a, ha, hmem⟩)
      · exact hr_notL (hnode_inj u (hsubI_l u hu) r hr_in0 heq ▸ hu)
      · exact hleaf_disj_int a (hsubL_l a (List.mem_toFinset.mp ha)) r hr_in0 hmem
    have hr_not_SR : nodeOf r ∉ intsR.image nodeOf ∪ rT.leaves.toFinset.biUnion leafS := by
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
      rintro (⟨u, hu, heq⟩ | ⟨a, ha, hmem⟩)
      · exact hr_notR (hnode_inj u (hsubI_r u hu) r hr_in0 heq ▸ hu)
      · exact hleaf_disj_int a (hsubL_r a (List.mem_toFinset.mp ha)) r hr_in0 hmem
    have hdisj_LR : Disjoint (intsL.image nodeOf ∪ l.leaves.toFinset.biUnion leafS)
        (intsR.image nodeOf ∪ rT.leaves.toFinset.biUnion leafS) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hy1 hy2
      rcases hy1 with ⟨u1, hu1, rfl⟩ | ⟨a1, ha1, hma1⟩ <;>
        rcases hy2 with ⟨u2, hu2, heq⟩ | ⟨a2, ha2, hma2⟩
      · exact Finset.disjoint_left.mp hdisj_I hu1 (hnode_inj u2 (hsubI_r u2 hu2) u1 (hsubI_l u1 hu1) heq ▸ hu2)
      · exact hleaf_disj_int a2 (hsubL_r a2 (List.mem_toFinset.mp ha2)) u1 (hsubI_l u1 hu1) hma2
      · exact hleaf_disj_int a1 (hsubL_l a1 (List.mem_toFinset.mp ha1)) u2 (hsubI_r u2 hu2) (heq ▸ hma1)
      · exact Finset.disjoint_left.mp
          (hleaf_disj a1 (hsubL_l a1 (List.mem_toFinset.mp ha1))
            a2 (hsubL_r a2 (List.mem_toFinset.mp ha2))
            (hnd.2.2 a1 (List.mem_toFinset.mp ha1) a2 (List.mem_toFinset.mp ha2))) hma1 hma2
    have hS_eq : (insert r (intsL ∪ intsR)).image nodeOf ∪ (l.leaves ++ rT.leaves).toFinset.biUnion leafS =
        insert (nodeOf r) ((intsL.image nodeOf ∪ l.leaves.toFinset.biUnion leafS) ∪
          (intsR.image nodeOf ∪ rT.leaves.toFinset.biUnion leafS)) := by
      rw [Finset.image_insert, Finset.image_union, List.toFinset_append]
      ext y; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, or_and_right, exists_or]
      constructor
      · rintro ((h | h | h) | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | (h | h) | h | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr h)
    dsimp only [LTree.attachDirect, LTree.leaves]
    rw [hS_eq]
    exact RefGraftBTreeReal.binary B _ _ (nodeOf r) _ _ (some (nodeOf p)) _ _
      (hpar_int r hr_in0 p hp_mem hr_par) (hbag_int r hr_in0) hr_not_SL hr_not_SR hdisj_LR
      hrealL hrealR

end RefGraftBTreeReal

end RefGraftBTreeRealSec

end MinorDecomp.Dyn
