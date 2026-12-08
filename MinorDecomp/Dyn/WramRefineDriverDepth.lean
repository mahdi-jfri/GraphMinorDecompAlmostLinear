module

public import MinorDecomp.Dyn.WramRefineDriverSpec
public import MinorDecomp.Dyn.ClosureQuery

import Mathlib.Tactic.Linarith
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The depths of `W ∪ App(W)` (`refDepthStage`)

The closure DP of `refRefine` reads the depth of each node of `W ∪ App(W)` in the array `dep`
(`refClosurePhaseSpec`). The steady state keeps no depths, since `DynTDCoreValid` fixes only the
length of `dep`. So `refRefine` first computes these depths with `refDepthStage`.

The stage writes `0` at the root. Then it walks `W` from its end to its start. Since `W` lists
each node before its parent, this walk meets each node after its parent. At each node `x` it
writes `dep[x] + 1` at the children of `x` (with `refDepthSet`, which skips an empty child
slot). When the walk reaches `x`, its parent has been handled, so `dep[x]` already holds the
depth of `x`.

* `refDepthStep` and `refDepthAfter`: the pure model of one step and of the walk.
* `refDepthAfter_depth`: after the walk from position `i` on, `dep` holds the depth of the root
  and of each child of a node at a position at least `i`.
* `refDepthStageSpec` and `refDepthStage_meets`: the specification and its proof. The post gives
  the depths of all nodes of `dpNodes D.tree W`.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep RootedTD
open scoped Classical

section RefDepthStage

/-- Writes `v` at the slot `l` of `dep` when `l < cap` (`O(1)`). -/
wram_def refDepthSet (pDep, cap, l, v) {
  if l < cap {
    mem[pDep + l] := v
  }
  return 0
}

/-- The depth stage of `refRefine`. It writes `0` at the root, then walks `W` from its end, and
at each node `x` it writes `dep[x] + 1` at the children of `x` with `setP` (`O(|W| + 1)`). -/
wram_def refDepthStage (setP : ℕ) (pW, kW, pLeft, pRight, pDep, cap, root) {
  mem[pDep + root] := 0
  i := kW
  while 0 < i {
    j := i - 1
    x := mem[pW + j]
    dx := mem[pDep + x]
    v := dx + 1
    l := mem[pLeft + x]
    _a := setP(pDep, cap, l, v)
    r := mem[pRight + x]
    _b := setP(pDep, cap, r, v)
    i := j
  }
  return 0
}

/-- One step of the walk at the slot `x`: write `dep[x] + 1` at the children of `x`. -/
def refDepthStep (cap : ℕ) (left right dep : List ℕ) (x : ℕ) : List ℕ :=
  let dx := dep.getD x 0
  let l := left.getD x cap
  let dep1 := if l < cap then dep.set l (dx + 1) else dep
  let r := right.getD x cap
  if r < cap then dep1.set r (dx + 1) else dep1

/-- The array `dep` after the walk over the slots `ws.drop i`, from the last one on. -/
def refDepthAfter (cap : ℕ) (left right dep0 : List ℕ) (ws : List ℕ) (i : ℕ) : List ℕ :=
  (ws.drop i).foldr (fun x acc => refDepthStep cap left right acc x) dep0

lemma refDepthStep_length (cap : ℕ) (left right dep : List ℕ) (x : ℕ) :
    (refDepthStep cap left right dep x).length = dep.length := by
  unfold refDepthStep
  dsimp only
  split_ifs <;> simp

lemma refDepthAfter_length (cap : ℕ) (left right dep0 ws : List ℕ) (i : ℕ) :
    (refDepthAfter cap left right dep0 ws i).length = dep0.length := by
  unfold refDepthAfter
  induction ws.drop i with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, refDepthStep_length, ih]

/-- One more position of the walk: the walk from `i` is the step at `ws[i]` after the walk from
`i + 1`. -/
lemma refDepthAfter_succ (cap : ℕ) (left right dep0 ws : List ℕ) {i : ℕ} (hi : i < ws.length) :
    refDepthAfter cap left right dep0 ws i =
      refDepthStep cap left right (refDepthAfter cap left right dep0 ws (i + 1)) ws[i] := by
  unfold refDepthAfter
  rw [List.drop_eq_getElem_cons hi, List.foldr_cons]

/-- An entry of a step: the step writes only at the two child slots. -/
lemma refDepthStep_getD {cap : ℕ} {left right dep : List ℕ} {x y : ℕ} (hy : y < dep.length) :
    (refDepthStep cap left right dep x).getD y 0 =
      if left.getD x cap < cap ∧ y = left.getD x cap ∨ right.getD x cap < cap ∧
        y = right.getD x cap then dep.getD x 0 + 1 else dep.getD y 0 := by
  unfold refDepthStep
  dsimp only
  have hset : ∀ (l : List ℕ) (p v : ℕ), y < l.length →
      (l.set p v).getD y 0 = if y = p then v else l.getD y 0 := by
    intro l p v hyl
    rw [List.getD_eq_getElem _ 0 (by simpa using hyl), List.getD_eq_getElem _ 0 hyl,
      List.getElem_set]
    by_cases h : p = y
    · simp [h]
    · simp [h, Ne.symm h]
  by_cases hr : right.getD x cap < cap
  · rw [ite_eq_left hr, hset _ _ _ (by split_ifs <;> simp [hy])]
    by_cases hl : left.getD x cap < cap
    · rw [ite_eq_left hl, hset _ _ _ hy]
      split_ifs <;> tauto
    · rw [ite_eq_right hl]
      split_ifs <;> tauto
  · rw [ite_eq_right hr]
    by_cases hl : left.getD x cap < cap
    · rw [ite_eq_left hl, hset _ _ _ hy]
      split_ifs <;> tauto
    · rw [ite_eq_right hl]
      split_ifs <;> tauto

/-- The two child slots of each node `w` hold the children of `w`: a slot below `cap` is the
slot of a child, and each child is in one of the two slots. -/
structure RefChildSlots {m : ℕ} (T : RootedTree (Fin m)) (cap : ℕ) (left right : List ℕ)
    (nid : Fin m → ℕ) : Prop where
  left_child : ∀ w, left.getD (nid w) cap < cap →
    ∃ y, nid y = left.getD (nid w) cap ∧ T.parent y = some w
  right_child : ∀ w, right.getD (nid w) cap < cap →
    ∃ y, nid y = right.getD (nid w) cap ∧ T.parent y = some w
  child_slot : ∀ w y, T.parent y = some w →
    left.getD (nid w) cap = nid y ∨ right.getD (nid w) cap = nid y

/-- **The walk gives the depths.** After the walk over the positions `i, i + 1, …` of `W`, the
array holds the depth of the root and of each child of a node at a position at least `i`. The
proof goes down from `i = |W|`, where only the root is claimed. At a position `i < |W|`, with
`w = W[i]`, the entry of `w` already holds its depth: `w` is the root, or its parent is in `W`
(`W` is a prefix) at a later position (`W` is bottom-up). The step writes `depth w + 1` only at
the slots of children of `w` (`RefChildSlots`), and this is their depth. -/
lemma refDepthAfter_depth {m cap : ℕ} {T : RootedTree (Fin m)} {left right dep0 : List ℕ}
    {nid : Fin m → ℕ} (hinj : Function.Injective nid) (hlt : ∀ v, nid v < cap)
    (hlen : dep0.length = cap) (hcs : RefChildSlots T cap left right nid)
    (hroot : dep0.getD (nid T.root) 0 = 0) {Wl : List (Fin m)}
    (hpref : T.IsPrefix Wl.toFinset)
    (hbu : ∀ (i j : ℕ) (hi : i < Wl.length) (hj : j < Wl.length),
      T.parent Wl[i] = some Wl[j] → i < j) :
    ∀ i ≤ Wl.length, ∀ z : Fin m,
      (z = T.root ∨ ∃ (j : ℕ) (hj : j < Wl.length), i ≤ j ∧ T.parent z = some Wl[j]) →
      (refDepthAfter cap left right dep0 (Wl.map nid) i).getD (nid z) 0 = T.depth z := by
  suffices H : ∀ t i, Wl.length - i = t → i ≤ Wl.length → ∀ z : Fin m,
      (z = T.root ∨ ∃ (j : ℕ) (hj : j < Wl.length), i ≤ j ∧ T.parent z = some Wl[j]) →
      (refDepthAfter cap left right dep0 (Wl.map nid) i).getD (nid z) 0 = T.depth z from
    fun i hi => H _ i rfl hi
  intro t
  induction t with
  | zero =>
    intro i ht hi z hz
    have hiW : i = Wl.length := by wr_omega
    subst hiW
    have hdrop : (Wl.map nid).drop Wl.length = [] := by simp
    unfold refDepthAfter
    rw [hdrop, List.foldr_nil]
    rcases hz with rfl | ⟨j, hj, hij, -⟩
    · rw [hroot, T.depth_root]
    · wr_omega
  | succ t ih =>
    intro i ht hi z hz
    have hiW : i < Wl.length := by wr_omega
    have hsub : Wl.length - (i + 1) = t := by rw [← Nat.sub_sub, ht, Nat.add_sub_cancel]
    wr_set w := Wl[i]'hiW with hw_def
    have hlen' : (refDepthAfter cap left right dep0 (Wl.map nid) (i + 1)).length = cap := by
      rw [refDepthAfter_length, hlen]
    -- The entry of `w` holds its depth.
    have hdw : (refDepthAfter cap left right dep0 (Wl.map nid) (i + 1)).getD (nid w) 0 =
        T.depth w := by
      refine ih (i + 1) hsub hiW w ?_
      cases hp : T.parent w with
      | none => exact Or.inl (T.parent_eq_none_iff.mp hp)
      | some p =>
        right
        have hpW : p ∈ Wl := List.mem_toFinset.mp
          (hpref w (List.mem_toFinset.mpr (List.getElem_mem hiW)) p hp)
        obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hpW
        refine ⟨j, hj, ?_, by rw [hjp]⟩
        exact hbu i j hiW hj (by rw [← hw_def, hjp]; exact hp)
    rw [refDepthAfter_succ _ _ _ _ _ (by simpa using hiW), List.getElem_map,
      refDepthStep_getD (by rw [hlen']; exact hlt z)]
    by_cases hc : left.getD (nid w) cap < cap ∧ nid z = left.getD (nid w) cap ∨
        right.getD (nid w) cap < cap ∧ nid z = right.getD (nid w) cap
    · -- The slot of `z` is a child slot of `w`, so `z` is a child of `w`.
      simp only [← hw_def, hc, ↓reduceIte, hdw]
      have hpz : T.parent z = some w := by
        rcases hc with ⟨hl, heq⟩ | ⟨hr, heq⟩
        · obtain ⟨y, hy, hpy⟩ := hcs.left_child w hl
          rwa [hinj (hy.trans heq.symm)] at hpy
        · obtain ⟨y, hy, hpy⟩ := hcs.right_child w hr
          rwa [hinj (hy.trans heq.symm)] at hpy
      rw [T.depth_eq_succ_of_parent hpz]
    · -- Otherwise `z` is not a child of `w`, and the walk from `i + 1` gives its entry.
      simp only [← hw_def, hc, ↓reduceIte]
      refine ih (i + 1) hsub hiW z ?_
      rcases hz with rfl | ⟨j, hj, hij, hpz⟩
      · exact Or.inl rfl
      · right
        rcases Nat.lt_or_ge i j with hlt' | hle
        · exact ⟨j, hj, hlt', hpz⟩
        · have hji : j = i := by wr_omega
          subst hji
          exfalso
          rcases hcs.child_slot w z hpz with hl | hr
          · exact hc (Or.inl ⟨hl ▸ hlt z, hl.symm⟩)
          · exact hc (Or.inr ⟨hr ▸ hlt z, hr.symm⟩)

/-- **The depths on `W ∪ App(W)`.** After the whole walk, the array holds the depth of each node
of `W` and of each appendix of `W`: such a node is the root or has its parent in `W`. -/
lemma refDepthAfter_dpNodes {m cap : ℕ} {T : RootedTree (Fin m)} {left right dep0 : List ℕ}
    {nid : Fin m → ℕ} (hinj : Function.Injective nid) (hlt : ∀ v, nid v < cap)
    (hlen : dep0.length = cap) (hcs : RefChildSlots T cap left right nid)
    (hroot : dep0.getD (nid T.root) 0 = 0) {Wl : List (Fin m)}
    (hpref : T.IsPrefix Wl.toFinset)
    (hbu : ∀ (i j : ℕ) (hi : i < Wl.length) (hj : j < Wl.length),
      T.parent Wl[i] = some Wl[j] → i < j) :
    ∀ v ∈ dpNodes T Wl.toFinset,
      (refDepthAfter cap left right dep0 (Wl.map nid) 0).getD (nid v) 0 = T.depth v := by
  intro v hv
  refine refDepthAfter_depth hinj hlt hlen hcs hroot hpref hbu 0 (Nat.zero_le _) v ?_
  have hpar : ∀ p, T.parent v = some p → p ∈ Wl →
      v = T.root ∨ ∃ (j : ℕ) (hj : j < Wl.length), 0 ≤ j ∧ T.parent v = some Wl[j] := by
    intro p hp hpW
    obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hpW
    exact Or.inr ⟨j, hj, Nat.zero_le _, by rw [hjp]; exact hp⟩
  rcases Finset.mem_union.mp hv with hvW | hva
  · rcases (T.parent v).eq_none_or_eq_some with hp | ⟨p, hp⟩
    · exact Or.inl (T.parent_eq_none_iff.mp hp)
    · exact hpar p hp (List.mem_toFinset.mp (hpref v hvW p hp))
  · obtain ⟨-, p, hpW, hp⟩ := T.mem_appendices_iff.mp hva
    exact hpar p hp (List.mem_toFinset.mp hpW)

/-- The child slots hold the children, from the exact links in the format of
`FlatTD.Represents`. -/
lemma refChildSlots_of_children {m cap : ℕ} {T : RootedTree (Fin m)} {left right : List ℕ}
    {nid : Fin m → ℕ}
    (hch : ∀ v : Fin m,
      let l := left.getD (nid v) cap
      let r := right.getD (nid v) cap
      (l = cap → r = cap → T.children v = ∅) ∧
      (l < cap → r = cap → ∃ y : Fin m, nid y = l ∧ T.children v = {y}) ∧
      (l = cap → r < cap → ∃ z : Fin m, nid z = r ∧ T.children v = {z}) ∧
      (l < cap → r < cap → ∃ y z : Fin m, y ≠ z ∧ nid y = l ∧ nid z = r ∧
        T.children v = {y, z}) ∧
      l ≤ cap ∧ r ≤ cap) :
    RefChildSlots T cap left right nid := by
  have hmem : ∀ {w y : Fin m} {c : Finset (Fin m)}, T.children w = c → y ∈ c →
      T.parent y = some w := fun hc hy => (T.mem_children_iff).mp (hc ▸ hy)
  refine ⟨fun w hl => ?_, fun w hr => ?_, fun w y hp => ?_⟩
  · obtain ⟨-, h10, -, h11, -, hrle⟩ := hch w
    rcases Nat.lt_or_ge (right.getD (nid w) cap) cap with hr | hr
    · obtain ⟨y, z, -, hy, -, hc⟩ := h11 hl hr
      exact ⟨y, hy, hmem hc (by simp)⟩
    · obtain ⟨y, hy, hc⟩ := h10 hl (by wr_omega)
      exact ⟨y, hy, hmem hc (by simp)⟩
  · obtain ⟨-, -, h01, h11, hlle, -⟩ := hch w
    rcases Nat.lt_or_ge (left.getD (nid w) cap) cap with hl | hl
    · obtain ⟨y, z, -, -, hz, hc⟩ := h11 hl hr
      exact ⟨z, hz, hmem hc (by simp)⟩
    · obtain ⟨z, hz, hc⟩ := h01 (by wr_omega) hr
      exact ⟨z, hz, hmem hc (by simp)⟩
  · have hy : y ∈ T.children w := (T.mem_children_iff).mpr hp
    obtain ⟨h00, h10, h01, h11, hlle, hrle⟩ := hch w
    rcases Nat.lt_or_ge (left.getD (nid w) cap) cap with hl | hl <;>
      rcases Nat.lt_or_ge (right.getD (nid w) cap) cap with hr | hr
    · obtain ⟨y', z', -, hy', hz', hc⟩ := h11 hl hr
      rw [hc, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Or.inl hy'.symm
      · exact Or.inr hz'.symm
    · obtain ⟨y', hy', hc⟩ := h10 hl (by wr_omega)
      rw [hc, Finset.mem_singleton] at hy
      subst hy
      exact Or.inl hy'.symm
    · obtain ⟨z', hz', hc⟩ := h01 (by wr_omega) hr
      rw [hc, Finset.mem_singleton] at hy
      subst hy
      exact Or.inr hz'.symm
    · rw [h00 (by wr_omega) (by wr_omega)] at hy
      exact absurd hy (Finset.notMem_empty y)

/-- The node at a position `i` of a bottom-up prefix is the root, or its parent is at a later
position. -/
lemma refPrefix_root_or_later {m : ℕ} {T : RootedTree (Fin m)} {Wl : List (Fin m)}
    (hpref : T.IsPrefix Wl.toFinset)
    (hbu : ∀ (i j : ℕ) (hi : i < Wl.length) (hj : j < Wl.length),
      T.parent Wl[i] = some Wl[j] → i < j) {i : ℕ} (hi : i < Wl.length) :
    Wl[i] = T.root ∨ ∃ (j : ℕ) (hj : j < Wl.length), i + 1 ≤ j ∧ T.parent Wl[i] = some Wl[j] := by
  cases hp : T.parent Wl[i] with
  | none => exact Or.inl (T.parent_eq_none_iff.mp hp)
  | some p =>
    right
    have hpW : p ∈ Wl := List.mem_toFinset.mp
      (hpref _ (List.mem_toFinset.mpr (List.getElem_mem hi)) p hp)
    obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hpW
    exact ⟨j, hj, hbu i j hi hj (by rw [hjp]; exact hp), by rw [hjp]⟩

/-! ## The specifications -/

/-- Specification of `refDepthSet`: `dep` gets `v` at `l` when `l < cap`. -/
def refDepthSetSpec (ws : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (dep, cap, l, v) args =>
    ⨆ pDep : ℕ, ⌜args = [pDep, cap, l, v] ∧ dep.length = cap ∧ 1 < 2 ^ ws⌝ *
      Assn.list pDep dep
  post := fun (dep, cap, l, v) args r =>
    ⨆ pDep : ℕ, ⌜args = [pDep, cap, l, v] ∧ r = 0⌝ *
      Assn.list pDep (if l < cap then dep.set l v else dep)

theorem refDepthSet_meets {ws : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some refDepthSet) :
    Meets ws prog f ((refDepthSetSpec ws).withCost fun _ _ => 20) := by
  sep_enter ⟨dep, cap, l, v⟩ with hlen h1ws
  sep_words
  sep_step -- if l < cap
  · have hl : l < cap := hcond
    have hpl : pDep + l < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
    sep_step -- mem[pDep + l] := v
    simp only [hl, ↓reduceIte]
    sep_step -- return 0
  · have hl : ¬ l < cap := by wr_omega
    sep_step -- skip
    simp only [hl, ↓reduceIte]
    sep_step -- return 0

/-- The input of `refDepthStage`: the tree `T` on `m` nodes with the slots `nid`, the prefix
`W`, the capacity, the two child arrays and the array `dep` on entry. -/
structure RefDepthIn where
  m : ℕ
  T : RootedTree (Fin m)
  nid : Fin m → ℕ
  Wl : List (Fin m)
  cap : ℕ
  left : List ℕ
  right : List ℕ
  dep0 : List ℕ

/-- The array `dep` after `refDepthStage`: `0` at the root, then the walk over `W`. -/
noncomputable def RefDepthIn.out (d : RefDepthIn) : List ℕ :=
  refDepthAfter d.cap d.left d.right (d.dep0.set (d.nid d.T.root) 0) (d.Wl.map d.nid) 0

lemma RefDepthIn.out_length (d : RefDepthIn) : d.out.length = d.dep0.length := by
  unfold RefDepthIn.out
  rw [refDepthAfter_length, List.length_set]

/-- **The stage gives the depths of `W ∪ App(W)`** (`refDepthAfter_dpNodes`), when the slots
are injective and below `cap`, the child slots hold the children, and `W` is a bottom-up
prefix. -/
lemma RefDepthIn.out_depth {d : RefDepthIn} (hinj : Function.Injective d.nid)
    (hlt : ∀ v, d.nid v < d.cap) (hdL : d.dep0.length = d.cap)
    (hcs : RefChildSlots d.T d.cap d.left d.right d.nid) (hpref : d.T.IsPrefix d.Wl.toFinset)
    (hbu : ∀ (i j : ℕ) (hi : i < d.Wl.length) (hj : j < d.Wl.length),
      d.T.parent d.Wl[i] = some d.Wl[j] → i < j) :
    ∀ v ∈ dpNodes d.T d.Wl.toFinset, d.out.getD (d.nid v) 0 = d.T.depth v := by
  have hroot : (d.dep0.set (d.nid d.T.root) 0).getD (d.nid d.T.root) 0 = 0 := by
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_set, hdL]; exact hlt _)]
    simp
  exact refDepthAfter_dpNodes hinj hlt (by rw [List.length_set, hdL]) hcs hroot hpref hbu

/-- **Specification of `refDepthStage`.** The pre asks that the slots `nid` be injective and
below `cap`, that the child slots hold the children (`RefChildSlots`), and that `W` be a
bottom-up prefix: then each value the stage writes is a depth, so less than `cap`. The post
gives `RefDepthIn.out`, which holds the depths of `W ∪ App(W)` (`RefDepthIn.out_depth`). -/
def refDepthStageSpec (ws : ℕ) : Spec RefDepthIn where
  pre := fun d args =>
    ⨆ (pW : ℕ) (pLeft : ℕ) (pRight : ℕ) (pDep : ℕ),
      ⌜args = [pW, d.Wl.length, pLeft, pRight, pDep, d.cap, d.nid d.T.root] ∧
        Function.Injective d.nid ∧ (∀ v, d.nid v < d.cap) ∧
        d.left.length = d.cap ∧ d.right.length = d.cap ∧ d.dep0.length = d.cap ∧
        RefChildSlots d.T d.cap d.left d.right d.nid ∧
        d.T.IsPrefix d.Wl.toFinset ∧
        (∀ (i j : ℕ) (hi : i < d.Wl.length) (hj : j < d.Wl.length),
          d.T.parent d.Wl[i] = some d.Wl[j] → i < j) ∧
        d.cap < 2 ^ ws⌝ *
      Assn.list pW (d.Wl.map d.nid) * Assn.list pLeft d.left * Assn.list pRight d.right *
      Assn.list pDep d.dep0
  post := fun d args r =>
    ⨆ (pW : ℕ) (pLeft : ℕ) (pRight : ℕ) (pDep : ℕ),
      ⌜args = [pW, d.Wl.length, pLeft, pRight, pDep, d.cap, d.nid d.T.root] ∧ r = 0⌝ *
      Assn.list pW (d.Wl.map d.nid) * Assn.list pLeft d.left * Assn.list pRight d.right *
      Assn.list pDep d.out

set_option maxHeartbeats 1000000 in
/-- `refDepthStage` meets `refDepthStageSpec` in time `O(|W| + 1)`. -/
theorem refDepthStage_meets {ws : ℕ} {prog : Program} {f setP : ℕ}
    (hp : prog.procs[f]? = some (refDepthStage setP))
    (hset : Meets ws prog setP ((refDepthSetSpec ws).withCost fun _ _ => 20)) :
    Meets ws prog f ((refDepthStageSpec ws).withCost fun d _ => 100 * d.Wl.length + 30) := by
  sep_enter d with hinj hlt hlL hrL hdL hcs hpref hbu hcap
  sep_words
  have hm_cap : d.m ≤ d.cap := by
    have := Fintype.card_le_of_injective (fun v : Fin d.m => (⟨d.nid v, hlt v⟩ : Fin d.cap))
      (fun a b hab => hinj (congrArg Fin.val hab))
    simpa using this
  have hroot_lt := hlt d.T.root
  have hpR : pDep + d.nid d.T.root < 2 ^ ws := by
    have := hwords_4 (List.ne_nil_of_length_pos (by wr_omega)); wr_omega
  sep_step -- mem[pDep + root] := 0
  sep_step -- i := kW
  have hdep1L : (d.dep0.set (d.nid d.T.root) 0).length = d.cap := by
    rw [List.length_set, hdL]
  have hroot1 : (d.dep0.set (d.nid d.T.root) 0).getD (d.nid d.T.root) 0 = 0 := by
    rw [List.getD_eq_getElem _ 0 (by rw [hdep1L]; exact hroot_lt)]
    simp
  have hinit : refDepthAfter d.cap d.left d.right (d.dep0.set (d.nid d.T.root) 0)
      (d.Wl.map d.nid) d.Wl.length = d.dep0.set (d.nid d.T.root) 0 := by
    unfold refDepthAfter
    rw [show d.Wl.length = (d.Wl.map d.nid).length by simp, List.drop_length, List.foldr_nil]
  rw [← hinit]
  sep_while (fun st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pW, d.Wl.length, pLeft, pRight, pDep, d.cap, d.nid d.T.root, st.1, st.2.1, st.2.2.1,
        st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.2],
      st.1 ≤ d.Wl.length,
      100 * st.1 + 12,
      [Assn.list pW (d.Wl.map d.nid), Assn.list pLeft d.left, Assn.list pRight d.right,
       Assn.list pDep (refDepthAfter d.cap d.left d.right (d.dep0.set (d.nid d.T.root) 0)
        (d.Wl.map d.nid) st.1)]⟩ : SInv))
    (fun st => st.1)
    from (d.Wl.length, 0, 0, 0, 0, 0, 0, 0, 0) with ⟨i, j0, x0, dx0, v0, l0, a0, r0, b0⟩
  · have hi_lt : i - 1 < d.Wl.length := by wr_omega
    have hi1 : i - 1 + 1 = i := by wr_omega
    wr_set w := d.Wl[i - 1]'hi_lt with hw
    wr_set cur := refDepthAfter d.cap d.left d.right (d.dep0.set (d.nid d.T.root) 0)
      (d.Wl.map d.nid) i with hcur
    have hcurL : cur.length = d.cap := by rw [hcur, refDepthAfter_length, hdep1L]
    have hwc := hlt w
    have hdx : cur.getD (d.nid w) 0 = d.T.depth w := by
      refine refDepthAfter_depth hinj hlt hdep1L hcs hroot1 hpref hbu i hinv w ?_
      rcases refPrefix_root_or_later hpref hbu hi_lt with h | ⟨j, hj, hle, hpj⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, by wr_omega, hpj⟩
    have hdep_lt : d.T.depth w < d.cap := by
      have h1 := depth_lt_card d.T w
      simp only [Fintype.card_fin] at h1
      wr_omega
    have hcur_get : cur[d.nid w]'(by wr_omega) = d.T.depth w := by
      rw [← List.getD_eq_getElem _ 0]; exact hdx
    have hpW : pW + (i - 1) < 2 ^ ws := by
      have := hwords (List.ne_nil_of_length_pos (show 0 < (d.Wl.map d.nid).length by
        simp; wr_omega)); simp at this; wr_omega
    have hpL : pLeft + d.nid w < 2 ^ ws := by
      have := hwords_2 (List.ne_nil_of_length_pos (show 0 < d.left.length by wr_omega)); wr_omega
    have hpRt : pRight + d.nid w < 2 ^ ws := by
      have := hwords_3 (List.ne_nil_of_length_pos (show 0 < d.right.length by wr_omega)); wr_omega
    have hpD : pDep + d.nid w < 2 ^ ws := by
      have := hwords_4 (List.ne_nil_of_length_pos (show 0 < d.dep0.length by wr_omega)); wr_omega
    have hv_ws : d.T.depth w + 1 < 2 ^ ws := by wr_omega
    have hx_get : (d.Wl.map d.nid)[i - 1]'(by simpa using hi_lt) = d.nid w := by
      simp [w]
    have hv' : cur[d.nid w]'(by wr_omega) + 1 < 2 ^ ws := by rw [hcur_get]; exact hv_ws
    have h1ws : 1 < 2 ^ ws := by wr_omega
    sep_step -- j := i - 1
    sep_step -- x := mem[pW + j]
    rw [hx_get] at hx
    subst hx
    sep_step -- dx := mem[pDep + x]
    sep_step -- v := dx + 1
    sep_step -- l := mem[pLeft + x]
    sep_step from (⟨cur, d.cap, d.left[d.nid w]'(by wr_omega), cur[d.nid w]'(by wr_omega) + 1⟩ :
      List ℕ × ℕ × ℕ × ℕ)
    have hlen2 : (if d.left[d.nid w]'(by wr_omega) < d.cap then
        cur.set (d.left[d.nid w]'(by wr_omega)) (cur[d.nid w]'(by wr_omega) + 1) else cur).length =
        d.cap := by
      split_ifs <;> simp [hcurL]
    sep_step -- r := mem[pRight + x]
    sep_step from (⟨if d.left[d.nid w]'(by wr_omega) < d.cap then
        cur.set (d.left[d.nid w]'(by wr_omega)) (cur[d.nid w]'(by wr_omega) + 1) else cur,
      d.cap, d.right[d.nid w]'(by wr_omega), cur[d.nid w]'(by wr_omega) + 1⟩ : List ℕ × ℕ × ℕ × ℕ)
    have hmodel : (if d.right[d.nid w]'(by wr_omega) < d.cap then
        (if d.left[d.nid w]'(by wr_omega) < d.cap then
          cur.set (d.left[d.nid w]'(by wr_omega)) (cur[d.nid w]'(by wr_omega) + 1) else cur).set
          (d.right[d.nid w]'(by wr_omega)) (cur[d.nid w]'(by wr_omega) + 1)
        else (if d.left[d.nid w]'(by wr_omega) < d.cap then
          cur.set (d.left[d.nid w]'(by wr_omega)) (cur[d.nid w]'(by wr_omega) + 1) else cur)) =
        refDepthAfter d.cap d.left d.right (d.dep0.set (d.nid d.T.root) 0)
          (d.Wl.map d.nid) (i - 1) := by
      rw [refDepthAfter_succ _ _ _ _ _ (by simpa using hi_lt), hi1, ← hcur, hx_get]
      unfold refDepthStep
      dsimp only
      rw [List.getD_eq_getElem _ d.cap (by wr_omega), List.getD_eq_getElem _ d.cap (by wr_omega),
        List.getD_eq_getElem _ 0 (by wr_omega)]
    rw [hmodel]
    sep_step -- i := j
  · have hi0 : i = 0 := by wr_omega
    subst hi0
    rw [show refDepthAfter d.cap d.left d.right (d.dep0.set (d.nid d.T.root) 0)
      (d.Wl.map d.nid) 0 = d.out from rfl]
    sep_step -- return 0

end RefDepthStage

end MinorDecomp.Dyn
