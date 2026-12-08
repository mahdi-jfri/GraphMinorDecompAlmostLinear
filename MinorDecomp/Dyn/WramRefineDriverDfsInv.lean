module

public import MinorDecomp.Dyn.WramRefineDFS4
public import MinorDecomp.Dyn.BlockageSearch

import Mathlib.Tactic.Linarith
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of the blockage search of `refRefine`

Step 2 of `refRefine` runs the search `refLazyProfileDFS` from the appendices of the
prefix `W`. Each step pops a node `y`, computes its profile, and records `y` as explored. If `y`
is a blockage candidate, the search also records `y` as a blockage. Otherwise it pushes the
children of `y`. The procedure takes an invariant from its caller, and this file gives it.

The search pops exactly the nodes of `refDfsReach`: the nodes outside `W` none of whose strict
ancestors is a blockage candidate. These are the nodes of the exploration outside `W` and the
blockages (`refDfsReach_eq`). The invariant `RefDfsInv` names three lists of nodes: the stack
`SV`, the explored nodes `EV` and the blockages `BV` found so far. Its main parts are these.

* Every node on the stack or explored is reached, and no node appears twice.
* The parent of each such node is in `W` or explored. So a child of the popped node is on
  neither list, and the profile of the parent of the popped node is known.
* Every reached node is explored or lies below a node of the stack.
* The number of explored nodes plus the steps left is the number of reached nodes.

`refDfsInv_init` gives the invariant at the start, `refDfsInv_step` keeps it through a step, and
`refDfsInv_final` reads off the explored nodes and the blockages at the end.
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std RootedTD
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The reached nodes -/

section RefDfsReach

/-- The nodes that the search pops: the nodes outside the prefix none of whose strict ancestors
is a blockage candidate. -/
noncomputable def refDfsReach (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V)
    (Tpref : Finset V) : Finset V :=
  Finset.univ.filter fun y => y ∉ Tpref ∧
    ∀ a, a ≠ y → AT.tree.Ancestor a y → ¬ IsBlockageCandidate G VG AT.toRootedTD Tpref X a

lemma mem_refDfsReach {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {y : V} :
    y ∈ refDfsReach G VG X AT Tpref ↔ y ∉ Tpref ∧
      ∀ a, a ≠ y → AT.tree.Ancestor a y → ¬ IsBlockageCandidate G VG AT.toRootedTD Tpref X a := by
  simp [refDfsReach]

omit [DecidableEq V] in
/-- A node with a candidate ancestor has a blockage ancestor: the candidate ancestor of least
depth is a blockage. -/
lemma exists_blockage_ancestor {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {y a : V} (hay : AT.tree.Ancestor a y)
    (ha : IsBlockageCandidate G VG AT.toRootedTD Tpref X a) :
    ∃ b, AT.tree.Ancestor b y ∧ IsBlockage G VG AT.toRootedTD Tpref X b := by
  wr_set S := Finset.univ.filter fun b =>
    AT.tree.Ancestor b y ∧ IsBlockageCandidate G VG AT.toRootedTD Tpref X b
  have hS : S.Nonempty := ⟨a, by simp [S, hay, ha]⟩
  obtain ⟨b, hbS, hmin⟩ := S.exists_min_image AT.tree.depth hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbS hmin
  refine ⟨b, hbS.1, hbS.2, fun c hcb hcanc hc => ?_⟩
  have hle := hmin c ⟨AT.tree.ancestor_trans hcanc hbS.1, hc⟩
  exact hcb (AT.tree.eq_of_ancestor_of_depth_eq hcanc
    (le_antisymm (AT.tree.depth_le_of_ancestor hcanc) hle))

/-- The reached nodes are the nodes of the exploration outside the prefix and the blockages. -/
lemma refDfsReach_eq {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} :
    refDfsReach G VG X AT Tpref =
      (exploration G VG AT.toRootedTD Tpref X \ Tpref) ∪ blockages G VG AT.toRootedTD Tpref X := by
  ext y
  rw [mem_refDfsReach, Finset.mem_union, Finset.mem_sdiff, mem_exploration_iff,
    mem_blockages_iff]
  constructor
  · rintro ⟨hyT, hno⟩
    by_cases hc : IsBlockageCandidate G VG AT.toRootedTD Tpref X y
    · exact Or.inr ⟨hc, hno⟩
    · refine Or.inl ⟨fun a hay hab => ?_, hyT⟩
      by_cases hay' : a = y
      · exact hc (hay' ▸ hab.1)
      · exact hno a hay' hay hab.1
  · rintro (⟨hexp, hyT⟩ | hblk)
    · refine ⟨hyT, fun a _ hay ha => ?_⟩
      obtain ⟨b, hby, hb⟩ := exists_blockage_ancestor (AT.tree.ancestor_trans hay
        (AT.tree.ancestor_refl y)) ha
      exact hexp b hby hb
    · exact ⟨hblk.1.1, hblk.2⟩

end RefDfsReach

/-! ## The invariant -/

section RefDfsInv

/-- The invariant of the search at a state `st` with `rem` steps left, for the stack `SV`, the
explored nodes `EV` and the blockages `BV` found so far (each listed in order). -/
structure RefDfsInvAt (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V)
    (Tpref : Finset V) (nid : V → ℕ) (ro : RefDfsROData) (st : RefLazyDfsState) (rem : ℕ)
    (SV EV BV : List V) : Prop where
  top_eq : st.dfs.top = SV.length
  nExp_eq : st.dfs.nExp = EV.length
  nBlk_eq : st.dfs.nBlk = BV.length
  stack_eq : st.dfs.stack.take SV.length = SV.map nid
  exp_eq : st.dfs.explored.take EV.length = EV.map nid
  blk_eq : st.dfs.blocks.take BV.length = BV.map nid
  stack_len : st.dfs.stack.length = ro.cap
  exp_len : st.dfs.explored.length = ro.cap
  blk_len : st.dfs.blocks.length = ro.cap
  prof_len : st.profFlat.length = ro.cap * (ro.B * ro.B)
  nodup : (SV ++ EV).Nodup
  blk_nodup : BV.Nodup
  blk_le : BV.length ≤ EV.length
  blk_mem : ∀ y, y ∈ BV ↔ y ∈ EV ∧ IsBlockageCandidate G VG AT.toRootedTD Tpref X y
  reach : ∀ y ∈ SV ++ EV, y ∈ refDfsReach G VG X AT Tpref
  parent : ∀ y ∈ SV ++ EV, ∃ x, AT.tree.parent y = some x ∧ (x ∈ Tpref ∨ x ∈ EV)
  prof : ∀ x, x ∈ Tpref ∨ x ∈ EV → ProfRowValid G VG X AT ro.B st.profFlat nid x
  complete : ∀ y ∈ refDfsReach G VG X AT Tpref, y ∈ EV ∨ ∃ s ∈ SV, AT.tree.Ancestor s y
  count : EV.length + rem = (refDfsReach G VG X AT Tpref).card

/-- The invariant of the search: some stack, explored list and blockage list fit the state. -/
def RefDfsInv (G : SimpleGraph ℕ) (VG X : Finset ℕ) (AT : AnnotatedTD V) (Tpref : Finset V)
    (nid : V → ℕ) (ro : RefDfsROData) (st : RefLazyDfsState) (rem : ℕ) : Prop :=
  ∃ SV EV BV : List V, RefDfsInvAt G VG X AT Tpref nid ro st rem SV EV BV

end RefDfsInv

/-! ## Facts on lists -/

section RefDfsLists

/-- Setting entry `i` and keeping `i + 1` entries. -/
lemma refTake_succ_set {l : List ℕ} {i : ℕ} (a : ℕ) (hi : i < l.length) :
    (l.set i a).take (i + 1) = l.take i ++ [a] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i)]
  simp [hi]

/-- The entry after a known prefix. -/
lemma refGetD_of_take {l L : List ℕ} {n a : ℕ} (h : l.take (n + 1) = L ++ [a])
    (hL : L.length = n) : l.getD n 0 = a := by
  have h1 : (l.take (n + 1))[n]? = (L ++ [a])[n]? := by rw [h]
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self n), List.getElem?_append_right (by wr_omega), hL,
    Nat.sub_self] at h1
  rw [List.getD_eq_getElem?_getD, h1]
  rfl

/-- The prefix one shorter than a known prefix. -/
lemma refTake_of_take_succ {l L : List ℕ} {n a : ℕ} (h : l.take (n + 1) = L ++ [a])
    (hL : L.length = n) : l.take n = L := by
  subst hL
  have h1 := congrArg (List.take L.length) h
  rwa [List.take_take, Nat.min_eq_left (Nat.le_succ _),
    List.take_append_of_le_length (Nat.le_refl _), List.take_length] at h1

end RefDfsLists

/-! ## One step -/

section RefDfsStep

/-- A row of the profile matrix decides `ProfRowValid` alone. -/
lemma profRowValid_of_row_eq {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {B : ℕ} {nid : V → ℕ} {a b : List ℕ} {z : V}
    (h : flatRow a (B * B) (nid z) = flatRow b (B * B) (nid z))
    (hv : ProfRowValid G VG X AT B b nid z) : ProfRowValid G VG X AT B a nid z := by
  unfold ProfRowValid at hv ⊢
  rw [h]
  exact hv

/-- The update of the profile matrix in one step: it keeps the length, makes the row of `y`
valid, and keeps the other rows. -/
lemma refSetNodeProf_facts {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    (hAT : AT.IsAnnotatedTD G VG) {B cap : ℕ} {nid : V → ℕ} (hinj : Function.Injective nid)
    (hlt : ∀ v, nid v < cap) (hbagB : ∀ v, (AT.bag v).card ≤ B) {profFlat : List ℕ}
    (hlen : profFlat.length = cap * (B * B)) {x y : V} (hpy : AT.tree.parent y = some x) :
    let prof' := setNodeProfModel X AT hAT B nid profFlat x y
    prof'.length = cap * (B * B) ∧ ProfRowValid G VG X AT B prof' nid y ∧
      ∀ z, z ≠ y → ProfRowValid G VG X AT B profFlat nid z →
        ProfRowValid G VG X AT B prof' nid z := by
  intro prof'
  have hy_cap := hlt y
  have hkY_le := hbagB y
  have hkY2_le : (AT.bag y).card * (AT.bag y).card ≤ B * B := Nat.mul_le_mul hkY_le hkY_le
  have hrl : (encodeBoolMat ((AT.bag y).sort (· ≤ ·)).length
      (fwRel (localProfileGraph X AT hAT x y) ((AT.bag y).sort (· ≤ ·))
        (X ∩ AT.bag y) ((AT.bag y).sort (· ≤ ·)).length) ++
      (flatRow profFlat (B * B) (nid y)).drop ((AT.bag y).card * (AT.bag y).card)).length =
      B * B := by
    rw [List.length_append, encodeBoolMat_length, Finset.length_sort, List.length_drop,
      flatRow_length hlen hy_cap]
    wr_omega
  refine ⟨flatSetRow_length hlen hrl hy_cap, ?_, fun z hz hv => ?_⟩
  · refine profRowValid_of_fwRel hAT hpy ?_
    dsimp only [prof', setNodeProfModel]
    rw [flatRow_flatSetRow_self hlen hrl hy_cap,
      List.take_append_of_le_length (by rw [encodeBoolMat_length, Finset.length_sort])]
    rw [show (AT.bag y).card * (AT.bag y).card =
      (encodeBoolMat ((AT.bag y).sort (· ≤ ·)).length
        (fwRel (localProfileGraph X AT hAT x y) ((AT.bag y).sort (· ≤ ·))
          (X ∩ AT.bag y) ((AT.bag y).sort (· ≤ ·)).length)).length from
      by rw [encodeBoolMat_length, Finset.length_sort], List.take_length]
  · exact profRowValid_of_row_eq
      (flatRow_flatSetRow_ne hlen hrl hy_cap (hlt z) (fun e => hz (hinj e))) hv

/-- The step of the search when the popped node is a blockage: it is popped and recorded as
explored and as a blockage. -/
lemma refCqStep_blk {cap B u : ℕ} {left right bl bag inX prof : List ℕ} {s : CqDfsState}
    (hu : s.stack.getD (s.top - 1) 0 = u)
    (hb : isBlockageMat ((flatRow bag B u).take (bl.getD u 0)) inX
      ((flatRow prof (B * B) u).take (bl.getD u 0 * bl.getD u 0)) = true) :
    cqDfsStepModel cap B left right bl bag inX prof s =
      { stack := s.stack, top := s.top - 1, explored := s.explored.set s.nExp u,
        nExp := s.nExp + 1, blocks := s.blocks.set s.nBlk u, nBlk := s.nBlk + 1 } := by
  simp only [cqDfsStepModel, hu, hb, ↓reduceIte]

/-- The step of the search when the popped node is not a blockage: it is popped and recorded as
explored, and its children are pushed. -/
lemma refCqStep_push {cap B u : ℕ} {left right bl bag inX prof : List ℕ} {s : CqDfsState}
    (hu : s.stack.getD (s.top - 1) 0 = u)
    (hb : isBlockageMat ((flatRow bag B u).take (bl.getD u 0)) inX
      ((flatRow prof (B * B) u).take (bl.getD u 0 * bl.getD u 0)) = false) :
    cqDfsStepModel cap B left right bl bag inX prof s =
      { stack := (cqPushChildrenModel cap left right s.stack (s.top - 1) u).1,
        top := (cqPushChildrenModel cap left right s.stack (s.top - 1) u).2,
        explored := s.explored.set s.nExp u, nExp := s.nExp + 1, blocks := s.blocks,
        nBlk := s.nBlk } := by
  simp only [cqDfsStepModel, hu, hb, Bool.false_eq_true, ↓reduceIte]

/-- Pushing the children of `y` puts a list `CL` of exactly the children of `y` on the stack. -/
lemma refPushChildren_spec {T : RootedTree V} {cap t : ℕ} {left right stack : List ℕ}
    {nid : V → ℕ} {y : V} (hinj : Function.Injective nid) (hlt : ∀ v, nid v < cap)
    (hch : (left.getD (nid y) cap < cap → ∃ c ∈ T.children y, left.getD (nid y) cap = nid c) ∧
      (right.getD (nid y) cap < cap → ∃ c ∈ T.children y, right.getD (nid y) cap = nid c) ∧
      (∀ c ∈ T.children y, left.getD (nid y) cap = nid c ∨ right.getD (nid y) cap = nid c) ∧
      (left.getD (nid y) cap < cap → right.getD (nid y) cap < cap →
        left.getD (nid y) cap ≠ right.getD (nid y) cap))
    (hlen : stack.length = cap) (ht : t + 1 < cap) :
    ∃ CL : List V, CL.Nodup ∧ (∀ c, c ∈ CL ↔ c ∈ T.children y) ∧
      (cqPushChildrenModel cap left right stack t (nid y)).2 = t + CL.length ∧
      (cqPushChildrenModel cap left right stack t (nid y)).1.take (t + CL.length) =
        stack.take t ++ CL.map nid ∧
      (cqPushChildrenModel cap left right stack t (nid y)).1.length = cap := by
  obtain ⟨hl, hr, hall, hne⟩ := hch
  have hset1 : ∀ v, (stack.set t v).length = cap := fun v => by rw [List.length_set, hlen]
  dsimp only [cqPushChildrenModel]
  by_cases hlc : left.getD (nid y) cap < cap <;> by_cases hrc : right.getD (nid y) cap < cap
  · obtain ⟨cl, hcl, hcleq⟩ := hl hlc
    obtain ⟨cr, hcr, hcreq⟩ := hr hrc
    have hlr : cl ≠ cr := fun e => hne hlc hrc (by rw [hcleq, hcreq, e])
    simp only [hlc, hrc, ↓reduceIte]
    refine ⟨[cl, cr], by simp [hlr], fun c => ⟨?_, fun hc => ?_⟩, by simp, ?_, ?_⟩
    · intro hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hcl
      · exact hcr
    · rcases hall c hc with h | h
      · exact List.mem_cons.mpr (Or.inl (hinj (hcleq.symm.trans h)).symm)
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (hinj (hcreq.symm.trans h)).symm)
    · rw [show t + [cl, cr].length = (t + 1) + 1 by simp,
        refTake_succ_set _ (by rw [hset1]; wr_omega), refTake_succ_set _ (by wr_omega)]
      rw [hcleq, hcreq]
      simp
    · rw [List.length_set, hset1]
  · obtain ⟨cl, hcl, hcleq⟩ := hl hlc
    simp only [hlc, hrc, ↓reduceIte]
    refine ⟨[cl], by simp, fun c => ⟨?_, fun hc => ?_⟩, by simp, ?_, hset1 _⟩
    · intro hc
      rw [List.mem_singleton.mp hc]
      exact hcl
    · rcases hall c hc with h | h
      · exact List.mem_singleton.mpr (hinj (hcleq.symm.trans h)).symm
      · exact absurd (h ▸ hlt c) hrc
    · rw [show t + [cl].length = t + 1 by simp, refTake_succ_set _ (by wr_omega)]
      rw [hcleq]
      simp
  · obtain ⟨cr, hcr, hcreq⟩ := hr hrc
    simp only [hlc, hrc, ↓reduceIte]
    refine ⟨[cr], by simp, fun c => ⟨?_, fun hc => ?_⟩, by simp, ?_, hset1 _⟩
    · intro hc
      rw [List.mem_singleton.mp hc]
      exact hcr
    · rcases hall c hc with h | h
      · exact absurd (h ▸ hlt c) hlc
      · exact List.mem_singleton.mpr (hinj (hcreq.symm.trans h)).symm
    · rw [show t + [cr].length = t + 1 by simp, refTake_succ_set _ (by wr_omega)]
      rw [hcreq]
      simp
  · simp only [hlc, hrc, ↓reduceIte]
    refine ⟨[], by simp, fun c => ⟨fun hc => by simp at hc, fun hc => ?_⟩, by simp, by simp,
      hlen⟩
    rcases hall c hc with h | h
    · exact absurd (h ▸ hlt c) hlc
    · exact absurd (h ▸ hlt c) hrc

end RefDfsStep

/-! ## The start, one step, and the end -/

section RefDfsMain

/-- **The invariant at the start.** The stack holds the appendices `A` of the prefix, nothing is
explored, and the rows of the prefix nodes are valid. -/
theorem refDfsInv_init {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} (hpref : AT.tree.IsPrefix Tpref) (hne : Tpref.Nonempty)
    {nid : V → ℕ} {ro : RefDfsROData} {A : List V} (hA : A.Nodup)
    (hAmem : ∀ a, a ∈ A ↔ a ∈ AT.tree.appendices Tpref)
    {stack explored blocks profFlat : List ℕ} (hstack : stack.take A.length = A.map nid)
    (hslen : stack.length = ro.cap) (helen : explored.length = ro.cap)
    (hblen : blocks.length = ro.cap) (hplen : profFlat.length = ro.cap * (ro.B * ro.B))
    (hprof : ∀ x ∈ Tpref, ProfRowValid G VG X AT ro.B profFlat nid x) :
    RefDfsInv G VG X AT Tpref nid ro ⟨⟨stack, A.length, explored, 0, blocks, 0⟩, profFlat⟩
      (refDfsReach G VG X AT Tpref).card := by
  refine ⟨A, [], [], ⟨rfl, rfl, rfl, hstack, by simp, by simp, hslen, helen, hblen, hplen,
    by simpa using hA, List.nodup_nil, le_rfl, fun y => by simp, fun y hy => ?_, fun y hy => ?_,
    fun x hx => ?_, fun y hy => ?_, by simp⟩⟩
  · rw [List.append_nil] at hy
    obtain ⟨hyT, p, hpT, hyp⟩ := (AT.tree.mem_appendices_iff).mp ((hAmem y).mp hy)
    refine mem_refDfsReach.mpr ⟨hyT, fun a hay hanc hca => hca.1 ?_⟩
    exact AT.tree.ancestor_mem_of_isPrefix hpref hpT (AT.tree.ancestor_parent_of_ne hanc hay hyp)
  · rw [List.append_nil] at hy
    obtain ⟨_, p, hpT, hyp⟩ := (AT.tree.mem_appendices_iff).mp ((hAmem y).mp hy)
    exact ⟨p, hyp, Or.inl hpT⟩
  · rcases hx with hx | hx
    · exact hprof x hx
    · simp at hx
  · obtain ⟨a, ha, hay⟩ := exists_appendix_ancestor hpref hne (mem_refDfsReach.mp hy).1
    exact Or.inr ⟨a, (hAmem a).mpr ha, hay⟩

/-- **One step keeps the invariant.** When the stack is not empty, steps are left, the top node
`y` and its parent `x` meet the pre of a step, and the invariant holds after the step. The
popped node is a blockage exactly when it is a blockage candidate (`isBlockageMat_iff`), since
its profile row is valid after the step (`refSetNodeProf_facts`). -/
theorem refDfsInv_step {ws : ℕ} {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {hAT : AT.IsAnnotatedTD G VG} {Tpref : Finset V} {hpref : AT.tree.IsPrefix Tpref}
    (hne : Tpref.Nonempty) {repMap : V → ClosureState} {nid : V → ℕ}
    {qsOf : V → List (ℕ × FinGraph)} {ro : RefDfsROData} (addrs : RefDfsAddrs)
    (hRO : RefDfsROValid ws G VG X AT hAT Tpref repMap nid qsOf ro)
    {st : RefLazyDfsState} {rem : ℕ} (htop : 0 < st.dfs.top)
    (hinv : RefDfsInv G VG X AT Tpref nid ro st rem) :
    0 < rem ∧ ∃ x y : V,
      RefLazyDfsStepPre ws ⟨G, VG, X, AT, hAT, Tpref, hpref, repMap, nid, qsOf, ro, addrs, st,
        x, y⟩ ∧
      RefDfsInv G VG X AT Tpref nid ro (refLazyDfsStepModel X AT hAT nid ro x y st) (rem - 1) := by
  have hRO' := hRO
  obtain ⟨-, -, -, -, -, -, -, hinX_len, hinX, -, hinj, hnid_lt, hbagB, hbag_n, hbl, hbagrow, -,
    -, hchild, -, -⟩ := hRO'
  obtain ⟨SV, EV, BV, h⟩ := hinv
  have hSV : SV ≠ [] := by
    intro hnil
    have := h.top_eq
    rw [hnil, List.length_nil] at this
    wr_omega
  obtain ⟨S0, y, rfl⟩ : ∃ S0 y, SV = S0 ++ [y] :=
    ⟨SV.dropLast, SV.getLast hSV, (List.dropLast_append_getLast hSV).symm⟩
  have hyR : y ∈ refDfsReach G VG X AT Tpref := h.reach y (by simp)
  obtain ⟨hyT, hyAnc⟩ := mem_refDfsReach.mp hyR
  obtain ⟨x, hpy, hxTE⟩ := h.parent y (by simp)
  -- The sizes: the nodes on the lists and the prefix are distinct nodes.
  have hcardV : Fintype.card V ≤ ro.cap := by
    have := Fintype.card_le_of_injective (fun v => (⟨nid v, hnid_lt v⟩ : Fin ro.cap))
      (fun a b hab => hinj (by simpa using congrArg Fin.val hab))
    simpa using this
  have hlist : (S0 ++ [y] ++ EV).length + Tpref.card ≤ Fintype.card V := by
    have hdisj : Disjoint (S0 ++ [y] ++ EV).toFinset Tpref := by
      rw [Finset.disjoint_left]
      intro z hz hzT
      exact (mem_refDfsReach.mp (h.reach z (List.mem_toFinset.mp hz))).1 hzT
    rw [← List.toFinset_card_of_nodup h.nodup, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hTpos : 0 < Tpref.card := Finset.card_pos.mpr hne
  have hlenL : (S0 ++ [y] ++ EV).length = S0.length + 1 + EV.length := by
    rw [List.length_append, List.length_append, List.length_singleton]
  have htop_eq : st.dfs.top = S0.length + 1 := by rw [h.top_eq]; simp
  have hEV_nd : (y :: EV).Nodup := by
    have h1 := h.nodup
    rw [List.append_assoc] at h1
    exact h1.sublist (List.sublist_append_right S0 _)
  have hyEV : y ∉ EV := (List.nodup_cons.mp hEV_nd).1
  have hrem : 0 < rem := by
    have hsub : (y :: EV).toFinset ⊆ refDfsReach G VG X AT Tpref := by
      intro z hz
      rw [List.mem_toFinset, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hyR
      · exact h.reach z (by simp [hz])
    have h1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hEV_nd, List.length_cons] at h1
    have := h.count
    wr_omega
  have hstk : st.dfs.stack.take (S0.length + 1) = S0.map nid ++ [nid y] := by
    have := h.stack_eq
    rwa [List.length_append, List.length_singleton, List.map_append, List.map_singleton] at this
  have hu : st.dfs.stack.getD (st.dfs.top - 1) 0 = nid y := by
    rw [htop_eq, Nat.add_sub_cancel]
    exact refGetD_of_take hstk (List.length_map _)
  have hstk0 : st.dfs.stack.take S0.length = S0.map nid :=
    refTake_of_take_succ hstk (List.length_map _)
  have hnExp := h.nExp_eq
  have hnBlk := h.nBlk_eq
  have hblk_le := h.blk_le
  have hpre : RefLazyDfsStepPre ws
      ⟨G, VG, X, AT, hAT, Tpref, hpref, repMap, nid, qsOf, ro, addrs, st, x, y⟩ := by
    unfold RefLazyDfsStepPre
    dsimp only
    exact ⟨hRO, h.prof_len, by wr_omega, by wr_omega, h.stack_len, h.exp_len, h.blk_len, by wr_omega,
      by wr_omega, hu, hpy, hyT, h.prof x hxTE⟩
  refine ⟨hrem, x, y, hpre, ?_⟩
  obtain ⟨hplen', hvy, hvo⟩ := refSetNodeProf_facts (G := G) (VG := VG) (X := X) hAT hinj
    hnid_lt hbagB h.prof_len hpy
  have hvy' := hvy
  dsimp only [ProfRowValid] at hvy'
  have hbs : (flatRow ro.bagFlat ro.B (nid y)).take (AT.bag y).card = (AT.bag y).sort (· ≤ ·) := by
    rw [hbagrow y, encodeBagRow, List.take_append_of_le_length (by rw [Finset.length_sort]),
      List.take_of_length_le (by rw [Finset.length_sort])]
  have hblk_iff : isBlockageMat ((AT.bag y).sort (· ≤ ·)) ro.inX
      ((flatRow (setNodeProfModel X AT hAT ro.B nid st.profFlat x y) (ro.B * ro.B) (nid y)).take
        ((AT.bag y).card * (AT.bag y).card)) = true ↔
      IsBlockageCandidate G VG AT.toRootedTD Tpref X y := by
    rw [isBlockageMat_iff hyT hinX_len hinX (hbag_n y)
      (fun i j hi hj hij => hvy'.2.2 i hi j hj hij),
      ← isBlockageCandidate_iff_isProfileBlockage hAT]
  have hmodel : refLazyDfsStepModel X AT hAT nid ro x y st =
      ⟨cqDfsStepModel ro.cap ro.B ro.leftList ro.rightList ro.blList ro.bagFlat ro.inX
        (setNodeProfModel X AT hAT ro.B nid st.profFlat x y) st.dfs,
        setNodeProfModel X AT hAT ro.B nid st.profFlat x y⟩ := rfl
  rw [hmodel]
  have hexp' : (st.dfs.explored.set st.dfs.nExp (nid y)).take (EV ++ [y]).length =
      (EV ++ [y]).map nid := by
    rw [hnExp, List.length_append, List.length_singleton,
      refTake_succ_set _ (by rw [h.exp_len]; wr_omega), h.exp_eq, List.map_append, List.map_singleton]
  have hprof' : ∀ z, z ∈ Tpref ∨ z ∈ EV ++ [y] →
      ProfRowValid G VG X AT ro.B (setNodeProfModel X AT hAT ro.B nid st.profFlat x y) nid z := by
    intro z hz
    by_cases hzy : z = y
    · exact hzy ▸ hvy
    · refine hvo z hzy (h.prof z ?_)
      rcases hz with hz | hz
      · exact Or.inl hz
      · rw [List.mem_append, List.mem_singleton] at hz
        exact Or.inr (hz.resolve_right hzy)
  by_cases hc : IsBlockageCandidate G VG AT.toRootedTD Tpref X y
  · -- The popped node is a blockage: it is recorded and nothing is pushed.
    have hb : isBlockageMat ((flatRow ro.bagFlat ro.B (nid y)).take (ro.blList.getD (nid y) 0))
        ro.inX ((flatRow (setNodeProfModel X AT hAT ro.B nid st.profFlat x y) (ro.B * ro.B)
          (nid y)).take (ro.blList.getD (nid y) 0 * ro.blList.getD (nid y) 0)) = true := by
      rw [hbl y, hbs]
      exact hblk_iff.mpr hc
    rw [refCqStep_blk hu hb]
    have hyBV : y ∉ BV := fun hy => hyEV ((h.blk_mem y).mp hy).1
    refine ⟨S0, EV ++ [y], BV ++ [y], ⟨?_, ?_, ?_, hstk0, hexp', ?_, h.stack_len, ?_, ?_, hplen',
      ?_, ?_, ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_, hprof', fun z hz => ?_, ?_⟩⟩
    · dsimp only
      wr_omega
    · simp [hnExp]
    · simp [hnBlk]
    · dsimp only
      rw [hnBlk, List.length_append, List.length_singleton,
        refTake_succ_set _ (by rw [h.blk_len]; wr_omega), h.blk_eq, List.map_append,
        List.map_singleton]
    · simp [h.exp_len]
    · simp [h.blk_len]
    · have hp : (S0 ++ (EV ++ [y])).Perm (S0 ++ [y] ++ EV) := by
        rw [List.append_assoc]
        exact List.Perm.append_left S0 List.perm_append_comm
      exact hp.nodup_iff.mpr h.nodup
    · exact (List.perm_append_singleton y BV).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hyBV, h.blk_nodup⟩)
    · simp only [List.length_append, List.length_singleton]
      wr_omega
    · rw [List.mem_append, List.mem_singleton, List.mem_append, List.mem_singleton, h.blk_mem z]
      constructor
      · rintro (⟨hz, hzc⟩ | rfl)
        · exact ⟨Or.inl hz, hzc⟩
        · exact ⟨Or.inr rfl, hc⟩
      · rintro ⟨hz | rfl, hzc⟩
        · exact Or.inl ⟨hz, hzc⟩
        · exact Or.inr rfl
    · refine h.reach z ?_
      simp only [List.mem_append, List.mem_singleton] at hz ⊢
      tauto
    · obtain ⟨x', hpx', hx'⟩ := h.parent z (by
        simp only [List.mem_append, List.mem_singleton] at hz ⊢
        tauto)
      refine ⟨x', hpx', ?_⟩
      rcases hx' with hx' | hx'
      · exact Or.inl hx'
      · exact Or.inr (List.mem_append_left _ hx')
    · rcases h.complete z hz with hzE | ⟨s, hs, hsz⟩
      · exact Or.inl (List.mem_append_left _ hzE)
      · rw [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact Or.inr ⟨s, hs, hsz⟩
        · by_cases hzs : z = s
          · exact Or.inl (by simp [hzs])
          · exact absurd hc ((mem_refDfsReach.mp hz).2 s (Ne.symm hzs) hsz)
    · simp only [List.length_append, List.length_singleton]
      have := h.count
      wr_omega
  · -- The popped node is not a blockage: its children are pushed.
    have hb : isBlockageMat ((flatRow ro.bagFlat ro.B (nid y)).take (ro.blList.getD (nid y) 0))
        ro.inX ((flatRow (setNodeProfModel X AT hAT ro.B nid st.profFlat x y) (ro.B * ro.B)
          (nid y)).take (ro.blList.getD (nid y) 0 * ro.blList.getD (nid y) 0)) = false := by
      rw [hbl y, hbs, Bool.eq_false_iff]
      exact fun ht => hc (hblk_iff.mp ht)
    rw [refCqStep_push hu hb]
    obtain ⟨CL, hCLnd, hCLmem, hpush2, hpush1, hpushlen⟩ :=
      refPushChildren_spec (T := AT.tree) (t := st.dfs.top - 1) hinj hnid_lt (hchild y)
        h.stack_len (by wr_omega)
    have hCLpar : ∀ c ∈ CL, AT.tree.parent c = some y := fun c hcCL =>
      (AT.tree.mem_children_iff).mp ((hCLmem c).mp hcCL)
    refine ⟨S0 ++ CL, EV ++ [y], BV, ⟨?_, ?_, hnBlk, ?_, hexp', h.blk_eq, hpushlen, ?_,
      h.blk_len, hplen', ?_, h.blk_nodup, ?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_, hprof',
      fun z hz => ?_, ?_⟩⟩
    · dsimp only
      rw [hpush2, List.length_append]
      wr_omega
    · simp [hnExp]
    · dsimp only
      rw [List.length_append, show S0.length = st.dfs.top - 1 by wr_omega, hpush1,
        show st.dfs.top - 1 = S0.length by wr_omega, hstk0, List.map_append]
    · simp [h.exp_len]
    · have hp : (S0 ++ CL ++ (EV ++ [y])).Perm (CL ++ (S0 ++ [y] ++ EV)) := by
        have := (List.perm_append_comm (l₁ := S0) (l₂ := CL)).append
          (List.perm_append_comm (l₁ := EV) (l₂ := [y]))
        simpa only [List.append_assoc] using this
      refine hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hCLnd, h.nodup, ?_⟩)
      intro a ha b hb hab
      subst hab
      obtain ⟨x', hpx', hx'⟩ := h.parent a hb
      rw [hCLpar a ha] at hpx'
      cases hpx'
      rcases hx' with hx' | hx'
      · exact hyT hx'
      · exact hyEV hx'
    · simp only [List.length_append, List.length_singleton]
      wr_omega
    · rw [h.blk_mem z, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hz, hzc⟩
        exact ⟨Or.inl hz, hzc⟩
      · rintro ⟨hz | rfl, hzc⟩
        · exact ⟨hz, hzc⟩
        · exact absurd hzc hc
    · simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hz | hz) | hz | rfl
      · exact h.reach z (by simp [hz])
      · -- A child of `y` is reached, since `y` is reached and is not a candidate.
        have hpz := hCLpar z hz
        refine mem_refDfsReach.mpr ⟨fun hzT => hyT (hpref z hzT y hpz), fun a haz hanc hca => ?_⟩
        have hay := AT.tree.ancestor_parent_of_ne hanc haz hpz
        by_cases hay' : a = y
        · exact hc (hay' ▸ hca)
        · exact hyAnc a hay' hay hca
      · exact h.reach z (by simp [hz])
      · exact hyR
    · simp only [List.mem_append, List.mem_singleton] at hz
      rcases hz with (hz | hz) | hz | rfl
      · obtain ⟨x', hpx', hx'⟩ := h.parent z (by simp [hz])
        exact ⟨x', hpx', hx'.imp_right (List.mem_append_left _)⟩
      · exact ⟨y, hCLpar z hz, Or.inr (List.mem_append_right _ (List.mem_singleton_self y))⟩
      · obtain ⟨x', hpx', hx'⟩ := h.parent z (by simp [hz])
        exact ⟨x', hpx', hx'.imp_right (List.mem_append_left _)⟩
      · exact ⟨x, hpy, hxTE.imp_right (List.mem_append_left _)⟩
    · rcases h.complete z hz with hzE | ⟨s, hs, hsz⟩
      · exact Or.inl (List.mem_append_left _ hzE)
      · rw [List.mem_append, List.mem_singleton] at hs
        rcases hs with hs | rfl
        · exact Or.inr ⟨s, List.mem_append_left _ hs, hsz⟩
        · by_cases hzs : z = s
          · exact Or.inl (by simp [hzs])
          · obtain ⟨c, hc', hcz⟩ := AT.tree.exists_child_anc_of_strict hsz (Ne.symm hzs)
            exact Or.inr ⟨c, List.mem_append_right _ ((hCLmem c).mpr hc'), hcz⟩
    · simp only [List.length_append, List.length_singleton]
      have := h.count
      wr_omega

/-- **The invariant at the end.** When the stack is empty, the explored nodes are exactly the
reached nodes, and the blockages found are exactly the blockages. -/
theorem refDfsInv_final {G : SimpleGraph ℕ} {VG X : Finset ℕ} {AT : AnnotatedTD V}
    {Tpref : Finset V} {nid : V → ℕ} {ro : RefDfsROData} {st : RefLazyDfsState} {rem : ℕ}
    (hinv : RefDfsInv G VG X AT Tpref nid ro st rem) (htop : st.dfs.top = 0) :
    ∃ EV BV : List V, EV.Nodup ∧ BV.Nodup ∧
      (∀ y, y ∈ EV ↔ y ∈ refDfsReach G VG X AT Tpref) ∧
      (∀ y, y ∈ BV ↔ y ∈ blockages G VG AT.toRootedTD Tpref X) ∧
      st.dfs.nExp = EV.length ∧ st.dfs.nBlk = BV.length ∧
      st.dfs.explored.take EV.length = EV.map nid ∧ st.dfs.blocks.take BV.length = BV.map nid ∧
      st.dfs.stack.length = ro.cap ∧ st.dfs.explored.length = ro.cap ∧
      st.dfs.blocks.length = ro.cap ∧ st.profFlat.length = ro.cap * (ro.B * ro.B) ∧
      ∀ x, x ∈ Tpref ∨ x ∈ EV → ProfRowValid G VG X AT ro.B st.profFlat nid x := by
  obtain ⟨SV, EV, BV, h⟩ := hinv
  have hSV : SV = [] := List.eq_nil_of_length_eq_zero (by rw [← h.top_eq, htop])
  subst hSV
  have hEVnd : EV.Nodup := by simpa using h.nodup
  have hEV : ∀ y, y ∈ EV ↔ y ∈ refDfsReach G VG X AT Tpref := fun y =>
    ⟨fun hy => h.reach y (by simp [hy]), fun hy => (h.complete y hy).resolve_right (by simp)⟩
  refine ⟨EV, BV, hEVnd, h.blk_nodup, hEV, fun y => ?_, h.nExp_eq, h.nBlk_eq, h.exp_eq, h.blk_eq,
    h.stack_len, h.exp_len, h.blk_len, h.prof_len, h.prof⟩
  rw [h.blk_mem y, hEV y, mem_refDfsReach, mem_blockages_iff]
  constructor
  · rintro ⟨⟨_, hno⟩, hc⟩
    exact ⟨hc, hno⟩
  · rintro ⟨hc, hno⟩
    exact ⟨⟨hc.1, hno⟩, hc⟩

end RefDfsMain

end MinorDecomp.Dyn
