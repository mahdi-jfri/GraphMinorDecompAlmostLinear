module

public import MinorDecomp.Lean.SmallAdhesionTree
import MinorDecomp.Wram.FastArithHook

/-!
# The invariants of the search from the root (Main Lemma 4.6)

The program `saBfs` lists the nodes of a stored superbranch decomposition from the root down, by
breadth-first search. It takes the nodes of a queue `q` one at a time, and puts the children of
each node at the end of the queue. The children of `x` are found from the half-edges of `x`: the
other end of every half-edge of `x` other than the parent edge of `x` (`Valid.child_of_half`).
The search needs no marks, because no node is reached twice in a tree.

This file states the invariants of the two loops of `saBfs` and proves their steps:

* `BfsInv S q hd tl`: the queue is `q.take tl`, and the nodes before place `hd` are done;
* `BfsInnerInv S q hd tl done rem`: the node `x` at place `hd` is being done, and `done` are the
  half-edges of `x` seen so far.

At the end of the search, `bfsInv_final` gives `IsTopOrder`.
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S : SBDState}

/-- The invariant of the outer loop of `saBfs`, before the node at place `hd` is taken. -/
structure BfsInv (S : SBDState) (q : List ℕ) (hd tl : ℕ) : Prop where
  len : q.length = S.capN
  hd_le : hd ≤ tl
  tl_pos : 1 ≤ tl
  tl_le : tl ≤ S.capN
  nodup : (q.take tl).Nodup
  root : q.getD 0 0 = S.root
  act : ∀ y ∈ q.take tl, y < S.capN ∧ S.nActive.getD y 0 = 1
  par : ∀ i, 0 < i → i < tl → ∃ j, j < hd ∧ j < i ∧ q.getD j 0 = S.parNode (q.getD i 0)
  closed : ∀ j < hd, ∀ y, S.IsChild (q.getD j 0) y → y ∈ q.take tl

/-- The invariant of the inner loop of `saBfs`, while the node at place `hd` is being done.
`done` are its half-edges seen so far, `rem` are the others, and `cur` is the first of `rem`. -/
structure BfsInnerInv (S : SBDState) (q : List ℕ) (hd tl cur : ℕ) (done rem : List ℕ) :
    Prop where
  len : q.length = S.capN
  hd_lt : hd < tl
  tl_le : tl ≤ S.capN
  nodup : (q.take tl).Nodup
  root : q.getD 0 0 = S.root
  act : ∀ y ∈ q.take tl, y < S.capN ∧ S.nActive.getD y 0 = 1
  split : done ++ rem = S.nodeHalfEdges (q.getD hd 0)
  sll : ValidSLL cur S.hNext (2 * S.teNext) rem
  par : ∀ i, 0 < i → i < tl → ∃ j, j < i ∧ q.getD j 0 = S.parNode (q.getD i 0) ∧
    (j < hd ∨ (j = hd ∧ ∃ h ∈ done, S.hNode.getD (S.hOpp.getD h 0) 0 = q.getD i 0))
  closed : ∀ j < hd, ∀ y, S.IsChild (q.getD j 0) y → y ∈ q.take tl
  pushed : ∀ h ∈ done, S.hEdge.getD h 0 ≠ S.nParEdge.getD (q.getD hd 0) 0 →
    S.hNode.getD (S.hOpp.getD h 0) 0 ∈ q.take tl

lemma getD_mem_take {q : List ℕ} {i tl : ℕ} (hi : i < tl) (hl : tl ≤ q.length) :
    q.getD i 0 ∈ q.take tl := by
  rw [List.getD_eq_getElem _ _ (by wr_omega)]
  have h1 : i < (q.take tl).length := by rw [List.length_take]; wr_omega
  have : (q.take tl)[i] = q[i] := List.getElem_take
  rw [← this]; exact List.getElem_mem h1

/-- Two places before `tl` that hold the same node are the same place. -/
lemma eq_of_getD_eq {q : List ℕ} {i j tl : ℕ} (hnd : (q.take tl).Nodup) (hi : i < tl) (hj : j < tl)
    (hl : tl ≤ q.length) (h : q.getD i 0 = q.getD j 0) : i = j := by
  have h1 : i < (q.take tl).length := by rw [List.length_take]; wr_omega
  have h2 : j < (q.take tl).length := by rw [List.length_take]; wr_omega
  rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at h
  have : (q.take tl)[i] = (q.take tl)[j] := by simp only [List.getElem_take]; exact h
  exact (List.Nodup.getElem_inj_iff hnd).mp this

lemma take_set_succ {q : List ℕ} {tl y : ℕ} (h : tl < q.length) :
    (q.set tl y).take (tl + 1) = q.take tl ++ [y] := by
  rw [List.take_add_one, List.getElem?_set_self h, Option.toList_some,
    List.take_set_of_le (le_refl tl)]

private lemma getD_set_lt {q : List ℕ} {tl y i : ℕ} (hi : i < tl) : (q.set tl y).getD i 0 = q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by wr_omega : tl ≠ i)]

lemma getD_set_eq {q : List ℕ} {tl y : ℕ} (h : tl < q.length) : (q.set tl y).getD tl 0 = y := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

/-- A list of distinct nodes, all below `capN`, that misses one more node below `capN` is
shorter than `capN`. -/
private lemma length_lt_of_notMem {l : List ℕ} {cap y : ℕ} (hnd : l.Nodup) (hb : ∀ x ∈ l, x < cap)
    (hy : y < cap) (hyl : y ∉ l) : l.length < cap := by
  have hsub : insert y l.toFinset ⊆ Finset.range cap := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_range.mpr hy
    · exact Finset.mem_range.mpr (hb x (List.mem_toFinset.mp hx))
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hyl), List.toFinset_card_of_nodup hnd,
    Finset.card_range] at this
  wr_omega

/-- The search starts with the root alone in the queue. -/
lemma bfsInv_init (hV : S.Valid G) {q₀ : List ℕ} (hlen : q₀.length = S.capN) :
    BfsInv S (q₀.set 0 S.root) 0 1 := by
  have hr : S.root < S.capN := hV.rootN.2.1
  have h0 : 0 < q₀.length := by wr_omega
  have htk : (q₀.set 0 S.root).take 1 = [S.root] := by
    have := take_set_succ (q := q₀) (tl := 0) (y := S.root) h0
    simpa using this
  refine ⟨by simp [hlen], Nat.zero_le _, le_rfl, by wr_omega, by rw [htk]; simp,
    getD_set_eq h0, ?_, fun i hi hi1 => by wr_omega, fun j hj => by wr_omega⟩
  intro y hy
  rw [htk, List.mem_singleton] at hy
  subst hy
  exact ⟨hr, hV.root_active⟩

/-- Taking the node at place `hd` starts the inner loop. -/
lemma bfsInner_init (hV : S.Valid G) {q : List ℕ} {hd tl : ℕ} (hI : BfsInv S q hd tl)
    (hlt : hd < tl) :
    BfsInnerInv S q hd tl (S.nEdgeHead.getD (q.getD hd 0) 0) []
      (S.nodeHalfEdges (q.getD hd 0)) := by
  have hx := hI.act _ (getD_mem_take hlt (by rw [hI.len]; exact hI.tl_le))
  have hdll := (hV.node_dll _ hx.1 hx.2).1
  refine ⟨hI.len, hlt, hI.tl_le, hI.nodup, hI.root, hI.act, by simp, hdll.toValidSLL, ?_,
    fun j hj => hI.closed j (by wr_omega), fun h hh => (List.not_mem_nil hh).elim⟩
  intro i hi hil
  obtain ⟨j, hj, hji, hq⟩ := hI.par i hi hil
  exact ⟨j, hji, hq, Or.inl hj⟩

/-- The next half-edge is the parent edge of `x`: nothing is put in the queue. -/
lemma bfsInner_skip {q : List ℕ} {hd tl cur h : ℕ} {done rest : List ℕ}
    (hI : BfsInnerInv S q hd tl cur done (h :: rest))
    (hpe : S.hEdge.getD h 0 = S.nParEdge.getD (q.getD hd 0) 0) :
    BfsInnerInv S q hd tl (S.hNext.getD h 0) (done ++ [h]) rest := by
  have hcur : cur = h := hI.sll.head_eq
  subst hcur
  refine ⟨hI.len, hI.hd_lt, hI.tl_le, hI.nodup, hI.root, hI.act, by rw [← hI.split]; simp,
    hI.sll.tail, ?_, hI.closed, ?_⟩
  · intro i hi hil
    obtain ⟨j, hji, hq, hor⟩ := hI.par i hi hil
    refine ⟨j, hji, hq, hor.imp_right fun ⟨hj, h', hh', he⟩ => ⟨hj, h', ?_, he⟩⟩
    exact List.mem_append_left _ hh'
  · intro h' hh' hne
    rcases List.mem_append.mp hh' with hh' | hh'
    · exact hI.pushed h' hh' hne
    · rw [List.mem_singleton] at hh'; subst hh'; exact absurd hpe hne

/-- The next half-edge is not the parent edge of `x`: its other end `y` is a child of `x`, it
is not yet in the queue, and it is put at the end of the queue. -/
lemma bfsInner_push (hV : S.Valid G) {q : List ℕ} {hd tl cur h : ℕ} {done rest : List ℕ}
    (hI : BfsInnerInv S q hd tl cur done (h :: rest))
    (hpe : S.hEdge.getD h 0 ≠ S.nParEdge.getD (q.getD hd 0) 0) :
    tl < S.capN ∧ S.hNode.getD (S.hOpp.getD h 0) 0 < S.capN ∧
      BfsInnerInv S (q.set tl (S.hNode.getD (S.hOpp.getD h 0) 0)) hd (tl + 1) (S.hNext.getD h 0)
        (done ++ [h]) rest := by
  have hcur : cur = h := hI.sll.head_eq
  subst hcur
  wr_set x := q.getD hd 0
  wr_set y := S.hNode.getD (S.hOpp.getD cur 0) 0
  have hlen := hI.len
  have hhd := hI.hd_lt
  have htle := hI.tl_le
  have hxa := hI.act _ (getD_mem_take hI.hd_lt (by wr_omega))
  let xN : S.ActiveNode := ⟨x, hxa.1, hxa.2⟩
  have hh : cur ∈ S.nodeHalfEdges x := by rw [← hI.split]; simp
  obtain ⟨⟨hyc, hya, hyr, hyp⟩, -⟩ := hV.child_of_half xN hh hpe
  -- `y` is not yet in the queue.
  have hy_new : y ∉ q.take tl := by
    intro hy
    obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hy
    have hi' : i < tl := by rw [List.length_take] at hi; wr_omega
    have hqi : q.getD i 0 = y := by
      rw [List.getD_eq_getElem _ _ (by wr_omega), ← hiq]; simp
    by_cases hi0 : i = 0
    · subst hi0; exact hyr (hqi.symm.trans hI.root)
    obtain ⟨j, hji, hqj, hor⟩ := hI.par i (Nat.pos_of_ne_zero hi0) hi'
    rw [hqi, hyp] at hqj
    rcases hor with hj | ⟨-, h', hh', he⟩
    · exact absurd (eq_of_getD_eq hI.nodup (by wr_omega) hI.hd_lt (by wr_omega) hqj) (by wr_omega)
    · -- Two half-edges of `x` lead to `y`: they are the same, but `cur` is not in `done`.
      have hh'x : h' ∈ S.nodeHalfEdges x := by rw [← hI.split]; exact List.mem_append_left _ hh'
      have heq := (hV.node_dll x hxa.1 hxa.2).2.2.2 _ hh'x _ hh (by rw [he, hqi])
      have hnd := (hV.node_dll x hxa.1 hxa.2).1.nodup
      rw [← hI.split] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ hh' _ (List.mem_cons_self ..) heq
  have htl : tl < S.capN := by
    have := length_lt_of_notMem hI.nodup (fun z hz => (hI.act z hz).1) hyc hy_new
    rw [List.length_take] at this; wr_omega
  have htk := take_set_succ (q := q) (tl := tl) (y := y) (by wr_omega)
  refine ⟨htl, hyc, ⟨by simp [hlen], by wr_omega, htl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [htk]; exact List.nodup_append.mpr ⟨hI.nodup, List.nodup_singleton _,
      fun a ha b hb hab => hy_new (by rw [List.mem_singleton] at hb; rw [← hb, ← hab]; exact ha)⟩
  · exact (getD_set_lt (by wr_omega)).trans hI.root
  · intro z hz
    rw [htk, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hI.act z hz
    · exact ⟨hyc, hya⟩
  · rw [getD_set_lt hI.hd_lt, ← hI.split]; simp
  · exact hI.sll.tail
  · intro i hi hil
    by_cases hit : i = tl
    · subst hit
      refine ⟨hd, hI.hd_lt, ?_, Or.inr ⟨rfl, cur, by simp, ?_⟩⟩
      · rw [getD_set_lt hI.hd_lt, getD_set_eq (by wr_omega), hyp]
      · rw [getD_set_eq (by wr_omega)]
    · obtain ⟨j, hji, hqj, hor⟩ := hI.par i hi (by wr_omega)
      refine ⟨j, hji, ?_, ?_⟩
      · rw [getD_set_lt (by wr_omega), getD_set_lt (by wr_omega), hqj]
      · rw [getD_set_lt (by wr_omega)]
        exact hor.imp_right fun ⟨hj, h', hh', he⟩ => ⟨hj, h', List.mem_append_left _ hh', he⟩
  · intro j hj z hz
    rw [getD_set_lt (by wr_omega)] at hz
    rw [htk]; exact List.mem_append_left _ (hI.closed j hj z hz)
  · intro h' hh' hne
    rw [getD_set_lt hI.hd_lt] at hne
    rw [htk]
    rcases List.mem_append.mp hh' with hh' | hh'
    · exact List.mem_append_left _ (hI.pushed h' hh' hne)
    · rw [List.mem_singleton] at hh'; subst hh'
      exact List.mem_append_right _ (List.mem_singleton_self _)

/-- When all half-edges of `x` are seen, all children of `x` are in the queue. -/
lemma bfsInner_exit (hV : S.Valid G) {q : List ℕ} {hd tl cur : ℕ} {done : List ℕ}
    (hI : BfsInnerInv S q hd tl cur done []) : BfsInv S q (hd + 1) tl := by
  have hdone : done = S.nodeHalfEdges (q.getD hd 0) := by simpa using hI.split
  refine ⟨hI.len, hI.hd_lt, by have := hI.hd_lt; wr_omega, hI.tl_le, hI.nodup, hI.root, hI.act, ?_, ?_⟩
  · intro i hi hil
    obtain ⟨j, hji, hq, hor⟩ := hI.par i hi hil
    exact ⟨j, by rcases hor with h | ⟨h, -⟩ <;> wr_omega, hji, hq⟩
  · intro j hj y hy
    by_cases hjd : j = hd
    · subst hjd
      have hxa := hI.act _ (getD_mem_take hI.hd_lt (by rw [hI.len]; exact hI.tl_le))
      obtain ⟨h, hh, hne, he⟩ := hV.half_of_child ⟨_, hxa.1, hxa.2⟩ hy
      rw [← hdone] at hh
      rw [← he]; exact hI.pushed h hh hne
    · exact hI.closed j (by wr_omega) y hy

/-- At the end of the search, the queue lists all nodes from the root down. -/
lemma bfsInv_final (hV : S.Valid G) {q : List ℕ} {tl : ℕ} (hI : BfsInv S q tl tl) :
    S.IsTopOrder (q.take tl) := by
  have hl : tl ≤ q.length := by rw [hI.len]; exact hI.tl_le
  have hroot : S.root ∈ q.take tl := hI.root ▸ getD_mem_take hI.tl_pos hl
  have hgetD : ∀ i < tl, (q.take tl).getD i 0 = q.getD i 0 := fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  refine ⟨hI.nodup, fun y => ⟨hI.act y, fun hy => ?_⟩, by rw [hgetD 0 hI.tl_pos, hI.root],
    by rw [List.length_take]; have := hI.tl_pos; wr_omega, ?_⟩
  · refine hV.mem_of_closed hroot (fun x hx z hz => ?_) ⟨y, hy.1, hy.2⟩
    obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hx
    have hj' : j < tl := by rw [List.length_take] at hj; wr_omega
    have hqj : q.getD j 0 = x := by rw [List.getD_eq_getElem _ _ (by wr_omega), ← hjq]; simp
    exact hI.closed j hj' z (hqj ▸ hz)
  · intro i hi hil
    have hil' : i < tl := by rw [List.length_take] at hil; wr_omega
    obtain ⟨j, -, hji, hq⟩ := hI.par i hi hil'
    rw [List.take_take, Nat.min_eq_left (by wr_omega : i ≤ tl), hgetD i hil', ← hq]
    exact getD_mem_take hji (by wr_omega)

end SBDState

end MinorDecomp
