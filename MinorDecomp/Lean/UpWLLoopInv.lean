module

public import MinorDecomp.Lean.UpWLPartsImp
public import MinorDecomp.Lean.UpWLContract
public import MinorDecomp.Lean.UpWLChip
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Lean.SmallAdhesionTree
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of the loop program of Main Lemma 4.4

The paper picks, at each step, an internal node `t ∉ P` whose parent is in `P`. The program finds
such nodes from a top-down order `q` of the store `S₀` at the start: it takes the nodes of `q` one
after the other, and runs steps on the node `t = q[i]` until `t` is in `P` or is contracted. The
set `P` is the set of the nodes marked in an array `ps` and of the nodes made by the loop
(`upP`).

The invariant `UpLoopInv` before the turn of `q[i]` holds the invariant `UpInvAt` of the paper and
one more fact: an internal node outside `P` is in `q.drop i`, and its parent is in `P` or is its
parent in `S₀`. A node outside `P` is a node of `S₀` that no step changed, so its parent changes
only when its parent is contracted into a node of `P`, or when a split gives it a new parent, which
is in `P`. So at the turn of `t = q[i]`, the parent of `t` is in `P` (`UpLoopInv.par_mem`): else it
is the parent of `t` in `S₀`, which comes before `t` in `q` and is still outside `P`.

The steps keep the invariant (`UpLoopInv.contract`, `insert`, `chip`, `case22`), and after the
last turn every internal node is in `P`, which gives the output `UpOutAt` (`UpLoopInv.out`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {k s : ℕ}

/-- The set `P` of the loop: the nodes marked in the array `ps`, and the nodes made after the
start `S₀`. Every node made by the loop comes from a split of a node of `P`, and goes into `P`. -/
@[expose] def upP (S0 S : SBDState) (ps : List ℕ) : Finset ℕ :=
  (Finset.range S.nodeNext).filter fun x => 0 < ps.getD x 0 ∨ S0.nodeNext ≤ x

lemma mem_upP {S0 : SBDState} {ps : List ℕ} {x : ℕ} :
    x ∈ upP S0 S ps ↔ x < S.nodeNext ∧ (0 < ps.getD x 0 ∨ S0.nodeNext ≤ x) := by
  simp [upP]

/-- The parent of a node other than the root, if it is not the root, is internal: it has the
node and its own parent as neighbors, and the two differ since the parent is nearer to the root. -/
lemma Valid.two_le_degree_par (hV : S.Valid G) {u p : S.ActiveNode} (hur : u.1 ≠ S.root)
    (hp : p.1 = S.parNode u.1) (hpr : p.1 ≠ S.root) : 2 ≤ S.activeTree.degree p := by
  classical
  have hT := hV.isTree
  obtain ⟨p', hp', hadj, hbr, -⟩ := hV.parNode_spec u hur
  have hpp : p' = p := Subtype.ext (hp'.trans hp.symm)
  subst hpp
  obtain ⟨q, -, hpq, hbr', -⟩ := hV.parNode_spec p' hpr
  have hd₁ := dist_eq_add_one_of_mem_treeBranch hT hadj hbr
  have hd₂ := dist_eq_add_one_of_mem_treeBranch hT hpq hbr'
  have hqu : q ≠ u := by
    intro hq
    rw [hq] at hd₂
    wr_omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc 2 = ({u, q} : Finset S.ActiveNode).card := (Finset.card_pair hqu.symm).symm
    _ ≤ _ := Finset.card_le_card fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (S.activeTree.mem_neighborFinset _ _).mpr hadj.symm
      · rw [Finset.mem_singleton.mp hx]
        exact (S.activeTree.mem_neighborFinset _ _).mpr hpq

/-- **The invariant of the loop before the turn of `q[i]`.** The store is valid, the invariant of
Main Lemma 4.4 holds with `P = upP S₀ S ps`, the root is that of `S₀`, and every internal node
outside `P` is in `q.drop i`, with its parent in `P` or equal to its parent in `S₀`. -/
structure UpLoopInv (G : HGraph ℕ ℕ) (k s : ℕ) (S0 : SBDState) (q : List ℕ) (i : ℕ)
    (S : SBDState) (ps : List ℕ) : Prop where
  va : S.ValidAdh G
  inv : UpInvAt G k s S (upP S0 S ps) va
  ps_len : ps.length = S.capN
  root : S.root = S0.root
  nn : S0.nodeNext ≤ S.nodeNext
  todo : ∀ x : S.ActiveNode, 2 ≤ S.activeTree.degree x → x.1 ∉ upP S0 S ps →
    x.1 ∈ q.drop i ∧ (S.parNode x.1 ∈ upP S0 S ps ∨ S.parNode x.1 = S0.parNode x.1)

variable {S0 : SBDState} {q : List ℕ} {i : ℕ} {ps : List ℕ}

/-- **The parent of the node of the turn is in `P`.** -/
theorem UpLoopInv.par_mem (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) : S.parNode tN.1 ∈ upP S0 S ps := by
  have hI := hJ.inv
  have htr : tN.1 ≠ S.root := fun h => htP (h ▸ hI.root)
  obtain ⟨ht1, ht2⟩ := hJ.todo tN ht htP
  rcases ht2 with h | h
  · exact h
  by_contra hpP
  obtain ⟨p, hp, -, -⟩ := hJ.va.1.parNode_spec tN htr
  have hpr : p.1 ≠ S.root := fun hr => hpP (hp ▸ hr ▸ hI.root)
  have hpint := hJ.va.1.two_le_degree_par htr hp hpr
  have hpd := (hJ.todo p hpint (hp ▸ hpP)).1
  have hi : i < q.length := by
    by_contra hi
    rw [List.drop_eq_nil_of_le (by wr_omega)] at ht1
    simp at ht1
  have hi0 : 0 < i := by
    by_contra hi0
    have h0 : i = 0 := by wr_omega
    rw [h0, hq.head, ← hJ.root] at htq
    exact htr htq
  have hpt := hq.par i hi0 hi
  rw [← htq, ← h, ← hp] at hpt
  exact List.disjoint_take_drop hq.nodup (Nat.le_refl i) hpt hpd

/-- **The next turn.** When `q[i]` is not an internal node outside `P`, the invariant holds before
the turn of `q[i + 1]`. -/
theorem UpLoopInv.next (hJ : UpLoopInv G k s S0 q i S ps)
    (hskip : ∀ tN : S.ActiveNode, tN.1 = q.getD i 0 → 2 ≤ S.activeTree.degree tN →
      tN.1 ∈ upP S0 S ps) :
    UpLoopInv G k s S0 q (i + 1) S ps := by
  refine ⟨hJ.va, hJ.inv, hJ.ps_len, hJ.root, hJ.nn, fun x hx hxP => ?_⟩
  obtain ⟨h1, h2⟩ := hJ.todo x hx hxP
  refine ⟨?_, h2⟩
  have hi : i < q.length := by
    by_contra hi
    rw [List.drop_eq_nil_of_le (by wr_omega)] at h1
    simp at h1
  rw [List.drop_eq_getElem_cons hi] at h1
  rcases List.mem_cons.mp h1 with h | h
  · exact absurd (hskip x (by rw [h, List.getD_eq_getElem _ _ hi]) hx) hxP
  · exact h

/-- **The end.** After the last turn every internal node is in `P`, so the invariant gives the
output of Main Lemma 4.4. -/
theorem UpLoopInv.out (hJ : UpLoopInv G k s S0 q q.length S ps) :
    UpOutAt G k (upBound s k) S hJ.va :=
  hJ.inv.out fun u hu => by
    by_contra huP
    have := (hJ.todo u hu huP).1
    simp at this

/-! ## The steps keep the invariant -/

/-- **Case 1 keeps the invariant.** -/
theorem UpLoopInv.contract (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hE : (hJ.va.1.toSBD.torso pN).edges.card ≤ 2 ^ (2 * k) + 1) {te : ℕ}
    (hte : te = S.nParEdge.getD tN.1 0) (hC : IsContractedState S S' te tN.1 pN.1)
    (hVA' : S'.ValidAdh G) : UpLoopInv G k s S0 q i S' ps := by
  have hI := hJ.inv
  have hV := hJ.va.1
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have htr : tN.1 ≠ S.root := fun h => htP (h ▸ hI.root)
  have hmark : upP S0 S' ps = upP S0 S ps := by
    unfold upP; rw [hC.nodeNext_eq]
  have hroot : S'.root = S.root := by rw [hC.root_eq, ite_eq_right (Ne.symm htr)]
  have hI' := hI.contract ht htP hpar hp hE hte hC hVA'
  rw [← hmark] at hI'
  refine ⟨hVA', hI', hC.capN_eq ▸ hJ.ps_len, hroot.trans hJ.root, hC.nodeNext_eq ▸ hJ.nn,
    fun x' hx' hxP => ?_⟩
  rw [hmark] at hxP ⊢
  have hxt : x'.1 ≠ tN.1 := fun h => by
    have := x'.2.2; rw [h, hC.nActive_u] at this; exact absurd this (by norm_num)
  let x : S.ActiveNode :=
    ⟨x'.1, hC.capN_eq ▸ x'.2.1, (hC.nActive_other x'.1 hxt).symm.trans x'.2.2⟩
  have hx : 2 ≤ S.activeTree.degree x := by
    rw [hV.two_le_degree_iff]
    exact (hC.nIsLeaf_eq x'.1 hxt).symm.trans ((hVA'.1.two_le_degree_iff x').mp hx')
  obtain ⟨h1, h2⟩ := hJ.todo x hx hxP
  have hxr : x.1 ≠ S.root := fun h => hxP (h ▸ hI.root)
  have hpe := hC.parNode_eq hV hte htr x hxt hxr
  refine ⟨h1, ?_⟩
  change S'.parNode x.1 ∈ _ ∨ S'.parNode x.1 = _
  rw [hpe]
  rcases h2 with h | h
  · left
    have hne : S.parNode x.1 ≠ tN.1 := fun he => htP (he ▸ h)
    rwa [cMap_of_ne hne]
  · by_cases hxt' : S.parNode x.1 = tN.1
    · left
      unfold cMap
      rw [ite_eq_left hxt']
      exact hp
    · right
      rw [cMap_of_ne hxt', h]

/-- **Case 2.1 keeps the invariant**, with `t` marked. -/
theorem UpLoopInv.insert (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hkwl : G.IsKWellLinked k (hJ.va.1.toSBD.edgeSide pN tN)) :
    UpLoopInv G k s S0 q i S (ps.set tN.1 1) := by
  have hI := hJ.inv
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hmark : upP S0 S (ps.set tN.1 1) = Insert.insert tN.1 (upP S0 S ps) := by
    ext x
    rw [Finset.mem_insert, mem_upP, mem_upP]
    have hlt : tN.1 < ps.length := by rw [hJ.ps_len]; exact tN.2.1
    have htn : tN.1 < S.nodeNext := hJ.va.1.active_lt tN.1 tN.2.1 tN.2.2
    by_cases hx : x = tN.1
    · subst hx
      simp [List.getD_eq_getElem?_getD, hlt, htn]
    · simp [List.getD_eq_getElem?_getD, Ne.symm hx, hx]
  have hI' := hI.insert ht htP hpar hp hkwl
  rw [← hmark] at hI'
  refine ⟨hJ.va, hI', by rw [List.length_set]; exact hJ.ps_len, hJ.root, hJ.nn,
    fun x hx hxP => ?_⟩
  rw [hmark, Finset.mem_insert, not_or] at hxP
  obtain ⟨h1, h2⟩ := hJ.todo x hx hxP.2
  refine ⟨h1, ?_⟩
  rw [hmark]
  rcases h2 with h | h
  · exact Or.inl (Finset.mem_insert_of_mem h)
  · exact Or.inr h

/-! ## Splits -/

/-- **The parent after a split.** After a split of `t`, an active node `x ≠ t` other than the
root keeps its parent edge, and the end of the edge other than `x` is the old one or the new
node. -/
theorem _root_.MinorDecomp.IsSplitState.parNode_cases {C mapOut : List ℕ} (hV : S.Valid G)
    {t : ℕ} (hSp : IsSplitState S S' t C mapOut) (x : S.ActiveNode) (hxt : x.1 ≠ t)
    (hxr : x.1 ≠ S.root) :
    S'.parNode x.1 = S.parNode x.1 ∨ S'.parNode x.1 = S.nodeNext := by
  obtain ⟨-, -, -, -, hte, -⟩ := hV.parNode_spec x hxr
  have hxn : x.1 ≠ S.nodeNext := (hV.active_lt x.1 x.2.1 x.2.2).ne
  unfold parNode otherEnd
  rw [hSp.par_other x.1 hxt hxn]
  have h0 := hSp.hNode_old _ hte (2 * S.nParEdge.getD x.1 0) (by simp)
  have h1 := hSp.hNode_old _ hte (2 * S.nParEdge.getD x.1 0 + 1) (by simp)
  rw [h0, h1]
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; simp_all)

/-- **Old nodes along a chain of splits.** Along splits of a node `c`, the old nodes keep their
flags, the root stays, and an active node other than `c` and the root keeps its parent or gets
one of the new nodes as its parent. -/
theorem _root_.MinorDecomp.SplitChain.old {c : ℕ} {Cs : List (List ℕ)}
    (hc : SplitChain G S c Cs S') : S.Valid G →
    S'.capN = S.capN ∧ S'.root = S.root ∧ S.nodeNext ≤ S'.nodeNext ∧
    (∀ x < S.nodeNext, S'.nActive.getD x 0 = S.nActive.getD x 0 ∧
      S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0) ∧
    (∀ x : S.ActiveNode, x.1 ≠ c → x.1 ≠ S.root →
      S'.parNode x.1 = S.parNode x.1 ∨
        (S.nodeNext ≤ S'.parNode x.1 ∧ S'.parNode x.1 < S'.nodeNext)) := by
  induction hc with
  | nil => intro _; exact ⟨rfl, rfl, le_rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Or.inl rfl⟩
  | @cons S S₁ S' t C Cs mapOut hSp hVA1 rest ih =>
    intro hV
    obtain ⟨c1, r1, n1, o1, p1⟩ := ih hVA1.1
    have hn := hSp.nodeNext_eq
    have hr : S₁.root = S.root := hSp.root_eq
    refine ⟨c1.trans hSp.capN_eq, r1.trans hr, by wr_omega, fun x hx => ?_, fun x hxc hxr => ?_⟩
    · have hxn : x ≠ S.nodeNext := by wr_omega
      obtain ⟨a1, a2⟩ := o1 x (by wr_omega)
      exact ⟨a1.trans (hSp.nActive_other x hxn), a2.trans (hSp.nIsLeaf_other x hxn)⟩
    · have hxn : x.1 ≠ S.nodeNext := (hV.active_lt x.1 x.2.1 x.2.2).ne
      let x₁ : S₁.ActiveNode :=
        ⟨x.1, by rw [hSp.capN_eq]; exact x.2.1, (hSp.nActive_other x.1 hxn).trans x.2.2⟩
      have h₁ := hSp.parNode_cases hV x hxc hxr
      have h₂ := p1 x₁ hxc (hr ▸ hxr)
      change S'.parNode x.1 = _ ∨ (_ ≤ S'.parNode x.1 ∧ S'.parNode x.1 < _) at h₂
      rcases h₂ with h₂ | h₂
      · rcases h₁ with h₁ | h₁
        · exact Or.inl (h₂.trans h₁)
        · right; rw [h₂, h₁]; wr_omega
      · right; wr_omega

/-- **Splits keep the invariant.** After splits of nodes of `P` that make the new nodes
`[S.nodeNext, S'.nodeNext)`, the invariant holds when the invariant of
Main Lemma 4.4 holds with the new nodes added to `P`, and the old nodes keep their flags and
their parents or get new nodes as parents. -/
theorem UpLoopInv.of_splits (hJ : UpLoopInv G k s S0 q i S ps) (hVA' : S'.ValidAdh G)
    (hI' : UpInvAt G k s S' (upP S0 S ps ∪ Finset.Ico S.nodeNext S'.nodeNext) hVA')
    (hcap : S'.capN = S.capN) (hroot : S'.root = S.root)
    (hold : ∀ x < S.nodeNext, S'.nActive.getD x 0 = S.nActive.getD x 0 ∧
      S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0)
    (hpar : ∀ x : S.ActiveNode, x.1 ∉ upP S0 S ps → x.1 ≠ S.root →
      S'.parNode x.1 = S.parNode x.1 ∨
        (S.nodeNext ≤ S'.parNode x.1 ∧ S'.parNode x.1 < S'.nodeNext))
    (hnext : S.nodeNext ≤ S'.nodeNext) :
    UpLoopInv G k s S0 q i S' ps := by
  have hV := hJ.va.1
  have hn0 := hJ.nn
  have hmark : upP S0 S' ps = upP S0 S ps ∪ Finset.Ico S.nodeNext S'.nodeNext := by
    ext x
    rw [Finset.mem_union, mem_upP, mem_upP, Finset.mem_Ico]
    by_cases hx : x < S.nodeNext
    · simp only [hx, true_and, not_le.mpr hx, false_and, or_false]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by wr_omega, h⟩
    · constructor
      · intro h; right; wr_omega
      · rintro (h | h)
        · wr_omega
        · exact ⟨h.2, Or.inr (by wr_omega)⟩
  rw [← hmark] at hI'
  refine ⟨hVA', hI', by rw [hJ.ps_len, hcap], hroot.trans hJ.root, by wr_omega,
    fun x' hx' hxP => ?_⟩
  rw [hmark, Finset.mem_union, not_or, Finset.mem_Ico] at hxP
  have hxn : x'.1 < S.nodeNext := by
    have := hVA'.1.active_lt x'.1 x'.2.1 x'.2.2
    by_contra h
    exact hxP.2 ⟨by wr_omega, this⟩
  obtain ⟨o1, o2⟩ := hold x'.1 hxn
  let x : S.ActiveNode := ⟨x'.1, hcap ▸ x'.2.1, o1.symm.trans x'.2.2⟩
  have hx : 2 ≤ S.activeTree.degree x := by
    rw [hV.two_le_degree_iff]; exact o2.symm.trans ((hVA'.1.two_le_degree_iff x').mp hx')
  obtain ⟨h1, h2⟩ := hJ.todo x hx hxP.1
  have hxr : x.1 ≠ S.root := fun h => hxP.1 (h ▸ hJ.inv.root)
  refine ⟨h1, ?_⟩
  rw [hmark, Finset.mem_union, Finset.mem_Ico]
  rcases hpar x hxP.1 hxr with h | h
  · rw [show S'.parNode x'.1 = S.parNode x.1 from h]
    rcases h2 with h2 | h2
    · exact Or.inl (Or.inl h2)
    · exact Or.inr h2
  · exact Or.inl (Or.inr h)

/-- **Case 2.3 keeps the invariant.** -/
theorem UpLoopInv.chip (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    {X : Finset ℕ} (hX : X ⊆ S.torsoEdgeSet pN.1) (hv : S.hg.toHGraph.IsMultViolator 3 X)
    {C mapOut : List ℕ} (hCX : C.toFinset ⊆ X) (hC2 : C.toFinset.card = 2)
    (hSp : IsSplitState S S' pN.1 C mapOut) (hVA' : S'.ValidAdh G) :
    UpLoopInv G k s S0 q i S' ps := by
  have hV := hJ.va.1
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hn := hSp.nodeNext_eq
  have hI' := hJ.inv.chip hp hX hv hCX hC2 hSp hVA'
  have hset : Insert.insert S.nodeNext (upP S0 S ps) =
      upP S0 S ps ∪ Finset.Ico S.nodeNext S'.nodeNext := by
    rw [hn, Finset.Ico_add_one_right_eq_Icc, Finset.Icc_self, Finset.insert_eq,
      Finset.union_comm]
  rw [hset] at hI'
  refine hJ.of_splits hVA' hI' hSp.capN_eq hSp.root_eq
    (fun x hx => ⟨hSp.nActive_other x hx.ne, hSp.nIsLeaf_other x hx.ne⟩)
    (fun x hxP hxr => ?_) (by wr_omega)
  have hxp : ∀ x : S.ActiveNode, x.1 ∉ upP S0 S ps → x.1 ≠ pN.1 := fun x hxP h => hxP (h ▸ hp)
  rcases hSp.parNode_cases hV x (hxp x hxP) hxr with h | h
  · exact Or.inl h
  · right; rw [h, hn]; wr_omega

/-- **Case 2.2 keeps the invariant.** -/
theorem UpLoopInv.case22 (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hpd : 2 ≤ S.activeTree.degree pN) {e_t : ℕ}
    (he_t : e_t ∈ S.torsoEdgeSet pN.1) (htN : arenaEdgeNbr hJ.va.1 pN hpd e_t = tN)
    {Es : List (List ℕ)} {Lst : List ℕ} (hQ : KpParts S k pN.1 e_t (Es ++ [Lst]))
    {off : List ℕ} {n : ℕ}
    (hcsr : csrBigParts off (e_t :: Es.flatten) n = Es.filter fun C => 2 ≤ C.length)
    (hst : (S.nDeg.getD pN.1 0 - (e_t :: Es.flatten).length = 1 ∧
        SplitChain G S pN.1 (csrBigParts off (e_t :: Es.flatten) n) S') ∨
      ∃ (S1 : SBDState) (mapOut1 : List ℕ),
        IsSplitState S S1 pN.1 (e_t :: Es.flatten) mapOut1 ∧ S1.ValidAdh G ∧
        (e_t :: Es.flatten).length ≤ mapOut1.length ∧
        SplitChain G S1 S.nodeNext
          (csrBigParts off (mapOut1.take (e_t :: Es.flatten).length) n) S')
    (hVA' : S'.ValidAdh G) : UpLoopInv G k s S0 q i S' ps := by
  have hV := hJ.va.1
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hI' := hJ.inv.case22Steps hp hpd he_t htN hpar htP hQ hcsr hst hVA'
  -- The old nodes along the splits.
  have hfacts : S'.capN = S.capN ∧ S'.root = S.root ∧
      (∀ x < S.nodeNext, S'.nActive.getD x 0 = S.nActive.getD x 0 ∧
        S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0) ∧
      (∀ x : S.ActiveNode, x.1 ≠ pN.1 → x.1 ≠ S.root →
        S'.parNode x.1 = S.parNode x.1 ∨
          (S.nodeNext ≤ S'.parNode x.1 ∧ S'.parNode x.1 < S'.nodeNext)) ∧
      S.nodeNext ≤ S'.nodeNext := by
    rcases hst with ⟨-, hc⟩ | ⟨S1, mapOut1, hSp, hVA1, -, hc⟩
    · obtain ⟨a, b, c, d, e⟩ := hc.old hV
      exact ⟨a, b, d, e, c⟩
    · obtain ⟨a, b, c, d, e⟩ := hc.old hVA1.1
      have hn := hSp.nodeNext_eq
      refine ⟨a.trans hSp.capN_eq, b.trans hSp.root_eq, fun x hx => ?_, fun x hxp hxr => ?_,
        by wr_omega⟩
      · have hxn : x ≠ S.nodeNext := by wr_omega
        obtain ⟨d1, d2⟩ := d x (by wr_omega)
        exact ⟨d1.trans (hSp.nActive_other x hxn), d2.trans (hSp.nIsLeaf_other x hxn)⟩
      · have hxn : x.1 ≠ S.nodeNext := (hV.active_lt x.1 x.2.1 x.2.2).ne
        let x₁ : S1.ActiveNode :=
          ⟨x.1, by rw [hSp.capN_eq]; exact x.2.1, (hSp.nActive_other x.1 hxn).trans x.2.2⟩
        have h₁ := hSp.parNode_cases hV x hxp hxr
        have h₂ := e x₁ hxn (hSp.root_eq ▸ hxr)
        change S'.parNode x.1 = _ ∨ (_ ≤ S'.parNode x.1 ∧ S'.parNode x.1 < _) at h₂
        rcases h₂ with h₂ | h₂
        · rcases h₁ with h₁ | h₁
          · exact Or.inl (h₂.trans h₁)
          · right; rw [h₂, h₁]; wr_omega
        · right; wr_omega
  obtain ⟨hcap, hroot, hold, hpar', hnext⟩ := hfacts
  exact hJ.of_splits hVA' hI' hcap hroot hold
    (fun x hxP hxr => hpar' x (fun h => hxP (h ▸ hp)) hxr) hnext

end SBDState

end MinorDecomp
