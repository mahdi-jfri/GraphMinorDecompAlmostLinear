module

public import MinorDecomp.Lean.UpWLInv
public import MinorDecomp.Lean.DownWLSide
public import MinorDecomp.Lean.SBDSplitValid
import MinorDecomp.Lean.TreeBranch
import MinorDecomp.Lean.SBDTreeMath
import MinorDecomp.Lean.SmallAdhesionStep
import MinorDecomp.Lean.TDToSBDTree
import MinorDecomp.Lean.DownWLBag
import MinorDecomp.Wram.FastArithHook

/-!
# The invariant of Main Lemma 4.4 through a split

Cases 2.2 and 2.3 of the loop of Main Lemma 4.4 split a node `c` of the prefix `P` by a set `C` of
hyperedges of its torso (Lemma 8.2, `IsSplitState`). The new node `n = S.nodeNext` gets the
hyperedges of `C`, and `c` keeps the others. Both go into `P`.

In Case 2.2 the paper splits `p` at once by a partition (Lemma 8.4). We do it as a sequence of
splits of Lemma 8.2 at a moving center. In the middle of the sequence, invariant 5 may fail at
the center, so this file states the invariant with a set `X` of nodes of `P` where invariant 5 is
not asked (`UpInvX`). The invariant of `UpWLInv.lean` is the case `X = ∅`
(`UpInvAt.toX`, `UpInvX.toAt`).

The main result is `UpInvX.split`: a split of a node `c` of `P` keeps the invariant, with the new
node added to `P`, if the new separation is mixed-`k`-well-linked, invariant 5 holds at `c` and at
the new node unless they are in the new `X`, and the adhesion size stays at most `2k`. The other
nodes keep their sides, torsos and parents, up to the map that sends the new node to `c`
(`isSplitState_valid`). The parent of a node is the neighbor on the side of the root
(`Valid.par_iff`), and a split keeps the sides of the root (`IsContractedGraph.mem_treeBranch_iff`),
so the parents carry over, even when `C` holds the hyperedge toward the parent of `c`.
-/

public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- A separation is mixed-`k`-well-linked from either side. -/
lemma isMixedKWellLinked_compl {G : HGraph V E} {k : ℕ} {A : Finset E} (hA : A ⊆ G.edges)
    (h : G.IsMixedKWellLinked k A) : G.IsMixedKWellLinked k (G.compl A) := by
  rw [IsMixedKWellLinked, G.compl_compl hA]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

end HGraph

namespace SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState}

/-! ## Parents and internal nodes in a valid store -/

/-- A node is internal exactly when its leaf flag is `0`. -/
lemma Valid.two_le_degree_iff (hV : S.Valid G) (x : S.ActiveNode) :
    2 ≤ S.activeTree.degree x ↔ S.nIsLeaf.getD x.1 0 = 0 := by
  refine ⟨fun h => ?_, hV.two_le_degree' x⟩
  rcases (hV.leaf_flag x).2 with h0 | h1
  · exact h0
  · have := (hV.leaf_flag x).1.mp h1; wr_omega

/-- If the root is on the side of `y` of the edge `xy`, then `y` is the parent of `x`. -/
lemma Valid.par_of_mem (hV : S.Valid G) {x y : S.ActiveNode} (hxy : S.activeTree.Adj x y)
    (h : hV.rootN ∈ treeBranch S.activeTree x y) : x.1 ≠ S.root ∧ S.parNode x.1 = y.1 := by
  have hx : x.1 ≠ S.root := by
    intro hxr
    have : x = hV.rootN := Subtype.ext hxr
    rw [this] at h
    exact self_notMem_treeBranch _ _ _ h
  obtain ⟨p, hp, hxp, hrp, -⟩ := hV.parNode_spec x hx
  have hpy : p = y := by
    by_contra hpy
    exact treeBranch_disjoint_of_ne hV.isTree hxy hxp (Ne.symm hpy) h hrp
  exact ⟨hx, hp.symm.trans (congrArg Subtype.val hpy)⟩

/-- **The parent is the neighbor on the side of the root.** -/
lemma Valid.par_iff (hV : S.Valid G) {x y : S.ActiveNode} (hxy : S.activeTree.Adj x y) :
    (x.1 ≠ S.root ∧ S.parNode x.1 = y.1) ↔ hV.rootN ∈ treeBranch S.activeTree x y := by
  refine ⟨fun ⟨hxr, hp⟩ => ?_, hV.par_of_mem hxy⟩
  obtain ⟨p, hp', -, hrp, -⟩ := hV.parNode_spec x hxr
  have : p = y := Subtype.ext (hp'.trans hp)
  rw [← this]; exact hrp

/-! ## The invariant with exceptions -/

/-- Invariant 5 at `u`: at most one side toward `u` is not well-linked. -/
@[expose] def OneBad (G : HGraph ℕ ℕ) (S : SBDState) (hVA : S.ValidAdh G)
    (u : S.ActiveNode) : Prop :=
  ∀ v₁ v₂ : S.ActiveNode, S.activeTree.Adj v₁ u → S.activeTree.Adj v₂ u →
    ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₁ u) →
    ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₂ u) → v₁ = v₂

/-- The invariant of Main Lemma 4.4 (`UpInvAt`) with invariant 5 asked only at the nodes of `P`
outside `X`. -/
structure UpInvX (G : HGraph ℕ ℕ) (k s : ℕ) (S : SBDState) (P X : Finset ℕ)
    (hVA : S.ValidAdh G) : Prop where
  act : ∀ x ∈ P, x < S.capN ∧ S.nActive.getD x 0 = 1
  int : ∀ u : S.ActiveNode, u.1 ∈ P → 2 ≤ S.activeTree.degree u
  root : S.root ∈ P
  par : ∀ u : S.ActiveNode, u.1 ∈ P → u.1 ≠ S.root → S.parNode u.1 ∈ P
  wl : ∀ u : S.ActiveNode, 2 ≤ S.activeTree.degree u → u.1 ∉ P →
    G.IsWellLinked (downSide G S u.1)
  unbr : ∀ u : S.ActiveNode, 2 ≤ S.activeTree.degree u → u.1 ∉ P →
    G.IsUnbreakableSet s k (hVA.1.toSBD.torso u).verts
  adh : hVA.1.toSBD.adhSize ≤ 2 * k
  mix : ∀ u v : S.ActiveNode, S.activeTree.Adj u v → u.1 ∈ P → v.1 ∈ P →
    G.IsMixedKWellLinked k (hVA.1.toSBD.edgeSide u v)
  one : ∀ u : S.ActiveNode, u.1 ∈ P → u.1 ∉ X → OneBad G S hVA u
  unbrP : ∀ u : S.ActiveNode, u.1 ∈ P →
    G.IsUnbreakableSet (upBound s k) k (hVA.1.toSBD.torso u).verts

variable {P X : Finset ℕ} {hVA : S.ValidAdh G} {k s : ℕ}

theorem UpInvAt.toX (h : UpInvAt G k s S P hVA) : UpInvX G k s S P ∅ hVA :=
  ⟨h.act, h.int, h.root, h.par, h.wl, h.unbr, h.adh, h.mix,
    fun u hu _ v₁ v₂ => h.one u v₁ v₂ hu, h.unbrP⟩

theorem UpInvX.toAt (h : UpInvX G k s S P X hVA)
    (hX : ∀ u : S.ActiveNode, u.1 ∈ P → u.1 ∈ X → OneBad G S hVA u) : UpInvAt G k s S P hVA := by
  refine ⟨h.act, h.int, h.root, h.par, h.wl, h.unbr, h.adh, h.mix, ?_, h.unbrP⟩
  intro u v₁ v₂ hu
  by_cases huX : u.1 ∈ X
  · exact hX u hu huX v₁ v₂
  · exact h.one u hu huX v₁ v₂

/-- Asking invariant 5 at fewer nodes keeps the invariant. -/
theorem UpInvX.mono {X' : Finset ℕ} (h : UpInvX G k s S P X hVA) (hXX : X ⊆ X') :
    UpInvX G k s S P X' hVA :=
  ⟨h.act, h.int, h.root, h.par, h.wl, h.unbr, h.adh, h.mix,
    fun u hu huX => h.one u hu fun h' => huX (hXX h'), h.unbrP⟩

/-! ## A split -/

section Split

variable {c : ℕ} {C mapOut : List ℕ}

/-- **The invariant through a split** (Cases 2.2 and 2.3 of Main Lemma 4.4). Let `c` be a node of
`P` and `S'` the store after the split of `c` by `C`, with new node `n = S.nodeNext`. If the new
separation `(ℒ(n⃗c), ℒ(c⃗n))` is mixed-`k`-well-linked, invariant 5 holds at `c` and `n` unless
they are in `X'`, every other node of `P` outside `X'` is outside `X`, and the adhesion size of
`S'` is at most `2k`, then `S'` satisfies the invariant with `n` added to `P`. -/
theorem UpInvX.split {X' : Finset ℕ} (hI : UpInvX G k s S P X hVA) (hc : c ∈ P)
    (hSp : IsSplitState S S' c C mapOut) (hVA' : S'.ValidAdh G)
    (hX : ∀ x ∈ P, x ∉ X' → x ≠ c → x ∉ X)
    (hmix : ∀ nN' cN' : S'.ActiveNode, nN'.1 = S.nodeNext → cN'.1 = c →
      G.IsMixedKWellLinked k (hVA'.1.toSBD.edgeSide nN' cN'))
    (hone : ∀ u' : S'.ActiveNode, (u'.1 = c ∨ u'.1 = S.nodeNext) → u'.1 ∉ X' →
      OneBad G S' hVA' u')
    (hadh : hVA'.1.toSBD.adhSize ≤ 2 * k) :
    UpInvX G k s S' (insert S.nodeNext P) X' hVA' := by
  classical
  have hV := hVA.1
  have hV' := hVA'.1
  obtain ⟨hV2, nN', cN', π, hnN', hcN', hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  wr_set n := S.nodeNext with hn_def
  have hcn : c ≠ n := (hV.active_lt c hSp.t_lt hSp.t_act).ne
  have hπv : ∀ x' : S'.ActiveNode, x'.1 ≠ n → (π x').1 = x'.1 := fun x' h => by
    rw [hπ x', if_neg h]
  have hπn : (π nN').1 = c := by rw [hπ nN', if_pos hnN']
  have hπc : (π cN').1 = c := by rw [hπv cN' (hcN' ▸ hcn), hcN']
  have hcon := hSO.contracted
  have hgr := hcon.toGraph
  -- Facts on the old nodes.
  have hold_ne : ∀ x : S.ActiveNode, x.1 ≠ n := fun x => (hV.active_lt x.1 x.2.1 x.2.2).ne
  have hinP : ∀ x' : S'.ActiveNode, x'.1 ∈ insert n P → (π x').1 ∈ P := by
    intro x' hx'
    rcases Finset.mem_insert.mp hx' with h | h
    · rw [hπ x', if_pos h]; exact hc
    · rw [hπv x' (fun e => hold_ne ⟨x'.1, (hI.act x'.1 h).1, (hI.act x'.1 h).2⟩ e)]; exact h
  -- Two nodes with the same image are the two ends of the new edge.
  have hinj : ∀ x' y' : S'.ActiveNode, π x' = π y' → x' = y' ∨
      (x' = nN' ∧ y' = cN') ∨ (x' = cN' ∧ y' = nN') := hcon.map_inj_outside
  have hval : ∀ x' : S'.ActiveNode, x' = nN' ∨ x' = cN' → x'.1 = n ∨ x'.1 = c := by
    rintro x' (rfl | rfl)
    · exact Or.inl hnN'
    · exact Or.inr hcN'
  -- Internal nodes.
  have hint : ∀ x' : S'.ActiveNode, x'.1 ≠ n →
      (2 ≤ S'.activeTree.degree x' ↔ 2 ≤ S.activeTree.degree (π x')) := by
    intro x' hx'
    rw [hV'.two_le_degree_iff, hV.two_le_degree_iff, hπv x' hx', hSp.nIsLeaf_other _ hx']
  -- Parents.
  have hroot' : π hV'.rootN = hV.rootN := by
    apply Subtype.ext
    rw [hπv _ (by show S'.root ≠ n; rw [hSp.root_eq]; exact hold_ne hV.rootN)]
    exact hSp.root_eq
  have hpar : ∀ x' y' : S'.ActiveNode, S'.activeTree.Adj x' y' → π x' ≠ π y' →
      x'.1 ≠ S'.root → S'.parNode x'.1 = y'.1 →
      (π x').1 ≠ S.root ∧ S.parNode (π x').1 = (π y').1 := by
    intro x' y' hxy hne hxr hxp
    have h1 := (hV'.par_iff hxy).mp ⟨hxr, hxp⟩
    have h2 := (IsContractedGraph.mem_treeBranch_iff hV'.isTree hgr hxy hne hV'.rootN).mpr h1
    rw [hroot'] at h2
    exact hV.par_of_mem (hgr.adj_of_ne hxy hne) h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hadh, ?_, ?_, ?_⟩
  · -- act
    intro x hx
    rcases Finset.mem_insert.mp hx with hxn | hx
    · rw [hxn, ← hnN']; exact ⟨nN'.2.1, nN'.2.2⟩
    · have ha := hI.act x hx
      have hxn : x ≠ n := hold_ne ⟨x, ha.1, ha.2⟩
      exact ⟨hSp.capN_eq ▸ ha.1, (hSp.nActive_other x hxn).trans ha.2⟩
  · -- int
    intro u' hu'
    by_cases hun : u'.1 = n
    · rw [hV'.two_le_degree_iff, hun]; exact hSp.nIsLeaf_tC
    · rw [hint u' hun]; exact hI.int (π u') (hinP u' hu')
  · -- root
    rw [hSp.root_eq]; exact Finset.mem_insert_of_mem hI.root
  · -- par
    intro u' hu' hur
    obtain ⟨y', hy', huy, -⟩ := hV'.parNode_spec u' hur
    rw [← hy']
    by_cases hne : π u' = π y'
    · rcases hinj u' y' hne with h | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h huy.ne
      · rw [h, hcN']; exact Finset.mem_insert_of_mem hc
      · rw [h, hnN']; exact Finset.mem_insert_self _ _
    · obtain ⟨hr, hp⟩ := hpar u' y' huy hne hur hy'.symm
      have hyP : (π y').1 ∈ P := hp ▸ hI.par (π u') (hinP u' hu') hr
      by_cases hyn : y'.1 = n
      · rw [hyn]; exact Finset.mem_insert_self _ _
      · rw [← hπv y' hyn]; exact Finset.mem_insert_of_mem hyP
  · -- wl
    intro u' hu2 huP
    have hun : u'.1 ≠ n := fun h => huP (h ▸ Finset.mem_insert_self _ _)
    have huc : u'.1 ≠ c := fun h => huP (h ▸ Finset.mem_insert_of_mem hc)
    have hur : u'.1 ≠ S'.root := by
      rw [hSp.root_eq]; exact fun h => huP (h ▸ Finset.mem_insert_of_mem hI.root)
    obtain ⟨y', hy', huy, -⟩ := hV'.parNode_spec u' hur
    have hne : π u' ≠ π y' := by
      intro h
      rcases hinj u' y' h with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact huy.ne h
      · exact hun (h ▸ hnN')
      · exact huc (h ▸ hcN')
    obtain ⟨-, hp⟩ := hpar u' y' huy hne hur hy'.symm
    rw [hV'.downSide_eq_edgeSide hy'.symm]
    have hs := SuperbranchDecomp.isSplitOf_edgeSide_eq hSO huy hne
    rw [show hVA'.1.toSBD.edgeSide u' y' = hV.toSBD.edgeSide (π u') (π y') from hs,
      ← hV.downSide_eq_edgeSide hp]
    refine hI.wl (π u') ((hint u' hun).mp hu2) ?_
    rw [hπv u' hun]; exact fun h => huP (Finset.mem_insert_of_mem h)
  · -- unbr
    intro u' hu2 huP
    have hun : u'.1 ≠ n := fun h => huP (h ▸ Finset.mem_insert_self _ _)
    have huc : u'.1 ≠ c := fun h => huP (h ▸ Finset.mem_insert_of_mem hc)
    have hb := SuperbranchDecomp.IsSplitOf.torso_verts_other hSO (x := u')
      (fun h => hun (by rw [h]; exact hnN')) (fun h => huc (by rw [h]; exact hcN'))
    rw [show (hVA'.1.toSBD.torso u').verts = (hV.toSBD.torso (π u')).verts from hb.symm]
    refine hI.unbr (π u') ((hint u' hun).mp hu2) ?_
    rw [hπv u' hun]; exact fun h => huP (Finset.mem_insert_of_mem h)
  · -- mix
    intro u' v' huv hu' hv'
    by_cases hne : π u' = π v'
    · rcases hinj u' v' hne with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h huv.ne
      · rw [h1, h2]; exact hmix nN' cN' hnN' hcN'
      · rw [h1, h2] at huv ⊢
        rw [show hVA'.1.toSBD.edgeSide cN' nN' = G.compl (hVA'.1.toSBD.edgeSide nN' cN') from
          hVA'.1.toSBD.edgeSide_symm huv.symm]
        exact HGraph.isMixedKWellLinked_compl (hVA'.1.toSBD.edgeSide_subset _ _)
          (hmix nN' cN' hnN' hcN')
    · rw [show hVA'.1.toSBD.edgeSide u' v' = hV.toSBD.edgeSide (π u') (π v') from
        SuperbranchDecomp.isSplitOf_edgeSide_eq hSO huv hne]
      exact hI.mix _ _ (hgr.adj_of_ne huv hne) (hinP u' hu') (hinP v' hv')
  · -- one
    intro u' hu' huX
    by_cases hcn' : u'.1 = c ∨ u'.1 = n
    · exact hone u' hcn' huX
    · push Not at hcn'
      obtain ⟨huc, hun⟩ := hcn'
      have huP : u'.1 ∈ P := (Finset.mem_insert.mp hu').resolve_left hun
      have hπu := hπv u' hun
      have hnotX : (π u').1 ∉ X := by rw [hπu]; exact hX _ huP huX huc
      have hne : ∀ v' : S'.ActiveNode, S'.activeTree.Adj v' u' → π v' ≠ π u' := by
        intro v' hvu h
        rcases hinj v' u' h with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact hvu.ne h
        · exact huc (h ▸ hcN')
        · exact hun (h ▸ hnN')
      intro v₁ v₂ h₁ h₂ hn₁ hn₂
      have e₁ : hVA'.1.toSBD.edgeSide v₁ u' = hV.toSBD.edgeSide (π v₁) (π u') :=
        SuperbranchDecomp.isSplitOf_edgeSide_eq hSO h₁ (hne v₁ h₁)
      have e₂ : hVA'.1.toSBD.edgeSide v₂ u' = hV.toSBD.edgeSide (π v₂) (π u') :=
        SuperbranchDecomp.isSplitOf_edgeSide_eq hSO h₂ (hne v₂ h₂)
      rw [e₁] at hn₁
      rw [e₂] at hn₂
      have heq := hI.one (π u') (hinP u' hu') hnotX (π v₁) (π v₂)
        (hgr.adj_of_ne h₁ (hne v₁ h₁)) (hgr.adj_of_ne h₂ (hne v₂ h₂)) hn₁ hn₂
      rcases hinj v₁ v₂ heq with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact (IsContractedGraph.no_common_nbr hV'.isTree hcon.adj_uv h₁ h₂).elim
      · exact (IsContractedGraph.no_common_nbr hV'.isTree hcon.adj_uv h₂ h₁).elim
  · -- unbrP
    intro u' hu'
    by_cases hun : u' = nN'
    · rw [hun]
      exact (hI.unbrP _ hc).mono le_rfl le_rfl
        (SuperbranchDecomp.IsSplitOf.torso_verts_tC_subset hSO)
    · by_cases huc : u' = cN'
      · rw [huc]
        exact (hI.unbrP _ hc).mono le_rfl le_rfl
          (SuperbranchDecomp.IsSplitOf.torso_verts_tR_subset hSO)
      · have hb := SuperbranchDecomp.IsSplitOf.torso_verts_other hSO hun huc
        rw [show (hVA'.1.toSBD.torso u').verts = (hV.toSBD.torso (π u')).verts from hb.symm]
        exact hI.unbrP (π u') (hinP u' hu')

/-- **The invariant through a split, from the old store.** This is `UpInvX.split` with its
hypotheses on the new store turned into facts on the old one. Let `Cn` be the neighbors of `c`
along `C`, and `K = Cn ▷ 𝒯` the new side. The new separation is mixed-`k`-well-linked when `K`
is. Invariant 5 holds at the new node when at most one side toward `c` from `Cn` is not
well-linked, and when they all are in case `K̄` is not. It holds at `c` in the same way with the
other neighbors of `c` and `K`. The new adhesion has the order of `Cn` in `torso(c)`
(`IsSplitOf.adhSize_eq`). -/
theorem UpInvX.split_old {X' : Finset ℕ} (hI : UpInvX G k s S P X hVA) {cN : S.ActiveNode}
    (hc : cN.1 ∈ P) (ht : 2 ≤ S.activeTree.degree cN) (hSp : IsSplitState S S' cN.1 C mapOut)
    (hVA' : S'.ValidAdh G) (hX : ∀ x ∈ P, x ∉ X' → x ≠ cN.1 → x ∉ X)
    (hmix : G.IsMixedKWellLinked k
      (hVA.1.toSBD.expandTorso cN (C.toFinset.image (arenaEdgeNbr hVA.1 cN ht))))
    (hn : S.nodeNext ∉ X' →
      (∀ v₁ ∈ C.toFinset.image (arenaEdgeNbr hVA.1 cN ht),
        ∀ v₂ ∈ C.toFinset.image (arenaEdgeNbr hVA.1 cN ht),
        ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₁ cN) →
        ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₂ cN) → v₁ = v₂) ∧
      (¬ G.IsWellLinked (G.compl (hVA.1.toSBD.expandTorso cN
          (C.toFinset.image (arenaEdgeNbr hVA.1 cN ht)))) →
        ∀ v ∈ C.toFinset.image (arenaEdgeNbr hVA.1 cN ht),
          G.IsWellLinked (hVA.1.toSBD.edgeSide v cN)))
    (hcX : cN.1 ∉ X' →
      (∀ v₁ ∈ (hVA.1.toSBD.torso cN).compl (C.toFinset.image (arenaEdgeNbr hVA.1 cN ht)),
        ∀ v₂ ∈ (hVA.1.toSBD.torso cN).compl (C.toFinset.image (arenaEdgeNbr hVA.1 cN ht)),
        ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₁ cN) →
        ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v₂ cN) → v₁ = v₂) ∧
      (¬ G.IsWellLinked (hVA.1.toSBD.expandTorso cN
          (C.toFinset.image (arenaEdgeNbr hVA.1 cN ht))) →
        ∀ v ∈ (hVA.1.toSBD.torso cN).compl (C.toFinset.image (arenaEdgeNbr hVA.1 cN ht)),
          G.IsWellLinked (hVA.1.toSBD.edgeSide v cN)))
    (hadh : (hVA.1.toSBD.torso cN).lam (C.toFinset.image (arenaEdgeNbr hVA.1 cN ht)) ≤ 2 * k) :
    UpInvX G k s S' (insert S.nodeNext P) X' hVA' := by
  classical
  have hV := hVA.1
  obtain ⟨hV2, nN', cN', π, hnN', hcN', hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have hcN : (⟨cN.1, hSp.t_lt, hSp.t_act⟩ : S.ActiveNode) = cN := rfl
  wr_set Cn := C.toFinset.image (arenaEdgeNbr hVA.1 cN ht) with hCn
  wr_set K := hVA.1.toSBD.expandTorso cN Cn with hK
  have hSO' : SuperbranchDecomp.IsSplitOf hVA'.1.toSBD hVA.1.toSBD cN Cn nN' cN' π := hSO
  have hcon := hSO'.contracted
  have hgr := hcon.toGraph
  have hcn : cN.1 ≠ S.nodeNext := (hV.active_lt cN.1 cN.2.1 cN.2.2).ne
  have hπn : π nN' = cN := Subtype.ext (by rw [hπ nN', if_pos hnN'])
  have hπc : π cN' = cN := Subtype.ext (by rw [hπ cN', if_neg (hcN' ▸ hcn), hcN'])
  -- The new side.
  have hside : hVA'.1.toSBD.edgeSide nN' cN' = K := by
    rw [SuperbranchDecomp.isSplitOf_edgeSide_new hSO', hK]
    unfold SuperbranchDecomp.expandTorso
    exact congrArg (fun A => Finset.biUnion A fun s => hVA.1.toSBD.edgeSide s cN)
      (Finset.inter_eq_left.mpr hSO'.C_sub).symm
  have hside' : hVA'.1.toSBD.edgeSide cN' nN' = G.compl K := by
    rw [hVA'.1.toSBD.edgeSide_symm hcon.adj_uv, hside]
  -- A neighbor of `n` or `c` other than the other one keeps its side toward `c`.
  have hkeep : ∀ v' w' : S'.ActiveNode, (w' = nN' ∨ w' = cN') → S'.activeTree.Adj v' w' →
      v' ≠ nN' → v' ≠ cN' → π v' ≠ cN ∧
        hVA'.1.toSBD.edgeSide v' w' = hVA.1.toSBD.edgeSide (π v') cN := by
    intro v' w' hw hvw hvn hvc
    have hπw : π w' = cN := by rcases hw with rfl | rfl; exacts [hπn, hπc]
    have hne : π v' ≠ π w' := by
      intro h
      rcases hcon.map_inj_outside v' w' h with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact hvw.ne h
      · exact hvn h
      · exact hvc h
    refine ⟨hπw ▸ hne, ?_⟩
    rw [SuperbranchDecomp.isSplitOf_edgeSide_eq hSO' hvw hne, hπw]
  -- Two neighbors of `n` (or of `c`) other than the other end with the same image are equal.
  have hinj2 : ∀ v₁ v₂ : S'.ActiveNode, v₁ ≠ nN' → v₁ ≠ cN' → π v₁ = π v₂ → v₁ = v₂ := by
    intro v₁ v₂ h1 h2 h
    rcases hcon.map_inj_outside v₁ v₂ h with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h h1
    · exact absurd h h2
  refine hI.split hc hSp hVA' hX ?_ ?_ ?_
  · intro a b ha hb
    have hab : a = nN' := Subtype.ext (ha.trans hnN'.symm)
    have hbc : b = cN' := Subtype.ext (hb.trans hcN'.symm)
    rw [hab, hbc, hside]; exact hmix
  · intro u' hu' huX
    rcases hu' with hu' | hu'
    · -- invariant 5 at `c`
      have hu : u' = cN' := Subtype.ext (hu'.trans hcN'.symm)
      rw [hu] at huX ⊢
      obtain ⟨h1, h2⟩ := hcX (by rw [← hcN']; exact huX)
      have hmem : ∀ v' : S'.ActiveNode, S'.activeTree.Adj v' cN' → v' ≠ nN' →
          π v' ∈ (hVA.1.toSBD.torso cN).compl Cn :=
        fun v' hv hvn => hSO'.nbrs_tR v' hv.symm hvn
      intro v₁ v₂ hv₁ hv₂ hn₁ hn₂
      by_cases e₁ : v₁ = nN'
      · by_cases e₂ : v₂ = nN'
        · rw [e₁, e₂]
        · exfalso
          rw [e₁, hside] at hn₁
          obtain ⟨-, hs⟩ := hkeep v₂ cN' (Or.inr rfl) hv₂ e₂ (fun h => hv₂.ne h)
          rw [hs] at hn₂
          exact hn₂ (h2 hn₁ _ (hmem v₂ hv₂ e₂))
      · by_cases e₂ : v₂ = nN'
        · exfalso
          rw [e₂, hside] at hn₂
          obtain ⟨-, hs⟩ := hkeep v₁ cN' (Or.inr rfl) hv₁ e₁ (fun h => hv₁.ne h)
          rw [hs] at hn₁
          exact hn₁ (h2 hn₂ _ (hmem v₁ hv₁ e₁))
        · obtain ⟨-, hs₁⟩ := hkeep v₁ cN' (Or.inr rfl) hv₁ e₁ (fun h => hv₁.ne h)
          obtain ⟨-, hs₂⟩ := hkeep v₂ cN' (Or.inr rfl) hv₂ e₂ (fun h => hv₂.ne h)
          rw [hs₁] at hn₁
          rw [hs₂] at hn₂
          exact hinj2 v₁ v₂ e₁ (fun h => hv₁.ne h)
            (h1 _ (hmem v₁ hv₁ e₁) _ (hmem v₂ hv₂ e₂) hn₁ hn₂)
    · -- invariant 5 at the new node
      have hu : u' = nN' := Subtype.ext (hu'.trans hnN'.symm)
      rw [hu] at huX ⊢
      obtain ⟨h1, h2⟩ := hn (by rw [← hnN']; exact huX)
      have hmem : ∀ v' : S'.ActiveNode, S'.activeTree.Adj v' nN' → v' ≠ cN' → π v' ∈ Cn :=
        fun v' hv hvc => hSO'.nbrs_tC v' hv.symm hvc
      intro v₁ v₂ hv₁ hv₂ hn₁ hn₂
      by_cases e₁ : v₁ = cN'
      · by_cases e₂ : v₂ = cN'
        · rw [e₁, e₂]
        · exfalso
          rw [e₁, hside'] at hn₁
          obtain ⟨-, hs⟩ := hkeep v₂ nN' (Or.inl rfl) hv₂ (fun h => hv₂.ne h) e₂
          rw [hs] at hn₂
          exact hn₂ (h2 hn₁ _ (hmem v₂ hv₂ e₂))
      · by_cases e₂ : v₂ = cN'
        · exfalso
          rw [e₂, hside'] at hn₂
          obtain ⟨-, hs⟩ := hkeep v₁ nN' (Or.inl rfl) hv₁ (fun h => hv₁.ne h) e₁
          rw [hs] at hn₁
          exact hn₁ (h2 hn₂ _ (hmem v₁ hv₁ e₁))
        · obtain ⟨-, hs₁⟩ := hkeep v₁ nN' (Or.inl rfl) hv₁ (fun h => hv₁.ne h) e₁
          obtain ⟨-, hs₂⟩ := hkeep v₂ nN' (Or.inl rfl) hv₂ (fun h => hv₂.ne h) e₂
          rw [hs₁] at hn₁
          rw [hs₂] at hn₂
          exact hinj2 v₁ v₂ (fun h => hv₁.ne h) e₁
            (h1 _ (hmem v₁ hv₁ e₁) _ (hmem v₂ hv₂ e₂) hn₁ hn₂)
  · rw [hSO'.adhSize_eq]
    exact max_le hI.adh hadh

end Split

end SBDState

end MinorDecomp
