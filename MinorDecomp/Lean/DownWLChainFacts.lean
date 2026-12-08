module

public import MinorDecomp.Lean.DownWLNum
public import MinorDecomp.Lean.DownWLChain
public import MinorDecomp.Lean.DownWLKidsInv
import MinorDecomp.Lean.SBDContractValid
import MinorDecomp.Lean.SBDSplitValid
import MinorDecomp.Wram.FastArithHook

/-!
# Chains of contractions and of splits, by node numbers (Lemma 9.9)

At a node `y`, the loop of Lemma 9.9 first contracts into `y` the children `c` of `y` with
`ps[c] = 1` (Case 2, a `ContractChain`), then splits `y` by the parts of size at least two of
Lemma 9.6 (Case 3, a `SplitChain`). This file follows the sides towards the parents and the torsos
along both chains.

* Along the contractions (`ContractChain.facts`): the contracted children leave the tree; every
  other node keeps its side towards its parent, and a node whose parent was contracted gets `y` as
  its parent; the torsos of the nodes other than `y` stay, and the torso of `y` gets the vertices
  of the torsos of the contracted children (`ContractChain.bagOf_y`).
* Along the splits (`SplitChain.facts`): every old node other than the root keeps its side
  towards its parent, the new node of the `i`-th part `C` has as its side the union of the sides
  of the children of `y` along `C`, and every torso lies in an old one.
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ}

/-! ## A contraction of a child into its parent -/

section Contract

variable {S S' : SBDState} {y h : ℕ}

/-- A half-edge of an active node lies below `2 · teNext`. -/
lemma Valid.half_lt (hV : S.Valid G) {x : ℕ} (hx : x < S.capN) (hxa : S.nActive.getD x 0 = 1)
    {h : ℕ} (hh : h ∈ S.nodeHalfEdges x) : h < 2 * S.teNext := by
  obtain ⟨⟨hact, hpar⟩, -⟩ := ((hV.node_dll x hx hxa).2.2.1 h).mp hh
  have := hact.2.1
  wr_omega

/-- What a chain of contractions into `y` of the nodes `K` does, for the invariant of
Lemma 9.9. -/
structure ChainOut (G : HGraph ℕ ℕ) (S S' : SBDState) (y : ℕ) (K : List ℕ) : Prop where
  validAdh : S'.ValidAdh G
  root_eq : S'.root = S.root
  nodeNext_eq : S'.nodeNext = S.nodeNext
  capN_eq : S'.capN = S.capN
  y_act : S'.nActive.getD y 0 = 1
  y_leaf : S'.nIsLeaf.getD y 0 = 0
  /-- Every node of `S'` is a node of `S` outside `K`. -/
  act_back : ∀ x, S'.nActive.getD x 0 = 1 → S.nActive.getD x 0 = 1 ∧ x ∉ K
  /-- Every node of `S` outside `K` stays, with its kind. -/
  keep : ∀ x, S.nActive.getD x 0 = 1 → x ∉ K →
    S'.nActive.getD x 0 = 1 ∧ S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0
  /-- The nodes other than `y` keep their torsos. -/
  keep_other : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ∉ K → x ≠ y →
    bagOf G S' x = bagOf G S x ∧ multOf G S' x = multOf G S x ∧
      S'.nDeg.getD x 0 = S.nDeg.getD x 0 ∧ S'.nSize.getD x 0 = S.nSize.getD x 0
  /-- The nodes other than the root keep their sides towards their parents, and a node whose
  parent was contracted gets `y` as its parent. -/
  keep_side : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ∉ K → x ≠ S.root →
    downSide G S' x = downSide G S x ∧
      S'.parNode x = if S.parNode x ∈ K then y else S.parNode x
  /-- The torso of `y` gets the vertices of the torsos of the contracted nodes. -/
  bag_y : bagOf G S' y = bagOf G S y ∪ K.toFinset.biUnion (bagOf G S)
  adhSize_le : ∀ (hV : S.Valid G) (hV' : S'.Valid G), hV'.toSBD.adhSize ≤ hV.toSBD.adhSize

/-- An empty chain. -/
lemma ChainOut.nil (hVA : S.ValidAdh G) (hya : S.nActive.getD y 0 = 1)
    (hyl : S.nIsLeaf.getD y 0 = 0) : ChainOut G S S y [] := by
  refine ⟨hVA, rfl, rfl, rfl, hya, hyl, fun x hx => ⟨hx, by simp⟩, fun x hx _ => ⟨hx, rfl⟩,
    fun x _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun x _ _ _ _ => ⟨rfl, by simp⟩, by simp,
    fun _ _ => le_rfl⟩

/-- The hypotheses on the half-edges of a chain of contractions into `y`: each is a half-edge of
`y` other than the parent edge of `y`, towards an internal node, and the other ends are
distinct. -/
structure KidsOk (S : SBDState) (y : ℕ) (hs : List ℕ) : Prop where
  mem : ∀ h ∈ hs, h ∈ S.nodeHalfEdges y
  par : ∀ h ∈ hs, S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0
  leaf : ∀ h ∈ hs, S.nIsLeaf.getD (S.kidOf h) 0 = 0
  nodup : (hs.map S.kidOf).Nodup

/-- **A chain of contractions into `y`.** -/
theorem ContractChain.facts {hs : List ℕ} (hc : ContractChain G S y hs S') (hVA : S.ValidAdh G)
    (hy : y < S.capN) (hya : S.nActive.getD y 0 = 1) (hyl : S.nIsLeaf.getD y 0 = 0)
    (hok : KidsOk S y hs) : ChainOut G S S' y (hs.map S.kidOf) := by
  induction hc with
  | nil S y => exact ChainOut.nil hVA hya hyl
  | @cons S S₁ S' y h hs hC hVA₁ rest ih =>
    have hV := hVA.1
    have hh : h ∈ S.nodeHalfEdges y := hok.mem h (List.mem_cons_self ..)
    have hpe : S.hEdge.getD h 0 ≠ S.nParEdge.getD y 0 := hok.par h (List.mem_cons_self ..)
    have hul : S.nIsLeaf.getD (S.kidOf h) 0 = 0 := hok.leaf h (List.mem_cons_self ..)
    obtain ⟨hch, hpar⟩ := hV.child_of_half ⟨y, hy, hya⟩ hh hpe
    wr_set u := S.kidOf h with hu_def
    have hC' : IsContractedState S S₁ (S.hEdge.getD h 0) u y := hC
    have hte : S.hEdge.getD h 0 = S.nParEdge.getD u 0 := hpar.symm
    have huy : u ≠ y := by
      intro e
      obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec ⟨u, hch.1, hch.2.1⟩ hch.2.2.1
      apply hadj.ne
      apply Subtype.ext
      change u = p.1
      exact e.trans (hp.trans hch.2.2.2).symm
    have hur : u ≠ S.root := hch.2.2.1
    have hur' : S.root ≠ u := fun e => hur e.symm
    have hnd := hok.nodup
    rw [List.map_cons, List.nodup_cons] at hnd
    -- The other half-edges stay, with the same other ends.
    have hkeep : ∀ h' ∈ hs, h' ∈ S₁.nodeHalfEdges y ∧ S₁.kidOf h' = S.kidOf h' ∧
        S.kidOf h' ≠ y := by
      intro h' hh'
      have hne : S.kidOf h' ≠ u := fun e => hnd.1 (List.mem_map.mpr ⟨h', hh', e⟩)
      obtain ⟨k1, -, k3, k4⟩ := hC'.kid_keep hV hy hya (hok.mem h' (List.mem_cons_of_mem _ hh'))
        hne
      exact ⟨k1, k3, k4⟩
    have hmap : hs.map S₁.kidOf = hs.map S.kidOf :=
      List.map_congr_left fun h' hh' => (hkeep h' hh').2.1
    have hy₁ : y < S₁.capN := by rw [hC'.capN_eq]; exact hy
    have hya₁ : S₁.nActive.getD y 0 = 1 := by rw [hC'.nActive_other y huy.symm]; exact hya
    have hyl₁ : S₁.nIsLeaf.getD y 0 = 0 := by rw [hC'.nIsLeaf_eq y huy.symm]; exact hyl
    have hpy₁ : S₁.nParEdge.getD y 0 = S.nParEdge.getD y 0 := by
      rw [hC'.par_v, if_neg hur', if_neg (fun e => hpe e.symm)]
    have hok₁ : KidsOk S₁ y hs := by
      refine ⟨fun h' hh' => (hkeep h' hh').1, fun h' hh' => ?_, fun h' hh' => ?_, ?_⟩
      · have hlt := hV.half_lt hy hya (hok.mem h' (List.mem_cons_of_mem _ hh'))
        rw [hC'.hEdge_eq h' hlt, hpy₁]
        exact hok.par h' (List.mem_cons_of_mem _ hh')
      · rw [(hkeep h' hh').2.1]
        have hne : S.kidOf h' ≠ u := fun e => hnd.1 (List.mem_map.mpr ⟨h', hh', e⟩)
        rw [hC'.nIsLeaf_eq _ hne]
        exact hok.leaf h' (List.mem_cons_of_mem _ hh')
      · rw [hmap]; exact hnd.2
    have IH := ih hVA₁ hy₁ hya₁ hyl₁ hok₁
    rw [hmap] at IH
    obtain ⟨hV₁, vN₁, π, -, -, -, hCO⟩ := isContractedState_valid hVA hC' hul hyl
    -- The kids other than `u` are not `y`, and are nodes of `S` other than `u`.
    have hKy : y ∉ hs.map S.kidOf := by
      intro hm
      obtain ⟨h', hh', e⟩ := List.mem_map.mp hm
      exact (hkeep h' hh').2.2 e
    rw [List.map_cons]
    refine ⟨IH.validAdh, IH.root_eq.trans ?_, IH.nodeNext_eq.trans hC'.nodeNext_eq,
      IH.capN_eq.trans hC'.capN_eq, IH.y_act, IH.y_leaf, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hC'.root_eq, if_neg hur']
    · intro x hx
      obtain ⟨h1, h2⟩ := IH.act_back x hx
      have hxu : x ≠ u := fun e => by rw [e, hC'.nActive_u] at h1; exact absurd h1 (by wr_omega)
      refine ⟨(hC'.nActive_other x hxu).symm.trans h1, ?_⟩
      rw [List.mem_cons, not_or]; exact ⟨hxu, h2⟩
    · intro x hx hxK
      rw [List.mem_cons, not_or] at hxK
      have h1 : S₁.nActive.getD x 0 = 1 := (hC'.nActive_other x hxK.1).trans hx
      obtain ⟨k1, k2⟩ := IH.keep x h1 hxK.2
      exact ⟨k1, k2.trans (hC'.nIsLeaf_eq x hxK.1)⟩
    · intro x hxc hx hxK hxy
      rw [List.mem_cons, not_or] at hxK
      have h1 : S₁.nActive.getD x 0 = 1 := (hC'.nActive_other x hxK.1).trans hx
      have hxc₁ : x < S₁.capN := by rw [hC'.capN_eq]; exact hxc
      obtain ⟨k1, k2, k3, k4⟩ := IH.keep_other x hxc₁ h1 hxK.2 hxy
      obtain ⟨b1, b2⟩ := hC'.bagOf_other hVA hul hyl ⟨x, hxc, hx⟩ hxK.1 hxy
      exact ⟨k1.trans b1, k2.trans b2, k3.trans (hC'.nDeg_other x hxK.1 hxy),
        k4.trans (hC'.nSize_other x hxK.1 hxy)⟩
    · intro x hxc hx hxK hxr
      rw [List.mem_cons, not_or] at hxK
      have h1 : S₁.nActive.getD x 0 = 1 := (hC'.nActive_other x hxK.1).trans hx
      have hxc₁ : x < S₁.capN := by rw [hC'.capN_eq]; exact hxc
      have hxr₁ : x ≠ S₁.root := by rw [hC'.root_eq, if_neg hur']; exact hxr
      obtain ⟨k1, k2⟩ := IH.keep_side x hxc₁ h1 hxK.2 hxr₁
      have d1 := hC'.downSide_eq hVA hul hyl hte hur ⟨x, hxc, hx⟩ hxK.1 hxr
      have p1 := hC'.parNode_eq hV hte hur ⟨x, hxc, hx⟩ hxK.1 hxr
      refine ⟨k1.trans d1, ?_⟩
      rw [k2, p1]
      unfold cMap
      by_cases hpu : S.parNode x = u
      · rw [if_pos hpu, if_neg hKy, if_pos (List.mem_cons.mpr (Or.inl hpu))]
      · rw [if_neg hpu]
        by_cases hm : S.parNode x ∈ hs.map S.kidOf
        · rw [if_pos hm, if_pos (List.mem_cons_of_mem _ hm)]
        · rw [if_neg hm, if_neg (fun h' => (List.mem_cons.mp h').elim hpu hm)]
    · rw [IH.bag_y, hC'.bagOf_v hVA hul hyl]
      have hb : ∀ c ∈ (hs.map S.kidOf).toFinset, bagOf G S₁ c = bagOf G S c := by
        intro c hcm
        obtain ⟨h', hh', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcm)
        have hne : S.kidOf h' ≠ u := fun e => hnd.1 (List.mem_map.mpr ⟨h', hh', e⟩)
        obtain ⟨hch', -⟩ := hV.child_of_half ⟨y, hy, hya⟩
          (hok.mem h' (List.mem_cons_of_mem _ hh')) (hok.par h' (List.mem_cons_of_mem _ hh'))
        exact (hC'.bagOf_other hVA hul hyl ⟨_, hch'.1, hch'.2.1⟩ hne (hkeep h' hh').2.2).1
      rw [Finset.biUnion_congr rfl hb, List.toFinset_cons, Finset.biUnion_insert]
      ext a
      simp only [Finset.mem_union]
      tauto
    · intro hV0 hV'
      exact (IH.adhSize_le hV₁ hV').trans hCO.adhSize_le

end Contract

/-! ## A chain of splits of one node -/

section Split

variable {Sa Sb : SBDState} {t : ℕ}

/-- **A split keeps the other hyperedges below the parent.** Across a split of `t` by hyperedges
`C` below the parent of `t`, a hyperedge of the arena of `t` below the parent and outside `C`
stays in the arena of `t` below the parent. -/
theorem _root_.MinorDecomp.IsSplitState.childArena_keep {S S' : SBDState} {C mapOut : List ℕ}
    (hV : S.Valid G) (hSp : IsSplitState S S' t C mapOut)
    (hCa : ∀ e ∈ C, e ∈ S.childArena t) {e : ℕ} (he : e ∈ S.childArena t) (heC : e ∉ C) :
    e ∈ S'.childArena t := by
  let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
  have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
  have hCp : ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0 := by
    intro e he
    obtain ⟨h, -, hpe, -, he'⟩ := hV.mem_childArena tN ht (hCa e he)
    rw [he']; exact hpe
  obtain ⟨h, hh, hpe, hhe, -⟩ := hV.mem_childArena tN ht he
  have hlt := hV.half_lt hSp.t_lt hSp.t_act hh
  have hh' : h ∈ S'.nodeHalfEdges t :=
    (hSp.dll_t.2 h).mpr (Or.inr ⟨hh, by rw [hhe]; exact heC⟩)
  have hE : S'.hEdge.getD h 0 = S.hEdge.getD h 0 := hSp.hEdge_old h hlt
  have hP : S'.nParEdge.getD t 0 = S.nParEdge.getD t 0 := hSp.nParEdge_eq hV hCp tN
  have hT : S'.hTorsoE.getD h 0 = S.hTorsoE.getD h 0 :=
    hSp.arena_t_old_preserved h hh (by rw [hhe]; exact heC)
  unfold childArena dwSel
  refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨hh', ?_⟩, by rw [hT, hhe]⟩
  rw [hE, hP]
  simpa using hpe

/-- What a chain of splits of `t` by the parts `Cs` does, for the invariant of Lemma 9.9. The
new nodes are numbered `Sa.nodeNext + i` for the parts `i`. -/
structure SplitOut (G : HGraph ℕ ℕ) (Sa Sb : SBDState) (t : ℕ) (Cs : List (List ℕ)) :
    Prop where
  validAdh : Sb.ValidAdh G
  root_eq : Sb.root = Sa.root
  capN_eq : Sb.capN = Sa.capN
  nodeNext_eq : Sb.nodeNext = Sa.nodeNext + Cs.length
  /-- Every node of `Sb` is a node of `Sa` or a new node. -/
  act_back : ∀ x, Sb.nActive.getD x 0 = 1 →
    Sa.nActive.getD x 0 = 1 ∨ ∃ i < Cs.length, x = Sa.nodeNext + i
  /-- Every node of `Sa` stays, with its kind. -/
  keep : ∀ x, Sa.nActive.getD x 0 = 1 →
    Sb.nActive.getD x 0 = 1 ∧ Sb.nIsLeaf.getD x 0 = Sa.nIsLeaf.getD x 0
  /-- The old nodes other than `t` keep their torsos. -/
  keep_other : ∀ x < Sa.capN, Sa.nActive.getD x 0 = 1 → x ≠ t →
    bagOf G Sb x = bagOf G Sa x ∧ multOf G Sb x = multOf G Sa x ∧
      Sb.nDeg.getD x 0 = Sa.nDeg.getD x 0 ∧ Sb.nSize.getD x 0 = Sa.nSize.getD x 0
  /-- The old nodes other than the root keep their sides towards their parents, and the ones
  whose parent is not `t` keep their parent. -/
  keep_side : ∀ x < Sa.capN, Sa.nActive.getD x 0 = 1 → x ≠ Sa.root →
    downSide G Sb x = downSide G Sa x ∧ (Sa.parNode x ≠ t → Sb.parNode x = Sa.parNode x)
  /-- The parent of an old node other than the root is its old parent or a new node. -/
  par_new_or : ∀ x < Sa.capN, Sa.nActive.getD x 0 = 1 → x ≠ Sa.root →
    Sa.nodeNext ≤ Sb.parNode x ∨ Sb.parNode x = Sa.parNode x
  /-- The new node of the part `C` is internal, and its side is the union of the sides of the
  children of `t` along `C`. -/
  new_side : ∀ i < Cs.length,
    Sb.nActive.getD (Sa.nodeNext + i) 0 = 1 ∧ Sb.nIsLeaf.getD (Sa.nodeNext + i) 0 = 0 ∧
      downSide G Sb (Sa.nodeNext + i) =
        (Cs.getD i []).toFinset.biUnion fun e => downSide G Sa (Sa.nbrOf e)
  new_bag : ∀ i < Cs.length, bagOf G Sb (Sa.nodeNext + i) ⊆ bagOf G Sa t
  bag_t : bagOf G Sb t ⊆ bagOf G Sa t
  nDeg_t : Sb.nDeg.getD t 0 + (Cs.map List.length).sum = Sa.nDeg.getD t 0 + Cs.length

/-- **A chain of splits of `t`** by disjoint parts of hyperedges of the arena of `t` below its
parent. -/
theorem _root_.MinorDecomp.SplitChain.facts {Cs : List (List ℕ)} (hc : SplitChain G Sa t Cs Sb)
    (hVA : Sa.ValidAdh G) (hsub : ∀ C ∈ Cs, ∀ e ∈ C, e ∈ Sa.childArena t)
    (hnd : Cs.flatten.Nodup) : SplitOut G Sa Sb t Cs := by
  induction hc with
  | nil S t =>
    refine ⟨hVA, rfl, rfl, by simp, fun x hx => Or.inl hx, fun x hx => ⟨hx, rfl⟩,
      fun x _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun x _ _ _ => ⟨rfl, fun _ => rfl⟩,
      fun x _ _ _ => Or.inr rfl, fun i hi => by simp at hi, fun i hi => by simp at hi, le_rfl, by simp⟩
  | @cons S S₁ S' t C Cs mapOut hSp hVA₁ rest ih =>
    have hV := hVA.1
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hCa : ∀ e ∈ C, e ∈ S.childArena t := hsub C (List.mem_cons_self ..)
    let tN : S.ActiveNode := ⟨t, hSp.t_lt, hSp.t_act⟩
    have ht : 2 ≤ S.activeTree.degree tN := hV.two_le_degree' tN hSp.t_int
    have hCp : ∀ e ∈ C, S.hEdge.getD (S.eToH.getD e 0) 0 ≠ S.nParEdge.getD t 0 := by
      intro e he
      obtain ⟨h, -, hpe, -, he'⟩ := hV.mem_childArena tN ht (hCa e he)
      rw [he']; exact hpe
    -- The later parts avoid `C`, so they stay below the parent of `t`.
    have hnotC : ∀ C' ∈ Cs, ∀ e ∈ C', e ∉ C := by
      intro C' hC' e he heC
      exact hnd.2.2 e heC e (List.mem_flatten.mpr ⟨C', hC', he⟩) rfl
    have hsub₁ : ∀ C' ∈ Cs, ∀ e ∈ C', e ∈ S₁.childArena t := fun C' hC' e he =>
      hSp.childArena_keep hV hCa (hsub C' (List.mem_cons_of_mem _ hC') e he) (hnotC C' hC' e he)
    have IH := ih hVA₁ hsub₁ hnd.2.1
    have hn := hSp.nodeNext_eq
    have hroot₁ : S₁.root = S.root := hSp.root_eq
    have hrootN : S.root ≠ S.nodeNext := (hV.root_lt).ne
    -- Old nodes are below `S.nodeNext`.
    have hold : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.nodeNext :=
      fun x hx hxa => (hV.active_lt x hx hxa).ne
    have hact₁ : ∀ x < S.capN, S.nActive.getD x 0 = 1 → S₁.nActive.getD x 0 = 1 :=
      fun x hx hxa => (hSp.nActive_other x (hold x hx hxa)).trans hxa
    have hcap₁ : S₁.capN = S.capN := hSp.capN_eq
    -- The new node of `C`.
    have hn0a : S₁.nActive.getD S.nodeNext 0 = 1 := hSp.nActive_tC
    have hn0c : S.nodeNext < S₁.capN := by
      have := hV.nodeNext_le; have := hSp.nodeNext_eq; have := hVA₁.1.nodeNext_le
      rw [hcap₁]; wr_omega
    have hn0r : S.nodeNext ≠ S₁.root := by rw [hroot₁]; exact hrootN.symm
    have htn : t ≠ S.nodeNext := hold t hSp.t_lt hSp.t_act
    refine ⟨IH.validAdh, IH.root_eq.trans hroot₁, IH.capN_eq.trans hcap₁, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, IH.bag_t.trans (hSp.bagOf_t_subset hVA), ?_⟩
    · rw [IH.nodeNext_eq, hn, List.length_cons]; wr_omega
    · intro x hx
      rcases IH.act_back x hx with h1 | ⟨i, hi, rfl⟩
      · by_cases hxn : x = S.nodeNext
        · exact Or.inr ⟨0, by simp, by rw [hxn]; simp⟩
        · exact Or.inl ((hSp.nActive_other x hxn).symm.trans h1)
      · exact Or.inr ⟨i + 1, by simp; wr_omega, by rw [hn]; wr_omega⟩
    · intro x hx
      by_cases hxn : x = S.nodeNext
      · have := hV.active_lt
        rw [hxn] at hx
        have hc : S.nodeNext < S.capN := by
          by_contra hlt
          have : S.nActive.length ≤ S.nodeNext := by
            rw [hV.len_nActive]; wr_omega
          rw [List.getD_eq_default _ _ this] at hx; wr_omega
        exact absurd rfl (hold _ hc hx)
      · obtain ⟨k1, k2⟩ := IH.keep x ((hSp.nActive_other x hxn).trans hx)
        exact ⟨k1, k2.trans (hSp.nIsLeaf_other x hxn)⟩
    · intro x hxc hx hxt
      have hxn := hold x hxc hx
      obtain ⟨k1, k2, k3, k4⟩ := IH.keep_other x (by rw [hcap₁]; exact hxc) (hact₁ x hxc hx) hxt
      obtain ⟨b1, b2⟩ := hSp.bagOf_other hVA ⟨x, by rw [hcap₁]; exact hxc, hact₁ x hxc hx⟩ hxt hxn
      exact ⟨k1.trans b1, k2.trans b2, k3.trans (hSp.nDeg_other x hxt hxn),
        k4.trans (hSp.nSize_other x hxt hxn)⟩
    · intro x hxc hx hxr
      have hxr₁ : x ≠ S₁.root := by rw [hroot₁]; exact hxr
      obtain ⟨k1, k2⟩ := IH.keep_side x (by rw [hcap₁]; exact hxc) (hact₁ x hxc hx) hxr₁
      refine ⟨k1.trans (hSp.downSide_eq hVA hCp ⟨x, hxc, hx⟩ hxr), fun hpt => ?_⟩
      have hpm := hSp.parNode_map hV hCp ⟨x, hxc, hx⟩ hxr
      have hp₁ : S₁.parNode x = S.parNode x := by
        by_cases hpn : S₁.parNode x = S.nodeNext
        · rw [hpn] at hpm; unfold sMap at hpm; rw [if_pos rfl] at hpm
          exact absurd hpm.symm hpt
        · rw [← hpm, sMap_of_ne hpn]
      rw [← hp₁] at hpt ⊢
      exact k2 hpt
    · intro x hxc hx hxr
      have hxr₁ : x ≠ S₁.root := by rw [hroot₁]; exact hxr
      have hpm := hSp.parNode_map hV hCp ⟨x, hxc, hx⟩ hxr
      have hn₁ := hSp.nodeNext_eq
      rcases IH.par_new_or x (by rw [hcap₁]; exact hxc) (hact₁ x hxc hx) hxr₁ with h | h
      · left; wr_omega
      · by_cases hpn : S₁.parNode x = S.nodeNext
        · left; rw [h, hpn]
        · right; rw [h, ← hpm, sMap_of_ne hpn]
    · intro i hi
      rcases i with _ | i
      · -- The node of `C`, made by the first split.
        have hd := hSp.downSide_new hVA hCa
        obtain ⟨k1, k2⟩ := IH.keep _ hn0a
        obtain ⟨d1, -⟩ := IH.keep_side _ hn0c hn0a hn0r
        refine ⟨by simpa using k1, by rw [Nat.add_zero, k2]; exact hSp.nIsLeaf_tC, ?_⟩
        simp only [Nat.add_zero, List.getD_cons_zero]
        exact d1.trans hd
      · -- A node made by a later split.
        have hi' : i < Cs.length := by simp at hi; wr_omega
        obtain ⟨k1, k2, k3⟩ := IH.new_side i hi'
        have he : S.nodeNext + (i + 1) = S₁.nodeNext + i := by rw [hn]; wr_omega
        rw [he]
        refine ⟨k1, k2, ?_⟩
        rw [k3, List.getD_cons_succ]
        refine Finset.biUnion_congr rfl fun e he' => ?_
        have he1 : e ∈ Cs.getD i [] := List.mem_toFinset.mp he'
        have hCi : Cs.getD i [] ∈ Cs := by
          rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
        have heA : e ∈ S.childArena t := hsub _ (List.mem_cons_of_mem _ hCi) e he1
        have heC : e ∉ C := hnotC _ hCi e he1
        have heT : e ∈ S.torsoEdgeSet t := by
          have := (hV.mem_childArena tN ht heA)
          obtain ⟨h, hh, -, hhe, -⟩ := this
          unfold torsoEdgeSet
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨h, hh, hhe⟩
        obtain ⟨-, hnb, -⟩ := hSp.unsplit_side hVA heT heC
        rw [hnb]
        have hch := hV.nbrOf_child tN ht heA
        exact hSp.downSide_eq hVA hCp ⟨_, hch.1, hch.2.1⟩ hch.2.2.1
    · intro i hi
      rcases i with _ | i
      · have hb := hSp.bagOf_new_subset hVA
        have := (IH.keep_other _ hn0c hn0a htn.symm).1
        simp only [Nat.add_zero]
        rw [this]; exact hb
      · have hi' : i < Cs.length := by simp at hi; wr_omega
        have he : S.nodeNext + (i + 1) = S₁.nodeNext + i := by rw [hn]; wr_omega
        rw [he]
        exact (IH.new_bag i hi').trans (hSp.bagOf_t_subset hVA)
    · have h1 := IH.nDeg_t
      have h2 := hSp.nDeg_t
      have h3 := hSp.C_compl_ge2
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      wr_omega

end Split

end SBDState

end MinorDecomp
