module

public import MinorDecomp.Lean.DownWLInv
public import MinorDecomp.Lean.DownSicBag

/-!
# The invariant of the loop of Lemma 9.2

The loop of Lemma 9.2 (`lem:algdownwlsemicon`) takes the nodes `q[n - 1], …, q[0]` of a top-down
order `q` of the start store `S₀`, so each node comes after all its children. It keeps the prefix
`P` of the paper as in Lemma 9.9 (`InP`): the internal nodes not reached yet, and a set `P_s` of
nodes kept as the flags `ps[x] = 1`.

At its turn, an internal node `y = q[i]` first takes in its children in `P_s` by contractions.
If `y` is not the root, the hyperedges of its torso below the parent are then grouped into the
parts `𝒞` of Korhonen's proof: unions of internal components with the same boundary. With one
part, the side of `y` towards its parent is semi-internally connected and `y` leaves `P`. With two
or more parts, `y` is split by the parts of size at least two, the new nodes have semi-internally
connected sides, and `y` goes to `P_s`.

Korhonen contracts the node `t'` that stays into its parent `p` right after the split. Here the
contraction waits for the turn of `p`, where it is one of the contractions into `p`. This gives the
same decomposition, since the nodes reached in between are not `t'` or `p`. A node `x` of `P_s`
keeps `V(x) ⊆ adh(x, parent(x))` (`ScPsNode`), so the contraction does not change the torso of
the parent.

* `ScInv.init`, `ScInv.leaf`, `ScInv.case2`: the start, the turn of a leaf, and the contractions;
* `ScMid.one` and `ScMid.split`: one part, and two or more parts;
* `ScMid.atRoot`: after the contractions at the root, the decomposition is downwards
  semi-internally connected and `(2k, k)`-unbreakable, with adhesion size at most `2k` and an
  internal root (`ScOut`).
-/

public section

namespace MinorDecomp

namespace SBDState

variable {G : HGraph ℕ ℕ}

/-- The input of Lemma 9.2 by node numbers: a valid store `S₀` with adhesion size at most `2k`
and an internal root, a top-down order `q` of its nodes, and `(2k, k)`-unbreakable torsos. -/
structure ScPre (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) : Prop where
  k_pos : 1 ≤ k
  va : S0.ValidAdh G
  adh : ∀ hV : S0.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root_int : S0.nIsLeaf.getD S0.root 0 = 0
  top : S0.IsTopOrder q
  unbr : ∀ x < S0.capN, S0.nActive.getD x 0 = 1 → S0.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S0 x)

/-- The facts shared by `ScInv` and `ScMid`, for the store `S`, the flags `ps`, and the prefix
`P` given by `InP S0 q j ps`. -/
structure ScCommon (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ)
    (S : SBDState) (ps : List ℕ) : Prop where
  va : S.ValidAdh G
  adh : ∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k
  root : S.root = S0.root
  capN : S.capN = S0.capN
  nodeNext : S0.nodeNext ≤ S.nodeNext
  ps_len : ps.length = S0.capN
  /-- The nodes of `P_s` are internal nodes of `S₀` already reached. -/
  ps_mem : ∀ x, ps.getD x 0 = 1 → x ∈ q ∧ x ∉ q.take j ∧ S0.nIsLeaf.getD x 0 = 0
  /-- Every node outside `P`, other than the root, has a semi-internally connected side towards
  its parent (the first invariant of the paper). -/
  sic : ∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.root → ¬ InP S0 q j ps x →
    G.IsSemiInternallyConnected (downSide G S x)
  /-- The second invariant of the paper. -/
  unbr : ∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 →
    G.IsUnbreakableSet (2 * k) k (bagOf G S x)

/-- The facts on a node `x` of `P_s`, with its parent among the nodes `m` not reached yet: its
torso has at most `2^{2k} + 1` hyperedges and lies in the adhesion towards the parent, and its
children are outside `P`. -/
@[expose] def ScPsNode (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j m : ℕ)
    (S : SBDState) (ps : List ℕ) (x : ℕ) : Prop :=
  S.nIsLeaf.getD x 0 = 0 ∧ x ≠ S.root ∧ S.nDeg.getD x 0 ≤ 2 ^ (2 * k) + 1 ∧
    bagOf G S x ⊆ G.bd (downSide G S x) ∧ S.parNode x ∈ q.take m ∧
    ∀ c, S.IsChild x c → ¬ InP S0 q j ps c

/-- **The invariant before the turn `j - 1`.** The nodes `q[0], …, q[j - 1]` are not reached
yet. -/
structure ScInv (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (j : ℕ) (S : SBDState)
    (ps : List ℕ) : Prop extends ScCommon G k S0 q j S ps where
  unr : ∀ x ∈ q.take j, Unreached G S0 S x
  ps_node : ∀ x < S.capN, S.nActive.getD x 0 = 1 → ps.getD x 0 = 1 →
    ScPsNode G k S0 q j j S ps x

/-- **The invariant after the contractions of the turn `i`**, of the node `y = q[i]`: `y` has no
children in `P`. -/
structure ScMid (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (q : List ℕ) (i : ℕ) (S : SBDState)
    (ps : List ℕ) : Prop extends ScCommon G k S0 q (i + 1) S ps where
  unr : ∀ x ∈ q.take i, Unreached G S0 S x
  y_act : S.nActive.getD (q.getD i 0) 0 = 1
  y_leaf : S.nIsLeaf.getD (q.getD i 0) 0 = 0
  y_side : q.getD i 0 ≠ S0.root → downSide G S (q.getD i 0) = downSide G S0 (q.getD i 0) ∧
    S.parNode (q.getD i 0) = S0.parNode (q.getD i 0)
  y_kids : ∀ c, S.IsChild (q.getD i 0) c → ¬ InP S0 q (i + 1) ps c
  ps_node : ∀ x < S.capN, S.nActive.getD x 0 = 1 → ps.getD x 0 = 1 →
    ScPsNode G k S0 q (i + 1) i S ps x

/-- **The output of Lemma 9.2 by node numbers**: the store is downwards semi-internally
connected, its torsos are `(2k, k)`-unbreakable, its adhesions have size at most `2k`, and its
root is still internal. -/
@[expose] def ScOut (G : HGraph ℕ ℕ) (k : ℕ) (S : SBDState) : Prop :=
  S.ValidAdh G ∧ (∀ hV : S.Valid G, hV.toSBD.adhSize ≤ 2 * k) ∧
    (∀ x < S.capN, S.nActive.getD x 0 = 1 → x ≠ S.root →
      G.IsSemiInternallyConnected (downSide G S x)) ∧
    (∀ x < S.capN, S.nActive.getD x 0 = 1 → S.nIsLeaf.getD x 0 = 0 →
      G.IsUnbreakableSet (2 * k) k (bagOf G S x)) ∧
    S.nIsLeaf.getD S.root 0 = 0

/-! ## The start and the turn of a leaf -/

variable {S : SBDState}

/-- A single hyperedge is semi-internally connected: its only internal component is itself. -/
lemma isSemiInternallyConnected_singleton (H : HGraph ℕ ℕ) (e : ℕ) :
    H.IsSemiInternallyConnected {e} := by
  rintro C ⟨hCA, -, hmax⟩
  rw [← hmax {e} Finset.Subset.rfl hCA (H.isInternallyConnected_singleton e)]

/-- **The side of a leaf is semi-internally connected**: it is a single hyperedge. -/
theorem downSide_leaf_sic (hV : S.Valid G) (x : S.ActiveNode) (hxr : x.1 ≠ S.root)
    (hxl : S.nIsLeaf.getD x.1 0 ≠ 0) : G.IsSemiInternallyConnected (downSide G S x.1) := by
  obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec x hxr
  have hdeg : S.activeTree.degree x ≤ 1 := by
    rcases (hV.leaf_flag x).2 with h | h
    · exact absurd h hxl
    · exact (hV.leaf_flag x).1.mp h
  rw [downSide_def, ← hp, sideOf_eq hV x p, hV.toSBD.edgeSide_leaf (s := x) (t := p) hdeg hadj]
  exact isSemiInternallyConnected_singleton G _

variable {k : ℕ} {S0 : SBDState} {q : List ℕ}

/-- **The start.** Before the first turn, every node is not reached yet, and the nodes outside
`P` are the leaves, whose sides are single hyperedges. -/
theorem ScInv.init (hP : ScPre G k S0 q) :
    ScInv G k S0 q q.length S0 (List.replicate S0.capN 0) := by
  have hV := hP.va.1
  have hps : ∀ x, (List.replicate S0.capN 0).getD x 0 ≠ 1 := fun x => by
    rw [getD_replicate_zero]; wr_omega
  refine ⟨⟨hP.va, hP.adh, rfl, rfl, le_rfl, by simp, fun x h => absurd h (hps x), ?_, hP.unbr⟩,
    ?_, fun x _ _ h => absurd h (hps x)⟩
  · intro x hx hxa hxr hnP
    have hxq : x ∈ q := (hP.top.mem_iff x).mpr ⟨hx, hxa⟩
    have hleaf : S0.nIsLeaf.getD x 0 ≠ 0 := by
      intro h0
      exact hnP (Or.inl ⟨by rw [List.take_length]; exact hxq, h0⟩)
    exact downSide_leaf_sic hV ⟨x, hx, hxa⟩ hxr hleaf
  · intro x _
    exact ⟨((hP.top.mem_iff x).mp (by
      rename_i hx; rw [List.take_length] at hx; exact hx)).2, rfl, rfl, rfl, rfl, rfl,
      fun _ => ⟨rfl, rfl⟩⟩

variable {i : ℕ} {ps : List ℕ}

/-- The root is the node of turn `0`, so it is not reached before every turn. -/
lemma ScPre.root_mem_take (hP : ScPre G k S0 q) {j : ℕ} (hj : 0 < j) : S0.root ∈ q.take j := by
  rw [← hP.top.head]
  exact mem_take_iff.mpr ⟨0, hj, hP.top.pos, rfl⟩

/-- **The turn of a leaf**: nothing changes. -/
theorem ScInv.leaf (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hl : S0.nIsLeaf.getD (q.getD i 0) 0 ≠ 0) : ScInv G k S0 q i S ps := by
  have hsame : ∀ x, InP S0 q (i + 1) ps x → InP S0 q i ps x := by
    intro x hx
    rcases (InP_succ hi).mp hx with h | ⟨rfl, h⟩
    · exact h
    · exact absurd h hl
  refine ⟨⟨hI.va, hI.adh, hI.root, hI.capN, hI.nodeNext, hI.ps_len, fun x hx => ?_,
    fun x hx hxa hxr hn => hI.sic x hx hxa hxr (fun h => hn (hsame x h)), hI.unbr⟩,
    fun x hx => hI.unr x (mem_take_mono (by wr_omega) hx), ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hI.ps_mem x hx
    exact ⟨h1, fun h => h2 (mem_take_mono (by wr_omega) h), h3⟩
  · intro x hx hxa hps
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hI.ps_node x hx hxa hps
    refine ⟨p1, p2, p3, p4, ?_, fun c hc h => p6 c hc (InP.mono (by wr_omega) h)⟩
    rcases (mem_take_succ hi).mp p5 with h | h
    · exact h
    · exfalso
      have hV := hI.va.1
      have hroot : S.nIsLeaf.getD S.root 0 = 0 := by
        rw [hI.root, (hI.unr _ (hP.root_mem_take (by wr_omega))).2.1]; exact hP.root_int
      obtain ⟨p, hp, hpl⟩ := hV.parNode_internal hroot ⟨x, hx, hxa⟩ p2
      have hy := (hI.unr _ (mem_take_iff.mpr ⟨i, by wr_omega, hi, rfl⟩)).2.1
      rw [hp, h, hy] at hpl
      exact hl hpl

/-! ## The contractions of the children in `P_s` into `y` -/

/-- **The contractions.** At the turn of an internal node `y = q[i]`, contract into `y` its
children in `P_s`, one after the other. Then `y` has no children in `P`. The torso of `y` does not
change its vertices, since the torso of each child in `P_s` lies in its adhesion towards `y`. -/
theorem ScInv.case2 (hP : ScPre G k S0 q) (hI : ScInv G k S0 q (i + 1) S ps)
    (hi : i < q.length) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0) {S1 : SBDState}
    (hc : ContractChain G S (q.getD i 0) (S.psKids (q.getD i 0) ps) S1) :
    ScMid G k S0 q i S1 ps := by
  wr_set y := q.getD i 0 with hy_def
  have hyq : y ∈ q.take (i + 1) := (mem_take_succ hi).mpr (Or.inr rfl)
  have hU := hI.unr y hyq
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hy : y < S.capN := by rw [hI.capN]; exact hyS0.1
  have hya : S.nActive.getD y 0 = 1 := hU.1
  have hyl : S.nIsLeaf.getD y 0 = 0 := hU.2.1.trans hint
  have hV := hI.va.1
  have hok := psKids_ok hV hy hya ps (fun c hc hpsc => (hI.ps_node c hc.1 hc.2.1 hpsc).1)
  have co := hc.facts hI.va hy hya hyl hok
  wr_set K := (S.psKids y ps).map S.kidOf with hK_def
  have hK : ∀ c, c ∈ K ↔ S.IsChild y c ∧ ps.getD c 0 = 1 := mem_psKids_iff hV hy hya ps
  have hKnot : ∀ c ∈ K, c ∉ q.take (i + 1) := fun c hc =>
    (hI.ps_mem c ((hK c).mp hc).2).2.1
  have hyK : y ∉ K := fun h => hKnot y h hyq
  have hcap : S1.capN = S.capN := co.capN_eq
  have hroot1 : S1.root = S.root := co.root_eq
  have hback : ∀ x < S1.capN, S1.nActive.getD x 0 = 1 →
      x < S.capN ∧ S.nActive.getD x 0 = 1 ∧ x ∉ K := fun x hx hxa =>
    ⟨by rw [← hcap]; exact hx, (co.act_back x hxa).1, (co.act_back x hxa).2⟩
  have hunrK : ∀ x ∈ q.take i, x ∉ K ∧ x ≠ y := fun x hx =>
    ⟨fun h => hKnot x h (mem_take_mono (by wr_omega) hx),
      fun e => getD_notMem_take hP.top.nodup hi (by rw [← hy_def, ← e]; exact hx)⟩
  have hchildNotP : ∀ c, S.IsChild y c → c ∉ K → ¬ InP S0 q (i + 1) ps c := by
    rintro c ⟨hcc, hca, hcr, hpc⟩ hcK hin
    have hps : ps.getD c 0 ≠ 1 := fun h => hcK ((hK c).mpr ⟨⟨hcc, hca, hcr, hpc⟩, h⟩)
    rcases hin with ⟨h1, -⟩ | h
    · have hcy : c ≠ y := by
        intro e
        obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec ⟨c, hcc, hca⟩ hcr
        apply hadj.ne
        exact Subtype.ext (e.trans (hp.trans hpc).symm)
      have hci : c ∈ q.take i := by
        rcases (mem_take_succ hi).mp h1 with h | h
        · exact h
        · exact absurd h hcy
      have hcr0 : c ≠ S0.root := by rw [← hI.root]; exact hcr
      have := (hI.unr c (mem_take_mono (by wr_omega) hci)).2.2.2.2.2.2 hcr0
      rw [this.2] at hpc
      exact hP.top.par_ne hi hci hcr0 hpc
    · exact hps h
  refine ⟨⟨co.validAdh, fun hV1 => (co.adhSize_le hV hV1).trans (hI.adh hV),
    hroot1.trans hI.root, hcap.trans hI.capN, by rw [co.nodeNext_eq]; exact hI.nodeNext,
    hI.ps_len, hI.ps_mem, ?_, ?_⟩, ?_, co.y_act, co.y_leaf, ?_, ?_, ?_⟩
  · -- The sides of the nodes outside `P`.
    intro x hx hxa hxr hn
    obtain ⟨hxS, hxaS, hxK⟩ := hback x hx hxa
    have hxr' : x ≠ S.root := by rw [← hroot1]; exact hxr
    rw [(co.keep_side x hxS hxaS hxK hxr').1]
    exact hI.sic x hxS hxaS hxr' hn
  · -- The torsos.
    intro x hx hxa hxl
    obtain ⟨hxS, hxaS, hxK⟩ := hback x hx hxa
    have hxlS : S.nIsLeaf.getD x 0 = 0 := by rw [← (co.keep x hxaS hxK).2]; exact hxl
    by_cases hxy : x = y
    · rw [hxy, co.bag_y]
      have hsub : K.toFinset.biUnion (bagOf G S) ⊆ bagOf G S y := by
        refine Finset.biUnion_subset.mpr fun c hc => ?_
        obtain ⟨hch, hps⟩ := (hK c).mp (List.mem_toFinset.mp hc)
        exact ((hI.ps_node c hch.1 hch.2.1 hps).2.2.2.1).trans
          (bd_downSide_subset_bagOf hV hch)
      rw [Finset.union_eq_left.mpr hsub, hU.2.2.1]
      exact hP.unbr y hyS0.1 hyS0.2.1 hint
    · rw [(co.keep_other x hxS hxaS hxK hxy).1]
      exact hI.unbr x hxS hxaS hxlS
  · -- The nodes not reached yet.
    intro x hx
    obtain ⟨hxK, hxy⟩ := hunrK x hx
    have hU' := hI.unr x (mem_take_mono (by wr_omega) hx)
    have hxS : x < S.capN := by
      rw [hI.capN]; exact (hP.top.lt_nodeNext hP.va.1 (List.mem_of_mem_take hx)).1
    obtain ⟨k1, k2⟩ := co.keep x hU'.1 hxK
    obtain ⟨b1, b2, b3, b4⟩ := co.keep_other x hxS hU'.1 hxK hxy
    refine ⟨k1, k2.trans hU'.2.1, b1.trans hU'.2.2.1, b2.trans hU'.2.2.2.1,
      b3.trans hU'.2.2.2.2.1, b4.trans hU'.2.2.2.2.2.1, fun hxr0 => ?_⟩
    have hxr : x ≠ S.root := by rw [hI.root]; exact hxr0
    obtain ⟨d1, d2⟩ := co.keep_side x hxS hU'.1 hxK hxr
    obtain ⟨u1, u2⟩ := hU'.2.2.2.2.2.2 hxr0
    refine ⟨d1.trans u1, ?_⟩
    have hpK : S.parNode x ∉ K := by
      rw [u2]
      exact fun h => hKnot _ h (mem_take_mono (by wr_omega) (hP.top.par_take hx hxr0).1)
    rw [d2, if_neg hpK, u2]
  · -- The side of `y`.
    intro hyr0
    have hyr : y ≠ S.root := by rw [hI.root]; exact hyr0
    obtain ⟨d1, d2⟩ := co.keep_side y hy hya hyK hyr
    obtain ⟨u1, u2⟩ := hU.2.2.2.2.2.2 hyr0
    refine ⟨d1.trans u1, ?_⟩
    have hpK : S.parNode y ∉ K := by
      rw [u2]
      exact fun h => hKnot _ h (mem_take_mono (by wr_omega) (hP.top.par_getD hi hyr0))
    rw [d2, if_neg hpK, u2]
  · -- The children of `y` are not in `P`.
    rintro c ⟨hcc, hca, hcr, hpc⟩
    obtain ⟨hcS, hcaS, hcK⟩ := hback c hcc hca
    have hcr' : c ≠ S.root := by rw [← hroot1]; exact hcr
    have hpar := (co.keep_side c hcS hcaS hcK hcr').2
    by_cases hm : S.parNode c ∈ K
    · obtain ⟨hch, hps⟩ := (hK _).mp hm
      exact (hI.ps_node _ hch.1 hch.2.1 hps).2.2.2.2.2 c ⟨hcS, hcaS, hcr', rfl⟩
    · rw [if_neg hm] at hpar
      exact hchildNotP c ⟨hcS, hcaS, hcr', hpar.symm.trans hpc⟩ hcK
  · -- The nodes of `P_s`.
    intro x hx hxa hps
    obtain ⟨hxS, hxaS, hxK⟩ := hback x hx hxa
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hI.ps_node x hxS hxaS hps
    have hxy : x ≠ y := fun e => (hI.ps_mem x hps).2.1 (e ▸ hyq)
    obtain ⟨d1, d2⟩ := co.keep_side x hxS hxaS hxK p2
    have hpK : S.parNode x ∉ K := fun h => hKnot _ h p5
    rw [if_neg hpK] at d2
    obtain ⟨b1, -, b3, -⟩ := co.keep_other x hxS hxaS hxK hxy
    refine ⟨(co.keep x hxaS hxK).2.trans p1, by rw [hroot1]; exact p2, by rw [b3]; exact p3,
      by rw [b1, d1]; exact p4, ?_, ?_⟩
    · rw [d2]
      rcases (mem_take_succ hi).mp p5 with h | h
      · exact h
      · exfalso
        exact hxK ((hK x).mpr ⟨⟨hxS, hxaS, p2, h⟩, hps⟩)
    · rintro c ⟨hcc, hca, hcr, hpc⟩
      obtain ⟨hcS, hcaS, hcK⟩ := hback c hcc hca
      have hcr' : c ≠ S.root := by rw [← hroot1]; exact hcr
      have hpar := (co.keep_side c hcS hcaS hcK hcr').2
      by_cases hm : S.parNode c ∈ K
      · rw [if_pos hm] at hpar
        exact absurd (hpar.symm.trans hpc) (Ne.symm hxy)
      · rw [if_neg hm] at hpar
        exact p6 c ⟨hcS, hcaS, hcr', hpar.symm.trans hpc⟩

/-! ## One part -/

/-- The union of the sides of the children of `y = q[i]` along hyperedges `C` of its arena below
the parent is semi-internally connected when `C` is semi-internally connected in the arena: the
sides of the children of `y` are semi-internally connected (Lemma 9.1). -/
theorem ScMid.side_sic (hM : ScMid G k S0 q i S ps) (hyr : q.getD i 0 ≠ S0.root)
    {C : Finset ℕ} (hCA : C ⊆ (S.childArena (q.getD i 0)).toFinset)
    (hsicC : S.hg.toHGraph.IsSemiInternallyConnected C) :
    G.IsSemiInternallyConnected (C.biUnion fun e => downSide G S (S.nbrOf e)) := by
  wr_set y := q.getD i 0 with hy_def
  have hV := hM.va.1
  have hyr' : y ≠ S.root := by rw [hM.root]; exact hyr
  have hyc : y < S.capN := by
    by_contra h
    have := hM.y_act
    rw [List.getD_eq_default _ _ (by rw [hV.len_nActive]; wr_omega)] at this
    wr_omega
  let yN : S.ActiveNode := ⟨y, hyc, hM.y_act⟩
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hM.y_leaf
  obtain ⟨-, hcA, -⟩ := parArena_facts hV yN hyr' ht
  have hCT : C ⊆ S.torsoEdgeSet y := by
    intro e he; have := hCA he; rw [hcA] at this; exact (Finset.mem_sdiff.mp this).1
  have hkid : ∀ e ∈ C, S.IsChild y (S.nbrOf e) := fun e he =>
    hV.nbrOf_child yN ht (List.mem_toFinset.mp (hCA he))
  have hside : ∀ e ∈ C, downSide G S (S.nbrOf e) = sideOf G S (S.nbrOf e) y := by
    intro e he
    rw [downSide_def, (hkid e he).2.2.2]
  have key := sic_biUnion_sides hM.va yN ht hCT hsicC (fun e he => by
    obtain ⟨h1, h2, h3, -⟩ := hkid e he
    rw [← hside e he]
    exact hM.sic _ h1 h2 h3 (hM.y_kids _ (hkid e he)))
  rwa [Finset.biUnion_congr rfl hside]

/-- **One part.** If the hyperedges of the torso of `y = q[i]` below its parent form one part
that is semi-internally connected in the arena, the side of `y` towards its parent is
semi-internally connected, and `y` leaves `P`. -/
theorem ScMid.one (hM : ScMid G k S0 q i S ps) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) {D : List (List ℕ)}
    (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hsic : ∀ C ∈ D, S.hg.toHGraph.IsSemiInternallyConnected C.toFinset) (hlen : D.length ≤ 1) :
    ScInv G k S0 q i S ps := by
  wr_set y := q.getD i 0 with hy_def
  have hV := hM.va.1
  have hyr' : y ≠ S.root := by rw [hM.root]; exact hyr
  have hyc : y < S.capN := by
    by_contra h
    have := hM.y_act
    rw [List.getD_eq_default _ _ (by rw [hV.len_nActive]; wr_omega)] at this
    wr_omega
  let yN : S.ActiveNode := ⟨y, hyc, hM.y_act⟩
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hM.y_leaf
  have hysic : G.IsSemiInternallyConnected (downSide G S y) := by
    rw [downSide_eq_biUnion hV yN hyr' ht]
    have hA : S.hg.toHGraph.IsSemiInternallyConnected (S.childArena y).toFinset := by
      rcases D with _ | ⟨C0, _ | ⟨C1, D⟩⟩
      · exfalso
        obtain ⟨hp0, -, -, -, -, -, -, hl⟩ := hV.childArena_facts yN hyr' ht
        have h1 := (hV.node_dll y hyc hM.y_act).2.1
        have h2 := sbd_node_deg_eq hV yN
        have h3 : (S.childArena y).length = 0 := by
          have := hperm.length_eq; simpa using this.symm
        change S.nDeg.getD y 0 = S.activeTree.degree yN at h2
        change (S.childArena y).length + 1 = (S.nodeHalfEdges y).length at hl
        wr_omega
      · have := hsic C0 (List.mem_singleton_self _)
        rwa [List.toFinset_eq_of_perm _ _ (by simpa using hperm)] at this
      · simp at hlen
    have key := hM.side_sic hyr Finset.Subset.rfl hA
    have hside : ∀ e ∈ (S.childArena y).toFinset,
        downSide G S (S.nbrOf e) = sideOf G S (S.nbrOf e) y := by
      intro e he
      rw [downSide_def, (hV.nbrOf_child yN ht (List.mem_toFinset.mp he)).2.2.2]
    rwa [Finset.biUnion_congr rfl hside] at key
  refine ⟨⟨hM.va, hM.adh, hM.root, hM.capN, hM.nodeNext, hM.ps_len, fun x hx => ?_, ?_,
    hM.unbr⟩, hM.unr, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hM.ps_mem x hx
    exact ⟨h1, fun h => h2 (mem_take_mono (by wr_omega) h), h3⟩
  · intro x hx hxa hxr hn
    by_cases hxy : x = y
    · rw [hxy]; exact hysic
    · refine hM.sic x hx hxa hxr fun h => hn ?_
      rcases (InP_succ hi).mp h with h | ⟨h, -⟩
      · exact h
      · exact absurd h hxy
  · intro x hx hxa hps
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hM.ps_node x hx hxa hps
    exact ⟨p1, p2, p3, p4, p5, fun c hc h => p6 c hc (InP.mono (by wr_omega) h)⟩

/-! ## Two or more parts -/

/-- **Two or more parts.** Let the parts `D` of the hyperedges of the torso of `y = q[i]` below
its parent be semi-internally connected in the arena, with their boundaries in the arena inside
the hyperedge of the parent edge, and at most `2^{2k}` of them. If `y` is split by the parts of
size at least two, one after the other, the new nodes are outside `P` with semi-internally
connected sides, and `y` goes to `P_s` with its torso in its adhesion towards its parent. -/
theorem ScMid.split (hP : ScPre G k S0 q) (hM : ScMid G k S0 q i S ps) (hi : i < q.length)
    (hyr : q.getD i 0 ≠ S0.root) (hint : S0.nIsLeaf.getD (q.getD i 0) 0 = 0)
    {D : List (List ℕ)} (hperm : D.flatten.Perm (S.childArena (q.getD i 0)))
    (hne : ∀ C ∈ D, C ≠ []) (hsic : ∀ C ∈ D, S.hg.toHGraph.IsSemiInternallyConnected C.toFinset)
    (hbd : ∀ C ∈ D, S.hg.toHGraph.bd C.toFinset ⊆ S.hg.toHGraph.inc (S.parArena (q.getD i 0)))
    (hDk : D.length ≤ 2 ^ (2 * k)) {S2 : SBDState}
    (hch : SplitChain G S (q.getD i 0) (D.filter fun C => 2 ≤ C.length) S2)
    (hadh2 : ∀ hV2 : S2.Valid G, hV2.toSBD.adhSize ≤ 2 * k) :
    ScInv G k S0 q i S2 (ps.set (q.getD i 0) 1) := by
  wr_set y := q.getD i 0 with hy_def
  wr_set Cs := D.filter fun C => 2 ≤ C.length with hCs_def
  have hV := hM.va.1
  have hyr' : y ≠ S.root := by rw [hM.root]; exact hyr
  have hyS0 := hP.top.lt_nodeNext hP.va.1 (getD_mem hi)
  have hyc : y < S.capN := by rw [hM.capN]; exact hyS0.1
  let yN : S.ActiveNode := ⟨y, hyc, hM.y_act⟩
  have ht : 2 ≤ S.activeTree.degree yN := hV.two_le_degree' yN hM.y_leaf
  obtain ⟨hp0, -, -, hndA, hcA, -, -, hlA⟩ := hV.childArena_facts yN hyr' ht
  have hsub : ∀ C ∈ Cs, ∀ e ∈ C, e ∈ S.childArena y := fun C hC e he =>
    hperm.subset (List.mem_flatten.mpr ⟨C, (List.mem_filter.mp hC).1, he⟩)
  have hnd : Cs.flatten.Nodup :=
    (List.filter_sublist).flatten.nodup (hperm.nodup_iff.mpr hndA)
  have so := hch.facts hM.va hsub hnd
  have hyps : y < ps.length := by rw [hM.ps_len]; exact hyS0.1
  have hps' : ∀ x, (ps.set y 1).getD x 0 = if x = y then 1 else ps.getD x 0 :=
    fun x => getD_set_one hyps
  have hyN : y < S.nodeNext := hV.active_lt y hyc hM.y_act
  have hcap2 : S2.capN = S.capN := so.capN_eq
  have hroot2 : S2.root = S.root := so.root_eq
  -- The new nodes are not in `q`, so they are outside `P`.
  have hnewQ : ∀ i', S.nodeNext + i' ∉ q := by
    intro i' hm
    have := (hP.top.lt_nodeNext hP.va.1 hm).2.2
    have := hM.nodeNext
    wr_omega
  have hnewP : ∀ i', ¬ InP S0 q i (ps.set y 1) (S.nodeNext + i') := by
    intro i' h
    rcases h with ⟨h1, -⟩ | h
    · exact hnewQ i' (List.mem_of_mem_take h1)
    · rw [hps', if_neg (by wr_omega)] at h
      exact hnewQ i' (hM.ps_mem _ h).1
  -- A node of `S2` is old or new.
  have hcases : ∀ x < S2.capN, S2.nActive.getD x 0 = 1 →
      (x < S.capN ∧ S.nActive.getD x 0 = 1) ∨ ∃ i' < Cs.length, x = S.nodeNext + i' := by
    intro x hx hxa
    rcases so.act_back x hxa with h | h
    · exact Or.inl ⟨by rw [← hcap2]; exact hx, h⟩
    · exact Or.inr h
  have hP_old : ∀ x, x ≠ y → InP S0 q i (ps.set y 1) x → InP S0 q (i + 1) ps x := by
    intro x hxy h
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨mem_take_mono (by wr_omega) h1, h2⟩
    · rw [hps', if_neg hxy] at h; exact Or.inr h
  -- The degree of `y` after the splits.
  have hdeg : S2.nDeg.getD y 0 ≤ 2 ^ (2 * k) + 1 := by
    have h1 := so.nDeg_t
    have h2 : (D.map List.length).sum + Cs.length = (Cs.map List.length).sum + D.length :=
      sum_len_filter D hne
    have h3 : (S.nodeHalfEdges y).length = S.nDeg.getD y 0 := (hV.node_dll y hyc hM.y_act).2.1
    have h4 : D.flatten.length = (D.map List.length).sum := List.length_flatten
    have h5 := hperm.length_eq
    change (S.childArena y).length + 1 = (S.nodeHalfEdges y).length at hlA
    wr_omega
  -- The torso of `y` after the splits lies in its adhesion towards its parent.
  have hbag : bagOf G S2 y ⊆ G.bd (downSide G S2 y) := by
    refine SplitChain.bagOf_subset_adh hM.va yN hyr' hM.y_leaf hperm hne (fun C hC => ?_) hch
    refine bd_sides_subset hM.va yN hyr' ht (fun e he => ?_) (hbd C hC)
    exact List.mem_toFinset.mpr
      (hperm.subset (List.mem_flatten.mpr ⟨C, hC, List.mem_toFinset.mp he⟩))
  refine ⟨⟨so.validAdh, hadh2, hroot2.trans hM.root, hcap2.trans hM.capN,
    by rw [so.nodeNext_eq]; have := hM.nodeNext; wr_omega, by rw [List.length_set]; exact hM.ps_len,
    ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- The nodes of `P_s`.
    intro x hx
    rw [hps'] at hx
    by_cases hxy : x = y
    · rw [hxy]
      exact ⟨getD_mem hi, getD_notMem_take hP.top.nodup hi, hint⟩
    · rw [if_neg hxy] at hx
      obtain ⟨h1, h2, h3⟩ := hM.ps_mem x hx
      exact ⟨h1, fun h => h2 (mem_take_mono (by wr_omega) h), h3⟩
  · -- The sides of the nodes outside `P`.
    intro x hx hxa hxr hn
    rcases hcases x hx hxa with ⟨hxS, hxaS⟩ | ⟨i', hi', rfl⟩
    · have hxy : x ≠ y := by
        intro e; apply hn; right; rw [hps', if_pos e]
      have hxr' : x ≠ S.root := by rw [← hroot2]; exact hxr
      rw [(so.keep_side x hxS hxaS hxr').1]
      exact hM.sic x hxS hxaS hxr' fun h => hn (by
        rcases (InP_succ hi).mp h with h | ⟨h, -⟩
        · rcases h with ⟨h1, h2⟩ | h
          · exact Or.inl ⟨h1, h2⟩
          · right; rw [hps', if_neg hxy]; exact h
        · exact absurd h hxy)
    · obtain ⟨-, -, hd⟩ := so.new_side i' hi'
      rw [hd]
      have hCi : Cs.getD i' [] ∈ Cs := by
        rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi'
      refine hM.side_sic hyr (fun e he => List.mem_toFinset.mpr
        (hsub _ hCi e (List.mem_toFinset.mp he))) (hsic _ (List.mem_filter.mp hCi).1)
  · -- The torsos.
    intro x hx hxa hxl
    rcases hcases x hx hxa with ⟨hxS, hxaS⟩ | ⟨i', hi', rfl⟩
    · have hxlS : S.nIsLeaf.getD x 0 = 0 := by rw [← (so.keep x hxaS).2]; exact hxl
      by_cases hxy : x = y
      · rw [hxy]
        exact (hM.unbr y hyc hM.y_act hM.y_leaf).mono le_rfl le_rfl so.bag_t
      · rw [(so.keep_other x hxS hxaS hxy).1]
        exact hM.unbr x hxS hxaS hxlS
    · exact (hM.unbr y hyc hM.y_act hM.y_leaf).mono le_rfl le_rfl (so.new_bag i' hi')
  · -- The nodes not reached yet.
    intro x hx
    have hU := hM.unr x hx
    have hxS : x < S.capN := by
      rw [hM.capN]; exact (hP.top.lt_nodeNext hP.va.1 (List.mem_of_mem_take hx)).1
    have hxy : x ≠ y := fun e => getD_notMem_take hP.top.nodup hi (by rw [← hy_def, ← e]; exact hx)
    obtain ⟨k1, k2⟩ := so.keep x hU.1
    obtain ⟨b1, b2, b3, b4⟩ := so.keep_other x hxS hU.1 hxy
    refine ⟨k1, k2.trans hU.2.1, b1.trans hU.2.2.1, b2.trans hU.2.2.2.1, b3.trans hU.2.2.2.2.1,
      b4.trans hU.2.2.2.2.2.1, fun hxr0 => ?_⟩
    have hxr : x ≠ S.root := by rw [hM.root]; exact hxr0
    obtain ⟨d1, d2⟩ := so.keep_side x hxS hU.1 hxr
    obtain ⟨u1, u2⟩ := hU.2.2.2.2.2.2 hxr0
    refine ⟨d1.trans u1, ?_⟩
    have hpy : S.parNode x ≠ y := by rw [u2]; exact hP.top.par_ne hi hx hxr0
    rw [d2 hpy, u2]
  · -- The nodes of `P_s`.
    intro x hx hxa hps
    have hxold : x < S.capN ∧ S.nActive.getD x 0 = 1 := by
      rcases hcases x hx hxa with h | ⟨i', -, rfl⟩
      · exact h
      · exact absurd hps (fun h => hnewP i' (Or.inr h))
    obtain ⟨hxS, hxaS⟩ := hxold
    have hold_kid : ∀ c, S2.IsChild x c → S.nActive.getD c 0 = 1 → S.IsChild x c := by
      rintro c ⟨hcc, hca, hcr, hpc⟩ hcaS
      have hcS : c < S.capN := by rw [← hcap2]; exact hcc
      have hcr' : c ≠ S.root := by rw [← hroot2]; exact hcr
      have hxN : x < S.nodeNext := hV.active_lt x hxS hxaS
      rcases so.par_new_or c hcS hcaS hcr' with h | h
      · wr_omega
      · exact ⟨hcS, hcaS, hcr', h.symm.trans hpc⟩
    by_cases hxy : x = y
    · rw [hxy]
      rw [hxy] at hold_kid
      have hpyy : S.parNode y ≠ y := by
        obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec yN hyr'
        intro e; apply hadj.ne; exact Subtype.ext (hp.trans e).symm
      obtain ⟨-, s2⟩ := hM.y_side hyr
      obtain ⟨-, d2⟩ := so.keep_side y hyc hM.y_act hyr'
      refine ⟨(so.keep y hM.y_act).2.trans hM.y_leaf, by rw [hroot2]; exact hyr', hdeg, hbag,
        by rw [d2 hpyy, s2]; exact hP.top.par_getD hi hyr, ?_⟩
      intro c hc
      rcases hcases c hc.1 hc.2.1 with ⟨-, hcaS⟩ | ⟨i', -, rfl⟩
      · have hcS := hold_kid c hc hcaS
        have := hM.y_kids c hcS
        intro hin
        have hcy : c ≠ y := by
          intro e
          obtain ⟨p, hp, hadj, -⟩ := hV.parNode_spec ⟨c, hcS.1, hcS.2.1⟩ hcS.2.2.1
          apply hadj.ne; exact Subtype.ext (e.trans (hp.trans hcS.2.2.2).symm)
        exact this (hP_old c hcy hin)
      · exact hnewP i'
    · rw [hps', if_neg hxy] at hps
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hM.ps_node x hxS hxaS hps
      obtain ⟨d1, d2⟩ := so.keep_side x hxS hxaS p2
      obtain ⟨b1, -, b3, -⟩ := so.keep_other x hxS hxaS hxy
      have hpy : S.parNode x ≠ y := fun e => getD_notMem_take hP.top.nodup hi
        (by rw [← hy_def, ← e]; exact p5)
      refine ⟨(so.keep x hxaS).2.trans p1, by rw [hroot2]; exact p2, by rw [b3]; exact p3,
        by rw [b1, d1]; exact p4, by rw [d2 hpy]; exact p5, ?_⟩
      intro c hc
      rcases hcases c hc.1 hc.2.1 with ⟨-, hcaS⟩ | ⟨i', -, rfl⟩
      · have hcS := hold_kid c hc hcaS
        have := p6 c hcS
        intro hin
        have hcy : c ≠ y := by
          intro e
          have h1 : S.parNode y = x := by rw [← e]; exact hcS.2.2.2
          have h2 := (hM.y_side hyr).2
          rw [h1] at h2
          have h3 := hP.top.par_getD hi hyr
          rw [← h2] at h3
          exact (hM.ps_mem x hps).2.1 (mem_take_mono (by wr_omega) h3)
        exact this (hP_old c hcy hin)
      · exact hnewP i'

/-! ## The end -/

/-- **The end of the loop.** After the contractions at the root `q[0]`, no node other than the
root is in `P`: the decomposition is downwards semi-internally connected. -/
theorem ScMid.atRoot (hP : ScPre G k S0 q) (hM : ScMid G k S0 q 0 S ps) : ScOut G k S := by
  refine ⟨hM.va, hM.adh, fun x hx hxa hxr => hM.sic x hx hxa hxr ?_, hM.unbr, ?_⟩
  swap
  · have h := hM.y_leaf
    rwa [hP.top.head, ← hM.root] at h
  rintro (⟨h1, -⟩ | h)
  · rw [List.take_one] at h1
    have h0 : q.head? = some S0.root := by
      rw [List.head?_eq_getElem?, ← hP.top.head, List.getD_eq_getElem _ _ hP.top.pos,
        List.getElem?_eq_getElem hP.top.pos]
    rw [h0, Option.toList_some, List.mem_singleton] at h1
    exact hxr (h1.trans hM.root.symm)
  · have := (hM.ps_node x hx hxa h).2.2.2.2.1
    simp at this

end SBDState

end MinorDecomp
