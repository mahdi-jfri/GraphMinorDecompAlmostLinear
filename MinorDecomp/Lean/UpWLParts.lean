module

public import MinorDecomp.Lean.UpWLSplitInv
public import MinorDecomp.Lean.SBDSplitFamily
import MinorDecomp.Lean.TDToSBDTree
import MinorDecomp.Lean.SBDTreeMath
import MinorDecomp.Lean.SmallAdhesionStep
import MinorDecomp.Wram.FastArithHook

/-!
# Case 2.2 of Main Lemma 4.4: splitting `p` into its parts

In Case 2.2 of the loop of Main Lemma 4.4, Lemma 10.1 splits `E(torso(p)) \ {e_t}` into parts
`C₁, …, C_{h+1}`, and the paper splits `p` by the partition `{C₁, …, C_{h+1}, {e_t}}`
(Lemma 8.4), and puts every new node into `P`. We split `p` by the parts
with at least two hyperedges, one after the other, with the program of Lemma 8.3
(`sbdSplitFamily`). Each split is one of Lemma 8.2 (`SplitChain`). The node `p` keeps its number
and ends as the node `p'` of the paper, with one hyperedge for each part and the hyperedge `e_t`.

Every part `C` gives the side `C ▷ 𝒯` of the new node toward `p`. We write it as the union of
the sides toward `p` of the nodes at the other ends of the hyperedges of `C` (`partSide`). The
proof needs four facts on each part, which Lemmas 10.1 and 10.2 give (`PartOk`): `C ▷ 𝒯` is
`k`-well-linked, its complement is well-linked, its order is at most `2k`, and it is well-linked
unless it is the one part `Kb` of order at least `k`.

In the middle of the splits, invariant 5 may fail at `p`: a side not yet split off may be bad
together with a new part. So the invariant along the splits (`PartsInv`) asks invariant 5 at every
node but `p`, and at `p` it asks that each side toward `p` is well-linked, or is `Kb`, or belongs
to a hyperedge not yet split off. When all parts are split off, two bad sides toward `p` would
both be `Kb`, and two sides toward one node are disjoint, so invariant 5 holds at `p` again
(`PartsInv.done`).

* `IsSplitState.nbr_cases`: after a split of `t` by `C`, a neighbor of `t` is the new node, with
  side `C ▷ 𝒯`, or an old neighbor of `t` outside `C`, with the same number and side;
* `PartsInv.init`, `PartsInv.step`, `PartsInv.chain`, `PartsInv.done`;
* `UpInvAt.splitParts`: the splits keep the invariant, with the new nodes added to `P`.
-/

public section

namespace MinorDecomp

namespace HGraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- The empty set is well-linked. -/
lemma isWellLinked_empty (G : HGraph V E) : G.IsWellLinked ∅ := by
  intro B₁ B₂ hu _
  left
  rw [(Finset.union_eq_empty.mp hu).1]

end HGraph

namespace SBDState

variable {G : HGraph ℕ ℕ} {S S' : SBDState} {k s : ℕ}

/-- The expansion `C ▷ 𝒯` of a set `C` of arena hyperedges of `torso(p)`: the union of the sides
toward `p` of the nodes at the other ends of the hyperedges of `C`. -/
@[expose] noncomputable def partSide (G : HGraph ℕ ℕ) (S : SBDState) (p : ℕ) (C : List ℕ) : Finset ℕ :=
  C.toFinset.biUnion fun e => sideOf G S (S.nbrOf e) p

/-- The side of the node at the other end of an arena hyperedge of `torso(p)`. -/
lemma side_arenaEdgeNbr (hV : S.Valid G) {pN : S.ActiveNode} (ht : 2 ≤ S.activeTree.degree pN)
    {e : ℕ} (he : e ∈ S.torsoEdgeSet pN.1) :
    hV.toSBD.edgeSide (arenaEdgeNbr hV pN ht e) pN = sideOf G S (S.nbrOf e) pN.1 := by
  rw [← sideOf_eq hV, arenaEdgeNbr_val hV ht he]; rfl

lemma image_arenaEdgeNbr_subset (hV : S.Valid G) (pN : S.ActiveNode)
    (ht : 2 ≤ S.activeTree.degree pN) {C : Finset ℕ} (hC : C ⊆ S.torsoEdgeSet pN.1) :
    C.image (arenaEdgeNbr hV pN ht) ⊆ (hV.toSBD.torso pN).edges := by
  intro v hv
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
  exact (S.activeTree.mem_neighborFinset _ _).mpr (arenaEdgeNbr_adj hV ht (hC he))

/-- `C ▷ 𝒯` for a set `C` of arena hyperedges is `partSide`. -/
lemma expandTorso_image_eq (hV : S.Valid G) (pN : S.ActiveNode) (ht : 2 ≤ S.activeTree.degree pN)
    {C : List ℕ} (hC : C.toFinset ⊆ S.torsoEdgeSet pN.1) :
    hV.toSBD.expandTorso pN (C.toFinset.image (arenaEdgeNbr hV pN ht)) = partSide G S pN.1 C := by
  have hsub := image_arenaEdgeNbr_subset hV pN ht hC
  unfold SuperbranchDecomp.expandTorso
  refine (congrArg (fun A => Finset.biUnion A fun s => hV.toSBD.edgeSide s pN)
    (Finset.inter_eq_left.mpr hsub)).trans ?_
  exact biUnion_image_sides hV pN ht hC

/-- **The neighbors of `t` after a split of `t` by `C`.** A neighbor of `t` is the new node, whose
side toward `t` is `C ▷ 𝒯`, or an old neighbor of `t` outside `C`, with the same number and the
same side toward `t`. -/
theorem _root_.MinorDecomp.IsSplitState.nbr_cases {C mapOut : List ℕ} (hVA : S.ValidAdh G) {tN : S.ActiveNode}
    (ht : 2 ≤ S.activeTree.degree tN) (hSp : IsSplitState S S' tN.1 C mapOut)
    (hVA' : S'.ValidAdh G) (tN' : S'.ActiveNode) (htN' : tN'.1 = tN.1) (v' : S'.ActiveNode)
    (hv : S'.activeTree.Adj v' tN') :
    (v'.1 = S.nodeNext ∧ hVA'.1.toSBD.edgeSide v' tN' = partSide G S tN.1 C) ∨
    ∃ v : S.ActiveNode, v.1 = v'.1 ∧ S.activeTree.Adj v tN ∧
      v ∉ C.toFinset.image (arenaEdgeNbr hVA.1 tN ht) ∧
      hVA'.1.toSBD.edgeSide v' tN' = hVA.1.toSBD.edgeSide v tN := by
  classical
  obtain ⟨hV2, nN', cN', π, hnN', hcN', hπ, -, hSO⟩ := isSplitState_valid hVA hSp
  have hSO' : SuperbranchDecomp.IsSplitOf hVA'.1.toSBD hVA.1.toSBD tN
      (C.toFinset.image (arenaEdgeNbr hVA.1 tN ht)) nN' cN' π := hSO
  have hcon := hSO'.contracted
  have hgr := hcon.toGraph
  have htc : tN' = cN' := Subtype.ext (htN'.trans hcN'.symm)
  subst htc
  have hcn : tN.1 ≠ S.nodeNext := (hVA.1.active_lt tN.1 tN.2.1 tN.2.2).ne
  by_cases hvn : v' = nN'
  · left
    subst hvn
    refine ⟨hnN', ?_⟩
    rw [← sideOf_eq hVA'.1, hnN', htN', hSp.sideOf_new_eq hVA]
    rfl
  · right
    have hvn' : v'.1 ≠ S.nodeNext := fun h => hvn (Subtype.ext (h.trans hnN'.symm))
    have hπv : (π v').1 = v'.1 := by rw [hπ v', if_neg hvn']
    have hπt : π tN' = tN := Subtype.ext (by rw [hπ tN', if_neg (htN' ▸ hcn), htN'])
    have hne : π v' ≠ π tN' := by
      intro h
      rcases hcon.map_inj_outside v' tN' h with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact hv.ne h
      · exact hvn h
      · exact hv.ne h
    have hadj := hgr.adj_of_ne hv hne
    rw [hπt] at hadj
    have hmem := hSO'.nbrs_tR v' hv.symm hvn
    refine ⟨π v', hπv, hadj, fun h => (Finset.mem_sdiff.mp hmem).2 h, ?_⟩
    rw [SuperbranchDecomp.isSplitOf_edgeSide_eq hSO' hv hne, hπt]

/-! ## The invariant along the splits -/

/-- The facts on the side `K = C ▷ 𝒯` of a part `C` that Lemmas 10.1 and 10.2 give: `K` is
`k`-well-linked, its complement is well-linked, its order is at most `2k`, and `K` is well-linked
or is `Kb`. -/
structure SideOk (G : HGraph ℕ ℕ) (k : ℕ) (Kb : Finset ℕ) (K : Finset ℕ) : Prop where
  kwl : G.IsKWellLinked k K
  cwl : G.IsWellLinked (G.compl K)
  lam : G.lam K ≤ 2 * k
  good : G.IsWellLinked K ∨ K = Kb

/-- `SideOk` for the side `C ▷ 𝒯` of a part `C` of `torso(p)` in the store `S0`. -/
structure PartOk (G : HGraph ℕ ℕ) (k : ℕ) (S0 : SBDState) (p : ℕ) (Kb : Finset ℕ)
    (C : List ℕ) : Prop where
  kwl : G.IsKWellLinked k (partSide G S0 p C)
  cwl : G.IsWellLinked (G.compl (partSide G S0 p C))
  lam : G.lam (partSide G S0 p C) ≤ 2 * k
  good : G.IsWellLinked (partSide G S0 p C) ∨ partSide G S0 p C = Kb

lemma PartOk.side {S0 : SBDState} {p : ℕ} {Kb : Finset ℕ} {C : List ℕ}
    (h : PartOk G k S0 p Kb C) : SideOk G k Kb (partSide G S0 p C) :=
  ⟨h.kwl, h.cwl, h.lam, h.good⟩

/-- **The invariant along the splits of Case 2.2**, at the center `c`. `Rest` lists the parts not
yet split off, each with its side `K`. The invariant of Main Lemma 4.4 holds except invariant 5
at `c`. Each part of `Rest` is still at `c` with side `K`, and at most one hyperedge of the parts
has a side that is not well-linked. Each side toward `c` is well-linked, or is `Kb`, or belongs to
a hyperedge of `Rest`. -/
structure PartsInv (G : HGraph ℕ ℕ) (k s : ℕ) (c : ℕ) (Kb : Finset ℕ)
    (S : SBDState) (P : Finset ℕ) (Rest : List (List ℕ × Finset ℕ)) (hVA : S.ValidAdh G) :
    Prop where
  inv : UpInvX G k s S P {c} hVA
  mem : c ∈ P
  keep : ∀ CK ∈ Rest, CK.1.toFinset ⊆ S.torsoEdgeSet c ∧ partSide G S c CK.1 = CK.2
  oneRest : ∀ e₁ ∈ (Rest.map Prod.fst).flatten, ∀ e₂ ∈ (Rest.map Prod.fst).flatten,
    ¬ G.IsWellLinked (sideOf G S (S.nbrOf e₁) c) →
    ¬ G.IsWellLinked (sideOf G S (S.nbrOf e₂) c) → S.nbrOf e₁ = S.nbrOf e₂
  center : ∀ cN v : S.ActiveNode, cN.1 = c → S.activeTree.Adj v cN →
    G.IsWellLinked (hVA.1.toSBD.edgeSide v cN) ∨ hVA.1.toSBD.edgeSide v cN = Kb ∨
      ∃ e ∈ (Rest.map Prod.fst).flatten, S.nbrOf e = v.1

variable {c : ℕ} {Kb : Finset ℕ}

/-- At most one side toward `p` from hyperedges in a set `A` of `torso(p)` is not well-linked, by
invariant 5 at `p`. -/
theorem UpInvX.oneBad_edges {P X : Finset ℕ} {hVA : S.ValidAdh G}
    (hI : UpInvX G k s S P X hVA) {pN : S.ActiveNode} (hp : pN.1 ∈ P) (hpX : pN.1 ∉ X)
    {A : List ℕ} (hA : ∀ e ∈ A, e ∈ S.torsoEdgeSet pN.1) :
    ∀ e₁ ∈ A, ∀ e₂ ∈ A, ¬ G.IsWellLinked (sideOf G S (S.nbrOf e₁) pN.1) →
      ¬ G.IsWellLinked (sideOf G S (S.nbrOf e₂) pN.1) → S.nbrOf e₁ = S.nbrOf e₂ := by
  intro e₁ he₁ e₂ he₂ hn₁ hn₂
  have ht : 2 ≤ S.activeTree.degree pN := hI.int pN hp
  have h₁ := hA e₁ he₁
  have h₂ := hA e₂ he₂
  rw [← show hVA.1.toSBD.edgeSide (arenaEdgeNbr hVA.1 pN ht e₁) pN = _ from
    side_arenaEdgeNbr hVA.1 ht h₁] at hn₁
  rw [← show hVA.1.toSBD.edgeSide (arenaEdgeNbr hVA.1 pN ht e₂) pN = _ from
    side_arenaEdgeNbr hVA.1 ht h₂] at hn₂
  have heq := hI.one pN hp hpX _ _ (arenaEdgeNbr_adj hVA.1 ht h₁).symm
    (arenaEdgeNbr_adj hVA.1 ht h₂).symm hn₁ hn₂
  have := congrArg Subtype.val heq
  rw [arenaEdgeNbr_val hVA.1 ht h₁, arenaEdgeNbr_val hVA.1 ht h₂] at this
  exact this

/-- **One split keeps `PartsInv`.** The split of `c` by the first part `C` of `Rest` adds the new
node to `P`. -/
theorem PartsInv.step {S1 : SBDState} {P : Finset ℕ} {C mapOut : List ℕ} {K : Finset ℕ}
    {Rest : List (List ℕ × Finset ℕ)} {hVA : S.ValidAdh G}
    (hJ : PartsInv G k s c Kb S P ((C, K) :: Rest) hVA)
    (hC : SideOk G k Kb K) (hnd : ((C, K) :: Rest).map Prod.fst |>.flatten.Nodup)
    (hSp : IsSplitState S S1 c C mapOut) (hVA1 : S1.ValidAdh G) :
    PartsInv G k s c Kb S1 (insert S.nodeNext P) Rest hVA1 := by
  classical
  have hV := hVA.1
  let pN : S.ActiveNode := ⟨c, (hJ.inv.act c hJ.mem).1, (hJ.inv.act c hJ.mem).2⟩
  have ht : 2 ≤ S.activeTree.degree pN := hJ.inv.int pN hJ.mem
  have hfl : (((C, K) :: Rest).map Prod.fst).flatten = C ++ (Rest.map Prod.fst).flatten := by
    simp
  have memC : ∀ e ∈ C, e ∈ (((C, K) :: Rest).map Prod.fst).flatten := fun e he => by
    rw [hfl]; exact List.mem_append_left _ he
  have memR : ∀ e ∈ (Rest.map Prod.fst).flatten,
      e ∈ (((C, K) :: Rest).map Prod.fst).flatten := fun e he => by
    rw [hfl]; exact List.mem_append_right _ he
  have hdisj : ∀ e ∈ (Rest.map Prod.fst).flatten, e ∉ C := by
    intro e he heC
    rw [hfl] at hnd
    exact List.disjoint_of_nodup_append hnd heC he
  have hkeep0 := hJ.keep (C, K) (List.mem_cons_self ..)
  have hCsub : C.toFinset ⊆ S.torsoEdgeSet pN.1 := hkeep0.1
  have hK : hVA.1.toSBD.expandTorso pN (C.toFinset.image (arenaEdgeNbr hVA.1 pN ht)) = K :=
    (expandTorso_image_eq hVA.1 pN ht hCsub).trans hkeep0.2
  have hsub := image_arenaEdgeNbr_subset hVA.1 pN ht hCsub
  have hinv := hJ.inv.split_old (X' := {c}) (cN := pN) hJ.mem ht hSp hVA1
    (fun _ _ hx _ => hx) (by rw [hK]; exact Or.inr ⟨hC.cwl, hC.kwl⟩)
    (fun _ => ⟨fun v₁ h₁ v₂ h₂ hn₁ hn₂ => by
        obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp h₂
        rw [side_arenaEdgeNbr hVA.1 ht (hCsub he₁)] at hn₁
        rw [side_arenaEdgeNbr hVA.1 ht (hCsub he₂)] at hn₂
        have := hJ.oneRest e₁ (memC e₁ (List.mem_toFinset.mp he₁)) e₂
          (memC e₂ (List.mem_toFinset.mp he₂)) hn₁ hn₂
        apply Subtype.ext
        rw [arenaEdgeNbr_val hVA.1 ht (hCsub he₁), arenaEdgeNbr_val hVA.1 ht (hCsub he₂)]
        exact this,
      fun h => (h (by rw [hK]; exact hC.cwl)).elim⟩)
    (fun h => (h (Finset.mem_singleton_self c)).elim)
    (((hVA.1.toSBD.lam_torso ht hsub).trans (congrArg G.lam hK)).trans_le hC.lam)
  have hkeep1 : ∀ e ∈ (Rest.map Prod.fst).flatten, e ∈ S1.torsoEdgeSet c ∧
      S1.nbrOf e = S.nbrOf e ∧ sideOf G S1 (S1.nbrOf e) c = sideOf G S (S.nbrOf e) c :=
    fun e he => by
      obtain ⟨C', hC', heC'⟩ := List.mem_flatten.mp he
      obtain ⟨CK, hCK, rfl⟩ := List.mem_map.mp hC'
      have hk := hJ.keep CK (List.mem_cons_of_mem _ hCK)
      exact hSp.unsplit_side hVA (hk.1 (List.mem_toFinset.mpr heC')) (hdisj e he)
  refine ⟨hinv, Finset.mem_insert_of_mem hJ.mem, ?_, ?_, ?_⟩
  · intro CK hCK
    have hk := hJ.keep CK (List.mem_cons_of_mem _ hCK)
    have hmem : ∀ e ∈ CK.1, e ∈ (Rest.map Prod.fst).flatten := fun e he =>
      List.mem_flatten.mpr ⟨CK.1, List.mem_map_of_mem hCK, he⟩
    refine ⟨fun e he => (hkeep1 e (hmem e (List.mem_toFinset.mp he))).1, ?_⟩
    rw [← hk.2]
    unfold partSide
    refine Finset.biUnion_congr rfl fun e he => ?_
    obtain ⟨-, u2, u3⟩ := hkeep1 e (hmem e (List.mem_toFinset.mp he))
    exact u3
  · intro e₁ he₁ e₂ he₂ hn₁ hn₂
    obtain ⟨-, a2, a3⟩ := hkeep1 e₁ he₁
    obtain ⟨-, b2, b3⟩ := hkeep1 e₂ he₂
    rw [a3] at hn₁
    rw [b3] at hn₂
    rw [a2, b2]
    exact hJ.oneRest e₁ (memR e₁ he₁) e₂ (memR e₂ he₂) hn₁ hn₂
  · intro pN1 v' hpN1 hv
    rcases hSp.nbr_cases hVA ht hVA1 pN1 hpN1 v' hv with ⟨-, hs⟩ | ⟨v, hvv, hadj, hvC, hs⟩
    · rw [hs, hkeep0.2]
      rcases hC.good with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [hs]
      rcases hJ.center pN v rfl hadj with h | h | ⟨e, he, hev⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rw [hfl, List.mem_append] at he
        rcases he with he | he
        · exfalso
          refine hvC (Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he, Subtype.ext ?_⟩)
          rw [arenaEdgeNbr_val hVA.1 ht (hCsub (List.mem_toFinset.mpr he))]
          exact hev
        · exact Or.inr (Or.inr ⟨e, he, ((hkeep1 e he).2.1.trans hev).trans hvv⟩)

/-- A chain of splits adds one node number for each split. -/
lemma _root_.MinorDecomp.SplitChain.nodeNext_eq {t : ℕ} {Cs : List (List ℕ)}
    (hc : SplitChain G S t Cs S') : S'.nodeNext = S.nodeNext + Cs.length := by
  induction hc with
  | nil => rfl
  | cons hSp _ _ ih => rw [ih, hSp.nodeNext_eq, List.length_cons]; wr_omega

/-- **The splits keep `PartsInv`**, with the new nodes added to `P`. -/
theorem PartsInv.chain {Rest : List (List ℕ × Finset ℕ)}
    (hc : SplitChain G S c (Rest.map Prod.fst) S') :
    ∀ {P : Finset ℕ} {hVA : S.ValidAdh G}, PartsInv G k s c Kb S P Rest hVA →
      (∀ CK ∈ Rest, SideOk G k Kb CK.2) → (Rest.map Prod.fst).flatten.Nodup →
      ∀ hVA' : S'.ValidAdh G,
      PartsInv G k s c Kb S' (P ∪ Finset.Ico S.nodeNext S'.nodeNext) [] hVA' := by
  induction Rest generalizing S with
  | nil =>
    intro P hVA hJ _ _ hVA'
    cases hc with
    | nil =>
      rw [Finset.Ico_self, Finset.union_empty]
      exact hJ
  | cons CK Rest ih =>
    intro P hVA hJ hok hnd hVA'
    obtain ⟨C, K⟩ := CK
    cases hc with
    | @cons _ S₁ _ _ _ _ _ hSp hVA1 rest =>
      have hJ1 := hJ.step (hok (C, K) (List.mem_cons_self ..)) hnd hSp hVA1
      have hnd1 : (Rest.map Prod.fst).flatten.Nodup := by
        have : (((C, K) :: Rest).map Prod.fst).flatten = C ++ (Rest.map Prod.fst).flatten := by
          simp
        rw [this] at hnd; exact hnd.of_append_right
      have h := ih rest hJ1 (fun CK' hCK' => hok CK' (List.mem_cons_of_mem _ hCK')) hnd1 hVA'
      have hn1 := hSp.nodeNext_eq
      have hle := rest.nodeNext_eq
      have hset : insert S.nodeNext P ∪ Finset.Ico S₁.nodeNext S'.nodeNext =
          P ∪ Finset.Ico S.nodeNext S'.nodeNext := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        by_cases hx : x ∈ P
        · simp [hx]
        · simp only [hx, or_false, false_or]
          constructor <;> intro h <;> wr_omega
      rw [hset] at h
      exact h

/-- **The end.** When all parts are split off, the invariant of Main Lemma 4.4 holds again: two
bad sides toward `c` are both `Kb`, but two sides toward one node are disjoint, and the empty set
is well-linked. -/
theorem PartsInv.done {P : Finset ℕ} {hVA : S.ValidAdh G}
    (hJ : PartsInv G k s c Kb S P [] hVA) : UpInvAt G k s S P hVA := by
  refine hJ.inv.toAt fun u _ huX => ?_
  have hup : u.1 = c := Finset.mem_singleton.mp huX
  have hc : ∀ v : S.ActiveNode, S.activeTree.Adj v u →
      ¬ G.IsWellLinked (hVA.1.toSBD.edgeSide v u) → hVA.1.toSBD.edgeSide v u = Kb := by
    intro v hv hn
    rcases hJ.center u v hup hv with h | h | ⟨e, he, -⟩
    · exact absurd h hn
    · exact h
    · simp at he
  intro v₁ v₂ h₁ h₂ hn₁ hn₂
  by_contra hne
  have hd := hVA.1.toSBD.edgeSide_disjoint_of_ne h₁.symm h₂.symm hne
  rw [hc v₁ h₁ hn₁, hc v₂ h₂ hn₂] at hd
  have hK : Kb = ∅ := (Finset.disjoint_self_iff_empty _).mp hd
  exact hn₁ (by rw [hc v₁ h₁ hn₁, hK]; exact G.isWellLinked_empty)

/-- **Case 2.2 keeps the invariant**, when `p` is the center. Let `p` be a
node of `P` and `Cs` disjoint lists of arena hyperedges of `torso(p)` with `PartOk`, such that
every side toward `p` is well-linked, or is `Kb`, or belongs to a hyperedge of `Cs`. After the
splits of `p` by the lists of `Cs` in order, the invariant holds with the new nodes added to `P`. -/
theorem UpInvAt.splitParts {S0 : SBDState} {p : ℕ} {P : Finset ℕ} {hVA0 : S0.ValidAdh G}
    (hI : UpInvAt G k s S0 P hVA0) (hp : p ∈ P) {Cs : List (List ℕ)}
    (hsub : ∀ e ∈ Cs.flatten, e ∈ S0.torsoEdgeSet p)
    (hcenter : ∀ pN v : S0.ActiveNode, pN.1 = p → S0.activeTree.Adj v pN →
      G.IsWellLinked (hVA0.1.toSBD.edgeSide v pN) ∨ hVA0.1.toSBD.edgeSide v pN = Kb ∨
        ∃ e ∈ Cs.flatten, S0.nbrOf e = v.1)
    (hok : ∀ C ∈ Cs, PartOk G k S0 p Kb C) (hnd : Cs.flatten.Nodup)
    (hc : SplitChain G S0 p Cs S') (hVA' : S'.ValidAdh G) :
    UpInvAt G k s S' (P ∪ Finset.Ico S0.nodeNext S'.nodeNext) hVA' := by
  have hmap : (Cs.map fun C => (C, partSide G S0 p C)).map Prod.fst = Cs := by
    rw [List.map_map]; exact List.map_id' _
  have hJ : PartsInv G k s p Kb S0 P (Cs.map fun C => (C, partSide G S0 p C)) hVA0 := by
    refine ⟨hI.toX.mono (Finset.empty_subset _), hp, ?_, ?_, ?_⟩
    · intro CK hCK
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hCK
      exact ⟨fun e he => hsub e (List.mem_flatten.mpr ⟨C, hC, List.mem_toFinset.mp he⟩), rfl⟩
    · rw [hmap]
      have hpN := hI.act p hp
      exact (hI.toX).oneBad_edges (pN := ⟨p, hpN.1, hpN.2⟩) hp (Finset.notMem_empty _) hsub
    · rw [hmap]; exact hcenter
  rw [← hmap] at hc hnd
  refine (hJ.chain hc ?_ hnd hVA').done
  intro CK hCK
  obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hCK
  exact (hok C hC).side

end SBDState

end MinorDecomp
