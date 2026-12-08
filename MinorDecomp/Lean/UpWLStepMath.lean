module

public import MinorDecomp.Lean.UpWLLoopInv
public import MinorDecomp.Lean.UpWLPartsOk
public import MinorDecomp.Lean.SmallAdhesionCost
public import MinorDecomp.Lean.DownWLSplitOut
public import MinorDecomp.Lean.DownWLSplitMath
import MinorDecomp.Wram.FastArithHook

/-!
# One step of the loop of Main Lemma 4.4: the measures

Each step of the loop keeps the invariant `UpLoopInv` and lowers the measure
`upMeas = 2|E(G)| + |V(T)| - 2|P|` by at least one. Case 1 removes a node outside `P`, Case 2.1 adds
a node to `P`, and Cases 2.2 and 2.3 add at least one new node, which is in `P`.

The time of Case 1 is linear in the size of the torso of the node `t` that it contracts. We pay
for it with the potential `upPsi`, the sum of the sizes of the torsos of the internal nodes
outside `P`: no step changes these torsos, and Case 1 removes `t` from the sum (`UpStepOk`).

The facts of a step are in `UpStepOk`: the invariant after the step, the drop of the measure,
and the drop of the potential. The theorems `UpLoopInv.contract_ok`, `insert_ok`, `chip_ok` and
`case22_ok` give them for the four cases, from the posts of the programs of the cases.
-/

public section

namespace MinorDecomp

namespace SBDState

open Finset

variable {G : HGraph ℕ ℕ} {S S' S0 : SBDState} {k s : ℕ} {q : List ℕ} {i : ℕ} {ps : List ℕ}

/-- The internal nodes outside `P`. -/
@[expose] def upOut (S0 S : SBDState) (ps : List ℕ) : Finset ℕ :=
  S.activeSet.filter fun x => S.nIsLeaf.getD x 0 = 0 ∧ x ∉ upP S0 S ps

/-- The potential of Case 1: the sum of the sizes of the torsos of the internal nodes outside
`P`. -/
@[expose] def upPsi (S0 S : SBDState) (ps : List ℕ) : ℕ :=
  ∑ x ∈ upOut S0 S ps, S.nSize.getD x 0

/-- The measure of the loop: `2|E(G)| + |V(T)| - 2|P|`. -/
@[expose] def upMeas (G : HGraph ℕ ℕ) (S0 S : SBDState) (ps : List ℕ) : ℕ :=
  2 * G.edges.card + S.activeSet.card - 2 * (upP S0 S ps).card

lemma mem_upOut {ps : List ℕ} {x : ℕ} :
    x ∈ upOut S0 S ps ↔ x ∈ S.activeSet ∧ S.nIsLeaf.getD x 0 = 0 ∧ x ∉ upP S0 S ps := by
  simp [upOut]

/-- **The facts of a step**: the invariant after it, the drop of the measure, and a drop of `c`
of the potential. -/
structure UpStepOk (G : HGraph ℕ ℕ) (k s : ℕ) (S0 : SBDState) (q : List ℕ) (i : ℕ)
    (S : SBDState) (ps : List ℕ) (S' : SBDState) (ps' : List ℕ) (c : ℕ) : Prop where
  inv : UpLoopInv G k s S0 q i S' ps'
  meas : upMeas G S0 S' ps' + 1 ≤ upMeas G S0 S ps
  pot : upPsi S0 S' ps' + c ≤ upPsi S0 S ps

lemma UpLoopInv.upP_sub (hJ : UpLoopInv G k s S0 q i S ps) : upP S0 S ps ⊆ S.activeSet :=
  fun x hx => mem_activeSet.mpr (hJ.inv.act x hx)

/-- The potential does not grow when the internal nodes outside `P` keep their sizes and no new
one comes. -/
lemma upPsi_le {ps' : List ℕ} (hsub : upOut S0 S' ps' ⊆ upOut S0 S ps)
    (hsz : ∀ x ∈ upOut S0 S' ps', S'.nSize.getD x 0 = S.nSize.getD x 0) :
    upPsi S0 S' ps' ≤ upPsi S0 S ps := by
  unfold upPsi
  rw [Finset.sum_congr rfl hsz]
  exact Finset.sum_le_sum_of_subset hsub

/-- The potential drops by the size of `t` when `t` leaves the internal nodes outside `P`. -/
lemma upPsi_add_le {ps' : List ℕ} {t : ℕ} (ht : t ∈ upOut S0 S ps)
    (hsub : upOut S0 S' ps' ⊆ (upOut S0 S ps).erase t)
    (hsz : ∀ x ∈ upOut S0 S' ps', S'.nSize.getD x 0 = S.nSize.getD x 0) :
    upPsi S0 S' ps' + S.nSize.getD t 0 ≤ upPsi S0 S ps := by
  unfold upPsi
  rw [Finset.sum_congr rfl hsz, ← Finset.sum_erase_add _ _ ht]
  exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset hsub) _

/-- The potential is at most the sum of the sizes of all internal torsos. -/
lemma upPsi_le_sum_saF : upPsi S0 S ps ≤ ∑ x ∈ S.activeSet, saF S x := by
  unfold upPsi
  calc ∑ x ∈ upOut S0 S ps, S.nSize.getD x 0 = ∑ x ∈ upOut S0 S ps, saF S x :=
        Finset.sum_congr rfl fun x hx => by
          unfold saF; simp only [(mem_upOut.mp hx).2.1, ↓reduceIte]
    _ ≤ ∑ x ∈ S.activeSet, saF S x :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The measure is at most `4|E(G)|`, as a decomposition has at most `2|E(G)|` nodes. -/
lemma upMeas_le (hJ : UpLoopInv G k s S0 q i S ps) : upMeas G S0 S ps ≤ 4 * G.edges.card := by
  have := hJ.va.1.card_active_le
  unfold upMeas; wr_omega

/-! ## Case 1 -/

/-- **Case 1 is a step.** The measure drops by one, as `t` leaves the tree, and the potential
drops by the size of `t`. -/
theorem UpLoopInv.contract_ok (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hE : (hJ.va.1.toSBD.torso pN).edges.card ≤ 2 ^ (2 * k) + 1) {te : ℕ}
    (hte : te = S.nParEdge.getD tN.1 0) (hC : IsContractedState S S' te tN.1 pN.1)
    (hVA' : S'.ValidAdh G) : UpStepOk G k s S0 q i S ps S' ps (S.nSize.getD tN.1 0) := by
  have hJ' := hJ.contract hq htq ht htP hpar hE hte hC hVA'
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hmark : upP S0 S' ps = upP S0 S ps := by unfold upP; rw [hC.nodeNext_eq]
  have hact : S'.activeSet = S.activeSet.erase tN.1 := by
    ext x
    rw [Finset.mem_erase, mem_activeSet, mem_activeSet, hC.capN_eq]
    by_cases hx : x = tN.1
    · subst hx; rw [hC.nActive_u]; simp
    · rw [hC.nActive_other x hx]; simp [hx]
  have htA : tN.1 ∈ S.activeSet := mem_activeSet.mpr ⟨tN.2.1, tN.2.2⟩
  have hPA : upP S0 S ps ⊆ S.activeSet.erase tN.1 := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => htP (h ▸ hx), hJ.upP_sub hx⟩
  have hc1 := Finset.card_le_card hPA
  rw [Finset.card_erase_of_mem htA] at hc1
  have hc2 := hJ.va.1.card_active_le
  have hApos : 1 ≤ S.activeSet.card := Finset.card_pos.mpr ⟨_, htA⟩
  refine ⟨hJ', ?_, ?_⟩
  · unfold upMeas
    rw [hmark, hact, Finset.card_erase_of_mem htA]
    wr_omega
  · have htl : S.nIsLeaf.getD tN.1 0 = 0 := (hJ.va.1.two_le_degree_iff tN).mp ht
    have htO : tN.1 ∈ upOut S0 S ps := mem_upOut.mpr ⟨htA, htl, htP⟩
    have hne : ∀ x ∈ upOut S0 S' ps, x ≠ tN.1 := fun x hx h => by
      have := (mem_activeSet.mp (mem_upOut.mp hx).1).2
      rw [h, hC.nActive_u] at this
      exact absurd this (by norm_num)
    refine upPsi_add_le htO (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hxA, hxl, hxP⟩ := mem_upOut.mp hx
      have hxt := hne x hx
      rw [hact] at hxA
      rw [hmark] at hxP
      refine Finset.mem_erase.mpr ⟨hxt, mem_upOut.mpr ⟨(Finset.mem_erase.mp hxA).2, ?_, hxP⟩⟩
      rw [← hC.nIsLeaf_eq x hxt]; exact hxl
    · have hxt := hne x hx
      have hxp : x ≠ pN.1 := fun h => by
        have := (mem_upOut.mp hx).2.2
        rw [hmark, h] at this
        exact this hp
      exact hC.nSize_other x hxt hxp

/-! ## Case 2.1 -/

/-- **Case 2.1 is a step.** The measure drops by two, as `t` goes into `P`. -/
theorem UpLoopInv.insert_ok (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hkwl : G.IsKWellLinked k (hJ.va.1.toSBD.edgeSide pN tN)) :
    UpStepOk G k s S0 q i S ps S (ps.set tN.1 1) 0 := by
  have hJ' := hJ.insert hq htq ht htP hpar hkwl
  have hmark : upP S0 S (ps.set tN.1 1) = Insert.insert tN.1 (upP S0 S ps) := by
    ext x
    rw [Finset.mem_insert, mem_upP, mem_upP]
    have hlt : tN.1 < ps.length := by rw [hJ.ps_len]; exact tN.2.1
    have htn : tN.1 < S.nodeNext := hJ.va.1.active_lt tN.1 tN.2.1 tN.2.2
    by_cases hx : x = tN.1
    · subst hx
      simp [List.getD_eq_getElem?_getD, hlt, htn]
    · simp [List.getD_eq_getElem?_getD, Ne.symm hx, hx]
  have hc1 := Finset.card_le_card hJ'.upP_sub
  rw [hmark, Finset.card_insert_of_notMem htP] at hc1
  have hc2 := hJ.va.1.card_active_le
  refine ⟨hJ', ?_, ?_⟩
  · unfold upMeas
    rw [hmark, Finset.card_insert_of_notMem htP]
    wr_omega
  · refine Nat.add_zero _ ▸ upPsi_le (fun x hx => ?_) (fun _ _ => rfl)
    obtain ⟨hxA, hxl, hxP⟩ := mem_upOut.mp hx
    rw [hmark, Finset.mem_insert, not_or] at hxP
    exact mem_upOut.mpr ⟨hxA, hxl, hxP.2⟩

/-! ## Splits -/

/-- The set `P` after splits that make the nodes `[S.nodeNext, S'.nodeNext)`. -/
lemma upP_splits (hn0 : S0.nodeNext ≤ S.nodeNext) (hnext : S.nodeNext ≤ S'.nodeNext) :
    upP S0 S' ps = upP S0 S ps ∪ Finset.Ico S.nodeNext S'.nodeNext := by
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

/-- **Splits are a step.** Splits of a node of `P` that make at least one new node, keep the old
nodes active as they were, and keep the sizes of the old nodes outside `P`, lower the measure
and do not raise the potential. -/
theorem UpLoopInv.splits_ok (hJ : UpLoopInv G k s S0 q i S ps)
    (hJ' : UpLoopInv G k s S0 q i S' ps) (hcap : S'.capN = S.capN)
    (hlt : S.nodeNext < S'.nodeNext)
    (hold : ∀ x < S.nodeNext, S'.nActive.getD x 0 = S.nActive.getD x 0 ∧
      S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0)
    (hnew : ∀ x, S.nodeNext ≤ x → x < S'.nodeNext → S'.nActive.getD x 0 = 1)
    (hsz : ∀ x < S.nodeNext, x ∉ upP S0 S ps → S'.nSize.getD x 0 = S.nSize.getD x 0) :
    UpStepOk G k s S0 q i S ps S' ps 0 := by
  have hV := hJ.va.1
  have hV' := hJ'.va.1
  have hmark := upP_splits (ps := ps) hJ.nn hlt.le
  have hnc' := hV'.nodeNext_le
  have hact : S'.activeSet = S.activeSet ∪ Finset.Ico S.nodeNext S'.nodeNext := by
    ext x
    rw [Finset.mem_union, mem_activeSet, mem_activeSet, Finset.mem_Ico, hcap]
    by_cases hx : x < S.nodeNext
    · rw [(hold x hx).1]
      simp only [not_le.mpr hx, false_and, or_false]
    · have hS : ¬ (x < S.capN ∧ S.nActive.getD x 0 = 1) := fun h =>
        hx (hV.active_lt x h.1 h.2)
      simp only [hS, false_or]
      constructor
      · rintro ⟨h1, h2⟩
        have := hV'.active_lt x (hcap ▸ h1) h2
        exact ⟨by wr_omega, this⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← hcap]; wr_omega, hnew x h1 h2⟩
  have hdA : Disjoint S.activeSet (Finset.Ico S.nodeNext S'.nodeNext) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := hV.active_lt x (mem_activeSet.mp hx).1 (mem_activeSet.mp hx).2
    rw [Finset.mem_Ico] at hx'
    wr_omega
  have hdP : Disjoint (upP S0 S ps) (Finset.Ico S.nodeNext S'.nodeNext) :=
    Finset.disjoint_of_subset_left hJ.upP_sub hdA
  have hcA : S'.activeSet.card = S.activeSet.card + (S'.nodeNext - S.nodeNext) := by
    rw [hact, Finset.card_union_of_disjoint hdA, Nat.card_Ico]
  have hcP : (upP S0 S' ps).card = (upP S0 S ps).card + (S'.nodeNext - S.nodeNext) := by
    rw [hmark, Finset.card_union_of_disjoint hdP, Nat.card_Ico]
  have hc1 := Finset.card_le_card hJ'.upP_sub
  have hc2 := hV'.card_active_le
  refine ⟨hJ', ?_, ?_⟩
  · unfold upMeas
    rw [hcA, hcP] at *
    rw [hcA, hcP]
    wr_omega
  · refine Nat.add_zero _ ▸ upPsi_le (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hxA, hxl, hxP⟩ := mem_upOut.mp hx
      rw [hmark, Finset.mem_union, not_or, Finset.mem_Ico] at hxP
      rw [hact, Finset.mem_union, Finset.mem_Ico] at hxA
      have hxn : x < S.nodeNext := by
        rcases hxA with h | h
        · exact hV.active_lt x (mem_activeSet.mp h).1 (mem_activeSet.mp h).2
        · exact absurd h hxP.2
      refine mem_upOut.mpr ⟨?_, ?_, hxP.1⟩
      · rcases hxA with h | h
        · exact h
        · exact absurd h hxP.2
      · rw [← (hold x hxn).2]; exact hxl
    · obtain ⟨hxA, -, hxP⟩ := mem_upOut.mp hx
      rw [hmark, Finset.mem_union, not_or, Finset.mem_Ico] at hxP
      have hxn : x < S.nodeNext := by
        have := hV'.active_lt x (mem_activeSet.mp hxA).1 (mem_activeSet.mp hxA).2
        by_contra h
        exact hxP.2 ⟨by wr_omega, this⟩
      exact hsz x hxn hxP.1

/-- **New nodes along a chain of splits.** Along splits of a node `c`, the number of nodes grows
by the number of splits, the new nodes are active, and the old nodes other than `c` keep their
sizes. -/
theorem _root_.MinorDecomp.SplitChain.keep {c : ℕ} {Cs : List (List ℕ)}
    (hc : SplitChain G S c Cs S') : S.Valid G →
    S'.nodeNext = S.nodeNext + Cs.length ∧
    (∀ x, S.nodeNext ≤ x → x < S'.nodeNext → S'.nActive.getD x 0 = 1) ∧
    (∀ x < S.nodeNext, x ≠ c → S'.nSize.getD x 0 = S.nSize.getD x 0) := by
  induction hc with
  | nil => intro _; exact ⟨by simp, fun x h1 h2 => by wr_omega, fun _ _ _ => rfl⟩
  | @cons S S₁ S' t C Cs mapOut hSp hVA1 rest ih =>
    intro hV
    obtain ⟨n1, a1, z1⟩ := ih hVA1.1
    obtain ⟨-, -, -, o1, -⟩ := rest.old hVA1.1
    have hn := hSp.nodeNext_eq
    refine ⟨by rw [n1, hn, List.length_cons]; wr_omega, fun x hx1 hx2 => ?_, fun x hx hxc => ?_⟩
    · by_cases hx : x = S.nodeNext
      · subst hx
        rw [(o1 S.nodeNext (by wr_omega)).1]
        exact hSp.nActive_tC
      · exact a1 x (by wr_omega) hx2
    · rw [z1 x (by wr_omega) hxc]
      exact hSp.nSize_other x hxc (by wr_omega)

/-! ## Case 2.3 -/

/-- **Case 2.3 is a step**, from a multiplicity-`3`-violator of Lemma 10.1 and the split by its
first two hyperedges. -/
theorem UpLoopInv.chip_ok (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hpd : 2 ≤ S.activeTree.degree pN) {mb : List ℕ} (hnd : mb.Nodup)
    (hv : S.hg.toHGraph.IsMultViolator 3 mb.toFinset)
    (hR : ∀ e ∈ mb, e ∈ kpR S.eToH S.hNode pN.1) {mapOut : List ℕ}
    (hSp : IsSplitState S S' pN.1 (mb.take 2) mapOut) (hVA' : S'.ValidAdh G) :
    UpStepOk G k s S0 q i S ps S' ps 0 := by
  have hV := hJ.va.1
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hX : mb.toFinset ⊆ S.torsoEdgeSet pN.1 := by
    intro e he
    rw [← hV.edgesIn_kpR_eq pN hpd, HGraph.mem_edgesIn]
    exact ⟨hv.1 he, hR e (List.mem_toFinset.mp he)⟩
  have hCX : (mb.take 2).toFinset ⊆ mb.toFinset := fun e he =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp he))
  have hC2 : (mb.take 2).toFinset.card = 2 := by
    have h4 : mb.length = 4 := by
      rw [← List.toFinset_card_of_nodup hnd]; exact hv.2.1
    rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take, h4]
    rfl
  have hJ' := hJ.chip hq htq ht htP hpar hX hv hCX hC2 hSp hVA'
  have hn := hSp.nodeNext_eq
  refine hJ.splits_ok hJ' hSp.capN_eq (by wr_omega)
    (fun x hx => ⟨hSp.nActive_other x hx.ne, hSp.nIsLeaf_other x hx.ne⟩)
    (fun x h1 h2 => ?_) (fun x hx hxP => hSp.nSize_other x (fun h => hxP (h ▸ hp)) hx.ne)
  have : x = S.nodeNext := by wr_omega
  rw [this]; exact hSp.nActive_tC

/-! ## Case 2.2 -/

/-- If more hyperedges than parts are listed, some part has at least two hyperedges. -/
lemma filter_two_le_ne_nil : ∀ {Es : List (List ℕ)}, Es.length < Es.flatten.length →
    Es.filter (fun C => 2 ≤ C.length) ≠ []
  | [], h => by simp at h
  | C :: Es, h => by
    intro hnil
    rw [List.filter_cons] at hnil
    by_cases hC : 2 ≤ C.length
    · simp [hC] at hnil
    · simp only [hC, decide_false] at hnil
      simp only [List.length_cons, List.flatten_cons, List.length_append] at h
      exact filter_two_le_ne_nil (by wr_omega) hnil

/-- **Case 2.2 is a step**, from the splits of Lemma 8.4 by the parts of Lemma 10.1. When the
last part has one hyperedge, the splits are those of the parts with at least two hyperedges, and
`hne1` says there is one. -/
theorem UpLoopInv.case22_ok (hJ : UpLoopInv G k s S0 q i S ps) (hq : S0.IsTopOrder q)
    {tN pN : S.ActiveNode} (htq : tN.1 = q.getD i 0) (ht : 2 ≤ S.activeTree.degree tN)
    (htP : tN.1 ∉ upP S0 S ps) (hpar : S.parNode tN.1 = pN.1)
    (hpd : 2 ≤ S.activeTree.degree pN) {e_t : ℕ}
    (he_t : e_t ∈ S.torsoEdgeSet pN.1) (htN : arenaEdgeNbr hJ.va.1 pN hpd e_t = tN)
    {Es : List (List ℕ)} {Lst : List ℕ} (hQ : KpParts S k pN.1 e_t (Es ++ [Lst]))
    {off : List ℕ} {n : ℕ}
    (hcsr : csrBigParts off (e_t :: Es.flatten) n = Es.filter fun C => 2 ≤ C.length)
    (hne1 : S.nDeg.getD pN.1 0 - (e_t :: Es.flatten).length = 1 →
      Es.filter (fun C => 2 ≤ C.length) ≠ [])
    (hst : (S.nDeg.getD pN.1 0 - (e_t :: Es.flatten).length = 1 ∧
        SplitChain G S pN.1 (csrBigParts off (e_t :: Es.flatten) n) S') ∨
      ∃ (S1 : SBDState) (mapOut1 : List ℕ),
        IsSplitState S S1 pN.1 (e_t :: Es.flatten) mapOut1 ∧ S1.ValidAdh G ∧
        (e_t :: Es.flatten).length ≤ mapOut1.length ∧
        SplitChain G S1 S.nodeNext
          (csrBigParts off (mapOut1.take (e_t :: Es.flatten).length) n) S')
    (hVA' : S'.ValidAdh G) : UpStepOk G k s S0 q i S ps S' ps 0 := by
  have hV := hJ.va.1
  have hp : pN.1 ∈ upP S0 S ps := hpar ▸ hJ.par_mem hq htq ht htP
  have hJ' := hJ.case22 hq htq ht htP hpar hpd he_t htN hQ hcsr hst hVA'
  have hfacts : S'.capN = S.capN ∧ S.nodeNext < S'.nodeNext ∧
      (∀ x < S.nodeNext, S'.nActive.getD x 0 = S.nActive.getD x 0 ∧
        S'.nIsLeaf.getD x 0 = S.nIsLeaf.getD x 0) ∧
      (∀ x, S.nodeNext ≤ x → x < S'.nodeNext → S'.nActive.getD x 0 = 1) ∧
      (∀ x < S.nodeNext, x ≠ pN.1 → S'.nSize.getD x 0 = S.nSize.getD x 0) := by
    rcases hst with ⟨hrem, hc⟩ | ⟨S1, mapOut1, hSp, hVA1, -, hc⟩
    · obtain ⟨a, -, -, d, -⟩ := hc.old hV
      obtain ⟨n1, a1, z1⟩ := hc.keep hV
      have hlen : 1 ≤ (csrBigParts off (e_t :: Es.flatten) n).length := by
        rw [hcsr]
        exact List.length_pos_iff.mpr (hne1 hrem)
      exact ⟨a, by wr_omega, d, a1, z1⟩
    · obtain ⟨a, -, -, d, -⟩ := hc.old hVA1.1
      obtain ⟨n1, a1, z1⟩ := hc.keep hVA1.1
      have hn := hSp.nodeNext_eq
      refine ⟨a.trans hSp.capN_eq, by wr_omega, fun x hx => ?_, fun x h1 h2 => ?_,
        fun x hx hxp => ?_⟩
      · have hxn : x ≠ S.nodeNext := by wr_omega
        obtain ⟨d1, d2⟩ := d x (by wr_omega)
        exact ⟨d1.trans (hSp.nActive_other x hxn), d2.trans (hSp.nIsLeaf_other x hxn)⟩
      · by_cases hx : x = S.nodeNext
        · subst hx
          rw [(d S.nodeNext (by wr_omega)).1]
          exact hSp.nActive_tC
        · exact a1 x (by wr_omega) h2
      · rw [z1 x (by wr_omega) (by wr_omega)]
        exact hSp.nSize_other x hxp (by wr_omega)
  obtain ⟨hcap, hlt, hold, hnew, hsz⟩ := hfacts
  exact hJ.splits_ok hJ' hcap hlt hold hnew
    (fun x hx hxP => hsz x hx fun h => hxP (h ▸ hp))

end SBDState

end MinorDecomp
