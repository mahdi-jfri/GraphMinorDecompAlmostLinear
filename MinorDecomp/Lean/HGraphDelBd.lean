module

public import MinorDecomp.Lean.HGraphStore
import MinorDecomp.Wram.FastArithHook

/-!
# Dynamic Word-RAM hypergraph deletion and boundary computation (Korhonen, Lemmas 3.9–3.10)

This file completes **Korhonen, Lemma 3.9 (`lem:hypergraph_impl1`)** and proves **Korhonen,
Lemma 3.10 (`lem:hypergraph_impl2`)** on `HGStore` (`MinorDecomp/Lean/HGraphStore.lean`):

* `hgUnlinkSlot`: unlink one incidence slot `s` from its vertex's DLL in `O(1)` time.
* `hgDelEdge` (**Lemma 3.9, part 3**): delete an active hyperedge `e` in `O(|V(e)| + 1)` time.
* `hgMarkEdge`: mark vertices of one hyperedge `e` into `vMark` and push new vertices to `vOut`,
  in `O(|V(e)| + 1)` time.
* `hgCollectBd`: collect `bd(C)` from `vOut` and reset `vMark` to all zeros, in `O(|V(C)| + 1)` time.
* `hgComputeBd` (**Lemma 3.10**): compute duplicate-free lists for `V(C)` and `bd(C)` in
  `O(∑_{e ∈ C} (|V(e)| + 1) + 1) = O(|C| · (rank(G) + 1) + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-! ## Lemma 3.9, Part 3: `hgUnlinkSlot` and `hgDelEdge` (`O(|V(e)| + 1)`) -/

/-- Pure helper: unlink a single slot `s` from its vertex `v = S.incV.getD s 0`'s DLL and
decrement `vDeg[v]` and `totalInc`. -/
def HGState.unlinkSlot (S : HGState) (s : ℕ) : HGState :=
  let v := S.incV.getD s 0
  let prv := S.viPrev.getD s 0
  let nxt := S.viNext.getD s 0
  { S with
    totalInc := S.totalInc - 1
    vDeg := S.vDeg.set v (S.vDeg.getD v 0 - 1)
    vIncHead := if prv = 0 then S.vIncHead.set v nxt else S.vIncHead
    viNext := if prv = 0 then S.viNext else S.viNext.set prv nxt
    viPrev := if nxt = 0 then S.viPrev else S.viPrev.set nxt prv }

/-- Pure helper: unlink a list of slots `slots` in order. -/
def HGState.unlinkSlots (S : HGState) : List ℕ → HGState
  | [] => S
  | s :: rest => (S.unlinkSlot s).unlinkSlots rest

/-- Pure state update for `hgDelEdge`: unlink all slots of `e`, then deactivate `e`. -/
def HGState.delEdge (S : HGState) (e : ℕ) : HGState :=
  let S1 := S.unlinkSlots (S.eSlots e)
  { S1 with
    numEdges := S1.numEdges - 1
    eActive := S1.eActive.set e 0
    eSize := S1.eSize.set e 0
    eIncHead := S1.eIncHead.set e 0 }

/-- Invariant during the unlinking loop of `hgDelEdge e`: `done` slots of `e` have been unlinked
from their vertices' DLLs, while `rem` slots remain. -/
structure HGState.DelLoopInv (S₀ S : HGState) (e : ℕ) (done rem : List ℕ) : Prop where
  split : S₀.eSlots e = done ++ rem
  same_capV : S.capV = S₀.capV
  same_capE : S.capE = S₀.capE
  same_capI : S.capI = S₀.capI
  same_edgeNext : S.edgeNext = S₀.edgeNext
  same_incNext : S.incNext = S₀.incNext
  same_numEdges : S.numEdges = S₀.numEdges
  same_vMark : S.vMark = S₀.vMark
  same_eActive : S.eActive = S₀.eActive
  same_eSize : S.eSize = S₀.eSize
  same_eIncHead : S.eIncHead = S₀.eIncHead
  same_eMark : S.eMark = S₀.eMark
  same_incV : S.incV = S₀.incV
  same_incE : S.incE = S₀.incE
  same_eiNext : S.eiNext = S₀.eiNext
  len_vDeg : S.vDeg.length = S₀.capV
  len_vIncHead : S.vIncHead.length = S₀.capV
  len_viPrev : S.viPrev.length = S₀.capI
  len_viNext : S.viNext.length = S₀.capI
  totalInc_eq : S.totalInc + done.length = S₀.totalInc
  vDLL : ∀ v < S₀.capV,
    ValidDLL (S.vIncHead.getD v 0) S.viPrev S.viNext S₀.incNext (S.vSlots v) ∧
    (S.vSlots v).length = S.vDeg.getD v 0 ∧
    ∀ s, s ∈ S.vSlots v ↔ s ∈ S₀.vSlots v ∧ s ∉ done

lemma HGState.delLoopInv_init {S : HGState} (hV : S.Valid) (e : ℕ) :
    S.DelLoopInv S e [] (S.eSlots e) where
  split := rfl
  same_capV := rfl; same_capE := rfl; same_capI := rfl
  same_edgeNext := rfl; same_incNext := rfl; same_numEdges := rfl
  same_vMark := rfl; same_eActive := rfl; same_eSize := rfl
  same_eIncHead := rfl; same_eMark := rfl; same_incV := rfl
  same_incE := rfl; same_eiNext := rfl
  len_vDeg := hV.len_vDeg; len_vIncHead := hV.len_vIncHead
  len_viPrev := hV.len_viPrev; len_viNext := hV.len_viNext
  totalInc_eq := by simp
  vDLL v hv := ⟨(hV.vDLL v hv).1, (hV.vDLL v hv).2.1, fun _ => by simp⟩

lemma HGState.delLoopInv_step {S₀ S : HGState} (hV : S₀.Valid) {e s : ℕ}
    (he : e ∈ S₀.toHGraph.edges) {done rest : List ℕ}
    (hInv : S₀.DelLoopInv S e done (s :: rest)) :
    S₀.DelLoopInv (S.unlinkSlot s) e (done ++ [s]) rest := by
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S₀.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, _, _, heprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hs_in0 : s ∈ S₀.eSlots e := by rw [hInv.split]; simp
  have hs_not_done : s ∉ done := by
    have hnd := hsll0.nodup
    rw [hInv.split, List.nodup_append] at hnd
    exact fun hd => hnd.2.2 s hd s (List.mem_cons_self ..) rfl
  have hs_b := hsll0.bounds s hs_in0
  have ⟨he_s, hv_lt⟩ := heprops0 s hs_in0
  wr_set v := S₀.incV.getD s 0
  have hv_eq : S.incV.getD s 0 = v := by rw [hInv.same_incV]
  have hs_in_v0 : s ∈ S₀.vSlots v :=
    (hV.duality s hs_b.1 hs_b.2).mpr ⟨he_s.symm ▸ hs_in0, he_s.symm ▸ ha⟩
  have hs_in_v : s ∈ S.vSlots v := ((hInv.vDLL v hv_lt).2.2 s).mpr ⟨hs_in_v0, hs_not_done⟩
  have hdll_v := (hInv.vDLL v hv_lt).1
  have hlen_v := (hInv.vDLL v hv_lt).2.1
  have htot_ge : done.length + 1 ≤ S₀.totalInc := by
    have hsz : S₀.eSize.getD e 0 = (S₀.toHGraph.inc e).card := hV.eSize_eq_card_inc he
    have hle1 : (S₀.toHGraph.inc e).card ≤ S₀.totalInc := by
      rw [hV.totalInc_eq]; exact Finset.single_le_sum (f := fun x => (S₀.toHGraph.inc x).card) (fun _ _ => Nat.zero_le _) he
    have hle2 : done.length + 1 ≤ (S₀.eSlots e).length := by
      rw [hInv.split, List.length_append, List.length_cons]; wr_omega
    have hle3 := ((hV.eSLL e he_cap).1 ha).2.1
    wr_omega
  have hdll_v' : ValidDLL ((S.unlinkSlot s).vIncHead.getD v 0) (S.unlinkSlot s).viPrev
      (S.unlinkSlot s).viNext S₀.incNext ((S.vSlots v).erase s) := by
    have her := hdll_v.erase hs_in_v (by rw [hInv.len_viPrev]; exact hV.incNext_le)
      (by rw [hInv.len_viNext]; exact hV.incNext_le)
    have hhd' : (S.unlinkSlot s).vIncHead.getD v 0 =
        if S.viPrev.getD s 0 = 0 then S.viNext.getD s 0 else S.vIncHead.getD v 0 := by
      dsimp only [HGState.unlinkSlot]; rw [hv_eq]
      split_ifs with hp0
      · exact hg_getD_set_self (by rw [hInv.len_vIncHead]; exact hv_lt)
      · rfl
    rw [hhd']; exact her
  have hvSlots_v' : (S.unlinkSlot s).vSlots v = (S.vSlots v).erase s := by
    unfold HGState.vSlots
    have hdeg' : (S.unlinkSlot s).vDeg.getD v 0 = ((S.vSlots v).erase s).length := by
      dsimp only [HGState.unlinkSlot]
      rw [hv_eq, hg_getD_set_self (by rw [hInv.len_vDeg]; exact hv_lt),
        List.length_erase_of_mem hs_in_v, hlen_v]
    rw [hdeg']; exact hdll_v'.toValidSLL.slotWalk_eq
  have hv_other : ∀ v' < S₀.capV, v' ≠ v →
      ValidDLL ((S.unlinkSlot s).vIncHead.getD v' 0) (S.unlinkSlot s).viPrev
        (S.unlinkSlot s).viNext S₀.incNext (S.vSlots v') ∧
      (S.unlinkSlot s).vSlots v' = S.vSlots v' ∧
      (S.unlinkSlot s).vDeg.getD v' 0 = S.vDeg.getD v' 0 := by
    intro v' hv' hne
    have hdll' := (hInv.vDLL v' hv').1
    have hhd' : (S.unlinkSlot s).vIncHead.getD v' 0 = S.vIncHead.getD v' 0 := by
      dsimp only [HGState.unlinkSlot]; rw [hv_eq]
      split_ifs
      · exact hg_getD_set_ne (Ne.symm hne)
      · rfl
    have hdeg' : (S.unlinkSlot s).vDeg.getD v' 0 = S.vDeg.getD v' 0 := by
      dsimp only [HGState.unlinkSlot]; rw [hv_eq]; exact hg_getD_set_ne (Ne.symm hne)
    have hdisj : ∀ x ∈ S.vSlots v', x ∉ S.vSlots v := fun x hx hxv => by
      have hx0 := ((hInv.vDLL v' hv').2.2 x).mp hx |>.1
      have hx1 := ((hInv.vDLL v hv_lt).2.2 x).mp hxv |>.1
      exact hne (((hV.vDLL v' hv').2.2 x hx0).1.symm.trans ((hV.vDLL v hv_lt).2.2 x hx1).1)
    have hp_in : S.viPrev.getD s 0 ≠ 0 → S.viPrev.getD s 0 ∈ S.vSlots v := by
      intro hp0
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hs_in_v
      by_cases hk0 : k = 0
      · subst hk0
        have hne_s : S.vSlots v ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        have hhd_s : (S.vSlots v).head hne_s = (S.vSlots v)[0] := List.head_eq_getElem_zero hne_s
        rw [← hkeq, ← hhd_s] at hp0
        exact (hp0 (hdll_v.first_prv hne_s)).elim
      · have hst := hdll_v.step_prv (k - 1) (by wr_omega)
        have hget : (S.vSlots v)[k - 1 + 1]'(by wr_omega) = (S.vSlots v)[k]'hk := by congr 1; wr_omega
        rw [hget, hkeq] at hst
        rw [hst]; exact List.getElem_mem (by wr_omega)
    have hq_in : S.viNext.getD s 0 ≠ 0 → S.viNext.getD s 0 ∈ S.vSlots v := by
      intro hq0
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hs_in_v
      by_cases hkl : k + 1 < (S.vSlots v).length
      · have hst := hdll_v.step k hkl; rw [hkeq] at hst
        rw [hst]; exact List.getElem_mem hkl
      · have hne_s : S.vSlots v ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
        have hlast : (S.vSlots v).getLast hne_s = (S.vSlots v)[k] := by
          rw [List.getLast_eq_getElem]; congr 1; wr_omega
        rw [← hkeq, ← hlast] at hq0
        exact (hq0 (hdll_v.last_zero hne_s)).elim
    have hdll_res : ValidDLL ((S.unlinkSlot s).vIncHead.getD v' 0) (S.unlinkSlot s).viPrev
        (S.unlinkSlot s).viNext S₀.incNext (S.vSlots v') := by
      rw [hhd']
      refine hdll'.congr ?_ ?_
      · intro x hx
        dsimp only [HGState.unlinkSlot]
        split_ifs with hq0
        · rfl
        · exact hg_getD_set_ne (fun h => hdisj x hx (h ▸ hq_in hq0))
      · intro x hx
        dsimp only [HGState.unlinkSlot]
        split_ifs with hp0
        · rfl
        · exact hg_getD_set_ne (fun h => hdisj x hx (h ▸ hp_in hp0))
    refine ⟨hdll_res, ?_, hdeg'⟩
    conv_lhs => unfold HGState.vSlots
    rw [hdeg', ← (hInv.vDLL v' hv').2.1]
    exact hdll_res.toValidSLL.slotWalk_eq
  refine ⟨by rw [hInv.split]; simp,
    hInv.same_capV, hInv.same_capE, hInv.same_capI,
    hInv.same_edgeNext, hInv.same_incNext, hInv.same_numEdges,
    hInv.same_vMark, hInv.same_eActive, hInv.same_eSize,
    hInv.same_eIncHead, hInv.same_eMark, hInv.same_incV,
    hInv.same_incE, hInv.same_eiNext,
    by simp [HGState.unlinkSlot, hInv.len_vDeg],
    by dsimp only [HGState.unlinkSlot]; split_ifs <;> simp [hInv.len_vIncHead],
    by dsimp only [HGState.unlinkSlot]; split_ifs <;> simp [hInv.len_viPrev],
    by dsimp only [HGState.unlinkSlot]; split_ifs <;> simp [hInv.len_viNext],
    by dsimp only [HGState.unlinkSlot]; have := hInv.totalInc_eq; simp; wr_omega,
    fun v' hv' => ?_⟩
  by_cases heqv : v' = v
  · subst v'
    refine ⟨hvSlots_v' ▸ hdll_v', ?_, fun x => ?_⟩
    · rw [hvSlots_v', List.length_erase_of_mem hs_in_v, hlen_v]
      dsimp only [HGState.unlinkSlot]
      rw [hv_eq, hg_getD_set_self (by rw [hInv.len_vDeg]; exact hv_lt)]
    · rw [hvSlots_v', hdll_v.nodup.mem_erase_iff, (hInv.vDLL v hv_lt).2.2]
      simp only [List.mem_append, List.mem_singleton, not_or]; tauto
  · obtain ⟨hdll', hsl', hdeg'⟩ := hv_other v' hv' heqv
    refine ⟨hsl' ▸ hdll', by rw [hsl', hdeg']; exact (hInv.vDLL v' hv').2.1, fun x => ?_⟩
    rw [hsl', (hInv.vDLL v' hv').2.2]
    simp only [List.mem_append, List.mem_singleton, not_or]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨h1, h2, fun hxs => ?_⟩
      rw [hxs] at h1; exact heqv ((hV.vDLL v' hv').2.2 s h1).1.symm
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩

lemma HGState.delEdge_valid {S : HGState} (hV : S.Valid) {e : ℕ}
    (he : e ∈ S.toHGraph.edges) :
    (S.delEdge e).Valid ∧
    (S.delEdge e).toHGraph.edges = S.toHGraph.edges.erase e ∧
    ∀ e' ≠ e, (S.delEdge e).toHGraph.inc e' = S.toHGraph.inc e' := by
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have hloop : ∀ (done rem : List ℕ) (S₁ : HGState),
      S.DelLoopInv S₁ e done rem → S.DelLoopInv (S₁.unlinkSlots rem) e (done ++ rem) [] := by
    intro done rem
    induction rem generalizing done with
    | nil => intro S₁ h; simpa only [HGState.unlinkSlots, List.append_nil] using h
    | cons s rest ih =>
      intro S₁ h
      have h' := ih (done ++ [s]) (S₁.unlinkSlot s) (S.delLoopInv_step hV he h)
      simpa only [HGState.unlinkSlots, List.append_assoc, List.singleton_append] using h'
  have hInv : S.DelLoopInv (S.unlinkSlots (S.eSlots e)) e (S.eSlots e) [] := by
    simpa only [List.nil_append] using hloop [] (S.eSlots e) S (S.delLoopInv_init hV e)
  wr_set S1 := S.unlinkSlots (S.eSlots e)
  have he_ltA : e < S1.eActive.length := by rw [hInv.same_eActive, hV.len_eActive]; exact he_cap
  have he_ltS : e < S1.eSize.length := by rw [hInv.same_eSize, hV.len_eSize]; exact he_cap
  have he_ltH : e < S1.eIncHead.length := by rw [hInv.same_eIncHead, hV.len_eIncHead]; exact he_cap
  have heSlots_e : (S.delEdge e).eSlots e = [] := by
    unfold HGState.eSlots HGState.delEdge
    rw [hg_getD_set_self he_ltS]; rfl
  have heSlots_other : ∀ e' ≠ e, (S.delEdge e).eSlots e' = S.eSlots e' := fun e' hne => by
    unfold HGState.eSlots HGState.delEdge
    rw [hg_getD_set_ne (Ne.symm hne), hg_getD_set_ne (Ne.symm hne),
      hInv.same_eSize, hInv.same_eIncHead, hInv.same_eiNext]
  have hvSlots_eq : ∀ v, (S.delEdge e).vSlots v = S1.vSlots v := fun _ => rfl
  have hedges_eq : (S.delEdge e).toHGraph.edges = S.toHGraph.edges.erase e := by
    ext e'
    rw [Finset.mem_erase, HGState.toHGraph, HGState.toHGraph, Finset.mem_filter, Finset.mem_filter,
      Finset.mem_range, Finset.mem_range]
    dsimp only [HGState.delEdge]
    rw [hInv.same_edgeNext]
    by_cases heq : e' = e
    · subst heq; rw [hg_getD_set_self he_ltA]; simp
    · rw [hg_getD_set_ne (Ne.symm heq), hInv.same_eActive]; simp [heq]
  have hinc_other : ∀ e' ≠ e, (S.delEdge e).toHGraph.inc e' = S.toHGraph.inc e' := fun e' hne => by
    simp only [HGState.toHGraph]
    rw [heSlots_other e' hne]; dsimp only [HGState.delEdge]; rw [hInv.same_incV]
  refine ⟨?_, hedges_eq, hinc_other⟩
  refine ⟨by dsimp only [HGState.delEdge]; rw [hInv.same_capV]; exact hInv.len_vDeg,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capV]; exact hInv.len_vIncHead,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capV, hInv.same_vMark]; exact hV.len_vMark,
    by dsimp only [HGState.delEdge]; rw [List.length_set, hInv.same_capE, hInv.same_eActive]; exact hV.len_eActive,
    by dsimp only [HGState.delEdge]; rw [List.length_set, hInv.same_capE, hInv.same_eSize]; exact hV.len_eSize,
    by dsimp only [HGState.delEdge]; rw [List.length_set, hInv.same_capE, hInv.same_eIncHead]; exact hV.len_eIncHead,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capE, hInv.same_eMark]; exact hV.len_eMark,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capI, hInv.same_incV]; exact hV.len_incV,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capI, hInv.same_incE]; exact hV.len_incE,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capI]; exact hInv.len_viPrev,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capI]; exact hInv.len_viNext,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capI, hInv.same_eiNext]; exact hV.len_eiNext,
    by dsimp only [HGState.delEdge]; rw [hInv.same_incNext]; exact hV.incNext_pos,
    by dsimp only [HGState.delEdge]; rw [hInv.same_incNext, hInv.same_capI]; exact hV.incNext_le,
    by dsimp only [HGState.delEdge]; rw [hInv.same_edgeNext, hInv.same_capE]; exact hV.edgeNext_le,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capV, hInv.same_vMark]; exact hV.vMark_zero,
    by dsimp only [HGState.delEdge]; rw [hInv.same_capE, hInv.same_eMark]; exact hV.eMark_zero,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e'; dsimp only [HGState.delEdge]
    by_cases h : e' = e
    · subst h; left; exact hg_getD_set_self he_ltA
    · rw [hg_getD_set_ne (Ne.symm h), hInv.same_eActive]; exact hV.eActive_bin e'
  · intro e' he'; dsimp only [HGState.delEdge] at he' ⊢
    by_cases h : e' = e
    · subst h; exact hg_getD_set_self he_ltA
    · rw [hg_getD_set_ne (Ne.symm h), hInv.same_eActive]
      exact hV.eActive_ge e' (by rw [← hInv.same_edgeNext]; exact he')
  · rw [hedges_eq, Finset.card_erase_of_mem he]
    dsimp only [HGState.delEdge]; rw [hInv.same_numEdges, hV.numEdges_eq]
  · rw [hedges_eq]
    have hsum_eq : ∑ x ∈ S.toHGraph.edges.erase e, ((S.delEdge e).toHGraph.inc x).card =
        ∑ x ∈ S.toHGraph.edges.erase e, (S.toHGraph.inc x).card :=
      Finset.sum_congr rfl fun x hx => by rw [hinc_other x (Finset.mem_erase.mp hx).1]
    rw [hsum_eq]
    have htot0 := hV.totalInc_eq
    rw [← Finset.add_sum_erase _ _ he] at htot0
    have hlen_e := ((hV.eSLL e he_cap).1 ha).2.1
    have hsz_e := hV.eSize_eq_card_inc he
    have htot1 := hInv.totalInc_eq
    change S1.totalInc = _
    wr_omega
  · intro v hv; dsimp only [HGState.delEdge] at hv
    rw [hInv.same_capV] at hv
    obtain ⟨hdll, hlen, hiff⟩ := hInv.vDLL v hv
    refine ⟨by dsimp only [HGState.delEdge]; rw [hInv.same_incNext]; exact hdll, hlen, fun s hs => ?_⟩
    obtain ⟨hs0, hnot⟩ := (hiff s).mp hs
    have ⟨hv_s, ha_s⟩ := (hV.vDLL v hv).2.2 s hs0
    have hne_e : S.incE.getD s 0 ≠ e := fun heq => by
      have hb := ((hV.vDLL v hv).1).bounds s hs0
      have hse := ((hV.duality s hb.1 hb.2).mp (hv_s.symm ▸ hs0)).1
      rw [heq] at hse; exact hnot hse
    refine ⟨by dsimp only [HGState.delEdge]; rw [hInv.same_incV]; exact hv_s, ?_⟩
    dsimp only [HGState.delEdge]
    rw [hInv.same_incE, hg_getD_set_ne (Ne.symm hne_e), hInv.same_eActive]; exact ha_s
  · intro e' he'; dsimp only [HGState.delEdge] at he'
    rw [hInv.same_capE] at he'
    by_cases h : e' = e
    · subst h
      constructor
      · intro h1; dsimp only [HGState.delEdge] at h1; rw [hg_getD_set_self he_ltA] at h1; wr_omega
      · intro _; dsimp only [HGState.delEdge]
        exact ⟨hg_getD_set_self he_ltS, hg_getD_set_self he_ltH⟩
    · rw [heSlots_other e' h]; dsimp only [HGState.delEdge]
      rw [hInv.same_incNext, hInv.same_capV, hInv.same_incV, hInv.same_incE, hInv.same_eiNext,
        hg_getD_set_ne (Ne.symm h), hg_getD_set_ne (Ne.symm h), hg_getD_set_ne (Ne.symm h),
        hInv.same_eActive, hInv.same_eSize, hInv.same_eIncHead]
      exact hV.eSLL e' he'
  · intro s h1 h2; dsimp only [HGState.delEdge] at h2
    rw [hInv.same_incNext] at h2
    rw [hvSlots_eq]
    have hincV_eq : (S.delEdge e).incV.getD s 0 = S.incV.getD s 0 := by
      dsimp only [HGState.delEdge]; rw [hInv.same_incV]
    have hincE_eq : (S.delEdge e).incE.getD s 0 = S.incE.getD s 0 := by
      dsimp only [HGState.delEdge]; rw [hInv.same_incE]
    rw [hincV_eq, hincE_eq]
    by_cases hv_lt : S.incV.getD s 0 < S.capV
    · rw [(hInv.vDLL _ hv_lt).2.2 s, hV.duality s h1 h2]
      by_cases heq : S.incE.getD s 0 = e
      · rw [heq, heSlots_e]; dsimp only [HGState.delEdge]
        rw [hg_getD_set_self he_ltA]; simp; exact fun h _ => h
      · rw [heSlots_other _ heq]; dsimp only [HGState.delEdge]
        have hnot : s ∉ S.eSlots e := fun hse =>
          heq (((hV.eSLL e he_cap).1 ha).2.2.2 s hse).1
        rw [hg_getD_set_ne (Ne.symm heq), hInv.same_eActive]
        simp [hnot]
    · have hnot1 : s ∉ S1.vSlots (S.incV.getD s 0) := by
        have h0 : S1.vDeg.getD (S.incV.getD s 0) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hInv.len_vDeg]; wr_omega)]; rfl
        have hnil : S1.vSlots (S.incV.getD s 0) = [] := by unfold HGState.vSlots; rw [h0]; rfl
        rw [hnil]; simp
      have hnot0 : s ∉ S.vSlots (S.incV.getD s 0) := by
        have h0 : S.vDeg.getD (S.incV.getD s 0) 0 = 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hV.len_vDeg]; wr_omega)]; rfl
        have hnil : S.vSlots (S.incV.getD s 0) = [] := by unfold HGState.vSlots; rw [h0]; rfl
        rw [hnil]; simp
      have hnot2 : ¬ (s ∈ S.eSlots (S.incE.getD s 0) ∧ S.eActive.getD (S.incE.getD s 0) 0 = 1) := by
        rw [← hV.duality s h1 h2]; exact hnot0
      simp only [hnot1, false_iff]
      by_cases heq : S.incE.getD s 0 = e
      · rw [heq, heSlots_e]; simp
      · rw [heSlots_other _ heq]; dsimp only [HGState.delEdge]
        rw [hg_getD_set_ne (Ne.symm heq), hInv.same_eActive]; exact hnot2

/-- Helper procedure: unlink a single slot `s` from `v = incV[s]`'s DLL and decrement `vDeg[v]`
and `totalInc`, in `O(1)` time. -/
wram_def hgUnlinkSlot (descP, s) {
  hdrP := mem[descP]
  vDegP := mem[descP + 1]
  vIncHeadP := mem[descP + 2]
  incVP := mem[descP + 8]
  viPrevP := mem[descP + 10]
  viNextP := mem[descP + 11]
  v := mem[incVP + s]
  prv := mem[viPrevP + s]
  nxt := mem[viNextP + s]
  if prv == 0 {
    mem[vIncHeadP + v] := nxt
  } else {
    mem[viNextP + prv] := nxt
  }
  if 0 < nxt {
    mem[viPrevP + nxt] := prv
  }
  d := mem[vDegP + v]
  mem[vDegP + v] := d - 1
  tot := mem[hdrP + 3]
  mem[hdrP + 3] := tot - 1
  return 0
}

def hgUnlinkSlotSpec (w : ℕ) : Spec (HGLayout × HGState × HGState × ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (L, S₀, S, e, done, s, rest) args =>
    ⌜args = [L.descP, s] ∧ S₀.Valid ∧ e ∈ S₀.toHGraph.edges ∧
      S₀.DelLoopInv S e done (s :: rest) ∧
      L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
      L.vDegP + S₀.capV < 2 ^ w ∧ L.vIncHeadP + S₀.capV < 2 ^ w ∧
      L.incVP + S₀.capI < 2 ^ w ∧ L.viPrevP + S₀.capI < 2 ^ w ∧
      L.viNextP + S₀.capI < 2 ^ w⌝ *
    hgAssn L S
  post := fun (L, S₀, S, e, done, s, rest) args r =>
    ⌜args = [L.descP, s] ∧ r = 0 ∧ S₀.DelLoopInv (S.unlinkSlot s) e (done ++ [s]) rest⌝ *
    hgAssn L (S.unlinkSlot s)

theorem hgUnlinkSlot_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgUnlinkSlot) :
    Meets w p f ((hgUnlinkSlotSpec w).withCost fun _ _ => 150) := by
  sep_enter ⟨L, S₀, S, e, done, s, rest⟩ with hV0 he hInv hdesc hhdr hvD hvH hiV hviP hviN
  have hstep := S₀.delLoopInv_step hV0 he hInv
  have ⟨he_lt, ha⟩ := hV0.mem_edges_iff.mp he
  have he_cap : e < S₀.capE := lt_of_lt_of_le he_lt hV0.edgeNext_le
  have ⟨hsll0, _, _, heprops0⟩ := (hV0.eSLL e he_cap).1 ha
  have hs_in0 : s ∈ S₀.eSlots e := by rw [hInv.split]; simp
  have hs_b := hsll0.bounds s hs_in0
  have hs_ltI : s < S₀.capI := lt_of_lt_of_le hs_b.2 hV0.incNext_le
  have hv_lt : S.incV.getD s 0 < S₀.capV := by rw [hInv.same_incV]; exact (heprops0 s hs_in0).2
  have hs_not_done : s ∉ done := by
    have hnd := hsll0.nodup
    rw [hInv.split, List.nodup_append] at hnd
    exact fun hd => hnd.2.2 s hd s (List.mem_cons_self ..) rfl
  have hs_in_v : s ∈ S.vSlots (S.incV.getD s 0) := by
    rw [(hInv.vDLL _ hv_lt).2.2 s]
    refine ⟨?_, hs_not_done⟩
    rw [hInv.same_incV]
    exact (hV0.duality s hs_b.1 hs_b.2).mpr
      ⟨(heprops0 s hs_in0).1.symm ▸ hs_in0, (heprops0 s hs_in0).1.symm ▸ ha⟩
  have hdll_v := (hInv.vDLL _ hv_lt).1
  have hprv_lt : S.viPrev.getD s 0 < S₀.capI := by
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hs_in_v
    by_cases hk0 : k = 0
    · subst hk0
      have hne : S.vSlots (S.incV.getD s 0) ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have h0 := hdll_v.first_prv hne
      rw [List.head_eq_getElem_zero hne, hkeq] at h0; wr_omega
    · have hst := hdll_v.step_prv (k - 1) (by wr_omega)
      have hget : (S.vSlots (S.incV.getD s 0))[k - 1 + 1]'(by wr_omega) =
          (S.vSlots (S.incV.getD s 0))[k]'hk := by congr 1; wr_omega
      rw [hget, hkeq] at hst
      rw [hst]; exact lt_of_lt_of_le (hdll_v.bounds _ (List.getElem_mem (by wr_omega))).2 hV0.incNext_le
  have hnxt_lt : S.viNext.getD s 0 < S₀.capI := by
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hs_in_v
    by_cases hkl : k + 1 < (S.vSlots (S.incV.getD s 0)).length
    · have hst := hdll_v.step k hkl; rw [hkeq] at hst
      rw [hst]; exact lt_of_lt_of_le (hdll_v.bounds _ (List.getElem_mem hkl)).2 hV0.incNext_le
    · have hne : S.vSlots (S.incV.getD s 0) ≠ [] := List.ne_nil_of_length_pos (by wr_omega)
      have h0 := hdll_v.last_zero hne
      rw [List.getLast_eq_getElem] at h0
      have hget : (S.vSlots (S.incV.getD s 0))[(S.vSlots (S.incV.getD s 0)).length - 1]'(by wr_omega) =
          (S.vSlots (S.incV.getD s 0))[k]'hk := by congr 1; wr_omega
      rw [hget, hkeq] at h0; wr_omega
  have hlen_vD := hInv.len_vDeg
  have hlen_vH := hInv.len_vIncHead
  have hlen_iV : S.incV.length = S₀.capI := by rw [hInv.same_incV]; exact hV0.len_incV
  have hlen_viP := hInv.len_viPrev
  have hlen_viN := hInv.len_viNext
  have hlt_iV : s < S.incV.length := by wr_omega
  have hlt_viP : s < S.viPrev.length := by wr_omega
  have hlt_viN : s < S.viNext.length := by wr_omega
  have hlt_vD : S.incV.getD s 0 < S.vDeg.length := by wr_omega
  have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_iV]; rfl
  have hviP_g : S.viPrev[s]'hlt_viP = S.viPrev.getD s 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_viP]; rfl
  have hviN_g : S.viNext[s]'hlt_viN = S.viNext.getD s 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_viN]; rfl
  have hvD_g : S.vDeg[S.incV.getD s 0]'hlt_vD = S.vDeg.getD (S.incV.getD s 0) 0 := by
    conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vD]
    rfl
  have hd_pos : 1 ≤ S.vDeg.getD (S.incV.getD s 0) 0 := by
    rw [← (hInv.vDLL _ hv_lt).2.1]; exact List.length_pos_of_mem hs_in_v
  have htot_pos : 1 ≤ S.totalInc := by
    have := hstep.totalInc_eq; dsimp only [HGState.unlinkSlot] at this
    have := hInv.totalInc_eq; simp at *; wr_omega
  have hreasm : Assn.list L.descP L.descList *
      Assn.list L.hdrP [(S.unlinkSlot s).edgeNext, (S.unlinkSlot s).incNext,
        (S.unlinkSlot s).numEdges, (S.unlinkSlot s).totalInc] *
      Assn.list L.vDegP (S.unlinkSlot s).vDeg *
      Assn.list L.vIncHeadP (S.unlinkSlot s).vIncHead *
      Assn.list L.vMarkP (S.unlinkSlot s).vMark *
      Assn.list L.eActiveP (S.unlinkSlot s).eActive *
      Assn.list L.eSizeP (S.unlinkSlot s).eSize *
      Assn.list L.eIncHeadP (S.unlinkSlot s).eIncHead *
      Assn.list L.eMarkP (S.unlinkSlot s).eMark *
      Assn.list L.incVP (S.unlinkSlot s).incV *
      Assn.list L.incEP (S.unlinkSlot s).incE *
      Assn.list L.viPrevP (S.unlinkSlot s).viPrev *
      Assn.list L.viNextP (S.unlinkSlot s).viNext *
      Assn.list L.eiNextP (S.unlinkSlot s).eiNext =
      hgAssn L (S.unlinkSlot s) := rfl
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen, hg_list_four]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; rw [hiV_g] at hv; subst hv
  sep_step; rw [hviP_g] at hprv; subst hprv
  sep_step; rw [hviN_g] at hnxt; subst hnxt
  -- if prv == 0 ... else ...; if 0 < nxt ...
  sep_step
  · sep_step; sep_step
    · sep_step; sep_step; rw [hvD_g] at hd; subst hd; sep_step; sep_step; sep_step
      have h1 : S.vIncHead.set (S.incV.getD s 0) (S.viNext.getD s 0) = (S.unlinkSlot s).vIncHead := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_left hcond]
      have h2 : S.viNext = (S.unlinkSlot s).viNext := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_left hcond]
      have h3 : S.viPrev.set (S.viNext.getD s 0) (S.viPrev.getD s 0) = (S.unlinkSlot s).viPrev := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_right (by wr_omega : S.viNext.getD s 0 ≠ 0)]
      sep_apply (congrArg (Assn.list L.vIncHeadP) h1)
      sep_apply (congrArg (Assn.list L.viNextP) h2)
      sep_apply (congrArg (Assn.list L.viPrevP) h3)
      sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
        L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
      sep_apply (hg_list_four L.hdrP S.edgeNext S.incNext S.numEdges (S.totalInc - 1)).symm
      sep_apply hreasm
      sep_run
    · sep_step; sep_step; rw [hvD_g] at hd; subst hd; sep_step; sep_step; sep_step
      have h1 : S.vIncHead.set (S.incV.getD s 0) (S.viNext.getD s 0) = (S.unlinkSlot s).vIncHead := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_left hcond]
      have h2 : S.viNext = (S.unlinkSlot s).viNext := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_left hcond]
      have h3 : S.viPrev = (S.unlinkSlot s).viPrev := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_left (by wr_omega : S.viNext.getD s 0 = 0)]
      sep_apply (congrArg (Assn.list L.vIncHeadP) h1)
      sep_apply (congrArg (Assn.list L.viNextP) h2)
      sep_apply (congrArg (Assn.list L.viPrevP) h3)
      sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
        L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
      sep_apply (hg_list_four L.hdrP S.edgeNext S.incNext S.numEdges (S.totalInc - 1)).symm
      sep_apply hreasm
      sep_run
  · sep_step; sep_step
    · sep_step; sep_step; rw [hvD_g] at hd; subst hd; sep_step; sep_step; sep_step
      have h1 : S.vIncHead = (S.unlinkSlot s).vIncHead := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_right hcond]
      have h2 : S.viNext.set (S.viPrev.getD s 0) (S.viNext.getD s 0) = (S.unlinkSlot s).viNext := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_right hcond]
      have h3 : S.viPrev.set (S.viNext.getD s 0) (S.viPrev.getD s 0) = (S.unlinkSlot s).viPrev := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_right (by wr_omega : S.viNext.getD s 0 ≠ 0)]
      sep_apply (congrArg (Assn.list L.vIncHeadP) h1)
      sep_apply (congrArg (Assn.list L.viNextP) h2)
      sep_apply (congrArg (Assn.list L.viPrevP) h3)
      sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
        L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
      sep_apply (hg_list_four L.hdrP S.edgeNext S.incNext S.numEdges (S.totalInc - 1)).symm
      sep_apply hreasm
      sep_run
    · sep_step; sep_step; rw [hvD_g] at hd; subst hd; sep_step; sep_step; sep_step
      have h1 : S.vIncHead = (S.unlinkSlot s).vIncHead := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_right hcond]
      have h2 : S.viNext.set (S.viPrev.getD s 0) (S.viNext.getD s 0) = (S.unlinkSlot s).viNext := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_right hcond]
      have h3 : S.viPrev = (S.unlinkSlot s).viPrev := by
        dsimp only [HGState.unlinkSlot]; rw [ite_eq_left (by wr_omega : S.viNext.getD s 0 = 0)]
      sep_apply (congrArg (Assn.list L.vIncHeadP) h1)
      sep_apply (congrArg (Assn.list L.viNextP) h2)
      sep_apply (congrArg (Assn.list L.viPrevP) h3)
      sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
        L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
      sep_apply (hg_list_four L.hdrP S.edgeNext S.incNext S.numEdges (S.totalInc - 1)).symm
      sep_apply hreasm
      sep_run

/-- **Korhonen, Lemma 3.9 (delete hyperedge)**: delete active hyperedge `e` in `O(|V(e)| + 1)` time. -/
wram_def hgDelEdge (unlinkP : ℕ) (descP, e) {
  hdrP := mem[descP]
  eActiveP := mem[descP + 4]
  eSizeP := mem[descP + 5]
  eIncHeadP := mem[descP + 6]
  eiNextP := mem[descP + 12]
  cur := mem[eIncHeadP + e]
  while 0 < cur {
    nxt := mem[eiNextP + cur]
    x := unlinkP(descP, cur)
    cur := nxt
  }
  mem[eActiveP + e] := 0
  mem[eSizeP + e] := 0
  mem[eIncHeadP + e] := 0
  nE := mem[hdrP + 2]
  mem[hdrP + 2] := nE - 1
  return 0
}

def hgDelEdgeSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ) where
  pre := fun (L, S, e) args =>
    ⌜args = [L.descP, e] ∧ S.Valid ∧ e ∈ S.toHGraph.edges ∧
      L.descP + 13 < 2 ^ w ∧ L.hdrP + 4 < 2 ^ w ∧
      L.vDegP + S.capV < 2 ^ w ∧ L.vIncHeadP + S.capV < 2 ^ w ∧
      L.eActiveP + S.capE < 2 ^ w ∧ L.eSizeP + S.capE < 2 ^ w ∧
      L.eIncHeadP + S.capE < 2 ^ w ∧
      L.incVP + S.capI < 2 ^ w ∧ L.viPrevP + S.capI < 2 ^ w ∧
      L.viNextP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w⌝ *
    hgAssn L S
  post := fun (L, S, e) args r =>
    ⌜args = [L.descP, e] ∧ r = 0 ∧ (S.delEdge e).Valid ∧
      (S.delEdge e).toHGraph.edges = S.toHGraph.edges.erase e ∧
      ∀ e' ≠ e, (S.delEdge e).toHGraph.inc e' = S.toHGraph.inc e'⌝ *
    hgAssn L (S.delEdge e)

private lemma hgAssn_eq (L : HGLayout) (S : HGState) :
    hgAssn L S =
      Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext := rfl

private structure DelWhileInv (S S₁ : HGState) (e : ℕ) (done rem : List ℕ) : Prop where
  delLoop : S.DelLoopInv S₁ e done rem
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  tot_eq : S₁.unlinkSlots rem = S.unlinkSlots (S.eSlots e)

theorem hgDelEdge_meets {w : ℕ} {p : Program} {f unlinkP : ℕ}
    (hp : p.procs[f]? = some (hgDelEdge unlinkP))
    (hunl : Meets w p unlinkP ((hgUnlinkSlotSpec w).withCost fun _ _ => 150)) :
    Meets w p f ((hgDelEdgeSpec w).withCost fun x _ => 180 * (x.2.1.toHGraph.inc x.2.2).card + 100) := by
  sep_enter ⟨L, S, e⟩ with hV he hdesc hhdr hvD hvH heA heS heH hiV hviP hviN heiN
  have hres := S.delEdge_valid hV he
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, _, _⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hne_pos : 1 ≤ S.numEdges := by
    rw [hV.numEdges_eq]; exact Finset.card_pos.mpr ⟨e, he⟩
  have hlen_eA := hV.len_eActive
  have hlen_eS := hV.len_eSize
  have hlen_eH := hV.len_eIncHead
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen]
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hcur; subst hcur
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  have hreasm : Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP S.vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext =
      hgAssn L S := rfl
  sep_apply hreasm
  -- Registers of `hgDelEdge`: [descP, e, hdrP, eActiveP, eSizeP, eIncHeadP, eiNextP, cur, nxt, x, nE]
  sep_while (fun (q : List ℕ × List ℕ × HGState × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, e, L.hdrP, L.eActiveP, L.eSizeP, L.eIncHeadP, L.eiNextP,
       q.2.1.headD 0, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      DelWhileInv S q.2.2.1 e q.1 q.2.1,
      180 * q.2.1.length + 50,
      [hgAssn L q.2.2.1]⟩ : SInv))
    (fun q => q.2.1.length)
    from ([], S.eSlots e, S, 0, 0, 0)
    with ⟨done, rem, S₁, nxt_r, x_r, nE_r⟩
  · -- Body: `rem.headD 0 ≠ 0`
    obtain ⟨hInv, hsll_rem, htot_eq⟩ := hinv
    cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_lt : s < S.capI := lt_of_lt_of_le (hsll_rem.bounds s (List.mem_cons_self ..)).2 hV.incNext_le
      have hlen_eiN1 : S₁.eiNext.length = S.capI := by rw [hInv.same_eiNext]; exact hlen_eiN
      have heiN_g : S₁.eiNext[s]'(by wr_omega) = S₁.eiNext.getD s 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
      sep_apply (hgAssn_eq L S₁)
      sep_step; rw [heiN_g] at hnxt; subst hnxt
      sep_apply (hgAssn_eq L S₁).symm
      sep_step from (L, S, S₁, e, done, s, rest)
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hsll_rem.tail
      have hhd_eq : S₁.eiNext.getD s 0 = rest.headD 0 := by
        rw [hInv.same_eiNext, htail.head_eq]
      rw [hhd_eq]
      sep_step
      sep_exists (done ++ [s], rest, S₁.unlinkSlot s, rest.headD 0, 0, nE_r)
      exact ⟨by assumption, htail.head_eq ▸ htail, htot_eq⟩
  · -- Exit: `rem.headD 0 = 0`, hence `rem = []`
    obtain ⟨hInv, hsll_rem, htot_eq⟩ := hinv
    have hrem_nil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s rest =>
        have h1 := (hsll_rem.bounds s (List.mem_cons_self ..)).1
        simp at hcond; wr_omega
    subst hrem_nil
    have hS1_eq : S₁ = S.unlinkSlots (S.eSlots e) := htot_eq
    subst hS1_eq
    have hlenA1 : (S.unlinkSlots (S.eSlots e)).eActive.length = S.capE := by
      rw [hInv.same_eActive]; exact hlen_eA
    have hlenS1 : (S.unlinkSlots (S.eSlots e)).eSize.length = S.capE := by
      rw [hInv.same_eSize]; exact hlen_eS
    have hlenH1 : (S.unlinkSlots (S.eSlots e)).eIncHead.length = S.capE := by
      rw [hInv.same_eIncHead]; exact hlen_eH
    have hne1 : 1 ≤ (S.unlinkSlots (S.eSlots e)).numEdges := by
      rw [hInv.same_numEdges]; exact hne_pos
    sep_apply (hgAssn_eq L (S.unlinkSlots (S.eSlots e)))
    sep_apply (hg_list_four L.hdrP (S.unlinkSlots (S.eSlots e)).edgeNext
      (S.unlinkSlots (S.eSlots e)).incNext (S.unlinkSlots (S.eSlots e)).numEdges
      (S.unlinkSlots (S.eSlots e)).totalInc)
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_apply (hg_list_four L.hdrP (S.unlinkSlots (S.eSlots e)).edgeNext
      (S.unlinkSlots (S.eSlots e)).incNext ((S.unlinkSlots (S.eSlots e)).numEdges - 1)
      (S.unlinkSlots (S.eSlots e)).totalInc).symm
    sep_apply (hgAssn_eq L (S.delEdge e)).symm
    sep_run
    exact hres.1
  · rw [hsll0.head_eq]
  · exact ⟨S.delLoopInv_init hV e, hsll0.head_eq ▸ hsll0, rfl⟩

/-! ## Korhonen, Lemma 3.10 (`lem:hypergraph_impl2`): `hgComputeBd` -/

/-- Pure state update for marking one hyperedge `e` into `(vMark, vOut, vLen)`. -/
def markEdgeStep (incV : List ℕ) (slots : List ℕ) (vMark vOut : List ℕ) (vLen : ℕ) :
    List ℕ × List ℕ × ℕ :=
  slots.foldl (fun (vm, vo, vl) s =>
    let v := incV.getD s 0
    let c := vm.getD v 0
    let vo' := if c = 0 then vo.set vl v else vo
    let vl' := if c = 0 then vl + 1 else vl
    (vm.set v (c + 1), vo', vl')) (vMark, vOut, vLen)

/-- Number of hyperedges in `C` containing vertex `v`. -/
def edgeCountIn (S : HGState) (C : List ℕ) (v : ℕ) : ℕ :=
  C.countP fun e => decide (v ∈ S.toHGraph.inc e)

lemma markEdgeStep_spec {S : HGState} (hV : S.Valid) {e : ℕ} (he : e ∈ S.toHGraph.edges)
    {vMark vOut : List ℕ} {vLen : ℕ}
    (hlenM : vMark.length = S.capV)
    (hseen : (vOut.take vLen).Nodup ∧ ∀ u, u ∈ vOut.take vLen ↔ u < S.capV ∧ 0 < vMark.getD u 0)
    (hcapOut : vLen + (S.toHGraph.inc e).card ≤ vOut.length) :
    let res := markEdgeStep S.incV (S.eSlots e) vMark vOut vLen
    res.1.length = S.capV ∧ res.2.1.length = vOut.length ∧
    res.2.2 ≤ vLen + (S.eSlots e).length ∧
    (∀ u < S.capV, res.1.getD u 0 = vMark.getD u 0 + if u ∈ S.toHGraph.inc e then 1 else 0) ∧
    (res.2.1.take res.2.2).Nodup ∧
    (∀ u, u ∈ res.2.1.take res.2.2 ↔ u < S.capV ∧ 0 < res.1.getD u 0) := by
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨_, hlen_e, hnd_v, hprops_e⟩ := (hV.eSLL e he_cap).1 ha
  have hgen : ∀ (slots : List ℕ) (vm vo : List ℕ) (vl : ℕ),
      (slots.map fun s => S.incV.getD s 0).Nodup →
      (∀ s ∈ slots, S.incV.getD s 0 < S.capV) →
      vm.length = S.capV →
      (vo.take vl).Nodup →
      (∀ u, u ∈ vo.take vl ↔ u < S.capV ∧ 0 < vm.getD u 0) →
      vl + slots.length ≤ vo.length →
      let res := markEdgeStep S.incV slots vm vo vl
      res.1.length = S.capV ∧ res.2.1.length = vo.length ∧
      res.2.2 ≤ vl + slots.length ∧
      (∀ u < S.capV, res.1.getD u 0 = vm.getD u 0 + if u ∈ slots.map (fun s => S.incV.getD s 0) then 1 else 0) ∧
      (res.2.1.take res.2.2).Nodup ∧
      (∀ u, u ∈ res.2.1.take res.2.2 ↔ u < S.capV ∧ 0 < res.1.getD u 0) := by
    intro slots
    induction slots with
    | nil =>
      intro vm vo vl _ _ hlm hnd hiff _
      dsimp only [markEdgeStep, List.foldl_nil]
      exact ⟨hlm, rfl, by simp, fun u _ => by simp, hnd, hiff⟩
    | cons s rest ih =>
      intro vm vo vl hnd_s hlt_s hlm hnd_o hiff_o hcap_o
      simp only [List.map_cons, List.nodup_cons] at hnd_s
      wr_set v := S.incV.getD s 0
      have hv_lt : v < S.capV := hlt_s s (List.mem_cons_self ..)
      have hv_lm : v < vm.length := by wr_omega
      have hvl_lt : vl < vo.length := by simp at hcap_o; wr_omega
      wr_set c := vm.getD v 0
      wr_set vm1 := vm.set v (c + 1)
      wr_set vo1 := if c = 0 then vo.set vl v else vo
      wr_set vl1 := if c = 0 then vl + 1 else vl
      have htake1 : vo1.take vl1 = if c = 0 then vo.take vl ++ [v] else vo.take vl := by
        by_cases hc0 : c = 0
        · simp only [vo1, vl1, hc0, ↓reduceIte]
          have h1 : (vo.set vl v).take vl = vo.take vl := List.take_set_of_le (le_refl vl)
          rw [List.take_add_one, h1, List.getElem?_set_self hvl_lt, Option.toList_some]
        · simp [vo1, vl1, hc0]
      have hnd1 : (vo1.take vl1).Nodup := by
        rw [htake1]
        split_ifs with hc0
        · rw [List.nodup_append]
          refine ⟨hnd_o, List.nodup_singleton v, fun x hx y hy heq => ?_⟩
          rw [List.mem_singleton.mp hy] at heq; subst heq
          have := ((hiff_o v).mp hx).2; wr_omega
        · exact hnd_o
      have hiff1 : ∀ u, u ∈ vo1.take vl1 ↔ u < S.capV ∧ 0 < vm1.getD u 0 := by
        intro u
        rw [htake1]
        by_cases huv : u = v
        · subst u
          have hg1 : vm1.getD v 0 = c + 1 := hg_getD_set_self hv_lm
          rw [hg1]
          split_ifs with hc0
          · simp [hv_lt]
          · simp [hv_lt, (hiff_o v).mpr ⟨hv_lt, by wr_omega⟩]
        · have hg1 : vm1.getD u 0 = vm.getD u 0 := hg_getD_set_ne (Ne.symm huv)
          rw [hg1]
          split_ifs with hc0
          · simp [List.mem_append, huv, hiff_o u]
          · exact hiff_o u
      have hvo1_len : vo1.length = vo.length := by
        dsimp only [vo1]; split_ifs <;> simp
      have hvl1_le : vl1 ≤ vl + 1 := by
        dsimp only [vl1]; split_ifs <;> wr_omega
      have hstep := ih vm1 vo1 vl1 hnd_s.2 (fun x hx => hlt_s x (List.mem_cons_of_mem s hx))
        (by simp [vm1, hlm]) hnd1 hiff1 (by rw [hvo1_len]; simp at hcap_o; wr_omega)
      change (markEdgeStep S.incV rest vm1 vo1 vl1).1.length = S.capV ∧
        (markEdgeStep S.incV rest vm1 vo1 vl1).2.1.length = vo.length ∧
        (markEdgeStep S.incV rest vm1 vo1 vl1).2.2 ≤ vl + (s :: rest).length ∧
        (∀ u < S.capV, (markEdgeStep S.incV rest vm1 vo1 vl1).1.getD u 0 =
          vm.getD u 0 + if u ∈ (s :: rest).map (fun s => S.incV.getD s 0) then 1 else 0) ∧
        ((markEdgeStep S.incV rest vm1 vo1 vl1).2.1.take
          (markEdgeStep S.incV rest vm1 vo1 vl1).2.2).Nodup ∧
        (∀ u, u ∈ (markEdgeStep S.incV rest vm1 vo1 vl1).2.1.take
          (markEdgeStep S.incV rest vm1 vo1 vl1).2.2 ↔
          u < S.capV ∧ 0 < (markEdgeStep S.incV rest vm1 vo1 vl1).1.getD u 0)
      refine ⟨hstep.1, hstep.2.1.trans hvo1_len, by have := hstep.2.2.1; simp; wr_omega,
        fun u hu => ?_, hstep.2.2.2.2.1, hstep.2.2.2.2.2⟩
      rw [hstep.2.2.2.1 u hu]
      by_cases huv : u = v
      · subst u; rw [hg_getD_set_self hv_lm]
        simp only [List.map_cons, List.mem_cons]
        have hnot : v ∉ rest.map (fun s => S.incV.getD s 0) := hnd_s.1
        rw [ite_eq_right hnot, ite_eq_left (Or.inl rfl)]
      · rw [hg_getD_set_ne (Ne.symm huv)]
        simp only [List.map_cons, List.mem_cons]
        by_cases hm : u ∈ rest.map (fun s => S.incV.getD s 0)
        · rw [ite_eq_left hm, ite_eq_left (Or.inr hm)]
        · rw [ite_eq_right hm, ite_eq_right (by tauto)]
  have hcap' : vLen + (S.eSlots e).length ≤ vOut.length := by
    rw [hlen_e, hV.eSize_eq_card_inc he]; exact hcapOut
  have hres := hgen (S.eSlots e) vMark vOut vLen hnd_v (fun s hs => (hprops_e s hs).2)
    hlenM hseen.1 hseen.2 hcap'
  refine ⟨hres.1, hres.2.1, hres.2.2.1, fun u hu => ?_, hres.2.2.2.2.1, hres.2.2.2.2.2⟩
  simpa [HGState.toHGraph] using hres.2.2.2.1 u hu

/-- Helper procedure: walk `e`'s incidence list, increment `vMark[v]`, and push newly seen vertices
to `vOut`, returning the updated `vLen`. Runs in `O(|V(e)| + 1)`. -/
wram_def hgMarkEdge (descP, e, vOut, vLen) {
  vMarkP := mem[descP + 3]
  eIncHeadP := mem[descP + 6]
  incVP := mem[descP + 8]
  eiNextP := mem[descP + 12]
  cur := mem[eIncHeadP + e]
  while 0 < cur {
    v := mem[incVP + cur]
    c := mem[vMarkP + v]
    if c == 0 {
      mem[vOut + vLen] := v
      vLen := vLen + 1
    }
    mem[vMarkP + v] := c + 1
    cur := mem[eiNextP + cur]
  }
  return vLen
}

def hgMarkEdgeSpec (w : ℕ) : Spec (HGLayout × HGState × ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (L, S, e, vMark, vOut, vLen) args =>
    ⨆ (vOutP : ℕ),
      ⌜args = [L.descP, e, vOutP, vLen] ∧ S.Valid ∧ e ∈ S.toHGraph.edges ∧
        vMark.length = S.capV ∧
        vLen + (S.toHGraph.inc e).card ≤ vOut.length ∧
        (∀ u < S.capV, vMark.getD u 0 + 1 < 2 ^ w) ∧
        L.descP + 13 < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧
        L.eiNextP + S.capI < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list vOutP vOut
  post := fun (L, S, e, vMark, vOut, vLen) args r =>
    ⨆ (vOutP : ℕ),
      let res := markEdgeStep S.incV (S.eSlots e) vMark vOut vLen
      ⌜args = [L.descP, e, vOutP, vLen] ∧ r = res.2.2⌝ *
      hgAssn L { S with vMark := res.1 } * Assn.list vOutP res.2.1

private structure MarkWhileInv (w : ℕ) (S : HGState) (e : ℕ) (vMark vOut : List ℕ) (vLen : ℕ)
    (rem vm vo : List ℕ) (vl : ℕ) : Prop where
  sll : ValidSLL (rem.headD 0) S.eiNext S.incNext rem
  nd : (rem.map fun s => S.incV.getD s 0).Nodup
  vlt : ∀ s ∈ rem, S.incV.getD s 0 < S.capV
  lenM : vm.length = S.capV
  lenO : vo.length = vOut.length
  cap : vl + rem.length ≤ vOut.length
  fit : ∀ s ∈ rem, vm.getD (S.incV.getD s 0) 0 + 1 < 2 ^ w
  meq : markEdgeStep S.incV rem vm vo vl = markEdgeStep S.incV (S.eSlots e) vMark vOut vLen

theorem hgMarkEdge_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgMarkEdge) :
    Meets w p f ((hgMarkEdgeSpec w).withCost fun x _ => 80 * (x.2.1.toHGraph.inc x.2.2.1).card + 80) := by
  sep_enter ⟨L, S, e, vMark, vOut, vLen⟩ with hV he hlenM hcapOut hfit hdesc hvM heH hiV heiN hvOutP
  have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
  have he_cap : e < S.capE := lt_of_lt_of_le he_lt hV.edgeNext_le
  have ⟨hsll0, hlen0, hnd_v, hprops0⟩ := (hV.eSLL e he_cap).1 ha
  have hcard0 : (S.eSlots e).length = (S.toHGraph.inc e).card := by
    rw [hlen0, hV.eSize_eq_card_inc he]
  have hlen_eH := hV.len_eIncHead
  have hlen_iV := hV.len_incV
  have hlen_eiN := hV.len_eiNext
  have heH_g : S.eIncHead[e]'(by wr_omega) = S.eIncHead.getD e 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen]
  sep_step; sep_step; sep_step; sep_step; sep_step
  rw [heH_g] at hcur; subst hcur
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  have hreasm0 : Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext =
      hgAssn L { S with vMark := vMark } := rfl
  sep_apply hreasm0
  -- Registers: [descP, e, vOut, vLen, vMarkP, eIncHeadP, incVP, eiNextP, cur, v, c]
  sep_while (fun (q : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, e, vOutP, q.2.2.2.1, L.vMarkP, L.eIncHeadP, L.incVP, L.eiNextP,
       q.1.headD 0, q.2.2.2.2.1, q.2.2.2.2.2],
      MarkWhileInv w S e vMark vOut vLen q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      80 * q.1.length + 40,
      [hgAssn L { S with vMark := q.2.1 }, Assn.list vOutP q.2.2.1]⟩ : SInv))
    (fun q => q.1.length)
    from (S.eSlots e, vMark, vOut, vLen, 0, 0)
    with ⟨rem, vm, vo, vl, v_r, c_r⟩
  · obtain ⟨hsll, hnd, hlt, hlm, hlo, hcap, hfit_r, hmeq⟩ := hinv
    cases rem with
    | nil => simp at hcond
    | cons s rest =>
      dsimp only [List.headD] at *
      have hs_b := hsll.bounds s (List.mem_cons_self ..)
      have hs_lt : s < S.capI := lt_of_lt_of_le hs_b.2 hV.incNext_le
      have hv_lt : S.incV.getD s 0 < S.capV := hlt s (List.mem_cons_self ..)
      have hfit_s : vm.getD (S.incV.getD s 0) 0 + 1 < 2 ^ w := hfit_r s (List.mem_cons_self ..)
      have hlt_iV : s < S.incV.length := by wr_omega
      have hlt_vm : S.incV.getD s 0 < vm.length := by wr_omega
      have hlt_eiN : s < S.eiNext.length := by wr_omega
      have hiV_g : S.incV[s]'hlt_iV = S.incV.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_iV]
        rfl
      have hvm_g : vm[S.incV.getD s 0]'hlt_vm = vm.getD (S.incV.getD s 0) 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vm]
        rfl
      have heiN_g : S.eiNext[s]'hlt_eiN = S.eiNext.getD s 0 := by
        conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_eiN]
        rfl
      simp only [List.map_cons, List.nodup_cons] at hnd
      have htail : ValidSLL (S.eiNext.getD s 0) S.eiNext S.incNext rest := hsll.tail
      sep_apply (hgAssn_eq L { S with vMark := vm })
      sep_step; rw [hiV_g] at hv; subst hv
      sep_step; rw [hvm_g] at hc; subst hc
      sep_step -- if c == 0
      · sep_step; sep_step; sep_step; sep_step; sep_step
        sep_exists (rest, vm.set (S.incV.getD s 0) (vm.getD (S.incV.getD s 0) 0 + 1),
          vo.set vl (S.incV.getD s 0), vl + 1, S.incV.getD s 0, vm.getD (S.incV.getD s 0) 0)
        rw [hgAssn_eq]
        sep_entail
        · rw [heiN_g, htail.head_eq]; rfl
        · refine ⟨htail.head_eq ▸ htail, hnd.2, fun x hx => hlt x (List.mem_cons_of_mem s hx),
            by simp [hlm], by simp [hlo], by simp at hcap; wr_omega, ?_, ?_⟩
          · intro x hx
            have hne : S.incV.getD x 0 ≠ S.incV.getD s 0 := fun heq =>
              hnd.1 (heq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
            rw [hg_getD_set_ne (Ne.symm hne)]
            exact hfit_r x (List.mem_cons_of_mem s hx)
          · dsimp only [markEdgeStep, List.foldl_cons] at hmeq ⊢
            rw [ite_eq_left hcond_1, ite_eq_left hcond_1] at hmeq; exact hmeq
        -- the new length `vl + 1` fits in a word
        simp only [sep_len] at * <;> wr_omega
      · sep_step; sep_step; sep_step
        sep_exists (rest, vm.set (S.incV.getD s 0) (vm.getD (S.incV.getD s 0) 0 + 1),
          vo, vl, S.incV.getD s 0, vm.getD (S.incV.getD s 0) 0)
        rw [hgAssn_eq]
        sep_entail
        · rw [heiN_g, htail.head_eq]; rfl
        · refine ⟨htail.head_eq ▸ htail, hnd.2, fun x hx => hlt x (List.mem_cons_of_mem s hx),
            by simp [hlm], hlo, by simp at hcap; wr_omega, ?_, ?_⟩
          · intro x hx
            have hne : S.incV.getD x 0 ≠ S.incV.getD s 0 := fun heq =>
              hnd.1 (heq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
            rw [hg_getD_set_ne (Ne.symm hne)]
            exact hfit_r x (List.mem_cons_of_mem s hx)
          · dsimp only [markEdgeStep, List.foldl_cons] at hmeq ⊢
            rw [ite_eq_right hcond_1, ite_eq_right hcond_1] at hmeq; exact hmeq
  · obtain ⟨hsll, _, _, _, _, _, _, hmeq⟩ := hinv
    have hnil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons s _ =>
        have h1 := (hsll.bounds s (List.mem_cons_self ..)).1
        simp at hcond; wr_omega
    subst hnil
    simp only [markEdgeStep, List.foldl_nil] at hmeq
    have h1 : vm = (markEdgeStep S.incV (S.eSlots e) vMark vOut vLen).1 := congrArg Prod.fst hmeq
    have h2 : vo = (markEdgeStep S.incV (S.eSlots e) vMark vOut vLen).2.1 :=
      congrArg (fun p => p.2.1) hmeq
    have h3 : vl = (markEdgeStep S.incV (S.eSlots e) vMark vOut vLen).2.2 :=
      congrArg (fun p => p.2.2) hmeq
    rw [h1, h2]
    sep_run
  · rw [hsll0.head_eq]
  · exact ⟨hsll0.head_eq ▸ hsll0, hnd_v, fun s hs => (hprops0 s hs).2, hlenM, rfl,
      by wr_omega, fun s hs => hfit _ (hprops0 s hs).2, rfl⟩

/-- Helper procedure: scan `vOut[0..vLen-1]`, append `v` to `bdOut` whenever `vMark[v] < vDeg[v]`,
and reset `vMark[v] := 0`, returning `bdLen`. Runs in `O(vLen + 1)`. -/
wram_def hgCollectBd (descP, vOut, vLen, bdOut) {
  vDegP := mem[descP + 1]
  vMarkP := mem[descP + 3]
  i := 0
  bdLen := 0
  while i < vLen {
    v := mem[vOut + i]
    c := mem[vMarkP + v]
    d := mem[vDegP + v]
    if c < d {
      mem[bdOut + bdLen] := v
      bdLen := bdLen + 1
    }
    mem[vMarkP + v] := 0
    i := i + 1
  }
  return bdLen
}

/-- Pure list of boundary vertices extracted by `hgCollectBd`. -/
def collectBdList (vDeg vMark vOut : List ℕ) (vLen : ℕ) : List ℕ :=
  (vOut.take vLen).filter fun v => decide (vMark.getD v 0 < vDeg.getD v 0)

def hgCollectBdSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun (L, S, vMark, vOut, vLen, bdOut) args =>
    ⨆ (vOutP : ℕ) (bdOutP : ℕ),
      ⌜args = [L.descP, vOutP, vLen, bdOutP] ∧ S.Valid ∧
        vMark.length = S.capV ∧ vLen ≤ vOut.length ∧ vLen ≤ bdOut.length ∧
        (vOut.take vLen).Nodup ∧
        (∀ u, u ∈ vOut.take vLen ↔ u < S.capV ∧ 0 < vMark.getD u 0) ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧
        L.vMarkP + S.capV < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w⌝ *
      hgAssn L { S with vMark := vMark } * Assn.list vOutP vOut * Assn.list bdOutP bdOut
  post := fun (L, S, vMark, vOut, vLen, bdOut) args r =>
    ⨆ (vOutP : ℕ) (bdOutP : ℕ) (bdOut' : List ℕ),
      let bdL := collectBdList S.vDeg vMark vOut vLen
      ⌜args = [L.descP, vOutP, vLen, bdOutP] ∧ r = bdL.length ∧
        bdOut'.length = bdOut.length ∧ bdOut'.take bdL.length = bdL⌝ *
      hgAssn L S * Assn.list vOutP vOut * Assn.list bdOutP bdOut'

private structure CollectWhileInv (S : HGState) (vMark vOut bdOut : List ℕ) (vLen i : ℕ)
    (vm bo : List ℕ) : Prop where
  hi : i ≤ vLen
  lenM : vm.length = S.capV
  lenO : bo.length = bdOut.length
  pref : bo.take ((vOut.take i).filter fun v => decide (vMark.getD v 0 < S.vDeg.getD v 0)).length =
    (vOut.take i).filter fun v => decide (vMark.getD v 0 < S.vDeg.getD v 0)
  vm_eq : ∀ u < S.capV, vm.getD u 0 = if u ∈ vOut.take i then 0 else vMark.getD u 0

theorem hgCollectBd_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some hgCollectBd) :
    Meets w p f ((hgCollectBdSpec w).withCost fun x _ => 80 * x.2.2.2.2.1 + 50) := by
  sep_enter ⟨L, S, vMark, vOut, vLen, bdOut⟩ with hV hlenM hleV hleB hndV hiffV hdesc hvD hvM hvOutP hbdOutP
  have hlen_vD := hV.len_vDeg
  unfold hgAssn HGLayout.descList
  rw [hg_list_thirteen]
  sep_step; sep_step; sep_step; sep_step
  sep_apply (hg_list_thirteen L.descP L.hdrP L.vDegP L.vIncHeadP L.vMarkP L.eActiveP L.eSizeP
    L.eIncHeadP L.eMarkP L.incVP L.incEP L.viPrevP L.viNextP L.eiNextP).symm
  have hreasm0 : Assn.list L.descP L.descList *
      Assn.list L.hdrP [S.edgeNext, S.incNext, S.numEdges, S.totalInc] *
      Assn.list L.vDegP S.vDeg * Assn.list L.vIncHeadP S.vIncHead * Assn.list L.vMarkP vMark *
      Assn.list L.eActiveP S.eActive * Assn.list L.eSizeP S.eSize * Assn.list L.eIncHeadP S.eIncHead *
      Assn.list L.eMarkP S.eMark * Assn.list L.incVP S.incV * Assn.list L.incEP S.incE *
      Assn.list L.viPrevP S.viPrev * Assn.list L.viNextP S.viNext * Assn.list L.eiNextP S.eiNext =
      hgAssn L { S with vMark := vMark } := rfl
  sep_apply hreasm0
  -- Registers: [descP, vOut, vLen, bdOut, vDegP, vMarkP, i, bdLen, v, c, d]
  sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    let bdPref := (vOut.take q.1).filter fun v => decide (vMark.getD v 0 < S.vDeg.getD v 0)
    (⟨[L.descP, vOutP, vLen, bdOutP, L.vDegP, L.vMarkP, q.1, bdPref.length,
       q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      CollectWhileInv S vMark vOut bdOut vLen q.1 q.2.1 q.2.2.1,
      80 * (vLen - q.1) + 20,
      [hgAssn L { S with vMark := q.2.1 }, Assn.list vOutP vOut, Assn.list bdOutP q.2.2.1]⟩ : SInv))
    (fun q => vLen - q.1)
    from (0, vMark, bdOut, 0, 0, 0)
    with ⟨i, vm, bo, v_r, c_r, d_r⟩
  · obtain ⟨hi, hlm, hlo, hbo, hvm⟩ := hinv
    have hi_vo : i < vOut.length := lt_of_lt_of_le hcond hleV
    wr_set v₀ := vOut[i]'hi_vo
    have hv_in : v₀ ∈ vOut.take vLen := by
      have : i < (vOut.take vLen).length := by rw [List.length_take]; wr_omega
      have hget : (vOut.take vLen)[i] = v₀ := List.getElem_take
      exact hget ▸ List.getElem_mem this
    have hv_lt : v₀ < S.capV := ((hiffV v₀).mp hv_in).1
    have hv_not_prev : v₀ ∉ vOut.take i := by
      intro hm
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
      have hj_i : j < i := by rw [List.length_take] at hj; wr_omega
      rw [List.getElem_take] at hjeq
      have hinj := List.nodup_iff_injective_getElem.mp hndV
      have h1 : j < (vOut.take vLen).length := by rw [List.length_take]; wr_omega
      have h2 : i < (vOut.take vLen).length := by rw [List.length_take]; wr_omega
      have heq := hinj (a₁ := ⟨j, h1⟩) (a₂ := ⟨i, h2⟩) (by simpa [v₀] using hjeq)
      have : j = i := congrArg Fin.val heq; wr_omega
    have hvm_v : vm.getD v₀ 0 = vMark.getD v₀ 0 := by rw [hvm v₀ hv_lt, ite_eq_right hv_not_prev]
    have hvm_g : vm[v₀]'(by wr_omega) = vm.getD v₀ 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
    have hvD_g : S.vDeg[v₀]'(by wr_omega) = S.vDeg.getD v₀ 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by wr_omega)]; rfl
    have hbd_le : ((vOut.take i).filter fun u => decide (vMark.getD u 0 < S.vDeg.getD u 0)).length ≤ i :=
      (List.length_filter_le _ _).trans (by rw [List.length_take]; wr_omega)
    have htake_succ : vOut.take (i + 1) = vOut.take i ++ [v₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_vo, Option.toList_some]
    sep_apply (hgAssn_eq L { S with vMark := vm })
    sep_step
    sep_step; rw [hvm_g] at hc; subst hc
    sep_step; rw [hvD_g] at hd; subst hd
    sep_step -- if c < d
    · have hlt_cd : vMark.getD v₀ 0 < S.vDeg.getD v₀ 0 := by rw [← hvm_v]; exact hcond_1
      sep_step; sep_step; sep_step; sep_step
      sep_apply (hgAssn_eq L { S with vMark := vm.set v₀ 0 }).symm
      wr_set bdP := (vOut.take i).filter fun u => decide (vMark.getD u 0 < S.vDeg.getD u 0)
      have hfilt : (vOut.take (i + 1)).filter (fun u => decide (vMark.getD u 0 < S.vDeg.getD u 0)) =
          bdP ++ [v₀] := by
        simp only [htake_succ, List.filter_append, List.filter_cons, decide_eq_true hlt_cd,
          List.filter_nil, ↓reduceIte]; rfl
      sep_step
      · rw [hfilt]; simp [hbdLen]
      · refine ⟨by wr_omega, by simp [hlm], by simp [hlo], ?_, fun u hu => ?_⟩
        · rw [hfilt, List.length_append, List.length_singleton, List.take_add_one,
            List.take_set_of_le (le_refl _), hbo, List.getElem?_set_self (by wr_omega), Option.toList_some]
        · simp only [htake_succ, List.mem_append, List.mem_singleton]
          by_cases huv : u = v₀
          · subst u; rw [hg_getD_set_self (by wr_omega : v₀ < vm.length), ite_eq_left (Or.inr rfl)]
          · rw [hg_getD_set_ne (Ne.symm huv), hvm u hu]
            by_cases hm : u ∈ vOut.take i
            · rw [ite_eq_left hm, ite_eq_left (Or.inl hm)]
            · rw [ite_eq_right hm, ite_eq_right (by tauto)]
    · have hge_cd : ¬ vMark.getD v₀ 0 < S.vDeg.getD v₀ 0 := by rw [← hvm_v]; wr_omega
      sep_step; sep_step
      sep_apply (hgAssn_eq L { S with vMark := vm.set v₀ 0 }).symm
      wr_set bdP := (vOut.take i).filter fun u => decide (vMark.getD u 0 < S.vDeg.getD u 0)
      have hfilt : (vOut.take (i + 1)).filter (fun u => decide (vMark.getD u 0 < S.vDeg.getD u 0)) = bdP := by
        simp only [htake_succ, List.filter_append, List.filter_cons, decide_eq_false hge_cd,
          Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.append_nil]; rfl
      sep_step
      · rw [hfilt]
      · refine ⟨by wr_omega, by simp [hlm], hlo, by rw [hfilt]; exact hbo, fun u hu => ?_⟩
        · simp only [htake_succ, List.mem_append, List.mem_singleton]
          by_cases huv : u = v₀
          · subst u; rw [hg_getD_set_self (by wr_omega : v₀ < vm.length), ite_eq_left (Or.inr rfl)]
          · rw [hg_getD_set_ne (Ne.symm huv), hvm u hu]
            by_cases hm : u ∈ vOut.take i
            · rw [ite_eq_left hm, ite_eq_left (Or.inl hm)]
            · rw [ite_eq_right hm, ite_eq_right (by tauto)]
  · obtain ⟨hi, hlm, hlo, hbo, hvm⟩ := hinv
    have hieq : i = vLen := by wr_omega
    subst hieq
    have hvm_zero : vm = S.vMark := by
      rw [hV.vMark_zero]
      apply List.ext_getElem (by rw [hlm, List.length_replicate])
      intro u hu _
      rw [List.getElem_replicate]
      have hg : vm[u] = vm.getD u 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; rfl
      rw [hg, hvm u (by wr_omega)]
      split_ifs with hm
      · rfl
      · by_contra hnz
        exact hm ((hiffV u).mpr ⟨by wr_omega, Nat.pos_of_ne_zero hnz⟩)
    rw [hvm_zero]
    sep_run
  · exact ⟨Nat.zero_le _, hlenM, rfl, by simp, fun _ _ => by simp⟩

/-- **Korhonen, Lemma 3.10 (`lem:hypergraph_impl2`)**:
Given a duplicate-free list `C` of active hyperedges of `G` at `(cPtr, cLen)`, writes
duplicate-free lists for `V(C)` to `vOut` and `bd(C)` to `bdOut`, stores `[|V(C)|, |bd(C)|]` at
`outHdr`, restores all scratch arrays to zero, and returns `|bd(C)|`, in
`O(∑_{e ∈ C} (|V(e)| + 1) + 1) = O(|C| · (rank(G) + 1) + 1)` time. -/
wram_def hgComputeBd (markEdgeP collectBdP : ℕ) (descP, cPtr, cLen, vOut, bdOut, outHdr) {
  i := 0
  vLen := 0
  while i < cLen {
    e := mem[cPtr + i]
    vLen := markEdgeP(descP, e, vOut, vLen)
    i := i + 1
  }
  bdLen := collectBdP(descP, vOut, vLen, bdOut)
  mem[outHdr] := vLen
  mem[outHdr + 1] := bdLen
  return bdLen
}

/-- Exact linear cost shape for `hgComputeBd`: `∑_{e ∈ C} (|V(e)| + 1) + 1`. -/
def edgeSetWork (G : HGraph ℕ ℕ) (C : List ℕ) : ℕ :=
  (C.map fun e => (G.inc e).card + 1).sum + 1

lemma edgeSetWork_le_rank (G : HGraph ℕ ℕ) (C : List ℕ) (hC : ∀ e ∈ C, e ∈ G.edges) :
    edgeSetWork G C ≤ C.length * (G.rank + 1) + 1 := by
  unfold edgeSetWork
  have hle : (C.map fun e => (G.inc e).card + 1).sum ≤ (C.map fun _ => G.rank + 1).sum := by
    induction C with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hr : (G.inc e).card ≤ G.rank :=
        Finset.le_sup (f := fun x => (G.inc x).card) (hC e (List.mem_cons_self ..))
      have ih' := ih fun x hx => hC x (List.mem_cons_of_mem e hx)
      wr_omega
  have hconst : (C.map fun _ => G.rank + 1).sum = C.length * (G.rank + 1) := by
    induction C with
    | nil => simp
    | cons _ rest ih => simp [List.map_cons, List.sum_cons]; ring
  wr_omega

def hgComputeBdSpec (w : ℕ) : Spec (HGLayout × HGState × List ℕ × List ℕ × List ℕ) where
  pre := fun (L, S, C, vOut, bdOut) args =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ) (a0 : ℕ) (a1 : ℕ),
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr] ∧ S.Valid ∧
        C.Nodup ∧ (∀ e ∈ C, e ∈ S.toHGraph.edges) ∧
        (C.map fun e => (S.toHGraph.inc e).card).sum ≤ vOut.length ∧
        (C.map fun e => (S.toHGraph.inc e).card).sum ≤ bdOut.length ∧
        C.length + 1 < 2 ^ w ∧
        L.descP + 13 < 2 ^ w ∧ L.vDegP + S.capV < 2 ^ w ∧ L.vMarkP + S.capV < 2 ^ w ∧
        L.eIncHeadP + S.capE < 2 ^ w ∧ L.incVP + S.capI < 2 ^ w ∧ L.eiNextP + S.capI < 2 ^ w ∧
        cPtr + C.length < 2 ^ w ∧ vOutP + vOut.length < 2 ^ w ∧
        bdOutP + bdOut.length < 2 ^ w ∧ outHdr + 2 < 2 ^ w⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut * Assn.list bdOutP bdOut *
      (outHdr ↦ a0) * (outHdr + 1 ↦ a1)
  post := fun (L, S, C, vOut, bdOut) args r =>
    ⨆ (cPtr : ℕ) (vOutP : ℕ) (bdOutP : ℕ) (outHdr : ℕ)
      (vOut' : List ℕ) (bdOut' : List ℕ) (vLen : ℕ),
      ⌜args = [L.descP, cPtr, C.length, vOutP, bdOutP, outHdr] ∧
        vOut'.length = vOut.length ∧ bdOut'.length = bdOut.length ∧
        vLen ≤ vOut.length ∧ r ≤ bdOut.length ∧
        (vOut'.take vLen).Nodup ∧ (vOut'.take vLen).toFinset = S.toHGraph.edgeVerts C.toFinset ∧
        (bdOut'.take r).Nodup ∧ (bdOut'.take r).toFinset = S.toHGraph.bd C.toFinset ∧
        vLen = (S.toHGraph.edgeVerts C.toFinset).card ∧
        r = S.toHGraph.lam C.toFinset⌝ *
      hgAssn L S * Assn.list cPtr C * Assn.list vOutP vOut' * Assn.list bdOutP bdOut' *
      (outHdr ↦ vLen) * (outHdr + 1 ↦ r)

private structure ComputeBdWhileInv (S : HGState) (C vOut : List ℕ) (i : ℕ)
    (vm vo : List ℕ) (vl : ℕ) : Prop where
  hi : i ≤ C.length
  lenM : vm.length = S.capV
  lenO : vo.length = vOut.length
  vl_le : vl ≤ ((C.take i).map fun e => (S.toHGraph.inc e).card).sum
  vm_eq : ∀ u < S.capV, vm.getD u 0 = edgeCountIn S (C.take i) u
  ndO : (vo.take vl).Nodup
  iffO : ∀ u, u ∈ vo.take vl ↔ u < S.capV ∧ 0 < vm.getD u 0

theorem hgComputeBd_meets {w : ℕ} {p : Program} {f markP collectP : ℕ}
    (hp : p.procs[f]? = some (hgComputeBd markP collectP))
    (hmark : Meets w p markP ((hgMarkEdgeSpec w).withCost fun x _ => 80 * (x.2.1.toHGraph.inc x.2.2.1).card + 80))
    (hcol : Meets w p collectP ((hgCollectBdSpec w).withCost fun x _ => 80 * x.2.2.2.2.1 + 50)) :
    Meets w p f ((hgComputeBdSpec w).withCost fun x _ => 220 * edgeSetWork x.2.1.toHGraph x.2.2.1 + 150) := by
  sep_enter ⟨L, S, C, vOut, bdOut⟩ with hV hndC hCsub hcapVOut hcapBOut hfitC hdesc hvD hvM heH hiV heiN hcP hvOutP hbdOutP hhdrP
  have hsum_split : ∀ i ≤ C.length,
      ((C.take i).map fun e => (S.toHGraph.inc e).card).sum +
      ((C.drop i).map fun e => (S.toHGraph.inc e).card).sum =
      (C.map fun e => (S.toHGraph.inc e).card).sum := fun i _ => by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  sep_step; sep_step
  -- Registers: [descP, cPtr, cLen, vOut, bdOut, outHdr, i, vLen, e, bdLen]
  sep_while (fun (q : ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    (⟨[L.descP, cPtr, C.length, vOutP, bdOutP, outHdr, q.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2],
      ComputeBdWhileInv S C vOut q.1 q.2.1 q.2.2.1 q.2.2.2.1,
      140 * ((C.drop q.1).map fun e => (S.toHGraph.inc e).card + 1).sum +
        80 * (C.map fun e => (S.toHGraph.inc e).card).sum + 100,
      [hgAssn L { S with vMark := q.2.1 }, Assn.list cPtr C, Assn.list vOutP q.2.2.1,
        Assn.list bdOutP bdOut, (outHdr ↦ a0), (outHdr + 1 ↦ a1)]⟩ : SInv))
    (fun q => C.length - q.1)
    from (0, S.vMark, vOut, 0, 0, 0)
    with ⟨i, vm, vo, vl, e_r, bd_r⟩
  · obtain ⟨hi, hlm, hlo, hvl, hvm, hndO, hiffO⟩ := hinv
    wr_set e₀ := C[i]'hcond
    have he : e₀ ∈ S.toHGraph.edges := hCsub e₀ (List.getElem_mem hcond)
    have hdrop_eq : C.drop i = e₀ :: C.drop (i + 1) := List.drop_eq_getElem_cons hcond
    have htake_eq : C.take (i + 1) = C.take i ++ [e₀] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hcond, Option.toList_some]
    have hvl_cap : vl + (S.toHGraph.inc e₀).card ≤ vo.length := by
      have hs := hsum_split i (le_of_lt hcond)
      rw [hdrop_eq, List.map_cons, List.sum_cons] at hs; wr_omega
    have hfit_vm : ∀ u < S.capV, vm.getD u 0 + 1 < 2 ^ w := fun u hu => by
      rw [hvm u hu]
      have hle : edgeCountIn S (C.take i) u ≤ (C.take i).length := List.countP_le_length
      have hlt : (C.take i).length ≤ C.length := (List.length_take_le i C).trans hi
      wr_omega
    sep_step
    sep_step from (L, S, e₀, vm, vo, vl)
    subst hvLen
    have hms := markEdgeStep_spec hV he hlm ⟨hndO, hiffO⟩ hvl_cap
    wr_set res := markEdgeStep S.incV (S.eSlots e₀) vm vo vl
    have hcard_e : (S.eSlots e₀).length = (S.toHGraph.inc e₀).card := by
      have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp he
      rw [((hV.eSLL e₀ (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha).2.1, hV.eSize_eq_card_inc he]
    sep_run
    · rw [hdrop_eq, List.map_cons, List.sum_cons]; wr_omega
    · refine ⟨by wr_omega, hms.1, by rw [hms.2.1, hlo], ?_, fun u hu => ?_, hms.2.2.2.2.1, hms.2.2.2.2.2⟩
      · rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have := hms.2.2.1; wr_omega
      · rw [hms.2.2.2.1 u hu, hvm u hu, htake_eq]; simp [edgeCountIn, List.countP_append]
  · obtain ⟨hi, hlm, hlo, hvl, hvm, hndO, hiffO⟩ := hinv
    have hieq : i = C.length := by wr_omega
    subst hieq
    have htake_all : C.take C.length = C := List.take_length
    rw [htake_all] at hvl hvm
    have hvl_le_vo : vl ≤ vo.length := by wr_omega
    have hvl_le_bo : vl ≤ bdOut.length := by wr_omega
    sep_step from (L, S, vm, vo, vl, bdOut)
    sep_step; sep_step
    have hV_set : (vo.take vl).toFinset = S.toHGraph.edgeVerts C.toFinset := by
      ext u
      rw [List.mem_toFinset, hiffO u, HGraph.mem_edgeVerts]
      constructor
      · rintro ⟨hu, hpos⟩
        rw [hvm u hu, edgeCountIn, List.countP_pos_iff] at hpos
        obtain ⟨e, heC, hdec⟩ := hpos
        exact ⟨e, List.mem_toFinset.mpr heC, of_decide_eq_true hdec⟩
      · rintro ⟨e, heC, hue⟩
        have heC' := List.mem_toFinset.mp heC
        have heG := hCsub e heC'
        have ⟨he_lt, ha⟩ := hV.mem_edges_iff.mp heG
        have hu_lt : u < S.capV := by
          simp only [HGState.toHGraph, List.mem_toFinset, List.mem_map] at hue
          obtain ⟨s, hs, rfl⟩ := hue
          exact (((hV.eSLL e (lt_of_lt_of_le he_lt hV.edgeNext_le)).1 ha).2.2.2 s hs).2
        refine ⟨hu_lt, ?_⟩
        rw [hvm u hu_lt, edgeCountIn, List.countP_pos_iff]
        exact ⟨e, heC', decide_eq_true hue⟩
    have hbd_nd : (collectBdList S.vDeg vm vo vl).Nodup := hndO.filter _
    have hbd_set : (collectBdList S.vDeg vm vo vl).toFinset = S.toHGraph.bd C.toFinset := by
      ext u
      have hCfin_sub : C.toFinset ⊆ S.toHGraph.edges := fun e he => hCsub e (List.mem_toFinset.mp he)
      rw [List.mem_toFinset, collectBdList, List.mem_filter, decide_eq_true_eq,
        S.toHGraph.mem_bd_of_subset hCfin_sub]
      constructor
      · rintro ⟨hu_in, hlt_d⟩
        have ⟨hu_lt, hpos⟩ := (hiffO u).mp hu_in
        rw [hvm u hu_lt] at hpos hlt_d
        have hcnt_eq : edgeCountIn S C u = (C.toFinset.filter fun e => u ∈ S.toHGraph.inc e).card := by
          rw [edgeCountIn, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hndC.filter _)]
          congr 1; ext e; simp
        rw [hV.vDeg_eq_card_incEdges hu_lt, hcnt_eq] at hlt_d
        have hsub_f : C.toFinset.filter (fun e => u ∈ S.toHGraph.inc e) ⊆ S.toHGraph.incEdges u :=
          fun e he => Finset.mem_filter.mpr ⟨hCfin_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
        have hnot_sub : ¬ S.toHGraph.incEdges u ⊆ C.toFinset.filter (fun e => u ∈ S.toHGraph.inc e) :=
          fun h => by have := Finset.card_le_card h; wr_omega
        obtain ⟨e₂, he₂, he₂not⟩ := Finset.not_subset.mp hnot_sub
        rw [HGraph.incEdges, Finset.mem_filter] at he₂
        have he₂notC : e₂ ∉ C.toFinset := fun h => he₂not (Finset.mem_filter.mpr ⟨h, he₂.2⟩)
        rw [edgeCountIn, List.countP_pos_iff] at hpos
        obtain ⟨e₁, he₁C, hdec₁⟩ := hpos
        exact ⟨⟨e₁, List.mem_toFinset.mpr he₁C, of_decide_eq_true hdec₁⟩,
          ⟨e₂, HGraph.mem_compl.mpr ⟨he₂.1, he₂notC⟩, he₂.2⟩⟩
      · rintro ⟨⟨e₁, he₁C, hu₁⟩, ⟨e₂, he₂c, hu₂⟩⟩
        have hu_in : u ∈ vo.take vl := by
          rw [← List.mem_toFinset, hV_set]
          exact HGraph.mem_edgeVerts.mpr ⟨e₁, he₁C, hu₁⟩
        have hu_lt := ((hiffO u).mp hu_in).1
        refine ⟨hu_in, ?_⟩
        rw [hvm u hu_lt, hV.vDeg_eq_card_incEdges hu_lt]
        have hcnt_eq : edgeCountIn S C u = (C.toFinset.filter fun e => u ∈ S.toHGraph.inc e).card := by
          rw [edgeCountIn, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hndC.filter _)]
          congr 1; ext e; simp
        rw [hcnt_eq]
        have hsub_f : C.toFinset.filter (fun e => u ∈ S.toHGraph.inc e) ⊆ S.toHGraph.incEdges u :=
          fun e he => Finset.mem_filter.mpr ⟨hCfin_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_f |>.mpr ?_)
        refine ⟨e₂, Finset.mem_filter.mpr ⟨(HGraph.mem_compl.mp he₂c).1, hu₂⟩, fun hm =>
          (HGraph.mem_compl.mp he₂c).2 (Finset.mem_filter.mp hm).1⟩
    have hbd_le : (collectBdList S.vDeg vm vo vl).length ≤ bdOut.length :=
      (List.length_filter_le _ _).trans (by rw [List.length_take]; wr_omega)
    sep_run
    · rw [hbdLen, HGraph.lam, ← hbd_set, List.toFinset_card_of_nodup hbd_nd]
    · rw [hbdLen, h_2]; exact hbd_nd
    · rw [← hV_set, List.toFinset_card_of_nodup hndO, List.length_take, min_eq_left hvl_le_vo]
  · have hle : (C.map fun e => (S.toHGraph.inc e).card).sum ≤
        (C.map fun e => (S.toHGraph.inc e).card + 1).sum := by
      induction C with
      | nil => simp
      | cons _ _ ih => simp [List.map_cons, List.sum_cons]; wr_omega
    simp only [edgeSetWork, List.drop_zero]; wr_omega
  · refine ⟨Nat.zero_le _, hV.len_vMark, rfl, by simp, fun u _ => ?_, by simp, fun u => ?_⟩
    · rw [hV.vMark_zero]; by_cases hu : u < S.capV
      · simp [edgeCountIn, List.getD_eq_getElem?_getD, hu]
      · have hle : (List.replicate S.capV 0).length ≤ u := by simp; wr_omega
        simp [edgeCountIn, List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    · rw [hV.vMark_zero]; by_cases hu : u < S.capV
      · simp [List.getD_eq_getElem?_getD, hu]
      · have hle : (List.replicate S.capV 0).length ≤ u := by simp; wr_omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]

end MinorDecomp
