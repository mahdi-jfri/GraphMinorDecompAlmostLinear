module

public import MinorDecomp.Folio.LiftAlgoApply
public import MinorDecomp.Folio.TableQueryAlgo
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Local-Witness Application Loops (`LiftAlgoLoops`, Lemma 14.2)

Provides the flat single-loop procedures for applying one local piece witness in **Lemma 14.2**
(Section 14):

1. `findEdgeIdxProg`: finds an edge index `locJ < R.graph.m` joining `(p1, p2)` in `R.encode`.
2. `applyLocalBranchesProg`: loops `idx = 0 .. numParts - 1` lifting `W_i.branches[idx]` into
   `(seenV, bPairs)`.
3. `applyLocalTreesProg`: loops `idx = 0 .. numParts - 1` lifting `W_i.branchTrees[idx]` into
   `ePairs`.
4. `applyLocalJoinsProg`: loops `k = 0 .. jnSlice.length - 1` lifting piece-`i`-supplied joining
   edges into `lJoin[j]`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Helper lemmas for `encLists` and flat pair lists -/

private lemma encLists_split_at (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
    encLists ls =
      (ls.length :: (ls.take u).flatMap encList) ++
      encList (ls[u]'hu) ++
      (ls.drop (u + 1)).flatMap encList := by
  have hsplit : ls = ls.take u ++ (ls[u]'hu) :: ls.drop (u + 1) := by
    conv_lhs => rw [← List.take_append_drop u ls]
    congr 1; exact List.drop_eq_getElem_cons hu
  unfold encLists
  simp only [List.cons_append, List.append_assoc]
  congr 1
  conv_lhs => rw [hsplit]
  simp only [List.flatMap_append, List.flatMap_cons]

private lemma pairFlat_len_loops (ps : List (ℕ × ℕ)) :
    (ps.flatMap fun e => [e.1, e.2]).length = 2 * ps.length := by
  induction ps with
  | nil => simp
  | cons _ t ih => simp [ih]; wr_omega

/-! ## Section 1: `findEdgeIdxProg` -/

wram_def findEdgeIdxProg (rPtr, p1, p2) {
  rM := mem[rPtr + 1]
  k := 0
  while k < rM {
    a := mem[rPtr + 2 + k + k]
    b := mem[rPtr + 2 + k + k + 1]
    if a == p1 {
      if b == p2 {
        return k
      } else {
        skip
      }
    } else {
      if a == p2 {
        if b == p1 {
          return k
        } else {
          skip
        }
      } else {
        skip
      }
    }
    k := k + 1
  }
  return rM
}

def findEdgeIdxSpec (w : ℕ) : Spec (ConcreteRow × ℕ × ℕ) where
  pre := fun (R, p1, p2) args => ⨆ (rPtr : ℕ),
    ⌜args = [rPtr, p1, p2] ∧
      (∃ k < R.graph.m,
        let e := R.graph.edges.getD k (0, 0)
        (e.1 = p1 ∧ e.2 = p2) ∨ (e.1 = p2 ∧ e.2 = p1)) ∧
      rPtr + R.encode.length < 2 ^ w ∧
      R.graph.m + 2 < 2 ^ w ∧ p1 < 2 ^ w ∧ p2 < 2 ^ w⌝ *
    Assn.list rPtr R.encode
  post := fun (R, p1, p2) args k => ⨆ (rPtr : ℕ),
    ⌜args = [rPtr, p1, p2] ∧
      k < R.graph.m ∧
      let e := R.graph.edges.getD k (0, 0)
      (e.1 = p1 ∧ e.2 = p2) ∨ (e.1 = p2 ∧ e.2 = p1)⌝ *
    Assn.list rPtr R.encode

def findEdgeIdxCost (rM : ℕ) : ℕ := 50 * rM + 40

private lemma row_encode_edge_getElem (R : ConcreteRow) {k : ℕ} (hk : k < R.graph.m) :
    R.encode[2 + k + k]'(by
      have hlen : R.encode.length = 2 + 2 * R.graph.m + (encLists R.labels).length := by
        simp [ConcreteRow.encode, Graph.encode, encPairs, Graph.m]; wr_omega
      wr_omega) = (R.graph.edges.getD k (0, 0)).1 ∧
    R.encode[2 + k + k + 1]'(by
      have hlen : R.encode.length = 2 + 2 * R.graph.m + (encLists R.labels).length := by
        simp [ConcreteRow.encode, Graph.encode, encPairs, Graph.m]; wr_omega
      wr_omega) = (R.graph.edges.getD k (0, 0)).2 := by
  have henc : R.encode = [R.graph.n, R.graph.m] ++ edgeCells R.graph.edges ++ encLists R.labels := by
    simp [ConcreteRow.encode, Graph.encode, encPairs, edgeCells, Graph.m]
  have hec_len : (edgeCells R.graph.edges).length = R.graph.m + R.graph.m := length_edgeCells R.graph.edges
  have hget := edgeCells_getD (E := R.graph.edges) hk
  constructor
  · have h1 : R.encode[2 + k + k]'(by simp [henc, hec_len]; wr_omega) = (edgeCells R.graph.edges)[k + k]'(by wr_omega) := by
      simp only [henc]
      rw [List.getElem_append_left (by simp [hec_len]; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_cons, List.length_nil]; congr 1; wr_omega
    rw [h1, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hget.1
  · have h2 : R.encode[2 + k + k + 1]'(by simp [henc, hec_len]; wr_omega) = (edgeCells R.graph.edges)[k + k + 1]'(by wr_omega) := by
      simp only [henc]
      rw [List.getElem_append_left (by simp [hec_len]; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_cons, List.length_nil]; congr 1; wr_omega
    rw [h2, ← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hget.2

theorem findEdgeIdx_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some findEdgeIdxProg) :
    Meets w prog f ((findEdgeIdxSpec w).withCost fun x _ => findEdgeIdxCost x.1.graph.m) := by
  sep_enter ⟨R, p1, p2⟩ with hex hrW hmW hp1W hp2W
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hR_len : R.encode.length = 2 + 2 * R.graph.m + (encLists R.labels).length := by
    simp [ConcreteRow.encode, Graph.encode, encPairs, Graph.m]; wr_omega
  have hrM_get : R.encode[1]'(by wr_omega) = R.graph.m := by
    simp [ConcreteRow.encode, Graph.encode, encPairs, Graph.m]
  sep_step -- rM := mem[rPtr + 1]
  have hrM_eq : rM = R.graph.m := by rw [‹rM = _›]; exact hrM_get
  subst hrM_eq
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let k := st.1; let a_ := st.2.1; let b_ := st.2.2
      ⟨[rPtr, p1, p2, R.graph.m, k, a_, b_],
       k ≤ R.graph.m ∧
         ∀ j < k, ¬ (((R.graph.edges.getD j (0, 0)).1 = p1 ∧ (R.graph.edges.getD j (0, 0)).2 = p2) ∨
                     ((R.graph.edges.getD j (0, 0)).1 = p2 ∧ (R.graph.edges.getD j (0, 0)).2 = p1)),
       50 * (R.graph.m - k) + 15,
       [Assn.list rPtr R.encode]⟩)
    (fun st => R.graph.m - st.1)
    from (0, 0, 0)
    with ⟨k, a_, b_⟩
  · have hk : k < R.graph.m := by wr_omega
    obtain ⟨ha_get, hb_get⟩ := row_encode_edge_getElem R hk
    sep_step -- a := mem[rPtr + 2 + k + k]
    have ha_eq : a = (R.graph.edges.getD k (0, 0)).1 := by rw [‹a = _›]; convert ha_get using 1; congr 1; wr_omega
    subst ha_eq
    sep_step -- b := mem[rPtr + 2 + k + k + 1]
    have hb_eq : b = (R.graph.edges.getD k (0, 0)).2 := by rw [‹b = _›]; convert hb_get using 1; congr 1; wr_omega
    subst hb_eq
    sep_step -- if a == p1
    · sep_step -- if b == p2
      · sep_step -- return k
      · sep_step -- skip
        sep_step -- k := k + 1
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rintro (⟨_, h2⟩ | ⟨h1, h2⟩) <;> wr_omega
          · exact hinv_1 j (by wr_omega)
    · sep_step -- if a == p2
      · sep_step -- if b == p1
        · sep_step -- return k
        · sep_step -- skip
          sep_step -- k := k + 1
          · intro j hj
            by_cases hjk : j = k
            · subst hjk; rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> wr_omega
            · exact hinv_1 j (by wr_omega)
      · sep_step -- skip
        sep_step -- k := k + 1
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> wr_omega
          · exact hinv_1 j (by wr_omega)
  · exfalso
    obtain ⟨j, hj, hmatch⟩ := hex
    exact hinv_1 j (by wr_omega) hmatch
  · unfold findEdgeIdxCost; wr_omega

/-! ## Section 2: `applyLocalBranchesProg`, `applyLocalTreesProg`, `applyLocalJoinsProg` -/

/-- Iterated `applyOneBranchFold` over `idx = 0 .. k - 1` of `W_i.branches`. -/
def applyBranchesFold (partBr origV : List ℕ) (branches : List (List ℕ)) :
    ℕ → List ℕ × List (ℕ × ℕ) → List ℕ × List (ℕ × ℕ)
  | 0, st => st
  | idx + 1, st =>
    applyOneBranchFold (partBr.getD idx 0) origV (branches.getD idx [])
      (applyBranchesFold partBr origV branches idx st)

theorem applyBranchesFold_preserves {gn : ℕ} {partBr origV : List ℕ} {branches : List (List ℕ)}
    {seenV : List ℕ} {bPairs : List (ℕ × ℕ)}
    (hov : ∀ idx < branches.length, ∀ z ∈ branches.getD idx [], z < origV.length ∧ origV.getD z 0 < gn)
    (hseen : SeenBPairsValid gn seenV bPairs) :
    ∀ k ≤ branches.length,
      let res := applyBranchesFold partBr origV branches k (seenV, bPairs)
      SeenBPairsValid gn res.1 res.2 ∧
      (∀ p ∈ bPairs, p ∈ res.2) ∧
      (∀ p ∈ res.2, p ∈ bPairs ∨ ∃ idx < k, ∃ z ∈ branches.getD idx [], p = (partBr.getD idx 0, origV.getD z 0)) ∧
      (∀ idx < k, ∀ z ∈ branches.getD idx [], origV.getD z 0 ∈ res.2.map Prod.snd) := by
  intro k; induction k with
  | zero =>
    intro _; exact ⟨hseen, fun _ h => h, fun _ h => Or.inl h, fun _ h => by wr_omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4⟩ := ih (by wr_omega)
    obtain ⟨s1, s2, s3, s4⟩ :=
      applyOneBranchFold_preserves (u := partBr.getD k 0) (hov k (by wr_omega)) h1
    refine ⟨s1, fun p hp => s2 p (h2 p hp), fun p hp => ?_, fun idx hidx z hz => ?_⟩
    · rcases s3 p hp with hpre | ⟨z, hz, rfl⟩
      · rcases h3 p hpre with hp0 | ⟨idx, hidx, z, hz, rfl⟩
        · exact Or.inl hp0
        · exact Or.inr ⟨idx, by wr_omega, z, hz, rfl⟩
      · exact Or.inr ⟨k, by wr_omega, z, hz, rfl⟩
    · by_cases hik : idx = k
      · subst hik; exact s4 z hz
      · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp (h4 idx (by wr_omega) z hz)
        exact List.mem_map.mpr ⟨p, s2 p hp, hp2⟩

wram_def applyLocalBranchesProg (applyOneBP : ℕ)
    (numParts, partBrPtr, bAllPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell) {
  p := bAllPtr + 1
  idx := 0
  while idx < numParts {
    u := mem[partBrPtr + idx]
    p := applyOneBP(u, p, origVPtr, seenVPtr, bPairsPtr, bLenCell)
    idx := idx + 1
  }
  return p
}

def applyLocalBranchesSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) × List ℕ × List (ℕ × ℕ)) where
  pre := fun (gn, numParts, partBr, origV, branches, seenV, bPairs) args =>
    ⨆ (partBrPtr : ℕ) (bAllPtr : ℕ) (origVPtr : ℕ) (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    ⌜args = [numParts, partBrPtr, bAllPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell] ∧
      numParts ≤ partBr.length ∧ numParts ≤ branches.length ∧
      (∀ idx < numParts, partBr.getD idx 0 < 2 ^ w) ∧
      (∀ idx < branches.length, ∀ z ∈ branches.getD idx [], z < origV.length ∧ origV.getD z 0 < gn) ∧
      SeenBPairsValid gn seenV bPairs ∧
      partBrPtr + partBr.length < 2 ^ w ∧
      bAllPtr + (encLists branches).length < 2 ^ w ∧
      origVPtr + origV.length < 2 ^ w ∧
      seenVPtr + gn < 2 ^ w ∧ bPairsPtr + 2 * gn < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
      2 * gn + 2 < 2 ^ w ∧ (encLists branches).length + 2 < 2 ^ w⌝ *
    Assn.list partBrPtr partBr *
    Assn.list bAllPtr (encLists branches) *
    Assn.list origVPtr origV *
    Assn.list seenVPtr seenV *
    Assn.list bPairsPtr (edgeCells bPairs) *
    Assn.block (bPairsPtr + 2 * bPairs.length) (2 * gn - 2 * bPairs.length) *
    (bLenCell ↦ bPairs.length)
  post := fun (gn, numParts, partBr, origV, branches, seenV, bPairs) args endP =>
    ⨆ (partBrPtr : ℕ) (bAllPtr : ℕ) (origVPtr : ℕ) (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    let res := applyBranchesFold partBr origV branches numParts (seenV, bPairs)
    ⌜args = [numParts, partBrPtr, bAllPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell] ∧
      endP = bAllPtr + encListsPrefixLen branches numParts⌝ *
    Assn.list partBrPtr partBr *
    Assn.list bAllPtr (encLists branches) *
    Assn.list origVPtr origV *
    Assn.list seenVPtr res.1 *
    Assn.list bPairsPtr (edgeCells res.2) *
    Assn.block (bPairsPtr + 2 * res.2.length) (2 * gn - 2 * res.2.length) *
    (bLenCell ↦ res.2.length)

def applyLocalBranchesCost (branches : List (List ℕ)) : ℕ :=
  (pushVertPairCost + 120) * (encLists branches).length + 80

theorem applyLocalBranches_meets {w : ℕ} {prog : Program} {f applyOneBP : ℕ}
    (hp : prog.procs[f]? = some (applyLocalBranchesProg applyOneBP))
    (hone : Meets w prog applyOneBP ((applyOneLocalBranchSpec w).withCost fun x _ =>
      applyOneLocalBranchCost x.2.2.2.1.length)) :
    Meets w prog f ((applyLocalBranchesSpec w).withCost fun x _ =>
      applyLocalBranchesCost x.2.2.2.2.1) := by
  sep_enter ⟨gn, numParts, partBr, origV, branches, seenV0, bPairs0⟩ with
    hnp_pb hnp_br hpbW hov hseen0 hpbPtrW hbAllW hoW hsW hbpW hblW h2gW hbeW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hbAll_pos : 1 ≤ (encLists branches).length := by simp [encLists]
  sep_step -- p := bAllPtr + 1
  sep_step -- idx := 0
  wr_set Kstep := pushVertPairCost + 120
  sep_while
    (fun (st : ℕ × ℕ) =>
      let idx := st.1; let u_ := st.2
      let pLen := encListsPrefixLen branches idx
      let cur := applyBranchesFold partBr origV branches idx (seenV0, bPairs0)
      ⟨[numParts, partBrPtr, bAllPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell,
        bAllPtr + pLen, idx, u_],
       idx ≤ numParts,
       Kstep * ((encLists branches).length - pLen) + 30,
       [Assn.list partBrPtr partBr, Assn.list bAllPtr (encLists branches), Assn.list origVPtr origV,
        Assn.list seenVPtr cur.1,
        Assn.list bPairsPtr (edgeCells cur.2),
        Assn.block (bPairsPtr + 2 * cur.2.length) (2 * gn - 2 * cur.2.length),
        bLenCell ↦ cur.2.length]⟩)
    (fun st => numParts - st.1)
    from (0, 0)
    with ⟨idx, u_⟩
  · have hidx_np : idx < numParts := by wr_omega
    have hidx_br : idx < branches.length := by wr_omega
    wr_set bv := branches[idx]'hidx_br
    have hbv_eq : branches.getD idx [] = bv := List.getD_eq_getElem _ _ hidx_br
    wr_set cur := applyBranchesFold partBr origV branches idx (seenV0, bPairs0)
    have hcur_seen := (applyBranchesFold_preserves (partBr := partBr) hov hseen0 idx (by wr_omega)).1
    have hsp := encLists_split_at branches hidx_br
    wr_set bPre := branches.length :: (branches.take idx).flatMap encList
    wr_set bSuf := (branches.drop (idx + 1)).flatMap encList
    have hbPre_len : bPre.length = encListsPrefixLen branches idx := by simp [bPre, encListsPrefixLen]; wr_omega
    have hb_rejoin : Assn.list bAllPtr bPre *
        Assn.list (bAllPtr + encListsPrefixLen branches idx) (encList bv) *
        Assn.list (bAllPtr + encListsPrefixLen branches idx + (encList bv).length) bSuf =
        Assn.list bAllPtr (encLists branches) := by
      rw [hsp, Assn.list_append, Assn.list_append, hbPre_len]
      simp only [List.length_append, hbPre_len, ← Nat.add_assoc]; rfl
    have hb_len_eq : (encLists branches).length = encListsPrefixLen branches idx + (encList bv).length + bSuf.length := by
      rw [hsp, List.length_append, List.length_append, hbPre_len]
    have hpb_get : partBr[idx]'(by wr_omega) = partBr.getD idx 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hbv_ov : ∀ z ∈ bv, z < origV.length ∧ origV.getD z 0 < gn := fun z hz =>
      hov idx hidx_br z (hbv_eq.symm ▸ hz)
    have hbv_W : bv.length + 2 < 2 ^ w := by simp only [encList, List.length_cons] at hb_len_eq; wr_omega
    sep_step -- u := mem[partBrPtr + idx]
    sep_apply hb_rejoin.symm
    sep_step from (gn, partBr[idx]'(by wr_omega), origV, bv, cur.1, cur.2) -- applyOneBP
    sep_apply hb_rejoin
    sep_step -- idx := idx + 1
    all_goals
      try (rw [‹p = _›, encListsPrefixLen_succ branches hidx_br, hbv_eq]; simp [encList]; wr_omega)
      try (rw [hpb_get]; simp only [applyBranchesFold, hbv_eq]; rfl)
      try (have hsucc_p : encListsPrefixLen branches (idx + 1) = encListsPrefixLen branches idx + (1 + bv.length) := by
             rw [encListsPrefixLen_succ branches hidx_br, hbv_eq]; wr_omega
           have hdiffZ : ((encLists branches).length : ℤ) - encListsPrefixLen branches idx =
               (1 + (bv.length : ℤ)) + (((encLists branches).length : ℤ) - encListsPrefixLen branches (idx + 1)) := by
             simp only [encList, List.length_cons] at hb_len_eq; wr_omega
           have hmulZ : (Kstep : ℤ) * (((encLists branches).length : ℤ) - encListsPrefixLen branches idx) =
               (Kstep : ℤ) * (1 + bv.length) +
                 (Kstep : ℤ) * (((encLists branches).length : ℤ) - encListsPrefixLen branches (idx + 1)) := by
             rw [hdiffZ]; ring
           have hle_step : applyOneLocalBranchCost bv.length + 30 ≤ Kstep * (1 + bv.length) := by
             unfold applyOneLocalBranchCost
             have h1 : Kstep * (1 + bv.length) = Kstep + bv.length * Kstep := by ring
             have h2 : bv.length * (pushVertPairCost + 45) ≤ bv.length * Kstep :=
               Nat.mul_le_mul_left _ (by dsimp only [Kstep]; wr_omega)
             dsimp only [Kstep] at h1 h2 ⊢; wr_omega
           have hle_stepZ : (applyOneLocalBranchCost bv.length : ℤ) + 30 ≤ (Kstep : ℤ) * (1 + bv.length) := by
             exact_mod_cast hle_step
           have hp_le1 : encListsPrefixLen branches idx ≤ (encLists branches).length := by wr_omega
           have hp_le2 : encListsPrefixLen branches (idx + 1) ≤ (encLists branches).length := by
             simp only [encList, List.length_cons] at hb_len_eq; wr_omega
           have hcast1 : (((encLists branches).length - encListsPrefixLen branches idx : ℕ) : ℤ) =
               ((encLists branches).length : ℤ) - encListsPrefixLen branches idx := Nat.cast_sub hp_le1
           have hcast2 : (((encLists branches).length - encListsPrefixLen branches (idx + 1) : ℕ) : ℤ) =
               ((encLists branches).length : ℤ) - encListsPrefixLen branches (idx + 1) := Nat.cast_sub hp_le2
           rw [hpb_get]; dsimp only [cur]; simp only [applyBranchesFold, hbv_eq]
           sep_entail)
  · have hieq : idx = numParts := by wr_omega
    subst idx
    have hle_end : encListsPrefixLen branches numParts ≤ (encLists branches).length := by
      rw [← encListsPrefixLen_full branches]; unfold encListsPrefixLen
      have hsp : branches.flatMap encList =
          (branches.take numParts).flatMap encList ++ (branches.drop numParts).flatMap encList := by
        conv_lhs => rw [← List.take_append_drop numParts branches]
        exact List.flatMap_append
      rw [List.take_length, hsp, List.length_append]; wr_omega
    sep_step -- return p
    have : (0 : ℤ) ≤ (Kstep : ℤ) * ((encLists branches).length - encListsPrefixLen branches numParts) := by wr_nlinarith
    wr_omega
  · unfold applyLocalBranchesCost; dsimp only [Kstep]
    have hpos : 1 ≤ (encLists branches).length := by simp [encLists]
    have hmul : (pushVertPairCost + 120 : ℤ) * (((encLists branches).length : ℤ) - 1) ≤
        (pushVertPairCost + 120 : ℤ) * ((encLists branches).length : ℤ) := by wr_nlinarith
    simp only [encListsPrefixLen_zero, applyBranchesFold]
    push_cast; sep_entail

/-- Iterated `applyOneTreeList` over `idx = 0 .. k - 1` of `W_i.branchTrees`. -/
def applyTreesFold (partBr origE : List ℕ) (trees : List (List ℕ)) :
    ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, st => st
  | idx + 1, st =>
    applyTreesFold partBr origE trees idx st ++
      applyOneTreeList (partBr.getD idx 0) origE (trees.getD idx [])

theorem applyTreesFold_spec (partBr origE : List ℕ) (trees : List (List ℕ)) (ePairs0 : List (ℕ × ℕ)) (k : ℕ) :
    (applyTreesFold partBr origE trees k ePairs0).length =
      ePairs0.length + ((trees.take k).map List.length).sum ∧
    (∀ p, p ∈ applyTreesFold partBr origE trees k ePairs0 ↔
      p ∈ ePairs0 ∨ ∃ idx < k, ∃ e ∈ trees.getD idx [], p = (partBr.getD idx 0, origE.getD e 0)) := by
  induction k with
  | zero => simp [applyTreesFold]
  | succ k ih =>
    simp only [applyTreesFold, List.length_append, applyOneTreeList, List.length_map, List.mem_append, List.mem_map]
    constructor
    · rw [ih.1]
      by_cases hk : k < trees.length
      · rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.getD_eq_getElem _ _ hk]; wr_omega
      · rw [List.take_of_length_le (by wr_omega), List.take_of_length_le (by wr_omega),
          List.getD_eq_default _ _ (by wr_omega)]; simp
    · intro p; rw [ih.2]
      constructor
      · rintro ((h0 | ⟨idx, hidx, e, he, rfl⟩) | ⟨e, he, rfl⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨idx, by wr_omega, e, he, rfl⟩
        · exact Or.inr ⟨k, by wr_omega, e, he, rfl⟩
      · rintro (h0 | ⟨idx, hidx, e, he, rfl⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hik : idx = k
          · subst hik; exact Or.inr ⟨e, he, rfl⟩
          · exact Or.inl (Or.inr ⟨idx, by wr_omega, e, he, rfl⟩)

wram_def applyLocalTreesProg (applyOneTP : ℕ)
    (numParts, partBrPtr, tAllPtr, origEPtr, ePairsPtr, eLenCell) {
  p := tAllPtr + 1
  idx := 0
  while idx < numParts {
    u := mem[partBrPtr + idx]
    p := applyOneTP(u, p, origEPtr, ePairsPtr, eLenCell)
    idx := idx + 1
  }
  return p
}

def applyLocalTreesSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) × List (ℕ × ℕ)) where
  pre := fun (eCap, numParts, partBr, origE, trees, ePairs) args =>
    ⨆ (partBrPtr : ℕ) (tAllPtr : ℕ) (origEPtr : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ),
    ⌜args = [numParts, partBrPtr, tAllPtr, origEPtr, ePairsPtr, eLenCell] ∧
      numParts ≤ partBr.length ∧ numParts ≤ trees.length ∧
      (∀ idx < numParts, partBr.getD idx 0 < 2 ^ w) ∧
      (∀ idx < trees.length, ∀ e ∈ trees.getD idx [], e < origE.length) ∧
      ePairs.length + ((trees.take numParts).map List.length).sum ≤ eCap ∧
      partBrPtr + partBr.length < 2 ^ w ∧
      tAllPtr + (encLists trees).length < 2 ^ w ∧
      origEPtr + origE.length < 2 ^ w ∧
      ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧
      2 * eCap + 2 < 2 ^ w ∧ (encLists trees).length + 2 < 2 ^ w⌝ *
    Assn.list partBrPtr partBr *
    Assn.list tAllPtr (encLists trees) *
    Assn.list origEPtr origE *
    Assn.list ePairsPtr (edgeCells ePairs) *
    Assn.block (ePairsPtr + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) *
    (eLenCell ↦ ePairs.length)
  post := fun (eCap, numParts, partBr, origE, trees, ePairs) args endP =>
    ⨆ (partBrPtr : ℕ) (tAllPtr : ℕ) (origEPtr : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ),
    let res := applyTreesFold partBr origE trees numParts ePairs
    ⌜args = [numParts, partBrPtr, tAllPtr, origEPtr, ePairsPtr, eLenCell] ∧
      endP = tAllPtr + encListsPrefixLen trees numParts⌝ *
    Assn.list partBrPtr partBr *
    Assn.list tAllPtr (encLists trees) *
    Assn.list origEPtr origE *
    Assn.list ePairsPtr (edgeCells res) *
    Assn.block (ePairsPtr + 2 * res.length) (2 * eCap - 2 * res.length) *
    (eLenCell ↦ res.length)

def applyLocalTreesCost (trees : List (List ℕ)) : ℕ :=
  (pushPairCost + 120) * (encLists trees).length + 80

theorem applyLocalTrees_meets {w : ℕ} {prog : Program} {f applyOneTP : ℕ}
    (hp : prog.procs[f]? = some (applyLocalTreesProg applyOneTP))
    (hone : Meets w prog applyOneTP ((applyOneLocalTreeSpec w).withCost fun x _ =>
      applyOneLocalTreeCost x.2.2.2.1.length)) :
    Meets w prog f ((applyLocalTreesSpec w).withCost fun x _ =>
      applyLocalTreesCost x.2.2.2.2.1) := by
  sep_enter ⟨eCap, numParts, partBr, origE, trees, ePairs0⟩ with
    hnp_pb hnp_tr hpbW hoe heCap hpbPtrW htAllW hoW hepW helW h2eW hteW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have htAll_pos : 1 ≤ (encLists trees).length := by simp [encLists]
  sep_step -- p := tAllPtr + 1
  sep_step -- idx := 0
  wr_set Kstep := pushPairCost + 120
  sep_while
    (fun (st : ℕ × ℕ) =>
      let idx := st.1; let u_ := st.2
      let pLen := encListsPrefixLen trees idx
      let cur := applyTreesFold partBr origE trees idx ePairs0
      ⟨[numParts, partBrPtr, tAllPtr, origEPtr, ePairsPtr, eLenCell,
        tAllPtr + pLen, idx, u_],
       idx ≤ numParts,
       Kstep * ((encLists trees).length - pLen) + 30,
       [Assn.list partBrPtr partBr, Assn.list tAllPtr (encLists trees), Assn.list origEPtr origE,
        Assn.list ePairsPtr (edgeCells cur),
        Assn.block (ePairsPtr + 2 * cur.length) (2 * eCap - 2 * cur.length),
        eLenCell ↦ cur.length]⟩)
    (fun st => numParts - st.1)
    from (0, 0)
    with ⟨idx, u_⟩
  · have hidx_np : idx < numParts := by wr_omega
    have hidx_tr : idx < trees.length := by wr_omega
    wr_set te := trees[idx]'hidx_tr
    have hte_eq : trees.getD idx [] = te := List.getD_eq_getElem _ _ hidx_tr
    wr_set cur := applyTreesFold partBr origE trees idx ePairs0
    have hcur_len : cur.length + te.length ≤ eCap := by
      have h1 := (applyTreesFold_spec partBr origE trees ePairs0 idx).1
      have h2 : ((trees.take idx).map List.length).sum + te.length =
          ((trees.take (idx + 1)).map List.length).sum := by
        rw [List.take_succ_eq_append_getElem hidx_tr, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton]
      have h3 : ((trees.take (idx + 1)).map List.length).sum ≤
          ((trees.take numParts).map List.length).sum := by
        have hsub : trees.take (idx + 1) <+: trees.take numParts := by
          rw [show trees.take (idx + 1) = (trees.take numParts).take (idx + 1) by
            rw [List.take_take, Nat.min_eq_left (by wr_omega)]]
          exact List.take_prefix _ _
        obtain ⟨rest, hrest⟩ := hsub
        rw [← hrest, List.map_append, List.sum_append]; wr_omega
      dsimp only [cur] at h1 ⊢; wr_omega
    have hsp := encLists_split_at trees hidx_tr
    wr_set tPre := trees.length :: (trees.take idx).flatMap encList
    wr_set tSuf := (trees.drop (idx + 1)).flatMap encList
    have htPre_len : tPre.length = encListsPrefixLen trees idx := by simp [tPre, encListsPrefixLen]; wr_omega
    have ht_rejoin : Assn.list tAllPtr tPre *
        Assn.list (tAllPtr + encListsPrefixLen trees idx) (encList te) *
        Assn.list (tAllPtr + encListsPrefixLen trees idx + (encList te).length) tSuf =
        Assn.list tAllPtr (encLists trees) := by
      rw [hsp, Assn.list_append, Assn.list_append, htPre_len]
      simp only [List.length_append, htPre_len, ← Nat.add_assoc]; rfl
    have ht_len_eq : (encLists trees).length = encListsPrefixLen trees idx + (encList te).length + tSuf.length := by
      rw [hsp, List.length_append, List.length_append, htPre_len]
    have hpb_get : partBr[idx]'(by wr_omega) = partBr.getD idx 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hte_oe : ∀ e ∈ te, e < origE.length := fun e he => hoe idx hidx_tr e (hte_eq.symm ▸ he)
    have hte_W : te.length + 2 < 2 ^ w := by simp only [encList, List.length_cons] at ht_len_eq; wr_omega
    sep_step -- u := mem[partBrPtr + idx]
    sep_apply ht_rejoin.symm
    sep_step from (eCap, partBr[idx]'(by wr_omega), origE, te, cur) -- applyOneTP
    sep_apply ht_rejoin
    sep_step -- idx := idx + 1
    all_goals
      try (rw [‹p = _›, encListsPrefixLen_succ trees hidx_tr, hte_eq]; simp [encList]; wr_omega)
      try (rw [hpb_get]; simp only [applyTreesFold, hte_eq]; rfl)
      try (have hsucc_p : encListsPrefixLen trees (idx + 1) = encListsPrefixLen trees idx + (1 + te.length) := by
             rw [encListsPrefixLen_succ trees hidx_tr, hte_eq]; wr_omega
           have hdiffZ : ((encLists trees).length : ℤ) - encListsPrefixLen trees idx =
               (1 + (te.length : ℤ)) + (((encLists trees).length : ℤ) - encListsPrefixLen trees (idx + 1)) := by
             simp only [encList, List.length_cons] at ht_len_eq; wr_omega
           have hmulZ : (Kstep : ℤ) * (((encLists trees).length : ℤ) - encListsPrefixLen trees idx) =
               (Kstep : ℤ) * (1 + te.length) +
                 (Kstep : ℤ) * (((encLists trees).length : ℤ) - encListsPrefixLen trees (idx + 1)) := by
             rw [hdiffZ]; ring
           have hle_step : applyOneLocalTreeCost te.length + 30 ≤ Kstep * (1 + te.length) := by
             unfold applyOneLocalTreeCost
             have h1 : Kstep * (1 + te.length) = Kstep + te.length * Kstep := by ring
             have h2 : te.length * (pushPairCost + 45) ≤ te.length * Kstep :=
               Nat.mul_le_mul_left _ (by dsimp only [Kstep]; wr_omega)
             dsimp only [Kstep] at h1 h2 ⊢; wr_omega
           have hle_stepZ : (applyOneLocalTreeCost te.length : ℤ) + 30 ≤ (Kstep : ℤ) * (1 + te.length) := by
             exact_mod_cast hle_step
           have hp_le1 : encListsPrefixLen trees idx ≤ (encLists trees).length := by wr_omega
           have hp_le2 : encListsPrefixLen trees (idx + 1) ≤ (encLists trees).length := by
             simp only [encList, List.length_cons] at ht_len_eq; wr_omega
           have hcast1 : (((encLists trees).length - encListsPrefixLen trees idx : ℕ) : ℤ) =
               ((encLists trees).length : ℤ) - encListsPrefixLen trees idx := Nat.cast_sub hp_le1
           have hcast2 : (((encLists trees).length - encListsPrefixLen trees (idx + 1) : ℕ) : ℤ) =
               ((encLists trees).length : ℤ) - encListsPrefixLen trees (idx + 1) := Nat.cast_sub hp_le2
           rw [hpb_get]; dsimp only [cur]; simp only [applyTreesFold, hte_eq]
           sep_entail)
  · have hieq : idx = numParts := by wr_omega
    subst idx
    have hle_end : encListsPrefixLen trees numParts ≤ (encLists trees).length := by
      rw [← encListsPrefixLen_full trees]; unfold encListsPrefixLen
      have hsp : trees.flatMap encList =
          (trees.take numParts).flatMap encList ++ (trees.drop numParts).flatMap encList := by
        conv_lhs => rw [← List.take_append_drop numParts trees]
        exact List.flatMap_append
      rw [List.take_length, hsp, List.length_append]; wr_omega
    sep_step -- return p
    have : (0 : ℤ) ≤ (Kstep : ℤ) * ((encLists trees).length - encListsPrefixLen trees numParts) := by wr_nlinarith
    wr_omega
  · unfold applyLocalTreesCost; dsimp only [Kstep]
    have hpos : 1 ≤ (encLists trees).length := by simp [encLists]
    have hmul : (pushPairCost + 120 : ℤ) * (((encLists trees).length : ℤ) - 1) ≤
        (pushPairCost + 120 : ℤ) * ((encLists trees).length : ℤ) := by wr_nlinarith
    simp only [encListsPrefixLen_zero, applyTreesFold]
    push_cast; sep_entail

/-! ### `applyLocalJoinsProg` -/

wram_def applyLocalJoinsProg (findEdgeP : ℕ)
    (jnLen, jnSlicePtr, jnPairsPtr, partOfPtr, rIPtr, wIJoinPtr, origEPtr, lJoinPtr) {
  k := 0
  while k < jnLen {
    j := mem[jnSlicePtr + k]
    lu := mem[jnPairsPtr + k + k]
    lv := mem[jnPairsPtr + k + k + 1]
    p1 := mem[partOfPtr + lu]
    p2 := mem[partOfPtr + lv]
    locJ := findEdgeP(rIPtr, p1, p2)
    le := mem[wIJoinPtr + 1 + locJ]
    oe := mem[origEPtr + le]
    mem[lJoinPtr + j] := oe
    k := k + 1
  }
  return 0
}

def applyLocalJoinsSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List (ℕ × ℕ) × List ℕ × ConcreteRow × List ℕ × List ℕ × List ℕ) where
  pre := fun (n_i, jnSlice, jnPairs, partOf, R_i, wIJoin, origE, lJoin0) args =>
    ⨆ (jnSlicePtr : ℕ) (jnPairsPtr : ℕ) (partOfPtr : ℕ) (rIPtr : ℕ) (wIJoinPtr : ℕ)
      (origEPtr : ℕ) (lJoinPtr : ℕ),
    ⌜args = [jnSlice.length, jnSlicePtr, jnPairsPtr, partOfPtr, rIPtr, wIJoinPtr, origEPtr, lJoinPtr] ∧
      jnPairs.length = jnSlice.length ∧ partOf.length = n_i ∧ wIJoin.length = R_i.graph.m ∧
      (∀ e ∈ wIJoin, e < origE.length) ∧
      (∀ k < jnSlice.length,
        jnSlice.getD k 0 < lJoin0.length ∧
        (jnPairs.getD k (0, 0)).1 < n_i ∧ (jnPairs.getD k (0, 0)).2 < n_i ∧
        let p1 := partOf.getD (jnPairs.getD k (0, 0)).1 0
        let p2 := partOf.getD (jnPairs.getD k (0, 0)).2 0
        p1 < 2 ^ w ∧ p2 < 2 ^ w ∧
        ∃ locJ < R_i.graph.m,
          let eR := R_i.graph.edges.getD locJ (0, 0)
          (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1)) ∧
      jnSlicePtr + jnSlice.length < 2 ^ w ∧
      jnPairsPtr + 2 * jnPairs.length < 2 ^ w ∧
      partOfPtr + n_i < 2 ^ w ∧
      rIPtr + R_i.encode.length < 2 ^ w ∧
      wIJoinPtr + (encList wIJoin).length < 2 ^ w ∧
      origEPtr + origE.length < 2 ^ w ∧
      lJoinPtr + lJoin0.length < 2 ^ w ∧
      R_i.graph.m + 2 < 2 ^ w ∧ 2 * jnSlice.length + 2 < 2 ^ w⌝ *
    Assn.list jnSlicePtr jnSlice *
    Assn.list jnPairsPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfPtr partOf *
    Assn.list rIPtr R_i.encode *
    Assn.list wIJoinPtr (encList wIJoin) *
    Assn.list origEPtr origE *
    Assn.list lJoinPtr lJoin0
  post := fun (_n_i, jnSlice, jnPairs, partOf, R_i, wIJoin, origE, lJoin0) args res =>
    ⨆ (jnSlicePtr : ℕ) (jnPairsPtr : ℕ) (partOfPtr : ℕ) (rIPtr : ℕ) (wIJoinPtr : ℕ)
      (origEPtr : ℕ) (lJoinPtr : ℕ) (lJoin1 : List ℕ),
    ⌜args = [jnSlice.length, jnSlicePtr, jnPairsPtr, partOfPtr, rIPtr, wIJoinPtr, origEPtr, lJoinPtr] ∧
      res = 0 ∧
      lJoin1.length = lJoin0.length ∧
      (∀ j < lJoin0.length, j ∉ jnSlice → lJoin1.getD j 0 = lJoin0.getD j 0) ∧
      (∀ k < jnSlice.length,
        let j := jnSlice.getD k 0
        (∀ k' < jnSlice.length, k < k' → jnSlice.getD k' 0 ≠ j) →
        let p1 := partOf.getD (jnPairs.getD k (0, 0)).1 0
        let p2 := partOf.getD (jnPairs.getD k (0, 0)).2 0
        ∃ locJ < R_i.graph.m,
          lJoin1.getD j 0 = origE.getD (wIJoin.getD locJ 0) 0 ∧
          let eR := R_i.graph.edges.getD locJ (0, 0)
          (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1))⌝ *
    Assn.list jnSlicePtr jnSlice *
    Assn.list jnPairsPtr (jnPairs.flatMap fun e => [e.1, e.2]) *
    Assn.list partOfPtr partOf *
    Assn.list rIPtr R_i.encode *
    Assn.list wIJoinPtr (encList wIJoin) *
    Assn.list origEPtr origE *
    Assn.list lJoinPtr lJoin1

def applyLocalJoinsCost (jnLen rM : ℕ) : ℕ :=
  jnLen * (findEdgeIdxCost rM + 70) + 50

theorem applyLocalJoins_meets {w : ℕ} {prog : Program} {f findEdgeP : ℕ}
    (hp : prog.procs[f]? = some (applyLocalJoinsProg findEdgeP))
    (hfind : Meets w prog findEdgeP ((findEdgeIdxSpec w).withCost fun x _ => findEdgeIdxCost x.1.graph.m)) :
    Meets w prog f ((applyLocalJoinsSpec w).withCost fun x _ =>
      applyLocalJoinsCost x.2.1.length x.2.2.2.2.1.graph.m) := by
  sep_enter ⟨n_i, jnSlice, jnPairs, partOf, R_i, wIJoin, origE, lJoin0⟩ with
    hjpLen hpoLen hwjLen hwjLt hkProp hjsW hjpW hpoW hrW hwjW hoeW hljW hrmW h2jW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hjpFlat : (jnPairs.flatMap fun e => [e.1, e.2]).length = 2 * jnSlice.length := by
    rw [pairFlat_len_loops, hjpLen]
  sep_step -- k := 0
  wr_set perStep := findEdgeIdxCost R_i.graph.m + 70
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) =>
      let k := st.1; let j_ := st.2.1; let lu_ := st.2.2.1; let lv_ := st.2.2.2.1
      let p1_ := st.2.2.2.2.1; let p2_ := st.2.2.2.2.2.1; let locJ_ := st.2.2.2.2.2.2.1
      let le_ := st.2.2.2.2.2.2.2.1; let oe_ := st.2.2.2.2.2.2.2.2.1; let lJoin := st.2.2.2.2.2.2.2.2.2
      ⟨[jnSlice.length, jnSlicePtr, jnPairsPtr, partOfPtr, rIPtr, wIJoinPtr, origEPtr, lJoinPtr,
        k, j_, lu_, lv_, p1_, p2_, locJ_, le_, oe_],
       k ≤ jnSlice.length ∧ lJoin.length = lJoin0.length ∧
         (∀ j < lJoin0.length, j ∉ jnSlice.take k → lJoin.getD j 0 = lJoin0.getD j 0) ∧
         (∀ t < k,
           let j := jnSlice.getD t 0
           (∀ t' < k, t < t' → jnSlice.getD t' 0 ≠ j) →
           let p1 := partOf.getD (jnPairs.getD t (0, 0)).1 0
           let p2 := partOf.getD (jnPairs.getD t (0, 0)).2 0
           ∃ locJ < R_i.graph.m,
             lJoin.getD j 0 = origE.getD (wIJoin.getD locJ 0) 0 ∧
             let eR := R_i.graph.edges.getD locJ (0, 0)
             (eR.1 = p1 ∧ eR.2 = p2) ∨ (eR.1 = p2 ∧ eR.2 = p1)),
       (jnSlice.length - k) * perStep + 25,
       [Assn.list jnSlicePtr jnSlice, Assn.list jnPairsPtr (jnPairs.flatMap fun e => [e.1, e.2]),
        Assn.list partOfPtr partOf, Assn.list rIPtr R_i.encode, Assn.list wIJoinPtr (encList wIJoin),
        Assn.list origEPtr origE, Assn.list lJoinPtr lJoin]⟩)
    (fun st => jnSlice.length - st.1)
    from (0, 0, 0, 0, 0, 0, 0, 0, 0, lJoin0)
    with ⟨k, j_, lu_, lv_, p1_, p2_, locJ_, le_, oe_, lJoin⟩
  · have hk : k < jnSlice.length := by wr_omega
    obtain ⟨hj_lt, hlu_lt, hlv_lt, hp1W, hp2W, hex_k⟩ := hkProp k hk
    have hmulZ : ((jnSlice.length : ℤ) - (k : ℤ)) * (perStep : ℤ) =
        (perStep : ℤ) + ((jnSlice.length : ℤ) - ((k + 1 : ℕ) : ℤ)) * (perStep : ℤ) := by
      push_cast; ring
    have hec_get := edgeCells_getD (E := jnPairs) (by wr_omega : k < jnPairs.length)
    have hlu_get : (jnPairs.flatMap fun e => [e.1, e.2])[k + k]'(by wr_omega) = (jnPairs.getD k (0, 0)).1 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hec_get.1
    have hlv_get : (jnPairs.flatMap fun e => [e.1, e.2])[k + k + 1]'(by wr_omega) = (jnPairs.getD k (0, 0)).2 := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; exact hec_get.2
    have hj_get : jnSlice[k]'hk = jnSlice.getD k 0 := (List.getD_eq_getElem _ _ hk).symm
    sep_step -- j := mem[jnSlicePtr + k]
    sep_step -- lu := mem[jnPairsPtr + k + k]
    sep_step -- lv := mem[jnPairsPtr + k + k + 1]
    have hp1_get : partOf[(jnPairs.getD k (0, 0)).1]'(by wr_omega) = partOf.getD (jnPairs.getD k (0, 0)).1 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hp2_get : partOf[(jnPairs.getD k (0, 0)).2]'(by wr_omega) = partOf.getD (jnPairs.getD k (0, 0)).2 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    sep_step -- p1 := mem[partOfPtr + lu]
    sep_step -- p2 := mem[partOfPtr + lv]
    have hp1_eq' : partOf[(jnPairs.flatMap fun e => [e.1, e.2])[k + k]'(by wr_omega)]'(by rw [hlu_get]; wr_omega) =
        partOf.getD (jnPairs.getD k (0, 0)).1 0 := by simp only [hlu_get]; exact hp1_get
    have hp2_eq' : partOf[(jnPairs.flatMap fun e => [e.1, e.2])[k + k + 1]'(by wr_omega)]'(by rw [hlv_get]; wr_omega) =
        partOf.getD (jnPairs.getD k (0, 0)).2 0 := by simp only [hlv_get]; exact hp2_get
    sep_step from (R_i, partOf.getD (jnPairs.getD k (0, 0)).1 0, partOf.getD (jnPairs.getD k (0, 0)).2 0) -- findEdgeP
    have hlocJ_lt : locJ < R_i.graph.m := ‹locJ < R_i.graph.m›
    have hwj_enc : (encList wIJoin).length = 1 + R_i.graph.m := by simp [encList, hwjLen]; wr_omega
    have hle_get : (encList wIJoin)[locJ + 1]'(by wr_omega) = wIJoin.getD locJ 0 :=
      (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hle_lt : wIJoin.getD locJ 0 < origE.length := hwjLt _ (by rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact List.getElem_mem _)
    sep_step -- le := mem[wIJoinPtr + 1 + locJ]
    have hoe_get : origE[wIJoin.getD locJ 0]'hle_lt = origE.getD (wIJoin.getD locJ 0) 0 :=
      (List.getD_eq_getElem _ _ hle_lt).symm
    sep_step -- oe := mem[origEPtr + le]
    sep_step -- mem[lJoinPtr + j] := oe
    sep_step -- k := k + 1
    · intro j' hj' hnot
      have hne : j' ≠ jnSlice.getD k 0 := by
        intro hEq; apply hnot
        rw [List.take_succ_eq_append_getElem hk, List.mem_append, List.mem_singleton]
        exact Or.inr (hEq.trans (List.getD_eq_getElem _ _ hk))
      rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hinv_1]; wr_omega),
        List.getElem_set_ne (by rw [hj_get]; wr_omega),
        ← List.getD_eq_getElem _ _ (by wr_omega)]
      exact hinv_2 j' hj' (fun hm => hnot (by rw [List.take_succ_eq_append_getElem hk]; exact List.mem_append_left _ hm))
    · intro t ht hlast
      by_cases htk : t = k
      · subst htk
        refine ⟨locJ, hlocJ_lt, ?_, ‹_›⟩
        have h1 : (lJoin.set jnSlice[t] origE[le]).getD (jnSlice.getD t 0) 0 =
            (lJoin.set jnSlice[t] origE[le])[jnSlice[t]]'(by rw [List.length_set, hinv_1]; rw [hj_get]; wr_omega) := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hinv_1]; wr_omega)]
          congr 1; exact hj_get.symm
        rw [h1, List.getElem_set_self (by rw [List.length_set, hinv_1, hj_get]; wr_omega)]
        have hle_eq : le = wIJoin.getD locJ 0 := by rw [‹le = _›, hle_get]
        simp only [hle_eq]; exact hoe_get
      · have hne : jnSlice.getD k 0 ≠ jnSlice.getD t 0 := hlast k (by wr_omega) (by wr_omega)
        obtain ⟨lJ, hlJ_lt, hlJ_eq, hlJ_m⟩ := hinv_3 t (by wr_omega) (fun t' ht' hlt => hlast t' (by wr_omega) hlt)
        refine ⟨lJ, hlJ_lt, ?_, hlJ_m⟩
        have hjt_lt : jnSlice.getD t 0 < lJoin0.length := (hkProp t (by wr_omega)).1
        rw [List.getD_eq_getElem _ _ (by rw [List.length_set, hinv_1]; wr_omega),
          List.getElem_set_ne (by rw [hj_get]; exact hne),
          ← List.getD_eq_getElem _ _ (by wr_omega)]
        exact hlJ_eq
  · have hkeq : k = jnSlice.length := by wr_omega
    subst hkeq
    rw [List.take_length] at hinv_2
    sep_step -- return 0
  · unfold applyLocalJoinsCost; dsimp only [perStep]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_mul]; wr_omega

end MinorDecomp
