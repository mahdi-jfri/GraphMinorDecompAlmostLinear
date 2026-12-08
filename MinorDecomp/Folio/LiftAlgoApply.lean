module

public import MinorDecomp.Folio.LiftAlgoParts
public import MinorDecomp.Folio.TrimTreeAlgo
public import WordRAM.Std.Array
import WordRAM.Sep.Tactic
import WordRAM.Std.ListFacts
import WordRAM.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MinorDecomp.Wram.FastArithHook

/-!
# Witness-Scanning Loops, Local-Piece Extraction/Application, and Trimmed Witness Emission (`LiftAlgoApply`)

Provides the flat linear-time helper procedures composed by `LiftAlgo.lean` for **Lemma 14.2**
(Section 14):

1. `scanAllBranchVertsProg`: loops `u = 0 .. rN_J - 1` calling `scanOneBranchVertsProg`.
2. `scanAllBranchTreesProg`: loops `u = 0 .. rN_J - 1` calling `scanOneBranchTreesProg`.
3. `fillBrOfLocProg`: fills `brOfLoc[0 .. n_i - 1]` for one used piece `i` from `gBrOf`,
   `portsData`, and `repPrivOff[i]`.
4. `extractLocalEdgePairsProg`: extracts `(eLocU[eid], eLocV[eid])` pairs for a list of `J`-edge
   IDs (for `trData[trOff[i]..trOff[i+1]-1]`), or for a list of join indices `j` (looking up
   `eid = W_J.joinEdges[j]`).
5. `applyLocalBranchesProg` / `applyLocalTreesProg`: lifts `W_i.branches[0..numParts-1]` and
   `W_i.branchTrees[0..numParts-1]` via `origVert` / `origEdge` into global `bPairs` / `ePairs`.
6. `applyLocalJoinsProg`: lifts `i`-supplied joining edges `j ∈ jnSlice` into `liftedJoin[j]`
   using `R_i.edges` and `W_i.joinEdges`.
7. `emitTrimmedWitnessProg`: writes `encLists B_list ++ encLists T_list ++ encList liftedJoin`
   from `(bOff, bData)`, `(eOff, eData)`, `liftedJoin`, calling `trimBranchTreeProg` once per
   global branch `u < rN_J`.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-! ## Pure list/CSR helpers -/

private lemma encLists_split_lift (ls : List (List ℕ)) {u : ℕ} (hu : u < ls.length) :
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

/-! ## Section 1: `scanAllBranchVertsProg` and `scanAllBranchTreesProg` -/

/-- Iterated `scanVertsFold` over the first `k` branches of `W_J.branches`. -/
def scanAllVertsFold (uN : ℕ) (uList vOwner : List ℕ) (branches : List (List ℕ)) :
    ℕ → List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ) →
    List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)
  | 0, st => st
  | u + 1, st =>
    scanVertsFold u uN uList vOwner (branches.getD u [])
      (scanAllVertsFold uN uList vOwner branches u st)

theorem scanAllVertsFold_preserves {gn jn c uN : ℕ} {uList vOwner : List ℕ}
    {branches : List (List ℕ)} {gBrOf seenV uMark uListP : List ℕ} {bPairs : List (ℕ × ℕ)}
    (huLen : uList.length = uN) (huLt : ∀ v ∈ uList, v < gn)
    (hvLen : vOwner.length = jn)
    (hvOwn : ∀ v < jn, uN ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < c)
    (hbr : ∀ u < branches.length, ∀ v ∈ branches.getD u [], v < jn)
    (hdisj : ∀ u₁ < branches.length, ∀ u₂ < branches.length, u₁ ≠ u₂ →
      Disjoint (branches.getD u₁ []).toFinset (branches.getD u₂ []).toFinset)
    (hgLen : gBrOf.length = jn)
    (hseen : SeenBPairsValid gn seenV bPairs)
    (hused : UsedStateValid c uMark uListP) :
    ∀ k ≤ branches.length,
      let res := scanAllVertsFold uN uList vOwner branches k (gBrOf, seenV, uMark, uListP, bPairs)
      res.1.length = jn ∧
      SeenBPairsValid gn res.2.1 res.2.2.2.2 ∧
      UsedStateValid c res.2.2.1 res.2.2.2.1 ∧
      (∀ u < k, ∀ v ∈ branches.getD u [], res.1.getD v 0 = u) ∧
      (∀ v < jn, (∀ u < k, v ∉ branches.getD u []) → res.1.getD v 0 = gBrOf.getD v 0) ∧
      (∀ p ∈ bPairs, p ∈ res.2.2.2.2) ∧
      (∀ p ∈ res.2.2.2.2, p ∈ bPairs ∨ ∃ u < k, ∃ v ∈ branches.getD u [], v < uN ∧ p = (u, uList.getD v 0)) ∧
      (∀ u < k, ∀ v ∈ branches.getD u [], v < uN → uList.getD v 0 ∈ res.2.2.2.2.map Prod.snd) ∧
      (∀ i, i ∈ res.2.2.2.1 ↔ i ∈ uListP ∨ ∃ u < k, ∃ v ∈ branches.getD u [], uN ≤ v ∧ i = vOwner.getD v 0 - 1) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨hgLen, hseen, hused, fun _ h => by wr_omega, fun _ _ _ => rfl, fun _ h => h,
      fun _ h => Or.inl h, fun _ h => by wr_omega, fun _ => by simp [scanAllVertsFold]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih (by wr_omega)
    wr_set prev := scanAllVertsFold uN uList vOwner branches k (gBrOf, seenV, uMark, uListP, bPairs)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ :=
      scanVertsFold_preserves (u := k) (bv := branches.getD k []) huLen huLt hvLen hvOwn
        (hbr k (by wr_omega)) h1 h2 h3
    refine ⟨s1, s2, s3, ?_, ?_, fun p hp => s5 p (h6 p hp), ?_, ?_, ?_⟩
    · intro u hu v hv
      rw [scanAllVertsFold, s4 v (hbr u (by wr_omega) v hv)]
      by_cases huk : u = k
      · subst huk; simp only [hv, ↓reduceIte]
      · have hnot : v ∉ branches.getD k [] := fun hmk =>
          Finset.disjoint_left.mp (hdisj u (by wr_omega) k (by wr_omega) huk)
            (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hmk)
        simp only [hnot, ↓reduceIte]
        exact h4 u (by wr_omega) v hv
    · intro v hv hnot
      rw [scanAllVertsFold, s4 v hv]; simp only [hnot k (by wr_omega), ↓reduceIte]
      exact h5 v hv (fun u hu => hnot u (by wr_omega))
    · intro p hp
      rcases s6 p hp with hpre | ⟨v, hv, hvu, rfl⟩
      · rcases h7 p hpre with hp0 | ⟨u, hu, v, hv, hvu, rfl⟩
        · exact Or.inl hp0
        · exact Or.inr ⟨u, by wr_omega, v, hv, hvu, rfl⟩
      · exact Or.inr ⟨k, by wr_omega, v, hv, hvu, rfl⟩
    · intro u hu v hv hvu
      by_cases huk : u = k
      · subst huk; exact s7 v hv hvu
      · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp (h8 u (by wr_omega) v hv hvu)
        exact List.mem_map.mpr ⟨p, s5 p hp, hp2⟩
    · intro i
      rw [scanAllVertsFold, s8 i, h9 i]
      constructor
      · rintro ((h | ⟨u, hu, v, hv, hvu, rfl⟩) | ⟨v, hv, hvu, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, by wr_omega, v, hv, hvu, rfl⟩
        · exact Or.inr ⟨k, by wr_omega, v, hv, hvu, rfl⟩
      · rintro (h | ⟨u, hu, v, hv, hvu, rfl⟩)
        · exact Or.inl (Or.inl h)
        · by_cases huk : u = k
          · subst huk; exact Or.inr ⟨v, hv, hvu, rfl⟩
          · exact Or.inl (Or.inr ⟨u, by wr_omega, v, hv, hvu, rfl⟩)

wram_def scanAllBranchVertsProg (scanOneVP : ℕ)
    (bAllPtr, uN, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell) {
  rN := mem[bAllPtr]
  p := bAllPtr + 1
  u := 0
  while u < rN {
    p := scanOneVP(u, p, uN, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr, usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell)
    u := u + 1
  }
  return p
}

def scanAllBranchVertsSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) ×
          List ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (gn, jn, c, uList, vOwner, branches, gBrOf, seenV, uMark, uListP, bPairs) args =>
    ⨆ (bAllPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (gBrOfPtr : ℕ) (seenVPtr : ℕ)
      (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    ⌜args = [bAllPtr, uList.length, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr,
        usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell] ∧
      (∀ v ∈ uList, v < gn) ∧ vOwner.length = jn ∧
      (∀ v < jn, uList.length ≤ v → 0 < vOwner.getD v 0 ∧ vOwner.getD v 0 - 1 < c) ∧
      (∀ u < branches.length, ∀ v ∈ branches.getD u [], v < jn) ∧
      (∀ u₁ < branches.length, ∀ u₂ < branches.length, u₁ ≠ u₂ →
        Disjoint (branches.getD u₁ []).toFinset (branches.getD u₂ []).toFinset) ∧
      gBrOf.length = jn ∧ SeenBPairsValid gn seenV bPairs ∧ UsedStateValid c uMark uListP ∧
      bAllPtr + (encLists branches).length < 2 ^ w ∧
      uPtr + uList.length < 2 ^ w ∧ vOwnerPtr + jn < 2 ^ w ∧ gBrOfPtr + jn < 2 ^ w ∧
      seenVPtr + gn < 2 ^ w ∧ usedMarkPtr + c < 2 ^ w ∧ usedListPtr + c < 2 ^ w ∧
      cntCell + 1 < 2 ^ w ∧ bPairsPtr + 2 * gn < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
      2 * gn + 2 < 2 ^ w ∧ c + 2 < 2 ^ w ∧ (encLists branches).length + 2 < 2 ^ w⌝ *
    Assn.list bAllPtr (encLists branches) *
    Assn.list uPtr uList *
    Assn.list vOwnerPtr vOwner *
    Assn.list gBrOfPtr gBrOf *
    Assn.list seenVPtr seenV *
    Assn.list usedMarkPtr uMark *
    Assn.list usedListPtr uListP *
    Assn.block (usedListPtr + uListP.length) (c - uListP.length) *
    (cntCell ↦ uListP.length) *
    Assn.list bPairsPtr (edgeCells bPairs) *
    Assn.block (bPairsPtr + 2 * bPairs.length) (2 * gn - 2 * bPairs.length) *
    (bLenCell ↦ bPairs.length)
  post := fun (gn, _jn, c, uList, vOwner, branches, gBrOf, seenV, uMark, uListP, bPairs) args endP =>
    ⨆ (bAllPtr : ℕ) (uPtr : ℕ) (vOwnerPtr : ℕ) (gBrOfPtr : ℕ) (seenVPtr : ℕ)
      (usedMarkPtr : ℕ) (usedListPtr : ℕ) (cntCell : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    let res := scanAllVertsFold uList.length uList vOwner branches branches.length
      (gBrOf, seenV, uMark, uListP, bPairs)
    ⌜args = [bAllPtr, uList.length, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr,
        usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell] ∧
      endP = bAllPtr + (encLists branches).length⌝ *
    Assn.list bAllPtr (encLists branches) *
    Assn.list uPtr uList *
    Assn.list vOwnerPtr vOwner *
    Assn.list gBrOfPtr res.1 *
    Assn.list seenVPtr res.2.1 *
    Assn.list usedMarkPtr res.2.2.1 *
    Assn.list usedListPtr res.2.2.2.1 *
    Assn.block (usedListPtr + res.2.2.2.1.length) (c - res.2.2.2.1.length) *
    (cntCell ↦ res.2.2.2.1.length) *
    Assn.list bPairsPtr (edgeCells res.2.2.2.2) *
    Assn.block (bPairsPtr + 2 * res.2.2.2.2.length) (2 * gn - 2 * res.2.2.2.2.length) *
    (bLenCell ↦ res.2.2.2.2.length)

def scanAllBranchVertsCost (branches : List (List ℕ)) : ℕ :=
  (max pushVertPairCost markUsedCost + 130) * (encLists branches).length + 80

set_option maxHeartbeats 800000 in
theorem scanAllBranchVerts_meets {w : ℕ} {prog : Program} {f scanOneVP : ℕ}
    (hp : prog.procs[f]? = some (scanAllBranchVertsProg scanOneVP))
    (hone : Meets w prog scanOneVP ((scanOneBranchVertsSpec w).withCost fun x _ =>
      scanOneBranchVertsCost x.2.2.2.2.2.2.1.length)) :
    Meets w prog f ((scanAllBranchVertsSpec w).withCost fun x _ =>
      scanAllBranchVertsCost x.2.2.2.2.2.1) := by
  sep_enter ⟨gn, jn, c, uList, vOwner, branches, gBrOf0, seenV0, uMark0, uListP0, bPairs0⟩ with
    huLt hvLen hvOwn hbr hdisj hgLen0 hseen0 hused0 hbW huW hvoW hgW hsW humW hulW hcW hbpW hblW h2gW hc2W hbeW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrN_le_enc : branches.length + 1 ≤ (encLists branches).length := by
    unfold encLists; rw [List.length_cons]
    have : branches.length ≤ (branches.flatMap encList).length := by
      induction branches with | nil => simp | cons l t ih => simp [encList]; wr_omega
    wr_omega
  sep_step -- rN := mem[bAllPtr]
  have hrN_eq : rN = branches.length := ‹rN = _›
  subst hrN_eq
  sep_step -- p := bAllPtr + 1
  sep_step -- u := 0
  wr_set Kstep := max pushVertPairCost markUsedCost + 130
  sep_while
    (fun (u : ℕ) =>
      let pLen := encListsPrefixLen branches u
      let cur := scanAllVertsFold uList.length uList vOwner branches u (gBrOf0, seenV0, uMark0, uListP0, bPairs0)
      ⟨[bAllPtr, uList.length, uPtr, vOwnerPtr, gBrOfPtr, seenVPtr,
        usedMarkPtr, usedListPtr, cntCell, bPairsPtr, bLenCell,
        branches.length, bAllPtr + pLen, u],
       u ≤ branches.length,
       Kstep * ((encLists branches).length - pLen) + 30,
       [Assn.list bAllPtr (encLists branches), Assn.list uPtr uList, Assn.list vOwnerPtr vOwner,
        Assn.list gBrOfPtr cur.1, Assn.list seenVPtr cur.2.1,
        Assn.list usedMarkPtr cur.2.2.1, Assn.list usedListPtr cur.2.2.2.1,
        Assn.block (usedListPtr + cur.2.2.2.1.length) (c - cur.2.2.2.1.length),
        cntCell ↦ cur.2.2.2.1.length,
        Assn.list bPairsPtr (edgeCells cur.2.2.2.2),
        Assn.block (bPairsPtr + 2 * cur.2.2.2.2.length) (2 * gn - 2 * cur.2.2.2.2.length),
        bLenCell ↦ cur.2.2.2.2.length]⟩)
    (fun u => branches.length - u)
    from 0
    with u
  · have hu_lt : u < branches.length := by wr_omega
    wr_set bv := branches[u]'hu_lt
    have hbv_eq : branches.getD u [] = bv := List.getD_eq_getElem _ _ hu_lt
    wr_set cur := scanAllVertsFold uList.length uList vOwner branches u (gBrOf0, seenV0, uMark0, uListP0, bPairs0)
    have hcur_pr := scanAllVertsFold_preserves rfl huLt hvLen hvOwn hbr hdisj hgLen0 hseen0 hused0 u (by wr_omega)
    have hsp := encLists_split_lift branches hu_lt
    wr_set bPre := branches.length :: (branches.take u).flatMap encList
    wr_set bSuf := (branches.drop (u + 1)).flatMap encList
    have hbPre_len : bPre.length = encListsPrefixLen branches u := by simp [bPre, encListsPrefixLen]; wr_omega
    have hb_rejoin : Assn.list bAllPtr bPre *
        Assn.list (bAllPtr + encListsPrefixLen branches u) (encList bv) *
        Assn.list (bAllPtr + encListsPrefixLen branches u + (encList bv).length) bSuf =
        Assn.list bAllPtr (encLists branches) := by
      rw [hsp, Assn.list_append, Assn.list_append, hbPre_len]
      simp only [List.length_append, hbPre_len, ← Nat.add_assoc]; rfl
    have hb_len_eq : (encLists branches).length = encListsPrefixLen branches u + (encList bv).length + bSuf.length := by
      rw [hsp, List.length_append, List.length_append, hbPre_len]
    have hbv_lt : ∀ v ∈ bv, v < jn := fun v hv => hbr u hu_lt v (hbv_eq.symm ▸ hv)
    have hcur_gLen : cur.1.length = jn := hcur_pr.1
    have hcur_seen : SeenBPairsValid gn cur.2.1 cur.2.2.2.2 := hcur_pr.2.1
    have hcur_used : UsedStateValid c cur.2.2.1 cur.2.2.2.1 := hcur_pr.2.2.1
    have hbv_W : bv.length + 2 < 2 ^ w := by simp only [encList, List.length_cons] at hb_len_eq; wr_omega
    have hbv_le_enc : encListsPrefixLen branches u + bv.length ≤ (encLists branches).length := by
      simp only [encList, List.length_cons] at hb_len_eq; wr_omega
    sep_apply hb_rejoin.symm
    sep_step from (gn, jn, c, u, uList, vOwner, bv, cur.1, cur.2.1, cur.2.2.1, cur.2.2.2.1, cur.2.2.2.2)
    have hp_eq : p = bAllPtr + encListsPrefixLen branches u + (encList bv).length := ‹p = _›
    have hcur_eta : (cur.1, cur.2.1, cur.2.2.1, cur.2.2.2.1, cur.2.2.2.2) = cur := rfl
    sep_apply hb_rejoin
    sep_step -- u := u + 1
    all_goals
      try (rw [hp_eq, encListsPrefixLen_succ branches hu_lt, hbv_eq]; simp [encList]; wr_omega)
      try (rw [hcur_eta]; simp only [scanAllVertsFold, hbv_eq]; rfl)
      try (have hsucc_p : encListsPrefixLen branches (u + 1) = encListsPrefixLen branches u + (1 + bv.length) := by
             rw [encListsPrefixLen_succ branches hu_lt, hbv_eq]; wr_omega
           have hdiff : (encLists branches).length - encListsPrefixLen branches u =
               (1 + bv.length) + ((encLists branches).length - encListsPrefixLen branches (u + 1)) := by
             rw [hsucc_p]; simp only [encList, List.length_cons] at hb_len_eq; wr_omega
           have hmul : Kstep * ((encLists branches).length - encListsPrefixLen branches u) =
               Kstep * (1 + bv.length) + Kstep * ((encLists branches).length - encListsPrefixLen branches (u + 1)) := by
             rw [hdiff, Nat.mul_add]
           have hle_step : scanOneBranchVertsCost bv.length + 30 ≤ Kstep * (1 + bv.length) := by
             dsimp only [Kstep]; unfold scanOneBranchVertsCost pushVertPairCost markUsedCost pushPairCost
             norm_num; wr_omega
           have hcast1 : (((encLists branches).length - encListsPrefixLen branches u : ℕ) : ℤ) =
               ((encLists branches).length : ℤ) - encListsPrefixLen branches u := Nat.cast_sub (by wr_omega)
           have hcast2 : (((encLists branches).length - encListsPrefixLen branches (u + 1) : ℕ) : ℤ) =
               ((encLists branches).length : ℤ) - encListsPrefixLen branches (u + 1) := by
             apply Nat.cast_sub; rw [hsucc_p]; simp only [encList, List.length_cons] at hb_len_eq; wr_omega
           have h1 : (Kstep : ℤ) * (((encLists branches).length : ℤ) - encListsPrefixLen branches u) =
               (Kstep : ℤ) * (1 + bv.length) +
                 (Kstep : ℤ) * (((encLists branches).length : ℤ) - encListsPrefixLen branches (u + 1)) := by
             rw [← hcast1, ← hcast2]; exact_mod_cast hmul
           have h2 : (scanOneBranchVertsCost bv.length : ℤ) + 30 ≤ (Kstep : ℤ) * (1 + bv.length) := by
             exact_mod_cast hle_step
           rw [hcur_eta]; dsimp only [cur]; simp only [scanAllVertsFold, hbv_eq]
           sep_entail)
  · have hueq : u = branches.length := by wr_omega
    subst u
    sep_step -- return p
    all_goals
      try rw [encListsPrefixLen_full branches]
      try wr_omega
  · dsimp only [Kstep]; unfold scanAllBranchVertsCost pushVertPairCost markUsedCost pushPairCost
    simp only [encListsPrefixLen_zero, scanAllVertsFold]
    have hpos : 1 ≤ (encLists branches).length := by simp [encLists]
    push_cast; sep_entail

/-- Iterated `scanTreesFold` over the first `k` branch trees of `W_J.branchTrees`. -/
def scanAllTreesFold (eSup eOrig : List ℕ) (trees : List (List ℕ)) :
    ℕ → List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) →
    List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0, st => st
  | u + 1, st =>
    scanTreesFold u eSup eOrig (trees.getD u [])
      (scanAllTreesFold eSup eOrig trees u st)

theorem scanAllTreesFold_preserves {c jm : ℕ} {eSup eOrig : List ℕ} {trees : List (List ℕ)}
    {uMark uListP : List ℕ} {ePairs trPairs : List (ℕ × ℕ)}
    (hsLen : eSup.length = jm) (hsLt : ∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < c)
    (htr : ∀ u < trees.length, ∀ eid ∈ trees.getD u [], eid < jm)
    (hused : UsedStateValid c uMark uListP) :
    ∀ k ≤ trees.length,
      let res := scanAllTreesFold eSup eOrig trees k (uMark, uListP, ePairs, trPairs)
      UsedStateValid c res.1 res.2.1 ∧
      res.2.2.1 = ePairs ++ ((List.range k).flatMap fun u =>
        ((trees.getD u []).filter fun eid => eSup.getD eid 0 == 0).map fun eid => (u, eOrig.getD eid 0)) ∧
      res.2.2.2 = trPairs ++ ((List.range k).flatMap fun u =>
        ((trees.getD u []).filter fun eid => eSup.getD eid 0 != 0).map fun eid => (eSup.getD eid 0 - 1, eid)) ∧
      (∀ i, i ∈ res.2.1 ↔ i ∈ uListP ∨ ∃ u < k, ∃ eid ∈ trees.getD u [], eSup.getD eid 0 ≠ 0 ∧ i = eSup.getD eid 0 - 1) := by
  intro k; induction k with
  | zero =>
    intro _
    exact ⟨hused, by simp [scanAllTreesFold], by simp [scanAllTreesFold], fun _ => by simp [scanAllTreesFold]⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3, h4⟩ := ih (by wr_omega)
    wr_set prev := scanAllTreesFold eSup eOrig trees k (uMark, uListP, ePairs, trPairs)
    obtain ⟨s1, s2, s3, s4⟩ :=
      scanTreesFold_preserves (u := k) (eOrig := eOrig) (te := trees.getD k [])
        (ePairs := prev.2.2.1) (trPairs := prev.2.2.2) hsLen hsLt (htr k (by wr_omega)) h1
    refine ⟨s1, ?_, ?_, ?_⟩
    · rw [scanAllTreesFold, s2, h2, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · rw [scanAllTreesFold, s3, h3, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    · intro i
      rw [scanAllTreesFold, s4 i, h4 i]
      constructor
      · rintro ((h | ⟨u, hu, eid, heid, hs0, rfl⟩) | ⟨eid, heid, hs0, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨u, by wr_omega, eid, heid, hs0, rfl⟩
        · exact Or.inr ⟨k, by wr_omega, eid, heid, hs0, rfl⟩
      · rintro (h | ⟨u, hu, eid, heid, hs0, rfl⟩)
        · exact Or.inl (Or.inl h)
        · by_cases huk : u = k
          · subst huk; exact Or.inr ⟨eid, heid, hs0, rfl⟩
          · exact Or.inl (Or.inr ⟨u, by wr_omega, eid, heid, hs0, rfl⟩)

wram_def scanAllBranchTreesProg (scanOneTP : ℕ)
    (tAllPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell, ePairsPtr, eLenCell, trPairsPtr, trLenCell) {
  rN := mem[tAllPtr]
  p := tAllPtr + 1
  u := 0
  while u < rN {
    p := scanOneTP(u, p, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell, ePairsPtr, eLenCell, trPairsPtr, trLenCell)
    u := u + 1
  }
  return p
}

def scanAllBranchTreesSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List (List ℕ) ×
          List ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) where
  pre := fun (c, jm, eCap, trCap, eSup, eOrig, trees, uMark, uListP, ePairs, trPairs) args =>
    ⨆ (tAllPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ)
      (cntCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ) (trPairsPtr : ℕ) (trLenCell : ℕ),
    ⌜args = [tAllPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        ePairsPtr, eLenCell, trPairsPtr, trLenCell] ∧
      eSup.length = jm ∧ eOrig.length = jm ∧
      (∀ eid < jm, eSup.getD eid 0 ≠ 0 → eSup.getD eid 0 - 1 < c) ∧
      (∀ u < trees.length, ∀ eid ∈ trees.getD u [], eid < jm) ∧
      UsedStateValid c uMark uListP ∧
      ePairs.length + (encLists trees).length ≤ eCap ∧
      trPairs.length + (encLists trees).length ≤ trCap ∧
      tAllPtr + (encLists trees).length < 2 ^ w ∧
      eSupPtr + jm < 2 ^ w ∧ eOrigPtr + jm < 2 ^ w ∧
      usedMarkPtr + c < 2 ^ w ∧ usedListPtr + c < 2 ^ w ∧ cntCell + 1 < 2 ^ w ∧
      ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧
      trPairsPtr + 2 * trCap < 2 ^ w ∧ trLenCell + 1 < 2 ^ w ∧
      2 * eCap + 2 < 2 ^ w ∧ 2 * trCap + 2 < 2 ^ w ∧
      c + 2 < 2 ^ w ∧ jm < 2 ^ w ∧ (encLists trees).length + 2 < 2 ^ w⌝ *
    Assn.list tAllPtr (encLists trees) *
    Assn.list eSupPtr eSup *
    Assn.list eOrigPtr eOrig *
    Assn.list usedMarkPtr uMark *
    Assn.list usedListPtr uListP *
    Assn.block (usedListPtr + uListP.length) (c - uListP.length) *
    (cntCell ↦ uListP.length) *
    Assn.list ePairsPtr (edgeCells ePairs) *
    Assn.block (ePairsPtr + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) *
    (eLenCell ↦ ePairs.length) *
    Assn.list trPairsPtr (edgeCells trPairs) *
    Assn.block (trPairsPtr + 2 * trPairs.length) (2 * trCap - 2 * trPairs.length) *
    (trLenCell ↦ trPairs.length)
  post := fun (c, _jm, eCap, trCap, eSup, eOrig, trees, uMark, uListP, ePairs, trPairs) args endP =>
    ⨆ (tAllPtr : ℕ) (eSupPtr : ℕ) (eOrigPtr : ℕ) (usedMarkPtr : ℕ) (usedListPtr : ℕ)
      (cntCell : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ) (trPairsPtr : ℕ) (trLenCell : ℕ),
    let res := scanAllTreesFold eSup eOrig trees trees.length (uMark, uListP, ePairs, trPairs)
    ⌜args = [tAllPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        ePairsPtr, eLenCell, trPairsPtr, trLenCell] ∧
      endP = tAllPtr + (encLists trees).length⌝ *
    Assn.list tAllPtr (encLists trees) *
    Assn.list eSupPtr eSup *
    Assn.list eOrigPtr eOrig *
    Assn.list usedMarkPtr res.1 *
    Assn.list usedListPtr res.2.1 *
    Assn.block (usedListPtr + res.2.1.length) (c - res.2.1.length) *
    (cntCell ↦ res.2.1.length) *
    Assn.list ePairsPtr (edgeCells res.2.2.1) *
    Assn.block (ePairsPtr + 2 * res.2.2.1.length) (2 * eCap - 2 * res.2.2.1.length) *
    (eLenCell ↦ res.2.2.1.length) *
    Assn.list trPairsPtr (edgeCells res.2.2.2) *
    Assn.block (trPairsPtr + 2 * res.2.2.2.length) (2 * trCap - 2 * res.2.2.2.length) *
    (trLenCell ↦ res.2.2.2.length)

def scanAllBranchTreesCost (trees : List (List ℕ)) : ℕ :=
  (markUsedCost + pushPairCost + 140) * (encLists trees).length + 80

set_option maxHeartbeats 800000 in
theorem scanAllBranchTrees_meets {w : ℕ} {prog : Program} {f scanOneTP : ℕ}
    (hp : prog.procs[f]? = some (scanAllBranchTreesProg scanOneTP))
    (hone : Meets w prog scanOneTP ((scanOneBranchTreesSpec w).withCost fun x _ =>
      scanOneBranchTreesCost x.2.2.2.2.2.2.2.1.length)) :
    Meets w prog f ((scanAllBranchTreesSpec w).withCost fun x _ =>
      scanAllBranchTreesCost x.2.2.2.2.2.2.1) := by
  sep_enter ⟨c, jm, eCap, trCap, eSup, eOrig, trees, uMark0, uListP0, ePairs0, trPairs0⟩ with
    hsLen hoLen hsLt htr hused0 heCap htrCap htW hsW hoW humW hulW hcW hepW helW htpW htlW h2eW h2tW hc2W hjmW hteW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have hrN_le_enc : trees.length + 1 ≤ (encLists trees).length := by
    unfold encLists; rw [List.length_cons]
    have : trees.length ≤ (trees.flatMap encList).length := by
      induction trees with | nil => simp | cons l t ih => simp [encList]; wr_omega
    wr_omega
  sep_step -- rN := mem[tAllPtr]
  have hrN_eq : rN = trees.length := ‹rN = _›
  subst hrN_eq
  sep_step -- p := tAllPtr + 1
  sep_step -- u := 0
  wr_set Kstep := markUsedCost + pushPairCost + 140
  sep_while
    (fun (u : ℕ) =>
      let pLen := encListsPrefixLen trees u
      let cur := scanAllTreesFold eSup eOrig trees u (uMark0, uListP0, ePairs0, trPairs0)
      ⟨[tAllPtr, eSupPtr, eOrigPtr, usedMarkPtr, usedListPtr, cntCell,
        ePairsPtr, eLenCell, trPairsPtr, trLenCell,
        trees.length, tAllPtr + pLen, u],
       u ≤ trees.length,
       Kstep * ((encLists trees).length - pLen) + 30,
       [Assn.list tAllPtr (encLists trees), Assn.list eSupPtr eSup, Assn.list eOrigPtr eOrig,
        Assn.list usedMarkPtr cur.1, Assn.list usedListPtr cur.2.1,
        Assn.block (usedListPtr + cur.2.1.length) (c - cur.2.1.length),
        cntCell ↦ cur.2.1.length,
        Assn.list ePairsPtr (edgeCells cur.2.2.1),
        Assn.block (ePairsPtr + 2 * cur.2.2.1.length) (2 * eCap - 2 * cur.2.2.1.length),
        eLenCell ↦ cur.2.2.1.length,
        Assn.list trPairsPtr (edgeCells cur.2.2.2),
        Assn.block (trPairsPtr + 2 * cur.2.2.2.length) (2 * trCap - 2 * cur.2.2.2.length),
        trLenCell ↦ cur.2.2.2.length]⟩)
    (fun u => trees.length - u)
    from 0
    with u
  · have hu_lt : u < trees.length := by wr_omega
    wr_set te := trees[u]'hu_lt
    have hte_eq : trees.getD u [] = te := List.getD_eq_getElem _ _ hu_lt
    wr_set cur := scanAllTreesFold eSup eOrig trees u (uMark0, uListP0, ePairs0, trPairs0)
    have hcur_pr := scanAllTreesFold_preserves (eOrig := eOrig) (ePairs := ePairs0) (trPairs := trPairs0)
      hsLen hsLt htr hused0 u (by wr_omega)
    have hcur_used : UsedStateValid c cur.1 cur.2.1 := hcur_pr.1
    have hflat_le : ∀ (f : ℕ → List (ℕ × ℕ)),
        (∀ k < u, (f k).length ≤ (trees.getD k []).length) →
        ((List.range u).flatMap f).length ≤ encListsPrefixLen trees u := by
      intro f hf
      have : ∀ m ≤ u, ((List.range m).flatMap f).length ≤ encListsPrefixLen trees m := by
        intro m; induction m with
        | zero => intro _; simp [encListsPrefixLen]
        | succ m ih =>
          intro hm
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            encListsPrefixLen_succ trees (by wr_omega)]
          have := ih (by wr_omega); have := hf m (by wr_omega); wr_omega
      exact this u le_rfl
    have heLen_le : cur.2.2.1.length ≤ ePairs0.length + encListsPrefixLen trees u := by
      rw [hcur_pr.2.1, List.length_append]
      have := hflat_le (fun k => ((trees.getD k []).filter fun eid => eSup.getD eid 0 == 0).map fun eid => (k, eOrig.getD eid 0))
        (fun k _ => by rw [List.length_map]; exact List.length_filter_le _ _)
      wr_omega
    have htrLen_le : cur.2.2.2.length ≤ trPairs0.length + encListsPrefixLen trees u := by
      rw [hcur_pr.2.2.1, List.length_append]
      have := hflat_le (fun k => ((trees.getD k []).filter fun eid => eSup.getD eid 0 != 0).map fun eid => (eSup.getD eid 0 - 1, eid))
        (fun k _ => by rw [List.length_map]; exact List.length_filter_le _ _)
      wr_omega
    have hsp := encLists_split_lift trees hu_lt
    wr_set tPre := trees.length :: (trees.take u).flatMap encList
    wr_set tSuf := (trees.drop (u + 1)).flatMap encList
    have htPre_len : tPre.length = encListsPrefixLen trees u := by simp [tPre, encListsPrefixLen]; wr_omega
    have ht_rejoin : Assn.list tAllPtr tPre *
        Assn.list (tAllPtr + encListsPrefixLen trees u) (encList te) *
        Assn.list (tAllPtr + encListsPrefixLen trees u + (encList te).length) tSuf =
        Assn.list tAllPtr (encLists trees) := by
      rw [hsp, Assn.list_append, Assn.list_append, htPre_len]
      simp only [List.length_append, htPre_len, ← Nat.add_assoc]; rfl
    have ht_len_eq : (encLists trees).length = encListsPrefixLen trees u + (encList te).length + tSuf.length := by
      rw [hsp, List.length_append, List.length_append, htPre_len]
    have hte_le_enc : encListsPrefixLen trees u + te.length ≤ (encLists trees).length := by
      simp only [encList, List.length_cons] at ht_len_eq; wr_omega
    have hte_lt : ∀ eid ∈ te, eid < jm := fun eid heid => htr u hu_lt eid (hte_eq.symm ▸ heid)
    have hte_W : te.length + 2 < 2 ^ w := by simp only [encList, List.length_cons] at ht_len_eq; wr_omega
    sep_apply ht_rejoin.symm
    sep_step from (c, jm, eCap, trCap, u, eSup, eOrig, te, cur.1, cur.2.1, cur.2.2.1, cur.2.2.2)
    have hp_eq : p = tAllPtr + encListsPrefixLen trees u + (encList te).length := ‹p = _›
    have hcur_eta : (cur.1, cur.2.1, cur.2.2.1, cur.2.2.2) = cur := rfl
    sep_apply ht_rejoin
    sep_step -- u := u + 1
    all_goals
      try (rw [hp_eq, encListsPrefixLen_succ trees hu_lt, hte_eq]; simp [encList]; wr_omega)
      try (rw [hcur_eta]; simp only [scanAllTreesFold, hte_eq]; rfl)
      try (have hsucc_p : encListsPrefixLen trees (u + 1) = encListsPrefixLen trees u + (1 + te.length) := by
             rw [encListsPrefixLen_succ trees hu_lt, hte_eq]; wr_omega
           have hdiff : (encLists trees).length - encListsPrefixLen trees u =
               (1 + te.length) + ((encLists trees).length - encListsPrefixLen trees (u + 1)) := by
             rw [hsucc_p]; simp only [encList, List.length_cons] at ht_len_eq; wr_omega
           have hmul : Kstep * ((encLists trees).length - encListsPrefixLen trees u) =
               Kstep * (1 + te.length) + Kstep * ((encLists trees).length - encListsPrefixLen trees (u + 1)) := by
             rw [hdiff, Nat.mul_add]
           have hle_step : scanOneBranchTreesCost te.length + 30 ≤ Kstep * (1 + te.length) := by
             dsimp only [Kstep]; unfold scanOneBranchTreesCost markUsedCost pushPairCost
             have : (60 + 50 + 140) * (1 + te.length) = (60 + 50 + 140) + te.length * (60 + 50 + 140) := by ring
             wr_omega
           have hcast1 : (((encLists trees).length - encListsPrefixLen trees u : ℕ) : ℤ) =
               ((encLists trees).length : ℤ) - encListsPrefixLen trees u := Nat.cast_sub (by wr_omega)
           have hcast2 : (((encLists trees).length - encListsPrefixLen trees (u + 1) : ℕ) : ℤ) =
               ((encLists trees).length : ℤ) - encListsPrefixLen trees (u + 1) := by
             apply Nat.cast_sub; rw [hsucc_p]; simp only [encList, List.length_cons] at ht_len_eq; wr_omega
           have h1 : (Kstep : ℤ) * (((encLists trees).length : ℤ) - encListsPrefixLen trees u) =
               (Kstep : ℤ) * (1 + te.length) +
                 (Kstep : ℤ) * (((encLists trees).length : ℤ) - encListsPrefixLen trees (u + 1)) := by
             rw [← hcast1, ← hcast2]; exact_mod_cast hmul
           have h2 : (scanOneBranchTreesCost te.length : ℤ) + 30 ≤ (Kstep : ℤ) * (1 + te.length) := by
             exact_mod_cast hle_step
           rw [hcur_eta]; simp only [scanAllTreesFold, hte_eq]
           sep_entail)
  · have hueq : u = trees.length := by wr_omega
    subst u
    sep_step -- return p
    all_goals
      try rw [encListsPrefixLen_full trees]
      try wr_omega
  · dsimp only [Kstep]; unfold scanAllBranchTreesCost markUsedCost pushPairCost
    simp only [encListsPrefixLen_zero, scanAllTreesFold]
    have hpos : 1 ≤ (encLists trees).length := by simp [encLists]
    push_cast; sep_entail

/-! ## Section 2: `fillBrOfLocProg` and `extractLocalEdgePairsProg` -/

/-- Pure `brOfLoc` array for piece `i`: `gBrOf[ports[w]]` for `w < a_i`, `gBrOf[privOff + (w - a_i)]`
for `a_i ≤ w < n_i`. -/
def localBrOfList (ports gBrOf : List ℕ) (privOff n_i : ℕ) : List ℕ :=
  (List.range n_i).map fun w =>
    if w < ports.length then gBrOf.getD (ports.getD w 0) 0
    else gBrOf.getD (privOff + (w - ports.length)) 0

wram_def fillBrOfLocProg (a_i, n_i, portsPtr, privOff, gBrOfPtr, outPtr) {
  w := 0
  while w < n_i {
    if w < a_i {
      jv := mem[portsPtr + w]
    } else {
      jv := privOff + (w - a_i)
    }
    b := mem[gBrOfPtr + jv]
    mem[outPtr + w] := b
    w := w + 1
  }
  return 0
}

def fillBrOfLocSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (n_i, privOff, ports, gBrOf) args =>
    ⨆ (portsPtr : ℕ) (gBrOfPtr : ℕ) (outPtr : ℕ),
    ⌜args = [ports.length, n_i, portsPtr, privOff, gBrOfPtr, outPtr] ∧
      ports.length ≤ n_i ∧
      (∀ p ∈ ports, p < gBrOf.length) ∧
      privOff + (n_i - ports.length) ≤ gBrOf.length ∧
      portsPtr + ports.length < 2 ^ w ∧
      gBrOfPtr + gBrOf.length < 2 ^ w ∧
      outPtr + n_i < 2 ^ w ∧ n_i + 2 < 2 ^ w ∧ gBrOf.length + 2 < 2 ^ w⌝ *
    Assn.list portsPtr ports *
    Assn.list gBrOfPtr gBrOf *
    Assn.block outPtr n_i
  post := fun (n_i, privOff, ports, gBrOf) args res =>
    ⨆ (portsPtr : ℕ) (gBrOfPtr : ℕ) (outPtr : ℕ),
    ⌜args = [ports.length, n_i, portsPtr, privOff, gBrOfPtr, outPtr] ∧ res = 0⌝ *
    Assn.list portsPtr ports *
    Assn.list gBrOfPtr gBrOf *
    Assn.list outPtr (localBrOfList ports gBrOf privOff n_i)

def fillBrOfLocCost (n_i : ℕ) : ℕ := 45 * n_i + 40

theorem fillBrOfLoc_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some fillBrOfLocProg) :
    Meets w prog f ((fillBrOfLocSpec w).withCost fun x _ => fillBrOfLocCost x.1) := by
  sep_enter ⟨n_i, privOff, ports, gBrOf⟩ with ha_le hp_lt hpriv_le hpW hgW hoW hnW hgbW
  have hw1 : 1 < 2 ^ w := by wr_omega
  refine se_unpack_block
    (pre := [Assn.list portsPtr ports, Assn.list gBrOfPtr gBrOf]) (post := []) fun out0 hout0 => ?_
  sep_step -- w := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × List ℕ) =>
      let wi := st.1; let jv_ := st.2.1; let b_ := st.2.2.1; let outL := st.2.2.2
      ⟨[ports.length, n_i, portsPtr, privOff, gBrOfPtr, outPtr, wi, jv_, b_],
       wi ≤ n_i ∧ outL.length = n_i ∧
         ∀ k < wi, outL.getD k 0 = (localBrOfList ports gBrOf privOff n_i).getD k 0,
       40 * (n_i - wi) + 20,
       [Assn.list portsPtr ports, Assn.list gBrOfPtr gBrOf, Assn.list outPtr outL]⟩)
    (fun st => n_i - st.1)
    from (0, 0, 0, out0)
    with ⟨wi, jv_, b_, outL⟩
  · have hwi : wi < n_i := by wr_omega
    sep_step -- if w < a_i
    · have hwa : wi < ports.length := ‹_›
      have hpw_lt : ports[wi]'hwa < gBrOf.length := hp_lt _ (List.getElem_mem hwa)
      sep_step -- jv := mem[portsPtr + w]
      sep_step -- b := mem[gBrOfPtr + jv]
      sep_step -- mem[outPtr + w] := b
      sep_step -- w := w + 1
      · intro k hk
        by_cases hkw : k = wi
        · subst hkw
          rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self (by rw [List.length_set, hinv_1]; exact hwi)]
          rw [List.getD_eq_getElem _ _ (by simp [localBrOfList]; wr_omega)]
          simp only [localBrOfList, List.getElem_map, List.getElem_range, hwa, ↓reduceIte,
            List.getD_eq_getElem ports 0 hwa, List.getD_eq_getElem gBrOf 0 hpw_lt]
          rw [‹b = _›]
        · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
          exact hinv_2 k (by wr_omega)
    · have hwa : ports.length ≤ wi := by wr_omega
      have hpriv_lt : privOff + (wi - ports.length) < gBrOf.length := by wr_omega
      sep_step -- jv := privOff + (w - a_i)
      sep_step -- b := mem[gBrOfPtr + jv]
      sep_step -- mem[outPtr + w] := b
      sep_step -- w := w + 1
      · intro k hk
        by_cases hkw : k = wi
        · subst hkw
          rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_self (by rw [List.length_set, hinv_1]; exact hwi)]
          rw [List.getD_eq_getElem _ _ (by simp [localBrOfList]; wr_omega)]
          simp only [localBrOfList, List.getElem_map, List.getElem_range, show ¬ k < ports.length by wr_omega, ↓reduceIte,
            List.getD_eq_getElem gBrOf 0 hpriv_lt]
          congr 1
        · rw [List.getD_eq_getElem _ _ (by simp [hinv_1]; wr_omega), List.getElem_set_ne (by wr_omega),
            ← List.getD_eq_getElem _ 0 (by wr_omega)]
          exact hinv_2 k (by wr_omega)
  · have hweq : wi = n_i := by wr_omega
    subst wi
    have hout_eq : outL = localBrOfList ports gBrOf privOff n_i := by
      apply List.ext_getElem (by simp [localBrOfList, hinv_1])
      intro k hk _
      have hk' : k < n_i := by simpa [hinv_1] using hk
      have := hinv_2 k hk'
      rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by simp [localBrOfList, hk'])] at this
    sep_apply (congrArg (Assn.list outPtr) hout_eq)
    sep_step -- return 0
  · unfold fillBrOfLocCost; push_cast; wr_omega

/-- Pure extracted local endpoint pairs `(eLocU[eid], eLocV[eid])` for a list of edge IDs. -/
def localEdgePairsOf (eLocU eLocV eids : List ℕ) : List (ℕ × ℕ) :=
  eids.map fun eid => (eLocU.getD eid 0, eLocV.getD eid 0)

wram_def extractLocalEdgePairsProg (len, eidsPtr, eLocUPtr, eLocVPtr, outPtr) {
  k := 0
  while k < len {
    eid := mem[eidsPtr + k]
    lu := mem[eLocUPtr + eid]
    lv := mem[eLocVPtr + eid]
    mem[outPtr + k + k] := lu
    mem[outPtr + k + k + 1] := lv
    k := k + 1
  }
  return 0
}

def extractLocalEdgePairsSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (jm, eLocU, eLocV, eids) args =>
    ⨆ (eidsPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ) (outPtr : ℕ),
    ⌜args = [eids.length, eidsPtr, eLocUPtr, eLocVPtr, outPtr] ∧
      eLocU.length = jm ∧ eLocV.length = jm ∧
      (∀ eid ∈ eids, eid < jm) ∧
      eidsPtr + eids.length < 2 ^ w ∧
      eLocUPtr + jm < 2 ^ w ∧ eLocVPtr + jm < 2 ^ w ∧
      outPtr + 2 * eids.length < 2 ^ w ∧ 2 * eids.length + 2 < 2 ^ w⌝ *
    Assn.list eidsPtr eids *
    Assn.list eLocUPtr eLocU *
    Assn.list eLocVPtr eLocV *
    Assn.block outPtr (2 * eids.length)
  post := fun (_jm, eLocU, eLocV, eids) args res =>
    ⨆ (eidsPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ) (outPtr : ℕ),
    ⌜args = [eids.length, eidsPtr, eLocUPtr, eLocVPtr, outPtr] ∧ res = 0⌝ *
    Assn.list eidsPtr eids *
    Assn.list eLocUPtr eLocU *
    Assn.list eLocVPtr eLocV *
    Assn.list outPtr ((localEdgePairsOf eLocU eLocV eids).flatMap fun e => [e.1, e.2])

def extractLocalEdgePairsCost (len : ℕ) : ℕ := 55 * len + 45

theorem extractLocalEdgePairs_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some extractLocalEdgePairsProg) :
    Meets w prog f ((extractLocalEdgePairsSpec w).withCost fun x _ => extractLocalEdgePairsCost x.2.2.2.length) := by
  sep_enter ⟨jm, eLocU, eLocV, eids⟩ with huLen hvLen heLt heW hluW hlvW hoW h2eW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.block outPtr (2 * eids.length) =
      Assn.list outPtr ((localEdgePairsOf eLocU eLocV (eids.take 0)).flatMap fun e => [e.1, e.2]) *
      Assn.block (outPtr + 2 * 0) (2 * eids.length - 2 * 0) by simp [localEdgePairsOf, Assn.list_nil])
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let k := st.1; let eid_ := st.2.1; let lu_ := st.2.2.1; let lv_ := st.2.2.2
      ⟨[eids.length, eidsPtr, eLocUPtr, eLocVPtr, outPtr, k, eid_, lu_, lv_],
       k ≤ eids.length,
       50 * (eids.length - k) + 20,
       [Assn.list eidsPtr eids, Assn.list eLocUPtr eLocU, Assn.list eLocVPtr eLocV,
        Assn.list outPtr ((localEdgePairsOf eLocU eLocV (eids.take k)).flatMap fun e => [e.1, e.2]),
        Assn.block (outPtr + 2 * k) (2 * eids.length - 2 * k)]⟩)
    (fun st => eids.length - st.1)
    from (0, 0, 0, 0)
    with ⟨k, eid_, lu_, lv_⟩
  · have hk : k < eids.length := by wr_omega
    wr_set eid := eids[k]'hk
    have heid_lt : eid < jm := heLt eid (List.getElem_mem hk)
    have hpf_len : ((localEdgePairsOf eLocU eLocV (eids.take k)).flatMap fun e => [e.1, e.2]).length = 2 * k := by
      have : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun e => [e.1, e.2]).length = 2 * ps.length := fun ps => by
        induction ps with | nil => simp | cons _ t ih => simp [ih]; wr_omega
      rw [this]; simp [localEdgePairsOf]; wr_omega
    sep_apply (show Assn.block (outPtr + 2 * k) (2 * eids.length - 2 * k) =
        Assn.block (outPtr + 2 * k) 2 *
        Assn.block (outPtr + 2 * (k + 1)) (2 * eids.length - 2 * (k + 1)) by
      rw [show outPtr + 2 * (k + 1) = (outPtr + 2 * k) + 2 by wr_omega, ← Assn.block_add]; congr 1; wr_omega)
    refine se_unpack_block
      (pre := [Assn.list eidsPtr eids, Assn.list eLocUPtr eLocU, Assn.list eLocVPtr eLocV,
        Assn.list outPtr ((localEdgePairsOf eLocU eLocV (eids.take k)).flatMap fun e => [e.1, e.2])])
      (post := [Assn.block (outPtr + 2 * (k + 1)) (2 * eids.length - 2 * (k + 1))]) fun two0 htwo0 => ?_
    rcases List.length_eq_two.mp htwo0 with ⟨c0, c1, htwo_eq⟩
    subst htwo_eq
    sep_step -- eid
    sep_step -- lu
    sep_step -- lv
    sep_step -- mem[outPtr + k + k] := lu
    sep_step -- mem[outPtr + k + k + 1] := lv
    sep_apply (show Assn.list (outPtr + 2 * k) (([c0, c1].set 0 lu).set 1 lv) =
        Assn.list (outPtr + 2 * k) [eLocU[eid]'(by wr_omega), eLocV[eid]'(by wr_omega)] by
      rw [‹lu = _›, ‹lv = _›]; rfl)
    sep_apply (show Assn.list outPtr ((localEdgePairsOf eLocU eLocV (eids.take k)).flatMap fun e => [e.1, e.2]) *
        Assn.list (outPtr + 2 * k) [eLocU[eid]'(by wr_omega), eLocV[eid]'(by wr_omega)] =
        Assn.list outPtr ((localEdgePairsOf eLocU eLocV (eids.take (k + 1))).flatMap fun e => [e.1, e.2]) by
      have htk : (localEdgePairsOf eLocU eLocV (eids.take (k + 1))).flatMap (fun e => [e.1, e.2]) =
          ((localEdgePairsOf eLocU eLocV (eids.take k)).flatMap fun e => [e.1, e.2]) ++
            [eLocU[eid]'(by wr_omega), eLocV[eid]'(by wr_omega)] := by
        unfold localEdgePairsOf
        rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [List.getD_eq_getElem eLocU 0 (by wr_omega), List.getD_eq_getElem eLocV 0 (by wr_omega)]
      rw [htk, Assn.list_append, hpf_len])
    sep_step -- k := k + 1
  · have hkeq : k = eids.length := by wr_omega
    subst k
    rw [List.take_length]
    sep_apply (show Assn.block (outPtr + 2 * eids.length) (2 * eids.length - 2 * eids.length) = 1 by
      simp [Assn.block_zero])
    sep_step -- return 0
  · unfold extractLocalEdgePairsCost; push_cast; wr_omega

/-- Variant of `extractLocalEdgePairsProg` for join indices `jnSlice` (looking up `eid = jEdges[j]`). -/
def localJoinEdgePairsOf (jEdges eLocU eLocV jnSlice : List ℕ) : List (ℕ × ℕ) :=
  jnSlice.map fun j =>
    let eid := jEdges.getD j 0
    (eLocU.getD eid 0, eLocV.getD eid 0)

wram_def extractLocalJoinPairsProg (len, jnSlicePtr, jEdgesPtr, eLocUPtr, eLocVPtr, outPtr) {
  k := 0
  while k < len {
    j := mem[jnSlicePtr + k]
    eid := mem[jEdgesPtr + 1 + j]
    lu := mem[eLocUPtr + eid]
    lv := mem[eLocVPtr + eid]
    mem[outPtr + k + k] := lu
    mem[outPtr + k + k + 1] := lv
    k := k + 1
  }
  return 0
}

def extractLocalJoinPairsSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (jm, jEdges, eLocU, eLocV, jnSlice) args =>
    ⨆ (jnSlicePtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ) (outPtr : ℕ),
    ⌜args = [jnSlice.length, jnSlicePtr, jEdgesPtr, eLocUPtr, eLocVPtr, outPtr] ∧
      eLocU.length = jm ∧ eLocV.length = jm ∧
      (∀ j ∈ jnSlice, j < jEdges.length ∧ jEdges.getD j 0 < jm) ∧
      jnSlicePtr + jnSlice.length < 2 ^ w ∧
      jEdgesPtr + (encList jEdges).length < 2 ^ w ∧
      eLocUPtr + jm < 2 ^ w ∧ eLocVPtr + jm < 2 ^ w ∧
      outPtr + 2 * jnSlice.length < 2 ^ w ∧ 2 * jnSlice.length + 2 < 2 ^ w⌝ *
    Assn.list jnSlicePtr jnSlice *
    Assn.list jEdgesPtr (encList jEdges) *
    Assn.list eLocUPtr eLocU *
    Assn.list eLocVPtr eLocV *
    Assn.block outPtr (2 * jnSlice.length)
  post := fun (_jm, jEdges, eLocU, eLocV, jnSlice) args res =>
    ⨆ (jnSlicePtr : ℕ) (jEdgesPtr : ℕ) (eLocUPtr : ℕ) (eLocVPtr : ℕ) (outPtr : ℕ),
    ⌜args = [jnSlice.length, jnSlicePtr, jEdgesPtr, eLocUPtr, eLocVPtr, outPtr] ∧ res = 0⌝ *
    Assn.list jnSlicePtr jnSlice *
    Assn.list jEdgesPtr (encList jEdges) *
    Assn.list eLocUPtr eLocU *
    Assn.list eLocVPtr eLocV *
    Assn.list outPtr ((localJoinEdgePairsOf jEdges eLocU eLocV jnSlice).flatMap fun e => [e.1, e.2])

def extractLocalJoinPairsCost (len : ℕ) : ℕ := 65 * len + 45

theorem extractLocalJoinPairs_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some extractLocalJoinPairsProg) :
    Meets w prog f ((extractLocalJoinPairsSpec w).withCost fun x _ => extractLocalJoinPairsCost x.2.2.2.2.length) := by
  sep_enter ⟨jm, jEdges, eLocU, eLocV, jnSlice⟩ with huLen hvLen hjLt hjsW hjeW hluW hlvW hoW h2jW
  have hw1 : 1 < 2 ^ w := by wr_omega
  sep_apply (show Assn.block outPtr (2 * jnSlice.length) =
      Assn.list outPtr ((localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take 0)).flatMap fun e => [e.1, e.2]) *
      Assn.block (outPtr + 2 * 0) (2 * jnSlice.length - 2 * 0) by simp [localJoinEdgePairsOf, Assn.list_nil])
  sep_step -- k := 0
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let k := st.1; let j_ := st.2.1; let eid_ := st.2.2.1; let lu_ := st.2.2.2.1; let lv_ := st.2.2.2.2
      ⟨[jnSlice.length, jnSlicePtr, jEdgesPtr, eLocUPtr, eLocVPtr, outPtr, k, j_, eid_, lu_, lv_],
       k ≤ jnSlice.length,
       60 * (jnSlice.length - k) + 20,
       [Assn.list jnSlicePtr jnSlice, Assn.list jEdgesPtr (encList jEdges),
        Assn.list eLocUPtr eLocU, Assn.list eLocVPtr eLocV,
        Assn.list outPtr ((localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take k)).flatMap fun e => [e.1, e.2]),
        Assn.block (outPtr + 2 * k) (2 * jnSlice.length - 2 * k)]⟩)
    (fun st => jnSlice.length - st.1)
    from (0, 0, 0, 0, 0)
    with ⟨k, j_, eid_, lu_, lv_⟩
  · have hk : k < jnSlice.length := by wr_omega
    wr_set j := jnSlice[k]'hk
    obtain ⟨hj_lt, heid_lt⟩ := hjLt j (List.getElem_mem hk)
    wr_set eid := jEdges.getD j 0
    have henc_len_j : (encList jEdges).length = 1 + jEdges.length := by simp [encList]; wr_omega
    have henc_get : (encList jEdges)[j + 1]'(by wr_omega) = eid := by
      rw [← List.getD_eq_getElem _ 0 (by wr_omega)]; simp [encList, eid]
    have hpf_len : ((localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take k)).flatMap fun e => [e.1, e.2]).length = 2 * k := by
      have : ∀ ps : List (ℕ × ℕ), (ps.flatMap fun e => [e.1, e.2]).length = 2 * ps.length := fun ps => by
        induction ps with | nil => simp | cons _ t ih => simp [ih]; wr_omega
      rw [this]; simp [localJoinEdgePairsOf]; wr_omega
    sep_apply (show Assn.block (outPtr + 2 * k) (2 * jnSlice.length - 2 * k) =
        Assn.block (outPtr + 2 * k) 2 *
        Assn.block (outPtr + 2 * (k + 1)) (2 * jnSlice.length - 2 * (k + 1)) by
      rw [show outPtr + 2 * (k + 1) = (outPtr + 2 * k) + 2 by wr_omega, ← Assn.block_add]; congr 1; wr_omega)
    refine se_unpack_block
      (pre := [Assn.list jnSlicePtr jnSlice, Assn.list jEdgesPtr (encList jEdges),
        Assn.list eLocUPtr eLocU, Assn.list eLocVPtr eLocV,
        Assn.list outPtr ((localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take k)).flatMap fun e => [e.1, e.2])])
      (post := [Assn.block (outPtr + 2 * (k + 1)) (2 * jnSlice.length - 2 * (k + 1))]) fun two0 htwo0 => ?_
    rcases List.length_eq_two.mp htwo0 with ⟨c0, c1, htwo_eq⟩
    subst htwo_eq
    sep_apply (show Assn.list (outPtr + 2 * k) [c0, c1] =
        (outPtr + k + k ↦ c0) * (outPtr + k + k + 1 ↦ c1) by
      simp only [Assn.list, mul_one]
      have h1 : outPtr + 2 * k = outPtr + k + k := by wr_omega
      rw [h1])
    sep_step -- j
    sep_step -- eid
    have heid_eq : eid_1 = eid := by rw [‹eid_1 = _›]; exact henc_get
    subst heid_eq
    sep_step -- lu
    sep_step -- lv
    sep_step -- mem[outPtr + k + k] := lu
    sep_step -- mem[outPtr + k + k + 1] := lv
    sep_apply (show (outPtr + k + k ↦ eLocU[eid]'(by wr_omega)) * (outPtr + k + k + 1 ↦ eLocV[eid]'(by wr_omega)) =
        Assn.list (outPtr + 2 * k) [eLocU[eid]'(by wr_omega), eLocV[eid]'(by wr_omega)] by
      simp only [Assn.list, mul_one]
      have h1 : outPtr + 2 * k = outPtr + k + k := by wr_omega
      rw [h1])
    sep_apply (show Assn.list outPtr ((localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take k)).flatMap fun e => [e.1, e.2]) *
        Assn.list (outPtr + 2 * k) [eLocU[eid]'(by wr_omega), eLocV[eid]'(by wr_omega)] =
        Assn.list outPtr ((localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take (k + 1))).flatMap fun e => [e.1, e.2]) by
      have htk : (localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take (k + 1))).flatMap (fun e => [e.1, e.2]) =
          ((localJoinEdgePairsOf jEdges eLocU eLocV (jnSlice.take k)).flatMap fun e => [e.1, e.2]) ++
            [eLocU[eid]'(by wr_omega), eLocV[eid]'(by wr_omega)] := by
        unfold localJoinEdgePairsOf
        rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.flatMap_append]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        change _ ++ [eLocU.getD eid 0, eLocV.getD eid 0] = _
        rw [List.getD_eq_getElem eLocU 0 (by wr_omega), List.getD_eq_getElem eLocV 0 (by wr_omega)]
      rw [htk, Assn.list_append, hpf_len])
    sep_step -- k := k + 1
  · have hkeq : k = jnSlice.length := by wr_omega
    subst k
    rw [List.take_length]
    sep_apply (show Assn.block (outPtr + 2 * jnSlice.length) (2 * jnSlice.length - 2 * jnSlice.length) = 1 by
      simp [Assn.block_zero])
    sep_step -- return 0
  · unfold extractLocalJoinPairsCost; push_cast; wr_omega

/-! ## Section 3: Applying one local witness `W_i` (`applyLocalBranches`, `applyLocalTrees`, `applyLocalJoins`) -/

/-- Pure fold lifting one local branch `bv_loc` into `(seenV, bPairs)`. -/
def applyOneBranchFold (u : ℕ) (origV : List ℕ) :
    List ℕ → List ℕ × List (ℕ × ℕ) → List ℕ × List (ℕ × ℕ)
  | [], st => st
  | z :: zs, (seenV, bPairs) =>
    applyOneBranchFold u origV zs (pushVertPairStep u (origV.getD z 0) seenV bPairs)

theorem applyOneBranchFold_append (u : ℕ) (origV l₁ l₂ : List ℕ) (st) :
    applyOneBranchFold u origV (l₁ ++ l₂) st =
      applyOneBranchFold u origV l₂ (applyOneBranchFold u origV l₁ st) := by
  induction l₁ generalizing st with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem applyOneBranchFold_preserves {gn u : ℕ} {origV bv seenV : List ℕ} {bPairs : List (ℕ × ℕ)}
    (hov : ∀ z ∈ bv, z < origV.length ∧ origV.getD z 0 < gn)
    (hseen : SeenBPairsValid gn seenV bPairs) :
    let res := applyOneBranchFold u origV bv (seenV, bPairs)
    SeenBPairsValid gn res.1 res.2 ∧
    (∀ p ∈ bPairs, p ∈ res.2) ∧
    (∀ p ∈ res.2, p ∈ bPairs ∨ ∃ z ∈ bv, p = (u, origV.getD z 0)) ∧
    (∀ z ∈ bv, origV.getD z 0 ∈ res.2.map Prod.snd) := by
  induction bv generalizing seenV bPairs with
  | nil => exact ⟨hseen, fun _ h => h, fun _ h => Or.inl h, fun _ h => by simp at h⟩
  | cons z zs ih =>
    have hz := hov z (List.mem_cons_self ..)
    obtain ⟨hseen', hp_sub, hp_new, hp_old⟩ := pushVertPairStep_valid (u := u) hseen hz.2
    have hp_mono : ∀ p ∈ bPairs, p ∈ (pushVertPairStep u (origV.getD z 0) seenV bPairs).2 := fun p hp => by
      by_cases hm : origV.getD z 0 ∈ bPairs.map Prod.snd
      · rw [hp_old hm]; exact hp
      · rw [hp_new hm]; exact List.mem_append_left _ hp
    have hz_in : origV.getD z 0 ∈ (pushVertPairStep u (origV.getD z 0) seenV bPairs).2.map Prod.snd := by
      by_cases hm : origV.getD z 0 ∈ bPairs.map Prod.snd
      · rw [hp_old hm]; exact hm
      · rw [hp_new hm, List.map_append, List.map_singleton]; simp
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun x hx => hov x (List.mem_cons_of_mem z hx)) hseen'
    refine ⟨h1, fun p hp => h2 p (hp_mono p hp), fun p hp => ?_, fun x hx => ?_⟩
    · rcases h3 p hp with hpre | ⟨x, hxs, rfl⟩
      · rcases hp_sub p hpre with rfl | hp0
        · exact Or.inr ⟨z, List.mem_cons_self .., rfl⟩
        · exact Or.inl hp0
      · exact Or.inr ⟨x, List.mem_cons_of_mem z hxs, rfl⟩
    · rcases List.mem_cons.mp hx with rfl | hxs
      · obtain ⟨p, hp, hp2⟩ := List.mem_map.mp hz_in
        exact List.mem_map.mpr ⟨p, h2 p hp, hp2⟩
      · exact h4 x hxs

wram_def applyOneLocalBranchProg (pushVertP : ℕ) (u, bPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell) {
  len := mem[bPtr]
  p := bPtr + 1
  k := 0
  while k < len {
    z := mem[p]
    ov := mem[origVPtr + z]
    x := pushVertP(u, ov, seenVPtr, bPairsPtr, bLenCell)
    p := p + 1
    k := k + 1
  }
  return p
}

def applyOneLocalBranchSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (gn, u, origV, bv, seenV, bPairs) args =>
    ⨆ (bPtr : ℕ) (origVPtr : ℕ) (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    ⌜args = [u, bPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell] ∧
      (∀ z ∈ bv, z < origV.length ∧ origV.getD z 0 < gn) ∧
      SeenBPairsValid gn seenV bPairs ∧
      bPtr + (encList bv).length < 2 ^ w ∧
      origVPtr + origV.length < 2 ^ w ∧
      seenVPtr + gn < 2 ^ w ∧ bPairsPtr + 2 * gn < 2 ^ w ∧ bLenCell + 1 < 2 ^ w ∧
      2 * gn + 2 < 2 ^ w ∧ u < 2 ^ w ∧ bv.length + 2 < 2 ^ w⌝ *
    Assn.list bPtr (encList bv) *
    Assn.list origVPtr origV *
    Assn.list seenVPtr seenV *
    Assn.list bPairsPtr (edgeCells bPairs) *
    Assn.block (bPairsPtr + 2 * bPairs.length) (2 * gn - 2 * bPairs.length) *
    (bLenCell ↦ bPairs.length)
  post := fun (gn, u, origV, bv, seenV, bPairs) args endP =>
    ⨆ (bPtr : ℕ) (origVPtr : ℕ) (seenVPtr : ℕ) (bPairsPtr : ℕ) (bLenCell : ℕ),
    let res := applyOneBranchFold u origV bv (seenV, bPairs)
    ⌜args = [u, bPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell] ∧
      endP = bPtr + (encList bv).length⌝ *
    Assn.list bPtr (encList bv) *
    Assn.list origVPtr origV *
    Assn.list seenVPtr res.1 *
    Assn.list bPairsPtr (edgeCells res.2) *
    Assn.block (bPairsPtr + 2 * res.2.length) (2 * gn - 2 * res.2.length) *
    (bLenCell ↦ res.2.length)

def applyOneLocalBranchCost (len : ℕ) : ℕ := len * (pushVertPairCost + 45) + 50

theorem applyOneLocalBranch_meets {w : ℕ} {prog : Program} {f pushVertP : ℕ}
    (hp : prog.procs[f]? = some (applyOneLocalBranchProg pushVertP))
    (hpushV : Meets w prog pushVertP ((pushVertPairSpec w).withCost fun _ _ => pushVertPairCost)) :
    Meets w prog f ((applyOneLocalBranchSpec w).withCost fun x _ => applyOneLocalBranchCost x.2.2.2.1.length) := by
  sep_enter ⟨gn, u, origV, bv, seenV0, bPairs0⟩ with hov hseen0 hbW hoW hsW hbpW hblW h2gW huW hbvW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList bv).length = 1 + bv.length := by simp [encList]; wr_omega
  sep_step -- len := mem[bPtr]
  have hlen_eq : len = bv.length := ‹len = _›
  subst hlen_eq
  sep_step -- p := bPtr + 1
  sep_step -- k := 0
  wr_set perStep := pushVertPairCost + 45
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let k := st.1; let z_ := st.2.1; let ov_ := st.2.2.1; let x_ := st.2.2.2
      let cur := applyOneBranchFold u origV (bv.take k) (seenV0, bPairs0)
      ⟨[u, bPtr, origVPtr, seenVPtr, bPairsPtr, bLenCell, bv.length, bPtr + 1 + k, k, z_, ov_, x_],
       k ≤ bv.length,
       (bv.length - k) * perStep + 25,
       [Assn.list bPtr (encList bv), Assn.list origVPtr origV,
        Assn.list seenVPtr cur.1,
        Assn.list bPairsPtr (edgeCells cur.2),
        Assn.block (bPairsPtr + 2 * cur.2.length) (2 * gn - 2 * cur.2.length),
        bLenCell ↦ cur.2.length]⟩)
    (fun st => bv.length - st.1)
    from (0, 0, 0, 0)
    with ⟨k, z_, ov_, x_⟩
  · have hk : k < bv.length := by wr_omega
    wr_set z := bv[k]'hk
    have hz := hov z (List.getElem_mem hk)
    wr_set cur := applyOneBranchFold u origV (bv.take k) (seenV0, bPairs0)
    have hcur_seen := (applyOneBranchFold_preserves (u := u) (origV := origV) (bv := bv.take k)
      (fun x hx => hov x (List.mem_of_mem_take hx)) hseen0).1
    have henc_get : (encList bv)[k + 1]'(by simp [encList]; wr_omega) = z := rfl
    have hov_get : origV[z]'hz.1 = origV.getD z 0 := (List.getD_eq_getElem _ _ hz.1).symm
    have hfold_succ : applyOneBranchFold u origV (bv.take (k + 1)) (seenV0, bPairs0) =
        pushVertPairStep u (origV.getD z 0) cur.1 cur.2 := by
      rw [List.take_succ_eq_append_getElem hk, applyOneBranchFold_append]; rfl
    have hmul_step : (bv.length - k) * perStep = perStep + (bv.length - (k + 1)) * perStep := by
      rw [show bv.length - k = 1 + (bv.length - (k + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
    have hmulZ : (((bv.length - k) * perStep : ℕ) : ℤ) =
        (perStep : ℤ) + (((bv.length - (k + 1)) * perStep : ℕ) : ℤ) := by exact_mod_cast hmul_step
    sep_step -- z := mem[p]
    have hz1 : z_1 = z := by rw [‹z_1 = _›]; exact henc_get
    subst hz1
    sep_step -- ov := mem[origVPtr + z]
    sep_step from (gn, u, origV[z]'hz.1, cur.1, cur.2) -- pushVertP
    sep_step -- p := p + 1
    sep_step -- k := k + 1
    · conv_rhs => rw [hfold_succ, ← hov_get]
    · conv_rhs => rw [hfold_succ, ← hov_get]
    · conv_rhs => rw [hfold_succ, ← hov_get]
      have hcast1 : ((bv.length - k : ℕ) : ℤ) = (bv.length : ℤ) - k := Nat.cast_sub (by wr_omega)
      have hcast2 : ((bv.length - (k + 1) : ℕ) : ℤ) = (bv.length : ℤ) - (k + 1) := Nat.cast_sub (by wr_omega)
      have hmulZ' : ((bv.length : ℤ) - k) * (perStep : ℤ) =
          (perStep : ℤ) + ((bv.length : ℤ) - (k + 1)) * (perStep : ℤ) := by
        rw [← hcast1, ← hcast2]; push_cast at hmulZ; exact hmulZ
      dsimp only [perStep] at hmulZ' ⊢; unfold pushVertPairCost at hmulZ' ⊢; sep_entail
  · have hkeq : k = bv.length := by wr_omega
    subst k
    sep_step -- return p
    · rw [List.take_length]; sep_entail
  · dsimp only [perStep]; unfold applyOneLocalBranchCost pushVertPairCost pushPairCost
    simp only [List.take_zero, applyOneBranchFold]; push_cast; sep_entail

/-- Pure fold lifting one local branch tree `te_loc` into `ePairs`. -/
def applyOneTreeList (u : ℕ) (origE te : List ℕ) : List (ℕ × ℕ) :=
  te.map fun e => (u, origE.getD e 0)

wram_def applyOneLocalTreeProg (pushPairP : ℕ) (u, tPtr, origEPtr, ePairsPtr, eLenCell) {
  len := mem[tPtr]
  p := tPtr + 1
  k := 0
  while k < len {
    e := mem[p]
    oe := mem[origEPtr + e]
    x := pushPairP(u, oe, ePairsPtr, eLenCell)
    p := p + 1
    k := k + 1
  }
  return p
}

def applyOneLocalTreeSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) where
  pre := fun (eCap, u, origE, te, ePairs) args =>
    ⨆ (tPtr : ℕ) (origEPtr : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ),
    ⌜args = [u, tPtr, origEPtr, ePairsPtr, eLenCell] ∧
      (∀ e ∈ te, e < origE.length) ∧
      ePairs.length + te.length ≤ eCap ∧
      tPtr + (encList te).length < 2 ^ w ∧
      origEPtr + origE.length < 2 ^ w ∧
      ePairsPtr + 2 * eCap < 2 ^ w ∧ eLenCell + 1 < 2 ^ w ∧
      2 * eCap + 2 < 2 ^ w ∧ u < 2 ^ w ∧ te.length + 2 < 2 ^ w⌝ *
    Assn.list tPtr (encList te) *
    Assn.list origEPtr origE *
    Assn.list ePairsPtr (edgeCells ePairs) *
    Assn.block (ePairsPtr + 2 * ePairs.length) (2 * eCap - 2 * ePairs.length) *
    (eLenCell ↦ ePairs.length)
  post := fun (eCap, u, origE, te, ePairs) args endP =>
    ⨆ (tPtr : ℕ) (origEPtr : ℕ) (ePairsPtr : ℕ) (eLenCell : ℕ),
    let ePairs' := ePairs ++ applyOneTreeList u origE te
    ⌜args = [u, tPtr, origEPtr, ePairsPtr, eLenCell] ∧
      endP = tPtr + (encList te).length⌝ *
    Assn.list tPtr (encList te) *
    Assn.list origEPtr origE *
    Assn.list ePairsPtr (edgeCells ePairs') *
    Assn.block (ePairsPtr + 2 * ePairs'.length) (2 * eCap - 2 * ePairs'.length) *
    (eLenCell ↦ ePairs'.length)

def applyOneLocalTreeCost (len : ℕ) : ℕ := len * (pushPairCost + 45) + 50

theorem applyOneLocalTree_meets {w : ℕ} {prog : Program} {f pushPairP : ℕ}
    (hp : prog.procs[f]? = some (applyOneLocalTreeProg pushPairP))
    (hpush : Meets w prog pushPairP ((pushPairSpec w).withCost fun _ _ => pushPairCost)) :
    Meets w prog f ((applyOneLocalTreeSpec w).withCost fun x _ => applyOneLocalTreeCost x.2.2.2.1.length) := by
  sep_enter ⟨eCap, u, origE, te, ePairs0⟩ with hoe heCap htW hoW hepW helW h2eW huW hteW
  have hw1 : 1 < 2 ^ w := by wr_omega
  have henc_len : (encList te).length = 1 + te.length := by simp [encList]; wr_omega
  sep_step -- len := mem[tPtr]
  have hlen_eq : len = te.length := ‹len = _›
  subst hlen_eq
  sep_step -- p := tPtr + 1
  sep_step -- k := 0
  wr_set perStep := pushPairCost + 45
  sep_while
    (fun (st : ℕ × ℕ × ℕ × ℕ) =>
      let k := st.1; let e_ := st.2.1; let oe_ := st.2.2.1; let x_ := st.2.2.2
      let cur := ePairs0 ++ applyOneTreeList u origE (te.take k)
      ⟨[u, tPtr, origEPtr, ePairsPtr, eLenCell, te.length, tPtr + 1 + k, k, e_, oe_, x_],
       k ≤ te.length,
       (te.length - k) * perStep + 25,
       [Assn.list tPtr (encList te), Assn.list origEPtr origE,
        Assn.list ePairsPtr (edgeCells cur),
        Assn.block (ePairsPtr + 2 * cur.length) (2 * eCap - 2 * cur.length),
        eLenCell ↦ cur.length]⟩)
    (fun st => te.length - st.1)
    from (0, 0, 0, 0)
    with ⟨k, e_, oe_, x_⟩
  · have hk : k < te.length := by wr_omega
    wr_set e := te[k]'hk
    have he := hoe e (List.getElem_mem hk)
    wr_set cur := ePairs0 ++ applyOneTreeList u origE (te.take k)
    have hcur_len : cur.length = ePairs0.length + k := by simp [cur, applyOneTreeList]; wr_omega
    have henc_get : (encList te)[k + 1]'(by simp [encList]; wr_omega) = e := rfl
    have hoe_get : origE[e]'he = origE.getD e 0 := (List.getD_eq_getElem _ _ he).symm
    have hnext : ePairs0 ++ applyOneTreeList u origE (te.take (k + 1)) = cur ++ [(u, origE.getD e 0)] := by
      unfold applyOneTreeList
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton, List.append_assoc]
      rfl
    have hmul_step : (te.length - k) * perStep = perStep + (te.length - (k + 1)) * perStep := by
      rw [show te.length - k = 1 + (te.length - (k + 1)) by wr_omega, Nat.add_mul, Nat.one_mul]
    have hmulZ : (((te.length - k) * perStep : ℕ) : ℤ) =
        (perStep : ℤ) + (((te.length - (k + 1)) * perStep : ℕ) : ℤ) := by exact_mod_cast hmul_step
    sep_step -- e := mem[p]
    have he1 : e_1 = e := by rw [‹e_1 = _›]; exact henc_get
    subst he1
    sep_step -- oe := mem[origEPtr + e]
    sep_step from (eCap, u, origE[e]'he, cur) -- pushPairP
    sep_step -- p := p + 1
    sep_step -- k := k + 1
    · conv_rhs => rw [hnext, ← hoe_get]
    · conv_rhs => rw [hnext, ← hoe_get]
      have hcast1 : ((te.length - k : ℕ) : ℤ) = (te.length : ℤ) - k := Nat.cast_sub (by wr_omega)
      have hcast2 : ((te.length - (k + 1) : ℕ) : ℤ) = (te.length : ℤ) - (k + 1) := Nat.cast_sub (by wr_omega)
      have hmulZ' : ((te.length : ℤ) - k) * (perStep : ℤ) =
          (perStep : ℤ) + ((te.length : ℤ) - (k + 1)) * (perStep : ℤ) := by
        rw [← hcast1, ← hcast2]; push_cast at hmulZ; exact hmulZ
      dsimp only [perStep] at hmulZ' ⊢; unfold pushPairCost at hmulZ' ⊢
      simp only [List.length_append, List.length_singleton]; sep_entail
  · have hkeq : k = te.length := by wr_omega
    subst k
    sep_step -- return p
    all_goals (rw [List.take_length]; sep_entail)
  · simp [applyOneTreeList]
  · dsimp only [perStep]; unfold applyOneLocalTreeCost pushPairCost
    simp only [List.take_zero, applyOneTreeList, List.map_nil, List.append_nil]; push_cast; sep_entail

end MinorDecomp
