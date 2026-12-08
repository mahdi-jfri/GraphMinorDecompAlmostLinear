module

public import MinorDecomp.Lean.TangleUnbrAlgoCurrent
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# The stale-entry test in Korhonen's Lemma 11.4

The queue may retain pairs whose node or edge was deleted or moved by a split.
The test reads the node flags, the edge flag, and the inverse half-edge owner.
It preserves all arrays and takes constant time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

wram_def connChipCurrent (nodeNext, edgeNext, na, nl, ea, inv, owner, t, e) {
  if t < nodeNext {
    active := mem[na + t]
    if active == 1 {
      leaf := mem[nl + t]
      if leaf == 0 {
        if e < edgeNext {
          live := mem[ea + e]
          if live == 1 {
            h := mem[inv + e]
            u := mem[owner + h]
            if u == t { return 1 }
          }
        }
      }
    }
  }
  return 0
}

/-- Claim 2 of Lemma 11.4: a bit recognizing a current internal node and an
edge of its current torso. Only the five arrays needed by the test are owned. -/
def connChipCurrentSpec (w : ℕ) : Spec (HGraph ℕ ℕ × SBDState) where
  pre := fun (G, S) args => ⨆ (na : ℕ) (nl : ℕ) (ea : ℕ) (inv : ℕ) (owner : ℕ) (t : ℕ) (e : ℕ),
    ⌜args = [S.nodeNext, S.hg.edgeNext, na, nl, ea, inv, owner, t, e] ∧ S.Valid G ∧
      na + S.capN < 2 ^ w ∧ nl + S.capN < 2 ^ w ∧ ea + S.hg.capE < 2 ^ w ∧
      inv + S.hg.capE < 2 ^ w ∧ owner + 2 * S.capTE < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list na S.nActive * Assn.list nl S.nIsLeaf * Assn.list ea S.hg.eActive *
    Assn.list inv S.eToH * Assn.list owner S.hNode
  post := fun (_, S) args result => ⨆ (na : ℕ) (nl : ℕ) (ea : ℕ) (inv : ℕ) (owner : ℕ)
      (t : ℕ) (e : ℕ),
    ⌜args = [S.nodeNext, S.hg.edgeNext, na, nl, ea, inv, owner, t, e] ∧
      (result = 0 ∨ result = 1) ∧
      (result = 1 ↔ t < S.nodeNext ∧ S.nActive.getD t 0 = 1 ∧
        S.nIsLeaf.getD t 0 = 0 ∧ e ∈ S.torsoEdgeSet t)⌝ *
    Assn.list na S.nActive * Assn.list nl S.nIsLeaf * Assn.list ea S.hg.eActive *
    Assn.list inv S.eToH * Assn.list owner S.hNode

/-- The current-pair test makes at most five array reads and costs at most
one hundred steps, independently of the graph and all parameters. -/
theorem connChipCurrent_meets {w : ℕ} {prog : Program} {f : ℕ}
    (hp : prog.procs[f]? = some connChipCurrent) :
    Meets w prog f ((connChipCurrentSpec w).withCost fun _ _ => 100) := by
  sep_enter ⟨G, S⟩ with hV hna hnl hea hinv howner hw
  have hn := hV.nodeNext_le
  have he := hV.hg_valid.edgeNext_le
  have hnaLen := hV.len_nActive
  have hnlLen := hV.len_nIsLeaf
  have heaLen := hV.hg_valid.len_eActive
  have hinvLen := hV.len_eToH
  have hownerLen := hV.len_hNode
  have hiff : (t < S.nodeNext ∧ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧
      e ∈ S.torsoEdgeSet t) ↔
      (t < S.nodeNext ∧ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧
        e < S.hg.edgeNext ∧ S.hg.eActive.getD e 0 = 1 ∧
        S.hNode.getD (S.eToH.getD e 0) 0 = t) := by
    constructor
    · rintro ⟨ht, ha, hl, hmem⟩
      obtain ⟨hm, ho⟩ := (hV.mem_torsoEdgeSet_iff_active_owner (by wr_omega) ha hl).mp hmem
      exact ⟨ht, ha, hl, (hV.hg_valid.mem_edges_iff.mp hm).1,
        (hV.hg_valid.mem_edges_iff.mp hm).2, ho⟩
    · rintro ⟨ht, ha, hl, he, hea, ho⟩
      exact ⟨ht, ha, hl, (hV.mem_torsoEdgeSet_iff_active_owner (by wr_omega) ha hl).mpr
        ⟨hV.hg_valid.mem_edges_iff.mpr ⟨he, hea⟩, ho⟩⟩
  have hnot (hbad : ¬ (t < S.nodeNext ∧ S.nActive.getD t 0 = 1 ∧
      S.nIsLeaf.getD t 0 = 0 ∧ e < S.hg.edgeNext ∧ S.hg.eActive.getD e 0 = 1 ∧
      S.hNode.getD (S.eToH.getD e 0) 0 = t)) :
      ¬ (t < S.nodeNext ∧ S.nActive.getD t 0 = 1 ∧ S.nIsLeaf.getD t 0 = 0 ∧
        e ∈ S.torsoEdgeSet t) := fun h => hbad (hiff.mp h)
  sep_step
  · sep_step
    sep_step
    rw [List.getElem_eq_getD 0] at hactive
    sep_step
    · sep_step
      sep_step
      rw [List.getElem_eq_getD 0] at hleaf
      sep_step
      · sep_step
        · sep_step
          sep_step
          rw [List.getElem_eq_getD 0] at hlive
          sep_step
          · have heMem : e ∈ S.hg.toHGraph.edges := hV.hg_valid.mem_edges_iff.mpr ⟨hcond_3, by wr_omega⟩
            have hh := hV.eToH_lt heMem
            sep_step
            sep_step
            rw [List.getElem_eq_getD 0] at hh_1
            sep_step
            sep_step
            rw [List.getElem_eq_getD 0, hh_1] at hu
            sep_step
            · have hyes : t < S.nodeNext ∧ S.nActive.getD t 0 = 1 ∧
                  S.nIsLeaf.getD t 0 = 0 ∧ e ∈ S.torsoEdgeSet t :=
                hiff.mpr ⟨hcond, by wr_omega, by wr_omega, hcond_3, by wr_omega, by wr_omega⟩
              sep_run
              all_goals exact ⟨fun _ => hyes, fun _ => rfl⟩
            · have hno := hnot (by rintro ⟨_, _, _, _, _, howner⟩; wr_omega)
              sep_run
              all_goals exact ⟨fun h => (Nat.zero_ne_one h).elim, fun h => (hno h).elim⟩
          · have hno := hnot (by rintro ⟨_, _, _, _, he, _⟩; wr_omega)
            sep_run
            all_goals exact ⟨fun h => (Nat.zero_ne_one h).elim, fun h => (hno h).elim⟩
        · have hno := hnot (by rintro ⟨_, _, _, he, _⟩; wr_omega)
          sep_run
          all_goals exact ⟨fun h => (Nat.zero_ne_one h).elim, fun h => (hno h).elim⟩
      · have hno := hnot (by rintro ⟨_, _, hl, _⟩; wr_omega)
        sep_run
    · have hno := hnot (by rintro ⟨_, ha, _⟩; wr_omega)
      sep_run
  · have hno := hnot (by rintro ⟨ht, _⟩; wr_omega)
    sep_run

end MinorDecomp
