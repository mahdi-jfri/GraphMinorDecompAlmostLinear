module

public import MinorDecomp.Lean.TangleUnbrAlgoFront
public import MinorDecomp.Lean.TangleUnbrAlgoCurrentProg
import MinorDecomp.Wram.FastArithHook

/-!
# Checking the front pair of the chipping queue

Claim 2 of Lemma 11.4 first reads the front pair and checks whether its node
and edge still exist. This procedure combines the read-only front operation
with the stored ownership test, preserving the pair for the chipping branch.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace MinorDecomp

/-- The current stored decomposition and one nonempty queue. -/
structure ConnChipFrontIn where
  G : HGraph ℕ ℕ
  S : SBDState
  cap : ℕ
  hd : ℕ
  pair : ℕ × ℕ
  Q : List (ℕ × ℕ)

wram_def connChipFrontCurrent (frontP currentP : ℕ)
    (nodeQ, edgeQ, out, nodeNext, edgeNext, na, nl, ea, inv, owner) {
  z := frontP(nodeQ, edgeQ, out)
  t := mem[out]
  e := mem[out + 1]
  result := currentP(nodeNext, edgeNext, na, nl, ea, inv, owner, t, e)
  return result
}

/-- The front-checking stage of Claim 2 of Lemma 11.4. The returned bit is
one exactly when the front pair is a current internal node and torso edge.
Both queue coordinates and all five tested arrays are preserved. -/
def connChipFrontCurrentSpec (w : ℕ) : Spec ConnChipFrontIn where
  pre x args := ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (out : ℕ) (na : ℕ) (nl : ℕ) (ea : ℕ)
      (inv : ℕ) (owner : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [nodeQ, edgeQ, out, x.S.nodeNext, x.S.hg.edgeNext, na, nl, ea, inv, owner] ∧
      x.S.Valid x.G ∧ na + x.S.capN < 2 ^ w ∧ nl + x.S.capN < 2 ^ w ∧
      ea + x.S.hg.capE < 2 ^ w ∧ inv + x.S.hg.capE < 2 ^ w ∧
      owner + 2 * x.S.capTE < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.queue nodeQ x.cap x.hd ((x.pair :: x.Q).map Prod.fst) *
    Assn.queue edgeQ x.cap x.hd ((x.pair :: x.Q).map Prod.snd) * (out ↦ a) * (out + 1 ↦ b) *
    Assn.list na x.S.nActive * Assn.list nl x.S.nIsLeaf * Assn.list ea x.S.hg.eActive *
    Assn.list inv x.S.eToH * Assn.list owner x.S.hNode
  post x args result := ⨆ (nodeQ : ℕ) (edgeQ : ℕ) (out : ℕ) (na : ℕ) (nl : ℕ) (ea : ℕ)
      (inv : ℕ) (owner : ℕ),
    ⌜args = [nodeQ, edgeQ, out, x.S.nodeNext, x.S.hg.edgeNext, na, nl, ea, inv, owner] ∧
      (result = 0 ∨ result = 1) ∧
      (result = 1 ↔ x.pair.1 < x.S.nodeNext ∧ x.S.nActive.getD x.pair.1 0 = 1 ∧
        x.S.nIsLeaf.getD x.pair.1 0 = 0 ∧ x.pair.2 ∈ x.S.torsoEdgeSet x.pair.1)⌝ *
    Assn.queue nodeQ x.cap x.hd ((x.pair :: x.Q).map Prod.fst) *
    Assn.queue edgeQ x.cap x.hd ((x.pair :: x.Q).map Prod.snd) *
    (out ↦ x.pair.1) * (out + 1 ↦ x.pair.2) *
    Assn.list na x.S.nActive * Assn.list nl x.S.nIsLeaf * Assn.list ea x.S.hg.eActive *
    Assn.list inv x.S.eToH * Assn.list owner x.S.hNode

/-- Two constant-time procedures, two loads, and call overhead cost at most
250 steps in the front-checking stage. -/
theorem connChipFrontCurrent_meets {w : ℕ} {prog : Program} {f frontP currentP : ℕ}
    (hp : prog.procs[f]? = some (connChipFrontCurrent frontP currentP))
    (hfront : Meets w prog frontP (connChipFrontSpec.withCost fun _ _ => 80))
    (hcurrent : Meets w prog currentP ((connChipCurrentSpec w).withCost fun _ _ => 100)) :
    Meets w prog f ((connChipFrontCurrentSpec w).withCost fun _ _ => 250) := by
  sep_enter x with hV hna hnl hea hinv howner hw
  sep_step from (x.cap, x.hd, x.pair, x.Q)
  sep_step
  sep_step
  sep_step from (x.G, x.S) with hbit hcurrentPair
  sep_run

end MinorDecomp
