module

public import MinorDecomp.Drivers.SmallSocietyCheck
public import MinorDecomp.Drivers.SmallSocietyFirstAnswer
import WordRAM.Sep.Tactic

/-!
# The candidate test used by the exhaustive society search

The fixed context holds the society, its order, and the bounds and
addresses needed to run the same checker on every candidate.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep

structure SmallCandidateData where
  order : ℕ
  society : Society
  input : ℕ
  scratch : ℕ
  limit : ℕ

def SmallCandidateData.fields (x : SmallCandidateData) : List ℕ :=
  [x.order, x.input, x.society.encode.length, x.scratch, x.limit]

def SmallCandidateData.workspace (x : SmallCandidateData) : ℕ :=
  smallSocietySpace smallSocietyCheckDegree x.order (x.society.size + x.limit)

def smallCandidateFrame (w : ℕ) (x : SmallCandidateData) (info : ℕ) : Assn :=
  ⌜4 ≤ x.order ∧ x.society.IsValid ∧ info + 5 < 2 ^ w ∧ x.input + x.society.encode.length < 2 ^ w ∧
    x.scratch + x.workspace < 2 ^ w⌝ *
  Assn.list info x.fields * Assn.list x.input x.society.encode * Assn.block x.scratch x.workspace

def smallCandidateAnswer (x : SmallCandidateData) (ws : List ℕ) : Prop :=
  ws.length ≤ x.limit ∧ IsSocietyAnswer x.order x.society ws

def smallCandidateCost (x : SmallCandidateData) : ℕ :=
  smallSocietyCheckTime x.order x.society.size x.limit + 200

/-- Pass the candidate length and the fixed input to the society answer checker. -/
wram_def checkSmallCandidate (check : ℕ) (info, b, n) {
  q := mem[info]
  a := mem[info + 1]
  nIn := mem[info + 2]
  h := mem[info + 3]
  lim := mem[info + 4]
  if lim < n { return 0 }
  good := check(q, a, nIn, b, n, h)
  return good
}

private theorem smallCandidate_context (info : ℕ) (x : SmallCandidateData) :
    Assn.list info x.fields =
      (info ↦ x.order) * ((info + 1) ↦ x.input) * ((info + 2) ↦ x.society.encode.length) *
      ((info + 3) ↦ x.scratch) * ((info + 4) ↦ x.limit) := by
  simp only [SmallCandidateData.fields, Assn.list_cons, Assn.list_nil, mul_one]
  rw [show info + 1 + 1 = info + 2 by wr_omega, show info + 2 + 1 = info + 3 by wr_omega,
    show info + 3 + 1 = info + 4 by wr_omega]
  ac_rfl

private theorem smallCandidate_block_split (h l n : ℕ) (hn : n ≤ l) :
    Assn.block h l = Assn.block h n * Assn.block (h + n) (l - n) := by
  conv_lhs => rw [← Nat.add_sub_of_le hn]
  exact Assn.block_add _ _ _

/-- The candidate checker preserves the whole fixed context and the maximum scratch block. -/
theorem checkSmallCandidate_meets {w : ℕ} {p : Program} {f check : ℕ}
    (hp : p.procs[f]? = some (checkSmallCandidate check))
    (hCheck : Meets w p check (smallSocietyCheckSpec w smallSocietyCheckDegree smallSocietyCheckTime)) :
    Meets w p f (depthCandidateSpec w (smallCandidateFrame w) smallCandidateAnswer
      (fun x _ => smallCandidateCost x)) := by
  sep_enter ⟨x, info, ws⟩ with hb
  sep_apply (show smallCandidateFrame w x info =
    ⌜4 ≤ x.order ∧ x.society.IsValid ∧ info + 5 < 2 ^ w ∧
      x.input + x.society.encode.length < 2 ^ w ∧ x.scratch + x.workspace < 2 ^ w⌝ *
    Assn.list info x.fields * Assn.list x.input x.society.encode *
    Assn.block x.scratch x.workspace from rfl)
  have hFrame : Assn.list info x.fields * Assn.list x.input x.society.encode *
      Assn.block x.scratch x.workspace ≤ smallCandidateFrame w x info := by
    unfold smallCandidateFrame
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨by assumption, by assumption, by assumption,
      by assumption, by assumption⟩ le_rfl
  simp only [smallCandidateCost]
  sep_apply smallCandidate_context info x
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (smallCandidate_context info x).symm
  sep_step
  · have hBad : (0 : ℕ) = 1 ↔ smallCandidateAnswer x ws := by
      unfold smallCandidateAnswer
      wr_omega
    sep_apply hFrame
    sep_run
  · have hLen : ws.length ≤ x.limit := by wr_omega
    let used := smallSocietySpace smallSocietyCheckDegree x.order (x.society.size + ws.length)
    have hu : used ≤ x.workspace := by
      unfold used SmallCandidateData.workspace smallSocietySpace
      exact Nat.pow_le_pow_left (by wr_omega) _
    have hfit : x.scratch + used < 2 ^ w :=
      lt_of_le_of_lt (Nat.add_le_add_left hu _) (by assumption)
    have hsplit := smallCandidate_block_split x.scratch x.workspace used hu
    have hcost : (smallSocietyCheckTime x.order x.society.size ws.length : ℤ) ≤
        smallSocietyCheckTime x.order x.society.size x.limit := by
      exact_mod_cast smallSocietyCheckTime_mono x.order x.society.size hLen
    sep_step
    sep_apply hsplit
    sep_step from (x.order, x.society, ws)
    have hGood : good = 1 ↔ IsSocietyAnswer x.order x.society ws := by assumption
    have hAnswer : good = 1 ↔ smallCandidateAnswer x ws := hGood.trans
      ⟨fun hh => ⟨hLen, hh⟩, And.right⟩
    sep_apply hsplit.symm
    sep_apply hFrame
    simp only [Nat.cast_add]
    sep_run

end MinorDecomp
