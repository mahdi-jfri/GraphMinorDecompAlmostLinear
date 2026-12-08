module

public import MinorDecomp.Drivers.SmallSocietySearchTime
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# The small society fallback

Allocate a candidate buffer, a checker context and a reusable workspace.
Search the bounded strings and publish the first accepted encoding.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- Write the five-word context block for the candidate checker. -/
wram_def writeSmallSearchContext (info, q, a, n, sh, lim) {
  mem[info] := q
  mem[info + 1] := a
  mem[info + 2] := n
  mem[info + 3] := sh
  mem[info + 4] := lim
  return 0
}

def writeSmallSearchContextSpec (w : ℕ) : Spec SmallCandidateData where
  pre := fun x args => ⨆ info : ℕ,
    ⌜args = [info, x.order, x.input, x.society.encode.length, x.scratch, x.limit] ∧
      info + 5 < 2 ^ w⌝ *
    Assn.free info 5 * $ 60
  post := fun x args r => ⨆ info : ℕ,
    ⌜args = [info, x.order, x.input, x.society.encode.length, x.scratch, x.limit] ∧ r = 0⌝ *
    Assn.list info x.fields

private theorem searchInfoZeros (info : ℕ) :
    Assn.free info 5 = (info ↦ 0) * ((info + 1) ↦ 0) * ((info + 2) ↦ 0) *
      ((info + 3) ↦ 0) * ((info + 4) ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]
  rw [show info + 1 + 1 = info + 2 by wr_omega, show info + 2 + 1 = info + 3 by wr_omega,
    show info + 3 + 1 = info + 4 by wr_omega]
  ac_rfl

private theorem searchInfoWords (info : ℕ) (x : SmallCandidateData) :
    (info ↦ x.order) * ((info + 1) ↦ x.input) * ((info + 2) ↦ x.society.encode.length) *
      ((info + 3) ↦ x.scratch) * ((info + 4) ↦ x.limit) = Assn.list info x.fields := by
  simp only [SmallCandidateData.fields, Assn.list_cons, Assn.list_nil, mul_one]
  rw [show info + 1 + 1 = info + 2 by wr_omega, show info + 2 + 1 = info + 3 by wr_omega,
    show info + 3 + 1 = info + 4 by wr_omega]
  ac_rfl

theorem writeSmallSearchContext_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some writeSmallSearchContext) :
    Meets w p f (writeSmallSearchContextSpec w) := by
  sep_enter x with hfit
  sep_apply searchInfoZeros info
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply searchInfoWords info x
  sep_run

/-- Compute the end address `sh + (q + (size + lim) + 2) ^ 5` of the checker workspace. -/
wram_def smallSearchEnd (sh, q, size, lim) {
  t := q + (size + lim) + 2
  t2 := t * t
  t4 := t2 * t2
  res := sh + t4 * t
  return res
}

def smallSearchEndSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun (sh, q, size, lim) args =>
    ⌜args = [sh, q, size, lim] ∧ sh + (q + (size + lim) + 2) ^ 5 < 2 ^ w⌝ * $ 60
  post := fun (sh, q, size, lim) args v =>
    ⌜args = [sh, q, size, lim] ∧ v = sh + (q + (size + lim) + 2) ^ 5⌝

theorem smallSearchEnd_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some smallSearchEnd) :
    Meets w p f (smallSearchEndSpec w) := by
  sep_enter ⟨sh, q, size, lim⟩ with hfit
  let t := q + (size + lim) + 2
  have ht1 : 1 ≤ t := by dsimp [t]; wr_omega
  have h1 : t < 2 ^ w :=
    lt_of_le_of_lt (Nat.le_self_pow (by decide : 5 ≠ 0) t) (by dsimp [t]; wr_omega)
  have h2 : t * t < 2 ^ w := by
    rw [← pow_two]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right ht1 (by decide : 2 ≤ 5)) (by dsimp [t]; wr_omega)
  have h4eq : t * t * (t * t) = t ^ 4 := by ring
  have h4 : t * t * (t * t) < 2 ^ w := by
    rw [h4eq]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right ht1 (by decide : 4 ≤ 5)) (by dsimp [t]; wr_omega)
  have h5eq : t * t * (t * t) * t = t ^ 5 := by ring
  sep_step
  sep_step
  sep_step
  sep_step
  · sep_run
    rw [hres, ht4, ht_1]
    dsimp only [t] at h5eq; rw [h5eq]
  · rw [ht4, ht_1]; dsimp only [t] at h5eq; rw [h5eq]; wr_omega
  · rw [ht4, ht_1]; dsimp only [t] at h5eq; rw [h5eq]; exact hfit

/-- The entry procedure keeps the first accepted candidate in the output buffer. -/
wram_def smallSocietySearch (writeCtx scan calcEnd : ℕ) (q, a, n, h) {
  cap := mem[a]
  m := mem[a + 1]
  size := cap + m
  lim := 200 * (size + 2)
  buf := h + 2
  info := buf + lim
  sh := info + 5
  u := writeCtx(info, q, a, n, sh, lim)
  found := scan(info, buf, lim, lim + 1)
  if found == 0 { return h }
  mem[h] := buf
  mem[h + 1] := found - 1
  outEnd := calcEnd(sh, q, size, lim)
  return outEnd
}

private theorem searchFreeLayout (h L W space r : ℕ) (hs : 2 + L + 5 + W ≤ space) :
    Assn.free h (space + r) =
      (h ↦ 0) * ((h + 1) ↦ 0) * Assn.free (h + 2) L *
      Assn.free (h + 2 + L) 5 * Assn.free (h + 2 + L + 5) W *
      Assn.free (h + 2 + L + 5 + W) r *
      Assn.free (h + 2 + L + 5 + W + r) (space - (2 + L + 5 + W)) := by
  conv_lhs =>
    rw [show space + r = 2 + L + 5 + W + r + (space - (2 + L + 5 + W)) by wr_omega,
      Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
      show Assn.free h 2 = (h ↦ 0) * ((h + 1) ↦ 0) by simp [Assn.free, Assn.list_cons]]
  simp only [Nat.add_assoc]

private theorem searchPostTail (b L W n : ℕ) (hn : n ≤ L) :
    Assn.block (b + n) (L - n) * Assn.block (b + L) 5 * Assn.block (b + L + 5) W =
      Assn.block (b + n) (b + L + 5 + W - (b + n)) := by
  rw [show b + L + 5 + W - (b + n) = L - n + 5 + W by wr_omega,
    Assn.block_add, Assn.block_add, show b + n + (L - n) = b + L by wr_omega,
    show b + n + (L - n + 5) = b + L + 5 by wr_omega]

/-- A bounded answer is sufficient for the exhaustive search to meet its entry specification. -/
theorem smallSocietySearch_meets {w : ℕ} {p : Program} {f writeCtx scan calcEnd : ℕ}
    (hp : p.procs[f]? = some (smallSocietySearch writeCtx scan calcEnd))
    (hCtx : Meets w p writeCtx (writeSmallSearchContextSpec w))
    (hScan : Meets w p scan (scanFirstAnswerSpec w (smallCandidateFrame w)
      smallCandidateAnswer smallCandidateCost))
    (hEnd : Meets w p calcEnd (smallSearchEndSpec w))
    (hBounded : ∀ q (S : Society), 4 ≤ q → S.IsValid → ∃ out : List ℕ,
      IsSocietyAnswer q S out ∧ out.length ≤ smallSocietyWordBound S.size ∧
      ∀ i ∈ out, i ≤ smallSocietyWordBound S.size) :
    Meets w p f (smallSocietySpec w smallSocietySearchDegree smallSocietySearchTime) := by
  sep_enter ⟨q, S, r⟩ with hq hS ha hh
  have hTime : smallSocietySearchTime q S.size =
      scanFirstAnswerCost (smallCandidateCost ⟨q, S, a, h + 2 + smallSocietyWordBound S.size + 5,
        smallSocietyWordBound S.size⟩) (smallSocietyWordBound S.size)
        (smallSocietyWordBound S.size + 1) + 1000 := rfl
  rw [hTime]
  generalize hSpaceEq : smallSocietySpace smallSocietySearchDegree q S.size = space at *
  generalize hTimeEq : scanFirstAnswerCost (smallCandidateCost
      ⟨q, S, a, h + 2 + smallSocietyWordBound S.size + 5, smallSocietyWordBound S.size⟩)
      (smallSocietyWordBound S.size) (smallSocietyWordBound S.size + 1) = budget
  let L := smallSocietyWordBound S.size
  let b := h + 2
  let info := b + L
  let sh := info + 5
  let x : SmallCandidateData := ⟨q, S, a, sh, L⟩
  let W := x.workspace
  have hHeader : Assn.list a S.encode =
      (a ↦ S.graph.n) * ((a + 1) ↦ S.graph.m) *
        Assn.list (a + 2) (edgeCells S.graph.edges ++ encList S.sites) := by
    change Assn.list a (S.graph.n :: S.graph.m :: (edgeCells S.graph.edges ++ encList S.sites)) = _
    simp only [Assn.list_cons]
    rw [show a + 1 + 1 = a + 2 by wr_omega, mul_assoc]
  have hSize : S.graph.n + S.graph.m = S.size := rfl
  have hUsed : 2 + L + 5 + W ≤ space := hSpaceEq ▸ smallSocietySearchUsed_le hq
  have hHeap : h + space + r < 2 ^ w := by simpa only [Nat.add_assoc] using hh
  have hOut : sh + W ≤ h + space := by dsimp only [sh, info, b]; wr_omega
  have hFit : sh + W < 2 ^ w := by wr_omega
  have hLenFit : b + L + 1 < 2 ^ w := by dsimp only [sh, info] at hFit; wr_omega
  have hLim : 200 * (S.size + 2) = L := rfl
  have hw : 1 < 2 ^ w := by dsimp only [b] at hLenFit; wr_omega
  have hInfoFit : info + 5 < 2 ^ w := by dsimp only [sh] at hFit; wr_omega
  have hWord : 200 < 2 ^ w := by
    have hl : 400 ≤ L := by unfold L smallSocietyWordBound; wr_omega
    wr_omega
  have hEnv : Assn.list info x.fields * Assn.list a S.encode * Assn.block sh W ≤
      smallCandidateFrame w x info := by
    unfold smallCandidateFrame
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨hq, hS, hInfoFit, ha, hFit⟩ le_rfl
  have hFoundWitness := hBounded q S hq hS
  sep_apply hHeader
  sep_step
  sep_step
  sep_apply hHeader.symm
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply searchFreeLayout h L W space r hUsed
  sep_apply Assn.free_le_block b L
  sep_apply Assn.free_le_block sh W
  sep_step from x with _
  sep_apply hEnv
  rw [show ((budget + 1000 : ℕ) : ℤ) = (budget : ℤ) + 1000 by push_cast; ring]
  rw [← hTimeEq]
  sep_step from (x, info, L, L + 1)
  rw [hTimeEq]
  have hLen : ws.length ≤ L := by assumption
  have hNone : found = 0 ↔ ∀ ys : List ℕ, ys.length ≤ L →
      (∀ v ∈ ys, v < L + 1) → ¬ smallCandidateAnswer x ys := by assumption
  have hBest : found ≠ 0 → found = ws.length + 1 ∧
      firstBoundedCandidate (smallCandidateAnswer x) (L + 1) ws := by assumption
  have hHit : found ≠ 0 := by
    intro hh'
    obtain ⟨ys, hA, hL, hword⟩ := hFoundWitness
    exact (hNone.mp hh' ys hL (fun v hv => Nat.lt_succ_of_le (hword v hv))) ⟨hL, hA⟩
  have hAnswer : IsSocietyAnswer q S ws := (hBest hHit).2.1.2.1.2
  have hFoundEq := (hBest hHit).1
  sep_apply (show smallCandidateFrame w x info =
    ⌜4 ≤ x.order ∧ x.society.IsValid ∧ info + 5 < 2 ^ w ∧
      x.input + x.society.encode.length < 2 ^ w ∧
      x.scratch + x.workspace < 2 ^ w⌝ *
    Assn.list info x.fields * Assn.list a S.encode * Assn.block sh W from rfl)
  sep_apply Assn.list_le_block (a := info) (show x.fields.length = 5 from rfl)
  sep_apply searchPostTail b L W ws.length hLen
  have hDrop : Assn.free (h + 2 + L + 5 + W + r) (space - (2 + L + 5 + W)) ≤ Assn.gc :=
    Assn.noDebt_free _ _
  have hEndFit : sh + (q + (S.size + L) + 2) ^ 5 < 2 ^ w := hFit
  clear hCtx hScan hBounded hFoundWitness hNone hBest hHeader hEnv hTime hTimeEq
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step from (sh, q, S.size, L)
  have hEndW : outEnd = sh + W := by assumption
  have hLenEq : found - 1 = ws.length := by wr_omega
  rw [hLenEq]
  sep_apply hDrop
  clear hEnd hEndFit
  sep_step
  all_goals first
    | wr_omega
    | (dsimp only [x, sh, info, b]; wr_omega)
    | (simp only [Nat.sub_self, Assn.block_zero]; sep_entail)

end MinorDecomp
