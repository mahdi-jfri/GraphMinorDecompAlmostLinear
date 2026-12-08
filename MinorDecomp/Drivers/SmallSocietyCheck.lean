module

public import MinorDecomp.Drivers.SmallSocietyTaggedRendition
public import MinorDecomp.Drivers.SmallSocietyTaggedTransaction
public import MinorDecomp.Drivers.SmallSocietyFirstAnswer
import Mathlib.Tactic.GCongr
import MinorDecomp.Drivers.SmallSocietyDepthTest
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- A size bound for each of the three counts used in the checker. -/
def checkerSizeSociety (N : ℕ) : Society :=
  ⟨⟨N, List.replicate N (0, 0)⟩, List.replicate N 0⟩

/-- A valid list has one society vertex per vertex at most. -/
theorem Society.sites_length_le_vertices {S : Society} (hS : S.IsValid) :
    S.sites.length ≤ S.graph.n := by
  rw [← List.toFinset_card_of_nodup hS.2.1, ← Finset.card_range S.graph.n]
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_range.mpr (hS.2.2 v (List.mem_toFinset.mp hv))

/-- The credit budget of the test when it reads the two input arrays and the candidate. -/
def societyAnswerCheckCost (q : ℕ) (S : Society) (n : ℕ) : ℕ :=
  taggedRenditionCost S n (36 * q - 32) +
    (260 * q + 320 + decodedCrookedBudget n n q S.sites.length n) +
    (14 * (3 * n + 8) + 10) + 500

/-- A budget specified by the order, the graph size, and the candidate length. -/
def smallSocietyCheckTime (q N n : ℕ) : ℕ := societyAnswerCheckCost q (checkerSizeSociety N) n

/-- A uniform bound follows by increasing the graph, edge and society vertex sizes in the budget. -/
theorem societyAnswerCheckCost_le (q : ℕ) (S : Society) (n : ℕ) (hS : S.IsValid) :
    societyAnswerCheckCost q S n ≤ smallSocietyCheckTime q S.size n := by
  have hn : S.graph.n ≤ S.size := Nat.le_add_right _ _
  have hm : S.graph.edges.length ≤ S.size := Nat.le_add_left _ _
  have hs : S.sites.length ≤ S.size := (Society.sites_length_le_vertices hS).trans hn
  unfold smallSocietyCheckTime
  simp only [societyAnswerCheckCost, taggedRenditionCost, renditionArraysBudget, renditionArraysCost,
    mapCheckBudget, mapCheckSpace, renditionMapCheckCost, decodedRenditionCost, outerFaceCost,
    renditionOwnerCost, renditionCellsAndFacesCost, packedCellBudget, packedCellCost, renditionCellCost,
    cellDepthCost, cellDepthLimit, cellCheckSociety, depthTestCost, DepthTestData.limit, scanDepthRoundCost,
    decodedCrookedBudget, pathListRoundCost, segmentPairCost, checkerSizeSociety, Graph.m,
    List.length_replicate]
  gcongr
  wr_omega

/-- The candidate length can be replaced by the largest length under test. -/
theorem smallSocietyCheckTime_mono (q N : ℕ) {l n : ℕ} (h : l ≤ n) :
    smallSocietyCheckTime q N l ≤ smallSocietyCheckTime q N n := by
  have hR := renditionArraysBudget_mono (checkerSizeSociety N) (d := 36 * q - 32) h
  have hT := decodedCrookedBudget_le (k := q) (ns := (checkerSizeSociety N).sites.length) h h h
  unfold smallSocietyCheckTime societyAnswerCheckCost taggedRenditionCost
  wr_omega

/-- Fixed degree in the polynomial memory budget of the checker. -/
def smallSocietyCheckDegree : ℕ := 4

private theorem checker_scaled_bound {x : ℕ} (h : 4 ≤ x) : 100 * x ≤ x ^ 5 := by
  have hh : 4 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left h _
  rw [show x ^ 5 = x ^ 4 * x from Nat.pow_succ _ _]
  exact Nat.mul_le_mul_right x (by wr_omega)

theorem checkerSpace_scaled {q N n : ℕ} (hq : 4 ≤ q) :
    100 * (q + (N + n) + 2) ≤ smallSocietySpace smallSocietyCheckDegree q (N + n) := by
  exact checker_scaled_bound (by wr_omega)

/-- Check the two tagged alternatives. Their accepting cases are disjoint. -/
wram_def smallSocietyCheck (rendition transaction fill : ℕ) (q, a, n, b, outLen, h) {
  cap := mem[a]
  m := mem[a + 1]
  ea := a + 2
  siteHeader := ea + (m + m)
  ns := mem[siteHeader]
  sites := siteHeader + 1
  goodR := rendition(ea, m, cap, sites, ns, b, outLen, 36 * q - 32, h)
  dim := 3 * outLen + 8
  cleared := fill(h, dim, 0)
  goodT := transaction(ea, m, cap, sites, ns, b, outLen, q, h, 1)
  return goodR + goodT
}

private theorem society_input_layout (a : ℕ) (S : Society) :
    Assn.list a S.encode =
      (a ↦ S.graph.n) * ((a + 1) ↦ S.graph.m) *
      Assn.list (a + 2) (edgeCells S.graph.edges) *
      ((a + 2 + (S.graph.m + S.graph.m)) ↦ S.sites.length) *
      Assn.list (a + 2 + (S.graph.m + S.graph.m) + 1) S.sites := by
  have hl : (edgeCells S.graph.edges).length = S.graph.m + S.graph.m := length_edgeCells _
  change Assn.list a (S.graph.n :: S.graph.m :: (edgeCells S.graph.edges ++
    S.sites.length :: S.sites)) = _
  simp only [Assn.list_cons, Assn.list_append, hl]
  rw [show a + 1 + 1 = a + 2 by wr_omega]
  ac_rfl

private theorem society_input_length (S : Society) :
    S.encode.length = S.graph.m + S.graph.m + S.sites.length + 3 := by
  change (S.graph.n :: S.graph.m :: (edgeCells S.graph.edges ++ S.sites.length :: S.sites)).length = _
  have he : (edgeCells S.graph.edges).length = S.graph.m + S.graph.m := length_edgeCells _
  simp only [List.length_cons, List.length_append, he]
  wr_omega

private theorem checker_block_split (h n k : ℕ) (hk : k ≤ n) :
    Assn.block h n = Assn.block h k * Assn.block (h + k) (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  exact Assn.block_add _ _ _

private theorem checker_result {S : Society} {q : ℕ} {out : List ℕ} {r t : ℕ}
    (hr : r ≤ 1) (ht : t ≤ 1)
    (hR : r = 1 ↔ taggedRenditionOK S out (36 * q - 32))
    (hT : t = 1 ↔ ∃ T : Transaction, T.IsTransaction S ∧ ((1 : ℕ) ≠ 0 → T.IsCrooked S.sites) ∧
      T.paths.length = q ∧ out = 0 :: T.encode) :
    r + t ≤ 1 ∧ (r + t = 1 ↔ IsSocietyAnswer q S out) := by
  have hex : ¬ (r = 1 ∧ t = 1) := by
    rintro ⟨h, h'⟩
    obtain ⟨R, _, _, _, hu⟩ := hR.mp h
    obtain ⟨T, _, _, _, hv⟩ := hT.mp h'
    exact Nat.zero_ne_one (List.cons.inj (hv.symm.trans hu)).1
  have htag : r + t = 1 ↔ t = 1 ∨ r = 1 := by wr_omega
  refine ⟨by wr_omega, htag.trans ?_⟩
  rw [hR, hT]
  simp [IsSocietyAnswer, taggedRenditionOK]

set_option maxHeartbeats 350000 in
/-- The checker returns one exactly for an answer to Theorem 2.2. -/
theorem smallSocietyCheck_meets {w : ℕ} {p : Program} {f rendition transaction fill : ℕ}
    (hp : p.procs[f]? = some (smallSocietyCheck rendition transaction fill))
    (hRendition : Meets w p rendition (checkedTaggedRenditionSpec w))
    (hTransaction : Meets w p transaction (checkedTaggedCrookedSpec w))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill) :
    Meets w p f (smallSocietyCheckSpec w smallSocietyCheckDegree smallSocietyCheckTime) := by
  have hClear := fill_meets (w := w) hFill
  sep_enter ⟨q, S, out⟩ with hq hS ha hb hh
  let l := out.length
  let N := S.size
  let space := smallSocietySpace smallSocietyCheckDegree q (N + l)
  let width := q + (N + l) + 2
  have hspace : 100 * width ≤ space := checkerSpace_scaled hq
  have hwork : h + space < 2 ^ w := hh
  have hN : N = S.graph.n + S.graph.m := rfl
  have hsites := Society.sites_length_le_vertices hS
  have hcap : S.graph.n < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hd : 36 * q - 32 + 1 < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hprodFit : 36 * q < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hSitesFit : S.sites.length + S.sites.length + 1 < 2 ^ w := by
    dsimp only [width] at hspace
    wr_omega
  have hRSpace : taggedRenditionSpace S l ≤ space := by
    unfold taggedRenditionSpace mapCheckSpace cellDepthSpace cellDepthLimit
    dsimp only [width] at hspace
    wr_omega
  have hFitR : h + taggedRenditionSpace S out.length < 2 ^ w :=
    lt_of_le_of_lt (Nat.add_le_add_left hRSpace h) hwork
  have htSpace : 3 * l + 8 ≤ space := by dsimp only [width] at hspace; wr_omega
  have hWord : 32 < 2 ^ w := by dsimp only [width] at hspace; wr_omega
  have hnd := hS.2.1
  have hinLen := society_input_length S
  have hrSplit := checker_block_split h space (taggedRenditionSpace S l) hRSpace
  have htSplit := checker_block_split h space (3 * l + 8) htSpace
  have hCost : (societyAnswerCheckCost q S l : ℤ) ≤ smallSocietyCheckTime q S.size out.length := by
    exact_mod_cast societyAnswerCheckCost_le q S l hS
  simp only [societyAnswerCheckCost, Nat.cast_add] at hCost
  sep_apply society_input_layout a S
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply hrSplit
  sep_step from (S, out, 36 * q - 32)
  sep_apply hrSplit.symm
  sep_step
  sep_apply htSplit
  sep_apply (show Assn.block h (3 * l + 8) = ⨆ ys : List ℕ,
    ⌜ys.length = 3 * l + 8⌝ * Assn.list h ys from rfl)
  have hy : ys.length = 3 * l + 8 := by assumption
  sep_step from (ys, 0)
  sep_apply congrArg (fun len => Assn.list h (List.replicate len 0)) hy
  sep_apply taggedScratch_of_zeros h l
  sep_step from (q, S, out, (1 : ℕ))
  have hCorrect := checker_result (q := q) (S := S) (out := out)
    (r := goodR) (t := goodT) (by assumption) (by assumption) (by assumption) (by assumption)
  sep_apply htSplit.symm
  sep_apply (society_input_layout a S).symm
  simp only [Nat.cast_add, hy]
  sep_run
  dsimp only [l] at hCost ⊢
  norm_num only [Nat.cast_ofNat] at hCost ⊢
  wr_linarith only [hCost]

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
