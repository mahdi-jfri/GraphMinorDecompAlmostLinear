module

public import MinorDecomp.Drivers.SmallSocietyDepthSearch
public import MinorDecomp.Drivers.SmallSocietyTaggedTransaction
public import MinorDecomp.Drivers.SmallSocietyVortex
import MinorDecomp.Drivers.SmallSocietyBounds
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Testing one candidate for excessive vortex depth

Every candidate is checked as an ordinary transaction of order one more
than the depth bound. The same scratch space is cleared and reused.
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std

/-- A depth check keeps the graph and terminals, their addresses, the target order,
and the workspace bound fixed throughout the enumeration. -/
structure DepthTestData where
  society : Society
  edgesAddr : ℕ
  portsAddr : ℕ
  order : ℕ
  scratch : ℕ

/-- Candidate lengths never exceed the bound from disjointness of the paths. -/
def DepthTestData.limit (x : DepthTestData) : ℕ := 4 * x.society.graph.n + 2

/-- The context record used by the candidate checker. -/
def DepthTestData.fields (x : DepthTestData) : List ℕ :=
  [x.edgesAddr, x.society.graph.m, x.society.graph.n,
    x.portsAddr, x.society.sites.length, x.order, x.scratch]

/-- Read-only input arrays and the scratch block shared by all candidates. -/
def depthTestFrame (w : ℕ) (x : DepthTestData) (info : ℕ) : Assn :=
  ⌜info + 7 < 2 ^ w ∧ x.edgesAddr + x.society.graph.m + x.society.graph.m < 2 ^ w ∧
    x.portsAddr + x.society.sites.length < 2 ^ w ∧
    x.scratch + 3 * x.limit + 8 < 2 ^ w ∧
    x.society.sites.length + x.society.sites.length + 1 < 2 ^ w ∧ x.society.sites.Nodup⌝ *
  Assn.list info x.fields * Assn.list x.edgesAddr (edgeCells x.society.graph.edges) *
  Assn.list x.portsAddr x.society.sites * Assn.block x.scratch (3 * x.limit + 8)

/-- The existence test concerns ordinary transactions, including noncrooked ones. -/
def depthTestAccept (x : DepthTestData) (ws : List ℕ) : Prop :=
  ws.length ≤ x.limit ∧ ∃ T : Transaction, T.IsTransaction x.society ∧ T.paths.length = x.order ∧ ws = 0 :: T.encode

/-- Cost per candidate, including clearing its workspace. -/
def depthTestCost (x : DepthTestData) : ℕ :=
  260 * x.order + 320 +
    decodedCrookedBudget x.limit x.limit x.order x.society.sites.length x.limit +
    14 * (3 * x.limit + 8) + 150

/-- Read the context, clear scratch, and run the ordinary transaction checker. -/
wram_def checkDepthCandidate (fill tagged : ℕ) (info, a, n) {
  ea := mem[info]
  m := mem[info + 1]
  cap := mem[info + 2]
  ports := mem[info + 3]
  cnt := mem[info + 4]
  order := mem[info + 5]
  scratch := mem[info + 6]
  if cap * 4 + 2 < n { return 0 }
  ignored := fill(scratch, 3 * n + 8, 0)
  good := tagged(ea, m, cap, ports, cnt, a, n, order, scratch, 0)
  return good
}

theorem depthTest_context_layout (i : ℕ) (x : DepthTestData) :
    Assn.list i x.fields =
      (i ↦ x.edgesAddr) * ((i + 1) ↦ x.society.graph.m) *
      ((i + 2) ↦ x.society.graph.n) * ((i + 3) ↦ x.portsAddr) *
      ((i + 4) ↦ x.society.sites.length) * ((i + 5) ↦ x.order) *
      ((i + 6) ↦ x.scratch) := by
  simp only [DepthTestData.fields, Assn.list_cons, Assn.list_nil, mul_one]
  have h2 : i + 1 + 1 = i + 2 := by wr_omega
  have h3 : i + 2 + 1 = i + 3 := by wr_omega
  have h4 : i + 3 + 1 = i + 4 := by wr_omega
  have h5 : i + 4 + 1 = i + 5 := by wr_omega
  have h6 : i + 5 + 1 = i + 6 := by wr_omega
  rw [h2, h3, h4, h5, h6]
  ac_rfl

theorem taggedScratch_of_zeros (h n : ℕ) :
    Assn.list h (List.replicate (3 * n + 8) 0) ≤ taggedCrookedScratch h n := by
  rw [show 3 * n + 8 = n + (n + (n + (4 + 4))) by wr_omega,
    List.replicate_add, List.replicate_add n, List.replicate_add n, List.replicate_add 4]
  simp only [taggedCrookedScratch, Assn.list_append, List.length_replicate, mul_assoc]
  exact Assn.mul_le_mul_of_le (Assn.free_le_block _ _) (Assn.mul_le_mul_of_le (Assn.free_le_block _ _) le_rfl)

private theorem block_split_le {a n k : ℕ} (hk : k ≤ n) :
    Assn.block a n = Assn.block a k * Assn.block (a + k) (n - k) := by
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  exact Assn.block_add _ _ _

/-- The callback can be used by the bounded enumeration with reusable memory. -/
theorem checkDepthCandidate_meets {w : ℕ} {p : Program} {f fill tagged : ℕ}
    (hp : p.procs[f]? = some (checkDepthCandidate fill tagged))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hTagged : Meets w p tagged (checkedTaggedCrookedSpec w)) :
    Meets w p f (depthCandidateSpec w (depthTestFrame w) depthTestAccept (fun x _ => depthTestCost x)) := by
  have hcFill := fill_meets (w := w) hFill
  sep_enter ⟨x, info, ws⟩ with ha
  sep_apply (show depthTestFrame w x info =
    ⌜info + 7 < 2 ^ w ∧ x.edgesAddr + x.society.graph.m + x.society.graph.m < 2 ^ w ∧
      x.portsAddr + x.society.sites.length < 2 ^ w ∧ x.scratch + 3 * x.limit + 8 < 2 ^ w ∧
      x.society.sites.length + x.society.sites.length + 1 < 2 ^ w ∧ x.society.sites.Nodup⌝ *
    Assn.list info x.fields * Assn.list x.edgesAddr (edgeCells x.society.graph.edges) *
    Assn.list x.portsAddr x.society.sites * Assn.block x.scratch (3 * x.limit + 8) from rfl)
  have hctx : info + 7 < 2 ^ w := by solve_by_elim
  have hScratch : x.scratch + 3 * x.limit + 8 < 2 ^ w := by solve_by_elim
  have hw : 1 < 2 ^ w := by wr_omega
  have hLimit : x.limit < 2 ^ w := by wr_omega
  have heq : x.society.graph.n * 4 + 2 = x.limit := by simp [DepthTestData.limit, Nat.mul_comm]
  simp only [depthTestCost]
  sep_apply depthTest_context_layout info x
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_step
  sep_apply (depthTest_context_layout info x).symm
  have hFrame : Assn.list info x.fields * Assn.list x.edgesAddr (edgeCells x.society.graph.edges) *
      Assn.list x.portsAddr x.society.sites * Assn.block x.scratch (3 * x.limit + 8) ≤
        depthTestFrame w x info := by
    unfold depthTestFrame
    simp only [mul_assoc]
    exact Assn.le_pure_mul ⟨by assumption, by assumption, by assumption, by assumption, by assumption, by assumption⟩ le_rfl
  sep_step
  · sep_apply hFrame
    sep_run
    simp [depthTestAccept, show ¬ ws.length ≤ x.limit by wr_omega]
  · have hLen : ws.length ≤ x.limit := by wr_omega
    have hFit : x.scratch + (3 * ws.length + 8) < 2 ^ w := by wr_omega
    have hs := block_split_le (a := x.scratch) (n := 3 * x.limit + 8) (k := 3 * ws.length + 8) (by wr_omega)
    sep_apply hs
    sep_apply (show Assn.block x.scratch (3 * ws.length + 8) = ⨆ ys : List ℕ,
      ⌜ys.length = 3 * ws.length + 8⌝ * Assn.list x.scratch ys from rfl)
    have hy : ys.length = 3 * ws.length + 8 := by assumption
    sep_step
    sep_step from (ys, 0)
    sep_apply congrArg (fun k => Assn.list x.scratch (List.replicate k 0)) hy
    sep_apply taggedScratch_of_zeros x.scratch ws.length
    have hBudget : (decodedCrookedBudget ws.length ws.length x.order x.society.sites.length ws.length : ℤ) ≤
        decodedCrookedBudget x.limit x.limit x.order x.society.sites.length x.limit := by
      exact_mod_cast decodedCrookedBudget_le (k := x.order) (ns := x.society.sites.length) hLen hLen hLen
    sep_step from (x.order, x.society, ws, (0 : ℕ))
    have hGood : good = 1 ↔ ∃ T : Transaction, T.IsTransaction x.society ∧
        ((0 : ℕ) ≠ 0 → T.IsCrooked x.society.sites) ∧
        T.paths.length = x.order ∧ ws = 0 :: T.encode := by assumption
    sep_apply hs.symm
    sep_apply hFrame
    sep_run
    simpa [depthTestAccept, hLen] using hGood

/-- Connect the depth scan to its concrete transaction checker and the digit step. -/
theorem vortexWordScan_meets {w : ℕ} {p : Program} {f fill scan test increment tagged : ℕ}
    (hf : p.procs[f]? = some (scanDepthLengths fill scan))
    (hs : p.procs[scan]? = some (scanDepthCandidates test increment))
    (ht : p.procs[test]? = some (checkDepthCandidate fill tagged))
    (hFill : p.procs[fill]? = some WordRAM.Std.fill)
    (hInc : Meets w p increment (advanceDigitArraySpec w))
    (hTagged : Meets w p tagged (checkedTaggedCrookedSpec w)) :
    Meets w p f (scanDepthLengthsSpec w (depthTestFrame w) depthTestAccept depthTestCost) :=
  scanDepthLengths_meets hf hFill
    (scanDepthCandidates_meets hs (checkDepthCandidate_meets ht hFill hTagged) hInc)

/-- A bounded scan with these parameters finds a word string exactly when the
transaction depth of the cell is greater than the requested bound. -/
theorem vortexScan_bounds_iff {G : Graph} {c : Cell} {x : DepthTestData} {d : ℕ}
    (hS : x.society = cellCheckSociety G c) (hOrder : x.order = d + 1)
    (hv : ∀ v ∈ c.verts, v < G.n)
    (he : ∀ j ∈ c.edges, ∃ hj : j < G.m,
      (G.edge ⟨j, hj⟩).1 ∈ c.verts ∧ (G.edge ⟨j, hj⟩).2 ∈ c.verts) :
    (∃ ws : List ℕ, ws.length ≤ x.limit ∧ (∀ v ∈ ws, v < 4 * G.n + G.m + 3) ∧
      depthTestAccept x ws) ↔
      ∃ T : Transaction, T.IsTransactionIn G {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports ∧
        d < T.paths.length := by
  have hLim : x.limit = 4 * G.n + 2 := by rw [DepthTestData.limit, hS]; rfl
  constructor
  · rintro ⟨ws, _, _, _, T, hT, hlen, _⟩
    rw [hS, cellCheckSociety_isTransaction_iff hv he] at hT
    exact ⟨T, hT, by wr_omega⟩
  · rintro ⟨T, hT, hlen⟩
    let U : Transaction := ⟨T.paths.take (d + 1)⟩
    have hU : U.IsTransactionIn G {v | v ∈ c.verts} {j | j ∈ c.edges} c.ports :=
      T.isTransactionIn_take hT _
    have huLen : U.paths.length = x.order := by
      change (T.paths.take (d + 1)).length = x.order
      rw [List.length_take, Nat.min_eq_left (by wr_omega), hOrder]
    have hwLen : (0 :: U.encode).length ≤ x.limit :=
      hLim ▸ U.tagged_encode_length_le hU hv
    refine ⟨0 :: U.encode, hwLen, ?_, hwLen, U, ?_, huLen, rfl⟩
    · intro v hm
      have hword := U.tagged_encode_words_le hU hv hm
      wr_omega
    · rw [hS, cellCheckSociety_isTransaction_iff hv he]
      exact hU

end MinorDecomp
