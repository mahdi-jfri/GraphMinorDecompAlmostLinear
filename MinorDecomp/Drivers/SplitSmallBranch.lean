module

public import MinorDecomp.Drivers.SplitLargeStage1
public import MinorDecomp.Drivers.SplitLargeStage2B
public import MinorDecomp.Drivers.SplitSmallBag
import WordRAM.Sep.Tactic
import WordRAM.Syntax
import MinorDecomp.Wram.FastArithHook

/-!
# Budget parameters, monotonicity helpers, and small-bag branch (`SplitSmallBranch`)

Defines the budget parameter bundle `SplitBudgetParams`, the top-level time/space budget
`splitMainBudget`, pure monotonicity helpers for the Lemma 6.1 / Lemma 7.1 / torso capacities,
and the small-bag branch wrapper `splitSmallBranch` (handling `|B| ≤ R`).
-/

@[expose] public section

namespace MinorDecomp

open WordRAM WordRAM.Sep WordRAM.Std Wram
open scoped BigOperators

/-! ## 1. Budget parameters and `splitMainBudget` -/

/-- Parameter bundle defining the exact time and space budget `splitMainBudget` of `splitMain`. -/
structure SplitBudgetParams where
  K_cent : ℕ
  K_tb : ℕ
  K_we : ℕ
  K_41 : ℕ
  K_hc : ℕ
  K_51 : ℕ
  σ : List ℕ → ℕ
  Q : List ℕ → ℕ
  C_lean : ℕ → ℕ
  C'_lean : ℕ
  T_rm : ℕ × ℕ → ℕ → ℕ
  T_s : List ℕ → ℕ → ℕ
  T_sb : List ℕ → ℕ → ℕ

/-- Upper bound on `splitLargeStage1SpaceOf` as a function of `(target, N)`. -/
def splitS1SpaceMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let s := P.σ target
  let q := P.Q target
  let g := splitG q
  let R := splitR s q
  let rmBud := P.T_rm (R, g * g - g) (N + (encodeConcreteRows (topRowGridAllowed g R)).length)
  topRowAllowedCap g R + topRowAllowedSpace g R + rmBud +
    wallOutCap N q + wallExtractSpace N q + P.T_s target N

/-- Upper bound on `splitLargeStage1CostOf` as a function of `(target, N)`. -/
def splitS1CostMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let s := P.σ target
  let q := P.Q target
  let g := splitG q
  let R := splitR s q
  let rmBud := P.T_rm (R, g * g - g) (N + (encodeConcreteRows (topRowGridAllowed g R)).length)
  (g * g + 1) ^ R * (90 * (g * g * R) + 210 * (g * g) + 90 * R + 300) +
    rmBud + P.K_we * (N + q * q + 1) + P.T_s target N + 2000 * (q * q) + 250 * R + 1000

/-- Upper bound on the Stage 1 + 2A + 2B space of `splitLargeBranch`. -/
def splitLargeSpaceMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let s := P.σ target
  let q := P.Q target
  let R := splitR s q
  let xMax := 6 * R
  let s1Sp := splitS1SpaceMax P target N
  let sp41Max := lemma61Space s N s1Sp s1Sp s1Sp
  let s2aSp := sp41Max + N + (xMax + N) + 2 + splitHeavyCompSpace N N
  let degBMax := 6 * s + 6 + 6 * R
  let e0Max := lemma61E0Cap s N s1Sp s1Sp
  let s2bSp := splitLargeStage2BSpace N N degBMax xMax e0Max N
  7 + s1Sp + s2aSp + s2bSp

/-- Upper bound on the time cost of `splitLargeBranch`. -/
def splitLargeCostMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let s := P.σ target
  let q := P.Q target
  let R := splitR s q
  let xMax := 6 * R
  let s1Sp := splitS1SpaceMax P target N
  let s1Cost := splitS1CostMax P target N
  let sp41Max := lemma61Space s N s1Sp s1Sp s1Sp
  let l61CostMax := (s + 1) * (s + 1) * (N + s1Sp + 1) * (Nat.log 2 (N + 1) + 1)
  let s2aCost := P.K_41 * l61CostMax + P.K_hc * (N + xMax + 1) + sp41Max +
    splitHeavyCompSpace N N + 25 * (Nat.clog 2 N + 1) + 700
  let degBMax := 6 * s + 6 + 6 * R
  let e0Max := lemma61E0Cap s N s1Sp s1Sp
  let mCap2B := torsoCandCap N degBMax xMax
  let s2bCost := P.K_51 * ((degBMax + 1) * (N + 1) + xMax * xMax + e0Max + s1Sp +
      (xMax + 3 * s + 3) + 1) + lemma71Space N N degBMax xMax e0Max +
    34 * mCap2B + 34 * N + 17 * e0Max + 400
  s1Cost + s2aCost + s2bCost + 500

/-- Upper bound on the space of `splitSmallBranch`. -/
def splitSmallSpaceMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let R := splitR (P.σ target) (P.Q target)
  splitSmallBagOutCap N N R (6 * R) + splitSmallBagSpace N N R (6 * R)

/-- Upper bound on the time cost of `splitSmallBranch`. -/
def splitSmallCostMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let R := splitR (P.σ target) (P.Q target)
  (P.K_tb + 450) * ((7 * R + 1) * (N + 1) + (6 * R) * (6 * R)) +
    splitSmallBagSpace N N R (6 * R) + 300

/-- Upper bound on the prefix space (bound eval + `computeHR` + `Lean` + centroid). -/
def splitPrefSpaceMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let hVal := splitH (P.σ target) (P.Q target)
  let leanBud := P.C_lean hVal * (N + 1) + P.C'_lean * (N + 1)
  let centSpMax := 2 * N + 10 * leanBud + 1
  2 + P.T_sb target N + 2 + leanBud + N + centSpMax

/-- Upper bound on the prefix time cost. -/
def splitPrefCostMax (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  let s := P.σ target
  let q := P.Q target
  let hVal := splitH s q
  let leanBud := P.C_lean hVal * (N + 1) + P.C'_lean * (N + 1)
  let centSpMax := 2 * N + 10 * leanBud + 1
  P.T_sb target N + (1000 * (splitA q * splitA q) + 220) + leanBud +
    centSpMax + P.K_cent * (N + leanBud + 1) + 600

/-- Overall time and space budget `T_split target N` for `splitMain` (`SplitContract`). -/
def splitMainBudget (P : SplitBudgetParams) (target : List ℕ) (N : ℕ) : ℕ :=
  splitPrefSpaceMax P target N + splitPrefCostMax P target N +
  splitSmallSpaceMax P target N + splitSmallCostMax P target N +
  splitLargeSpaceMax P target N + splitLargeCostMax P target N +
  splitBeta (P.σ target) (P.Q target) + 200

/-! ## 2. Pure monotonicity & space/cost helper lemmas -/

lemma splitSmallBagSpace_simplified (n m R xLen : ℕ) :
    splitSmallBagSpace n m R xLen = 8 * n + 6 * m + 11 * torsoCandCap m (7 * R) xLen + 10 := by
  unfold splitSmallBagSpace torsoBuildSpace
  dsimp only; wr_omega

lemma torsoCandCap_mono {m₁ m₂ d₁ d₂ x₁ x₂ : ℕ}
    (hm : m₁ ≤ m₂) (hd : d₁ ≤ d₂) (hx : x₁ ≤ x₂) :
    torsoCandCap m₁ d₁ x₁ ≤ torsoCandCap m₂ d₂ x₂ := by
  unfold torsoCandCap
  have h1 : d₁ * (m₁ + m₁) ≤ d₂ * (m₂ + m₂) := Nat.mul_le_mul hd (by wr_omega)
  have h2 : x₁ * x₁ ≤ x₂ * x₂ := Nat.mul_le_mul hx hx
  wr_omega

lemma lemma61E0Cap_mono {σ n₁ n₂ F₁ F₂ c₁ c₂ : ℕ}
    (hn : n₁ ≤ n₂) (hF : F₁ ≤ F₂) (hc : c₁ ≤ c₂) :
    lemma61E0Cap σ n₁ F₁ c₁ ≤ lemma61E0Cap σ n₂ F₂ c₂ := by
  unfold lemma61E0Cap
  have h1 : (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * n₁ ≤
      (2 * (2 * σ + 1) ^ 2 + 2 * σ + 4) * n₂ := Nat.mul_le_mul_left _ hn
  wr_omega

lemma lemma61Space_mono {σ n₁ n₂ F₁ F₂ c₁ c₂ r₁ r₂ : ℕ}
    (hn : n₁ ≤ n₂) (hF : F₁ ≤ F₂) (hc : c₁ ≤ c₂) (hr : r₁ ≤ r₂) :
    lemma61Space σ n₁ F₁ c₁ r₁ ≤ lemma61Space σ n₂ F₂ c₂ r₂ := by
  unfold lemma61Space ordCellsMapSpace lemma61VortWorkSpace
  have he0 := lemma61E0Cap_mono (σ := σ) hn hF hc
  have hcl : Nat.clog 2 n₁ ≤ Nat.clog 2 n₂ := Nat.clog_mono_right 2 hn
  have hlin : (σ + 2) * n₁ + r₁ ≤ (σ + 2) * n₂ + r₂ :=
    Nat.add_le_add (Nat.mul_le_mul_left _ hn) hr
  have hv : 40 * ((σ + 2) * n₁ + r₁) * (Nat.clog 2 n₁ + 1) ≤
      40 * ((σ + 2) * n₂ + r₂) * (Nat.clog 2 n₂ + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 40 hlin) (by wr_omega)
  wr_omega

lemma lemma71Space_mono {n₁ n₂ m₁ m₂ d₁ d₂ x₁ x₂ e₁ e₂ : ℕ}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hd : d₁ ≤ d₂) (hx : x₁ ≤ x₂) (he : e₁ ≤ e₂) :
    lemma71Space n₁ m₁ d₁ x₁ e₁ ≤ lemma71Space n₂ m₂ d₂ x₂ e₂ := by
  rw [lemma71Space_simplified, lemma71Space_simplified]
  have hmc := torsoCandCap_mono hm hd hx
  wr_omega

lemma splitLargeStage2BSpace_mono {n₁ n₂ m₁ m₂ d₁ d₂ x₁ x₂ e₁ e₂ k₁ k₂ : ℕ}
    (hn : n₁ ≤ n₂) (hm : m₁ ≤ m₂) (hd : d₁ ≤ d₂) (hx : x₁ ≤ x₂) (he : e₁ ≤ e₂) (hk : k₁ ≤ k₂) :
    splitLargeStage2BSpace n₁ m₁ d₁ x₁ e₁ k₁ ≤ splitLargeStage2BSpace n₂ m₂ d₂ x₂ e₂ k₂ := by
  unfold splitLargeStage2BSpace
  dsimp only
  have hmc := torsoCandCap_mono hm hd hx
  have h51 := lemma71Space_mono hn hm hd hx he
  wr_omega

lemma surfaceWords_parts_le (A : List ℕ) (R : SurfaceRendition) :
    A.length ≤ (surfaceWords A R).length ∧
    R.encode.length ≤ (surfaceWords A R).length ∧
    R.map.F ≤ (surfaceWords A R).length ∧
    R.cells.length ≤ (surfaceWords A R).length ∧
    R.encode.length + A.length ≤ (surfaceWords A R).length := by
  have hsw : (surfaceWords A R).length = 1 + A.length + R.encode.length := by
    unfold surfaceWords encList; simp; wr_omega
  have hR : R.encode.length = 1 + 4 * R.map.F + 1 + (R.cells.flatMap Cell.encode).length := by
    unfold SurfaceRendition.encode NodeMap.encode Map.encode; simp; wr_omega
  have hc : R.cells.length ≤ (R.cells.flatMap Cell.encode).length := by
    induction R.cells with
    | nil => simp
    | cons c tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have : 1 ≤ c.encode.length := by unfold Cell.encode encList; simp
      wr_omega
  wr_omega

/-- Pure bound showing `Y.card ≤ 3 * σ + 3` in Stage 2A, so `degB = 3 * σ + 3 + D.length` is
bounded solely by `6 * σ + 6 + 6 * R0` independent of `J`. -/
lemma sm_Y_card_le {H J : Graph} (hJ : J.IsValid)
    {σ Q : ℕ} (hQ : 3 * σ + 5 ≤ Q)
    {D_lean : TreeDecomp} (hlean : D_lean.IsLean J (splitH σ Q)) (t₀ : Fin D_lean.k)
    {W : LabelledWall} (hWQ : W.Q = Q)
    (hrows_disj : ∀ i₁ < Q, ∀ i₂ < Q, i₁ ≠ i₂ → ∀ v, v ∈ W.rowVerts i₁ → v ∉ W.rowVerts i₂)
    (hrow_conn : ∀ i < Q, J.IsConnectedSet (W.rowVerts i))
    {Col : Fin (2 * Q - 2) → Finset ℕ}
    (hCol_conn : ∀ j : Fin (2 * Q - 2), J.IsConnectedSet (Col j : Set ℕ))
    (hCol_disj : ∀ j₁ j₂ : Fin (2 * Q - 2), j₁ ≠ j₂ → Disjoint (Col j₁) (Col j₂))
    (hCol_B : ∀ j : Fin (2 * Q - 2), ∃ z ∈ D_lean.bag t₀, z ∈ Col j)
    (hCol_row : ∀ j : Fin (2 * Q - 2), ∀ i < Q, ∃ v ∈ Col j, v ∈ W.rowVerts i)
    {A : List ℕ} {R_surf : SurfaceRendition}
    (hSurf : SurfaceResult H J W σ A R_surf)
    {K₀ : Finset ℕ} {E₀ : AlmostEmbedding} (hL61 : Lemma61Result J A R_surf σ K₀ E₀)
    {Y : Finset ℕ} {weights : List ℕ}
    (hY_spec :
      (∃ (w₀ : ℕ) (hw₀ : w₀ < J.n ∧ w₀ ∉ K₀),
        weights.sum < 2 * ∑ u ∈ J.compOff K₀ w₀ hw₀, weights.getD u 0 ∧
        Y = D_lean.bag t₀ ∩ J.compOff K₀ w₀ hw₀) ∨
      ((∀ (w₀ : ℕ) (hw₀ : w₀ < J.n ∧ w₀ ∉ K₀),
        2 * ∑ u ∈ J.compOff K₀ w₀ hw₀, weights.getD u 0 ≤ weights.sum) ∧ Y = ∅)) :
    Y.card ≤ 3 * σ + 3 := by
  obtain ⟨_, _, _, hK₀_nodes, hK₀_nbr, _, _, _, _, _, _, _⟩ := hL61
  have hK₀_rows : ∃ S : Finset ℕ, S ⊆ Finset.range Q ∧ 3 * σ + 3 < S.card ∧
      ∀ i ∈ S, ∃ v ∈ K₀, v ∈ W.rowVerts i := by
    obtain ⟨S, hSr, hSc, hSh⟩ := hSurf.2.2.2.2.2.2.2.2.2
    refine ⟨S, hWQ ▸ hSr, hSc, fun i hi => ?_⟩
    obtain ⟨c, hc_ord, v, hv_port, hv_row⟩ := hSh i hi
    exact ⟨v, hK₀_nodes v (hSurf.2.2.2.1.port_isNode (List.mem_filter.mp hc_ord).1 hv_port), hv_row⟩
  rcases hY_spec with ⟨w₀, hw₀, _, rfl⟩ | ⟨_, rfl⟩
  · have hT_le : (J.openNbr (J.compOff K₀ w₀ hw₀)).card ≤ 3 * σ + 3 := by
      rw [← J.compOffNbr_eq_openNbr_compOff hJ hw₀]; exact hK₀_nbr w₀ hw₀
    exact (lemma_5_1_Y_card_le hJ hQ hlean t₀ hWQ hrows_disj hrow_conn hCol_conn hCol_disj
      hCol_B hCol_row hK₀_rows hw₀ hT_le).trans hT_le
  · simp

private lemma sm_block_two (p : ℕ) :
    Assn.block p 2 ≤ ⨆ (v0 : ℕ) (v1 : ℕ), (p ↦ v0) * (p + 1 ↦ v1) :=
  Assn.block_le_iff.mpr fun l hl => by
    rcases l with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> try (simp at hl)
    refine Assn.le_iSup_of v0 (Assn.le_iSup_of v1 ?_)
    simp [Assn.list_cons, Assn.list_nil, Nat.add_assoc]

/-! ## 3. `splitSmallBranchCall` and `splitSmallBranch`: small centroid bag branch (`|B| ≤ R`) -/

/-- Call-and-emit helper for `splitSmallBranch`: runs `splitSmallBag`, writes `(outPtr, outLen)`
to `(resPtr, resPtr + 1)`, and returns `h + outCapS + spSB`. -/
wram_def splitSmallBranchCall (smallBagP : ℕ)
    (jPtr, xPtr, xLen, bPtr, bLen, R, outCapS, spSB, resPtr, h) {
  sbWork := h + outCapS
  outLen := smallBagP(jPtr, xPtr, xLen, bPtr, bLen, R, h, sbWork)
  mem[resPtr] := h
  mem[resPtr + 1] := outLen
  return sbWork + spSB
}

/-- Specification of `splitSmallBranchCall`. -/
def splitSmallBranchCallSpec (w : ℕ) (P : SplitBudgetParams) : Spec SplitSmallBagInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (xPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ),
    let R := splitR s.σ s.Q
    let outCap := splitSmallBagOutCap s.J.n s.J.m R s.X.length
    let spSB := splitSmallBagSpace s.J.n s.J.m R s.X.length
    let bud := splitSmallSpaceMax P s.H.encode s.J.size
    ⌜args = [jPtr, xPtr, s.X.length, bPtr, s.B.length, R, outCap, spSB, resPtr, h] ∧
      s.σ = P.σ s.H.encode ∧ s.Q = P.Q s.H.encode ∧
      s.J.IsValid ∧ s.X.toFinset ⊆ Finset.range s.J.n ∧ s.weights.length = s.J.n ∧
      s.X.length ≤ 6 * R ∧ s.D_lean.IsTreeDecomposition s.J ∧
      s.D_lean.IsWeightOwner s.J s.owner ∧
      s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
      s.B.Nodup ∧ s.B.toFinset = s.D_lean.bag s.t₀ ∧ s.B.length ≤ R ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      resPtr + 2 < 2 ^ w ∧
      h + bud + s.r < 2 ^ w ∧ 4 < 2 ^ w ∧ 7 * R < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list xPtr s.X *
    Assn.list bPtr s.B *
    Assn.block resPtr 2 *
    Assn.free h (bud + s.r)
  post := fun s args v => ⨆ (jPtr : ℕ) (xPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ)
      (edges : List (ℕ × ℕ)),
    let R := splitR s.σ s.Q
    let β := splitBeta s.σ s.Q
    let out := splitWords s.B edges none
    let outCap := splitSmallBagOutCap s.J.n s.J.m R s.X.length
    let spSB := splitSmallBagSpace s.J.n s.J.m R s.X.length
    let bud := splitSmallSpaceMax P s.H.encode s.J.size
    ⌜args = [jPtr, xPtr, s.X.length, bPtr, s.B.length, R, outCap, spSB, resPtr, h] ∧
      h + out.length ≤ v ∧ v ≤ h + bud ∧
      SplitResult s.H s.J s.X s.weights R β s.B edges none⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list xPtr s.X *
    Assn.list bPtr s.B *
    (resPtr ↦ h) * (resPtr + 1 ↦ out.length) *
    Assn.list h out *
    Assn.block (h + out.length) (v - (h + out.length)) *
    Assn.free v s.r

/-- Small-bag branch wrapper: computes `(outCapS, spSB)` and delegates to `splitSmallBranchCall`. -/
wram_def splitSmallBranch (smallBranchCallP : ℕ)
    (jPtr, xPtr, xLen, bPtr, bLen, R, resPtr, h) {
  n := mem[jPtr]
  m := mem[jPtr + 1]
  degS := 7 * R
  mCapS := m + degS * (m + m) + xLen * xLen
  outCapS := 3 + n + 2 * mCapS
  spSB := 8 * n + 6 * m + 11 * mCapS + 10
  v := smallBranchCallP(jPtr, xPtr, xLen, bPtr, bLen, R, outCapS, spSB, resPtr, h)
  return v
}

/-- Specification of `splitSmallBranch`. -/
def splitSmallBranchSpec (w : ℕ) (P : SplitBudgetParams) : Spec SplitSmallBagInput where
  pre := fun s args => ⨆ (jPtr : ℕ) (xPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ),
    let R := splitR s.σ s.Q
    let bud := splitSmallSpaceMax P s.H.encode s.J.size
    ⌜args = [jPtr, xPtr, s.X.length, bPtr, s.B.length, R, resPtr, h] ∧
      s.σ = P.σ s.H.encode ∧ s.Q = P.Q s.H.encode ∧
      s.J.IsValid ∧ s.X.toFinset ⊆ Finset.range s.J.n ∧ s.weights.length = s.J.n ∧
      s.X.length ≤ 6 * R ∧ s.D_lean.IsTreeDecomposition s.J ∧
      s.D_lean.IsWeightOwner s.J s.owner ∧
      s.D_lean.IsCentroid s.J s.owner (fun u => s.weights.getD u 0) s.t₀ ∧
      s.B.Nodup ∧ s.B.toFinset = s.D_lean.bag s.t₀ ∧ s.B.length ≤ R ∧
      jPtr + s.J.encode.length < 2 ^ w ∧
      resPtr + 2 < 2 ^ w ∧
      h + bud + s.r < 2 ^ w ∧ 11 < 2 ^ w ∧ 7 * R < 2 ^ w⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list xPtr s.X *
    Assn.list bPtr s.B *
    Assn.block resPtr 2 *
    Assn.free h (bud + s.r)
  post := fun s args v => ⨆ (jPtr : ℕ) (xPtr : ℕ) (bPtr : ℕ) (resPtr : ℕ) (h : ℕ)
      (edges : List (ℕ × ℕ)),
    let R := splitR s.σ s.Q
    let β := splitBeta s.σ s.Q
    let out := splitWords s.B edges none
    let bud := splitSmallSpaceMax P s.H.encode s.J.size
    ⌜args = [jPtr, xPtr, s.X.length, bPtr, s.B.length, R, resPtr, h] ∧
      h + out.length ≤ v ∧ v ≤ h + bud ∧
      SplitResult s.H s.J s.X s.weights R β s.B edges none⌝ *
    Assn.list jPtr s.J.encode *
    Assn.list xPtr s.X *
    Assn.list bPtr s.B *
    (resPtr ↦ h) * (resPtr + 1 ↦ out.length) *
    Assn.list h out *
    Assn.block (h + out.length) (v - (h + out.length)) *
    Assn.free v s.r

private lemma sm_small_split_free {h outCap spSB bud r : ℕ} (hle : outCap + spSB ≤ bud) :
    Assn.free h (bud + r) ≤
      Assn.block h outCap *
      Assn.tank (h + outCap) (spSB + 0) * $ (-(spSB : ℤ)) *
      Assn.free (h + outCap + spSB) r * Assn.gc := by
  have h1 : bud + r = outCap + (spSB + (r + (bud - (outCap + spSB)))) := by wr_omega
  rw [h1, s2_free_split h outCap _, s2_free_split (h + outCap) spSB _,
    s2_free_split (h + outCap + spSB) r _, show spSB + 0 = spSB by wr_omega]
  have hle' := Assn.mul_le_mul_of_le (s2_free_le_block h outCap)
    (Assn.mul_le_mul_of_le (sh_free_to_tank (h + outCap) spSB)
      (Assn.mul_le_mul_of_le (le_rfl : Assn.free (h + outCap + spSB) r ≤ _)
        (sh_free_le_gc (h + outCap + spSB + r) (bud - (outCap + spSB)))))
  simpa only [mul_assoc] using hle'

private lemma sm_small_arith_bounds {w h n m R0 xLen mCap outCap spSB r : ℕ}
    (hmCap : m + (7 * R0) * (m + m) + xLen * xLen = mCap)
    (houtCap : 3 + n + 2 * mCap = outCap)
    (hspSB : 8 * n + 6 * m + 11 * mCap + 10 = spSB)
    (hfit : h + (outCap + spSB) + r < 2 ^ w) :
    7 * R0 * (m + m) < 2 ^ w ∧
    m + 7 * R0 * (m + m) < 2 ^ w ∧
    mCap < 2 ^ w ∧
    outCap < 2 ^ w ∧
    spSB < 2 ^ w := by
  wr_omega

private lemma sm_small_prep {P : SplitBudgetParams} {s : SplitSmallBagInput}
    (hσeq : s.σ = P.σ s.H.encode) (hQeq : s.Q = P.Q s.H.encode)
    (hXlen : s.X.length ≤ 6 * splitR s.σ s.Q) :
    splitSmallBagOutCap s.J.n s.J.m (splitR s.σ s.Q) s.X.length +
        splitSmallBagSpace s.J.n s.J.m (splitR s.σ s.Q) s.X.length ≤
      splitSmallSpaceMax P s.H.encode s.J.size ∧
    (P.K_tb + 450) * ((7 * splitR s.σ s.Q + 1) * (s.J.size + 1) + s.X.length * s.X.length) +
        splitSmallBagSpace s.J.n s.J.m (splitR s.σ s.Q) s.X.length + 150 ≤
      splitSmallCostMax P s.H.encode s.J.size - 100 := by
  have hn_le : s.J.n ≤ s.J.size := by simp [Graph.size]
  have hm_le : s.J.m ≤ s.J.size := by simp [Graph.size]
  have hmc_le : torsoCandCap s.J.m (7 * splitR s.σ s.Q) s.X.length ≤
      torsoCandCap s.J.size (7 * splitR s.σ s.Q) (6 * splitR s.σ s.Q) :=
    torsoCandCap_mono hm_le le_rfl hXlen
  have hsp_le : splitSmallBagSpace s.J.n s.J.m (splitR s.σ s.Q) s.X.length ≤
      splitSmallBagSpace s.J.size s.J.size (splitR s.σ s.Q) (6 * splitR s.σ s.Q) := by
    rw [splitSmallBagSpace_simplified, splitSmallBagSpace_simplified]; wr_omega
  have hout_le : splitSmallBagOutCap s.J.n s.J.m (splitR s.σ s.Q) s.X.length ≤
      splitSmallBagOutCap s.J.size s.J.size (splitR s.σ s.Q) (6 * splitR s.σ s.Q) := by
    unfold splitSmallBagOutCap; wr_omega
  have hXsq : s.X.length * s.X.length ≤ (6 * splitR s.σ s.Q) * (6 * splitR s.σ s.Q) :=
    Nat.mul_le_mul hXlen hXlen
  have hcost_le : (P.K_tb + 450) * ((7 * splitR s.σ s.Q + 1) * (s.J.size + 1) + s.X.length * s.X.length) ≤
      (P.K_tb + 450) * ((7 * splitR s.σ s.Q + 1) * (s.J.size + 1) + (6 * splitR s.σ s.Q) * (6 * splitR s.σ s.Q)) :=
    Nat.mul_le_mul_left _ (by wr_omega)
  constructor
  · unfold splitSmallSpaceMax; rw [← hσeq, ← hQeq]; dsimp only; wr_omega
  · unfold splitSmallCostMax; rw [← hσeq, ← hQeq]; dsimp only; wr_omega

/-- Verification of `splitSmallBranchCall`. -/
theorem splitSmallBranchCall_meets {w : ℕ} {p : Program} {f smallBagP : ℕ} {P : SplitBudgetParams}
    (hp : p.procs[f]? = some (splitSmallBranchCall smallBagP))
    (hsb : Meets w p smallBagP ((splitSmallBagSpec w).withCost fun s _ =>
      (P.K_tb + 450) * ((7 * splitR s.σ s.Q + 1) * (s.J.size + 1) + s.X.length * s.X.length))) :
    Meets w p f ((splitSmallBranchCallSpec w P).withCost fun s _ =>
      splitSmallCostMax P s.H.encode s.J.size - 100) := by
  sep_enter s with hσeq hQeq hJ hXsub hwtL hXlen hTD hown hcent hBnd hBeq hBle
    hjFit hresFit hbudFit hw4 h7Rfit
  have hw1 : 1 < 2 ^ w := by clear * - hw4; wr_omega
  have ⟨hact_le_bud, hcost_tot⟩ := sm_small_prep (P := P) hσeq hQeq hXlen
  wr_set outCap := splitSmallBagOutCap s.J.n s.J.m (splitR s.σ s.Q) s.X.length
  wr_set spSB := splitSmallBagSpace s.J.n s.J.m (splitR s.σ s.Q) s.X.length
  wr_set bud := splitSmallSpaceMax P s.H.encode s.J.size
  have hho_fit : h + outCap < 2 ^ w := by clear * - hact_le_bud hbudFit; wr_omega
  have hhos_fit : h + outCap + spSB + 0 < 2 ^ w := by clear * - hact_le_bud hbudFit; wr_omega
  sep_step -- sbWork := h + outCapS
  sep_apply sm_small_split_free (h := h) (r := s.r) hact_le_bud
  sep_step from ({ s with r := 0 } : SplitSmallBagInput) with hout_le hSR
  sep_apply (show Assn.tank (h + outCap + spSB) 0 = 1 by simp [Assn.tank, Assn.free])
  sep_apply sm_block_two resPtr
  sep_step; sep_step
  have hmerge_tail :
      Assn.block (h + (splitWords s.B edges none).length) (outCap - (splitWords s.B edges none).length) *
      Assn.block (h + outCap) spSB =
      Assn.block (h + (splitWords s.B edges none).length)
        (h + outCap + spSB - (h + (splitWords s.B edges none).length)) := by
    rw [sh_block_add_eq (by clear * - hout_le; wr_omega)]; congr 1; clear * - hout_le; wr_omega
  sep_apply hmerge_tail
  have hlo_ret : h + (splitWords s.B edges none).length ≤ h + outCap + spSB := by
    clear * - hout_le; wr_omega
  have hhi_ret : h + outCap + spSB ≤ h + bud := by clear * - hact_le_bud; wr_omega
  clear hσeq hQeq hJ hXsub hwtL hXlen hTD hown hcent hBnd hBeq hBle hjFit hresFit hbudFit hw4 hw1
    h7Rfit hact_le_bud hho_fit hout_le
  sep_step

/-- Verification of `splitSmallBranch`. -/
theorem splitSmallBranch_meets {w : ℕ} {p : Program} {f smallBranchCallP : ℕ} {P : SplitBudgetParams}
    (hp : p.procs[f]? = some (splitSmallBranch smallBranchCallP))
    (hcall : Meets w p smallBranchCallP ((splitSmallBranchCallSpec w P).withCost fun s _ =>
      splitSmallCostMax P s.H.encode s.J.size - 100)) :
    Meets w p f ((splitSmallBranchSpec w P).withCost fun s _ =>
      splitSmallCostMax P s.H.encode s.J.size) := by
  sep_enter s with hσeq hQeq hJ hXsub hwtL hXlen hTD hown hcent hBnd hBeq hBle
    hjFit hresFit hbudFit hw11 h7Rfit
  have hw4 : 4 < 2 ^ w := by clear * - hw11; wr_omega
  have hw1 : 1 < 2 ^ w := by clear * - hw11; wr_omega
  have hact_le_bud := (sm_small_prep (P := P) hσeq hQeq hXlen).1
  have hcost_ge : 100 ≤ splitSmallCostMax P s.H.encode s.J.size := by
    unfold splitSmallCostMax; dsimp only; wr_omega
  have hmCap_eq : s.J.m + (7 * splitR s.σ s.Q) * (s.J.m + s.J.m) + s.X.length * s.X.length =
      torsoCandCap s.J.m (7 * splitR s.σ s.Q) s.X.length := rfl
  have houtCap_eq : 3 + s.J.n + 2 * torsoCandCap s.J.m (7 * splitR s.σ s.Q) s.X.length =
      splitSmallBagOutCap s.J.n s.J.m (splitR s.σ s.Q) s.X.length := rfl
  have hsp_simp : 8 * s.J.n + 6 * s.J.m + 11 * torsoCandCap s.J.m (7 * splitR s.σ s.Q) s.X.length + 10 =
      splitSmallBagSpace s.J.n s.J.m (splitR s.σ s.Q) s.X.length :=
    (splitSmallBagSpace_simplified _ _ _ _).symm
  have hbundle := And.intro hσeq (And.intro hQeq (And.intro hJ (And.intro hXsub (And.intro hwtL
    (And.intro hXlen (And.intro hTD (And.intro hown (And.intro hcent (And.intro hBnd
      (And.intro hBeq (And.intro hBle (And.intro hjFit (And.intro hresFit
        (And.intro hbudFit (And.intro hw4 (And.intro hw1 hcost_ge))))))))))))))))
  have hact_fit : h + (splitSmallBagOutCap s.J.n s.J.m (splitR s.σ s.Q) s.X.length +
      splitSmallBagSpace s.J.n s.J.m (splitR s.σ s.Q) s.X.length) + s.r < 2 ^ w := by
    clear * - hact_le_bud hbudFit; wr_omega
  clear hσeq hQeq hJ hXsub hwtL hXlen hTD hown hcent hBnd hBeq hBle hjFit hresFit hbudFit hw4 hw1
    hcost_ge hact_le_bud
  generalize hmCap_def : torsoCandCap s.J.m (7 * splitR s.σ s.Q) s.X.length = mCap at hmCap_eq houtCap_eq hsp_simp
  generalize houtCap_def : splitSmallBagOutCap s.J.n s.J.m (splitR s.σ s.Q) s.X.length = outCap at houtCap_eq hact_fit
  generalize hspSB_def : splitSmallBagSpace s.J.n s.J.m (splitR s.σ s.Q) s.X.length = spSB at hsp_simp hact_fit
  generalize hbud_def : splitSmallSpaceMax P s.H.encode s.J.size = bud
  generalize hcost_def : splitSmallCostMax P s.H.encode s.J.size = costMax
  generalize hR0_def : splitR s.σ s.Q = R0 at hmCap_eq h7Rfit ⊢
  have ⟨hmCap_fit1, hmCap_fit2, hmCap_fit, houtCap_fit, hspSB_fit⟩ :=
    sm_small_arith_bounds hmCap_eq houtCap_eq hsp_simp hact_fit
  have hpost_gen := hcall
  clear hmCap_def hcall
  sep_apply sh_graph_encode_split jPtr s.J
  sep_step; subst hn -- n := mem[jPtr]
  sep_step; subst hm -- m := mem[jPtr + 1]
  sep_apply (sh_graph_encode_split jPtr s.J).symm
  sep_step -- degS := 7 * R
  sep_step with hmCap_s; rw [hmCap_eq] at hmCap_s; rcases hmCap_s.symm with rfl
  sep_step with hout_s; rw [houtCap_eq] at hout_s; rcases hout_s.symm with rfl
  sep_step with hsp_s; rw [hsp_simp] at hsp_s; rcases hsp_s.symm with rfl
  rw [← hR0_def, ← hbud_def, ← hcost_def, ← houtCap_def, ← hspSB_def]
  clear hR0_def hbud_def hcost_def houtCap_def hspSB_def hmCap_eq houtCap_eq hsp_simp hact_fit
    hmCap_fit1 hmCap_fit2 hmCap_fit houtCap_fit hspSB_fit hw11
  obtain ⟨hσeq, hQeq, hJ, hXsub, hwtL, hXlen, hTD, hown, hcent, hBnd, hBeq, hBle,
    hjFit, hresFit, hbudFit, hw4, hw1, hcost_ge⟩ := hbundle
  have hcall := hpost_gen; clear hpost_gen
  sep_step from s with hlo hhi hSR
  clear hσeq hQeq hJ hXsub hwtL hXlen hTD hown hcent hBnd hBeq hBle hjFit hresFit hbudFit hw4 hw1 h7Rfit
  sep_step

end MinorDecomp
