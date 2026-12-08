module

public import MinorDecomp.Dyn.WramClosureAut
public import MinorDecomp.Dyn.WramPrefixData

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import WordRAM.Sep.Tactic
import MinorDecomp.Wram.FastArithHook

/-!
# Closure Automaton `tdAutEvalSpec` Adapter (`clAutEvalWrap`, `clAutWrapMod`)

Adapts `clEval` (`WramClosureAut.lean`, `[Dyn2023, Lemma A.4]`) to the generic `tdAutEvalSpec`
interface (`WramPrefixData.lean`), enabling `tdRecomputeNode`, `tdRebuildBottomUp`, and
`tdApplyPrefixUpdate` to maintain `closureAutomaton c ell` directly inside `FlatTD`:

* `clStateRowWords c ell := 1 + clMaxStates c ell * clEntryWords c ell` and `clStateRowRep`:
  fixed-stride per-node row layout `[len] ++ encodeClState c ell qs ++ padding`.
* `candUniqOnClass_of_disjoint`: proves `CandUniqOnClass` for `closureCandidates` whenever
  the child interior components `C_y, C_z` and `B \ X` are pairwise disjoint and each child
  state has unique entries per interior vertex subset (as holds for `reps^c` at every TD node).
* `clWidenAdj` (`O(M² + 1)`): widens `encodeClAdj (ell + 1) HB` to `encodeClAdj (c + ell + 1) HB`.
* `clAutEvalWrap` (`O(clEvalCost c ell)`): meets `tdAutEvalSpec` for `closureAutomaton c`.
* Composed deterministic module `clAutWrapMod` (`clAutWrapMod_noRand`).
-/

@[expose] public section

namespace MinorDecomp.Dyn

open WordRAM WordRAM.Sep WordRAM.Std
open scoped Classical

/-! ## Section 1: Pure Models, `clStateRowRep`, and `CandUniqOnClass` Bridge -/

section ClAutWrapMath

/-- Fixed number of words per node row of `pClState`: `[len] ++ entries[clMaxStates * E]`. -/
def clStateRowWords (c ell : ℕ) : ℕ :=
  1 + clMaxStates c ell * clEntryWords c ell

lemma clStateRowWords_ge_two (c ell : ℕ) : 2 ≤ clStateRowWords c ell := by
  unfold clStateRowWords
  have h1 : 1 ≤ clMaxStates c ell := clMaxStates_pos c ell
  have h2 : 1 ≤ clEntryWords c ell := clEntryWords_pos c ell
  have h3 : 1 ≤ clMaxStates c ell * clEntryWords c ell := Nat.mul_pos h1 h2
  wr_omega

/-- Scratch words needed by `clAutEvalWrap`: `M²` for the widened adjacency matrix plus
`clEvalScrWords c ell`. -/
def clAutWrapScrWords (c ell : ℕ) : ℕ :=
  clMaxVerts c ell * clMaxVerts c ell + clEvalScrWords c ell

/-- Representation predicate for one flat `pClState` row at a node with adhesion `adh`. -/
def clStateRowRep (c ell : ℕ) (adh : Finset ℕ) (R : ClosureState) (row : List ℕ) : Prop :=
  ∃ qs : List (ℕ × FinGraph),
    ClStateRep c ell adh qs R ∧
    row.length = clStateRowWords c ell ∧
    row.getD 0 0 = qs.length ∧
    (row.drop 1).take (qs.length * clEntryWords c ell) = encodeClState c ell qs

/-- Context list `[c, ell]` passed to `clAutEvalWrap`. -/
def clAutCtxOk (c ell : ℕ) (ctx : List ℕ) : Prop :=
  ctx = [c, ell]

/-- Extra preconditions for `clAutEvalWrap` (stride, scratch size, `CandUniqOnClass`,
leaf no-boundary-edge property, and word-size bounds). -/
def clAutExtraPre (c ws : ℕ) (d : TDAutEvalIn ClosureState) : Prop :=
  d.S = clStateRowWords c d.ell ∧
  d.scrWords = clAutWrapScrWords c d.ell ∧
  CandUniqOnClass d.X (clTargetCands d.arity c d.HB d.X d.Y_adh d.Z_adh d.qy d.qz) ∧
  (d.arity = 0 → ∀ u ∈ d.X, ∀ v ∈ d.X, ¬ d.HB.toSimpleGraph.Adj u v) ∧
  (d.arity = 0 → 2 * c < 2 ^ ws) ∧
  (d.arity = 1 → ∀ qy ∈ d.qy, qy.1 + 2 * c < 2 ^ ws) ∧
  (d.arity = 2 → ∀ qy ∈ d.qy, ∀ qz ∈ d.qz, qy.1 + qz.1 + 2 * c < 2 ^ ws) ∧
  d.S + d.scrWords + 64 < 2 ^ ws

lemma assn_clStateRow_split {c ell : ℕ} {adh : Finset ℕ} {R : ClosureState} {row : List ℕ}
    (hadh : adh.card ≤ ell + 1) (p : ℕ) (hrep : clStateRowRep c ell adh R row) :
    ∃ qs : List (ℕ × FinGraph),
      ClStateRep c ell adh qs R ∧
      qs.length ≤ clMaxStates c ell ∧
      (encodeClState c ell qs).length = qs.length * clEntryWords c ell ∧
      Assn.list p row =
        Assn.list p [qs.length] *
        Assn.list (p + 1) (encodeClState c ell qs) *
        Assn.list (p + 1 + qs.length * clEntryWords c ell)
          ((row.drop 1).drop (qs.length * clEntryWords c ell)) := by
  rcases hrep with ⟨qs, hqs, hlen, h0, htake⟩
  have hqlen : qs.length ≤ clMaxStates c ell := clStateRep_length_le hadh hqs
  have henc_len : (encodeClState c ell qs).length = qs.length * clEntryWords c ell :=
    encodeClState_length fun q hq => clEntryValid_card_le hadh (hqs.2.2 q hq)
  have hrow_pos : 0 < row.length := by rw [hlen]; have := clStateRowWords_ge_two c ell; wr_omega
  have hrow_eq : row = [qs.length] ++ encodeClState c ell qs ++
      (row.drop 1).drop (qs.length * clEntryWords c ell) := by
    have h1 : row = [row.getD 0 0] ++ row.drop 1 := by
      cases row with
      | nil => simp at hrow_pos
      | cons a tl => simp
    conv_lhs => rw [h1, h0]
    rw [List.append_assoc]
    congr 1
    rw [← htake, List.take_append_drop]
  refine ⟨qs, hqs, hqlen, henc_len, ?_⟩
  conv_lhs => rw [hrow_eq]
  rw [Assn.list_append, Assn.list_append, List.length_append, List.length_singleton, henc_len]
  simp only [Nat.add_assoc]

/-- Disjointness criterion establishing `CandUniqOnClass` for `closureCandidates` at any internal
tree-decomposition node (used for `arity = 1` and `arity = 2` of `closureAutomaton`). -/
theorem candUniqOnClass_of_disjoint {c : ℕ} {B X Y_adh Z_adh C_y C_z : Finset ℕ}
    {J : Finset (Sym2 ℕ)} {Ry Rz : ClosureState}
    (hCyB : Disjoint C_y B) (hCzB : Disjoint C_z B) (hCyCz : Disjoint C_y C_z)
    (hXB : X ⊆ B)
    (hRy_sub : ∀ q ∈ Ry, q.2.verts \ Y_adh ⊆ C_y)
    (hRz_sub : ∀ q ∈ Rz, q.2.verts \ Z_adh ⊆ C_z)
    (hRy_uniq : ∀ q₁ ∈ Ry, ∀ q₂ ∈ Ry, q₁.2.verts \ Y_adh = q₂.2.verts \ Y_adh → q₁ = q₂)
    (hRz_uniq : ∀ q₁ ∈ Rz, ∀ q₂ ∈ Rz, q₁.2.verts \ Z_adh = q₂.2.verts \ Z_adh → q₁ = q₂) :
    CandUniqOnClass X (closureCandidates c B X Y_adh Z_adh J Ry Rz) := by
  intro q₁ h1 q₂ h2 _ hle1 hle2
  simp only [closureCandidates, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_powerset] at h1 h2
  rcases h1 with ⟨⟨⟨qy1, qz1⟩, U1⟩, ⟨⟨⟨hqy1, hqz1⟩, hU1⟩, _⟩, rfl⟩
  rcases h2 with ⟨⟨⟨qy2, qz2⟩, U2⟩, ⟨⟨⟨hqy2, hqz2⟩, hU2⟩, _⟩, rfl⟩
  wr_set Y1 := qy1.2.verts \ Y_adh
  wr_set Z1 := qz1.2.verts \ Z_adh
  wr_set Y2 := qy2.2.verts \ Y_adh
  wr_set Z2 := qz2.2.verts \ Z_adh
  have hY1_sub : Y1 ⊆ C_y := hRy_sub qy1 hqy1
  have hZ1_sub : Z1 ⊆ C_z := hRz_sub qz1 hqz1
  have hY2_sub : Y2 ⊆ C_y := hRy_sub qy2 hqy2
  have hZ2_sub : Z2 ⊆ C_z := hRz_sub qz2 hqz2
  have hdisj1 : Disjoint (U1 ∪ Y1 ∪ Z1) X := by
    rw [Finset.disjoint_left]; intro u hu huX
    rcases Finset.mem_union.mp hu with hu' | huZ
    · rcases Finset.mem_union.mp hu' with huU | huY
      · exact (Finset.mem_sdiff.mp (hU1 huU)).2 huX
      · exact Finset.disjoint_left.mp hCyB (hY1_sub huY) (hXB huX)
    · exact Finset.disjoint_left.mp hCzB (hZ1_sub huZ) (hXB huX)
  have hdisj2 : Disjoint (U2 ∪ Y2 ∪ Z2) X := by
    rw [Finset.disjoint_left]; intro u hu huX
    rcases Finset.mem_union.mp hu with hu' | huZ
    · rcases Finset.mem_union.mp hu' with huU | huY
      · exact (Finset.mem_sdiff.mp (hU2 huU)).2 huX
      · exact Finset.disjoint_left.mp hCyB (hY2_sub huY) (hXB huX)
    · exact Finset.disjoint_left.mp hCzB (hZ2_sub huZ) (hXB huX)
  have hsd1 : (torsoFinGraph (combinedSimpleGraph qy1.2 qz1.2 B J) (Y1 ∪ Z1 ∪ B)
      (U1 ∪ Y1 ∪ Z1 ∪ X)).verts \ X = U1 ∪ Y1 ∪ Z1 :=
    Finset.union_sdiff_cancel_right hdisj1
  have hsd2 : (torsoFinGraph (combinedSimpleGraph qy2.2 qz2.2 B J) (Y2 ∪ Z2 ∪ B)
      (U2 ∪ Y2 ∪ Z2 ∪ X)).verts \ X = U2 ∪ Y2 ∪ Z2 :=
    Finset.union_sdiff_cancel_right hdisj2
  have hlex : finsetLexLe (U1 ∪ Y1 ∪ Z1) (U2 ∪ Y2 ∪ Z2) ∧
      finsetLexLe (U2 ∪ Y2 ∪ Z2) (U1 ∪ Y1 ∪ Z1) := by
    rcases hle1 with hlt1 | ⟨_, hl1⟩
    · rcases hle2 with hlt2 | ⟨heq, _⟩
      · wr_omega
      · wr_omega
    · rcases hle2 with hlt2 | ⟨_, hl2⟩
      · wr_omega
      · exact ⟨by rwa [hsd1, hsd2] at hl1, by rwa [hsd1, hsd2] at hl2⟩
  have hunion_eq : U1 ∪ Y1 ∪ Z1 = U2 ∪ Y2 ∪ Z2 := finsetLexLe_antisymm hlex.1 hlex.2
  have hU_eq : U1 = U2 := by
    ext u; constructor <;> intro hu
    · have hm : u ∈ U2 ∪ Y2 ∪ Z2 := hunion_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      have huB : u ∈ B := (Finset.mem_sdiff.mp (hU1 hu)).1
      rcases Finset.mem_union.mp hm with hm' | hz
      · rcases Finset.mem_union.mp hm' with hu2 | hy
        · exact hu2
        · exact absurd huB (Finset.disjoint_left.mp hCyB (hY2_sub hy))
      · exact absurd huB (Finset.disjoint_left.mp hCzB (hZ2_sub hz))
    · have hm : u ∈ U1 ∪ Y1 ∪ Z1 := hunion_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hu)
      have huB : u ∈ B := (Finset.mem_sdiff.mp (hU2 hu)).1
      rcases Finset.mem_union.mp hm with hm' | hz
      · rcases Finset.mem_union.mp hm' with hu1 | hy
        · exact hu1
        · exact absurd huB (Finset.disjoint_left.mp hCyB (hY1_sub hy))
      · exact absurd huB (Finset.disjoint_left.mp hCzB (hZ1_sub hz))
  have hY_eq : Y1 = Y2 := by
    ext u; constructor <;> intro hu
    · have hm : u ∈ U2 ∪ Y2 ∪ Z2 := hunion_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu)
      have huCy : u ∈ C_y := hY1_sub hu
      rcases Finset.mem_union.mp hm with hm' | hz
      · rcases Finset.mem_union.mp hm' with hu2 | hy
        · exact absurd (Finset.mem_sdiff.mp (hU2 hu2)).1 (Finset.disjoint_left.mp hCyB huCy)
        · exact hy
      · exact absurd (hZ2_sub hz) (Finset.disjoint_left.mp hCyCz huCy)
    · have hm : u ∈ U1 ∪ Y1 ∪ Z1 := hunion_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hu)
      have huCy : u ∈ C_y := hY2_sub hu
      rcases Finset.mem_union.mp hm with hm' | hz
      · rcases Finset.mem_union.mp hm' with hu1 | hy
        · exact absurd (Finset.mem_sdiff.mp (hU1 hu1)).1 (Finset.disjoint_left.mp hCyB huCy)
        · exact hy
      · exact absurd (hZ1_sub hz) (Finset.disjoint_left.mp hCyCz huCy)
  have hZ_eq : Z1 = Z2 := by
    ext u; constructor <;> intro hu
    · have hm : u ∈ U2 ∪ Y2 ∪ Z2 := hunion_eq ▸ Finset.mem_union_right _ hu
      have huCz : u ∈ C_z := hZ1_sub hu
      rcases Finset.mem_union.mp hm with hm' | hz
      · rcases Finset.mem_union.mp hm' with hu2 | hy
        · exact absurd (Finset.mem_sdiff.mp (hU2 hu2)).1 (Finset.disjoint_left.mp hCzB huCz)
        · exact absurd huCz (Finset.disjoint_left.mp hCyCz (hY2_sub hy))
      · exact hz
    · have hm : u ∈ U1 ∪ Y1 ∪ Z1 := hunion_eq.symm ▸ Finset.mem_union_right _ hu
      have huCz : u ∈ C_z := hZ2_sub hu
      rcases Finset.mem_union.mp hm with hm' | hz
      · rcases Finset.mem_union.mp hm' with hu1 | hy
        · exact absurd (Finset.mem_sdiff.mp (hU1 hu1)).1 (Finset.disjoint_left.mp hCzB huCz)
        · exact absurd huCz (Finset.disjoint_left.mp hCyCz (hY1_sub hy))
      · exact hz
  have hqy_eq : qy1 = qy2 := hRy_uniq qy1 hqy1 qy2 hqy2 hY_eq
  have hqz_eq : qz1 = qz2 := hRz_uniq qz1 hqz1 qz2 hqz2 hZ_eq
  subst hU_eq; subst hqy_eq; subst hqz_eq; rfl

/-- `reps` always has unique entries per interior vertex subset `H.verts \ BG.bnd`. -/
lemma reps_uniq_by_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {c : ℕ} {BG : BoundariedGraph} {BT : BoundariedTD V} {hBT : BT.IsBoundariedTD BG}
    {q₁ q₂ : ℕ × FinGraph} (h1 : q₁ ∈ reps c BG BT hBT) (h2 : q₂ ∈ reps c BG BT hBT)
    (heq : q₁.2.verts \ BG.bnd = q₂.2.verts \ BG.bnd) : q₁ = q₂ := by
  rcases q₁ with ⟨p₁, H₁⟩; rcases q₂ with ⟨p₂, H₂⟩
  obtain ⟨Y₁, hY1, rfl, rfl⟩ := mem_reps_iff.mp h1
  obtain ⟨Y₂, hY2, rfl, rfl⟩ := mem_reps_iff.mp h2
  have hd1 : (torsoFinGraph BG.G BG.verts (Y₁ ∪ BG.bnd)).verts \ BG.bnd = Y₁ :=
    Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hY1.1 hu)).2)
  have hd2 : (torsoFinGraph BG.G BG.verts (Y₂ ∪ BG.bnd)).verts \ BG.bnd = Y₂ :=
    Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun u hu => (Finset.mem_sdiff.mp (hY2.1 hu)).2)
  have hYeq : Y₁ = Y₂ := by rw [← hd1, ← hd2]; exact heq
  subst hYeq; rfl

/-- Pure model of `clWidenAdj` after copying rows `0 .. r - 1` of `encodeClAdj B HB` into `M × M`. -/
noncomputable def widenAdjModel (M : ℕ) (HB : FinGraph) (r : ℕ) : List ℕ :=
  (List.range (M * M)).map fun idx =>
    if idx / M < r then (encodeClAdj M HB).getD idx 0 else 0

lemma widenAdjModel_length (M : ℕ) (HB : FinGraph) (r : ℕ) :
    (widenAdjModel M HB r).length = M * M := by
  simp [widenAdjModel]

lemma widenAdjModel_zero (M : ℕ) (HB : FinGraph) :
    widenAdjModel M HB 0 = List.replicate (M * M) 0 := by
  apply List.ext_getElem
  · simp [widenAdjModel_length]
  · intro idx h1 h2; simp [widenAdjModel]

lemma widenAdjModel_full {M : ℕ} {HB : FinGraph} (_hM : HB.verts.card ≤ M) :
    widenAdjModel M HB HB.verts.card = encodeClAdj M HB := by
  apply List.ext_getElem
  · simp [widenAdjModel_length, encodeClAdj_length]
  · intro idx h1 h2
    have hidx : idx < M * M := by simpa [widenAdjModel_length] using h1
    have hMpos : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h0 | hp
      · simp [h0] at hidx
      · exact hp
    have hq : idx / M < M := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hr : idx % M < M := Nat.mod_lt _ hMpos
    simp only [widenAdjModel, List.getElem_map, List.getElem_range]
    by_cases hlt : idx / M < HB.verts.card
    · simp only [hlt, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by rw [encodeClAdj_length]; exact hidx)]
    · simp only [hlt, ↓reduceIte]
      have hnone : (HB.verts.sort (· ≤ ·))[idx / M]? = none :=
        List.getElem?_eq_none (by rw [Finset.length_sort]; wr_omega)
      simp [encodeClAdj, hnone]

lemma flatRow_encodeClAdj_take_eq {B M : ℕ} {HB : FinGraph} {i : ℕ}
    (hi : i < HB.verts.card) (hB : HB.verts.card ≤ B) (hM : HB.verts.card ≤ M) :
    (flatRow (encodeClAdj B HB) B i).take HB.verts.card =
      (flatRow (encodeClAdj M HB) M i).take HB.verts.card := by
  apply List.ext_getElem
  · rw [List.length_take, flatRow_length (encodeClAdj_length B HB) (by wr_omega),
      List.length_take, flatRow_length (encodeClAdj_length M HB) (by wr_omega),
      Nat.min_eq_left hB, Nat.min_eq_left hM]
  · intro j h1 h2
    have hj : j < HB.verts.card := by
      rw [List.length_take, flatRow_length (encodeClAdj_length B HB) (by wr_omega), Nat.min_eq_left hB] at h1
      exact h1
    have hBpos : 0 < B := by wr_omega
    have hMpos : 0 < M := by wr_omega
    have hiB : i * B + j < B * B := by
      have : (i + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hiM : i * M + j < M * M := by
      have : (i + 1) * M ≤ M * M := Nat.mul_le_mul_right M (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; wr_omega
    have hdB : (i * B + j) / B = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (by wr_omega), Nat.add_zero]
    have hmB : (i * B + j) % B = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]
    have hdM : (i * M + j) / M = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hMpos, Nat.div_eq_of_lt (by wr_omega), Nat.add_zero]
    have hmM : (i * M + j) % M = j := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by wr_omega)]
    simp [flatRow, encodeClAdj, hdB, hmB, hdM, hmM]

lemma widenAdjModel_set_row_eq {M : ℕ} {HB : FinGraph} {i : ℕ}
    (hi : i < HB.verts.card) (hM : HB.verts.card ≤ M) :
    flatSetRow (widenAdjModel M HB i) M i
      ((flatRow (encodeClAdj M HB) M i).take HB.verts.card ++
        (flatRow (widenAdjModel M HB i) M i).drop HB.verts.card) =
    widenAdjModel M HB (i + 1) := by
  have hrow_len : ((flatRow (encodeClAdj M HB) M i).take HB.verts.card ++
      (flatRow (widenAdjModel M HB i) M i).drop HB.verts.card).length = M := by
    rw [List.length_append, List.length_take, List.length_drop,
      flatRow_length (encodeClAdj_length M HB) (by wr_omega),
      flatRow_length (widenAdjModel_length M HB i) (by wr_omega)]
    wr_omega
  apply List.ext_getElem
  · rw [flatSetRow_length (widenAdjModel_length M HB i) hrow_len (by wr_omega), widenAdjModel_length]
  · intro idx h1 h2
    have hidx : idx < M * M := by simpa [widenAdjModel_length] using h2
    have hMpos : 0 < M := by wr_omega
    wr_set row := idx / M
    wr_set col := idx % M
    have hcol : col < M := Nat.mod_lt _ hMpos
    have hrow : row < M := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx)
    have hdecomp : idx = row * M + col := by
      have := Nat.div_add_mod idx M; dsimp only [row, col]; rw [Nat.mul_comm] at this; wr_omega
    have hget_flat : ∀ (xs : List ℕ) (hxs : xs.length = M * M),
        xs[idx]'(by wr_omega) = (flatRow xs M row)[col]'(by rw [flatRow_length hxs hrow]; exact hcol) := by
      intro xs hxs; simp [flatRow, ← hdecomp]
    rw [hget_flat _ (flatSetRow_length (widenAdjModel_length M HB i) hrow_len (by wr_omega))]
    by_cases hri : row = i
    · subst hri
      simp only [flatRow_flatSetRow_self (widenAdjModel_length M HB row) hrow_len (by wr_omega)]
      by_cases hcj : col < HB.verts.card
      · have htlen : ((flatRow (encodeClAdj M HB) M row).take HB.verts.card).length = HB.verts.card := by
          rw [List.length_take, flatRow_length (encodeClAdj_length M HB) (by wr_omega)]; exact Nat.min_eq_left hM
        rw [List.getElem_append_left (by wr_omega)]
        simp [flatRow, widenAdjModel, show idx / M = row from rfl, ← hdecomp]
        rw [List.getElem?_eq_getElem (by rw [encodeClAdj_length M HB]; exact hidx)]
        rfl
      · have htlen : ((flatRow (encodeClAdj M HB) M row).take HB.verts.card).length = HB.verts.card := by
          rw [List.length_take, flatRow_length (encodeClAdj_length M HB) (by wr_omega)]; exact Nat.min_eq_left hM
        rw [List.getElem_append_right (by wr_omega)]
        simp only [htlen]
        have hnone : (HB.verts.sort (· ≤ ·))[col]? = none :=
          List.getElem?_eq_none (by rw [Finset.length_sort]; wr_omega)
        have hdiv_r : (row * M + (HB.verts.card + (col - HB.verts.card))) / M = row := by
          rw [Nat.add_sub_of_le (by wr_omega), ← hdecomp]
        have hmod_c : idx % M = col := rfl
        have hdiv_idx : idx / M = row := rfl
        simp only [flatRow, widenAdjModel, List.getElem_drop, List.getElem_take, List.getElem_map,
          List.getElem_range, hdiv_r, lt_self_iff_false, ↓reduceIte, hdiv_idx, show row < row + 1 by wr_omega]
        rw [List.getD_eq_getElem _ _ (by rw [encodeClAdj_length]; exact hidx)]
        simp [encodeClAdj, hmod_c, hnone]
    · simp only [flatRow_flatSetRow_ne (widenAdjModel_length M HB i) hrow_len (by wr_omega) hrow hri]
      simp only [flatRow, widenAdjModel, List.getElem_take, List.getElem_drop, List.getElem_map,
        List.getElem_range, ← hdecomp, show idx / M = row from rfl]
      by_cases hlt : row < i
      · have hlt' : row < i + 1 := by wr_omega
        simp [hlt, hlt']
      · have hnot' : ¬ row < i + 1 := by wr_omega
        simp [hlt, hnot']

end ClAutWrapMath

/-! ## Section 2: `clWidenAdj` (`O(M² + 1)`) -/

section ClWidenAdj

/-- Widens `encodeClAdj B HB` (`kB × kB` active prefix, stride `B`) into `encodeClAdj M HB`
(stride `M`) in `O(M² + 1)` time. -/
wram_def clWidenAdj (fillP copyP : ℕ) (pSrc, kB, B, pDst, M) {
  _f := fillP(pDst, M * M, 0)
  i := 0
  while i < kB {
    _c := copyP(pSrc + i * B, pDst + i * M, kB)
    i := i + 1
  }
  return 0
}

def clWidenAdjSpec (ws : ℕ) : Spec (ℕ × ℕ × FinGraph) where
  pre := fun (B, M, HB) args =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, HB.verts.card, B, pDst, M] ∧
        HB.verts.card ≤ B ∧ B ≤ M ∧
        M * M + 32 < 2 ^ ws⌝ *
      Assn.list pSrc (encodeClAdj B HB) *
      Assn.block pDst (M * M)
  post := fun (B, M, HB) args _ =>
    ⨆ (pSrc : ℕ) (pDst : ℕ),
      ⌜args = [pSrc, HB.verts.card, B, pDst, M]⌝ *
      Assn.list pSrc (encodeClAdj B HB) *
      Assn.list pDst (encodeClAdj M HB)

private lemma list_split_row_prefix (p : ℕ) {xs : List ℕ} {cap stride k x : ℕ}
    (hlen : xs.length = cap * stride) (hx : x < cap) (hk : k ≤ stride) :
    Assn.list p xs =
      Assn.list p (xs.take (x * stride)) *
      Assn.list (p + x * stride) ((flatRow xs stride x).take k) *
      Assn.list (p + x * stride + k) ((flatRow xs stride x).drop k) *
      Assn.list (p + (x + 1) * stride) (xs.drop ((x + 1) * stride)) := by
  rw [assn_flat_split_row p hlen hx]
  have h1 : Assn.list (p + x * stride) (flatRow xs stride x) =
      Assn.list (p + x * stride) ((flatRow xs stride x).take k) *
      Assn.list (p + x * stride + k) ((flatRow xs stride x).drop k) := by
    conv_lhs => rw [← List.take_append_drop k (flatRow xs stride x)]
    rw [Assn.list_append, List.length_take, flatRow_length hlen hx, Nat.min_eq_left hk]
  rw [h1]; ac_rfl

theorem clWidenAdj_meets {ws : ℕ} {prog : Program} {f fillP copyP : ℕ} {Kfill Kcopy : ℕ}
    (hf : prog.procs[f]? = some (clWidenAdj fillP copyP))
    (hfill : Meets ws prog fillP ((fillSpec ws).withCost fun (xs, _) _ => Kfill * (xs.length + 1)))
    (hcopy : Meets ws prog copyP ((copySpec ws).withCost fun (xs, _) _ => Kcopy * (xs.length + 1))) :
    Meets ws prog f ((clWidenAdjSpec ws).withCost fun (_, M, _) _ =>
      (Kfill + 2 * Kcopy + 110) * (M * M + 1)) := by
  sep_enter ⟨B, M, HB⟩ with hB hBM hws
  sep_apply (show Assn.block pDst (M * M) =
    ⨆ initD : List ℕ, ⌜initD.length = M * M⌝ * Assn.list pDst initD from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hsrc_len : (encodeClAdj B HB).length = B * B := encodeClAdj_length B HB
  have hpSrc_end : 0 < B → pSrc + B * B ≤ 2 ^ ws := fun hpos => by
    have := hwords (List.ne_nil_of_length_pos (by rw [hsrc_len]; exact Nat.mul_pos hpos hpos))
    rwa [hsrc_len] at this
  have hpDst_end : 0 < M → pDst + M * M ≤ 2 ^ ws := fun hpos => by
    have := hwords_2 (List.ne_nil_of_length_pos (by rw [h]; exact Nat.mul_pos hpos hpos))
    rwa [h] at this
  have hMM_eq : M * M = initD.length := h.symm
  have hcost_entry : Kfill * (M * M + 1) + HB.verts.card * (Kcopy * (HB.verts.card + 1) + 50) + 60 ≤
      (Kfill + 2 * Kcopy + 110) * (M * M + 1) := by
    have hHM : HB.verts.card ≤ M := le_trans hB hBM
    have hsq : HB.verts.card * HB.verts.card ≤ M * M := Nat.mul_le_mul hHM hHM
    have h4 : HB.verts.card ≤ M * M + 1 := le_trans hHM (le_trans (Nat.le_mul_self M) (Nat.le_succ _))
    have h1 : HB.verts.card * (HB.verts.card + 1) ≤ 2 * (M * M + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; wr_omega
    have h2 : HB.verts.card * (Kcopy * (HB.verts.card + 1) + 50) =
        Kcopy * (HB.verts.card * (HB.verts.card + 1)) + 50 * HB.verts.card := by ring
    have h3 : Kcopy * (HB.verts.card * (HB.verts.card + 1)) ≤ (2 * Kcopy) * (M * M + 1) := by
      calc Kcopy * (HB.verts.card * (HB.verts.card + 1))
          ≤ Kcopy * (2 * (M * M + 1)) := Nat.mul_le_mul_left Kcopy h1
        _ = (2 * Kcopy) * (M * M + 1) := by ring
    have h5 : (Kfill + 2 * Kcopy + 110) * (M * M + 1) =
        Kfill * (M * M + 1) + (2 * Kcopy) * (M * M + 1) + 110 * (M * M + 1) := by ring
    wr_omega
  sep_step from (initD, 0) -- fillP
  rw [h]
  sep_apply (show Assn.list pDst (List.replicate (M * M) 0) = Assn.list pDst (widenAdjModel M HB 0) from
    (congrArg _ (widenAdjModel_zero M HB)).symm)
  sep_step -- i := 0
  wr_set stepC := Kcopy * (HB.verts.card + 1) + 50
  sep_while (fun st : ℕ × ℕ =>
    (⟨[pSrc, HB.verts.card, B, pDst, M, 0, st.1, st.2],
      st.1 ≤ HB.verts.card,
      (HB.verts.card - st.1) * stepC + 16,
      [Assn.list pSrc (encodeClAdj B HB),
       Assn.list pDst (widenAdjModel M HB st.1)]⟩ : SInv))
    (fun st => HB.verts.card - st.1)
    from (0, 0) with st
  · rcases st with ⟨i, c0⟩; dsimp only at hinv hcond ⊢
    have hi_lt : i < HB.verts.card := by wr_omega
    have hiB_lt : i * B + B ≤ B * B := by
      have : (i + 1) * B ≤ B * B := Nat.mul_le_mul_right B (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hiM_lt : i * M + M ≤ M * M := by
      have : (i + 1) * M ≤ M * M := Nat.mul_le_mul_right M (by wr_omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hBB_le : B * B ≤ M * M := Nat.mul_le_mul hBM hBM
    have hpSrc_i : pSrc + i * B < 2 ^ ws := by have := hpSrc_end (by wr_omega); wr_omega
    have hpDst_i : pDst + i * M < 2 ^ ws := by have := hpDst_end (by wr_omega); wr_omega
    have hstep_split : ((HB.verts.card : ℤ) - (i : ℤ)) * (stepC : ℤ) =
        ((HB.verts.card : ℤ) - ((i + 1 : ℕ) : ℤ)) * (stepC : ℤ) +
        ((Kcopy * (HB.verts.card + 1) : ℕ) : ℤ) + 50 := by
      dsimp only [stepC]; push_cast; ring
    have hlen_src_row : ((flatRow (encodeClAdj B HB) B i).take HB.verts.card).length = HB.verts.card := by
      rw [List.length_take, flatRow_length hsrc_len (by wr_omega)]; exact Nat.min_eq_left hB
    have hlen_dst_row : ((flatRow (widenAdjModel M HB i) M i).take HB.verts.card).length = HB.verts.card := by
      rw [List.length_take, flatRow_length (widenAdjModel_length M HB i) (by wr_omega)]; exact Nat.min_eq_left (by wr_omega)
    have hM_le_MM : M ≤ M * M := Nat.le_mul_self M
    sep_apply (list_split_row_prefix (x := i) (k := HB.verts.card) pSrc hsrc_len (by wr_omega) hB)
    sep_apply (list_split_row_prefix (x := i) (k := HB.verts.card) pDst (widenAdjModel_length M HB i) (by wr_omega) (by wr_omega))
    sep_step from ((flatRow (encodeClAdj B HB) B i).take HB.verts.card,
      (flatRow (widenAdjModel M HB i) M i).take HB.verts.card) -- copyP
    sep_apply (list_split_row_prefix (x := i) (k := HB.verts.card) pSrc hsrc_len (by wr_omega) hB).symm
    have hrejoin : Assn.list pDst ((widenAdjModel M HB i).take (i * M)) *
        Assn.list (pDst + i * M) ((flatRow (encodeClAdj B HB) B i).take HB.verts.card) *
        Assn.list (pDst + i * M + HB.verts.card) ((flatRow (widenAdjModel M HB i) M i).drop HB.verts.card) *
        Assn.list (pDst + (i + 1) * M) ((widenAdjModel M HB i).drop ((i + 1) * M)) =
        Assn.list pDst (widenAdjModel M HB (i + 1)) := by
      rw [flatRow_encodeClAdj_take_eq (M := M) hi_lt hB (by wr_omega)]
      have hlen_comb : ((flatRow (encodeClAdj M HB) M i).take HB.verts.card ++
          (flatRow (widenAdjModel M HB i) M i).drop HB.verts.card).length = M := by
        rw [List.length_append, List.length_take, List.length_drop,
          flatRow_length (encodeClAdj_length M HB) (by wr_omega),
          flatRow_length (widenAdjModel_length M HB i) (by wr_omega)]
        wr_omega
      have hmid : Assn.list (pDst + i * M) ((flatRow (encodeClAdj M HB) M i).take HB.verts.card) *
          Assn.list (pDst + i * M + HB.verts.card) ((flatRow (widenAdjModel M HB i) M i).drop HB.verts.card) =
          Assn.list (pDst + i * M) ((flatRow (encodeClAdj M HB) M i).take HB.verts.card ++
            (flatRow (widenAdjModel M HB i) M i).drop HB.verts.card) := by
        rw [Assn.list_append, List.length_take, flatRow_length (encodeClAdj_length M HB) (by wr_omega),
          Nat.min_eq_left (by wr_omega)]
      calc _ = Assn.list pDst ((widenAdjModel M HB i).take (i * M)) *
            (Assn.list (pDst + i * M) ((flatRow (encodeClAdj M HB) M i).take HB.verts.card) *
             Assn.list (pDst + i * M + HB.verts.card) ((flatRow (widenAdjModel M HB i) M i).drop HB.verts.card)) *
            Assn.list (pDst + (i + 1) * M) ((widenAdjModel M HB i).drop ((i + 1) * M)) := by ac_rfl
        _ = Assn.list pDst ((widenAdjModel M HB i).take (i * M)) *
            Assn.list (pDst + i * M) ((flatRow (encodeClAdj M HB) M i).take HB.verts.card ++
              (flatRow (widenAdjModel M HB i) M i).drop HB.verts.card) *
            Assn.list (pDst + (i + 1) * M) ((widenAdjModel M HB i).drop ((i + 1) * M)) := by rw [hmid]
        _ = Assn.list pDst (flatSetRow (widenAdjModel M HB i) M i
              ((flatRow (encodeClAdj M HB) M i).take HB.verts.card ++
                (flatRow (widenAdjModel M HB i) M i).drop HB.verts.card)) :=
            (assn_flat_set_row pDst (widenAdjModel_length M HB i) hlen_comb (by wr_omega)).symm
        _ = Assn.list pDst (widenAdjModel M HB (i + 1)) := by rw [widenAdjModel_set_row_eq hi_lt (by wr_omega)]
    sep_apply hrejoin
    rw [hlen_src_row]
    sep_step -- i := i + 1
  · rcases st with ⟨i, c0⟩; dsimp only at hinv hcond ⊢
    have hi_eq : i = HB.verts.card := by wr_omega
    subst hi_eq
    rw [widenAdjModel_full (by wr_omega)]
    sep_step -- return 0
  · simp only [Nat.cast_zero, sub_zero]; dsimp only [stepC] at *; wr_omega

end ClWidenAdj

/-! ## Section 3: `clAutEvalWrap` (`tdAutEvalSpec` for `closureAutomaton c`) -/

section ClAutEvalWrap

/-- Helper for `clAutEvalWrap` when `arity ∈ {1, 2}`: unpacks `pStateY` (and `pStateZ` if `arity = 2`)
and calls `clEvalP`, writing `lenOut` to `mem[pStateOut]`. -/
wram_def clAutEvalWrapPos (clEvalP : ℕ)
    (arity, c, ell, pBagX, lenB, pAdjM, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
     pStateY, pStateZ, pStateOut, pClScr) {
  lenY := mem[pStateY]
  if arity == 1 {
    lenOut := clEvalP(1, c, ell, pBagX, lenB, pAdjM, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
                      pStateY + 1, lenY, 0, 0, pStateOut + 1, pClScr)
    mem[pStateOut] := lenOut
  } else {
    lenZ := mem[pStateZ]
    lenOut := clEvalP(2, c, ell, pBagX, lenB, pAdjM, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
                      pStateY + 1, lenY, pStateZ + 1, lenZ, pStateOut + 1, pClScr)
    mem[pStateOut] := lenOut
  }
  return 0
}

/-- Adapts `clEval` (`WramClosureAut.lean`) to the generic `tdAutEvalSpec` interface for
`closureAutomaton c`. -/
wram_def clAutEvalWrap (widenP clEvalP posP : ℕ)
    (arity, pBagX, lenB, pEdgesX, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
     pStateY, pStateZ, pStateOut, pCtx, pScr) {
  c := mem[pCtx]
  ell := mem[pCtx + 1]
  B := ell + 1
  M := c + ell + 1
  pAdjM := pScr
  pClScr := pScr + M * M
  _w := widenP(pEdgesX, lenB, B, pAdjM, M)
  if arity == 0 {
    lenOut := clEvalP(0, c, ell, pBagX, lenB, pAdjM, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
                      0, 0, 0, 0, pStateOut + 1, pClScr)
    mem[pStateOut] := lenOut
  } else {
    _r := posP(arity, c, ell, pBagX, lenB, pAdjM, pAdhX, kX, pAdhY, kY, pAdhZ, kZ,
               pStateY, pStateZ, pStateOut, pClScr)
  }
  return 0
}

private lemma block_pop_one_clw (p k : ℕ) (h : 0 < k) :
    Assn.block p k = (⨆ v : ℕ, Assn.list p [v]) * Assn.block (p + 1) (k - 1) := by
  have hk : k = 1 + (k - 1) := by wr_omega
  conv_lhs => rw [hk, Assn.block_add]
  congr 1
  simp only [Assn.block]
  apply le_antisymm
  · rw [iSup_le_iff]; intro l
    by_cases hl : l.length = 1
    · rcases l with _ | ⟨a, _ | _⟩ <;> simp at hl
      simp only [List.length_cons, List.length_nil, Assn.pure_true, one_mul]
      exact le_iSup (fun v : ℕ => Assn.list p [v]) a
    · simp only [hl, Assn.pure_false_mul]; exact bot_le
  · rw [iSup_le_iff]; intro a
    exact le_trans (by simp) (le_iSup (fun l : List ℕ => ⌜l.length = 1⌝ * Assn.list p l) [a])

private lemma clAutEval_result_eq {c : ℕ} {d : TDAutEvalIn ClosureState}
    (har : d.arity ≤ 2) (hX : d.X ⊆ d.HB.verts)
    (hnoBnd : d.arity = 0 → ∀ u ∈ d.X, ∀ v ∈ d.X, ¬ d.HB.toSimpleGraph.Adj u v) :
    filterCandidates d.X (clTargetCands d.arity c d.HB d.X d.Y_adh d.Z_adh d.qy d.qz) =
      tdAutEvalResult (fun ell => closureAutomaton c ell) d := by
  unfold tdAutEvalResult
  by_cases h0 : d.arity = 0
  · simp only [h0, ↓reduceIte]
    have hX_bnd : (leafBG d.HB d.X).bnd = d.X := Finset.inter_eq_left.mpr hX
    have hG_eq : d.HB.toSimpleGraph = (leafBG d.HB d.X).G := by
      ext u v; simp only [leafBG, iff_self_and]
      intro hadj ⟨hu, hv⟩; exact hnoBnd h0 u hu v hv hadj
    have hinit := closureAutomaton_init_eq_filterCandidates c d.ell (leafBG d.HB d.X) d.HB rfl hG_eq
    rw [hX_bnd] at hinit
    simpa [clTargetCands] using hinit
  · by_cases h1 : d.arity = 1
    · simp only [h1, show (1 : ℕ) ≠ 0 by wr_omega, ↓reduceIte]
      exact closureAutomaton_trans1_eq_filterCandidates c d.ell d.HB d.X d.Y_adh d.Z_adh d.qy
    · have h2 : d.arity = 2 := by wr_omega
      simp only [h2, show (2 : ℕ) ≠ 0 by wr_omega, show (2 : ℕ) ≠ 1 by wr_omega, ↓reduceIte]
      exact closureAutomaton_trans2_eq_filterCandidates c d.ell d.HB d.X d.Y_adh d.Z_adh d.qy d.qz

private lemma assemble_clStateRow {c ell : ℕ} {adh : Finset ℕ} {R : ClosureState}
    {qsOut : List (ℕ × FinGraph)} {pOut : ℕ} (hadh : adh.card ≤ ell + 1)
    (hrep : ClStateRep c ell adh qsOut R) :
    Assn.list pOut [qsOut.length] *
      Assn.list (pOut + 1) (encodeClState c ell qsOut) *
      Assn.block (pOut + 1 + qsOut.length * clEntryWords c ell)
        ((clMaxStates c ell - qsOut.length) * clEntryWords c ell) ≤
    ⨆ sOut : List ℕ,
      ⌜sOut.length = clStateRowWords c ell ∧ clStateRowRep c ell adh R sOut⌝ *
      Assn.list pOut sOut := by
  have hqlen : qsOut.length ≤ clMaxStates c ell := clStateRep_length_le hadh hrep
  have henc_len : (encodeClState c ell qsOut).length = qsOut.length * clEntryWords c ell :=
    encodeClState_length fun q hq => clEntryValid_card_le hadh (hrep.2.2 q hq)
  simp only [Assn.block, Assn.mul_iSup]
  refine iSup_le fun pad => ?_
  by_cases hpad : pad.length = (clMaxStates c ell - qsOut.length) * clEntryWords c ell
  · simp only [hpad, Assn.pure_true, one_mul]
    wr_set sOut := [qsOut.length] ++ encodeClState c ell qsOut ++ pad
    have hsOut_len : sOut.length = clStateRowWords c ell := by
      change ([qsOut.length] ++ encodeClState c ell qsOut ++ pad).length = clStateRowWords c ell
      rw [List.length_append, List.length_append, List.length_singleton, henc_len, hpad]
      unfold clStateRowWords
      have hmul : qsOut.length * clEntryWords c ell + (clMaxStates c ell - qsOut.length) * clEntryWords c ell =
          clMaxStates c ell * clEntryWords c ell := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hqlen]
      wr_omega
    have hsOut_rep : clStateRowRep c ell adh R sOut := by
      refine ⟨qsOut, hrep, hsOut_len, by simp [sOut], ?_⟩
      change (([qsOut.length] ++ encodeClState c ell qsOut ++ pad).tail).take (qsOut.length * clEntryWords c ell) =
        encodeClState c ell qsOut
      rw [← henc_len]
      simp
    have hlist_eq : Assn.list pOut [qsOut.length] * Assn.list (pOut + 1) (encodeClState c ell qsOut) *
        Assn.list (pOut + 1 + qsOut.length * clEntryWords c ell) pad = Assn.list pOut sOut := by
      change Assn.list pOut [qsOut.length] * Assn.list (pOut + 1) (encodeClState c ell qsOut) *
          Assn.list (pOut + 1 + qsOut.length * clEntryWords c ell) pad =
        Assn.list pOut ([qsOut.length] ++ encodeClState c ell qsOut ++ pad)
      rw [Assn.list_append, Assn.list_append, List.length_append, List.length_singleton, henc_len, Nat.add_assoc]
    rw [hlist_eq]
    exact le_trans (by simp [hsOut_len, hsOut_rep])
      (le_iSup (fun l : List ℕ => ⌜l.length = clStateRowWords c ell ∧ clStateRowRep c ell adh R l⌝ * Assn.list pOut l) sOut)
  · simp only [hpad, Assn.pure_false_mul]
    exact Assn.le_def.mpr fun _ _ ⟨_, _, _, _, _, _, _, _, h⟩ => False.elim h

/-- Specification for `clAutEvalWrapPos` (`arity ∈ {1, 2}`). -/
noncomputable def clAutEvalWrapPosSpec (c ws : ℕ) : Spec (TDAutEvalIn ClosureState) where
  pre := fun d args =>
    ⨆ (pBagX : ℕ) (pAdjM : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pStateY : ℕ) (pStateZ : ℕ) (pStateOut : ℕ) (pClScr : ℕ),
      ⌜args = [d.arity, c, d.ell, pBagX, d.HB.verts.card, pAdjM,
          pAdhX, d.X.card, pAdhY, d.Y_adh.card, pAdhZ, d.Z_adh.card,
          pStateY, pStateZ, pStateOut, pClScr] ∧
        (1 ≤ d.arity ∧ d.arity ≤ 2) ∧ d.HB.IsCanonical ∧ d.HB.verts.card ≤ d.ell + 1 ∧
        d.X ⊆ d.HB.verts ∧ d.Y_adh ⊆ d.HB.verts ∧ d.Z_adh ⊆ d.HB.verts ∧
        (d.sy.length = d.S ∧ clStateRowRep c d.ell d.Y_adh d.qy d.sy) ∧
        (d.arity = 2 → d.sz.length = d.S ∧ clStateRowRep c d.ell d.Z_adh d.qz d.sz) ∧
        clAutExtraPre c ws d⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pAdjM (encodeClAdj (clMaxVerts c d.ell) d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y_adh.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z_adh.sort (· ≤ ·)) *
      Assn.list pStateY d.sy *
      (if d.arity = 2 then Assn.list pStateZ d.sz else 1) *
      Assn.block pStateOut d.S *
      Assn.block pClScr (clEvalScrWords c d.ell)
  post := fun d args _ =>
    ⨆ (pBagX : ℕ) (pAdjM : ℕ) (pAdhX : ℕ) (pAdhY : ℕ) (pAdhZ : ℕ)
      (pStateY : ℕ) (pStateZ : ℕ) (pStateOut : ℕ) (pClScr : ℕ) (sOut : List ℕ),
      ⌜args = [d.arity, c, d.ell, pBagX, d.HB.verts.card, pAdjM,
          pAdhX, d.X.card, pAdhY, d.Y_adh.card, pAdhZ, d.Z_adh.card,
          pStateY, pStateZ, pStateOut, pClScr] ∧
        sOut.length = d.S ∧
        clStateRowRep c d.ell d.X (tdAutEvalResult (fun ell => closureAutomaton c ell) d) sOut⌝ *
      Assn.list pBagX (d.HB.verts.sort (· ≤ ·)) *
      Assn.list pAdjM (encodeClAdj (clMaxVerts c d.ell) d.HB) *
      Assn.list pAdhX (d.X.sort (· ≤ ·)) *
      Assn.list pAdhY (d.Y_adh.sort (· ≤ ·)) *
      Assn.list pAdhZ (d.Z_adh.sort (· ≤ ·)) *
      Assn.list pStateY d.sy *
      (if d.arity = 2 then Assn.list pStateZ d.sz else 1) *
      Assn.list pStateOut sOut *
      Assn.block pClScr (clEvalScrWords c d.ell)

theorem clAutEvalWrapPos_meets {c ws : ℕ} {prog : Program} {f clEvalP Kcl : ℕ}
    (hf : prog.procs[f]? = some (clAutEvalWrapPos clEvalP))
    (hcl : Meets ws prog clEvalP ((clEvalSpec ws).withCost fun (_, c', ell, _, _, _, _, _, _, _, _, _) _ =>
      Kcl * clEvalCost c' ell)) :
    Meets ws prog f ((clAutEvalWrapPosSpec c ws).withCost fun d _ => Kcl * clEvalCost c d.ell + 80) := by
  sep_enter d with har_ge1 har_le2 hcan hBcard hXB hYB hZB hsy_len hsy_rep hsz hextra
  rcases hextra with ⟨hS_eq, hscr_eq, huniq, hnoBnd, _hd0, hd1, hd2, hws⟩
  wr_set M := clMaxVerts c d.ell
  wr_set E := clEntryWords c d.ell
  wr_set capS := clMaxStates c d.ell
  have hS_pos : 2 ≤ d.S := hS_eq ▸ clStateRowWords_ge_two c d.ell
  have hS_sub : d.S - 1 = capS * E := by rw [hS_eq]; unfold clStateRowWords; dsimp only [capS, E]; wr_omega
  have hXcard : d.X.card ≤ d.ell + 1 := le_trans (Finset.card_le_card hXB) hBcard
  have hYcard : d.Y_adh.card ≤ d.ell + 1 := le_trans (Finset.card_le_card hYB) hBcard
  obtain ⟨qys, hqys_rep, hqys_cap, hqys_enc, hsplitY⟩ := assn_clStateRow_split hYcard pStateY hsy_rep
  sep_apply (block_pop_one_clw pStateOut d.S (by wr_omega))
  sep_apply (show Assn.block (pStateOut + 1) (d.S - 1) =
    Assn.block (pStateOut + 1) (capS * E) from congrArg _ hS_sub)
  sep_apply (show Assn.block (pStateOut + 1) (capS * E) =
    ⨆ initO : List ℕ, ⌜initO.length = capS * E⌝ * Assn.list (pStateOut + 1) initO from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hcl_ws : capS * E + clEvalScrWords c d.ell + 64 < 2 ^ ws := by
    rw [hS_eq, hscr_eq] at hws; unfold clStateRowWords clAutWrapScrWords at hws; dsimp only [capS, E]; wr_omega
  have hpOut_1 : pStateOut + 1 < 2 ^ ws := by
    have hpos : 0 < capS * E := Nat.mul_pos (clMaxStates_pos c d.ell) (clEntryWords_pos c d.ell)
    have hle : pStateOut + 1 + initO.length ≤ 2 ^ ws :=
      ‹initO ≠ [] → pStateOut + 1 + initO.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  have hpY1 : pStateY + 1 < 2 ^ ws := by
    have hle : pStateY + d.sy.length ≤ 2 ^ ws :=
      ‹d.sy ≠ [] → pStateY + d.sy.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  sep_apply (Assn.list_le_block (a := pStateOut + 1) (n := capS * E) ‹initO.length = capS * E›)
  sep_apply hsplitY
  sep_step -- lenY := mem[pStateY]
  sep_step -- if arity == 1
  · have har1 : d.arity = 1 := hcond
    have hres := clAutEval_result_eq (c := c) har_le2 hXB hnoBnd
    have huniq1 : CandUniqOnClass d.X (clTargetCands 1 c d.HB d.X d.Y_adh d.Z_adh d.qy d.qz) := by
      rw [← har1]; exact huniq
    have hd1_q : ∀ qy ∈ qys, qy.1 + 2 * c < 2 ^ ws := fun qy hqy =>
      hd1 har1 qy ((hqys_rep.2.1 qy).mp hqy)
    have hd1_q' : 1 = 1 → ∀ qy ∈ qys, qy.1 + 2 * c < 2 ^ ws := fun _ => hd1_q
    sep_apply (show Assn.list pStateY [qys.length] =
      Assn.list pStateY [qys.length] * Assn.list 0 (encodeClState c d.ell []) from by simp [encodeClState])
    sep_step -- seq_assoc
    sep_step from (1, c, d.ell, d.HB, d.X, d.Y_adh, d.Z_adh, qys, d.qy, [], d.qz, capS) -- clEvalP
    sep_step -- mem[pStateOut] := lenOut
    sep_apply (show Assn.list pStateY [qys.length] * Assn.list 0 (encodeClState c d.ell []) =
      Assn.list pStateY [qys.length] from by simp [encodeClState])
    sep_apply hsplitY.symm
    have hrepOut : ClStateRep c d.ell d.X qsOut (tdAutEvalResult (fun ell => closureAutomaton c ell) d) := by
      rw [← hres, har1]; exact by assumption
    sep_apply (assemble_clStateRow (pOut := pStateOut) hXcard hrepOut)
    sep_step -- return 0
  · have har2 : d.arity = 2 := by wr_omega
    have hZcard : d.Z_adh.card ≤ d.ell + 1 := le_trans (Finset.card_le_card hZB) hBcard
    obtain ⟨hsz_len, hsz_rep⟩ := hsz har2
    obtain ⟨qzs, hqzs_rep, hqzs_cap, hqzs_enc, hsplitZ⟩ := assn_clStateRow_split hZcard pStateZ hsz_rep
    have hres := clAutEval_result_eq (c := c) har_le2 hXB hnoBnd
    have huniq2 : CandUniqOnClass d.X (clTargetCands 2 c d.HB d.X d.Y_adh d.Z_adh d.qy d.qz) := by
      rw [← har2]; exact huniq
    have hd2_q : ∀ qy ∈ qys, ∀ qz ∈ qzs, qy.1 + qz.1 + 2 * c < 2 ^ ws := fun qy hqy qz hqz =>
      hd2 har2 qy ((hqys_rep.2.1 qy).mp hqy) qz ((hqzs_rep.2.1 qz).mp hqz)
    have hd2_q' : 2 ≠ 0 → 2 ≠ 1 → ∀ qy ∈ qys, ∀ qz ∈ qzs, qy.1 + qz.1 + 2 * c < 2 ^ ws := fun _ _ => hd2_q
    sep_apply (show (if d.arity = 2 then Assn.list pStateZ d.sz else 1) = Assn.list pStateZ d.sz from by
      simp [har2])
    sep_words
    have hpZ1 : pStateZ + 1 < 2 ^ ws := by
      have hle : pStateZ + d.sz.length ≤ 2 ^ ws :=
        ‹d.sz ≠ [] → pStateZ + d.sz.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega))
      wr_omega
    sep_apply hsplitZ
    sep_step -- seq_assoc
    sep_step -- lenZ := mem[pStateZ]
    sep_step -- seq_assoc
    sep_step from (2, c, d.ell, d.HB, d.X, d.Y_adh, d.Z_adh, qys, d.qy, qzs, d.qz, capS) -- clEvalP
    sep_step -- mem[pStateOut] := lenOut
    sep_apply hsplitZ.symm
    sep_apply (show Assn.list pStateZ d.sz = (if d.arity = 2 then Assn.list pStateZ d.sz else 1) from by
      simp [har2])
    sep_apply hsplitY.symm
    have hrepOut : ClStateRep c d.ell d.X qsOut (tdAutEvalResult (fun ell => closureAutomaton c ell) d) := by
      rw [← hres, har2]; exact by assumption
    sep_apply (assemble_clStateRow (pOut := pStateOut) hXcard hrepOut)
    sep_step -- return 0

theorem clAutEvalWrap_meets {c ws : ℕ} {prog : Program} {f widenP clEvalP posP : ℕ}
    {Kwiden Kcl : ℕ}
    (hf : prog.procs[f]? = some (clAutEvalWrap widenP clEvalP posP))
    (hwiden : Meets ws prog widenP ((clWidenAdjSpec ws).withCost fun (_, M, _) _ => Kwiden * (M * M + 1)))
    (hcl : Meets ws prog clEvalP ((clEvalSpec ws).withCost fun (_, c', ell, _, _, _, _, _, _, _, _, _) _ =>
      Kcl * clEvalCost c' ell))
    (hpos : Meets ws prog posP ((clAutEvalWrapPosSpec c ws).withCost fun d _ => Kcl * clEvalCost c d.ell + 80)) :
    Meets ws prog f ((tdAutEvalSpec ws (fun ell => closureAutomaton c ell)
      (clStateRowRep c) (clAutCtxOk c) (clAutExtraPre c ws)).withCost fun d _ =>
      Kwiden * (clMaxVerts c d.ell * clMaxVerts c d.ell + 1) + Kcl * clEvalCost c d.ell + 160) := by
  sep_enter d with har hcan hBcard hXB hYB hZB hsy hsz hctx hextra
  have hextra_copy := hextra
  rcases hextra with ⟨hS_eq, hscr_eq, huniq, hnoBnd, hd0, _hd1, _hd2, hws⟩
  unfold clAutCtxOk at hctx
  wr_set B := d.ell + 1
  wr_set M := clMaxVerts c d.ell
  wr_set E := clEntryWords c d.ell
  wr_set capS := clMaxStates c d.ell
  have hS_pos : 2 ≤ d.S := hS_eq ▸ clStateRowWords_ge_two c d.ell
  have hS_sub : d.S - 1 = capS * E := by rw [hS_eq]; unfold clStateRowWords; dsimp only [capS, E]; wr_omega
  have hscr_split : Assn.block pScr d.scrWords =
      Assn.block pScr (M * M) * Assn.block (pScr + M * M) (clEvalScrWords c d.ell) := by
    rw [hscr_eq]; unfold clAutWrapScrWords; exact Assn.block_add pScr (M * M) (clEvalScrWords c d.ell)
  sep_apply (show Assn.list pCtx d.ctx = Assn.list pCtx [c, d.ell] from congrArg _ hctx)
  sep_apply hscr_split
  sep_apply (show Assn.block (pScr + M * M) (clEvalScrWords c d.ell) =
    ⨆ initC : List ℕ, ⌜initC.length = clEvalScrWords c d.ell⌝ * Assn.list (pScr + M * M) initC from rfl)
  sep_words
  have h1_ws : 1 < 2 ^ ws := by wr_omega
  have hM_def : c + d.ell + 1 = M := rfl
  have hB_le_M : B ≤ M := by dsimp only [B, M, clMaxVerts]; wr_omega
  have hMM_ws : M * M + 32 < 2 ^ ws := by
    dsimp only [M, clAutWrapScrWords] at hscr_eq hws ⊢; wr_omega
  have hM_ws : M < 2 ^ ws := by have := Nat.le_mul_self M; wr_omega
  have hcl_ws : capS * E + clEvalScrWords c d.ell + 64 < 2 ^ ws := by
    rw [hS_eq, hscr_eq] at hws
    unfold clStateRowWords clAutWrapScrWords at hws
    dsimp only [capS, E]
    wr_omega
  have hpCtx_end : pCtx + 2 ≤ 2 ^ ws := by
    have hle : pCtx + ([c, d.ell] : List ℕ).length ≤ 2 ^ ws :=
      ‹([c, d.ell] : List ℕ) ≠ [] → pCtx + ([c, d.ell] : List ℕ).length ≤ 2 ^ ws› (by simp)
    simpa using hle
  have hpScr_end : pScr + M * M < 2 ^ ws := by
    have hclpos : 0 < clEvalScrWords c d.ell := by
      unfold clEvalScrWords clTransScrWords clTransZScrWords clEnumScrWords
      have := clEntryWords_pos c d.ell; wr_omega
    have hle : pScr + M * M + initC.length ≤ 2 ^ ws :=
      ‹initC ≠ [] → pScr + M * M + initC.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega))
    wr_omega
  sep_apply (Assn.list_le_block (a := pScr + M * M) (n := clEvalScrWords c d.ell) ‹initC.length = clEvalScrWords c d.ell›)
  sep_step -- c := mem[pCtx]
  sep_step -- ell := mem[pCtx + 1]
  dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc_1 hell
  subst c_1; subst ell
  sep_step -- B := ell + 1
  sep_step -- M := c + ell + 1
  rw [hM_def] at hM_1; subst M_1
  sep_step -- pAdjM := pScr
  sep_step -- pClScr := pScr + M * M
  sep_step from (B, M, d.HB) -- widenP
  sep_step -- if arity == 0
  · have har0 : d.arity = 0 := hcond
    have hres := clAutEval_result_eq (c := c) har hXB hnoBnd
    have hXcard : d.X.card ≤ d.ell + 1 := le_trans (Finset.card_le_card hXB) hBcard
    have huniq0 : CandUniqOnClass d.X (clTargetCands 0 c d.HB d.X d.Y_adh d.Z_adh d.qy d.qz) := by
      rw [← har0]; exact huniq
    sep_apply (block_pop_one_clw pStateOut d.S (by wr_omega))
    sep_apply (show Assn.block (pStateOut + 1) (d.S - 1) =
      Assn.block (pStateOut + 1) (capS * E) from congrArg _ hS_sub)
    sep_apply (show Assn.block (pStateOut + 1) (capS * E) =
      ⨆ initO : List ℕ, ⌜initO.length = capS * E⌝ * Assn.list (pStateOut + 1) initO from rfl)
    sep_words
    have hpOut_1 : pStateOut + 1 < 2 ^ ws := by
      have hpos : 0 < capS * E := Nat.mul_pos (clMaxStates_pos c d.ell) (clEntryWords_pos c d.ell)
      have hle : pStateOut + 1 + initO.length ≤ 2 ^ ws :=
        ‹initO ≠ [] → pStateOut + 1 + initO.length ≤ 2 ^ ws› (List.ne_nil_of_length_pos (by wr_omega))
      wr_omega
    sep_apply (Assn.list_le_block (a := pStateOut + 1) (n := capS * E) ‹initO.length = capS * E›)
    sep_apply (show Assn.list pCtx [c, d.ell] =
      Assn.list pCtx [c, d.ell] * Assn.list 0 (encodeClState c d.ell []) * Assn.list 0 (encodeClState c d.ell []) from by
      simp [encodeClState])
    sep_step -- seq_assoc
    sep_step from (0, c, d.ell, d.HB, d.X, d.Y_adh, d.Z_adh, [], d.qy, [], d.qz, capS) -- clEvalP
    sep_step -- mem[pStateOut] := lenOut
    sep_apply (show Assn.list pCtx [c, d.ell] * Assn.list 0 (encodeClState c d.ell []) * Assn.list 0 (encodeClState c d.ell []) =
      Assn.list pCtx [c, d.ell] from by simp [encodeClState])
    sep_apply (Assn.list_le_block (a := pScr) (encodeClAdj_length M d.HB))
    sep_apply hscr_split.symm
    have hrepOut : ClStateRep c d.ell d.X qsOut (tdAutEvalResult (fun ell => closureAutomaton c ell) d) := by
      rw [← hres, har0]; exact by assumption
    sep_apply (show Assn.list pCtx [c, d.ell] = Assn.list pCtx d.ctx from congrArg _ hctx.symm)
    sep_apply (assemble_clStateRow (pOut := pStateOut) hXcard hrepOut)
    sep_step -- return 0
  · have har_ge1 : d.arity ≥ 1 := by wr_omega
    obtain ⟨hsy_len, hsy_rep⟩ := hsy har_ge1
    sep_apply (show (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) = Assn.list pStateY d.sy from by
      simp [har_ge1])
    sep_step from d -- posP
    sep_apply (show Assn.list pStateY d.sy = (if d.arity ≥ 1 then Assn.list pStateY d.sy else 1) from by
      simp [har_ge1])
    sep_apply (Assn.list_le_block (a := pScr) (encodeClAdj_length M d.HB))
    sep_apply hscr_split.symm
    sep_apply (show Assn.list pCtx [c, d.ell] = Assn.list pCtx d.ctx from congrArg _ hctx.symm)
    sep_step -- return 0

/-- Deterministic module for the closure automaton `tdAutEvalSpec` adapter. -/
def clAutWrapMod : Module String :=
  ⟨[
    ("clWidenAdj", fun i => clWidenAdj (i "fill") (i "copy")),
    ("clAutEvalWrapPos", fun i => clAutEvalWrapPos (i "clEval")),
    ("clAutEvalWrap", fun i => clAutEvalWrap (i "clWidenAdj") (i "clEval") (i "clAutEvalWrapPos"))
  ]⟩

theorem clAutWrapMod_noRand : clAutWrapMod.NoRand := by
  unfold clAutWrapMod; wram_no_rand

end ClAutEvalWrap

end MinorDecomp.Dyn
